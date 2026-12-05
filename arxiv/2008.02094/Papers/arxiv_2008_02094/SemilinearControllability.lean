module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Leiva, Walid Zouhair, Mozhgan
   entekhabi Entekhabi, Euro Lucena Delgado, "Approximate controllability of semi-linear heat
   equation with Non-instantaneous impulses, memory and delay", arXiv:2008.02094,
   https://arxiv.org/abs/2008.02094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_02094.HeatSemigroup
public import Papers.arxiv_2008_02094.ImpulsiveSemilinear
public import Papers.arxiv_2008_02094.LinearControllability

import PaperLib.Analysis.LaplaceTransform.ExponentialSeries.Uniqueness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Semilinear Heat Controllability, Nemytskii Operators, and Witnesses

This module establishes the linear heat controllability theorem and Tikhonov steering convergence
on $L^2(0, \pi)$, the abstract and PDE-level approximate controllability theorems for the
non-instantaneous impulsive semilinear heat equation with memory and finite point delay,
Krasnosel'skii continuity of the $L^2(0, \pi)$ Nemytskii operators, concrete linear heat steering
instantiation witnesses for Lemma 3.2, and a non-vacuity witness instantiating every PDE
hypothesis directly on `HeatState = L²(0, π)`. All results in this file are proved in Lean under
standard Lean axioms.

## Main declarations

- Linear heat controllability and Tikhonov steering:
  `heatLinear_approxControllableOn`, `heatSteeringControl`, `heatSteeringControl_def`,
  `heatSteeringControlExt`, `heatSteeringControlExt_def`, `heatLinear_steering_eq`,
  `tendsto_heatLinear_steering`, `tendsto_heatLinear_steeringExt`,
  `not_heatLinear_approxControllableOn_zero`.
- Impulsive semilinear heat controllability on `HeatState`:
  `heatImpulsive_approxControllable`, `heatImpulsive_approxControllable_of_pow_add_const`.
- Nemytskii operators on `HeatState` and PDE theorem:
  `nemytskiiG`, `nemytskiiG_ae`, `norm_nemytskiiG_le`,
  `nemytskiiF`, `nemytskiiF_ae`, `norm_nemytskiiF_le`,
  `nemytskiiImpulse`, `nemytskiiImpulse_ae`, `norm_nemytskiiImpulse_le`,
  `continuous_nemytskiiG`, `continuousOn_nemytskiiF`, `aestronglyMeasurable_nemytskiiF_comp`,
  `heatPDE_approxControllable`.
- Concrete Lemma 3.2 linear steering and `HeatState` non-vacuity witnesses:
  `exampleTheta_isControlRegion`, `exampleTarget_ae_eq`, `exampleLinear_approxControllable`,
  `exampleLinear_tendsto_steering`, `exampleLinear_steering_at_alpha`,
  `ContinuousOn.isPiecewiseHistory`, `exampleZeroHistory_isPiecewiseHistory`,
  `heatWitnessSol`, `heatWitnessSol_zero_isImpulsiveMildSolution`,
  `heatWitnessSol_zero_isImpulsiveTrajectory`, `exists_heatPDE_approxControllable_witness`.

## Source correspondence

From `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`):

- Section 3, Lemma 3.2: `heatLinear_approxControllableOn`, `heatSteeringControl`,
  `heatSteeringControlExt`, `tendsto_heatLinear_steering`, `tendsto_heatLinear_steeringExt`.
- Section 4, Theorem 4.1 (`\label{4.2}` on `(4.1)`) and Remark 4.1 (`obs`):
  `heatImpulsive_approxControllable`, `heatImpulsive_approxControllable_of_pow_add_const`,
  `heatPDE_approxControllable`.
- Section 2 (`(1.1)`–`(2.1)`) Nemytskii operators: `nemytskiiG`, `nemytskiiF`,
  `nemytskiiImpulse`, `continuous_nemytskiiG`, `continuousOn_nemytskiiF`.
- Concrete Lemma 3.2 instantiation witnesses on `(π/4, π)` (pre-`v3` numerical example removed in
  `v3`): `exampleTheta_isControlRegion`, `exampleTarget_ae_eq`, `exampleLinear_approxControllable`,
  `exampleLinear_tendsto_steering`, `exampleLinear_steering_at_alpha`.

## Formalization notes

In `arXiv:2008.02094v3`, Section 3 introductory prose (line 463) specifies `l > 0` for the linear
heat equation (Lemma 3.2), whereas Definition 3.1 writes `l ∈ [0, T)` and Lemma 3.1 states
closed-interval adjoint observability on `[T - l, T]`; at `l = 0` (`t₀ = T`) observability on
`[T, T] = {T}` holds on `HeatState` for `θ = (0, π)` (`controlOp θ = id`) even though approximate
controllability on `[T, T]` fails (`not_heatLinear_approxControllableOn_zero`). Restricting to
`0 < l ≤ T` yields `heatLinear_approxControllableOn`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2008_02094

/-! ### 1. Linear heat equation approximate controllability and Tikhonov steering -/

section LinearHeat

/-- Approximate controllability of the unperturbed 1D Dirichlet linear heat equation on
`[T - l, T]` for any interior control region `θ ⊆ [0, π]` and `0 < l ≤ T`. -/
theorem heatLinear_approxControllableOn
    {θ : Set ℝ} (hθ : IsControlRegion θ) {l T : ℝ} (hl : 0 < l) (hlT : l ≤ T) :
    IsApproxControllableLinearOn heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) (T - l) T := by
  have htfae :=
    (linearSystem_approxControllable_tfae heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) (sub_nonneg.mpr hlT) (sub_lt_self T hl)).out 3 1
  refine htfae.mp fun ξ hobs ↦ ?_
  let B := controlOp θ hθ.measurableSet
  let c : ℕ → HeatState := fun n ↦ ⟪sineBasis n, ξ⟫_ℝ • B (sineBasis n)
  let μ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ 2
  have hμ : StrictMono μ := fun m n hmn ↦ by
    have hlt : ((m + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hmn
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hzero : ∀ τ ∈ Set.Ioo 0 l, (∑' n : ℕ, Real.exp (-μ n * τ) • c n) = 0 := fun τ hτ ↦ by
    have hs_mem : T - τ ∈ Set.Icc (T - l) T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hobs_τ := hobs (T - τ) hs_mem
    rw [controlOp_adjoint, heatSemigroup_adjoint, show T - (T - τ) = τ by ring] at hobs_τ
    have hsum_heat := (hasSum_heatSemigroup hτ.1.le ξ).mapL B
    have hterm : ∀ n : ℕ,
        B (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * τ) • ⟪sineBasis n, ξ⟫_ℝ • sineBasis n) =
          Real.exp (-μ n * τ) • c n := fun n ↦ by
      dsimp only [μ, c]
      rw [B.map_smul, B.map_smul]
    simp_rw [hterm] at hsum_heat
    rw [hsum_heat.tsum_eq]
    exact hobs_τ
  have hsum : ∀ δ : ℝ, 0 < δ → Summable (fun n : ℕ ↦ ‖c n‖ * Real.exp (-δ * μ n)) := by
    intro δ hδ
    have hc_le : ∀ n : ℕ, ‖c n‖ ≤ ‖ξ‖ := fun n ↦ by
      have h1 : ‖sineBasis n‖ = 1 := sineBasis.orthonormal.norm_eq_one n
      have hB : ‖B (sineBasis n)‖ ≤ 1 :=
        (B.le_opNorm (sineBasis n)).trans (by rw [h1, mul_one]; exact norm_controlOp_le _ _)
      calc ‖c n‖ = |⟪sineBasis n, ξ⟫_ℝ| * ‖B (sineBasis n)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖sineBasis n‖ * ‖ξ‖ * 1 :=
              mul_le_mul (abs_real_inner_le_norm _ _) hB (norm_nonneg _) (by positivity)
        _ = ‖ξ‖ := by rw [h1, one_mul, mul_one]
    have hgeom : Summable (fun n : ℕ ↦ ‖ξ‖ * Real.exp (-δ) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))).mul_left ‖ξ‖
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun n ↦ ?_) hgeom
    have hn_le : (n : ℝ) ≤ μ n := by
      dsimp only [μ]
      have hn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hexp : Real.exp (-δ * μ n) ≤ Real.exp (-δ) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith
    exact mul_le_mul (hc_le n) hexp (Real.exp_pos _).le (norm_nonneg _)
  have hc_zero : ∀ n : ℕ, c n = 0 :=
    eq_zero_of_tsum_exp_smul_eqOn_Ioo hsum hμ le_rfl hl hzero
  apply sineBasis.repr.injective
  ext n
  have hn := smul_eq_zero.mp (hc_zero n)
  have hinner : ⟪sineBasis n, ξ⟫_ℝ = 0 := hn.resolve_right (controlOp_sineBasis_ne_zero hθ n)
  rw [sineBasis.repr_apply_apply, hinner, map_zero]
  rfl

/-- Explicit Tikhonov steering control on `(T - l, T]` for the linear heat equation. -/
@[expose] def heatSteeringControl (θ : Set ℝ) (hθ : IsControlRegion θ) (l T : ℝ) {α : ℝ}
    (hα : 0 < α) (y₀ ω₁ : HeatState) : ControlL2 HeatState (T - l) T :=
  linearSteeringControl heatSemigroup.toStronglyContinuousSemigroup
    (controlOp θ hθ.measurableSet) (T - l) T hα y₀ ω₁

/-- Definitional expansion of `heatSteeringControl`. -/
theorem heatSteeringControl_def (θ : Set ℝ) (hθ : IsControlRegion θ) (l T : ℝ) {α : ℝ}
    (hα : 0 < α) (y₀ ω₁ : HeatState) :
    heatSteeringControl θ hθ l T hα y₀ ω₁ =
      linearSteeringControl heatSemigroup.toStronglyContinuousSemigroup
        (controlOp θ hθ.measurableSet) (T - l) T hα y₀ ω₁ := rfl

/-- Zero-extended Tikhonov steering control on `(0, T]` for the linear heat equation. -/
@[expose] def heatSteeringControlExt (θ : Set ℝ) (hθ : IsControlRegion θ) {l T : ℝ}
    (hlT : l ≤ T) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : HeatState) : ControlL2 HeatState 0 T :=
  linearSteeringControlExt heatSemigroup.toStronglyContinuousSemigroup
    (controlOp θ hθ.measurableSet) (sub_nonneg.mpr hlT) T hα y₀ ω₁

/-- Definitional expansion of `heatSteeringControlExt`. -/
theorem heatSteeringControlExt_def (θ : Set ℝ) (hθ : IsControlRegion θ) {l T : ℝ}
    (hlT : l ≤ T) {α : ℝ} (hα : 0 < α) (y₀ ω₁ : HeatState) :
    heatSteeringControlExt θ hθ hlT hα y₀ ω₁ =
      linearSteeringControlExt heatSemigroup.toStronglyContinuousSemigroup
        (controlOp θ hθ.measurableSet) (sub_nonneg.mpr hlT) T hα y₀ ω₁ := rfl

/-- Exact terminal state identity for `heatSteeringControl` on `[T - l, T]`. -/
theorem heatLinear_steering_eq (θ : Set ℝ) (hθ : IsControlRegion θ) (l T : ℝ) {α : ℝ}
    (hα : 0 < α) (y₀ ω₁ : HeatState) :
    linearMildSolution heatSemigroup.toStronglyContinuousSemigroup
        (controlOp θ hθ.measurableSet) (T - l) y₀ (heatSteeringControl θ hθ l T hα y₀ ω₁) T =
      ω₁ - errorApprox
        (abstractControlMap heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ hθ.measurableSet) (T - l) T)
        hα (ω₁ - heatSemigroup.toStronglyContinuousSemigroup.realOperator l y₀) := by
  rw [heatSteeringControl_def, linearMildSolution_linearSteeringControl, sub_sub_cancel]

/-- Convergence of the Tikhonov-steered linear heat trajectory `y_α^l(T)` to `ω₁` as `α → 0⁺`. -/
theorem tendsto_heatLinear_steering {θ : Set ℝ} (hθ : IsControlRegion θ) {l T : ℝ} (hl : 0 < l)
    (hlT : l ≤ T) (y₀ ω₁ : HeatState) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then linearMildSolution heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ hθ.measurableSet) (T - l) y₀ (heatSteeringControl θ hθ l T hα y₀ ω₁) T
        else ω₁)
      (𝓝[>] 0) (𝓝 ω₁) := by
  have hdense := (isApproxControllableLinearOn_iff_denseRange _ _ (sub_nonneg.mpr hlT)).mp
    (heatLinear_approxControllableOn hθ hl hlT)
  refine (tendsto_linearMildSolution_linearSteeringControl _ _ (T - l) T hdense y₀ ω₁).congr
    fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, heatSteeringControl_def]
  · rw [dite_eq_right hα, dite_eq_right hα]

/-- Convergence of the zero-extended Tikhonov-steered linear heat trajectory at `T` to `ω₁` as
`α → 0⁺`. -/
theorem tendsto_heatLinear_steeringExt {θ : Set ℝ} (hθ : IsControlRegion θ) {l T : ℝ} (hl : 0 < l)
    (hlT : l ≤ T) (y₀ ω₁ : HeatState) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then linearMildSolution heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ hθ.measurableSet) (T - l) y₀
          (heatSteeringControlExt θ hθ hlT hα y₀ ω₁) T
        else ω₁)
      (𝓝[>] 0) (𝓝 ω₁) := by
  have hctrl := heatLinear_approxControllableOn hθ hl hlT
  refine (tendsto_linearMildSolution_linearSteeringControlExt _ _
    (sub_nonneg.mpr hlT) hctrl y₀ ω₁).congr fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [dite_eq_left hα, dite_eq_left hα, heatSteeringControlExt_def]
  · rw [dite_eq_right hα, dite_eq_right hα]

/-- Endpoint discrepancy witness directly on `HeatState`: for `θ = (0, π)` and `T = 1`, `l = 0`
satisfies the closed-interval adjoint observability condition on `[T, T]`, yet linear
approximate controllability on `[T, T]` fails. -/
theorem not_heatLinear_approxControllableOn_zero :
    let θ : Set ℝ := Set.Ioo 0 Real.pi
    let T : ℝ := 1
    ∃ hθ : IsControlRegion θ,
      (∀ x : HeatState,
        (∀ s ∈ Set.Icc T T,
          (controlOp θ hθ.measurableSet).adjoint
            ((heatSemigroup.toStronglyContinuousSemigroup.realOperator (T - s)).adjoint x) = 0) →
          x = 0) ∧
        ¬ IsApproxControllableLinearOn heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ hθ.measurableSet) T T := by
  let θ : Set ℝ := Set.Ioo 0 Real.pi
  let T : ℝ := 1
  have hθ : IsControlRegion θ := (isControlRegion_def θ).mpr
    ⟨Set.Ioo_subset_Icc_self, ⟨Real.pi / 2, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩,
      isOpen_Ioo.preimage continuous_subtype_val⟩
  have hB_id : controlOp θ hθ.measurableSet = ContinuousLinearMap.id ℝ HeatState := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [controlOp_ae_eq θ hθ.measurableSet f, ae_restrict_mem measurableSet_Ioo]
      with x hfx hx
    rw [hfx, Set.indicator_of_mem hx]
    rfl
  refine ⟨hθ, fun x hx ↦ ?_, fun hctrl ↦ ?_⟩
  · have hT := hx T ⟨le_rfl, le_rfl⟩
    rw [hB_id, ContinuousLinearMap.adjoint_id, sub_self,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero,
      ContinuousLinearMap.adjoint_id] at hT
    exact hT
  · have hiff := (linearSystem_approxControllable_tfae_of_le
      heatSemigroup.toStronglyContinuousSemigroup (controlOp θ hθ.measurableSet)
      zero_le_one le_rfl).out 1 4
    have hne : sineBasis 0 ≠ 0 := fun h0 ↦ by
      have h1 := sineBasis.orthonormal.norm_eq_one 0
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hpos := hiff.mp hctrl (sineBasis 0) hne
    rw [inner_abstractGramian_self_eq_integral, Set.Ioc_self, setIntegral_empty] at hpos
    exact lt_irrefl 0 hpos

end LinearHeat

/-! ### 2. Abstract impulsive semilinear controllability on `HeatState` -/

section AbstractHeatImpulsive

/-- Approximate controllability of the non-instantaneous impulsive semilinear heat equation on
`HeatState` with memory and finite point delay `r > 0`. -/
theorem heatImpulsive_approxControllable
    {θ : Set ℝ} (hθ : IsControlRegion θ)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ} (hr : 0 < r)
    (M : ℝ → ℝ → ℝ) (g₁ : HeatState → HeatState)
    (f₁ : ℝ → HeatState → HeatState → HeatState)
    (G₁ : Fin N → ℝ → HeatState → HeatState → HeatState)
    (huniq : HasUniqueImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M g₁ f₁ G₁)
    (hM_meas : AEStronglyMeasurable (Function.uncurry M)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hM_bound : ∃ C : ℝ, ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 T)).prod
      (volume.restrict (Set.Ioc 0 T))), |M q.1 q.2| ≤ C)
    (hg₁ : Continuous g₁)
    (hf₁_meas : ∀ (ω u : ℝ → HeatState), IsImpulsiveTrajectory p r ω →
      MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
      AEStronglyMeasurable (fun s ↦ f₁ s (ω (s - r)) (u s))
        (volume.restrict (Set.Ioc p.sLast T)))
    (hgrowth : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Ici 0) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z v : HeatState, ‖f₁ t z v‖ ≤ ρ ‖z‖) :
    IsApproxControllableImpulsive heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M g₁ f₁ G₁ :=
  isApproxControllableImpulsive_of_bounded_memory heatSemigroup.toStronglyContinuousSemigroup
    (controlOp θ hθ.measurableSet) p hr M g₁ f₁ G₁ huniq hM_meas hM_bound hg₁ hf₁_meas
    hgrowth fun _ hl hl_lt ↦
      heatLinear_approxControllableOn hθ hl
        ((le_of_lt (lt_of_lt_of_le hl_lt (min_le_left _ _))).trans (sub_le_self T p.sLast_nonneg))

/-- Specialization of impulsive semilinear heat approximate controllability to a power-plus-constant
growth bound `‖f₁ t z v‖ ≤ e * ‖z‖ ^ β + η` with `0 ≤ e`, `0 ≤ η`, and `1 ≤ β`. -/
theorem heatImpulsive_approxControllable_of_pow_add_const
    {θ : Set ℝ} (hθ : IsControlRegion θ)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ} (hr : 0 < r)
    (M : ℝ → ℝ → ℝ) (g₁ : HeatState → HeatState)
    (f₁ : ℝ → HeatState → HeatState → HeatState)
    (G₁ : Fin N → ℝ → HeatState → HeatState → HeatState)
    (huniq : HasUniqueImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M g₁ f₁ G₁)
    (hM_meas : AEStronglyMeasurable (Function.uncurry M)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hM_bound : ∃ C : ℝ, ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 T)).prod
      (volume.restrict (Set.Ioc 0 T))), |M q.1 q.2| ≤ C)
    (hg₁ : Continuous g₁)
    (hf₁_meas : ∀ (ω u : ℝ → HeatState), IsImpulsiveTrajectory p r ω →
      MemLp u 2 (volume.restrict (Set.Ioc 0 T)) →
      AEStronglyMeasurable (fun s ↦ f₁ s (ω (s - r)) (u s))
        (volume.restrict (Set.Ioc p.sLast T)))
    {e η β : ℝ} (he : 0 ≤ e) (hη : 0 ≤ η) (hβ : 1 ≤ β)
    (hbound : ∀ t ∈ Set.Icc 0 T, ∀ z v : HeatState, ‖f₁ t z v‖ ≤ e * ‖z‖ ^ β + η) :
    IsApproxControllableImpulsive heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M g₁ f₁ G₁ :=
  heatImpulsive_approxControllable hθ p hr M g₁ f₁ G₁ huniq hM_meas hM_bound hg₁ hf₁_meas
    ⟨fun ξ ↦ e * ξ ^ β + η, (continuousOn_pow_add_const he hη hβ).1, hbound⟩

end AbstractHeatImpulsive

/-! ### 3. Nemytskii operators, Krasnosel'skii continuity, and PDE controllability -/

section NemytskiiAndPDE

private abbrev mu0Pi : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) Real.pi)

private instance isFiniteMeasure_mu0Pi : IsFiniteMeasure mu0Pi :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma norm_lpConst_mu0Pi (a : ℝ) :
    ‖Lp.const 2 mu0Pi a‖ = |a| * Real.sqrt Real.pi := by
  rw [Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := mu0Pi) (c := a) (by norm_num) (by norm_num),
    Real.norm_eq_abs, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  simp [Real.sqrt_eq_rpow]

private lemma memLp_nemytskii₂ {φ : ℝ → ℝ → ℝ} (hφ : Continuous (Function.uncurry φ))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbound : ∀ y w : ℝ, |φ y w| ≤ a + b * |y| + c * |w|) (z v : HeatState) :
    MemLp (fun x ↦ φ (z x) (v x)) 2 mu0Pi := by
  have hmeas : AEStronglyMeasurable (fun x ↦ φ (z x) (v x)) mu0Pi :=
    hφ.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable z).prodMk (Lp.aestronglyMeasurable v))
  have hdom : MemLp (fun x ↦ a + b * ‖z x‖ + c * ‖v x‖) 2 mu0Pi :=
    ((memLp_const a).add ((Lp.memLp z).norm.const_mul b)).add ((Lp.memLp v).norm.const_mul c)
  refine hdom.mono hmeas (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 ≤ a + b * ‖z x‖ + c * ‖v x‖ := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos]
  exact hbound (z x) (v x)

private lemma norm_toLp_nemytskii₂_le {φ : ℝ → ℝ → ℝ}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbound : ∀ y w : ℝ, |φ y w| ≤ a + b * |y| + c * |w|) (z v : HeatState)
    (hmem : MemLp (fun x ↦ φ (z x) (v x)) 2 mu0Pi) :
    ‖hmem.toLp (fun x ↦ φ (z x) (v x))‖ ≤ a * Real.sqrt Real.pi + b * ‖z‖ + c * ‖v‖ := by
  let nz : HeatState := (Lp.memLp z).norm.toLp (fun x ↦ ‖z x‖)
  let nv : HeatState := (Lp.memLp v).norm.toLp (fun x ↦ ‖v x‖)
  let dom : HeatState := Lp.const 2 mu0Pi a + b • nz + c • nv
  have hnz : ‖nz‖ = ‖z‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (z : ℝ → ℝ) (Lp.aestronglyMeasurable z)]
  have hnv : ‖nv‖ = ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (v : ℝ → ℝ) (Lp.aestronglyMeasurable v)]
  have hae : ∀ᵐ x ∂mu0Pi, ‖hmem.toLp (fun x ↦ φ (z x) (v x)) x‖ ≤ ‖dom x‖ := by
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_add (Lp.const 2 mu0Pi a + b • nz) (c • nv),
      Lp.coeFn_add (Lp.const 2 mu0Pi a) (b • nz), Lp.coeFn_const 2 mu0Pi a,
      Lp.coeFn_smul b nz, Lp.coeFn_smul c nv, (Lp.memLp z).norm.coeFn_toLp,
      (Lp.memLp v).norm.coeFn_toLp] with x hx1 hxadd1 hxadd2 hca hs1 hs2 hnzx hnvx
    have hdom_eq : dom x = a + b * ‖z x‖ + c * ‖v x‖ := by
      change (Lp.const 2 mu0Pi a + b • nz + c • nv) x = _
      rw [hxadd1, Pi.add_apply, hxadd2, Pi.add_apply, hca, Function.const_apply, hs1, hs2,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hnzx, hnvx]
    have hdom_nonneg : 0 ≤ dom x := by rw [hdom_eq]; positivity
    rw [hx1, Real.norm_eq_abs, Real.norm_of_nonneg hdom_nonneg, hdom_eq]
    exact hbound (z x) (v x)
  calc ‖hmem.toLp (fun x ↦ φ (z x) (v x))‖ ≤ ‖dom‖ := Lp.norm_le_norm_of_ae_le hae
    _ ≤ ‖Lp.const 2 mu0Pi a + b • nz‖ + ‖c • nv‖ := norm_add_le _ _
    _ ≤ ‖Lp.const 2 mu0Pi a‖ + ‖b • nz‖ + ‖c • nv‖ := by gcongr; exact norm_add_le _ _
    _ = a * Real.sqrt Real.pi + b * ‖z‖ + c * ‖v‖ := by
        rw [norm_lpConst_mu0Pi, abs_of_nonneg ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb,
          hnz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hnv]

/-- Nemytskii lifting `g₁ : L²(0, π) → L²(0, π)` of a continuous scalar memory nonlinearity
`g : ℝ → ℝ` with linear growth. -/
def nemytskiiG (g : ℝ → ℝ) (hg_cont : Continuous g) {ag bg : ℝ} (hag : 0 ≤ ag) (hbg : 0 ≤ bg)
    (hg_bound : ∀ y : ℝ, |g y| ≤ ag + bg * |y|) (z : HeatState) : HeatState :=
  (memLp_nemytskii₂ (φ := fun y _ ↦ g y) (hg_cont.comp continuous_fst) hag hbg le_rfl
    (fun y _ ↦ by simpa using hg_bound y) z 0).toLp (fun x ↦ g (z x))

/-- Almost-everywhere evaluation of `nemytskiiG`. -/
theorem nemytskiiG_ae (g : ℝ → ℝ) (hg_cont : Continuous g) {ag bg : ℝ} (hag : 0 ≤ ag)
    (hbg : 0 ≤ bg) (hg_bound : ∀ y : ℝ, |g y| ≤ ag + bg * |y|) (z : HeatState) :
    ⇑(nemytskiiG g hg_cont hag hbg hg_bound z) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ g (z x) :=
  MemLp.coeFn_toLp _

/-- `L²(0, π)` norm bound `‖g₁(z)‖ ≤ ag * √π + bg * ‖z‖`. -/
theorem norm_nemytskiiG_le (g : ℝ → ℝ) (hg_cont : Continuous g) {ag bg : ℝ} (hag : 0 ≤ ag)
    (hbg : 0 ≤ bg) (hg_bound : ∀ y : ℝ, |g y| ≤ ag + bg * |y|) (z : HeatState) :
    ‖nemytskiiG g hg_cont hag hbg hg_bound z‖ ≤ ag * Real.sqrt Real.pi + bg * ‖z‖ := by
  have h := norm_toLp_nemytskii₂_le (φ := fun y _ ↦ g y) hag hbg le_rfl
    (fun y _ ↦ by simpa using hg_bound y) z 0
    (memLp_nemytskii₂ (φ := fun y _ ↦ g y) (hg_cont.comp continuous_fst) hag hbg le_rfl
      (fun y _ ↦ by simpa using hg_bound y) z 0)
  dsimp only [nemytskiiG]
  simpa only [zero_mul, add_zero] using h

private lemma continuous_slice_of_continuousOn {S : Set ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2) (S ×ˢ Set.univ ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ S) : Continuous (Function.uncurry (φ t)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦ (t, q)) p := continuousAt_const.prodMk continuousAt_id
  have hc := (hφ (t, p) ⟨ht, trivial, trivial⟩).comp (hcomp.continuousWithinAt (s := Set.univ))
    (fun q _ ↦ ⟨ht, trivial, trivial⟩)
  simpa only [continuousWithinAt_univ, Function.comp_def, Function.uncurry_def] using hc

/-- Nemytskii lifting `f₁ : ℝ → L²(0, π) → L²(0, π) → L²(0, π)` of a delayed-reaction
nonlinearity `f(t, y, v)` on `[0, T] × ℝ × ℝ` with linear growth in `y` uniform in `v`. -/
def nemytskiiF {N : ℕ} {T : ℝ} (_ : ImpulsivePartition N T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    (t : ℝ) (z v : HeatState) : HeatState :=
  if ht : t ∈ Set.Icc 0 T then
    (memLp_nemytskii₂ (continuous_slice_of_continuousOn hf_cont ht) haf hbf le_rfl
      (fun y w ↦ by simpa using hf_bound t ht y w) z v).toLp (fun x ↦ f t (z x) (v x))
  else 0

/-- Almost-everywhere evaluation of `nemytskiiF` for `t ∈ [0, T]`. -/
theorem nemytskiiF_ae {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (z v : HeatState) :
    ⇑(nemytskiiF p f hf_cont haf hbf hf_bound t z v) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ f t (z x) (v x) := by
  simp only [nemytskiiF, dite_eq_left ht]
  exact MemLp.coeFn_toLp _

/-- `L²(0, π)` norm bound `‖f₁(t, z, v)‖ ≤ bf * ‖z‖ + af * √π` for all `t : ℝ`. -/
theorem norm_nemytskiiF_le {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    (t : ℝ) (z v : HeatState) :
    ‖nemytskiiF p f hf_cont haf hbf hf_bound t z v‖ ≤ bf * ‖z‖ + af * Real.sqrt Real.pi := by
  by_cases ht : t ∈ Set.Icc 0 T
  · simp only [nemytskiiF, dite_eq_left ht]
    have h := norm_toLp_nemytskii₂_le (φ := f t) haf hbf le_rfl
      (fun y w ↦ by simpa using hf_bound t ht y w) z v
      (memLp_nemytskii₂ (continuous_slice_of_continuousOn hf_cont ht) haf hbf le_rfl
        (fun y w ↦ by simpa using hf_bound t ht y w) z v)
    linarith
  · simp only [nemytskiiF, dite_eq_right ht, norm_zero]
    positivity

/-- Nemytskii lifting `G_i^1 : [t_i, s_i] × L²(0, π) × L²(0, π) → L²(0, π)` of scalar impulsive
nonlinearities `G_i(t, y, v)`. -/
def nemytskiiImpulse {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T)
    (G : Fin N → ℝ → ℝ → ℝ → ℝ)
    (hG_cont : ∀ i : Fin N, ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G i q.1 q.2.1 q.2.2)
      (Set.Icc (p.t i.succ.castSucc) (p.s i.succ) ×ˢ Set.univ ×ˢ Set.univ))
    {aG bG : ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG)
    (hG_bound : ∀ i : Fin N, ∀ t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ),
      ∀ y v : ℝ, |G i t y v| ≤ aG + bG * (|y| + |v|))
    (i : Fin N) (t : ℝ) (z v : HeatState) : HeatState :=
  if ht : t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ) then
    (memLp_nemytskii₂ (continuous_slice_of_continuousOn (hG_cont i) ht) haG hbG hbG
      (fun y w ↦ by linarith [hG_bound i t ht y w]) z v).toLp (fun x ↦ G i t (z x) (v x))
  else 0

/-- Almost-everywhere evaluation of `nemytskiiImpulse` on `[t_i, s_i]`. -/
theorem nemytskiiImpulse_ae {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T)
    (G : Fin N → ℝ → ℝ → ℝ → ℝ)
    (hG_cont : ∀ i : Fin N, ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G i q.1 q.2.1 q.2.2)
      (Set.Icc (p.t i.succ.castSucc) (p.s i.succ) ×ˢ Set.univ ×ˢ Set.univ))
    {aG bG : ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG)
    (hG_bound : ∀ i : Fin N, ∀ t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ),
      ∀ y v : ℝ, |G i t y v| ≤ aG + bG * (|y| + |v|))
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ))
    (z v : HeatState) :
    ⇑(nemytskiiImpulse p G hG_cont haG hbG hG_bound i t z v) =ᵐ[
        volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ G i t (z x) (v x) := by
  simp only [nemytskiiImpulse, dite_eq_left ht]
  exact MemLp.coeFn_toLp _

/-- `L²(0, π)` norm bound `‖G_i^1(t, z, v)‖ ≤ aG * √π + bG * (‖z‖ + ‖v‖)`. -/
theorem norm_nemytskiiImpulse_le {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T)
    (G : Fin N → ℝ → ℝ → ℝ → ℝ)
    (hG_cont : ∀ i : Fin N, ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G i q.1 q.2.1 q.2.2)
      (Set.Icc (p.t i.succ.castSucc) (p.s i.succ) ×ˢ Set.univ ×ˢ Set.univ))
    {aG bG : ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG)
    (hG_bound : ∀ i : Fin N, ∀ t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ),
      ∀ y v : ℝ, |G i t y v| ≤ aG + bG * (|y| + |v|))
    (i : Fin N) (t : ℝ) (z v : HeatState) :
    ‖nemytskiiImpulse p G hG_cont haG hbG hG_bound i t z v‖ ≤
      aG * Real.sqrt Real.pi + bG * (‖z‖ + ‖v‖) := by
  by_cases ht : t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ)
  · simp only [nemytskiiImpulse, dite_eq_left ht]
    have h := norm_toLp_nemytskii₂_le (φ := G i t) haG hbG hbG
      (fun y w ↦ by linarith [hG_bound i t ht y w]) z v
      (memLp_nemytskii₂ (continuous_slice_of_continuousOn (hG_cont i) ht) haG hbG hbG
        (fun y w ↦ by linarith [hG_bound i t ht y w]) z v)
    linarith
  · simp only [nemytskiiImpulse, dite_eq_right ht, norm_zero]
    positivity

private lemma exists_subseq_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} {a₀ : E} (ha : Tendsto a atTop (𝓝 a₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ‖a (φ k) - a₀‖ ≤ (1 / 2 : ℝ) ^ k := by
  classical
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, ‖a m - a₀‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ha ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨M, fun m hm ↦ (dist_eq_norm (a m) a₀ ▸ (hM m hm).le)⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hM 0))
    fun k prev ↦ max (prev + 1) (Classical.choose (hM (k + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_max_left _ _), fun k ↦ ?_⟩
  cases k with
  | zero => exact Classical.choose_spec (hM 0) (φ 0) le_rfl
  | succ k => exact Classical.choose_spec (hM (k + 1)) (φ (k + 1)) (le_max_right _ _)

private lemma ae_tendsto_and_bound_of_norm_le {z : ℕ → HeatState} {z₀ : HeatState}
    (hz : ∀ k : ℕ, ‖z k - z₀‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ D : HeatState, ∀ᵐ x ∂mu0Pi,
      Tendsto (fun k ↦ z k x) atTop (𝓝 (z₀ x)) ∧ ∀ k : ℕ, |z k x| ≤ |z₀ x| + ‖D x‖ := by
  let d : ℕ → HeatState := fun k ↦ (Lp.memLp (z k - z₀)).norm.toLp (fun x ↦ ‖(z k - z₀) x‖)
  have hd_norm : ∀ k : ℕ, ‖d k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hnd : ‖d k‖ = ‖z k - z₀‖ := by
      dsimp only [d]
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    exact hnd ▸ hz k
  have hsum_enorm : ∑' k : ℕ, ‖d k‖ₑ ≠ ∞ := by
    have htsum : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_lt_top
    refine ne_top_of_le_ne_top htsum.ne (tsum_le_tsum fun k ↦ ?_)
    rw [← ofReal_norm (d k)]
    exact ENNReal.ofReal_le_ofReal (hd_norm k)
  have hd_ae : ∀ᵐ x ∂mu0Pi, ∀ k : ℕ, d k x = |z k x - z₀ x| :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [(Lp.memLp (z k - z₀)).norm.coeFn_toLp, Lp.coeFn_sub (z k) z₀] with x hx1 hx2
      rw [hx1, hx2, Pi.sub_apply, Real.norm_eq_abs]
  refine ⟨∑' k : ℕ, d k, ?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum hsum_enorm, hd_ae] with x hhas hdx
  have hdiff0 : Tendsto (fun k ↦ d k x) atTop (𝓝 0) := hhas.summable.tendsto_atTop_zero
  have hzlim : Tendsto (fun k ↦ z k x) atTop (𝓝 (z₀ x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine hdiff0.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, hdx k]
  refine ⟨hzlim, fun k ↦ ?_⟩
  have hle : d k x ≤ (∑' j : ℕ, d j) x :=
    le_hasSum hhas k fun j _ ↦ by rw [hdx j]; exact abs_nonneg _
  calc |z k x| ≤ |z k x - z₀ x| + |z₀ x| := by
        simpa only [sub_add_cancel] using abs_add_le (z k x - z₀ x) (z₀ x)
    _ = d k x + |z₀ x| := by rw [hdx k]
    _ ≤ (∑' j : ℕ, d j) x + |z₀ x| := by linarith
    _ ≤ |z₀ x| + ‖(∑' j : ℕ, d j) x‖ := by
        linarith [le_abs_self ((∑' j : ℕ, d j) x), Real.norm_eq_abs ((∑' j : ℕ, d j) x)]

private lemma tendsto_nemytskii₂_of_tendsto {S : Set ℝ} {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1 q.2.2) (S ×ˢ Set.univ ×ˢ Set.univ))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hφ_bound : ∀ t ∈ S, ∀ y w : ℝ, |φ t y w| ≤ a + b * |y|)
    {t : ℕ → ℝ} {z v : ℕ → HeatState} {t₀ : ℝ} {z₀ v₀ : HeatState}
    (ht_mem : ∀ k : ℕ, t k ∈ S) (ht₀_mem : t₀ ∈ S)
    (ht : Tendsto t atTop (𝓝 t₀)) (hz : Tendsto z atTop (𝓝 z₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (F : ℕ → HeatState) (F₀ : HeatState)
    (hF_ae : ∀ k : ℕ, ⇑(F k) =ᵐ[mu0Pi] fun x ↦ φ (t k) (z k x) (v k x))
    (hF₀_ae : ⇑F₀ =ᵐ[mu0Pi] fun x ↦ φ t₀ (z₀ x) (v₀ x)) :
    Tendsto F atTop (𝓝 F₀) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hzv : Tendsto (fun k ↦ (z (ns k), v (ns k))) atTop (𝓝 (z₀, v₀)) :=
    (hz.comp hns).prodMk_nhds (hv.comp hns)
  obtain ⟨ms, hms, hms_le⟩ := exists_subseq_norm_sub_le hzv
  let ψ : ℕ → ℕ := ns ∘ ms
  have hψ_top : Tendsto ψ atTop atTop := hns.comp hms.tendsto_atTop
  have hz_le : ∀ k : ℕ, ‖z (ψ k) - z₀‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k ↦ (le_max_left _ _).trans (hms_le k)
  have hv_le : ∀ k : ℕ, ‖v (ψ k) - v₀‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k ↦ (le_max_right _ _).trans (hms_le k)
  obtain ⟨D, hDz⟩ := ae_tendsto_and_bound_of_norm_le hz_le
  obtain ⟨_, hDv⟩ := ae_tendsto_and_bound_of_norm_le hv_le
  have hF_all : ∀ᵐ x ∂mu0Pi, ∀ k : ℕ, F (ψ k) x = φ (t (ψ k)) (z (ψ k) x) (v (ψ k) x) :=
    ae_all_iff.mpr fun k ↦ hF_ae (ψ k)
  let bound : ℝ → ℝ := fun x ↦ a + b * (|z₀ x| + ‖D x‖) + ‖F₀ x‖
  have hbound_mem : MemLp bound 2 mu0Pi :=
    ((memLp_const a).add (((Lp.memLp z₀).norm.add (Lp.memLp D).norm).const_mul b)).add
      (Lp.memLp F₀).norm
  have hbound_ae : ∀ᶠ k in atTop, ∀ᵐ x ∂mu0Pi,
      ‖F (ψ k) x - F₀ x‖ₑ ≤ (1 : ℝ≥0) * ‖bound x‖ₑ :=
    Eventually.of_forall fun k ↦ by
      filter_upwards [hF_all, hDz] with x hFx hzx
      have hpos : 0 ≤ bound x := by dsimp only [bound]; positivity
      rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg hpos]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |F (ψ k) x - F₀ x| ≤ |F (ψ k) x| + |F₀ x| := abs_sub _ _
        _ = |φ (t (ψ k)) (z (ψ k) x) (v (ψ k) x)| + ‖F₀ x‖ := by
            rw [hFx k, Real.norm_eq_abs]
        _ ≤ (a + b * |z (ψ k) x|) + ‖F₀ x‖ := by gcongr; exact hφ_bound _ (ht_mem _) _ _
        _ ≤ (a + b * (|z₀ x| + ‖D x‖)) + ‖F₀ x‖ := by gcongr; exact hzx.2 k
  have hlim_ae : ∀ᵐ x ∂mu0Pi, Tendsto (fun k ↦ F (ψ k) x) atTop (𝓝 (F₀ x)) := by
    filter_upwards [hF_all, hF₀_ae, hDz, hDv] with x hFx hF₀x hzx hvx
    have htriple : Tendsto (fun k ↦ (t (ψ k), z (ψ k) x, v (ψ k) x))
        atTop (𝓝[S ×ˢ Set.univ ×ˢ Set.univ] (t₀, z₀ x, v₀ x)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((ht.comp hψ_top).prodMk_nhds (hzx.1.prodMk_nhds hvx.1)),
          Eventually.of_forall fun k ↦ ⟨ht_mem (ψ k), trivial, trivial⟩⟩
    have hc : Tendsto (fun k ↦ φ (t (ψ k)) (z (ψ k) x) (v (ψ k) x)) atTop
        (𝓝 (φ t₀ (z₀ x) (v₀ x))) :=
      (hφ_cont (t₀, z₀ x, v₀ x) ⟨ht₀_mem, trivial, trivial⟩).tendsto.comp htriple
    rw [hF₀x]
    exact hc.congr fun k ↦ (hFx k).symm
  have hel : Tendsto (fun k ↦ eLpNorm (⇑(F (ψ k)) - ⇑F₀) 2 mu0Pi) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
      (Eventually.of_forall fun k ↦ Lp.aestronglyMeasurable _) hbound_mem hbound_ae hlim_ae
  exact ⟨ms, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ F (ψ k)) F₀).mpr hel⟩

/-- Krasnosel'skii continuity of the Nemytskii memory operator `nemytskiiG : HeatState → HeatState`.
-/
theorem continuous_nemytskiiG (g : ℝ → ℝ) (hg_cont : Continuous g) {ag bg : ℝ} (hag : 0 ≤ ag)
    (hbg : 0 ≤ bg) (hg_bound : ∀ y : ℝ, |g y| ≤ ag + bg * |y|) :
    Continuous (nemytskiiG g hg_cont hag hbg hg_bound) := by
  refine continuous_iff_seqContinuous.mpr fun z z₀ hz ↦ ?_
  have hcont3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.2.1)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) :=
    (hg_cont.comp (continuous_fst.comp continuous_snd)).continuousOn
  exact tendsto_nemytskii₂_of_tendsto hcont3 hag hbg (fun _ _ y _ ↦ hg_bound y)
    (fun _ ↦ trivial) trivial (tendsto_const_nhds (x := (0 : ℝ))) hz
    (tendsto_const_nhds (x := (0 : HeatState)))
    (fun k ↦ nemytskiiG g hg_cont hag hbg hg_bound (z k))
    (nemytskiiG g hg_cont hag hbg hg_bound z₀)
    (fun k ↦ nemytskiiG_ae g hg_cont hag hbg hg_bound (z k))
    (nemytskiiG_ae g hg_cont hag hbg hg_bound z₀)

/-- Krasnosel'skii joint continuity of `nemytskiiF` on `[0, T] × L²(0, π) × L²(0, π)`. -/
theorem continuousOn_nemytskiiF {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|) :
    ContinuousOn
      (fun q : ℝ × HeatState × HeatState ↦
        nemytskiiF p f hf_cont haf hbf hf_bound q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ) := by
  refine continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_seqContinuous.mpr fun q q₀ hq ↦ ?_)
  have hcomp : Tendsto (fun k ↦ (q k).1) atTop (𝓝 (q₀.1)) :=
    (continuous_subtype_val.tendsto q₀).comp hq
  have ht : Tendsto (fun k ↦ (q k).1.1) atTop (𝓝 q₀.1.1) :=
    (continuous_fst.tendsto q₀.1).comp hcomp
  have hz : Tendsto (fun k ↦ (q k).1.2.1) atTop (𝓝 q₀.1.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto q₀.1).comp hcomp
  have hv : Tendsto (fun k ↦ (q k).1.2.2) atTop (𝓝 q₀.1.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto q₀.1).comp hcomp
  exact tendsto_nemytskii₂_of_tendsto hf_cont haf hbf hf_bound
    (fun k ↦ (q k).2.1) q₀.2.1 ht hz hv
    (fun k ↦ nemytskiiF p f hf_cont haf hbf hf_bound (q k).1.1 (q k).1.2.1 (q k).1.2.2)
    (nemytskiiF p f hf_cont haf hbf hf_bound q₀.1.1 q₀.1.2.1 q₀.1.2.2)
    (fun k ↦ nemytskiiF_ae p f hf_cont haf hbf hf_bound (q k).2.1 _ _)
    (nemytskiiF_ae p f hf_cont haf hbf hf_bound q₀.2.1 _ _)

private lemma aestronglyMeasurable_nemytskiiF_comp_Ioc {N : ℕ} {T : ℝ}
    (p : ImpulsivePartition N T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    {r : ℝ} (hr : 0 ≤ r) {φ u : ℝ → HeatState}
    (hφ : IsPiecewiseContinuousOn φ (-r) T)
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    AEStronglyMeasurable
      (fun s ↦ nemytskiiF p f hf_cont haf hbf hf_bound s (φ (s - r)) (u s))
      (volume.restrict (Set.Ioc 0 T)) := by
  let S : Set (ℝ × HeatState × HeatState) := Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ
  have hF_cont := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_nemytskiiF p f hf_cont haf hbf hf_bound)
  let proj : ℝ × HeatState × HeatState → S := fun q ↦
    ⟨((Set.projIcc 0 T p.T_pos.le q.1 : Set.Icc 0 T), q.2.1, q.2.2),
      ⟨(Set.projIcc 0 T p.T_pos.le q.1).2, trivial, trivial⟩⟩
  have hproj_cont : Continuous proj :=
    (((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      continuous_snd).subtype_mk _
  let F_clamped : ℝ × HeatState × HeatState → HeatState := S.domRestrict
    (fun q : ℝ × HeatState × HeatState ↦
      nemytskiiF p f hf_cont haf hbf hf_bound q.1 q.2.1 q.2.2) ∘ proj
  have hFc : Continuous F_clamped := hF_cont.comp hproj_cont
  have harg : AEStronglyMeasurable (fun s : ℝ ↦ (s, φ (s - r), u s))
      (volume.restrict (Set.Ioc 0 T)) :=
    continuous_id.aestronglyMeasurable.prodMk
      ((hφ.shift_aestronglyMeasurable hr).prodMk hu.aestronglyMeasurable)
  refine (hFc.comp_aestronglyMeasurable harg).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsIcc : s ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self hs
  change nemytskiiF p f hf_cont haf hbf hf_bound
      ((Set.projIcc 0 T p.T_pos.le s : Set.Icc 0 T) : ℝ) (φ (s - r)) (u s) =
    nemytskiiF p f hf_cont haf hbf hf_bound s (φ (s - r)) (u s)
  rw [Set.projIcc_of_mem p.T_pos.le hsIcc]

/-- Strong measurability of `s ↦ f₁(s, ω(s - r), u(s))` on `(s_N, T]` for the Nemytskii operator
`nemytskiiF`. -/
theorem aestronglyMeasurable_nemytskiiF_comp {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    {r : ℝ} (hr : 0 ≤ r) {ω u : ℝ → HeatState}
    (hω : IsImpulsiveTrajectory p r ω) (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    AEStronglyMeasurable
      (fun s ↦ nemytskiiF p f hf_cont haf hbf hf_bound s (ω (s - r)) (u s))
      (volume.restrict (Set.Ioc p.sLast T)) :=
  (aestronglyMeasurable_nemytskiiF_comp_Ioc p f hf_cont haf hbf hf_bound hr
    (hω.isPiecewiseContinuousOn hr) hu).mono_measure
    (Measure.restrict_mono (Set.Ioc_subset_Ioc_left p.sLast_nonneg) le_rfl)

/-- **Main PDE theorem**: approximate controllability of the non-instantaneous impulsive semilinear
1D Dirichlet heat equation with memory and finite point delay `r > 0` under scalar Carathéodory
and linear-growth hypotheses lifted to `HeatState = L²(0, π)`. -/
theorem heatPDE_approxControllable
    {θ : Set ℝ} (hθ : IsControlRegion θ)
    {N : ℕ} {T : ℝ} (p : ImpulsivePartition N T) {r : ℝ} (hr : 0 < r)
    (M : ℝ → ℝ → ℝ)
    (hM_meas : AEStronglyMeasurable (Function.uncurry M)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hM_bound : ∃ C : ℝ, ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 T)).prod
      (volume.restrict (Set.Ioc 0 T))), |M q.1 q.2| ≤ C)
    (g : ℝ → ℝ) (hg_cont : Continuous g) {ag bg : ℝ} (hag : 0 ≤ ag) (hbg : 0 ≤ bg)
    (hg_bound : ∀ y : ℝ, |g y| ≤ ag + bg * |y|)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ))
    {af bf : ℝ} (haf : 0 ≤ af) (hbf : 0 ≤ bf)
    (hf_bound : ∀ t ∈ Set.Icc 0 T, ∀ y v : ℝ, |f t y v| ≤ af + bf * |y|)
    (G : Fin N → ℝ → ℝ → ℝ → ℝ)
    (hG_cont : ∀ i : Fin N, ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G i q.1 q.2.1 q.2.2)
      (Set.Icc (p.t i.succ.castSucc) (p.s i.succ) ×ˢ Set.univ ×ˢ Set.univ))
    {aG bG : ℝ} (haG : 0 ≤ aG) (hbG : 0 ≤ bG)
    (hG_bound : ∀ i : Fin N, ∀ t ∈ Set.Icc (p.t i.succ.castSucc) (p.s i.succ),
      ∀ y v : ℝ, |G i t y v| ≤ aG + bG * (|y| + |v|))
    (huniq : HasUniqueImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M
      (nemytskiiG g hg_cont hag hbg hg_bound)
      (nemytskiiF p f hf_cont haf hbf hf_bound)
      (nemytskiiImpulse p G hG_cont haG hbG hG_bound)) :
    IsApproxControllableImpulsive heatSemigroup.toStronglyContinuousSemigroup
      (controlOp θ hθ.measurableSet) p r M
      (nemytskiiG g hg_cont hag hbg hg_bound)
      (nemytskiiF p f hf_cont haf hbf hf_bound)
      (nemytskiiImpulse p G hG_cont haG hbG hG_bound) :=
  heatImpulsive_approxControllable hθ p hr M
    (nemytskiiG g hg_cont hag hbg hg_bound)
    (nemytskiiF p f hf_cont haf hbf hf_bound)
    (nemytskiiImpulse p G hG_cont haG hbG hG_bound)
    huniq hM_meas hM_bound
    (continuous_nemytskiiG g hg_cont hag hbg hg_bound)
    (fun _ _ hω hu ↦
      aestronglyMeasurable_nemytskiiF_comp p f hf_cont haf hbf hf_bound hr.le hω hu)
    ⟨fun ξ ↦ bf * ξ + af * Real.sqrt Real.pi,
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn,
      fun t _ z v ↦ norm_nemytskiiF_le p f hf_cont haf hbf hf_bound t z v⟩

end NemytskiiAndPDE

/-! ### 4. Concrete Lemma 3.2 linear steering and intended-domain `HeatState` witnesses -/

section ExamplesAndWitness

/-- The interior control region `θ = (π / 4, π)` satisfies `IsControlRegion`. -/
theorem exampleTheta_isControlRegion : IsControlRegion (Set.Ioo (Real.pi / 4) Real.pi) :=
  (isControlRegion_def _).mpr
    ⟨fun _ hx ↦ ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩,
      ⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      isOpen_Ioo.preimage continuous_subtype_val⟩

/-- Almost-everywhere identification of `√(π / 2) • sineBasis 0` with `x ↦ sin x` on `(0, π)`. -/
theorem exampleTarget_ae_eq :
    ⇑(Real.sqrt (Real.pi / 2) • sineBasis 0) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ Real.sin x := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (Real.pi / 2)) (sineBasis 0),
    sineBasis_ae_eq 0] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hnorm : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hmul, Real.sqrt_one]
  have h1 : (((0 + 1 : ℕ) : ℝ) * x) = x := by norm_num
  rw [h1, ← mul_assoc, hnorm, one_mul]

/-- Concrete Lemma 3.2 witness: approximate controllability of the linear heat equation on
`[π - 7π / 8, π]` with proper open control region `θ = (π / 4, π)`. -/
theorem exampleLinear_approxControllable :
    IsApproxControllableLinearOn heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      (Real.pi - 7 * Real.pi / 8) Real.pi :=
  heatLinear_approxControllableOn exampleTheta_isControlRegion
    (by positivity) (by linarith [Real.pi_pos])

/-- Concrete Lemma 3.2 witness: Tikhonov steering convergence `y_α^l(π) → sin` in `L²(0, π)` as
`α → 0⁺` for the linear heat equation with `T = π`, `l = 7π / 8`, `θ = (π / 4, π)`, and
`y₀ = 0`. -/
theorem exampleLinear_tendsto_steering :
    let θ : Set ℝ := Set.Ioo (Real.pi / 4) Real.pi
    let l : ℝ := 7 * Real.pi / 8
    let T : ℝ := Real.pi
    let ω₁ : HeatState := Real.sqrt (Real.pi / 2) • sineBasis 0
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α
        then linearMildSolution heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ exampleTheta_isControlRegion.measurableSet) (T - l) 0
          (heatSteeringControl θ exampleTheta_isControlRegion l T hα 0 ω₁) T
        else ω₁)
      (𝓝[>] 0) (𝓝 ω₁) :=
  tendsto_heatLinear_steering exampleTheta_isControlRegion (by positivity)
    (by linarith [Real.pi_pos]) 0 (Real.sqrt (Real.pi / 2) • sineBasis 0)

/-- Concrete Lemma 3.2 witness: exact steering residual formula at `α = 1 / 10 ^ 3` for the
linear heat equation with `T = π`, `l = 7π / 8`, `θ = (π / 4, π)`, `y₀ = 0`, and
`ω₁(x) = sin x`. -/
theorem exampleLinear_steering_at_alpha :
    let θ : Set ℝ := Set.Ioo (Real.pi / 4) Real.pi
    let l : ℝ := 7 * Real.pi / 8
    let T : ℝ := Real.pi
    let ω₁ : HeatState := Real.sqrt (Real.pi / 2) • sineBasis 0
    linearMildSolution heatSemigroup.toStronglyContinuousSemigroup
        (controlOp θ exampleTheta_isControlRegion.measurableSet) (T - l) 0
        (heatSteeringControl θ exampleTheta_isControlRegion l T
          (by norm_num : (0 : ℝ) < 1 / 10 ^ 3) 0 ω₁) T - ω₁ =
      -errorApprox
        (abstractControlMap heatSemigroup.toStronglyContinuousSemigroup
          (controlOp θ exampleTheta_isControlRegion.measurableSet) (T - l) T)
        (by norm_num : (0 : ℝ) < 1 / 10 ^ 3) ω₁ := by
  dsimp only
  rw [heatLinear_steering_eq, ContinuousLinearMap.map_zero, sub_zero]
  abel

private noncomputable def witnessG1 : HeatState → HeatState :=
  nemytskiiG Real.sin Real.continuous_sin zero_le_one le_rfl
    (fun y ↦ by simpa using Real.abs_sin_le_one y)

private noncomputable def witnessF1 : ℝ → HeatState → HeatState → HeatState :=
  nemytskiiF witnessPartition (fun _ y _ ↦ Real.sin y)
    (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
    (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y)

private noncomputable def witnessImp1 : Fin 1 → ℝ → HeatState → HeatState → HeatState :=
  nemytskiiImpulse witnessPartition (fun _ _ _ _ ↦ (1 : ℝ))
    (fun _ ↦ continuousOn_const) zero_le_one le_rfl (fun _ _ _ _ _ ↦ by norm_num)

private lemma witnessImp1_eq_const {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (z v : HeatState) :
    witnessImp1 0 t z v = Lp.const 2 mu0Pi 1 := by
  refine Lp.ext ?_
  have ht' : t ∈ Set.Icc (witnessPartition.t (Fin.castSucc (Fin.succ 0)))
      (witnessPartition.s (Fin.succ 0)) := ht
  exact (nemytskiiImpulse_ae witnessPartition (fun _ _ _ _ ↦ (1 : ℝ))
    (fun _ ↦ continuousOn_const) zero_le_one le_rfl (fun _ _ _ _ _ ↦ by norm_num)
    (0 : Fin 1) ht' z v).trans (Lp.coeFn_const 2 mu0Pi 1).symm

private noncomputable def heatWitnessForcing (u φ : ℝ → HeatState) (s : ℝ) : HeatState :=
  controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet (u s) +
    memoryDelayForcing (fun _ _ ↦ 1) witnessG1 witnessF1 (1 / 2) φ u s

private noncomputable def heatWitnessHExt (h : ℝ → HeatState) (τ : ℝ) : HeatState :=
  if τ ≤ 0 then h τ else h 0

private noncomputable def heatWitnessω₀ (h u : ℝ → HeatState) (τ : ℝ) : HeatState :=
  heatSemigroup.toStronglyContinuousSemigroup.realOperator τ (h 0) +
    ∫ s in Set.Ioc 0 τ,
      heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - s)
        (heatWitnessForcing u (heatWitnessHExt h) s)

private noncomputable def heatWitnessω₁ (h u : ℝ → HeatState) (τ : ℝ) : HeatState :=
  if τ ≤ 0 then h τ else if τ ≤ 1 / 2 then heatWitnessω₀ h u τ else Lp.const 2 mu0Pi 1

private noncomputable def heatWitnessω₂Mid (h u : ℝ → HeatState) (τ : ℝ) : HeatState :=
  heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - 1) (Lp.const 2 mu0Pi 1) +
    ∫ s in Set.Ioc 1 τ,
      heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - s)
        (heatWitnessForcing u (heatWitnessω₁ h u) s)

private noncomputable def heatWitnessω₂ (h u : ℝ → HeatState) (τ : ℝ) : HeatState :=
  if τ ≤ 1 then heatWitnessω₁ h u τ else heatWitnessω₂Mid h u τ

private noncomputable def heatWitnessωTail (h u : ℝ → HeatState) (τ : ℝ) : HeatState :=
  heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - 1) (Lp.const 2 mu0Pi 1) +
    ∫ s in Set.Ioc 1 τ,
      heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - s)
        (heatWitnessForcing u (heatWitnessω₂ h u) s)

/-- Explicit method-of-steps mild solution `ω : ℝ → HeatState` for the concrete `N = 1`,
`T = 2`, `r = 1/2` impulsive semilinear heat witness on `HeatState = L²(0, π)`. -/
def heatWitnessSol (h u : ℝ → HeatState) (t : ℝ) : HeatState :=
  if t ≤ 1 then heatWitnessω₁ h u t else heatWitnessωTail h u t

private lemma witnessG1_cont : Continuous witnessG1 :=
  continuous_nemytskiiG Real.sin Real.continuous_sin zero_le_one le_rfl
    (fun y ↦ by simpa using Real.abs_sin_le_one y)

private lemma integrableOn_heatWitnessForcing {u φ : ℝ → HeatState}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 2)))
    (hφ : IsPiecewiseContinuousOn φ (-(1 / 2 : ℝ)) 2) :
    IntegrableOn (heatWitnessForcing u φ) (Set.Ioc 0 2) volume := by
  let B := controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet
  have hu1 : IntegrableOn u (Set.Ioc 0 2) volume :=
    memLp_one_iff_integrable.mp (hu.mono_exponent one_le_two)
  have hBu : IntegrableOn (fun s ↦ B (u s)) (Set.Ioc 0 2) volume := B.integrable_comp hu1
  have hmem : IntegrableOn (fun s ↦ ∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (φ (m - 1 / 2)))
      (Set.Ioc 0 2) volume :=
    (integrableOn_memory_of_bounded (by norm_num : (0 : ℝ) ≤ 1 / 2)
      aestronglyMeasurable_const ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩
      witnessG1_cont hφ).1
  have hf_meas : AEStronglyMeasurable (fun s ↦ witnessF1 s (φ (s - 1 / 2)) (u s))
      (volume.restrict (Set.Ioc 0 2)) :=
    aestronglyMeasurable_nemytskiiF_comp_Ioc witnessPartition (fun _ y _ ↦ Real.sin y)
      (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
      (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y) (by norm_num) hφ hu
  have hf_int : IntegrableOn (fun s ↦ witnessF1 s (φ (s - 1 / 2)) (u s)) (Set.Ioc 0 2) volume :=
    Integrable.of_bound hf_meas (Real.sqrt Real.pi) (Eventually.of_forall fun s ↦ by
      dsimp only [witnessF1]
      simpa using norm_nemytskiiF_le witnessPartition (fun _ y _ ↦ Real.sin y)
        (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
        (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y) s (φ (s - 1 / 2)) (u s))
  exact hBu.add (hmem.add hf_int)

private lemma continuousOn_heatWitnessDuhamel (a b : ℝ) (z : HeatState)
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 2)
    {u φ : ℝ → HeatState} (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 2)))
    (hφ : IsPiecewiseContinuousOn φ (-(1 / 2 : ℝ)) 2) :
    ContinuousOn
      (fun τ ↦ heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - a) z +
        ∫ s in Set.Ioc a τ,
          heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - s)
            (heatWitnessForcing u φ s))
      (Set.Icc a b) :=
  continuousOn_duhamel_integral heatSemigroup.toStronglyContinuousSemigroup hab z
    ((integrableOn_heatWitnessForcing hu hφ).mono_set (Set.Ioc_subset_Ioc ha hb))

private lemma isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc_heat
    {φ ψ : ℝ → HeatState} {a b : ℝ} (hφ : ContinuousOn φ (Set.Icc a b))
    (heq : Set.EqOn ψ φ (Set.Ioc a b)) : IsPiecewiseContinuousOn ψ a b := by
  have hS : Set.Icc a b \ (({a} : Finset ℝ) : Set ℝ) = Set.Ioc a b := by
    ext t
    simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hat, htb⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hat (Ne.symm hne), htb⟩,
      fun ⟨hat, htb⟩ ↦ ⟨⟨hat.le, htb⟩, hat.ne'⟩⟩
  have hcont : ContinuousOn ψ (Set.Icc a b \ (({a} : Finset ℝ) : Set ℝ)) :=
    hS ▸ (hφ.mono Set.Ioc_subset_Icc_self).congr heq
  refine ⟨{a}, hcont, fun t ht ↦ ?_, fun t ht ↦ ⟨φ t, ?_⟩⟩
  · refine ⟨ψ t, (hcont t ⟨⟨ht.1.le, ht.2⟩, by simp [ht.1.ne']⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Iio t)
        ((isOpen_Ioi.inter ({a} : Finset ℝ).finite_toSet.isClosed.isOpen_compl).mem_nhds
          ⟨ht.1, by simp [ht.1.ne']⟩))
        fun _ ⟨hst, hsa, hs_not⟩ ↦ ⟨⟨hsa.le, hst.le.trans ht.2⟩, hs_not⟩))⟩
  · refine ((hφ t ⟨ht.1, ht.2.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds ht.2))
        fun _ hs ↦ ⟨ht.1.trans hs.1.le, hs.2.le⟩))).congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds ht.2)] with s hs
    exact (heq ⟨ht.1.trans_lt hs.1, hs.2.le⟩).symm

private lemma heatWitnessSol_isMild (h : ℝ → HeatState) (hh : IsPiecewiseHistory h (1 / 2))
    (u : ℝ → HeatState) (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 2))) :
    IsImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      witnessPartition (1 / 2) (fun _ _ ↦ 1) witnessG1 witnessF1 witnessImp1 h u
      (heatWitnessSol h u) := by
  have hh_ext_pw : IsPiecewiseContinuousOn (heatWitnessHExt h) (-(1 / 2 : ℝ)) 2 :=
    (hh.congr (fun τ hτ ↦ by simp [heatWitnessHExt, hτ.2])).piecewise_join (by norm_num)
      (by norm_num) (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc_heat
        (continuousOn_const (c := h 0)) fun τ hτ ↦ by simp [heatWitnessHExt, not_le.mpr hτ.1])
  have hω₀_cont : ContinuousOn (heatWitnessω₀ h u) (Set.Icc 0 (1 / 2)) := by
    change ContinuousOn (fun τ ↦ heatSemigroup.toStronglyContinuousSemigroup.realOperator τ (h 0) +
      ∫ s in Set.Ioc 0 τ, heatSemigroup.toStronglyContinuousSemigroup.realOperator (τ - s)
        (heatWitnessForcing u (heatWitnessHExt h) s)) (Set.Icc 0 (1 / 2))
    simpa only [sub_zero] using continuousOn_heatWitnessDuhamel 0 (1 / 2) (h 0) (by norm_num)
      le_rfl (by norm_num) hu hh_ext_pw
  have hω₀_zero : heatWitnessω₀ h u 0 = h 0 := by
    simp [heatWitnessω₀]
  have hω₁_pw : IsPiecewiseContinuousOn (heatWitnessω₁ h u) (-(1 / 2 : ℝ)) 2 :=
    (hh.congr fun τ hτ ↦ by simp [heatWitnessω₁, hτ.2]).piecewise_join (by norm_num) (by norm_num)
      (((ContinuousOn.isPiecewiseContinuousOn hω₀_cont).congr fun τ hτ ↦ by
        rcases hτ.1.eq_or_lt with rfl | _
        · simp [heatWitnessω₁, hω₀_zero]
        · dsimp only [heatWitnessω₁]; split_ifs <;> first | rfl | linarith [hτ.2]).piecewise_join
        (by norm_num) (by norm_num)
        (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc_heat
          (continuousOn_const (c := Lp.const 2 mu0Pi 1))
          fun τ hτ ↦ by
            dsimp only [heatWitnessω₁]
            split_ifs <;> first | rfl | linarith [hτ.1]))
  have hω₂_cont : ContinuousOn (heatWitnessω₂Mid h u) (Set.Icc 1 2) :=
    continuousOn_heatWitnessDuhamel 1 2 (Lp.const 2 mu0Pi 1) (by norm_num) (by norm_num)
      le_rfl hu hω₁_pw
  have hω₂_pw : IsPiecewiseContinuousOn (heatWitnessω₂ h u) (-(1 / 2 : ℝ)) 2 :=
    ((hω₁_pw.mono le_rfl (by norm_num)).congr fun τ hτ ↦ by
        simp [heatWitnessω₂, hτ.2]).piecewise_join (by norm_num) (by norm_num)
      (isPiecewiseContinuousOn_of_continuousOn_eqOn_Ioc_heat hω₂_cont
        fun τ hτ ↦ by simp [heatWitnessω₂, not_le.mpr hτ.1])
  have hω_tail_cont : ContinuousOn (heatWitnessωTail h u) (Set.Icc 1 2) :=
    continuousOn_heatWitnessDuhamel 1 2 (Lp.const 2 mu0Pi 1) (by norm_num) (by norm_num)
      le_rfl hu hω₂_pw
  have hω_le1 : ∀ τ ≤ (1 : ℝ), heatWitnessSol h u τ = heatWitnessω₁ h u τ :=
    fun τ hτ ↦ by simp [heatWitnessSol, hτ]
  have hω_gt1 : ∀ τ > (1 : ℝ), heatWitnessSol h u τ = heatWitnessωTail h u τ :=
    fun τ hτ ↦ by simp [heatWitnessSol, not_le.mpr hτ]
  have hω_eq_ω₀ : Set.EqOn (heatWitnessSol h u) (heatWitnessω₀ h u) (Set.Icc 0 (1 / 2)) :=
    fun τ hτ ↦ by
      rw [hω_le1 τ (hτ.2.trans (by norm_num))]
      rcases hτ.1.eq_or_lt with rfl | _
      · simp [heatWitnessω₁, hω₀_zero]
      · dsimp only [heatWitnessω₁]; split_ifs <;> first | rfl | linarith [hτ.2]
  have hω_eq_ω₂ : Set.EqOn (heatWitnessSol h u) (heatWitnessω₂ h u) (Set.Icc (-(1 / 2)) (3 / 2)) :=
    fun τ hτ ↦ by
      rcases le_or_gt τ 1 with h1 | h1
      · simp [hω_le1 τ h1, heatWitnessω₂, h1]
      · have hF_eq : ∀ s ∈ Set.Ioc 1 τ,
            heatWitnessForcing u (heatWitnessω₂ h u) s =
              heatWitnessForcing u (heatWitnessω₁ h u) s := fun s hs ↦ by
          dsimp only [heatWitnessForcing]
          congr 1
          rw [memoryDelayForcing_apply, memoryDelayForcing_apply,
            show (∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessω₂ h u (m - 1 / 2))) =
                ∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessω₁ h u (m - 1 / 2)) from
              setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
                dsimp only [heatWitnessω₂]
                split_ifs <;> first | rfl | linarith [hm.2, hs.2, hτ.2]]
          dsimp only [heatWitnessω₂]; split_ifs <;> first | rfl | linarith [hs.2, hτ.2]
        rw [heatWitnessω₂, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr h1)),
          hω_gt1 τ h1, heatWitnessωTail, heatWitnessω₂Mid]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ (hF_eq s hs)
  have htp : witnessPartition.t ((0 : Fin 1).succ.castSucc) = 1 / 2 := rfl
  have htraj : IsImpulsiveTrajectory witnessPartition (1 / 2) (heatWitnessSol h u) := by
    have hpts : (Finset.image (fun i : Fin 1 ↦ witnessPartition.t i.succ.castSucc)
        Finset.univ : Set ℝ) = {1 / 2} := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, Fin.eq_zero i, htp], fun hx ↦ ⟨0, by rw [htp, hx]⟩⟩
    refine ⟨hh.congr (fun τ hτ ↦ by simp [hω_le1 τ (hτ.2.trans zero_le_one), heatWitnessω₁, hτ.2]),
      ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hpts]; intro x hx
      rcases (show x ≠ 1 / 2 from fun h0 ↦ hx.2 (by simp [h0])).lt_or_gt with hlt | hgt
      · exact (((hω₀_cont x ⟨hx.1.1, hlt.le⟩).congr (fun y hy ↦ hω_eq_ω₀ hy)
          (hω_eq_ω₀ ⟨hx.1.1, hlt.le⟩)).mono (fun y hy ↦ ⟨hy.1.1.1, hy.2.le⟩ :
            (Set.Icc (0 : ℝ) 2 \ {1 / 2}) ∩ Set.Iio (1 / 2) ⊆ Set.Icc 0 (1 / 2))).mono_left
          (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt))))
      · let tailFn : ℝ → HeatState :=
          fun τ ↦ if τ ≤ 1 then Lp.const 2 mu0Pi 1 else heatWitnessωTail h u τ
        have h1 : ContinuousOn tailFn (Set.Icc (1 / 2) 1) :=
          (continuousOn_const (c := Lp.const 2 mu0Pi 1)).congr fun y hy ↦ by
            dsimp only [tailFn]; split_ifs <;> first | rfl | linarith [hy.2]
        have h2 : ContinuousOn tailFn (Set.Icc 1 2) := hω_tail_cont.congr fun y hy ↦ by
          rcases hy.1.eq_or_lt with rfl | _
          · simp [tailFn, heatWitnessωTail]
          · dsimp only [tailFn]; split_ifs <;> first | rfl | linarith
        have htail_cont : ContinuousOn tailFn (Set.Icc (1 / 2) 2) := by
          simpa only [Set.Icc_union_Icc_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
            (by norm_num : (1 : ℝ) ≤ 2)] using h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        have hEq_tail : Set.EqOn (heatWitnessSol h u) tailFn (Set.Ioc (1 / 2) 2) := fun y hy ↦ by
          rcases le_or_gt y 1 with hy1 | hy1
          · rw [hω_le1 y hy1]; dsimp only [heatWitnessω₁, tailFn]
            split_ifs <;> first | rfl | linarith [hy.1]
          · rw [hω_gt1 y hy1]; dsimp only [tailFn]; split_ifs <;> first | rfl | linarith
        exact (((htail_cont x ⟨hgt.le, hx.1.2⟩).mono (fun y hy ↦ ⟨hy.2.le, hy.1.1.2⟩ :
            (Set.Icc (0 : ℝ) 2 \ {1 / 2}) ∩ Set.Ioi (1 / 2) ⊆ Set.Icc (1 / 2) 2)).congr
          (fun y hy ↦ hEq_tail ⟨hy.2, hy.1.1.2⟩) (hEq_tail ⟨hgt, hx.1.2⟩)).mono_left
          (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt))))
    · rw [Fin.eq_zero i, htp]
      have hnb : Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi 0 ∈ 𝓝[<] (1 / 2 : ℝ) :=
        inter_mem_nhdsWithin (Set.Iio (1 / 2)) (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hlim := (hω₀_cont (1 / 2) ⟨by norm_num, le_rfl⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (Filter.mem_of_superset hnb fun s hs ↦ ⟨hs.2.le, hs.1.le⟩))
      rw [← hω_eq_ω₀ ⟨by norm_num, le_rfl⟩] at hlim
      exact hlim.congr'
        (by filter_upwards [hnb] with s hs; exact (hω_eq_ω₀ ⟨hs.2.le, hs.1.le⟩).symm)
    · rw [Fin.eq_zero i, htp]
      refine ⟨Lp.const 2 mu0Pi 1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi (1 / 2))
        (isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s hs
      rw [hω_le1 s hs.2.le]
      dsimp only [heatWitnessω₁]
      split_ifs <;> first | rfl | linarith [Set.mem_Ioi.mp hs.1]
  refine (isImpulsiveMildSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨htraj, fun t ht ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · simp [hω_le1 t (ht.2.trans zero_le_one), heatWitnessω₁, ht.2]
  · have ht12 : t ∈ Set.Icc 0 (1 / 2 : ℝ) := ht
    rw [hω_eq_ω₀ ht12, heatWitnessω₀]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ ?_
    dsimp only [heatWitnessForcing]
    congr 1
    rw [memoryDelayForcing_apply, memoryDelayForcing_apply,
      show (∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessSol h u (m - 1 / 2))) =
          ∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessHExt h (m - 1 / 2)) from
        setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
          rw [hω_le1 (m - 1 / 2) (by linarith [hm.2, hs.2, ht12.2])]
          dsimp only [heatWitnessω₁, heatWitnessHExt]
          split_ifs <;> first | rfl | linarith [hm.2, hs.2, ht12.2],
      hω_le1 (s - 1 / 2) (by linarith [hs.2, ht12.2])]
    dsimp only [heatWitnessω₁, heatWitnessHExt]
    split_ifs <;> first | rfl | linarith [hs.2, ht12.2]
  · obtain rfl := Fin.eq_zero i
    have ht_mem : t ∈ Set.Ioc (1 / 2 : ℝ) 1 := ht
    rw [hω_le1 t ht_mem.2, witnessImp1_eq_const (Set.Ioc_subset_Icc_self ht_mem)]
    dsimp only [heatWitnessω₁]
    split_ifs <;> first | rfl | linarith [ht_mem.1]
  · obtain rfl := Fin.eq_zero i
    have hs1 : witnessPartition.s (Fin.succ 0) = 1 := rfl
    have ht_mem : t ∈ Set.Ioc (1 : ℝ) 2 := ht
    rw [hs1, hω_gt1 t ht_mem.1, witnessImp1_eq_const ⟨by norm_num, le_rfl⟩, heatWitnessωTail]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ congrArg _ ?_
    dsimp only [heatWitnessForcing]
    congr 1
    rw [memoryDelayForcing_apply, memoryDelayForcing_apply,
      show (∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessSol h u (m - 1 / 2))) =
          ∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (heatWitnessω₂ h u (m - 1 / 2)) from
        setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
          rw [hω_eq_ω₂ ⟨by linarith [hm.1], by linarith [hm.2, hs.2, ht_mem.2]⟩],
      hω_eq_ω₂ ⟨by linarith [hs.1], by linarith [hs.2, ht_mem.2]⟩]

private lemma heatWitness_step_integrand {u ω₁ ω₂ : ℝ → HeatState} (x : ℝ)
    (hprev : ∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (x - 1 / 2), ω₁ y = ω₂ y)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 x) :
    heatSemigroup.toStronglyContinuousSemigroup.realOperator (x - s)
        (controlOp (Set.Ioo (Real.pi / 4) Real.pi)
            exampleTheta_isControlRegion.measurableSet (u s) +
          memoryDelayForcing (fun _ _ ↦ 1) witnessG1 witnessF1 (1 / 2) ω₁ u s) =
      heatSemigroup.toStronglyContinuousSemigroup.realOperator (x - s)
        (controlOp (Set.Ioo (Real.pi / 4) Real.pi)
            exampleTheta_isControlRegion.measurableSet (u s) +
          memoryDelayForcing (fun _ _ ↦ 1) witnessG1 witnessF1 (1 / 2) ω₂ u s) := by
  congr 2
  rw [memoryDelayForcing_apply, memoryDelayForcing_apply,
    show (∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (ω₁ (m - 1 / 2))) =
        ∫ m in Set.Ioc 0 s, (1 : ℝ) • witnessG1 (ω₂ (m - 1 / 2)) from
      setIntegral_congr_fun measurableSet_Ioc fun m hm ↦ by
        rw [hprev (m - 1 / 2) ⟨by linarith [hm.1], by linarith [hm.2, hs.2]⟩],
    hprev (s - 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩]

private lemma heatWitness_unique (h : ℝ → HeatState) (u : ℝ → HeatState)
    {ω₁ ω₂ : ℝ → HeatState}
    (h1 : IsImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      witnessPartition (1 / 2) (fun _ _ ↦ 1) witnessG1 witnessF1 witnessImp1 h u ω₁)
    (h2 : IsImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      witnessPartition (1 / 2) (fun _ _ ↦ 1) witnessG1 witnessF1 witnessImp1 h u ω₂) :
    Set.EqOn ω₁ ω₂ (Set.Icc (-(1 / 2 : ℝ)) 2) := by
  have step0 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) 0, ω₁ x = ω₂ x :=
    fun x hx ↦ (h1.2.1 x hx).trans (h2.2.1 x hx).symm
  have step1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ω₁ x = ω₂ x := fun x hx ↦ by
    have hx' : x ∈ Set.Icc 0 (witnessPartition.t (Fin.succ 0)) := hx
    rw [h1.2.2.1 x hx', h2.2.2.1 x hx']
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      heatWitness_step_integrand x (fun y hy ↦ step0 y ⟨hy.1, by linarith [hy.2, hx.2]⟩) hs
  have step012 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) 1, ω₁ x = ω₂ x := fun x hx ↦ by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact step0 x ⟨hx.1, hx0⟩
    · rcases le_or_gt x (1 / 2) with hx12 | hx12
      · exact step1 x ⟨hx0.le, hx12⟩
      · have hx' : x ∈ Set.Ioc (witnessPartition.t (Fin.castSucc (Fin.succ 0)))
            (witnessPartition.s (Fin.succ 0)) := ⟨hx12, hx.2⟩
        rw [h1.2.2.2.1 0 x hx', h2.2.2.2.1 0 x hx',
          witnessImp1_eq_const ⟨hx12.le, hx.2⟩, witnessImp1_eq_const ⟨hx12.le, hx.2⟩]
  have step_tail : ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      (∀ y ∈ Set.Icc (-(1 / 2) : ℝ) (x - 1 / 2), ω₁ y = ω₂ y) → ω₁ x = ω₂ x :=
    fun x hx hprev ↦ by
      have hs1 : witnessPartition.s (Fin.succ 0) = 1 := rfl
      have hx' : x ∈ Set.Ioc (witnessPartition.s (Fin.succ 0))
          (witnessPartition.t (Fin.succ (Fin.succ 0))) := hx
      rw [h1.2.2.2.2 0 x hx', h2.2.2.2.2 0 x hx', hs1,
        witnessImp1_eq_const ⟨by norm_num, le_rfl⟩, witnessImp1_eq_const ⟨by norm_num, le_rfl⟩]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        heatWitness_step_integrand x hprev ⟨by linarith [hs.1], hs.2⟩
  have step0123 : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (3 / 2), ω₁ x = ω₂ x := fun x hx ↦
    (le_or_gt x 1).elim (fun h1' ↦ step012 x ⟨hx.1, h1'⟩) fun h1' ↦
      step_tail x ⟨h1', hx.2.trans (by norm_num)⟩
        fun y hy ↦ step012 y ⟨hy.1, by linarith [hy.2, hx.2]⟩
  intro t ht
  exact (le_or_gt t (3 / 2)).elim (fun ht32 ↦ step0123 t ⟨ht.1, ht32⟩) fun ht32 ↦
    step_tail t ⟨by linarith [ht32], ht.2⟩
      fun y hy ↦ step0123 y ⟨hy.1, by linarith [hy.2, ht.2]⟩

/-- Every function continuous on `[-r, 0]` is a piecewise continuous history
(`IsPiecewiseHistory`). -/
theorem ContinuousOn.isPiecewiseHistory {X : Type*} [TopologicalSpace X]
    {φ : ℝ → X} {r : ℝ} (hφ : ContinuousOn φ (Set.Icc (-r) 0)) : IsPiecewiseHistory φ r :=
  ContinuousOn.isPiecewiseContinuousOn hφ

/-- Concrete history witness on `HeatState`: the zero history is piecewise continuous on
`[-1/2, 0]`. -/
theorem exampleZeroHistory_isPiecewiseHistory :
    IsPiecewiseHistory (0 : ℝ → HeatState) (1 / 2) :=
  ContinuousOn.isPiecewiseHistory (continuousOn_const (c := (0 : HeatState)))

/-- Concrete mild-solution witness on `HeatState`: `heatWitnessSol 0 0` is an impulsive mild
solution on `[-1/2, 2]` for `θ = (π / 4, π)`, `p = witnessPartition`, `r = 1 / 2`, `M = 1`,
`g = sin`, `f(t, y, v) = sin y`, and `G = 1`. -/
theorem heatWitnessSol_zero_isImpulsiveMildSolution :
    IsImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      witnessPartition (1 / 2) (fun _ _ ↦ 1)
      (nemytskiiG Real.sin Real.continuous_sin zero_le_one le_rfl
        (fun y ↦ by simpa using Real.abs_sin_le_one y))
      (nemytskiiF witnessPartition (fun _ y _ ↦ Real.sin y)
        (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
        (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y))
      (nemytskiiImpulse witnessPartition (fun _ _ _ _ ↦ (1 : ℝ))
        (fun _ ↦ continuousOn_const) zero_le_one le_rfl (fun _ _ _ _ _ ↦ by norm_num))
      0 0 (heatWitnessSol 0 0) :=
  heatWitnessSol_isMild 0 exampleZeroHistory_isPiecewiseHistory 0 MemLp.zero

/-- Concrete trajectory witness on `HeatState`: `heatWitnessSol 0 0` belongs to
`mathcal{PC}([-1/2, 2]; L²(0, π))`. -/
theorem heatWitnessSol_zero_isImpulsiveTrajectory :
    IsImpulsiveTrajectory witnessPartition (1 / 2) (heatWitnessSol 0 0) :=
  heatWitnessSol_zero_isImpulsiveMildSolution.1

/-- Intended-domain `HeatState` non-vacuity witness: all hypotheses of `heatPDE_approxControllable`
hold jointly on `HeatState = L²(0, π)` for `θ = (π / 4, π)`, `p = witnessPartition` (`N = 1`,
`T = 2`), `r = 1 / 2`, `M = 1`, `g(y) = sin y`, `f(t, y, v) = sin y`, and `G = 1`, yielding a
unique mild solution and approximate controllability on `[0, 2]`. -/
theorem exists_heatPDE_approxControllable_witness :
    let hθ := exampleTheta_isControlRegion
    let M : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g₁ := nemytskiiG Real.sin Real.continuous_sin zero_le_one le_rfl
      (fun y ↦ by simpa using Real.abs_sin_le_one y)
    let f₁ := nemytskiiF witnessPartition (fun _ y _ ↦ Real.sin y)
      (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
      (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y)
    let G₁ := nemytskiiImpulse witnessPartition (fun _ _ _ _ ↦ (1 : ℝ))
      (fun _ ↦ continuousOn_const) zero_le_one le_rfl (fun _ _ _ _ _ ↦ by norm_num)
    HasUniqueImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
        (controlOp (Set.Ioo (Real.pi / 4) Real.pi) hθ.measurableSet)
        witnessPartition (1 / 2) M g₁ f₁ G₁ ∧
      IsApproxControllableImpulsive heatSemigroup.toStronglyContinuousSemigroup
        (controlOp (Set.Ioo (Real.pi / 4) Real.pi) hθ.measurableSet)
        witnessPartition (1 / 2) M g₁ f₁ G₁ := by
  have huniq : HasUniqueImpulsiveMildSolution heatSemigroup.toStronglyContinuousSemigroup
      (controlOp (Set.Ioo (Real.pi / 4) Real.pi) exampleTheta_isControlRegion.measurableSet)
      witnessPartition (1 / 2) (fun _ _ ↦ 1) witnessG1 witnessF1 witnessImp1 :=
    fun h hh u hu ↦
      ⟨⟨heatWitnessSol h u, heatWitnessSol_isMild h hh u hu⟩,
        fun _ _ h1 h2 ↦ heatWitness_unique h u h1 h2⟩
  refine ⟨huniq, heatPDE_approxControllable exampleTheta_isControlRegion witnessPartition
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ ↦ 1) aestronglyMeasurable_const
    ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩ Real.sin Real.continuous_sin zero_le_one le_rfl
    (fun y ↦ by simpa using Real.abs_sin_le_one y) (fun _ y _ ↦ Real.sin y)
    (Continuous.continuousOn (by fun_prop)) zero_le_one le_rfl
    (fun _ _ y _ ↦ by simpa using Real.abs_sin_le_one y) (fun _ _ _ _ ↦ 1)
    (fun _ ↦ continuousOn_const) zero_le_one le_rfl (fun _ _ _ _ _ ↦ by norm_num) huniq⟩

end ExamplesAndWitness

end Papers.arxiv_2008_02094

end
