module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2012_03222.LaplaceSum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.IntermediateValue

/-! # Core Definitions, Block-Event Decomposition, and Parameter Choices

This module defines the paper's core objects on canonical stationary Gaussian and Gaussian-tail
carriers, and proves the deterministic path, interval, event, stationarity, and parameter-choice
lemmas used in the proof of the last-exit limit theorem:

- `lastExitTime`: the last exit time $T(\varepsilon) = \sup\{t : Y(t) = \varepsilon t\}$, its
  continuous-trajectory level-crossing equivalences, and its exact pointwise rescaling law.
- `HasLocalCovExpansion` and `HasLogCovDecay`: the local covariance expansion at zero and
  logarithmic decay at infinity, together with their consequences and unit-scale rescaling.
- `longInterval`, `shortInterval`, `indexSetI1`, `indexSetI2`, `indexSetI3`, and explicit finite
  integer intervals `finsetI1`, `finsetI2`, `finsetI3`, together with pairwise separation and
  covering inclusions.
- `blockMaxLong`, `blockMaxShort`, `eventE1`, `eventE2`, `eventE3`, `eventE4`, the deterministic
  event sandwich on continuous paths, and the stationarity reduction bounding
  $\mathbb{P}(E_1) - \mathbb{P}(E_2)$.
- Closed-form parameter functions `sParam`, `δSqParam`, `δParam` (with `δParam_def`), `hParam`,
  `qParam`, `wParam`, `ℓParam`, and `RParam` satisfying all asymptotic parameter requirements
  simultaneously under `HasLogCovDecay`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Pointwise

public section

/-! ## Last Exit Time and Continuous-Path Characterization -/

/-- The last exit time $T(\varepsilon) = \sup\{t \in \mathbb{R} : Y(t, \omega) = \varepsilon t\}$
of a real-valued process `Y` over the linear boundary $t \mapsto \varepsilon t$. -/
@[expose] noncomputable def lastExitTime {Ω : Type*} (Y : ℝ → Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  sSup {t : ℝ | Y t ω = ε * t}

/-- Unapplied definitional equation for `lastExitTime`. -/
theorem lastExitTime_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ε : ℝ) :
    lastExitTime Y ε = fun ω ↦ sSup {t : ℝ | Y t ω = ε * t} := rfl

/-- Applied formula for `lastExitTime`. -/
@[simp, grind =]
theorem lastExitTime_apply {Ω : Type*} (Y : ℝ → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    lastExitTime Y ε ω = sSup {t : ℝ | Y t ω = ε * t} := rfl

/-- If a trajectory `Y · ω` is continuous, `{t | ε * t ≤ Y t ω}` is bounded above, `0 ≤ τ`,
and `τ < lastExitTime Y ε ω`, then the trajectory hits or exceeds the linear boundary at some
strictly later time `t > τ`. -/
theorem exists_gt_ge_of_lastExitTime_gt {Ω : Type*} {Y : ℝ → Ω → ℝ} {ε τ : ℝ} {ω : Ω}
    (hcont : Continuous (Y · ω)) (hτ : 0 ≤ τ)
    (hbdd : BddAbove {t : ℝ | ε * t ≤ Y t ω}) (hlt : τ < lastExitTime Y ε ω) :
    ∃ t > τ, ε * t ≤ Y t ω := by
  let S : Set ℝ := {t : ℝ | Y t ω = ε * t}
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : lastExitTime Y ε ω = 0 := by
      rw [lastExitTime_apply]
      change sSup S = 0
      rw [h, Real.sSup_empty]
    linarith
  have hS_bdd : BddAbove S := hbdd.mono fun t ht ↦ le_of_eq ht.symm
  have hS_closed : IsClosed S := isClosed_eq hcont (continuous_const.mul continuous_id)
  have hmem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  exact ⟨lastExitTime Y ε ω, hlt, le_of_eq hmem.symm⟩

/-- If a trajectory `Y · ω` is continuous, `{t | ε * t ≤ Y t ω}` is bounded above, and there
exists `t > τ` with `ε * t ≤ Y t ω`, then `τ < lastExitTime Y ε ω`. -/
theorem lastExitTime_gt_of_exists_gt_ge {Ω : Type*} {Y : ℝ → Ω → ℝ} {ε τ : ℝ} {ω : Ω}
    (hcont : Continuous (Y · ω))
    (hbdd : BddAbove {t : ℝ | ε * t ≤ Y t ω}) (hex : ∃ t > τ, ε * t ≤ Y t ω) :
    τ < lastExitTime Y ε ω := by
  obtain ⟨t₁, ht₁_gt, ht₁_ge⟩ := hex
  obtain ⟨M, hM⟩ := hbdd
  set t₂ : ℝ := max M t₁ + 1
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₂]; linarith [le_max_right M t₁]
  have ht₂_lt : Y t₂ ω < ε * t₂ := by
    by_contra h
    push Not at h
    have hle : t₂ ≤ M := hM h
    dsimp only [t₂] at hle
    linarith [le_max_left M t₁]
  let g : ℝ → ℝ := fun t ↦ Y t ω - ε * t
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
    (hcont.sub (continuous_const.mul continuous_id)).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g t₂) (g t₁) :=
    ⟨sub_nonpos.mpr ht₂_lt.le, sub_nonneg.mpr ht₁_ge⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' ht₁₂ hg_cont h0_mem
  have hS_bdd : BddAbove {t : ℝ | Y t ω = ε * t} :=
    ⟨M, fun t ht ↦ hM (le_of_eq ht.symm)⟩
  have ht₀_in : t₀ ∈ {t : ℝ | Y t ω = ε * t} := sub_eq_zero.mp ht₀_eq
  rw [lastExitTime_apply]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht₁_gt ht₀_mem.1) (le_csSup hS_bdd ht₀_in)

/-- Continuous-path characterization of `τ < lastExitTime Y ε ω` for `0 ≤ τ` when the
upper excursion set `{t | ε * t ≤ Y t ω}` is bounded above. -/
theorem lastExitTime_gt_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {ε τ : ℝ} {ω : Ω}
    (hcont : Continuous (Y · ω)) (hτ : 0 ≤ τ)
    (hbdd : BddAbove {t : ℝ | ε * t ≤ Y t ω}) :
    τ < lastExitTime Y ε ω ↔ ∃ t > τ, ε * t ≤ Y t ω :=
  ⟨exists_gt_ge_of_lastExitTime_gt hcont hτ hbdd, lastExitTime_gt_of_exists_gt_ge hcont hbdd⟩

/-- Continuous-path characterization of `lastExitTime Y ε ω ≤ τ` for `0 ≤ τ` when the
upper excursion set `{t | ε * t ≤ Y t ω}` is bounded above. -/
theorem lastExitTime_le_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {ε τ : ℝ} {ω : Ω}
    (hcont : Continuous (Y · ω)) (hτ : 0 ≤ τ)
    (hbdd : BddAbove {t : ℝ | ε * t ≤ Y t ω}) :
    lastExitTime Y ε ω ≤ τ ↔ ∀ t > τ, Y t ω < ε * t := by
  rw [← not_lt, lastExitTime_gt_iff hcont hτ hbdd]
  push Not
  rfl

/-- Exact pointwise rescaling identity for `lastExitTime`: under `Y(t) = v * Y₀(c * t)` with
`v ≠ 0` and `0 < c`, the last exit time satisfies
`lastExitTime Y ε ω = c⁻¹ * lastExitTime Y₀ ((ε / v) * c⁻¹) ω` for every `ω`. -/
theorem lastExitTime_rescale {Ω : Type*} (Y₀ : ℝ → Ω → ℝ) {v c : ℝ}
    (hv : v ≠ 0) (hc : 0 < c) (ε : ℝ) (ω : Ω) :
    lastExitTime (fun t ω ↦ v * Y₀ (c * t) ω) ε ω =
      c⁻¹ * lastExitTime Y₀ ((ε / v) * c⁻¹) ω := by
  rw [lastExitTime_apply, lastExitTime_apply]
  have hset :
      {t : ℝ | v * Y₀ (c * t) ω = ε * t} =
        c⁻¹ • {s : ℝ | Y₀ s ω = (ε / v) * c⁻¹ * s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · intro h
      refine ⟨c * t, ?_, by field_simp [hc.ne']⟩
      have h1 : Y₀ (c * t) ω = ε * t / v := by field_simp [hv]; linarith
      rw [h1]
      field_simp [hv, hc.ne']
    · rintro ⟨s, hs, rfl⟩
      have hcs : c * (c⁻¹ * s) = s := by field_simp [hc.ne']
      rw [hcs, hs]
      field_simp [hv, hc.ne']
  rw [hset, Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc.le), smul_eq_mul]

/-! ## Covariance Assumptions and Unit-Scale Rescaling -/

/-- Local covariance expansion at zero:
$\rho(t) = v^2 (1 - Q |t|^\alpha + o(|t|^\alpha))$ as $t \to 0$. -/
@[expose] def HasLocalCovExpansion (ρ : ℝ → ℝ) (v Q α : ℝ) : Prop :=
  (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)

/-- Unapplied definitional equation for `HasLocalCovExpansion`. -/
theorem HasLocalCovExpansion_def :
    HasLocalCovExpansion =
      fun ρ v Q α ↦
        (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := rfl

/-- Characterization of `HasLocalCovExpansion`. -/
@[simp, grind =]
theorem hasLocalCovExpansion_iff (ρ : ℝ → ℝ) (v Q α : ℝ) :
    HasLocalCovExpansion ρ v Q α ↔
      (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α) := Iff.rfl

/-- Logarithmic covariance decay at infinity: $\rho(t) = o((\ln t)^{-1})$ as $t \to +\infty$. -/
@[expose] def HasLogCovDecay (ρ : ℝ → ℝ) : Prop :=
  (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹)

/-- Unapplied definitional equation for `HasLogCovDecay`. -/
theorem HasLogCovDecay_def :
    HasLogCovDecay =
      fun ρ ↦ (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹) := rfl

/-- Characterization of `HasLogCovDecay`. -/
@[simp, grind =]
theorem hasLogCovDecay_iff (ρ : ℝ → ℝ) :
    HasLogCovDecay ρ ↔ (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹) := Iff.rfl

/-- For $\alpha > 0$, `HasLocalCovExpansion ρ v Q α` forces $\rho(0) = v^2$. -/
theorem HasLocalCovExpansion.cov_zero {ρ : ℝ → ℝ} {v Q α : ℝ}
    (h : HasLocalCovExpansion ρ v Q α) (hα : 0 < α) : ρ 0 = v ^ 2 := by
  have hev := (Asymptotics.isLittleO_iff.mp h) zero_lt_one
  have h0 := hev.self_of_nhds
  simp only [abs_zero, Real.zero_rpow hα.ne', mul_zero, sub_zero, mul_one, norm_zero,
    norm_le_zero_iff] at h0
  exact sub_eq_zero.mp h0

/-- For $\alpha > 0$, `HasLocalCovExpansion ρ v Q α` implies continuity of $\rho$ at $0$. -/
theorem HasLocalCovExpansion.continuousAt_zero {ρ : ℝ → ℝ} {v Q α : ℝ}
    (h : HasLocalCovExpansion ρ v Q α) (hα : 0 < α) : ContinuousAt ρ 0 := by
  rw [ContinuousAt, h.cov_zero hα]
  have habs : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [abs_zero] using continuous_abs.tendsto (0 : ℝ)
    have h2 : ContinuousAt (fun x : ℝ ↦ x ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using h2.tendsto.comp h1
  have hrem : Tendsto (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) (𝓝 0) (𝓝 0) :=
    h.tendsto_zero_of_tendsto habs
  have hmain : Tendsto (fun t : ℝ ↦ v ^ 2 * (1 - Q * |t| ^ α)) (𝓝 0) (𝓝 (v ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (habs.const_mul Q)).const_mul (v ^ 2)
  simpa using hrem.add hmain

/-- `HasLogCovDecay ρ` implies $\rho(t) \ln t \to 0$ as $t \to +\infty$. -/
theorem HasLogCovDecay.tendsto_mul_log {ρ : ℝ → ℝ} (h : HasLogCovDecay ρ) :
    Tendsto (fun t : ℝ ↦ ρ t * Real.log t) atTop (𝓝 0) := by
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
  rw [div_inv_eq_mul]

/-- `HasLogCovDecay ρ` implies $\rho(t) \to 0$ as $t \to +\infty$. -/
theorem HasLogCovDecay.tendsto_zero {ρ : ℝ → ℝ} (h : HasLogCovDecay ρ) :
    Tendsto ρ atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  exact h.tendsto_zero_of_tendsto hinv

/-- If $\rho$ has logarithmic decay, $v > 0$, and $\rho(0) = v^2$, then
$\limsup_{t \to \infty} \rho(t) < \rho(0)$. -/
theorem HasLogCovDecay.limsup_lt_cov_zero {ρ : ℝ → ℝ} {v : ℝ} (h : HasLogCovDecay ρ)
    (hv : 0 < v) (h0 : ρ 0 = v ^ 2) :
    Filter.limsup ρ atTop < ρ 0 := by
  rw [h.tendsto_zero.limsup_eq, h0]
  exact sq_pos_of_pos hv

/-- If $\rho$ has logarithmic decay and $v > 0$, then $\limsup_{t \to \infty} \rho(t) < v^2$. -/
theorem HasLogCovDecay.limsup_lt {ρ : ℝ → ℝ} {v : ℝ} (h : HasLogCovDecay ρ)
    (hv : 0 < v) :
    Filter.limsup ρ atTop < v ^ 2 := by
  rw [h.tendsto_zero.limsup_eq]
  exact sq_pos_of_pos hv

/-- Unit-scale rescaling preserves the local covariance expansion: if $\rho$ satisfies
`HasLocalCovExpansion ρ v Q α` with $v > 0, Q > 0, \alpha > 0$, then
$\tilde\rho(s) = v^{-2} \rho(Q^{-1/\alpha} s)$ satisfies `HasLocalCovExpansion ρ̃ 1 1 α`. -/
theorem HasLocalCovExpansion.rescale {ρ : ℝ → ℝ} {v Q α : ℝ}
    (h : HasLocalCovExpansion ρ v Q α) (hv : 0 < v) (hQ : 0 < Q) (hα : 0 < α) :
    HasLocalCovExpansion (fun s : ℝ ↦ (v ^ 2)⁻¹ * ρ (Q ^ (-(1 / α)) * s)) 1 1 α := by
  set c : ℝ := Q ^ (-(1 / α))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hQ _
  have hc_pow : Q * c ^ α = 1 := by
    dsimp only [c]
    rw [← Real.rpow_mul hQ.le]
    have hexp : -(1 / α) * α = -1 := by field_simp [hα.ne']
    rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hQ.ne']
  have hcomp_t : Tendsto (fun s : ℝ ↦ c * s) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ ↦ c * s) := continuous_const.mul continuous_id
    simpa [mul_zero] using hcont.tendsto 0
  have hcomp := h.comp_tendsto hcomp_t
  have hscaled := hcomp.const_mul_left (v ^ 2)⁻¹
  have hO :
      ((fun t : ℝ ↦ |t| ^ α) ∘ fun s : ℝ ↦ c * s) =O[𝓝 0] (fun s : ℝ ↦ |s| ^ α) := by
    have heq :
        ((fun t : ℝ ↦ |t| ^ α) ∘ fun s : ℝ ↦ c * s) = (fun s : ℝ ↦ c ^ α * |s| ^ α) := by
      ext s
      simp only [Function.comp_apply, abs_mul, abs_of_pos hc_pos,
        Real.mul_rpow hc_pos.le (abs_nonneg s)]
    rw [heq]
    exact (Asymptotics.isBigO_refl (fun s : ℝ ↦ |s| ^ α) (𝓝 0)).const_mul_left (c ^ α)
  rw [hasLocalCovExpansion_iff]
  refine (hscaled.trans_isBigO hO).congr' (.of_forall fun s ↦ ?_) (.of_forall fun _ ↦ rfl)
  have hcs : Q * |c * s| ^ α = |s| ^ α := by
    rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg s), ← mul_assoc, hc_pow,
      one_mul]
  dsimp only [Function.comp_apply]
  rw [hcs]
  have hv2 : v ^ 2 ≠ 0 := (sq_pos_of_pos hv).ne'
  field_simp [hv2]

/-- Positive rescaling preserves logarithmic covariance decay: if $\rho$ satisfies
`HasLogCovDecay ρ` and $c > 0$, then $s \mapsto a \cdot \rho(c s)$ also satisfies
`HasLogCovDecay`. -/
theorem HasLogCovDecay.rescale {ρ : ℝ → ℝ} (h : HasLogCovDecay ρ) (a : ℝ) {c : ℝ}
    (hc : 0 < c) : HasLogCovDecay (fun s : ℝ ↦ a * ρ (c * s)) := by
  have hcomp_t : Tendsto (fun s : ℝ ↦ c * s) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hcomp := (h.comp_tendsto hcomp_t).const_mul_left a
  have hratio : Tendsto (fun s : ℝ ↦ Real.log s / Real.log (c * s)) atTop (𝓝 1) := by
    have hlog_inv : Tendsto (fun s : ℝ ↦ Real.log c / Real.log s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hden : Tendsto (fun s : ℝ ↦ 1 + Real.log c / Real.log s) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog_inv
    have hinv : Tendsto (fun s : ℝ ↦ (1 + Real.log c / Real.log s)⁻¹) atTop (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹)] with s hs
    have hs1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hs0 : 0 < s := zero_lt_one.trans hs1
    have hls : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
    have hcs1 : 1 < c * s := by
      have : c⁻¹ < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hmul := mul_lt_mul_of_pos_left this hc
      rwa [mul_inv_cancel₀ hc.ne'] at hmul
    have hlcs : Real.log (c * s) ≠ 0 := (Real.log_pos hcs1).ne'
    rw [Real.log_mul hc.ne' hs0.ne']
    field_simp [hls, hlcs]
    ring
  have hO : (fun s : ℝ ↦ (Real.log (c * s))⁻¹) =O[atTop] (fun s : ℝ ↦ (Real.log s)⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_gt_atTop (max 1 c⁻¹),
      hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with s hs hrat
    have hs1 : 1 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hcs1 : 1 < c * s := by
      have : c⁻¹ < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hmul := mul_lt_mul_of_pos_left this hc
      rwa [mul_inv_cancel₀ hc.ne'] at hmul
    have hls_pos : 0 < Real.log s := Real.log_pos hs1
    have hlcs_pos : 0 < Real.log (c * s) := Real.log_pos hcs1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hlcs_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hls_pos.le)]
    have h1 : Real.log s < 2 * Real.log (c * s) := (div_lt_iff₀ hlcs_pos).mp hrat
    rw [inv_le_iff_one_le_mul₀ hlcs_pos]
    have h2 : 1 ≤ 2 * (Real.log s)⁻¹ * Real.log (c * s) := by
      rw [mul_assoc, mul_comm (Real.log s)⁻¹, ← mul_assoc, ← div_eq_mul_inv,
        one_le_div hls_pos]
      linarith
    linarith
  rw [hasLogCovDecay_iff]
  exact hcomp.trans_isBigO hO

/-! ## Block Intervals, Index Sets, and Covering Inclusions -/

/-- The `i`-th long block interval $L_i = [(\ell + s) i, (\ell + s) i + \ell]$. -/
@[expose] def longInterval (ℓ s : ℝ) (i : ℤ) : Set ℝ :=
  Set.Icc ((ℓ + s) * (i : ℝ)) ((ℓ + s) * (i : ℝ) + ℓ)

/-- Unapplied definitional equation for `longInterval`. -/
theorem longInterval_def (ℓ s : ℝ) :
    longInterval ℓ s = fun i : ℤ ↦ Set.Icc ((ℓ + s) * (i : ℝ)) ((ℓ + s) * (i : ℝ) + ℓ) := rfl

/-- Membership characterization for `longInterval`. -/
@[grind =]
theorem mem_longInterval_iff {ℓ s : ℝ} {i : ℤ} {t : ℝ} :
    t ∈ longInterval ℓ s i ↔ (ℓ + s) * (i : ℝ) ≤ t ∧ t ≤ (ℓ + s) * (i : ℝ) + ℓ := Iff.rfl

/-- The `i`-th short separator interval $S_i = [(\ell + s) i + \ell, (\ell + s) (i + 1)]$. -/
@[expose] def shortInterval (ℓ s : ℝ) (i : ℤ) : Set ℝ :=
  Set.Icc ((ℓ + s) * (i : ℝ) + ℓ) ((ℓ + s) * ((i : ℝ) + 1))

/-- Unapplied definitional equation for `shortInterval`. -/
theorem shortInterval_def (ℓ s : ℝ) :
    shortInterval ℓ s =
      fun i : ℤ ↦ Set.Icc ((ℓ + s) * (i : ℝ) + ℓ) ((ℓ + s) * ((i : ℝ) + 1)) := rfl

/-- Membership characterization for `shortInterval`. -/
@[grind =]
theorem mem_shortInterval_iff {ℓ s : ℝ} {i : ℤ} {t : ℝ} :
    t ∈ shortInterval ℓ s i ↔
      (ℓ + s) * (i : ℝ) + ℓ ≤ t ∧ t ≤ (ℓ + s) * ((i : ℝ) + 1) := Iff.rfl

/-- Any two points in distinct long intervals `L_i` and `L_j` (`i ≠ j`) are separated by at
least `s`. -/
theorem sep_longInterval {ℓ s : ℝ} (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) {i j : ℤ} (hij : i ≠ j)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ longInterval ℓ s i) (ht₂ : t₂ ∈ longInterval ℓ s j) :
    s ≤ |t₁ - t₂| := by
  rw [mem_longInterval_iff] at ht₁ ht₂
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hdiff : s ≤ t₂ - t₁ := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg (le_trans hs hdiff)]
    exact hdiff
  · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hdiff : s ≤ t₁ - t₂ := by nlinarith
    rw [abs_of_nonneg (le_trans hs hdiff)]
    exact hdiff

/-- For `0 ≤ ℓ` and `0 < s`, the long intervals `longInterval ℓ s i` are pairwise disjoint. -/
theorem pairwise_disjoint_longInterval {ℓ s : ℝ} (hℓ : 0 ≤ ℓ) (hs : 0 < s) :
    Pairwise (Function.onFun Disjoint (longInterval ℓ s)) := by
  intro i j hij
  change Disjoint (longInterval ℓ s i) (longInterval ℓ s j)
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  have hsep := sep_longInterval hℓ hs.le hij ht₁ ht₂
  simp only [sub_self, abs_zero] at hsep
  linarith

/-- Covering index set $I_1 = \{i \in \mathbb{Z} : (\ell + s) i + \ell \ge \tau \text{ and }
(\ell + s) i < \sigma\}$. -/
@[expose] def indexSetI1 (ℓ s τ σ : ℝ) : Set ℤ :=
  {i : ℤ | τ ≤ (ℓ + s) * (i : ℝ) + ℓ ∧ (ℓ + s) * (i : ℝ) < σ}

/-- Unapplied definitional equation for `indexSetI1`. -/
theorem indexSetI1_def :
    indexSetI1 =
      fun ℓ s τ σ ↦ {i : ℤ | τ ≤ (ℓ + s) * (i : ℝ) + ℓ ∧ (ℓ + s) * (i : ℝ) < σ} := rfl

/-- Membership characterization for `indexSetI1`. -/
@[simp, grind =]
theorem mem_indexSetI1_iff {ℓ s τ σ : ℝ} {i : ℤ} :
    i ∈ indexSetI1 ℓ s τ σ ↔ τ ≤ (ℓ + s) * (i : ℝ) + ℓ ∧ (ℓ + s) * (i : ℝ) < σ := Iff.rfl

/-- Interior index set $I_2 = \{i \in \mathbb{Z} : (\ell + s) i \ge \tau \text{ and }
(\ell + s) i + \ell < \sigma\}$. -/
@[expose] def indexSetI2 (ℓ s τ σ : ℝ) : Set ℤ :=
  {i : ℤ | τ ≤ (ℓ + s) * (i : ℝ) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ}

/-- Unapplied definitional equation for `indexSetI2`. -/
theorem indexSetI2_def :
    indexSetI2 =
      fun ℓ s τ σ ↦ {i : ℤ | τ ≤ (ℓ + s) * (i : ℝ) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ} := rfl

/-- Membership characterization for `indexSetI2`. -/
@[simp, grind =]
theorem mem_indexSetI2_iff {ℓ s τ σ : ℝ} {i : ℤ} :
    i ∈ indexSetI2 ℓ s τ σ ↔ τ ≤ (ℓ + s) * (i : ℝ) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ := Iff.rfl

/-- Short-interval covering index set $I_3 = \{i \in \mathbb{Z} : (\ell + s)(i + 1) \ge \tau
\text{ and } (\ell + s) i + \ell < \sigma\}$. -/
@[expose] def indexSetI3 (ℓ s τ σ : ℝ) : Set ℤ :=
  {i : ℤ | τ ≤ (ℓ + s) * ((i : ℝ) + 1) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ}

/-- Unapplied definitional equation for `indexSetI3`. -/
theorem indexSetI3_def :
    indexSetI3 =
      fun ℓ s τ σ ↦ {i : ℤ | τ ≤ (ℓ + s) * ((i : ℝ) + 1) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ} := rfl

/-- Membership characterization for `indexSetI3`. -/
@[simp, grind =]
theorem mem_indexSetI3_iff {ℓ s τ σ : ℝ} {i : ℤ} :
    i ∈ indexSetI3 ℓ s τ σ ↔ τ ≤ (ℓ + s) * ((i : ℝ) + 1) ∧ (ℓ + s) * (i : ℝ) + ℓ < σ := Iff.rfl

/-- Explicit finite integer interval realization of $I_1$ for $\ell + s > 0$. -/
@[expose] noncomputable def finsetI1 (ℓ s τ σ : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(τ - ℓ) / (ℓ + s)⌉ (⌈σ / (ℓ + s)⌉ - 1)

/-- Unapplied definitional equation for `finsetI1`. -/
theorem finsetI1_def :
    finsetI1 = fun ℓ s τ σ ↦ Finset.Icc ⌈(τ - ℓ) / (ℓ + s)⌉ (⌈σ / (ℓ + s)⌉ - 1) := rfl

/-- Explicit finite integer interval realization of $I_2$ for $\ell + s > 0$. -/
@[expose] noncomputable def finsetI2 (ℓ s τ σ : ℝ) : Finset ℤ :=
  Finset.Icc ⌈τ / (ℓ + s)⌉ (⌈(σ - ℓ) / (ℓ + s)⌉ - 1)

/-- Unapplied definitional equation for `finsetI2`. -/
theorem finsetI2_def :
    finsetI2 = fun ℓ s τ σ ↦ Finset.Icc ⌈τ / (ℓ + s)⌉ (⌈(σ - ℓ) / (ℓ + s)⌉ - 1) := rfl

/-- Explicit finite integer interval realization of $I_3$ for $\ell + s > 0$. -/
@[expose] noncomputable def finsetI3 (ℓ s τ σ : ℝ) : Finset ℤ :=
  Finset.Icc (⌈τ / (ℓ + s)⌉ - 1) (⌈(σ - ℓ) / (ℓ + s)⌉ - 1)

/-- Unapplied definitional equation for `finsetI3`. -/
theorem finsetI3_def :
    finsetI3 = fun ℓ s τ σ ↦ Finset.Icc (⌈τ / (ℓ + s)⌉ - 1) (⌈(σ - ℓ) / (ℓ + s)⌉ - 1) := rfl

private lemma int_lt_real_iff_le_ceil_sub_one (i : ℤ) (x : ℝ) :
    (i : ℝ) < x ↔ i ≤ ⌈x⌉ - 1 := by
  constructor
  · intro h
    have hlt : i < ⌈x⌉ := Int.lt_ceil.mpr h
    omega
  · intro h
    exact Int.lt_ceil.mp (by omega)

/-- Membership in `finsetI1` matches `indexSetI1` whenever `0 < ℓ + s`. -/
theorem mem_finsetI1_iff {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) {i : ℤ} :
    i ∈ finsetI1 ℓ s τ σ ↔ i ∈ indexSetI1 ℓ s τ σ := by
  simp only [finsetI1, Finset.mem_Icc, mem_indexSetI1_iff]
  rw [Int.ceil_le, div_le_iff₀ hℓs, ← int_lt_real_iff_le_ceil_sub_one, lt_div_iff₀ hℓs]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Membership in `finsetI2` matches `indexSetI2` whenever `0 < ℓ + s`. -/
theorem mem_finsetI2_iff {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) {i : ℤ} :
    i ∈ finsetI2 ℓ s τ σ ↔ i ∈ indexSetI2 ℓ s τ σ := by
  simp only [finsetI2, Finset.mem_Icc, mem_indexSetI2_iff]
  rw [Int.ceil_le, div_le_iff₀ hℓs, ← int_lt_real_iff_le_ceil_sub_one, lt_div_iff₀ hℓs]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Membership in `finsetI3` matches `indexSetI3` whenever `0 < ℓ + s`. -/
theorem mem_finsetI3_iff {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) {i : ℤ} :
    i ∈ finsetI3 ℓ s τ σ ↔ i ∈ indexSetI3 ℓ s τ σ := by
  simp only [finsetI3, Finset.mem_Icc, mem_indexSetI3_iff]
  have hlo : ⌈τ / (ℓ + s)⌉ - 1 ≤ i ↔ τ ≤ (ℓ + s) * ((i : ℝ) + 1) := by
    have h1 : ⌈τ / (ℓ + s)⌉ - 1 ≤ i ↔ ⌈τ / (ℓ + s)⌉ ≤ i + 1 := by omega
    rw [h1, Int.ceil_le, div_le_iff₀ hℓs, Int.cast_add, Int.cast_one]
    constructor <;> intro h <;> linarith
  rw [hlo, ← int_lt_real_iff_le_ceil_sub_one, lt_div_iff₀ hℓs]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Finiteness of `indexSetI1` when `0 < ℓ + s`. -/
theorem finite_indexSetI1 {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) :
    (indexSetI1 ℓ s τ σ).Finite := by
  have heq : indexSetI1 ℓ s τ σ = (finsetI1 ℓ s τ σ : Set ℤ) := by
    ext i; exact (mem_finsetI1_iff hℓs).symm
  rw [heq]
  exact Finset.finite_toSet _

/-- Finiteness of `indexSetI2` when `0 < ℓ + s`. -/
theorem finite_indexSetI2 {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) :
    (indexSetI2 ℓ s τ σ).Finite := by
  have heq : indexSetI2 ℓ s τ σ = (finsetI2 ℓ s τ σ : Set ℤ) := by
    ext i; exact (mem_finsetI2_iff hℓs).symm
  rw [heq]
  exact Finset.finite_toSet _

/-- Finiteness of `indexSetI3` when `0 < ℓ + s`. -/
theorem finite_indexSetI3 {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) :
    (indexSetI3 ℓ s τ σ).Finite := by
  have heq : indexSetI3 ℓ s τ σ = (finsetI3 ℓ s τ σ : Set ℤ) := by
    ext i; exact (mem_finsetI3_iff hℓs).symm
  rw [heq]
  exact Finset.finite_toSet _

/-- Every interior index belongs to the covering index set: `finsetI2 ⊆ finsetI1`. -/
theorem finsetI2_subset_finsetI1 {ℓ s τ σ : ℝ} (hℓ : 0 ≤ ℓ) (hℓs : 0 < ℓ + s) :
    finsetI2 ℓ s τ σ ⊆ finsetI1 ℓ s τ σ := by
  intro i hi
  rw [mem_finsetI2_iff hℓs, mem_indexSetI2_iff] at hi
  rw [mem_finsetI1_iff hℓs, mem_indexSetI1_iff]
  exact ⟨by linarith, by linarith⟩

/-- First interval inclusion: the union of interior long intervals lies inside
$[\tau, \sigma]$. -/
theorem iUnion_longInterval_I2_subset {ℓ s τ σ : ℝ} (hℓs : 0 < ℓ + s) :
    (⋃ i ∈ finsetI2 ℓ s τ σ, longInterval ℓ s i) ⊆ Set.Icc τ σ := by
  intro t ht
  simp only [Set.mem_iUnion] at ht
  obtain ⟨i, hi, htL⟩ := ht
  rw [mem_finsetI2_iff hℓs, mem_indexSetI2_iff] at hi
  rw [mem_longInterval_iff] at htL
  exact ⟨le_trans hi.1 htL.1, le_trans htL.2 hi.2.le⟩

/-- Second interval inclusion: $[\tau, \sigma]$ is covered by the long intervals indexed by $I_1$
together with the short intervals indexed by $I_3$, provided $\tau < \sigma$ and $\ell, s > 0$. -/
theorem Icc_subset_iUnion_I1_I3 {ℓ s τ σ : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (hτσ : τ < σ) :
    Set.Icc τ σ ⊆
      (⋃ i ∈ finsetI1 ℓ s τ σ, longInterval ℓ s i) ∪
        (⋃ i ∈ finsetI3 ℓ s τ σ, shortInterval ℓ s i) := by
  have hℓs : 0 < ℓ + s := add_pos hℓ hs
  intro t ⟨hτt, htσ⟩
  by_cases ht_eq : t = σ
  · set i : ℤ := ⌈σ / (ℓ + s)⌉ - 1
    have hi_lt : (ℓ + s) * (i : ℝ) < σ := by
      have h1 : (i : ℝ) < σ / (ℓ + s) := (int_lt_real_iff_le_ceil_sub_one i _).mpr le_rfl
      have h2 := (lt_div_iff₀ hℓs).mp h1
      linarith
    have hi_ge : σ ≤ (ℓ + s) * ((i : ℝ) + 1) := by
      have h1 : σ / (ℓ + s) ≤ ((i + 1 : ℤ) : ℝ) := by
        have : i + 1 = ⌈σ / (ℓ + s)⌉ := by dsimp only [i]; omega
        rw [this]
        exact Int.le_ceil _
      rw [Int.cast_add, Int.cast_one] at h1
      have h2 := (div_le_iff₀ hℓs).mp h1
      linarith
    by_cases hmid : σ ≤ (ℓ + s) * (i : ℝ) + ℓ
    · left
      simp only [Set.mem_iUnion]
      refine ⟨i, (mem_finsetI1_iff hℓs).mpr ⟨by linarith, hi_lt⟩, ?_⟩
      rw [ht_eq, mem_longInterval_iff]
      exact ⟨hi_lt.le, hmid⟩
    · push Not at hmid
      right
      simp only [Set.mem_iUnion]
      refine ⟨i, (mem_finsetI3_iff hℓs).mpr ⟨by linarith, hmid⟩, ?_⟩
      rw [ht_eq, mem_shortInterval_iff]
      exact ⟨hmid.le, hi_ge⟩
  · have ht_lt : t < σ := lt_of_le_of_ne htσ ht_eq
    set i : ℤ := ⌊t / (ℓ + s)⌋
    have hi_le : (ℓ + s) * (i : ℝ) ≤ t := by
      have h1 := (le_div_iff₀ hℓs).mp (Int.floor_le (t / (ℓ + s)))
      linarith
    have hi_gt : t < (ℓ + s) * ((i : ℝ) + 1) := by
      have h1 := (div_lt_iff₀ hℓs).mp (Int.lt_floor_add_one (t / (ℓ + s)))
      linarith
    by_cases hmid : t ≤ (ℓ + s) * (i : ℝ) + ℓ
    · left
      simp only [Set.mem_iUnion]
      refine ⟨i, (mem_finsetI1_iff hℓs).mpr ⟨by linarith, lt_of_le_of_lt hi_le ht_lt⟩,
        mem_longInterval_iff.mpr ⟨hi_le, hmid⟩⟩
    · push Not at hmid
      right
      simp only [Set.mem_iUnion]
      refine ⟨i, (mem_finsetI3_iff hℓs).mpr ⟨by linarith, lt_trans hmid ht_lt⟩,
        mem_shortInterval_iff.mpr ⟨hmid.le, hi_gt.le⟩⟩

/-! ## Block Maxima, Exit Events, and Deterministic Sandwich -/

/-- Block maximum $X_i = \sup_{t \in L_i} Y(t)$ over the `i`-th long interval. -/
@[expose] noncomputable def blockMaxLong {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ)
    (ω : Ω) : ℝ :=
  sSup ((Y · ω) '' longInterval ℓ s i)

/-- Unapplied definitional equation for `blockMaxLong`. -/
theorem blockMaxLong_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ) :
    blockMaxLong Y ℓ s i = fun ω ↦ sSup ((Y · ω) '' longInterval ℓ s i) := rfl

/-- Applied formula for `blockMaxLong`. -/
@[simp, grind =]
theorem blockMaxLong_apply {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ) (ω : Ω) :
    blockMaxLong Y ℓ s i ω = sSup ((Y · ω) '' longInterval ℓ s i) := rfl

/-- Block maximum $V_i = \sup_{t \in S_i} Y(t)$ over the `i`-th short separator interval. -/
@[expose] noncomputable def blockMaxShort {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ)
    (ω : Ω) : ℝ :=
  sSup ((Y · ω) '' shortInterval ℓ s i)

/-- Unapplied definitional equation for `blockMaxShort`. -/
theorem blockMaxShort_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ) :
    blockMaxShort Y ℓ s i = fun ω ↦ sSup ((Y · ω) '' shortInterval ℓ s i) := rfl

/-- Applied formula for `blockMaxShort`. -/
@[simp, grind =]
theorem blockMaxShort_apply {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s : ℝ) (i : ℤ) (ω : Ω) :
    blockMaxShort Y ℓ s i ω = sSup ((Y · ω) '' shortInterval ℓ s i) := rfl

/-- Covering long-block event $E_1 = \bigcup_{i \in I_1} \{X_i \ge (\ell + s) i \varepsilon\}$. -/
@[expose] def eventE1 {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) : Set Ω :=
  ⋃ i ∈ finsetI1 ℓ s τ σ, {ω | (ℓ + s) * (i : ℝ) * ε ≤ blockMaxLong Y ℓ s i ω}

/-- Unapplied definitional equation for `eventE1`. -/
theorem eventE1_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) :
    eventE1 Y ℓ s τ σ ε =
      ⋃ i ∈ finsetI1 ℓ s τ σ, {ω | (ℓ + s) * (i : ℝ) * ε ≤ blockMaxLong Y ℓ s i ω} := rfl

/-- Membership characterization for `eventE1`. -/
@[simp, grind =]
theorem mem_eventE1_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ} {ω : Ω} :
    ω ∈ eventE1 Y ℓ s τ σ ε ↔
      ∃ i ∈ finsetI1 ℓ s τ σ, (ℓ + s) * (i : ℝ) * ε ≤ blockMaxLong Y ℓ s i ω := by
  simp [eventE1]

/-- Interior long-block event
$E_2 = \bigcup_{i \in I_2} \{X_i \ge (\ell + s)(i + 1) \varepsilon\}$. -/
@[expose] def eventE2 {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) : Set Ω :=
  ⋃ i ∈ finsetI2 ℓ s τ σ, {ω | (ℓ + s) * ((i : ℝ) + 1) * ε ≤ blockMaxLong Y ℓ s i ω}

/-- Unapplied definitional equation for `eventE2`. -/
theorem eventE2_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) :
    eventE2 Y ℓ s τ σ ε =
      ⋃ i ∈ finsetI2 ℓ s τ σ, {ω | (ℓ + s) * ((i : ℝ) + 1) * ε ≤ blockMaxLong Y ℓ s i ω} := rfl

/-- Membership characterization for `eventE2`. -/
@[simp, grind =]
theorem mem_eventE2_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ} {ω : Ω} :
    ω ∈ eventE2 Y ℓ s τ σ ε ↔
      ∃ i ∈ finsetI2 ℓ s τ σ, (ℓ + s) * ((i : ℝ) + 1) * ε ≤ blockMaxLong Y ℓ s i ω := by
  simp [eventE2]

/-- Covering short-block event
$E_3 = \bigcup_{i \in I_3} \{V_i \ge (\ell + s) i \varepsilon\}$. -/
@[expose] def eventE3 {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) : Set Ω :=
  ⋃ i ∈ finsetI3 ℓ s τ σ, {ω | (ℓ + s) * (i : ℝ) * ε ≤ blockMaxShort Y ℓ s i ω}

/-- Unapplied definitional equation for `eventE3`. -/
theorem eventE3_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (ℓ s τ σ ε : ℝ) :
    eventE3 Y ℓ s τ σ ε =
      ⋃ i ∈ finsetI3 ℓ s τ σ, {ω | (ℓ + s) * (i : ℝ) * ε ≤ blockMaxShort Y ℓ s i ω} := rfl

/-- Membership characterization for `eventE3`. -/
@[simp, grind =]
theorem mem_eventE3_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ} {ω : Ω} :
    ω ∈ eventE3 Y ℓ s τ σ ε ↔
      ∃ i ∈ finsetI3 ℓ s τ σ, (ℓ + s) * (i : ℝ) * ε ≤ blockMaxShort Y ℓ s i ω := by
  simp [eventE3]

/-- Tail exit event $E_4 = \{\exists t > \sigma : Y(t) \ge \varepsilon t\}$. -/
@[expose] def eventE4 {Ω : Type*} (Y : ℝ → Ω → ℝ) (σ ε : ℝ) : Set Ω :=
  {ω | ∃ t > σ, ε * t ≤ Y t ω}

/-- Unapplied definitional equation for `eventE4`. -/
theorem eventE4_def {Ω : Type*} (Y : ℝ → Ω → ℝ) (σ ε : ℝ) :
    eventE4 Y σ ε = {ω | ∃ t > σ, ε * t ≤ Y t ω} := rfl

/-- Membership characterization for `eventE4`. -/
@[simp, grind =]
theorem mem_eventE4_iff {Ω : Type*} {Y : ℝ → Ω → ℝ} {σ ε : ℝ} {ω : Ω} :
    ω ∈ eventE4 Y σ ε ↔ ∃ t > σ, ε * t ≤ Y t ω := Iff.rfl

/-- Pointwise inclusion $E_2 \subseteq E_1$ for $\varepsilon > 0$ and $\ell, s > 0$. -/
theorem eventE2_subset_eventE1 {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) :
    eventE2 Y ℓ s τ σ ε ⊆ eventE1 Y ℓ s τ σ ε := by
  have hℓs : 0 < ℓ + s := add_pos hℓ hs
  intro ω hω
  rw [mem_eventE2_iff] at hω
  obtain ⟨i, hi, hle⟩ := hω
  rw [mem_eventE1_iff]
  refine ⟨i, finsetI2_subset_finsetI1 hℓ.le hℓs hi, ?_⟩
  have hstep : (ℓ + s) * (i : ℝ) * ε ≤ (ℓ + s) * ((i : ℝ) + 1) * ε := by nlinarith
  exact le_trans hstep hle

/-- Deterministic upper event inclusion on continuous paths: if $Y(\cdot, \omega)$ is continuous
and exceeds $\varepsilon t$ at some $t > \tau$, then $\omega \in E_1 \cup E_3 \cup E_4$. -/
theorem mem_E1_union_E3_union_E4_of_exists_gt_ge {Ω : Type*} {Y : ℝ → Ω → ℝ}
    {ℓ s τ σ ε : ℝ} {ω : Ω} (hcont : Continuous (Y · ω))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) (hτσ : τ < σ)
    (hex : ∃ t > τ, ε * t ≤ Y t ω) :
    ω ∈ eventE1 Y ℓ s τ σ ε ∪ eventE3 Y ℓ s τ σ ε ∪ eventE4 Y σ ε := by
  obtain ⟨t, htτ, hYt⟩ := hex
  by_cases htσ : σ < t
  · exact Or.inr ⟨t, htσ, hYt⟩
  · push Not at htσ
    have hcov := Icc_subset_iUnion_I1_I3 hℓ hs hτσ ⟨htτ.le, htσ⟩
    rcases hcov with h1 | h3
    · left; left
      simp only [Set.mem_iUnion] at h1
      obtain ⟨i, hi, htL⟩ := h1
      rw [mem_eventE1_iff]
      refine ⟨i, hi, ?_⟩
      have hbdd : BddAbove ((Y · ω) '' longInterval ℓ s i) :=
        (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
      have h1le : (ℓ + s) * (i : ℝ) * ε ≤ ε * t := by
        have := (mem_longInterval_iff.mp htL).1
        nlinarith
      exact le_trans (le_trans h1le hYt) (le_csSup hbdd ⟨t, htL, rfl⟩)
    · left; right
      simp only [Set.mem_iUnion] at h3
      obtain ⟨i, hi, htS⟩ := h3
      rw [mem_eventE3_iff]
      refine ⟨i, hi, ?_⟩
      have hbdd : BddAbove ((Y · ω) '' shortInterval ℓ s i) :=
        (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
      have h1le : (ℓ + s) * (i : ℝ) * ε ≤ ε * t := by
        have := (mem_shortInterval_iff.mp htS).1
        nlinarith
      exact le_trans (le_trans h1le hYt) (le_csSup hbdd ⟨t, htS, rfl⟩)

/-- Set-level upper event inclusion on continuous trajectories:
$\{\omega \mid \mathrm{Continuous}(Y(\cdot, \omega)) \land \exists t > \tau,
\varepsilon t \le Y(t)\} \subseteq E_1 \cup E_3 \cup E_4$. -/
theorem exists_gt_ge_subset_E1_E3_E4 {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) (hτσ : τ < σ) :
    {ω | Continuous (Y · ω) ∧ ∃ t > τ, ε * t ≤ Y t ω} ⊆
      eventE1 Y ℓ s τ σ ε ∪ eventE3 Y ℓ s τ σ ε ∪ eventE4 Y σ ε :=
  fun _ ⟨hcont, hex⟩ ↦ mem_E1_union_E3_union_E4_of_exists_gt_ge hcont hε hℓ hs hτσ hex

/-- Deterministic lower event inclusion on continuous paths: if $Y(\cdot, \omega)$ is continuous
and $\omega \in E_2$, then there exists $t > \tau$ with $\varepsilon t \le Y(t, \omega)$. -/
theorem exists_gt_ge_of_mem_eventE2 {Ω : Type*} {Y : ℝ → Ω → ℝ}
    {ℓ s τ σ ε : ℝ} {ω : Ω} (hcont : Continuous (Y · ω))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) (hω : ω ∈ eventE2 Y ℓ s τ σ ε) :
    ∃ t > τ, ε * t ≤ Y t ω := by
  have hℓs : 0 < ℓ + s := add_pos hℓ hs
  rw [mem_eventE2_iff] at hω
  obtain ⟨i, hi, hle⟩ := hω
  have hi_mem := (mem_finsetI2_iff hℓs).mp hi
  have hL_ne : (longInterval ℓ s i).Nonempty :=
    ⟨(ℓ + s) * (i : ℝ), left_mem_Icc.mpr (by linarith)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hL_ne hcont.continuousOn
  have hsup_le : blockMaxLong Y ℓ s i ω ≤ Y t₀ ω := by
    rw [blockMaxLong_apply]
    refine csSup_le (hL_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ht₀_max hu
  have hYt₀ : (ℓ + s) * ((i : ℝ) + 1) * ε ≤ Y t₀ ω := le_trans hle hsup_le
  have ht₀_ge_τ : τ ≤ t₀ := le_trans hi_mem.1 (mem_longInterval_iff.mp ht₀_mem).1
  by_cases hgt : τ < t₀
  · refine ⟨t₀, hgt, ?_⟩
    have ht₀_le : t₀ ≤ (ℓ + s) * ((i : ℝ) + 1) := by
      have := (mem_longInterval_iff.mp ht₀_mem).2
      linarith
    have hεt : ε * t₀ ≤ (ℓ + s) * ((i : ℝ) + 1) * ε := by nlinarith
    exact le_trans hεt hYt₀
  · have ht₀_eq : t₀ = τ := le_antisymm (not_lt.mp hgt) ht₀_ge_τ
    have hstrict : ε * τ < Y τ ω := by
      rw [← ht₀_eq]
      have ht₀_le_end : t₀ ≤ (ℓ + s) * (i : ℝ) + ℓ := (mem_longInterval_iff.mp ht₀_mem).2
      have h2 : ε * t₀ < (ℓ + s) * ((i : ℝ) + 1) * ε := by nlinarith
      exact lt_of_lt_of_le h2 hYt₀
    have hg_cont : Continuous (fun t : ℝ ↦ Y t ω - ε * t) :=
      hcont.sub (continuous_const.mul continuous_id)
    have hnhds : {t : ℝ | 0 < Y t ω - ε * t} ∈ 𝓝 τ :=
      (hg_cont.tendsto τ).eventually (Ioi_mem_nhds (sub_pos.mpr hstrict))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨τ + δ / 2, by linarith, ?_⟩
    have hmem : τ + δ / 2 ∈ Metric.ball τ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show τ + δ / 2 - τ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith
    exact (sub_pos.mp (hball hmem)).le

/-- Set-level lower event inclusion on continuous trajectories:
$\{\omega \mid \mathrm{Continuous}(Y(\cdot, \omega))\} \cap E_2 \subseteq
\{\omega \mid \exists t > \tau, \varepsilon t \le Y(t, \omega)\}$. -/
theorem eventE2_subset_exists_gt_ge {Ω : Type*} {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) :
    {ω | Continuous (Y · ω)} ∩ eventE2 Y ℓ s τ σ ε ⊆ {ω | ∃ t > τ, ε * t ≤ Y t ω} :=
  fun _ ⟨hcont, hω⟩ ↦ exists_gt_ge_of_mem_eventE2 hcont hε hℓ hs hω

/-! ## Stationarity Reduction for `P.real (eventE1) - P.real (eventE2)` -/

/-- Monotonicity bound $\mathbb{P}(E_2) \le \mathbb{P}(E_1)$. -/
theorem measureReal_eventE2_le_eventE1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ → Ω → ℝ} {ℓ s τ σ ε : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) :
    P.real (eventE2 Y ℓ s τ σ ε) ≤ P.real (eventE1 Y ℓ s τ σ ε) :=
  measureReal_mono (eventE2_subset_eventE1 hε hℓ hs)

/-- Stationarity reduction bounding $\mathbb{P}(E_1) - \mathbb{P}(E_2)$ by twice the single-block
exceedance probability at level $(\tau - \ell)\varepsilon$. -/
theorem measureReal_eventE1_le_add_eventE2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {ℓ s τ σ ε : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hs : 0 < s) :
    P.real (eventE1 Y ℓ s τ σ ε) ≤
      2 * P.real {ω | (τ - ℓ) * ε ≤ blockMaxLong Y ℓ s 0 ω} +
        P.real (eventE2 Y ℓ s τ σ ε) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hℓs : 0 < ℓ + s := add_pos hℓ hs
  set m : ℤ := ⌈(τ - ℓ) / (ℓ + s)⌉
  set n : ℤ := ⌈σ / (ℓ + s)⌉ - 1
  have hI1_eq : finsetI1 ℓ s τ σ = Finset.Icc m n := rfl
  have hm_ge : τ - ℓ ≤ (ℓ + s) * (m : ℝ) := by
    have h1 := (div_le_iff₀ hℓs).mp (Int.le_ceil ((τ - ℓ) / (ℓ + s)))
    linarith
  have hsingle (k : ℤ) (hk : m ≤ k) :
      P.real {ω | (ℓ + s) * (k : ℝ) * ε ≤ blockMaxLong Y ℓ s k ω} ≤
        P.real {ω | (τ - ℓ) * ε ≤ blockMaxLong Y ℓ s 0 ω} := by
    have hk_le : (τ - ℓ) * ε ≤ (ℓ + s) * (k : ℝ) * ε := by
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : τ - ℓ ≤ (ℓ + s) * (k : ℝ) := le_trans hm_ge (mul_le_mul_of_nonneg_left hmk hℓs.le)
      exact mul_le_mul_of_nonneg_right h1 hε.le
    have hmono :
        P.real {ω | (ℓ + s) * (k : ℝ) * ε ≤ blockMaxLong Y ℓ s k ω} ≤
          P.real {ω | (τ - ℓ) * ε ≤ blockMaxLong Y ℓ s k ω} :=
      measureReal_mono fun ω hω ↦ le_trans hk_le hω
    have hshift :
        P.real {ω | (τ - ℓ) * ε ≤ blockMaxLong Y ℓ s k ω} =
          P.real {ω | (τ - ℓ) * ε ≤ blockMaxLong Y ℓ s 0 ω} := by
      have h := hY.measureReal_sSup_Icc_shift_eq ((ℓ + s) * (k : ℝ))
        (a := 0) (b := ℓ) hℓ.le ((τ - ℓ) * ε)
      simpa [blockMaxLong_apply, longInterval, zero_add, add_comm] using h
    exact hshift ▸ hmono
  let A_m : Set Ω := {ω | (ℓ + s) * (m : ℝ) * ε ≤ blockMaxLong Y ℓ s m ω}
  let A_m1 : Set Ω := {ω | (ℓ + s) * ((m + 1 : ℤ) : ℝ) * ε ≤ blockMaxLong Y ℓ s (m + 1) ω}
  let A_tail : Set Ω :=
    ⋃ i ∈ Finset.Icc (m + 2) n, {ω | (ℓ + s) * (i : ℝ) * ε ≤ blockMaxLong Y ℓ s i ω}
  have hcov : eventE1 Y ℓ s τ σ ε ⊆ A_m ∪ A_m1 ∪ A_tail := by
    intro ω hω
    rw [mem_eventE1_iff, hI1_eq] at hω
    obtain ⟨i, hi, hle⟩ := hω
    rw [Finset.mem_Icc] at hi
    by_cases him : i = m
    · subst him; exact Or.inl (Or.inl hle)
    · by_cases him1 : i = m + 1
      · subst him1; exact Or.inl (Or.inr hle)
      · right
        simp only [A_tail, Set.mem_iUnion]
        exact ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hle⟩
  have hsub1 : P.real (eventE1 Y ℓ s τ σ ε) ≤ P.real A_m + P.real A_m1 + P.real A_tail := by
    have h1 := measureReal_mono (μ := P) hcov
    have h2 := measureReal_union_le (μ := P) (A_m ∪ A_m1) A_tail
    have h3 := measureReal_union_le (μ := P) A_m A_m1
    linarith
  have htail_le : P.real A_tail ≤ P.real (eventE2 Y ℓ s τ σ ε) := by
    let J : Finset ℤ := Finset.Icc (m + 1) (n - 1)
    have hshift_eq :
        P.real A_tail =
          P.real (⋃ j ∈ J, {ω | (ℓ + s) * ((j : ℝ) + 1) * ε ≤ blockMaxLong Y ℓ s j ω}) := by
      have h1 : A_tail =
          {ω | ∃ j : J, (ℓ + s) * ((j.1 : ℝ) + 1) * ε ≤
            sSup ((Y · ω) '' Set.Icc (((ℓ + s) * (j.1 : ℝ)) + (ℓ + s))
              (((ℓ + s) * (j.1 : ℝ) + ℓ) + (ℓ + s)))} := by
        ext ω
        simp only [A_tail, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, J, Finset.mem_Icc]
        constructor
        · rintro ⟨i, ⟨hi1, hi2⟩, hle⟩
          refine ⟨i - 1, ⟨by omega, by omega⟩, ?_⟩
          have hcast : ((i - 1 : ℤ) : ℝ) + 1 = (i : ℝ) := by push_cast; ring
          rw [hcast]
          have hI : Set.Icc ((ℓ + s) * ((i - 1 : ℤ) : ℝ) + (ℓ + s))
              ((ℓ + s) * ((i - 1 : ℤ) : ℝ) + ℓ + (ℓ + s)) = longInterval ℓ s i := by
            rw [longInterval]
            congr 1 <;> (push_cast; ring)
          rw [hI]
          exact hle
        · rintro ⟨j, ⟨hj1, hj2⟩, hle⟩
          refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
          have hcast : ((j + 1 : ℤ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hI : longInterval ℓ s (j + 1) =
              Set.Icc ((ℓ + s) * (j : ℝ) + (ℓ + s)) ((ℓ + s) * (j : ℝ) + ℓ + (ℓ + s)) := by
            rw [longInterval]
            congr 1 <;> (push_cast; ring)
          rw [blockMaxLong_apply, hI]
          exact hle
      have h2 : (⋃ j ∈ J, {ω | (ℓ + s) * ((j : ℝ) + 1) * ε ≤ blockMaxLong Y ℓ s j ω}) =
          {ω | ∃ j : J, (ℓ + s) * ((j.1 : ℝ) + 1) * ε ≤
            sSup ((Y · ω) '' Set.Icc ((ℓ + s) * (j.1 : ℝ)) ((ℓ + s) * (j.1 : ℝ) + ℓ))} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, blockMaxLong_apply,
          longInterval]
      rw [h1, h2]
      exact hY.measureReal_exists_sSup_Icc_shift_ge_eq (ℓ + s)
        (a := fun j : J ↦ (ℓ + s) * (j.1 : ℝ))
        (b := fun j : J ↦ (ℓ + s) * (j.1 : ℝ) + ℓ)
        (fun _ ↦ by linarith)
        (fun j : J ↦ (ℓ + s) * ((j.1 : ℝ) + 1) * ε)
    rw [hshift_eq]
    refine measureReal_mono ?_
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, J, Finset.mem_Icc] at hω
    obtain ⟨j, ⟨hj1, hj2⟩, hle⟩ := hω
    rw [mem_eventE2_iff]
    refine ⟨j, (mem_finsetI2_iff hℓs).mpr ⟨?_, ?_⟩, hle⟩
    · have hmj : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj1
      nlinarith
    · have hjn : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
      have hn_lt : (ℓ + s) * (n : ℝ) < σ := by
        have h1 : (n : ℝ) < σ / (ℓ + s) :=
          (int_lt_real_iff_le_ceil_sub_one n _).mpr le_rfl
        have h2 := (lt_div_iff₀ hℓs).mp h1
        linarith
      nlinarith
  have hAm := hsingle m le_rfl
  have hAm1 := hsingle (m + 1) (by omega)
  linarith

/-! ## Explicit Parameter Choices for the Proof of the Main Theorem -/

/-- Short separator length $s(\varepsilon) = \varepsilon^{-1} (-\ln \varepsilon)^{-2}$. -/
@[expose] noncomputable def sParam (ε : ℝ) : ℝ :=
  ε⁻¹ * (-Real.log ε) ^ (-(2 : ℝ))

/-- Unapplied definitional equation for `sParam`. -/
theorem sParam_def : sParam = fun ε ↦ ε⁻¹ * (-Real.log ε) ^ (-(2 : ℝ)) := rfl

/-- Applied formula for `sParam`. -/
@[simp, grind =]
theorem sParam_apply (ε : ℝ) : sParam ε = ε⁻¹ * (-Real.log ε) ^ (-(2 : ℝ)) := rfl

/-- Tail supremum of absolute covariance $\delta^2(\varepsilon) = \sup_{t \ge s(\varepsilon)}
|\rho(t)|$. -/
@[expose] noncomputable def δSqParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |ρ t|) '' Set.Ici (sParam ε))

/-- Unapplied definitional equation for `δSqParam`. -/
theorem δSqParam_def (ρ : ℝ → ℝ) :
    δSqParam ρ = fun ε ↦ sSup ((fun t : ℝ ↦ |ρ t|) '' Set.Ici (sParam ε)) := rfl

/-- Applied formula for `δSqParam`. -/
@[simp, grind =]
theorem δSqParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    δSqParam ρ ε = sSup ((fun t : ℝ ↦ |ρ t|) '' Set.Ici (sParam ε)) := rfl

/-- Strictly positive regularized correlation parameter
$\delta(\varepsilon) = \sqrt{\max(\delta^2(\varepsilon), (-\ln \varepsilon)^{-2})}$. -/
@[expose] noncomputable def δParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  Real.sqrt (max (δSqParam ρ ε) ((-Real.log ε) ^ (-(2 : ℝ))))

/-- Unapplied definitional equation for `δParam`. -/
theorem δParam_def (ρ : ℝ → ℝ) :
    δParam ρ = fun ε ↦ Real.sqrt (max (δSqParam ρ ε) ((-Real.log ε) ^ (-(2 : ℝ)))) := rfl

/-- Applied formula for `δParam`. -/
@[simp, grind =]
theorem δParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    δParam ρ ε = Real.sqrt (max (δSqParam ρ ε) ((-Real.log ε) ^ (-(2 : ℝ)))) := rfl

/-- Slepian decoupling shift
$h(\varepsilon) = \varepsilon^{-1} \sqrt{\delta(\varepsilon) (-\ln \varepsilon)^{-1/2}}$. -/
@[expose] noncomputable def hParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ε⁻¹ * Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ)))

/-- Unapplied definitional equation for `hParam`. -/
theorem hParam_def (ρ : ℝ → ℝ) :
    hParam ρ = fun ε ↦ ε⁻¹ * Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) := rfl

/-- Applied formula for `hParam`. -/
@[simp, grind =]
theorem hParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    hParam ρ ε = ε⁻¹ * Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) := rfl

/-- Gaussian tail probability $q(\varepsilon) = \bar\Phi(h(\varepsilon)\varepsilon /
\delta(\varepsilon))$. -/
@[expose] noncomputable def qParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  gaussianQ (hParam ρ ε * ε / δParam ρ ε)

/-- Unapplied definitional equation for `qParam`. -/
theorem qParam_def (ρ : ℝ → ℝ) :
    qParam ρ = fun ε ↦ gaussianQ (hParam ρ ε * ε / δParam ρ ε) := rfl

/-- Applied formula for `qParam`. -/
@[simp, grind =]
theorem qParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    qParam ρ ε = gaussianQ (hParam ρ ε * ε / δParam ρ ε) := rfl

/-- Auxiliary vanishing weight
$w(\varepsilon) = \max(\sqrt{q(\varepsilon)}, (-\ln \varepsilon)^{-1/2})$. -/
@[expose] noncomputable def wParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  max (Real.sqrt (qParam ρ ε)) ((-Real.log ε) ^ (-(1 / 2 : ℝ)))

/-- Unapplied definitional equation for `wParam`. -/
theorem wParam_def (ρ : ℝ → ℝ) :
    wParam ρ = fun ε ↦ max (Real.sqrt (qParam ρ ε)) ((-Real.log ε) ^ (-(1 / 2 : ℝ))) := rfl

/-- Applied formula for `wParam`. -/
@[simp, grind =]
theorem wParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    wParam ρ ε = max (Real.sqrt (qParam ρ ε)) ((-Real.log ε) ^ (-(1 / 2 : ℝ))) := rfl

/-- Long block length $\ell(\varepsilon) = (\varepsilon \sqrt{-\ln \varepsilon})^{-1}
w(\varepsilon)$. -/
@[expose] noncomputable def ℓParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (ε * Real.sqrt (-Real.log ε))⁻¹ * wParam ρ ε

/-- Unapplied definitional equation for `ℓParam`. -/
theorem ℓParam_def (ρ : ℝ → ℝ) :
    ℓParam ρ = fun ε ↦ (ε * Real.sqrt (-Real.log ε))⁻¹ * wParam ρ ε := rfl

/-- Applied formula for `ℓParam`. -/
@[simp, grind =]
theorem ℓParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    ℓParam ρ ε = (ε * Real.sqrt (-Real.log ε))⁻¹ * wParam ρ ε := rfl

/-- Cutoff growth parameter
$R(\varepsilon) = \min((-\ln \varepsilon)^{1/2}, (q(\varepsilon) / w(\varepsilon))^{-1/2})$. -/
@[expose] noncomputable def RParam (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  min ((-Real.log ε) ^ (1 / 2 : ℝ)) ((qParam ρ ε / wParam ρ ε) ^ (-(1 / 2 : ℝ)))

/-- Unapplied definitional equation for `RParam`. -/
theorem RParam_def (ρ : ℝ → ℝ) :
    RParam ρ =
      fun ε ↦
        min ((-Real.log ε) ^ (1 / 2 : ℝ)) ((qParam ρ ε / wParam ρ ε) ^ (-(1 / 2 : ℝ))) := rfl

/-- Applied formula for `RParam`. -/
@[simp, grind =]
theorem RParam_apply (ρ : ℝ → ℝ) (ε : ℝ) :
    RParam ρ ε =
      min ((-Real.log ε) ^ (1 / 2 : ℝ)) ((qParam ρ ε / wParam ρ ε) ^ (-(1 / 2 : ℝ))) := rfl

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_rpow_neg_atTop_nhds_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (-p)) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop hp

/-- For sufficiently small $\varepsilon > 0$, $s(\varepsilon) > 0$. -/
theorem eventually_sParam_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < sParam ε := by
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  rw [sParam_apply]
  exact mul_pos (inv_pos.mpr hε) (Real.rpow_pos_of_pos hL _)

/-- Asymptotic equivalence $\ln s(\varepsilon) / (-\ln \varepsilon) \to 1$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_log_sParam_div_neg_log :
    Tendsto (fun ε : ℝ ↦ Real.log (sParam ε) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _ using by simp [Real.rpow_one]
  have hlim : Tendsto
      (fun ε : ℝ ↦ 1 - 2 * (Real.log (-Real.log ε) / (-Real.log ε))) (𝓝[>] 0) (𝓝 1) := by
    have hcomp := (hlog.comp tendsto_neg_log_nhdsGT_zero).const_mul 2
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  rw [sParam_apply, Real.log_mul (inv_ne_zero hε.ne') (Real.rpow_pos_of_pos hL _).ne',
    Real.log_inv, Real.log_rpow hL]
  have hlog_ne : Real.log ε ≠ 0 := by linarith
  field_simp [hL.ne', hlog_ne]
  ring

/-- Divergence $s(\varepsilon) \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_sParam_atTop : Tendsto sParam (𝓝[>] 0) atTop := by
  have hlog_s : Tendsto (fun ε : ℝ ↦ Real.log (sParam ε)) (𝓝[>] 0) atTop := by
    refine (tendsto_log_sParam_div_neg_log.pos_mul_atTop zero_lt_one
      tendsto_neg_log_nhdsGT_zero).congr' ?_
    filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hL
    exact div_mul_cancel₀ _ hL.ne'
  refine (Real.tendsto_exp_atTop.comp hlog_s).congr' ?_
  filter_upwards [eventually_sParam_pos] with ε hs
  exact Real.exp_log hs

/-- For every $\varepsilon > 0$ with $-\ln \varepsilon > 0$, $\delta(\varepsilon) > 0$. -/
theorem eventually_δParam_pos (ρ : ℝ → ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δParam ρ ε := by
  filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hL
  rw [δParam_apply]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (Real.rpow_pos_of_pos hL _) (le_max_right _ _))

/-- Pointwise covariance domination: whenever $|\rho| \le 1$, we have
$|\rho(t)| \le \delta(\varepsilon)^2$ for all $t \ge s(\varepsilon)$ and
$-\ln \varepsilon > 0$. -/
theorem abs_cov_le_δParam_sq {ρ : ℝ → ℝ} (hbd : ∀ t : ℝ, |ρ t| ≤ 1) {ε : ℝ}
    (hL : 0 < -Real.log ε) {t : ℝ} (ht : sParam ε ≤ t) :
    |ρ t| ≤ (δParam ρ ε) ^ 2 := by
  rw [δParam_apply, Real.sq_sqrt (le_trans (Real.rpow_pos_of_pos hL _).le (le_max_right _ _))]
  have hsup_bdd : BddAbove ((fun u : ℝ ↦ |ρ u|) '' Set.Ici (sParam ε)) :=
    ⟨1, by rintro _ ⟨u, _, rfl⟩; exact hbd u⟩
  exact le_trans (le_csSup hsup_bdd ⟨t, ht, rfl⟩) (le_max_left _ _)

/-- Vanishing of $\delta^2(\varepsilon) (-\ln \varepsilon) \to 0$ under `HasLogCovDecay ρ`. -/
theorem tendsto_δSqParam_mul_neg_log {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ δSqParam ρ ε * (-Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hml := hρ.tendsto_mul_log
  have hnorm : Tendsto (fun t : ℝ ↦ |ρ t| * Real.log t) atTop (𝓝 0) := by
    have habs : Tendsto (fun t : ℝ ↦ |ρ t * Real.log t|) atTop (𝓝 0) := by
      simpa [abs_zero] using hml.abs
    refine habs.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [abs_mul, abs_of_pos (Real.log_pos ht)]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hnorm.eventually (Metric.ball_mem_nhds 0 (half_pos hη)))
  filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_sParam_atTop.eventually (eventually_gt_atTop (max M 2)),
    tendsto_log_sParam_div_neg_log.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with ε hL hsM hrat
  have hs1 : 1 < sParam ε := by linarith [le_max_right M 2]
  have hls_pos : 0 < Real.log (sParam ε) := Real.log_pos hs1
  have hsup_nn : 0 ≤ δSqParam ρ ε := by
    rw [δSqParam_apply]
    have hbdd : BddAbove ((fun t : ℝ ↦ |ρ t|) '' Set.Ici (sParam ε)) :=
      ⟨1, by rintro _ ⟨u, _, rfl⟩; exact hbd u⟩
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨sParam ε, le_rfl, rfl⟩)
  have hsup_le : δSqParam ρ ε ≤ (η / 2) / Real.log (sParam ε) := by
    rw [δSqParam_apply]
    refine csSup_le ⟨|ρ (sParam ε)|, sParam ε, le_rfl, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have htM : M ≤ t := le_trans (le_max_left M 2) (le_trans hsM.le ht)
    have ht1 : 1 < t := lt_of_lt_of_le hs1 ht
    have hlt_pos : 0 < Real.log t := Real.log_pos ht1
    have hball : |ρ t| * Real.log t < η / 2 := by
      have hdist := hM t htM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) hlt_pos.le)] at hdist
      exact hdist
    have h1 : |ρ t| ≤ (η / 2) / Real.log t := (le_div_iff₀ hlt_pos).mpr hball.le
    have hlog_le : Real.log (sParam ε) ≤ Real.log t :=
      Real.log_le_log (zero_lt_one.trans hs1) ht
    exact le_trans h1 (div_le_div_of_nonneg_left (half_pos hη).le hls_pos hlog_le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsup_nn hL.le)]
  have hL_lt : -Real.log ε < 2 * Real.log (sParam ε) := by
    have h1 := (lt_div_iff₀ hL).mp hrat
    linarith
  have hmul : δSqParam ρ ε * (-Real.log ε) ≤ ((η / 2) / Real.log (sParam ε)) * (-Real.log ε) :=
    mul_le_mul_of_nonneg_right hsup_le hL.le
  have hmul2 : ((η / 2) / Real.log (sParam ε)) * (-Real.log ε) < η := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hls_pos]
    nlinarith
  exact lt_of_le_of_lt hmul hmul2

/-- Vanishing of $\delta(\varepsilon)^2 (-\ln \varepsilon) \to 0$ under `HasLogCovDecay ρ`. -/
theorem tendsto_δParam_sq_mul_neg_log {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ (δParam ρ ε) ^ 2 * (-Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_δSqParam_mul_neg_log hρ hbd
  have h2 : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ (-(1 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop_nhds_zero zero_lt_one).comp tendsto_neg_log_nhdsGT_zero
  have hmax : Tendsto
      (fun ε : ℝ ↦ max (δSqParam ρ ε * (-Real.log ε)) ((-Real.log ε) ^ (-(1 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [max_self] using h1.max h2
  refine hmax.congr' ?_
  filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hL
  have hpow : (-Real.log ε) ^ (-(2 : ℝ)) * (-Real.log ε) = (-Real.log ε) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1; ring
  rw [δParam_apply, Real.sq_sqrt (le_trans (Real.rpow_pos_of_pos hL _).le (le_max_right _ _)),
    max_mul_of_nonneg _ _ hL.le, hpow]

/-- Eventually $\delta(\varepsilon) < 1$ as $\varepsilon \to 0^+$. -/
theorem eventually_δParam_lt_one {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), δParam ρ ε < 1 := by
  filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (1 : ℝ)),
    (tendsto_δParam_sq_mul_neg_log hρ hbd).eventually (Iio_mem_nhds zero_lt_one)] with ε hL hsq
  have hδ_nn : 0 ≤ δParam ρ ε := by rw [δParam_apply]; exact Real.sqrt_nonneg _
  have hδ2 : (δParam ρ ε) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Eventually $h(\varepsilon) > 0$ as $\varepsilon \to 0^+$. -/
theorem eventually_hParam_pos (ρ : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < hParam ρ ε := by
  filter_upwards [self_mem_nhdsWithin, eventually_δParam_pos ρ,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hδ hL
  rw [hParam_apply]
  exact mul_pos (inv_pos.mpr hε) (Real.sqrt_pos.mpr (mul_pos hδ (Real.rpow_pos_of_pos hL _)))

/-- Divergence $h(\varepsilon) \varepsilon / \delta(\varepsilon) \to +\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_hParam_mul_div_δParam {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ hParam ρ ε * ε / δParam ρ ε) (𝓝[>] 0) atTop := by
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (δParam ρ ε) ^ 2 * (-Real.log ε) := by
    filter_upwards [eventually_δParam_pos ρ,
      tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hδ hL
    exact mul_pos (sq_pos_of_pos hδ) hL
  have hto0 : Tendsto (fun ε : ℝ ↦ (δParam ρ ε) ^ 2 * (-Real.log ε)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_δParam_sq_mul_neg_log hρ hbd) hpos_ev
  have hinv : Tendsto (fun ε : ℝ ↦ ((δParam ρ ε) ^ 2 * (-Real.log ε))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hto0
  have hpow : Tendsto
      (fun ε : ℝ ↦ (((δParam ρ ε) ^ 2 * (-Real.log ε))⁻¹) ^ (1 / 4 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hinv
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_δParam_pos ρ,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hδ hL
  have hcancel : hParam ρ ε * ε = Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) := by
    rw [hParam_apply, mul_right_comm, inv_mul_cancel₀ hε.ne', one_mul]
  rw [hcancel]
  have hδ2L : 0 < (δParam ρ ε) ^ 2 * (-Real.log ε) := mul_pos (sq_pos_of_pos hδ) hL
  have h1 : (((δParam ρ ε) ^ 2 * (-Real.log ε))⁻¹) ^ (1 / 4 : ℝ) =
      (δParam ρ ε) ^ (-(1 / 2 : ℝ)) * (-Real.log ε) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.inv_rpow hδ2L.le, Real.mul_rpow (sq_pos_of_pos hδ).le hL.le, mul_inv,
      ← Real.rpow_neg (sq_pos_of_pos hδ).le, ← Real.rpow_neg hL.le, ← Real.rpow_two,
      ← Real.rpow_mul hδ.le]
    congr 2; ring
  have h2 : Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) / δParam ρ ε =
      (δParam ρ ε) ^ (-(1 / 2 : ℝ)) * (-Real.log ε) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hδ.le (Real.rpow_pos_of_pos hL _).le,
      ← Real.rpow_mul hL.le, show -(1 / 2 : ℝ) * (1 / 2 : ℝ) = -(1 / 4 : ℝ) by ring,
      div_eq_mul_inv, mul_right_comm]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hδ]
    congr 1; ring
  rw [h1, h2]

/-- Vanishing $h(\varepsilon) \varepsilon \sqrt{-2 \ln \varepsilon} \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_hParam_mul_sqrt_neg_two_log {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ hParam ρ ε * ε * Real.sqrt (-2 * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto
      (fun ε : ℝ ↦ Real.sqrt 2 * ((δParam ρ ε) ^ 2 * (-Real.log ε)) ^ (1 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
    have h0 : Tendsto (fun ε : ℝ ↦ ((δParam ρ ε) ^ 2 * (-Real.log ε)) ^ (1 / 4 : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        hc.tendsto.comp (tendsto_δParam_sq_mul_neg_log hρ hbd)
    simpa using h0.const_mul (Real.sqrt 2)
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_δParam_pos ρ,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hδ hL
  have hε_cancel : hParam ρ ε * ε = Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) := by
    rw [hParam_apply, mul_right_comm, inv_mul_cancel₀ hε.ne', one_mul]
  rw [hε_cancel, show -2 * Real.log ε = 2 * (-Real.log ε) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hLsq : Real.sqrt (-Real.log ε) = (-Real.log ε) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have h1 : Real.sqrt (δParam ρ ε * (-Real.log ε) ^ (-(1 / 2 : ℝ))) =
      δParam ρ ε ^ (1 / 2 : ℝ) * (-Real.log ε) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hδ.le (Real.rpow_pos_of_pos hL _).le,
      ← Real.rpow_mul hL.le]
    congr 2; ring
  have h2 : ((δParam ρ ε) ^ 2 * (-Real.log ε)) ^ (1 / 4 : ℝ) =
      δParam ρ ε ^ (1 / 2 : ℝ) * (-Real.log ε) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (sq_pos_of_pos hδ).le hL.le, ← Real.rpow_two, ← Real.rpow_mul hδ.le]
    congr 2; ring
  rw [h1, h2, hLsq]
  have hLpow : (-Real.log ε) ^ (-(1 / 4 : ℝ)) * (-Real.log ε) ^ (1 / 2 : ℝ) =
      (-Real.log ε) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1; ring
  calc
    Real.sqrt 2 * (δParam ρ ε ^ (1 / 2 : ℝ) * (-Real.log ε) ^ (1 / 4 : ℝ))
      = δParam ρ ε ^ (1 / 2 : ℝ) *
          ((-Real.log ε) ^ (-(1 / 4 : ℝ)) * (-Real.log ε) ^ (1 / 2 : ℝ)) * Real.sqrt 2 := by
        rw [hLpow]; ring
    _ = δParam ρ ε ^ (1 / 2 : ℝ) * (-Real.log ε) ^ (-(1 / 4 : ℝ)) *
          (Real.sqrt 2 * (-Real.log ε) ^ (1 / 2 : ℝ)) := by ring

/-- Vanishing of $q(\varepsilon) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_qParam_zero {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (qParam ρ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_gaussianQ_atTop.comp (tendsto_hParam_mul_div_δParam hρ hbd)

/-- Positivity $0 < q(\varepsilon)$ for every $\varepsilon$. -/
theorem qParam_pos (ρ : ℝ → ℝ) (ε : ℝ) : 0 < qParam ρ ε :=
  gaussianQ_pos _

/-- Positivity $0 < w(\varepsilon)$ for every $\varepsilon$. -/
theorem wParam_pos (ρ : ℝ → ℝ) (ε : ℝ) : 0 < wParam ρ ε :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (qParam_pos ρ ε)) (le_max_left _ _)

/-- Vanishing $w(\varepsilon) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_wParam_zero {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (wParam ρ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (qParam ρ ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_qParam_zero hρ hbd)
  have h2 : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_neg_log_nhdsGT_zero
  simpa [wParam_def, max_self] using h1.max h2

/-- Eventually $\ell(\varepsilon) > 0$ as $\varepsilon \to 0^+$. -/
theorem eventually_ℓParam_pos (ρ : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ℓParam ρ ε := by
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  rw [ℓParam_apply]
  exact mul_pos (inv_pos.mpr (mul_pos hε (Real.sqrt_pos.mpr hL))) (wParam_pos ρ ε)

/-- Vanishing $\varepsilon \sqrt{-\ln \varepsilon} \cdot \ell(\varepsilon) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_mul_sqrt_neg_log_mul_ℓParam {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ ε * Real.sqrt (-Real.log ε) * ℓParam ρ ε) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_wParam_zero hρ hbd).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  rw [ℓParam_apply, mul_inv_cancel_left₀ (mul_pos hε (Real.sqrt_pos.mpr hL)).ne']

/-- Vanishing $s(\varepsilon) / \ell(\varepsilon) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_sParam_div_ℓParam (ρ : ℝ → ℝ) :
    Tendsto (fun ε : ℝ ↦ sParam ε / ℓParam ρ ε) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ (-(1 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop_nhds_zero zero_lt_one).comp tendsto_neg_log_nhdsGT_zero
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_sParam_pos, eventually_ℓParam_pos ρ] with ε hs hℓ
    exact div_nonneg hs.le hℓ.le
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
    have hw_ge : (-Real.log ε) ^ (-(1 / 2 : ℝ)) ≤ wParam ρ ε := le_max_right _ _
    have hLsq : Real.sqrt (-Real.log ε) = (-Real.log ε) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hsimp : sParam ε / ℓParam ρ ε = (-Real.log ε) ^ (-(3 / 2 : ℝ)) / wParam ρ ε := by
      rw [sParam_apply, ℓParam_apply, div_eq_mul_inv, mul_inv, inv_inv, hLsq]
      have hmul :
          ε⁻¹ * (-Real.log ε) ^ (-(2 : ℝ)) * (ε * (-Real.log ε) ^ (1 / 2 : ℝ)) =
            (-Real.log ε) ^ (-(3 / 2 : ℝ)) := by
        rw [show ε⁻¹ * (-Real.log ε) ^ (-(2 : ℝ)) * (ε * (-Real.log ε) ^ (1 / 2 : ℝ)) =
            (ε⁻¹ * ε) * ((-Real.log ε) ^ (-(2 : ℝ)) * (-Real.log ε) ^ (1 / 2 : ℝ)) by ring,
          inv_mul_cancel₀ hε.ne', one_mul, ← Real.rpow_add hL]
        congr 1; ring
      rw [← mul_assoc, hmul, ← div_eq_mul_inv]
    rw [hsimp]
    have hdiv_le : (-Real.log ε) ^ (-(3 / 2 : ℝ)) / wParam ρ ε ≤
        (-Real.log ε) ^ (-(3 / 2 : ℝ)) / (-Real.log ε) ^ (-(1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hL _).le
        (Real.rpow_pos_of_pos hL _) hw_ge
    refine le_trans hdiv_le (le_of_eq ?_)
    rw [← Real.rpow_sub hL]
    congr 1; ring

/-- Vanishing $q(\varepsilon) / w(\varepsilon) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_qParam_div_wParam {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ qParam ρ ε / wParam ρ ε) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun ε : ℝ ↦ Real.sqrt (qParam ρ ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_qParam_zero hρ hbd)
  refine squeeze_zero' ?_ ?_ hupper
  · exact .of_forall fun ε ↦ div_nonneg (qParam_pos ρ ε).le (wParam_pos ρ ε).le
  · refine .of_forall fun ε ↦ ?_
    have hq := qParam_pos ρ ε
    have hle : qParam ρ ε / wParam ρ ε ≤ qParam ρ ε / Real.sqrt (qParam ρ ε) :=
      div_le_div_of_nonneg_left hq.le (Real.sqrt_pos.mpr hq) (le_max_left _ _)
    refine le_trans hle (le_of_eq ?_)
    rw [Real.div_sqrt]

/-- Vanishing $q(\varepsilon) / (\ell(\varepsilon) \varepsilon \sqrt{-\ln \varepsilon}) \to 0$
as $\varepsilon \to 0^+$. -/
theorem tendsto_qParam_div_ℓParam_mul {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ qParam ρ ε / (ℓParam ρ ε * ε * Real.sqrt (-Real.log ε)))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_qParam_div_wParam hρ hbd).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
  have hsq : Real.sqrt (-Real.log ε) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [ℓParam_apply]
  have hden : (ε * Real.sqrt (-Real.log ε))⁻¹ * wParam ρ ε * ε * Real.sqrt (-Real.log ε) =
      wParam ρ ε := by
    field_simp [hε.ne', hsq]
  rw [hden]

/-- Divergence $R(\varepsilon) \to +\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_RParam_atTop {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto (RParam ρ) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_neg_log_nhdsGT_zero
  have hqw_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < qParam ρ ε / wParam ρ ε :=
    .of_forall fun ε ↦ div_pos (qParam_pos ρ ε) (wParam_pos ρ ε)
  have hqw_0 : Tendsto (fun ε : ℝ ↦ qParam ρ ε / wParam ρ ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_qParam_div_wParam hρ hbd) hqw_pos
  have h2 : Tendsto (fun ε : ℝ ↦ (qParam ρ ε / wParam ρ ε) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
    have hinv := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_inv_nhdsGT_zero.comp hqw_0)
    refine hinv.congr' ?_
    filter_upwards [hqw_pos] with ε hpos
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards
    [h1.eventually (eventually_ge_atTop M), h2.eventually (eventually_ge_atTop M)] with
    ε hM1 hM2
  rw [RParam_apply]
  exact le_min hM1 hM2

/-- Slow growth $R(\varepsilon) / (-\ln \varepsilon) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_RParam_div_neg_log (ρ : ℝ → ℝ) :
    Tendsto (fun ε : ℝ ↦ RParam ρ ε / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun ε : ℝ ↦ (-Real.log ε) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_neg_log_nhdsGT_zero
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hL
    have hR_nn : 0 ≤ RParam ρ ε := by
      rw [RParam_apply]
      exact le_min (Real.rpow_pos_of_pos hL _).le
        (Real.rpow_pos_of_pos (div_pos (qParam_pos ρ ε) (wParam_pos ρ ε)) _).le
    exact div_nonneg hR_nn hL.le
  · filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with
      ε hL
    have hR_le : RParam ρ ε ≤ (-Real.log ε) ^ (1 / 2 : ℝ) := min_le_left _ _
    refine le_trans (div_le_div_of_nonneg_right hR_le hL.le) (le_of_eq ?_)
    have heq : (-Real.log ε) ^ (1 / 2 : ℝ) / (-Real.log ε) =
        (-Real.log ε) ^ (1 / 2 : ℝ) / (-Real.log ε) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [heq, ← Real.rpow_sub hL]
    congr 1; ring

/-- Vanishing $R(\varepsilon) q(\varepsilon) / (\ell(\varepsilon) \varepsilon
\sqrt{-\ln \varepsilon}) \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_RParam_mul_qParam_div_ℓParam_mul {ρ : ℝ → ℝ} (hρ : HasLogCovDecay ρ)
    (hbd : ∀ t : ℝ, |ρ t| ≤ 1) :
    Tendsto
      (fun ε : ℝ ↦ RParam ρ ε * qParam ρ ε / (ℓParam ρ ε * ε * Real.sqrt (-Real.log ε)))
      (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun ε : ℝ ↦ (qParam ρ ε / wParam ρ ε) ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hc.tendsto.comp (tendsto_qParam_div_wParam hρ hbd)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin, eventually_ℓParam_pos ρ,
      tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hℓ hL
    have hR_nn : 0 ≤ RParam ρ ε := by
      rw [RParam_apply]
      exact le_min (Real.rpow_pos_of_pos hL _).le
        (Real.rpow_pos_of_pos (div_pos (qParam_pos ρ ε) (wParam_pos ρ ε)) _).le
    exact div_nonneg (mul_nonneg hR_nn (qParam_pos ρ ε).le)
      (mul_pos (mul_pos hℓ hε) (Real.sqrt_pos.mpr hL)).le
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_neg_log_nhdsGT_zero.eventually (eventually_gt_atTop (0 : ℝ))] with ε hε hL
    have hsq : Real.sqrt (-Real.log ε) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hden : ℓParam ρ ε * ε * Real.sqrt (-Real.log ε) = wParam ρ ε := by
      rw [ℓParam_apply]
      field_simp [hε.ne', hsq]
    rw [hden, mul_div_assoc]
    have hqw_pos : 0 < qParam ρ ε / wParam ρ ε := div_pos (qParam_pos ρ ε) (wParam_pos ρ ε)
    have hR_le : RParam ρ ε ≤ (qParam ρ ε / wParam ρ ε) ^ (-(1 / 2 : ℝ)) := min_le_right _ _
    refine le_trans (mul_le_mul_of_nonneg_right hR_le hqw_pos.le) (le_of_eq ?_)
    rw [← Real.rpow_add_one hqw_pos.ne']
    congr 1; ring

/-- Corollary: $\sigma(\varepsilon) \sim \tau(\varepsilon, r)$ for `RParam ρ` at $v = 1$. -/
theorem sigma_asymp_tau_RParam (α r : ℝ) (ρ : ℝ → ℝ) :
    Tendsto
      (fun ε : ℝ ↦ cutoffSigma α 1 (RParam ρ) ε / thresholdTau α 1 r ε)
      (𝓝[>] 0) (𝓝 1) :=
  sigma_asymp_tau_one α r (tendsto_RParam_div_neg_log ρ)

end

end Papers.arxiv_2012_03222
