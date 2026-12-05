/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.Defs

import Papers.arxiv_2002_00399.PeakonPairing
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Two-Peakon Weak Solutions, Traveling Peakons, and the Peakon ODE System

This module establishes the equivalence between space-time two-peakon weak solutions of the
`ab`-family of equations and classical solutions of the `4 × 4` two-peakon ODE system, together
with single-peakon traveling-wave weak solutions and space-time reflection invariance, for
*Non-uniqueness for the ab-family of equations* by John Holmes and Rajan Puri
(`arXiv:2002.00399v1`).

## Main declarations

- `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_of_ode`: unconditional ODE-to-PDE sufficiency
  showing that every classical solution of `Papers.arxiv_2002_00399.IsTwoPeakonODESol` on an open
  time set `I` defines a weak solution of the `ab`-equation on `I`.
- `Papers.arxiv_2002_00399.singlePeakon_isABWeakSolution`: every single traveling peakon
  `u(x, t) = c exp(-|x - (q₀ + (1 - a) c² t)|)` is a global weak solution of the `ab`-equation.
- `Papers.arxiv_2002_00399.isTwoPeakonODESol_reflect`: space-time reflection `(t, x) ↦ (T - t, -x)`
  maps any solution `(q₁, q₂, p₁, p₂)` of `Papers.arxiv_2002_00399.IsTwoPeakonODESol` to
  `(-q₁(T - ·), -q₂(T - ·), p₁(T - ·), p₂(T - ·))`.
- `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_iff_ode`: sharp non-degenerate PDE-to-ODE
  equivalence for continuous trajectories `(q₁, q₂, p₁, p₂)` with `q₁(t) ≠ q₂(t)`, `p₁(t) ≠ 0`,
  `p₂(t) ≠ 0` on an open time set `I` (automatically upgrading continuity to classical
  differentiability).

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2, Lemma 2.1, Eqs. (7)–(8) (lines 195–209):
    `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_of_ode`,
    `Papers.arxiv_2002_00399.singlePeakon_isABWeakSolution`,
    `Papers.arxiv_2002_00399.isTwoPeakonODESol_reflect`,
    `Papers.arxiv_2002_00399.twoPeakon_isABWeakSolution_iff_ode`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open MeasureTheory Filter TopologicalSpace
open scoped ContDiff ENNReal Topology SchwartzMap LineDeriv

/-! ## 1. ODE-to-PDE Sufficiency, Single Traveling Peakons, and Space-Time Reflection -/

private lemma integrable_of_aestronglyMeasurable_bdd_on_compact {f : ℝ → ℂ} {K : Set ℝ}
    (hK : IsCompact K) (hsupp : ∀ t ∉ K, f t = 0)
    (hmeas : AEStronglyMeasurable f (volume.restrict K))
    {M : ℝ} (hbdd : ∀ t ∈ K, ‖f t‖ ≤ M) : Integrable f volume := by
  have hfK : IntegrableOn f K volume := by
    have : Fact (volume K < (∞ : ℝ≥0∞)) := ⟨hK.measure_lt_top⟩
    exact memLp_one_iff_integrable.mp
      ((memLp_top_of_bound hmeas M
        ((ae_restrict_iff' hK.isClosed.measurableSet).mpr (.of_forall hbdd))).mono_exponent
        (by simp))
  have hind : K.indicator f = f := Set.indicator_eq_self.mpr fun t ht ↦
    by_contra fun hnK ↦ ht (hsupp t hnK)
  rwa [← hind, integrable_indicator_iff hK.isClosed.measurableSet]

private def twoPeakonSpatialPairing (a b : ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  -(2 * (twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₁ t) +
    2 * ((p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ (q₁ t) +
    2 * (twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℂ) * ψ (q₂ t) +
    2 * ((p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ) * ∂_{(1 : ℝ)} ψ (q₂ t))

private lemma abs_twoPeakonPRHS_le (b q₁ q₂ p₁ p₂ : ℝ) :
    |twoPeakonP1RHS b q₁ q₂ p₁ p₂| ≤ |2 - b| * |p₁| * |p₂| * (|p₁| + |p₂|) ∧
      |twoPeakonP2RHS b q₁ q₂ p₁ p₂| ≤ |2 - b| * |p₁| * |p₂| * (|p₁| + |p₂|) := by
  have hexp_le : Real.exp (-|q₁ - q₂|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hexp_pos : 0 ≤ Real.exp (-|q₁ - q₂|) := (Real.exp_pos _).le
  have hfactor : ∀ s : ℝ,
      |2 - b| * |ODE.scalarSgn s| * |p₁| * |p₂| * Real.exp (-|q₁ - q₂|) ≤
        |2 - b| * |p₁| * |p₂| := fun s ↦ by
    calc |2 - b| * |ODE.scalarSgn s| * |p₁| * |p₂| * Real.exp (-|q₁ - q₂|)
        ≤ |2 - b| * 1 * |p₁| * |p₂| * 1 := by gcongr; exact ODE.abs_scalarSgn_le_one s
      _ = |2 - b| * |p₁| * |p₂| := by ring
  constructor
  · rw [twoPeakonP1RHS_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hexp_pos]
    have h2 : |p₁ + p₂ * Real.exp (-|q₁ - q₂|)| ≤ |p₁| + |p₂| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg hexp_pos]
        gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hexp_le)
    exact mul_le_mul (hfactor _) h2 (abs_nonneg _) (by positivity)
  · rw [twoPeakonP2RHS_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hexp_pos]
    have h2 : |p₁ * Real.exp (-|q₁ - q₂|) + p₂| ≤ |p₁| + |p₂| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_nonneg hexp_pos]
        gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hexp_le)
    exact mul_le_mul (hfactor _) h2 (abs_nonneg _) (by positivity)

private lemma integrable_twoPeakon_spatial_pairing {a b : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    {K : Set ℝ} (hK : IsCompact K)
    (hq₁ : ContinuousOn q₁ K) (hq₂ : ContinuousOn q₂ K)
    (hp₁ : ContinuousOn p₁ K) (hp₂ : ContinuousOn p₂ K)
    (ψ : 𝓢(ℝ, ℂ)) {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η) {f₂ : ℝ → ℂ}
    (hf₂_supp : ∀ t ∉ K, f₂ t = 0)
    (hf₂_K : Set.EqOn f₂ (fun t ↦ twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ t * (η t : ℂ)) K) :
    Integrable f₂ volume := by
  have hKM : MeasurableSet K := hK.isClosed.measurableSet
  have hq1_meas : AEMeasurable q₁ (volume.restrict K) := (hq₁.aestronglyMeasurable hKM).aemeasurable
  have hq2_meas : AEMeasurable q₂ (volume.restrict K) := (hq₂.aestronglyMeasurable hKM).aemeasurable
  have hp1_meas : AEMeasurable p₁ (volume.restrict K) := (hp₁.aestronglyMeasurable hKM).aemeasurable
  have hp2_meas : AEMeasurable p₂ (volume.restrict K) := (hp₂.aestronglyMeasurable hKM).aemeasurable
  have hexp_meas : AEMeasurable (fun t ↦ Real.exp (-|q₁ t - q₂ t|)) (volume.restrict K) :=
    Real.measurable_exp.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hq1_meas.sub hq2_meas)).neg
  have hP1_meas : AEMeasurable (fun t ↦ twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t))
      (volume.restrict K) := by
    simp_rw [twoPeakonP1RHS_def]
    exact (((((aemeasurable_const.mul (measurable_scalarSgn.comp_aemeasurable
      (hq2_meas.sub hq1_meas))).mul hp1_meas).mul hp2_meas).mul hexp_meas).mul
      (hp1_meas.add (hp2_meas.mul hexp_meas)))
  have hP2_meas : AEMeasurable (fun t ↦ twoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t))
      (volume.restrict K) := by
    simp_rw [twoPeakonP2RHS_def]
    exact (((((aemeasurable_const.mul (measurable_scalarSgn.comp_aemeasurable
      (hq1_meas.sub hq2_meas))).mul hp1_meas).mul hp2_meas).mul hexp_meas).mul
      ((hp1_meas.mul hexp_meas).add hp2_meas))
  have hexp1 : ContinuousOn (fun t ↦ Real.exp (-|q₁ t - q₂ t|)) K :=
    Real.continuous_exp.comp_continuousOn (continuous_abs.comp_continuousOn (hq₁.sub hq₂)).neg
  have hexp2 : ContinuousOn (fun t ↦ Real.exp (-2 * |q₁ t - q₂ t|)) K :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuous_abs.comp_continuousOn (hq₁.sub hq₂)))
  have hQ1_cont : ContinuousOn (fun t ↦ p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) K := by
    simp_rw [twoPeakonQ1RHS_def]
    exact hp₁.mul (((continuousOn_const.mul (hp₁.pow 2)).add
      (((continuousOn_const.mul hp₁).mul hp₂).mul hexp1)).add
      ((continuousOn_const.mul (hp₂.pow 2)).mul hexp2))
  have hQ2_cont : ContinuousOn (fun t ↦ p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) K := by
    simp_rw [twoPeakonQ2RHS_def]
    exact hp₂.mul (((continuousOn_const.mul (hp₂.pow 2)).add
      (((continuousOn_const.mul hp₁).mul hp₂).mul hexp1)).add
      ((continuousOn_const.mul (hp₁.pow 2)).mul hexp2))
  have hS_meas : AEStronglyMeasurable (twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ)
      (volume.restrict K) := by
    unfold twoPeakonSpatialPairing
    have hc2 : AEStronglyMeasurable (fun _ : ℝ ↦ (2 : ℂ)) (volume.restrict K) :=
      aestronglyMeasurable_const
    have hψq1 : AEStronglyMeasurable (fun t ↦ ψ (q₁ t)) (volume.restrict K) :=
      (ψ.continuous.comp_continuousOn hq₁).aestronglyMeasurable hKM
    have hψq2 : AEStronglyMeasurable (fun t ↦ ψ (q₂ t)) (volume.restrict K) :=
      (ψ.continuous.comp_continuousOn hq₂).aestronglyMeasurable hKM
    have hdψq1 : AEStronglyMeasurable (fun t ↦ ∂_{(1 : ℝ)} ψ (q₁ t)) (volume.restrict K) :=
      ((∂_{(1 : ℝ)} ψ).continuous.comp_continuousOn hq₁).aestronglyMeasurable hKM
    have hdψq2 : AEStronglyMeasurable (fun t ↦ ∂_{(1 : ℝ)} ψ (q₂ t)) (volume.restrict K) :=
      ((∂_{(1 : ℝ)} ψ).continuous.comp_continuousOn hq₂).aestronglyMeasurable hKM
    have hQ1_m : AEStronglyMeasurable
        (fun t ↦ ((p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ))
        (volume.restrict K) :=
      (Complex.continuous_ofReal.comp_continuousOn hQ1_cont).aestronglyMeasurable hKM
    have hQ2_m : AEStronglyMeasurable
        (fun t ↦ ((p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t) : ℝ) : ℂ))
        (volume.restrict K) :=
      (Complex.continuous_ofReal.comp_continuousOn hQ2_cont).aestronglyMeasurable hKM
    have ht1 := (hc2.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hP1_meas.aestronglyMeasurable)).mul hψq1
    have ht2 := (hc2.mul hQ1_m).mul hdψq1
    have ht3 := (hc2.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hP2_meas.aestronglyMeasurable)).mul hψq2
    have ht4 := (hc2.mul hQ2_m).mul hdψq2
    exact (((ht1.add ht2).add ht3).add ht4).neg
  have hf₂_measK : AEStronglyMeasurable f₂ (volume.restrict K) :=
    (hS_meas.mul ((Complex.continuous_ofReal.comp hηs.continuous).continuousOn.aestronglyMeasurable
      hKM)).congr ((ae_restrict_iff' hKM).mpr (.of_forall fun t ht ↦ (hf₂_K ht).symm))
  let Sbnd : ℝ → ℝ := fun t ↦
    (2 * (|2 - b| * |p₁ t| * |p₂ t| * (|p₁ t| + |p₂ t|)) * ‖ψ (q₁ t)‖ +
      2 * |p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)| * ‖∂_{(1 : ℝ)} ψ (q₁ t)‖ +
      2 * (|2 - b| * |p₁ t| * |p₂ t| * (|p₁ t| + |p₂ t|)) * ‖ψ (q₂ t)‖ +
      2 * |p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)| * ‖∂_{(1 : ℝ)} ψ (q₂ t)‖) *
      |η t|
  have hSbnd_cont : ContinuousOn Sbnd K := by
    have hc2 : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) K := continuousOn_const
    have hcb : ContinuousOn (fun _ : ℝ ↦ |2 - b|) K := continuousOn_const
    have hp1a := continuous_abs.comp_continuousOn hp₁
    have hp2a := continuous_abs.comp_continuousOn hp₂
    have hp_prod := (((hcb.mul hp1a).mul hp2a).mul (hp1a.add hp2a))
    have h1 := (hc2.mul hp_prod).mul
      (continuous_norm.comp_continuousOn (ψ.continuous.comp_continuousOn hq₁))
    have h2 := (hc2.mul (continuous_abs.comp_continuousOn hQ1_cont)).mul
      (continuous_norm.comp_continuousOn ((∂_{(1 : ℝ)} ψ).continuous.comp_continuousOn hq₁))
    have h3 := (hc2.mul hp_prod).mul
      (continuous_norm.comp_continuousOn (ψ.continuous.comp_continuousOn hq₂))
    have h4 := (hc2.mul (continuous_abs.comp_continuousOn hQ2_cont)).mul
      (continuous_norm.comp_continuousOn ((∂_{(1 : ℝ)} ψ).continuous.comp_continuousOn hq₂))
    exact (((h1.add h2).add h3).add h4).mul (continuous_abs.comp hηs.continuous).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hSbnd_cont
  refine integrable_of_aestronglyMeasurable_bdd_on_compact hK hf₂_supp hf₂_measK (M := M₂)
    fun t htK ↦ ?_
  obtain ⟨hP1_le, hP2_le⟩ := abs_twoPeakonPRHS_le b (q₁ t) (q₂ t) (p₁ t) (p₂ t)
  have hS_norm : ‖twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ t‖ ≤
      2 * (|2 - b| * |p₁ t| * |p₂ t| * (|p₁ t| + |p₂ t|)) * ‖ψ (q₁ t)‖ +
        2 * |p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)| * ‖∂_{(1 : ℝ)} ψ (q₁ t)‖ +
        2 * (|2 - b| * |p₁ t| * |p₂ t| * (|p₁ t| + |p₂ t|)) * ‖ψ (q₂ t)‖ +
        2 * |p₂ t * twoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)| * ‖∂_{(1 : ℝ)} ψ (q₂ t)‖ := by
    dsimp only [twoPeakonSpatialPairing]
    rw [norm_neg]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]; rfl
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]; rfl
  calc ‖f₂ t‖ = ‖twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ t‖ * |η t| := by
        rw [hf₂_K htK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ Sbnd t := mul_le_mul_of_nonneg_right hS_norm (abs_nonneg _)
    _ ≤ ‖Sbnd t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ M₂ := hM₂ t htK

/-- Any classical solution `(q₁, q₂, p₁, p₂)` of the `4 × 4` two-peakon ODE system on an open time
set `I` defines a distributional weak solution `twoPeakonProfile q₁ q₂ p₁ p₂` of the `ab`-equation
on `I`. -/
theorem twoPeakon_isABWeakSolution_of_ode {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hI : IsOpen I) (hode : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) :
    IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂) := by
  classical
  have hode_pt := isTwoPeakonODESol_iff.mp hode
  rw [isABWeakSolution_iff]
  refine ⟨twoPeakonProfileDeriv q₁ q₂ p₁ p₂,
    fun t _ ↦ hasWeakLineDerivOn_twoPeakonProfile q₁ q₂ p₁ p₂ t,
    fun t _ ↦ memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t,
    fun t _ ↦ memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t,
    fun φ η hηs hηc hηI ↦ ?_⟩
  set ψ : 𝓢(ℝ, ℂ) := schwartzHelmholtzInv φ
  have hψ : ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) = φ := sub_lineDerivOp_two_schwartzHelmholtzInv φ
  let g : ℝ → ℂ := fun t ↦ 2 * (p₁ t : ℂ) * ψ (q₁ t) + 2 * (p₂ t : ℂ) * ψ (q₂ t)
  let S : ℝ → ℂ := twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ
  have hg_eq : ∀ t ∈ I, memLpToDistr (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t) φ = g t :=
    fun t _ ↦ by rw [← hψ, memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two]
  have hS_eq : ∀ t ∈ I, abSpatialOp a b (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
      (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t) φ = S t := fun t _ ↦ by
    rw [← hψ, abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two]; rfl
  set K : Set ℝ := tsupport η
  have hhq1_cont : ContinuousOn q₁ I :=
    fun t ht ↦ (hode_pt t ht).1.continuousAt.continuousWithinAt
  have hhq2_cont : ContinuousOn q₂ I :=
    fun t ht ↦ (hode_pt t ht).2.1.continuousAt.continuousWithinAt
  have hhp1_cont : ContinuousOn p₁ I :=
    fun t ht ↦ (hode_pt t ht).2.2.1.continuousAt.continuousWithinAt
  have hhp2_cont : ContinuousOn p₂ I :=
    fun t ht ↦ (hode_pt t ht).2.2.2.continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g K := by
    have hc2 : ContinuousOn (fun _ : ℝ ↦ (2 : ℂ)) K := continuousOn_const
    exact ((hc2.mul (Complex.continuous_ofReal.comp_continuousOn (hhp1_cont.mono hηI))).mul
        (ψ.continuous.comp_continuousOn (hhq1_cont.mono hηI))).add
      ((hc2.mul (Complex.continuous_ofReal.comp_continuousOn (hhp2_cont.mono hηI))).mul
        (ψ.continuous.comp_continuousOn (hhq2_cont.mono hηI)))
  let f₁ : ℝ → ℂ := fun t ↦
    -(if ht : t ∈ I then
        memLpToDistr (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t) φ else 0) *
      ((deriv η t : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun t ↦
    (if ht : t ∈ I then
        abSpatialOp a b (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
          (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t) φ else 0) * (η t : ℂ)
  have hf₁_supp : ∀ t ∉ K, f₁ t = 0 := fun t htK ↦ by
    have hderiv0 : deriv η t = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp htK).deriv_eq.trans (deriv_const t (0 : ℝ))
    simp [f₁, hderiv0]
  have hf₂_supp : ∀ t ∉ K, f₂ t = 0 := fun t htK ↦ by
    simp [f₂, image_eq_zero_of_notMem_tsupport htK]
  have hf₁_K : Set.EqOn f₁ (fun t ↦ -g t * ((deriv η t : ℝ) : ℂ)) K := fun t htK ↦ by
    have htI : t ∈ I := hηI htK
    simp only [f₁, htI, ↓reduceDIte, hg_eq t htI]
  have hf₂_K : Set.EqOn f₂ (fun t ↦ S t * (η t : ℂ)) K := fun t htK ↦ by
    have htI : t ∈ I := hηI htK
    simp only [f₂, htI, ↓reduceDIte, hS_eq t htI]
  have hf₁_contK : ContinuousOn f₁ K :=
    (hg_cont.neg.mul (Complex.continuous_ofReal.comp
      (hηs.continuous_deriv (by simp))).continuousOn).congr hf₁_K
  obtain ⟨M₁, hM₁⟩ := hηc.exists_bound_of_continuousOn hf₁_contK
  have hf₁_int : Integrable f₁ volume :=
    integrable_of_aestronglyMeasurable_bdd_on_compact hηc hf₁_supp
      (hf₁_contK.aestronglyMeasurable hηc.isClosed.measurableSet) hM₁
  have hf₂_int : Integrable f₂ volume :=
    integrable_twoPeakon_spatial_pairing hηc (hhq1_cont.mono hηI) (hhq2_cont.mono hηI)
      (hhp1_cont.mono hηI) (hhp2_cont.mono hηI) ψ hηs hf₂_supp hf₂_K
  let F : ℝ → ℂ := fun t ↦ (if t ∈ I then g t else 0) * (η t : ℂ)
  have hF_deriv : ∀ t, HasDerivAt F (-(f₁ t + f₂ t)) t := fun t ↦ by
    by_cases htI : t ∈ I
    · have hdg : HasDerivAt g (-S t) t :=
        (hasDerivAt_twoPeakon_schwartz_pairing hode ψ htI).congr_deriv
          (by dsimp [S, twoPeakonSpatialPairing]; ring)
      have hdη : HasDerivAt (fun s : ℝ ↦ (η s : ℂ)) ((deriv η t : ℝ) : ℂ) t :=
        ((hηs.differentiable (by simp)) t).hasDerivAt.ofReal_comp
      have hFeq : F =ᶠ[𝓝 t] fun s ↦ g s * (η s : ℂ) :=
        Filter.eventually_of_mem (hI.mem_nhds htI) fun s hsI ↦ by simp [F, hsI]
      exact ((hdg.mul hdη).congr_of_eventuallyEq hFeq).congr_deriv (by
        simp only [f₁, f₂, htI, ↓reduceDIte, hg_eq t htI, hS_eq t htI]; ring)
    · have htK : t ∉ K := fun hmem ↦ htI (hηI hmem)
      have hzero : F =ᶠ[𝓝 t] 0 := by
        filter_upwards [hηc.isClosed.compl_mem_nhds htK] with s hsK
        simp [F, image_eq_zero_of_notMem_tsupport hsK]
      exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hzero).congr_deriv
        (by rw [hf₁_supp t htK, hf₂_supp t htK]; simp)
  have hF_cs : HasCompactSupport F := hηc.comp_left Complex.ofReal_zero |>.mul_left
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hF_cs
    exact (hF_cs.filter_mono atBot_le_cocompact).tendsto
  have hF_top : Tendsto F atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hF_cs
    exact (hF_cs.filter_mono atTop_le_cocompact).tendsto
  have hint_neg : (∫ t : ℝ, -(f₁ t + f₂ t)) = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hF_deriv (hf₁_int.add hf₂_int).neg hF_bot hF_top,
      sub_self]
  rw [integral_neg] at hint_neg
  exact ⟨hf₁_int, hf₂_int, neg_eq_zero.mp hint_neg⟩

/-- Every single traveling peakon `u(x, t) = c exp(-|x - (q₀ + (1 - a) c² t)|)` is a global
distributional weak solution of the `ab`-equation on `ℝ`. -/
theorem singlePeakon_isABWeakSolution (a b c q₀ : ℝ) :
    IsABWeakSolution a b Set.univ (fun x t ↦ peakonProfile c (q₀ + (1 - a) * c ^ 2 * t) x) := by
  let q : ℝ → ℝ := fun t ↦ q₀ + (1 - a) * c ^ 2 * t
  let p : ℝ → ℝ := fun _ ↦ c / 2
  have hode : IsTwoPeakonODESol a b Set.univ q q p p := by
    rw [isTwoPeakonODESol_iff]
    intro t _
    have hq_deriv : HasDerivAt q ((1 - a) * c ^ 2) t :=
      (((hasDerivAt_id t).const_mul ((1 - a) * c ^ 2)).const_add q₀).congr_deriv (by ring)
    have hp_deriv : HasDerivAt p 0 t := hasDerivAt_const t (c / 2)
    have hQ1 : twoPeakonQ1RHS a (q t) (q t) (p t) (p t) = (1 - a) * c ^ 2 := by
      simp only [twoPeakonQ1RHS_def, p, sub_self, abs_zero, neg_zero, mul_zero, Real.exp_zero,
        mul_one]
      ring
    have hQ2 : twoPeakonQ2RHS a (q t) (q t) (p t) (p t) = (1 - a) * c ^ 2 := by
      simp only [twoPeakonQ2RHS_def, p, sub_self, abs_zero, neg_zero, mul_zero, Real.exp_zero,
        mul_one]
      ring
    have hP1 : twoPeakonP1RHS b (q t) (q t) (p t) (p t) = 0 := by
      simp [twoPeakonP1RHS_def]
    have hP2 : twoPeakonP2RHS b (q t) (q t) (p t) (p t) = 0 := by
      simp [twoPeakonP2RHS_def]
    exact ⟨hq_deriv.congr_deriv hQ1.symm, hq_deriv.congr_deriv hQ2.symm,
      hp_deriv.congr_deriv hP1.symm, hp_deriv.congr_deriv hP2.symm⟩
  have heq : (fun x t ↦ peakonProfile c (q₀ + (1 - a) * c ^ 2 * t) x) =
      twoPeakonProfile q q p p := by
    ext x t
    simp only [twoPeakonProfile_def, peakonProfile_def, q, p]
    ring
  rw [heq]
  exact twoPeakon_isABWeakSolution_of_ode isOpen_univ hode

/-- Space-time reflection `(t ↦ T - t, x ↦ -x)` maps any solution `(q₁, q₂, p₁, p₂)` of the
`4 × 4` two-peakon ODE system on `I` to a solution `(-q₁(T - ·), -q₂(T - ·), p₁(T - ·), p₂(T - ·))`
on `(T - ·) ⁻¹' I`. -/
theorem isTwoPeakonODESol_reflect {a b T : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hode : IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂) :
    IsTwoPeakonODESol a b ((fun t ↦ T - t) ⁻¹' I)
      (fun t ↦ -q₁ (T - t)) (fun t ↦ -q₂ (T - t))
      (fun t ↦ p₁ (T - t)) (fun t ↦ p₂ (T - t)) := by
  rw [isTwoPeakonODESol_iff] at hode ⊢
  intro t ht
  obtain ⟨hdq1, hdq2, hdp1, hdp2⟩ := hode (T - t) ht
  have href : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
    ((hasDerivAt_const t T).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have habs : |-q₁ (T - t) - -q₂ (T - t)| = |q₁ (T - t) - q₂ (T - t)| := by
    rw [show -q₁ (T - t) - -q₂ (T - t) = -(q₁ (T - t) - q₂ (T - t)) by ring, abs_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hdq1.comp t href).fun_neg.congr_deriv (by
      rw [twoPeakonQ1RHS_def, twoPeakonQ1RHS_def, habs]; ring)
  · exact (hdq2.comp t href).fun_neg.congr_deriv (by
      rw [twoPeakonQ2RHS_def, twoPeakonQ2RHS_def, habs]; ring)
  · exact (hdp1.comp t href).congr_deriv (by
      rw [twoPeakonP1RHS_def, twoPeakonP1RHS_def, habs,
        show -q₂ (T - t) - -q₁ (T - t) = -(q₂ (T - t) - q₁ (T - t)) by ring, ODE.scalarSgn_neg]
      ring)
  · exact (hdp2.comp t href).congr_deriv (by
      rw [twoPeakonP2RHS_def, twoPeakonP2RHS_def, habs,
        show -q₁ (T - t) - -q₂ (T - t) = -(q₁ (T - t) - q₂ (T - t)) by ring, ODE.scalarSgn_neg]
      ring)

/-! ## 2. Sharp Non-Degenerate PDE-to-ODE Equivalence -/

private theorem hasDerivAt_of_weak_interval {t₀ δ : ℝ} (hδ : 0 < δ) {G G' : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hG' : ContinuousOn G' (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hpair : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Set.Ioo (t₀ - δ) (t₀ + δ) →
      Integrable (fun t : ℝ ↦ -((deriv η t * G t : ℝ) : ℂ)) volume ∧
      Integrable (fun t : ℝ ↦ -((η t * G' t : ℝ) : ℂ)) volume ∧
      (∫ t : ℝ, (-((deriv η t * G t : ℝ) : ℂ) + -((η t * G' t : ℝ) : ℂ))) = 0) :
    HasDerivAt G (G' t₀) t₀ := by
  let α : ℝ := t₀ - δ
  let β : ℝ := t₀ + δ
  have ht₀J : t₀ ∈ Set.Ioo α β := ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩
  have ht₀K : t₀ ∈ Set.Icc α β := Set.Ioo_subset_Icc_self ht₀J
  have hG_loc : LocallyIntegrableOn G (Set.Ioo α β) volume :=
    (hG.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn isOpen_Ioo.measurableSet
  have hG'_loc : LocallyIntegrableOn G' (Set.Ioo α β) volume :=
    (hG'.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn isOpen_Ioo.measurableSet
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo α β, isOpen_Ioo⟩ G G' 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff (Ω := ⟨Set.Ioo α β, isOpen_Ioo⟩) hG_loc hG'_loc).mpr ?_
    intro η hηs hηc hηJ
    obtain ⟨hi1, hi2, hint⟩ := hpair η hηs hηc hηJ
    have hi1_re : Integrable (fun t : ℝ ↦ deriv η t * G t) volume := by
      simpa using hi1.neg.re
    have hi2_re : Integrable (fun t : ℝ ↦ η t * G' t) volume := by
      simpa using hi2.neg.re
    have hint_sum : (∫ t : ℝ, (deriv η t * G t + η t * G' t)) = 0 := by
      have hre := integral_re (hi1.add hi2)
      change (∫ x : ℝ, (-(deriv η x * G x) + -(η x * G' x))) =
        Complex.re (∫ x : ℝ, (-((deriv η x * G x : ℝ) : ℂ) + -((η x * G' x : ℝ) : ℂ))) at hre
      rw [hint, Complex.zero_re] at hre
      have hre_eq : (fun x : ℝ ↦ -(deriv η x * G x) + -(η x * G' x)) =
          fun x : ℝ ↦ -(deriv η x * G x + η x * G' x) := by
        ext x; ring
      rw [hre_eq, integral_neg, neg_eq_zero] at hre
      exact hre
    rw [integral_add hi1_re hi2_re] at hint_sum
    have heq : (∫ t : ℝ, deriv η t * G t) = -∫ t : ℝ, η t * G' t :=
      eq_neg_of_add_eq_zero_left hint_sum
    simpa [TauCeti.lineDeriv_one] using heq
  have hG'_int : IntegrableOn G' (Set.Ioo α β) volume :=
    (hG'.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hftc : ∀ t ∈ Set.Ioo α β, G t = G t₀ + ∫ r in t₀..t, G' r := fun t ht ↦ by
    rw [hweak.integral_eq_sub hG'_int hG (.of_forall fun _ ↦ rfl) ht₀K
      (Set.Ioo_subset_Icc_self ht), add_sub_cancel]
  have hd_prim : HasDerivAt (fun t ↦ ∫ r in t₀..t, G' r) (G' t₀) t₀ :=
    intervalIntegral.integral_hasDerivAt_right
      (hG'.mono (by rw [Set.uIcc_self, Set.singleton_subset_iff]; exact ht₀K)).intervalIntegrable
      ((hG'.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t₀ ht₀J)
      ((hG' t₀ ht₀K).continuousAt (Icc_mem_nhds ht₀J.1 ht₀J.2))
  exact (((hasDerivAt_const t₀ (G t₀)).fun_add hd_prim).congr_deriv
    (zero_add _)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht₀J.1 ht₀J.2) fun t ht ↦ hftc t ht)

private lemma continuousOn_twoPeakon_first_rhs {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hI : IsOpen I) (hq₁ : ContinuousOn q₁ I) (hq₂ : ContinuousOn q₂ I)
    (hp₁ : ContinuousOn p₁ I) (hp₂ : ContinuousOn p₂ I) (hne : ∀ t ∈ I, q₁ t ≠ q₂ t) :
    ContinuousOn (fun t ↦ twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) I ∧
      ContinuousOn (fun t ↦ twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) I := by
  have hsgn21_cont : ContinuousOn (fun t ↦ ODE.scalarSgn (q₂ t - q₁ t)) I := fun t ht ↦ by
    have hdiff_cont : ContinuousAt (fun s ↦ q₂ s - q₁ s) t :=
      ((hq₂ t ht).continuousAt (hI.mem_nhds ht)).sub ((hq₁ t ht).continuousAt (hI.mem_nhds ht))
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (hne t ht).symm) with hneg | hpos
    · exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (-1 : ℝ)) t).congr
        ((hdiff_cont.eventually (gt_mem_nhds hneg)).mono fun _ hs ↦
          (ODE.scalarSgn_of_neg hs).symm)).continuousWithinAt
    · exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) t).congr
        ((hdiff_cont.eventually (lt_mem_nhds hpos)).mono fun _ hs ↦
          (ODE.scalarSgn_of_pos hs).symm)).continuousWithinAt
  have hexp1 : ContinuousOn (fun t ↦ Real.exp (-|q₁ t - q₂ t|)) I :=
    Real.continuous_exp.comp_continuousOn (continuous_abs.comp_continuousOn (hq₁.sub hq₂)).neg
  have hexp2 : ContinuousOn (fun t ↦ Real.exp (-2 * |q₁ t - q₂ t|)) I :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuous_abs.comp_continuousOn (hq₁.sub hq₂)))
  refine ⟨?_, ?_⟩
  · simp_rw [twoPeakonP1RHS_def]
    exact (((((continuousOn_const.mul hsgn21_cont).mul hp₁).mul hp₂).mul hexp1).mul
      (hp₁.add (hp₂.mul hexp1)))
  · simp_rw [twoPeakonQ1RHS_def]
    exact ((continuousOn_const.mul (hp₁.pow 2)).add
      (((continuousOn_const.mul hp₁).mul hp₂).mul hexp1)).add
      ((continuousOn_const.mul (hp₂.pow 2)).mul hexp2)

private lemma hasDerivAt_of_twoPeakon_jet {a b t₀ δ : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ G G' : ℝ → ℝ}
    (hδ : 0 < δ) (hK_I : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ I)
    (hG : ContinuousOn G (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hG' : ContinuousOn G' (Set.Icc (t₀ - δ) (t₀ + δ)))
    (hsol : IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂)) (ψ : 𝓢(ℝ, ℂ))
    (hG_eq : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      2 * (p₁ t : ℂ) * ψ (q₁ t) + 2 * (p₂ t : ℂ) * ψ (q₂ t) = (G t : ℂ))
    (hG'_eq : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      twoPeakonSpatialPairing a b q₁ q₂ p₁ p₂ ψ t = -(G' t : ℂ)) :
    HasDerivAt G (G' t₀) t₀ := by
  classical
  obtain ⟨ux, hw, hu, hux, hpair⟩ := isABWeakSolution_iff.mp hsol
  refine hasDerivAt_of_weak_interval hδ hG hG' fun η hηs hηc hηJ ↦ ?_
  set φ : 𝓢(ℝ, ℂ) := ψ - ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)
  obtain ⟨hi1, hi2, hint⟩ := hpair φ η hηs hηc (hηJ.trans (Set.Ioo_subset_Icc_self.trans hK_I))
  have heq1 : (fun t : ℝ ↦ -(if ht : t ∈ I then memLpToDistr (hu t ht) φ else 0) *
      ((deriv η t : ℝ) : ℂ)) = fun t : ℝ ↦ -((deriv η t * G t : ℝ) : ℂ) := by
    ext t
    by_cases htK : t ∈ tsupport η
    · have htJ : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := hηJ htK
      have htI : t ∈ I := hK_I (Set.Ioo_subset_Icc_self htJ)
      have hg : memLpToDistr (hu t htI) φ = (G t : ℂ) := by
        rw [memLpToDistr_congr_ae (hu t htI) (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
          (.of_forall fun _ ↦ rfl),
          memLpToDistr_twoPeakonProfile_apply_sub_lineDerivOp_two, hG_eq t htJ]
      simp only [htI, ↓reduceDIte, hg]; push_cast; ring
    · have h2 : deriv η t = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp htK).deriv_eq.trans (deriv_const t (0 : ℝ))
      simp [h2]
  have heq2 : (fun t : ℝ ↦ (if ht : t ∈ I then abSpatialOp a b (hu t ht) (hux t ht) φ else 0) *
      (η t : ℂ)) = fun t : ℝ ↦ -((η t * G' t : ℝ) : ℂ) := by
    ext t
    by_cases htK : t ∈ tsupport η
    · have htJ : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := hηJ htK
      have htI : t ∈ I := hK_I (Set.Ioo_subset_Icc_self htJ)
      have hux_ae : (fun x ↦ ux x t) =ᵐ[volume]
          (fun x ↦ twoPeakonProfileDeriv q₁ q₂ p₁ p₂ x t) := by
        have h := (hw t htI).ae_eq (hasWeakLineDerivOn_twoPeakonProfile q₁ q₂ p₁ p₂ t)
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      have hS : abSpatialOp a b (hu t htI) (hux t htI) φ = -(G' t : ℂ) := by
        rw [abSpatialOp_congr_ae a b (hu t htI) (memLp_twoPeakonProfile_three q₁ q₂ p₁ p₂ t)
          (hux t htI) (memLp_twoPeakonProfileDeriv_three q₁ q₂ p₁ p₂ t)
          (.of_forall fun _ ↦ rfl) hux_ae,
          abSpatialOp_twoPeakonProfile_apply_sub_lineDerivOp_two]
        exact hG'_eq t htJ
      simp only [htI, ↓reduceDIte, hS]; push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport htK]
  rw [heq1] at hi1
  rw [heq2] at hi2
  refine ⟨hi1, hi2, (integral_congr_ae (.of_forall fun t ↦ ?_)).trans hint⟩
  exact (congrArg₂ (· + ·) (congrFun heq1 t) (congrFun heq2 t)).symm

private theorem hasDerivAt_first_peak_of_continuousOn {a b : ℝ} {I : Set ℝ}
    {q₁ q₂ p₁ p₂ : ℝ → ℝ} (hI : IsOpen I)
    (hq₁ : ContinuousOn q₁ I) (hq₂ : ContinuousOn q₂ I)
    (hp₁ : ContinuousOn p₁ I) (hp₂ : ContinuousOn p₂ I)
    (hne : ∀ t ∈ I, q₁ t ≠ q₂ t) (hp₁_ne : ∀ t ∈ I, p₁ t ≠ 0)
    (hsol : IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂))
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt q₁ (twoPeakonQ1RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)) t₀ ∧
      HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)) t₀ := by
  obtain ⟨hP1_cont, hQ1_cont⟩ := continuousOn_twoPeakon_first_rhs hI hq₁ hq₂ hp₁ hp₂ hne
  obtain ⟨ψ₀, ψ₁, hψ₀_1, hdψ₀_1, hψ₀_2, hdψ₀_2, hψ₁_1, hdψ₁_1, hψ₁_2, hdψ₁_2⟩ :=
    exists_schwartz_jet_nhds (hne t₀ ht₀)
  have hq₁_at : ContinuousAt q₁ t₀ := (hq₁ t₀ ht₀).continuousAt (hI.mem_nhds ht₀)
  have hq₂_at : ContinuousAt q₂ t₀ := (hq₂ t₀ ht₀).continuousAt (hI.mem_nhds ht₀)
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧
      ψ₀ (q₁ t) = 1 ∧ ∂_{(1 : ℝ)} ψ₀ (q₁ t) = 0 ∧
      ψ₀ (q₂ t) = 0 ∧ ∂_{(1 : ℝ)} ψ₀ (q₂ t) = 0 ∧
      ψ₁ (q₁ t) = ((q₁ t - q₁ t₀ : ℝ) : ℂ) ∧ ∂_{(1 : ℝ)} ψ₁ (q₁ t) = 1 ∧
      ψ₁ (q₂ t) = 0 ∧ ∂_{(1 : ℝ)} ψ₁ (q₂ t) = 0 := by
    filter_upwards [hI.mem_nhds ht₀,
      hq₁_at.eventually hψ₀_1, hq₁_at.eventually hdψ₀_1,
      hq₂_at.eventually hψ₀_2, hq₂_at.eventually hdψ₀_2,
      hq₁_at.eventually hψ₁_1, hq₁_at.eventually hdψ₁_1,
      hq₂_at.eventually hψ₁_2, hq₂_at.eventually hdψ₁_2] with
      t htI h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨htI, h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hK_ball : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [δ] at ht; linarith [ht.1], by dsimp [δ] at ht; linarith [ht.2]⟩
  have hK_I : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ I := fun t ht ↦ (hball t (hK_ball ht)).1
  have h2p₁ : HasDerivAt (fun t ↦ 2 * p₁ t)
      (2 * twoPeakonP1RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)) t₀ :=
    hasDerivAt_of_twoPeakon_jet hδ hK_I
      ((continuousOn_const.fun_mul hp₁).mono hK_I)
      ((continuousOn_const.fun_mul hP1_cont).mono hK_I) hsol ψ₀
      (fun t ht ↦ by
        obtain ⟨_, h1, _, h3, _, _, _, _, _⟩ := hball t (hK_ball (Set.Ioo_subset_Icc_self ht))
        rw [h1, h3]; push_cast; ring)
      (fun t ht ↦ by
        obtain ⟨_, h1, h2, h3, h4, _, _, _, _⟩ := hball t (hK_ball (Set.Ioo_subset_Icc_self ht))
        simp only [twoPeakonSpatialPairing, h1, h2, h3, h4]; push_cast; ring)
  have hp₁_deriv : HasDerivAt p₁ (twoPeakonP1RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)) t₀ := by
    simpa [mul_assoc] using (h2p₁.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by ring)
  let M₁ : ℝ → ℝ := fun t ↦ 2 * p₁ t * (q₁ t - q₁ t₀)
  let M₁' : ℝ → ℝ := fun t ↦
    2 * twoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t) * (q₁ t - q₁ t₀) +
      2 * p₁ t * twoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)
  have hM₁_deriv : HasDerivAt M₁ (M₁' t₀) t₀ :=
    hasDerivAt_of_twoPeakon_jet hδ hK_I
      (((continuousOn_const.mul hp₁).mul (hq₁.sub continuousOn_const)).mono hK_I)
      ((((continuousOn_const.mul hP1_cont).mul (hq₁.sub continuousOn_const)).add
        ((continuousOn_const.mul hp₁).mul hQ1_cont)).mono hK_I) hsol ψ₁
      (fun t ht ↦ by
        obtain ⟨_, _, _, _, _, h5, _, h7, _⟩ := hball t (hK_ball (Set.Ioo_subset_Icc_self ht))
        rw [h5, h7]; dsimp [M₁]; push_cast; ring)
      (fun t ht ↦ by
        obtain ⟨_, _, _, _, _, h5, h6, h7, h8⟩ := hball t (hK_ball (Set.Ioo_subset_Icc_self ht))
        simp only [twoPeakonSpatialPairing, h5, h6, h7, h8]; dsimp [M₁']; push_cast; ring)
  have hp₁0_ne : p₁ t₀ ≠ 0 := hp₁_ne t₀ ht₀
  have h2p₁_ne : 2 * p₁ t₀ ≠ 0 := mul_ne_zero two_ne_zero hp₁0_ne
  have hq₁_sub_deriv : HasDerivAt (fun t ↦ q₁ t - q₁ t₀)
      (twoPeakonQ1RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀)) t₀ := by
    have hdiv := hM₁_deriv.div h2p₁ h2p₁_ne
    have hval : (M₁' t₀ * (2 * p₁ t₀) - M₁ t₀ *
        (2 * twoPeakonP1RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀))) / (2 * p₁ t₀) ^ 2 =
        twoPeakonQ1RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀) := by
      dsimp [M₁, M₁']; field_simp [hp₁0_ne]; ring
    refine (hdiv.congr_deriv hval).congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht₀] with t htI
    have hne_t : p₁ t ≠ 0 := hp₁_ne t htI
    change q₁ t - q₁ t₀ = M₁ t / (2 * p₁ t)
    dsimp [M₁]; field_simp [hne_t]
  exact ⟨by simpa using hq₁_sub_deriv.add_const (q₁ t₀), hp₁_deriv⟩

/-- For continuous trajectories `(q₁, q₂, p₁, p₂)` on an open time set `I` representing a
non-degenerate two-peakon configuration (`q₁(t) ≠ q₂(t)`, `p₁(t) ≠ 0`, `p₂(t) ≠ 0` on `I`), the
ansatz `twoPeakonProfile q₁ q₂ p₁ p₂` is a weak solution of the `ab`-equation on `I` if and only
if `(q₁, q₂, p₁, p₂)` solves the `4 × 4` two-peakon ODE system on `I` (automatically upgrading
mere continuity of `(q₁, q₂, p₁, p₂)` to classical differentiability on `I`). -/
theorem twoPeakon_isABWeakSolution_iff_ode {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hI : IsOpen I)
    (hq₁ : ContinuousOn q₁ I) (hq₂ : ContinuousOn q₂ I)
    (hp₁ : ContinuousOn p₁ I) (hp₂ : ContinuousOn p₂ I)
    (hne : ∀ t ∈ I, q₁ t ≠ q₂ t)
    (hp₁_ne : ∀ t ∈ I, p₁ t ≠ 0) (hp₂_ne : ∀ t ∈ I, p₂ t ≠ 0) :
    IsABWeakSolution a b I (twoPeakonProfile q₁ q₂ p₁ p₂) ↔
      IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ := by
  refine ⟨fun hsol ↦ ?_, twoPeakon_isABWeakSolution_of_ode hI⟩
  have hsol_swap : IsABWeakSolution a b I (twoPeakonProfile q₂ q₁ p₂ p₁) := by
    have hprof : twoPeakonProfile q₂ q₁ p₂ p₁ = twoPeakonProfile q₁ q₂ p₁ p₂ := by
      ext x t; simp [twoPeakonProfile_def, add_comm]
    rwa [hprof]
  rw [isTwoPeakonODESol_iff]
  intro t₀ ht₀
  obtain ⟨hdq₁, hdp₁⟩ :=
    hasDerivAt_first_peak_of_continuousOn hI hq₁ hq₂ hp₁ hp₂ hne hp₁_ne hsol ht₀
  obtain ⟨hdq₂_raw, hdp₂_raw⟩ :=
    hasDerivAt_first_peak_of_continuousOn hI hq₂ hq₁ hp₂ hp₁
      (fun t ht ↦ (hne t ht).symm) hp₂_ne hsol_swap ht₀
  have hQ_swap : twoPeakonQ1RHS a (q₂ t₀) (q₁ t₀) (p₂ t₀) (p₁ t₀) =
      twoPeakonQ2RHS a (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀) := by
    rw [twoPeakonQ1RHS_def, twoPeakonQ2RHS_def, abs_sub_comm]
    ring
  have hP_swap : twoPeakonP1RHS b (q₂ t₀) (q₁ t₀) (p₂ t₀) (p₁ t₀) =
      twoPeakonP2RHS b (q₁ t₀) (q₂ t₀) (p₁ t₀) (p₂ t₀) := by
    rw [twoPeakonP1RHS_def, twoPeakonP2RHS_def, abs_sub_comm]
    ring
  exact ⟨hdq₁, hdq₂_raw.congr_deriv hQ_swap, hdp₁, hdp₂_raw.congr_deriv hP_swap⟩

end Papers.arxiv_2002_00399
