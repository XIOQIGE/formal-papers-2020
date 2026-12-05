module

/- Source paper attribution (adapted work):
   Adapted from: Alberto Bressan and Wen Shen,
   "Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow",
   arXiv:2011.05430 (v1), https://arxiv.org/abs/2011.05430.
   Copyright (c) 2020 Alberto Bressan and Wen Shen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2011_05430.TransportCommutator

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatially Mollified Entropy Balance and Slicewise $L^1$ Approximation

Establishes the fixed-$\delta > 0$ spatially mollified entropy balance for any weak solution
`Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution`, together with the spatial flux-commutator
integration
by parts decomposition and $L^1$-to-a.e. test-functional convergence needed to pass to the
$\delta \to 0^+$ renormalization limit:

1. **Du Bois-Reymond and mollified temporal ODE**: vanishing on $(0, +\infty)$ against $C^1_c$
   derivatives via smooth cutoff ramps, yielding the fixed-$\delta$ mollified entropy identity
   `Papers.«arxiv-2011.05430».mollified_nonlocalTraffic_entropy_eq`.
2. **Slicewise $L^1$ test-functional convergence**:
`Papers.«arxiv-2011.05430».tendsto_integral_comp_convMoll`
   for continuous compositions of `convMoll`.
3. **Spatial flux-commutator decomposition**: `Papers.«arxiv-2011.05430».spatial_flux_conv_decomp`,
isolating
   the transport flux derivative, nonlocal source density, and Friedrichs commutator remainder.

## Main declarations

* `Papers.«arxiv-2011.05430».mollified_nonlocalTraffic_entropy_eq`: fixed-$\delta$ mollified
  distributional
  entropy balance for any weak nonlocal traffic solution and any $C^1$ entropy `η`.
* `Papers.«arxiv-2011.05430».tendsto_integral_comp_convMoll`: convergence of `∫ g(convMoll _ f) ψ`
  as
  $\delta_k \to 0^+$.
* `Papers.«arxiv-2011.05430».spatial_flux_conv_decomp`: spatial integration by parts + Friedrichs
  commutator
  decomposition at fixed $\delta > 0$.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{1}`, `\label{2}`, `\label{id}`:
  `Papers.«arxiv-2011.05430».mollified_nonlocalTraffic_entropy_eq`,
  `Papers.«arxiv-2011.05430».spatial_flux_conv_decomp`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Mollified Temporal ODE and Spatial Flux-Commutator Decomposition -/

section MollifiedBalance

private lemma ae_eq_zero_Ioi_of_integral_mul_deriv_eq_zero {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg_bdd : ∀ b > 0, ∃ C : ℝ, ∀ t > 0, t ≤ b → |g t| ≤ C)
    (h_orth : ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ t in Set.Ioi (0 : ℝ), g t * deriv χ t = 0) :
    g =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
  obtain ⟨α, hα_cd, _, hα0, hα1, hα_01, _⟩ := MeasureTheory.exists_smooth_ramp
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  have h_Ioo : ∀ {a b : ℝ}, 0 < a → a < b → ∫ t in Set.Ioo a b, g t = 0 := by
    intro a b ha hab
    obtain ⟨C, hC⟩ := hg_bdd b (ha.trans hab)
    let ζ : ℕ → ℝ → ℝ := fun k t ↦
      let δ := (b - a) / (2 * ((k : ℝ) + 2))
      α ((t - a) / δ) * α ((b - t) / δ)
    have hζ_zero : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), g t * ζ k t = 0 := fun k ↦ by
      let δ : ℝ := (b - a) / (2 * ((k : ℝ) + 2))
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
      have hζ_cd : ContDiff ℝ ∞ (ζ k) :=
        (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
          (hα_cd.comp ((contDiff_const.sub contDiff_id).div_const δ))
      let P : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, ζ k s) - ∫ s in (0 : ℝ)..b, ζ k s
      have hdP : ∀ t : ℝ, HasDerivAt P (ζ k t) t := fun t ↦
        (intervalIntegral.integral_hasDerivAt_right (hζ_cd.continuous.intervalIntegrable 0 t)
          hζ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
          hζ_cd.continuous.continuousAt).sub_const _
      have hP_cd : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (hdP t).differentiableAt,
          (show deriv P = ζ k from funext fun t ↦ (hdP t).deriv) ▸ hζ_cd.continuous⟩
      let χ : ℝ → ℝ := fun t ↦ α (t + 1) * P t
      have hχ_cd : ContDiff ℝ 1 χ := (hα1_cd.comp (contDiff_id.add contDiff_const)).mul hP_cd
      have hχ_cs : HasCompactSupport χ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := b))
          fun t ht ↦ ⟨le_of_not_gt fun hlt ↦ ht ?_, le_of_not_gt fun hgt ↦ ht ?_⟩
        · dsimp only [χ]; rw [hα0 (t + 1) (by linarith), zero_mul]
        · dsimp only [χ, P]
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hζ_cd.continuous.intervalIntegrable (μ := volume) 0 b)
            (hζ_cd.continuous.intervalIntegrable (μ := volume) b t)
          have hbt : ∫ s in b..t, ζ k s = 0 := by
            rw [intervalIntegral.integral_of_le hgt.le]
            exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              dsimp only [ζ]
              rw [hα0 ((b - s) / δ) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.1.le)
                hδ_pos.le), mul_zero]
          rw [show (∫ s in (0 : ℝ)..t, ζ k s) - ∫ s in (0 : ℝ)..b, ζ k s = 0 by linarith, mul_zero]
      have heq_int : ∫ t in Set.Ioi (0 : ℝ), g t * ζ k t =
          ∫ t in Set.Ioi (0 : ℝ), g t * deriv χ t :=
        setIntegral_congr_fun measurableSet_Ioi fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ by
          have hev : χ =ᶠ[𝓝 t] P := by
            filter_upwards [Metric.ball_mem_nhds t (mem_Ioi.mp ht)] with s hs
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have hs1 : (1 : ℝ) ≤ s + 1 := by linarith [(abs_lt.mp hs).1]
            dsimp only [χ]; rw [hα1 (s + 1) hs1, one_mul]
          rw [hev.deriv_eq, (hdP t).deriv]
      rw [heq_int, h_orth χ hχ_cd hχ_cs]
    have hζ_supp : ∀ k : ℕ, ∀ t ∉ Set.Ioo a b, ζ k t = 0 := fun k t ht ↦ by
      have hδ_pos : 0 < (b - a) / (2 * ((k : ℝ) + 2)) := div_pos (sub_pos.mpr hab) (by positivity)
      dsimp only [ζ]
      by_cases hta : t ≤ a
      · rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) hδ_pos.le), zero_mul]
      · have htb : b ≤ t := le_of_not_gt fun hlt ↦ ht ⟨not_le.mp hta, hlt⟩
        rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htb) hδ_pos.le), mul_zero]
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), g t * ζ k t) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), (Set.Ioo a b).indicator g t)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        ((Set.Icc a b).indicator fun _ ↦ max C 0) ?_ ?_
        (((integrableOn_const (C := max C 0) (by simp)).integrable_indicator
          measurableSet_Icc).integrableOn) ?_
      · exact Eventually.of_forall fun k ↦ hg_meas.mul
          (((hα_cd.continuous.comp ((continuous_id.sub continuous_const).div_const _)).mul
            (hα_cd.continuous.comp
              ((continuous_const.sub continuous_id).div_const _))).aestronglyMeasurable)
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases hmem : t ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem (mem_Icc.mpr ⟨hmem.1.le, hmem.2.le⟩), Real.norm_eq_abs, abs_mul]
          have h1 := hα_01 ((t - a) / ((b - a) / (2 * ((k : ℝ) + 2))))
          have h2 := hα_01 ((b - t) / ((b - a) / (2 * ((k : ℝ) + 2))))
          rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
          have hm1 : α ((t - a) / ((b - a) / (2 * ((k : ℝ) + 2)))) *
              α ((b - t) / ((b - a) / (2 * ((k : ℝ) + 2)))) ≤ 1 :=
            (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul ((hC t ht hmem.2.le).trans (le_max_left C 0)) hm1
            (mul_nonneg h1.1 h2.1) (le_max_right C 0)).trans_eq (mul_one _)
        · rw [hζ_supp k t hmem, mul_zero, norm_zero]
          by_cases hicc : t ∈ Set.Icc a b <;> simp [hicc, le_max_right C 0]
      · refine Eventually.of_forall fun t ↦ ?_
        by_cases hmem : t ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hmem]
          obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (2 * min (t - a) (b - t)))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
          have hmin_pos : 0 < min (t - a) (b - t) :=
            lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
          have hk_gt : (b - a) / (2 * min (t - a) (b - t)) < (k : ℝ) + 2 :=
            hN.trans_le (by exact_mod_cast (by omega : N ≤ k + 2))
          have hδ_le : (b - a) / (2 * ((k : ℝ) + 2)) ≤ min (t - a) (b - t) := by
            rw [div_le_iff₀ (by positivity)]
            linarith [(div_lt_iff₀ (mul_pos zero_lt_two hmin_pos)).mp hk_gt]
          have hδ_pos : 0 < (b - a) / (2 * ((k : ℝ) + 2)) :=
            div_pos (sub_pos.mpr hab) (by positivity)
          dsimp only [ζ]
          rw [hα1 _ ((one_le_div hδ_pos).mpr (hδ_le.trans (min_le_left _ _))),
            hα1 _ ((one_le_div hδ_pos).mpr (hδ_le.trans (min_le_right _ _))), mul_one, mul_one]
        · simp_rw [Set.indicator_of_notMem hmem, hζ_supp _ t hmem, mul_zero]
          exact tendsto_const_nhds
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))] at hlim_int
    exact tendsto_nhds_unique hlim_int (by simp_rw [hζ_zero]; exact tendsto_const_nhds)
  let g_ext : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator g
  have hg_ext_meas : AEStronglyMeasurable g_ext volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hg_meas
  have hg_ext_loc : LocallyIntegrable g_ext volume := fun x ↦ by
    let b : ℝ := max (|x| + 1) 1
    obtain ⟨C, hC⟩ := hg_bdd b (by positivity)
    refine ⟨Set.Icc (-b) b,
      Icc_mem_nhds (by dsimp only [b]; linarith [neg_abs_le x, le_max_left (|x| + 1) 1])
        (by dsimp only [b]; linarith [le_abs_self x, le_max_left (|x| + 1) 1]),
      (integrableOn_const (C := max C 0) (by simp)).mono'
        (hg_ext_meas.mono_measure Measure.restrict_le_self) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    by_cases ht0 : 0 < t
    · rw [show g_ext t = g t from Set.indicator_of_mem (mem_Ioi.mpr ht0) g, Real.norm_eq_abs]
      exact (hC t ht0 ht.2).trans (le_max_left C 0)
    · rw [show g_ext t = 0 from Set.indicator_of_notMem (notMem_Ioi.mpr (not_lt.mp ht0)) g,
        norm_zero]
      exact le_max_right C 0
  have hprim_zero : ∀ s > 0, ∫ r in (1 : ℝ)..s, g_ext r = 0 := fun s hs ↦ by
    have hIoc : ∀ {u v : ℝ}, 0 < u → u < v → ∫ r in Set.Ioc u v, g_ext r = 0 :=
      fun {u v} hu huv ↦ by
        rw [integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo fun _ hr ↦
            Set.indicator_of_mem (mem_Ioi.mpr (hu.trans hr.1)) g,
          h_Ioo hu huv]
    rcases lt_trichotomy 1 s with hlt | rfl | hgt
    · rw [intervalIntegral.integral_of_le hlt.le, hIoc zero_lt_one hlt]
    · simp
    · rw [intervalIntegral.integral_of_ge hgt.le, hIoc hs hgt, neg_zero]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg_ext_loc] with t ht ht_pos
  have hd0 : HasDerivAt (fun s ↦ ∫ r in (1 : ℝ)..s, g_ext r) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦ hprim_zero s hs)
  have heq := (ht 1).unique hd0
  dsimp only [g_ext] at heq
  rw [Set.indicator_of_mem ht_pos] at heq
  exact heq

private lemma abs_convFluxDeriv_le {ε ρJam : ℝ} (hε : 0 < ε) (hρJam : 0 < ρJam) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : ∀ t ≥ 0, LocallyIntegrable (ρ t) volume)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ t ≥ 0, ∀ x : ℝ,
      |∫ y : ℝ, ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * deriv (scaledMoll δ) (x - y)| ≤ CF := by
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hw.continuous.continuousOn (s := Set.Icc 0 ρJam)
  let Mw' : ℝ := max Mw 0
  have hdκ_int : Integrable (deriv (scaledMoll δ)) volume :=
    ((contDiff_scaledMoll δ).of_le (by simp) |>.continuous_deriv
      le_rfl).integrable_of_hasCompactSupport (hasCompactSupport_scaledMoll hδ).deriv
  refine ⟨ρJam * Mw' * ∫ z : ℝ, |deriv (scaledMoll δ) z|,
    mul_nonneg (mul_nonneg hρJam.le (le_max_right Mw 0)) (integral_nonneg fun _ ↦ abs_nonneg _),
    fun t ht x ↦ ?_⟩
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  have hiy : Integrable (fun y ↦ ρJam * Mw' * |deriv (scaledMoll δ) (x - y)|) volume :=
    (hdκ_int.abs.comp_sub_left x).const_mul (ρJam * Mw')
  have hq_cont : Continuous (fun y ↦ w (nonlocalTrafficAvg ε (ρ t) y)) :=
    hw.continuous.comp (continuous_nonlocalTrafficAvg hε (hρ_loc t ht).aestronglyMeasurable
      ((hρ_range t ht).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩))
  have hdκ_cont : Continuous (fun y ↦ deriv (scaledMoll δ) (x - y)) :=
    ((contDiff_scaledMoll δ).of_le (by simp) |>.continuous_deriv le_rfl).comp
      (continuous_const.sub continuous_id)
  have h_bd : ∀ᵐ y ∂volume,
      ‖ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * deriv (scaledMoll δ) (x - y)‖ ≤
        ρJam * Mw' * |deriv (scaledMoll δ) (x - y)| := by
    filter_upwards [hρ_range t ht] with y hy
    have hwq : |w (nonlocalTrafficAvg ε (ρ t) y)| ≤ Mw' := by
      simpa [Real.norm_eq_abs, Mw'] using (hMw _ (nonlocalTrafficAvg_mem_Icc hε
        (hρ_loc t ht).aestronglyMeasurable (hρ_range t ht) y)).trans (le_max_left Mw 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hy.2 hwq (abs_nonneg _) hρJam.le) (abs_nonneg _)
  refine (integral_mono_ae (hiy.mono' (((hρ_loc t ht).aestronglyMeasurable.mul
      hq_cont.aestronglyMeasurable).mul hdκ_cont.aestronglyMeasurable).norm
      (h_bd.mono fun _ h ↦ by simpa [Real.norm_of_nonneg (abs_nonneg _)] using h))
    hiy h_bd).trans_eq ?_
  rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ |deriv (scaledMoll δ) z|) volume x]

private lemma setIntegral_Ioc_eq_setIntegral_Ioi_of_eq_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hi : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) (hf : ∀ t ≥ T, f t = 0) :
    ∫ t in Set.Ioc 0 T, f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
  have hsplit : (∫ t in Set.Ioc 0 T, f t) + (∫ t in Set.Ioi T, f t) =
      ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hT)),
      Ioc_union_Ioi_eq_Ioi hT]
  have h0 : ∫ t in Set.Ioi T, f t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hf t ht.out.le
  linarith

private lemma mollified_weak_ode_ae {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {w ρ₀ : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {ρ : ℝ → ℝ → ℝ}
    (hsol : IsNonlocalTrafficSolution ε w ρ₀ ρ)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    let F_ext := (Set.Ioi (0 : ℝ)).indicator fun s ↦
      ∫ y : ℝ, ρ s y * w (nonlocalTrafficAvg ε (ρ s) y) * deriv (scaledMoll δ) (x - y)
    ∃ CF : ℝ≥0, (∀ s, |F_ext s| ≤ (CF : ℝ)) ∧
      LipschitzWith CF (fun t ↦ convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t, F_ext s) ∧
      (∀ᵐ t ∂volume, HasDerivAt (fun r ↦ convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..r, F_ext s)
        (-F_ext t) t) ∧
      (fun t ↦ convMoll δ (ρ t) x) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t ↦ convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t, F_ext s := by
  let κ := scaledMoll δ
  have hκ1 : ContDiff ℝ 1 κ := (contDiff_scaledMoll δ).of_le (by simp)
  have hκ_cs : HasCompactSupport κ := hasCompactSupport_scaledMoll hδ
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hvol_Ω : volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) = μ_t.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρ_Ω_meas : AEStronglyMeasurable (Function.uncurry ρ) (μ_t.prod volume) :=
    hvol_Ω ▸ hsol.locallyIntegrableOn.aestronglyMeasurable
  have hq_Ω_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2) (μ_t.prod volume) :=
    hvol_Ω ▸ aestronglyMeasurable_nonlocalTrafficAvg_uncurry ε
      hsol.locallyIntegrableOn.aestronglyMeasurable
  have hρ_Ω_range : ∀ᵐ p ∂μ_t.prod volume, ρ p.1 p.2 ∈ Set.Icc 0 ρJam :=
    hvol_Ω ▸ hsol.ae_mem_Icc_uncurry fun t ht ↦ hρ_range t ht.le
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hw.continuous.continuousOn (s := Set.Icc 0 ρJam)
  let Mw' : ℝ := max Mw 0
  have hwq_bd : ∀ t ≥ 0, ∀ y : ℝ, |w (nonlocalTrafficAvg ε (ρ t) y)| ≤ Mw' := fun t ht y ↦ by
    simpa [Real.norm_eq_abs, Mw'] using (hMw _ (nonlocalTrafficAvg_mem_Icc hsol.ε_pos
      (hsol.locallyIntegrable ht).aestronglyMeasurable (hρ_range t ht) y)).trans
      (le_max_left Mw 0)
  let Fδ : ℝ → ℝ := fun t ↦
    ∫ y : ℝ, ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * deriv κ (x - y)
  have hdκ_int : Integrable (deriv κ) volume :=
    (hκ1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hκ_cs.deriv
  obtain ⟨CF, hCF_nn, hFδ_bd_all⟩ := abs_convFluxDeriv_le hsol.ε_pos hρJam hw
    (fun t ht ↦ hsol.locallyIntegrable ht) hρ_range hδ
  have hFδ_bd : ∀ t ≥ 0, |Fδ t| ≤ CF := fun t ht ↦ hFδ_bd_all t ht x
  have hρδ_meas_t : AEStronglyMeasurable (fun t ↦ convMoll δ (ρ t) x) μ_t := by
    simp_rw [convMoll_apply]
    exact (hρ_Ω_meas.mul ((hκ1.continuous.comp
      (continuous_const.sub continuous_snd)).aestronglyMeasurable)).integral_prod_right'
  have hFδ_meas_t : AEStronglyMeasurable Fδ μ_t :=
    ((hρ_Ω_meas.mul (hw.continuous.comp_aestronglyMeasurable hq_Ω_meas)).mul
      (((hκ1.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_snd)).aestronglyMeasurable)).integral_prod_right'
  let F_ext : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator Fδ
  have hF_ext_meas : AEStronglyMeasurable F_ext volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hFδ_meas_t
  have hF_ext_bd : ∀ s : ℝ, |F_ext s| ≤ CF := fun s ↦ by
    by_cases hs : 0 < s
    · rw [show F_ext s = Fδ s from Set.indicator_of_mem (mem_Ioi.mpr hs) Fδ]; exact hFδ_bd s hs.le
    · rw [show F_ext s = 0 from Set.indicator_of_notMem (notMem_Ioi.mpr (not_lt.mp hs)) Fδ,
        abs_zero]
      exact hCF_nn
  have hF_ext_ii : ∀ a b : ℝ, IntervalIntegrable F_ext volume a b := fun a b ↦
    intervalIntegrable_iff.mpr ((integrableOn_const (C := CF) (by simp)).mono'
      (hF_ext_meas.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun s ↦ Real.norm_eq_abs _ ▸ hF_ext_bd s))
  have hF_ext_loc : LocallyIntegrable F_ext volume := fun t₀ ↦
    ⟨Set.Icc (t₀ - 1) (t₀ + 1), Icc_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (C := CF) (by simp)).mono'
        (hF_ext_meas.mono_measure Measure.restrict_le_self)
        (Eventually.of_forall fun s ↦ Real.norm_eq_abs _ ▸ hF_ext_bd s)⟩
  let U : ℝ → ℝ := fun t ↦ convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t, F_ext s
  have hU_lip : LipschitzWith ⟨CF, hCF_nn⟩ U := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : U t₁ - U t₂ = -(∫ s in t₂..t₁, F_ext s) := by
      dsimp only [U]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hF_ext_ii 0 t₂) (hF_ext_ii t₂ t₁)
      change (convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t₁, F_ext s) -
          (convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t₂, F_ext s) = _
      linarith [hadd]
    rw [hsub, abs_neg]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := t₁) (C := CF)
      fun s _ ↦ Real.norm_eq_abs _ ▸ hF_ext_bd s
    rw [Real.norm_eq_abs] at hnorm
    change |∫ s in t₂..t₁, F_ext s| ≤ CF * |t₁ - t₂|
    simpa [abs_sub_comm] using hnorm
  have hdU : ∀ᵐ t ∂volume, HasDerivAt U (-F_ext t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hF_ext_loc] with t ht
    exact ((hasDerivAt_const t (convMoll δ ρ₀ x)).fun_sub (ht 0)).congr_deriv (zero_sub _)
  refine ⟨⟨CF, hCF_nn⟩, hF_ext_bd, hU_lip, hdU, ?_⟩
  have hdiff_zero := ae_eq_zero_Ioi_of_integral_mul_deriv_eq_zero
    (g := fun t ↦ convMoll δ (ρ t) x - U t)
    (hρδ_meas_t.sub hU_lip.continuous.aestronglyMeasurable)
    (fun b _ ↦ ⟨ρJam + (|convMoll δ ρ₀ x| + CF * b), fun t ht htb ↦ by
      have hm := convMoll_mem_Icc hδ (hsol.locallyIntegrable ht.le).aestronglyMeasurable
        (hρ_range t ht.le) x
      have hρδ_b : |convMoll δ (ρ t) x| ≤ ρJam := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
      have hd : |U t - U 0| ≤ CF * t := by
        have h' := hU_lip.dist_le_mul t 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht] at h'; exact h'
      have hU0 : U 0 = convMoll δ ρ₀ x := by simp [U]
      rw [hU0] at hd
      exact (abs_sub _ _).trans (add_le_add hρδ_b (by
        linarith [abs_sub_abs_le_abs_sub (U t) (convMoll δ ρ₀ x),
          mul_le_mul_of_nonneg_left htb hCF_nn]))⟩)
    (fun χ hχ hχ_cs ↦ ?_)
  · filter_upwards [hdiff_zero] with t ht
    dsimp only [Pi.zero_apply] at ht; linarith
  · let ψ : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * κ (x - p.2)
    have hψ_cd : ContDiff ℝ 1 ψ :=
      (hχ.comp contDiff_fst).mul (hκ1.comp (contDiff_const.sub contDiff_snd))
    have hψ_cs : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact
        (hχ_cs.isCompact.prod (isCompact_Icc (a := x - δ) (b := x + δ))) fun p hp ↦ by
        refine ⟨subset_tsupport χ fun h0 ↦ hp (by simp [ψ, h0]), ?_⟩
        by_contra hnot; apply hp
        have hgt : δ < |x - p.2| := lt_of_not_ge fun hle ↦ hnot
          ⟨by linarith [(abs_le.mp hle).2], by linarith [(abs_le.mp hle).1]⟩
        dsimp only [ψ, κ]; rw [scaledMoll_eq_zero_of_abs_gt hδ hgt, mul_zero]
    have hw_weak := hsol.weak_eq hψ_cd hψ_cs
    have hdt_ψ : ∀ p : ℝ × ℝ, deriv (fun s ↦ ψ (s, p.2)) p.1 = deriv χ p.1 * κ (x - p.2) :=
      fun p ↦ (((hχ.differentiable one_ne_zero p.1).hasDerivAt.mul_const
        (κ (x - p.2))).congr_deriv (by ring)).deriv
    have hdy_ψ : ∀ p : ℝ × ℝ,
        deriv (fun y ↦ ψ (p.1, y)) p.2 = -(χ p.1 * deriv κ (x - p.2)) := fun p ↦
      ((((hκ1.differentiable one_ne_zero (x - p.2)).hasDerivAt.comp p.2
        ((hasDerivAt_const p.2 x).fun_sub (hasDerivAt_id p.2))).const_mul (χ p.1)).congr_deriv
        (by ring)).deriv
    have h0_term : ∫ y : ℝ, ρ₀ y * ψ (0, y) = convMoll δ ρ₀ x * χ 0 := by
      change ∫ y : ℝ, ρ₀ y * (χ 0 * κ (x - y)) = _
      rw [show (fun y ↦ ρ₀ y * (χ 0 * κ (x - y))) = fun y ↦ χ 0 * (ρ₀ y * κ (x - y)) from
        funext fun _ ↦ by ring, integral_const_mul, mul_comm, convMoll_apply]
    have hdχ_int : Integrable (deriv χ) μ_t :=
      ((hχ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hχ_cs.deriv).integrableOn
    have hχ_int : Integrable χ μ_t :=
      (hχ.continuous.integrable_of_hasCompactSupport hχ_cs).integrableOn
    have hκx_int : Integrable (fun y ↦ κ (x - y)) volume :=
      (integrable_scaledMoll hδ).comp_sub_left x
    have hdκx_int : Integrable (fun y ↦ deriv κ (x - y)) volume := hdκ_int.comp_sub_left x
    have hi_p1 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * (deriv χ p.1 * κ (x - p.2)))
        (μ_t.prod volume) :=
      ((Integrable.mul_prod hdχ_int.norm hκx_int.norm).const_mul ρJam).mono'
        (hρ_Ω_meas.mul ((hdχ_int.aestronglyMeasurable.comp_fst).mul
          hκx_int.aestronglyMeasurable.comp_snd))
        (hρ_Ω_range.mono fun p hp ↦ by
          change ‖ρ p.1 p.2 * (deriv χ p.1 * κ (x - p.2))‖ ≤ _
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hp.1]
          exact mul_le_mul_of_nonneg_right hp.2 (by positivity))
    have hi_p2 : Integrable (fun p : ℝ × ℝ ↦
        ρ p.1 p.2 * w (nonlocalTrafficAvg ε (ρ p.1) p.2) * (-(χ p.1 * deriv κ (x - p.2))))
        (μ_t.prod volume) := by
      refine ((Integrable.mul_prod hχ_int.norm hdκx_int.norm).const_mul (ρJam * Mw')).mono'
        ((hρ_Ω_meas.mul (hw.continuous.comp_aestronglyMeasurable hq_Ω_meas)).mul
          ((hχ_int.aestronglyMeasurable.comp_fst.mul hdκx_int.aestronglyMeasurable.comp_snd).neg))
        ?_
      filter_upwards [hρ_Ω_range,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with p hp ht
      change ‖ρ p.1 p.2 * w (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (-(χ p.1 * deriv κ (x - p.2)))‖ ≤ _
      rw [norm_mul, norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg hp.1, Real.norm_eq_abs (w _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hp.2 (hwq_bd p.1 ht.out.le p.2) (abs_nonneg _) hρJam.le) (by positivity)
    simp_rw [hdt_ψ, hdy_ψ] at hw_weak
    change (∫ y : ℝ, ρ₀ y * ψ (0, y)) +
      ∫ p, (ρ p.1 p.2 * (deriv χ p.1 * κ (x - p.2)) +
        ρ p.1 p.2 * w (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (-(χ p.1 * deriv κ (x - p.2)))) ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ) = 0 at hw_weak
    rw [h0_term, hvol_Ω, integral_add hi_p1 hi_p2, integral_prod _ hi_p1,
      integral_prod _ hi_p2] at hw_weak
    have hp1_eq : (∫ t, (∫ y : ℝ, ρ t y * (deriv χ t * κ (x - y))) ∂μ_t) =
        ∫ t in Set.Ioi (0 : ℝ), convMoll δ (ρ t) x * deriv χ t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (fun y ↦ ρ t y * (deriv χ t * κ (x - y))) =
            fun y ↦ (ρ t y * κ (x - y)) * deriv χ t from funext fun _ ↦ by ring,
          integral_mul_const, convMoll_apply]
    have hp2_eq : (∫ t, (∫ y : ℝ, ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) *
        (-(χ t * deriv κ (x - y)))) ∂μ_t) = -∫ t in Set.Ioi (0 : ℝ), Fδ t * χ t := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (fun y ↦ ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * (-(χ t * deriv κ (x - y)))) =
            fun y ↦ -((ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * deriv κ (x - y)) * χ t) from
              funext fun _ ↦ by ring,
          integral_neg, integral_mul_const]
    rw [hp1_eq, hp2_eq] at hw_weak
    obtain ⟨Rχ, hRχ⟩ := hχ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let Tχ : ℝ := max Rχ 0 + 1
    have hTχ_pos : 0 < Tχ := by dsimp only [Tχ]; positivity
    have hχ_out : ∀ t ≥ Tχ, χ t = 0 ∧ deriv χ t = 0 := fun t ht ↦ by
      have hnot : t ∉ tsupport χ := fun hm ↦ by
        have hb := hRχ hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
        dsimp only [Tχ] at ht; linarith [le_abs_self t, le_max_left Rχ 0]
      exact ⟨eq_zero_of_notMem_tsupport hnot, deriv_eq_zero_of_notMem_tsupport hnot⟩
    obtain ⟨LUχ, hLUχ⟩ := exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
      ⟨⟨CF, hCF_nn⟩, hU_lip.lipschitzOnWith⟩ (exists_lipschitzOnWith_of_contDiff hχ 0 Tχ)
    obtain ⟨_, hUχ_ftc⟩ := integral_Ioc_eq_sub_of_lipschitzOnWith_ae_hasDerivAt hTχ_pos.le hLUχ
      (G' := fun t ↦ U t * deriv χ t - Fδ t * χ t) (hdU.mono fun t ht hmem ↦ by
        have ht' : HasDerivAt U (-Fδ t) t := by
          rw [show F_ext t = Fδ t from Set.indicator_of_mem (mem_Ioi.mpr hmem.1) Fδ] at ht
          exact ht
        exact (ht'.fun_mul (hχ.differentiable one_ne_zero t).hasDerivAt).congr_deriv (by ring))
    rw [(hχ_out Tχ le_rfl).1, mul_zero, show U 0 = convMoll δ ρ₀ x by simp [U],
      zero_sub] at hUχ_ftc
    have hi_U : IntegrableOn (fun t ↦ U t * deriv χ t) (Set.Ioi (0 : ℝ)) volume := by
      refine (hdχ_int.norm.const_mul (|convMoll δ ρ₀ x| + CF * Tχ)).mono'
        (hU_lip.continuous.aestronglyMeasurable.mul hdχ_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases hle : t ≤ Tχ
      · rw [norm_mul, Real.norm_eq_abs (U t)]
        have hd : |U t - U 0| ≤ CF * t := by
          have h' := hU_lip.dist_le_mul t 0
          rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht] at h'; exact h'
        rw [show U 0 = convMoll δ ρ₀ x by simp [U]] at hd
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith [abs_sub_abs_le_abs_sub (U t) (convMoll δ ρ₀ x),
          mul_le_mul_of_nonneg_left hle hCF_nn]
      · simp [(hχ_out t (le_of_not_ge hle)).2]
    have hi_F : IntegrableOn (fun t ↦ Fδ t * χ t) (Set.Ioi (0 : ℝ)) volume := by
      refine (hχ_int.norm.const_mul CF).mono' (hFδ_meas_t.mul hχ_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_eq_abs (Fδ t)]
      exact mul_le_mul_of_nonneg_right (hFδ_bd t ht.out.le) (norm_nonneg _)
    have h_ext := setIntegral_Ioc_eq_setIntegral_Ioi_of_eq_zero hTχ_pos.le (hi_U.sub hi_F)
      fun t ht ↦ by simp [(hχ_out t ht).1, (hχ_out t ht).2]
    have hi_sub := integral_sub hi_U hi_F
    change (∫ t in Set.Ioi (0 : ℝ), (U t * deriv χ t - Fδ t * χ t)) = _ at hi_sub
    change ∫ t in Set.Ioc 0 Tχ, (U t * deriv χ t - Fδ t * χ t) =
        ∫ t in Set.Ioi (0 : ℝ), (U t * deriv χ t - Fδ t * χ t) at h_ext
    rw [h_ext, hi_sub] at hUχ_ftc
    have hi_ρδ : IntegrableOn (fun t ↦ convMoll δ (ρ t) x * deriv χ t)
        (Set.Ioi (0 : ℝ)) volume := by
      refine (hdχ_int.norm.const_mul ρJam).mono'
        (hρδ_meas_t.mul hdχ_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hm := convMoll_mem_Icc hδ (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
        (hρ_range t ht.out.le) x
      rw [norm_mul, Real.norm_of_nonneg hm.1]
      exact mul_le_mul_of_nonneg_right hm.2 (norm_nonneg _)
    rw [show (fun t ↦ (convMoll δ (ρ t) x - U t) * deriv χ t) =
        fun t ↦ convMoll δ (ρ t) x * deriv χ t - U t * deriv χ t from funext fun _ ↦ sub_mul _ _ _,
      integral_sub hi_ρδ hi_U]
    linarith

/-- Exact spatially mollified distributional entropy balance at fixed scale `δ > 0` for any weak
nonlocal traffic solution `ρ` and any $C^1$ entropy `η`. -/
theorem mollified_nonlocalTraffic_entropy_eq {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {w ρ₀ : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {ρ : ℝ → ℝ → ℝ}
    (hsol : IsNonlocalTrafficSolution ε w ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, η (convMoll δ ρ₀ x) * φ (0, x)) +
      ∫ t in Set.Ioi (0 : ℝ),
        (∫ x : ℝ, η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t) =
      ∫ t in Set.Ioi (0 : ℝ),
        ∫ x : ℝ, deriv η (convMoll δ (ρ t) x) *
          (∫ y : ℝ, ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) *
            deriv (scaledMoll δ) (x - y)) * φ (t, x) := by
  let κ := scaledMoll δ
  have hκ1 : ContDiff ℝ 1 κ := (contDiff_scaledMoll δ).of_le (by simp)
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hvol_Ω : volume.restrict Ω = μ_t.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρ_Ω_meas : AEStronglyMeasurable (Function.uncurry ρ) (μ_t.prod volume) :=
    hvol_Ω ▸ hsol.locallyIntegrableOn.aestronglyMeasurable
  have hq_Ω_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2) (μ_t.prod volume) :=
    hvol_Ω ▸ aestronglyMeasurable_nonlocalTrafficAvg_uncurry ε
      hsol.locallyIntegrableOn.aestronglyMeasurable
  let Fδ : ℝ → ℝ → ℝ := fun t x ↦
    ∫ y : ℝ, ρ t y * w (nonlocalTrafficAvg ε (ρ t) y) * deriv κ (x - y)
  obtain ⟨CF₀, _, hFδ_bd⟩ := abs_convFluxDeriv_le hsol.ε_pos hρJam hw
    (fun t ht ↦ hsol.locallyIntegrable ht) hρ_range hδ
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdη, hMdη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  have hslice_eq : ∀ x : ℝ,
      η (convMoll δ ρ₀ x) * φ (0, x) +
        ∫ t in Set.Ioi (0 : ℝ), η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t =
      ∫ t in Set.Ioi (0 : ℝ), deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x) := fun x ↦ by
    obtain ⟨CF, _, hU_lip, hdU, h_ae_U⟩ := mollified_weak_ode_ae hρJam hw hsol hρ_range hδ x
    let F_ext := (Set.Ioi (0 : ℝ)).indicator fun s ↦ Fδ s x
    let U : ℝ → ℝ := fun t ↦ convMoll δ ρ₀ x - ∫ s in (0 : ℝ)..t, F_ext s
    obtain ⟨Rφ, hRφ⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let Tφ : ℝ := max Rφ 0 + 1
    have hTφ_pos : 0 < Tφ := by dsimp only [Tφ]; positivity
    have hφ_out_t : ∀ t ≥ Tφ, φ (t, x) = 0 ∧ deriv (fun s ↦ φ (s, x)) t = 0 := fun t ht ↦ by
      have hnot : (t, x) ∉ tsupport φ := fun hm ↦ by
        have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
        dsimp only [Tφ] at ht
        linarith [le_abs_self t, (le_max_left |t| |x|).trans hb, le_max_left Rφ 0]
      refine ⟨eq_zero_of_notMem_tsupport hnot, ?_⟩
      rw [deriv_fst_eq_fderiv hφ (t, x), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
    obtain ⟨LGη, hLGη⟩ := exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
      (exists_lipschitzOnWith_comp_of_isCompact isCompact_Icc hη ⟨CF, hU_lip.lipschitzOnWith⟩)
      (exists_lipschitzOnWith_of_contDiff (hφ.comp (contDiff_id.prodMk contDiff_const)) 0 Tφ)
    obtain ⟨_, hη_ftc⟩ := integral_Ioc_eq_sub_of_lipschitzOnWith_ae_hasDerivAt hTφ_pos.le hLGη
      (G' := fun t ↦ η (U t) * deriv (fun s ↦ φ (s, x)) t - deriv η (U t) * Fδ t x * φ (t, x))
      (hdU.mono fun t ht hmem ↦ by
        have ht' : HasDerivAt U (-Fδ t x) t := by
          change HasDerivAt U (-F_ext t) t at ht
          rwa [show F_ext t = Fδ t x from Set.indicator_of_mem (mem_Ioi.mpr hmem.1) _] at ht
        have h1 := (hη.differentiable one_ne_zero (U t)).hasDerivAt.comp t ht'
        have h2 : HasDerivAt (fun s : ℝ ↦ φ (s, x)) (deriv (fun s ↦ φ (s, x)) t) t :=
          ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt
        refine (h1.fun_mul h2).congr_deriv ?_
        dsimp only [Function.comp_apply]; ring)
    change _ = η (U Tφ) * φ (Tφ, x) - η (U 0) * φ (0, x) at hη_ftc
    rw [(hφ_out_t Tφ le_rfl).1, mul_zero, show U 0 = convMoll δ ρ₀ x by simp [U],
      zero_sub] at hη_ftc
    have hcongr_Ioc : ∫ t in Set.Ioc 0 Tφ,
        (η (U t) * deriv (fun s ↦ φ (s, x)) t - deriv η (U t) * Fδ t x * φ (t, x)) =
        ∫ t in Set.Ioc 0 Tφ, (η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t -
          deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x)) := by
      refine integral_congr_ae ?_
      have h_res : (fun t ↦ convMoll δ (ρ t) x) =ᵐ[volume.restrict (Set.Ioc 0 Tφ)] U := by
        have hsub : Set.Ioc (0 : ℝ) Tφ ⊆ Set.Ioi 0 := Ioc_subset_Ioi_self
        have heq : (volume.restrict (Set.Ioi (0 : ℝ))).restrict (Set.Ioc (0 : ℝ) Tφ) =
            volume.restrict (Set.Ioc (0 : ℝ) Tφ) := Measure.restrict_restrict_of_subset hsub
        change (fun t ↦ convMoll δ (ρ t) x) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] U at h_ae_U
        rw [← heq]
        exact ae_restrict_of_ae h_ae_U
      filter_upwards [h_res] with t ht; rw [ht]
    rw [hcongr_Ioc] at hη_ftc
    have hρδ_m : AEStronglyMeasurable (fun t ↦ convMoll δ (ρ t) x) μ_t := by
      simp_rw [convMoll_apply]
      exact (hρ_Ω_meas.mul ((hκ1.continuous.comp
        (continuous_const.sub continuous_snd)).aestronglyMeasurable)).integral_prod_right'
    have hFδ_m : AEStronglyMeasurable (fun t ↦ Fδ t x) μ_t :=
      ((hρ_Ω_meas.mul (hw.continuous.comp_aestronglyMeasurable hq_Ω_meas)).mul
        (((hκ1.continuous_deriv le_rfl).comp
          (continuous_const.sub continuous_snd)).aestronglyMeasurable)).integral_prod_right'
    have hdt_c : Continuous (fun s : ℝ ↦ deriv (fun r ↦ φ (r, x)) s) :=
      (hφ.comp (contDiff_id.prodMk contDiff_const)).continuous_deriv le_rfl
    have hdt_cs : HasCompactSupport (fun s : ℝ ↦ deriv (fun r ↦ φ (r, x)) s) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
        fun s hs ↦ ⟨(s, x), Classical.byContradiction fun hnp ↦ hs (by
          change deriv (fun r ↦ φ (r, x)) s = 0
          rw [deriv_fst_eq_fderiv hφ (s, x), fderiv_eq_zero_of_notMem_tsupport hnp]; simp), rfl⟩
    have hφx_c : Continuous (fun s : ℝ ↦ φ (s, x)) :=
      hφ.continuous.comp (continuous_id.prodMk continuous_const)
    have hφx_cs : HasCompactSupport (fun s : ℝ ↦ φ (s, x)) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
        fun s hs ↦ ⟨(s, x), subset_tsupport φ hs, rfl⟩
    have hi_lhs : IntegrableOn (fun t ↦ η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t)
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((hdt_c.integrable_of_hasCompactSupport hdt_cs).integrableOn.norm.const_mul
        (max Mη 0)).mono' ((hη.continuous.comp_aestronglyMeasurable hρδ_m).mul
        hdt_c.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hm := convMoll_mem_Icc hδ (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
        (hρ_range t ht.out.le) x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMη _ hm).trans (le_max_left Mη 0)) (norm_nonneg _)
    have hi_rhs : IntegrableOn (fun t ↦ deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((hφx_c.integrable_of_hasCompactSupport hφx_cs).integrableOn.norm.const_mul
        (max Mdη 0 * CF₀)).mono'
        ((((hη.continuous_deriv le_rfl).comp_aestronglyMeasurable hρδ_m).mul hFδ_m).mul
          hφx_c.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hm := convMoll_mem_Icc hδ (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
        (hρ_range t ht.out.le) x
      rw [norm_mul, norm_mul, Real.norm_eq_abs (Fδ t x)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ((hMdη _ hm).trans (le_max_left Mdη 0)) (hFδ_bd t ht.out.le x)
          (abs_nonneg _) (le_max_right Mdη 0)) (norm_nonneg _)
    have h_ext := setIntegral_Ioc_eq_setIntegral_Ioi_of_eq_zero hTφ_pos.le (hi_lhs.sub hi_rhs)
      fun t ht ↦ by simp [(hφ_out_t t ht).1, (hφ_out_t t ht).2]
    have hi_sub := integral_sub hi_lhs hi_rhs
    change (∫ t in Set.Ioi (0 : ℝ), (η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t -
        deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x))) = _ at hi_sub
    change ∫ t in Set.Ioc 0 Tφ, (η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t -
        deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x)) =
        ∫ t in Set.Ioi (0 : ℝ), (η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t -
          deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x)) at h_ext
    rw [h_ext, hi_sub] at hη_ftc
    linarith
  have hsub_qmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 - q.2))
      ((μ_t.prod volume).prod volume) (μ_t.prod volume) :=
    QuasiMeasurePreserving.prod_of_left
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).aemeasurable
      (Eventually.of_forall fun z ↦ ((MeasurePreserving.id μ_t).prod
        (measurePreserving_sub_right volume z)).quasiMeasurePreserving)
  have hρδ_joint_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ convMoll δ (ρ p.1) p.2)
      (volume.restrict Ω) := by
    rw [hvol_Ω, show (fun p : ℝ × ℝ ↦ convMoll δ (ρ p.1) p.2) =
        fun p ↦ ∫ z : ℝ, Function.uncurry ρ (p.1, p.2 - z) * κ z from funext fun p ↦ by
      rw [convMoll_apply]
      have hs := integral_sub_left_eq_self (fun z ↦ ρ p.1 (p.2 - z) * κ z) volume p.2
      simpa only [sub_sub_cancel, κ, scaledMoll_apply, Function.uncurry_apply_pair] using hs]
    exact ((hρ_Ω_meas.comp_quasiMeasurePreserving hsub_qmp).mul
      (hκ1.continuous.aestronglyMeasurable.comp_snd)).integral_prod_right'
  have hFδ_joint_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Fδ p.1 p.2) (volume.restrict Ω) := by
    rw [hvol_Ω, show (fun p : ℝ × ℝ ↦ Fδ p.1 p.2) =
        fun p ↦ ∫ z : ℝ, (Function.uncurry ρ (p.1, p.2 - z) *
          w (nonlocalTrafficAvg ε (ρ p.1) (p.2 - z))) * deriv κ z from funext fun p ↦ by
      simpa [Fδ] using integral_sub_left_eq_self (fun z ↦ ρ p.1 (p.2 - z) *
        w (nonlocalTrafficAvg ε (ρ p.1) (p.2 - z)) * deriv κ z) volume p.2]
    exact ((((hρ_Ω_meas.mul (hw.continuous.comp_aestronglyMeasurable
      hq_Ω_meas)).comp_quasiMeasurePreserving hsub_qmp)).mul
      ((hκ1.continuous_deriv le_rfl).aestronglyMeasurable.comp_snd)).integral_prod_right'
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ)]; fun_prop
  have hdt_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        change deriv (fun s ↦ φ (s, p.2)) p.1 = 0
        rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
  have hρ₀_loc : LocallyIntegrable ρ₀ volume := fun x₀ ↦
    ⟨Set.Icc (x₀ - 1) (x₀ + 1), Icc_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (C := ρJam) (by simp)).mono'
        (hρ₀_meas.mono_measure Measure.restrict_le_self)
        ((ae_restrict_of_ae hρ₀_range).mono fun _ hx ↦ by
          rw [Real.norm_of_nonneg hx.1]; exact hx.2)⟩
  have hi_0 : Integrable (fun x : ℝ ↦ η (convMoll δ ρ₀ x) * φ (0, x)) volume := by
    have hρ₀δ_cd := (hasDerivAt_convMoll_of_locallyIntegrable hδ hρ₀_loc).1
    exact ((hη.continuous.comp hρ₀δ_cd.continuous).mul
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(0, x), subset_tsupport φ fun h0 ↦ hx (by simp [h0]), rfl⟩)
  have hi_dt : Integrable (fun p : ℝ × ℝ ↦ η (convMoll δ (ρ p.1) p.2) *
      deriv (fun s ↦ φ (s, p.2)) p.1) (μ_t.prod volume) := by
    rw [← hvol_Ω]
    refine integrableOn_mul_of_ae_bound_cs (C := Mη)
      (hη.continuous.comp_aestronglyMeasurable hρδ_joint_m) ?_ hdt_c hdt_cs
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    exact hMη _ (convMoll_mem_Icc hδ (hsol.locallyIntegrable hp.1.out.le).aestronglyMeasurable
      (hρ_range p.1 hp.1.out.le) p.2)
  have hi_rhs : Integrable (fun p : ℝ × ℝ ↦
      (deriv η (convMoll δ (ρ p.1) p.2) * Fδ p.1 p.2) * φ p) (μ_t.prod volume) := by
    rw [← hvol_Ω]
    refine integrableOn_mul_of_ae_bound_cs (C := max Mdη 0 * CF₀)
      (((hη.continuous_deriv le_rfl).comp_aestronglyMeasurable hρδ_joint_m).mul hFδ_joint_m)
      ?_ hφ.continuous hsupp
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    rw [norm_mul, Real.norm_eq_abs (Fδ p.1 p.2)]
    exact mul_le_mul ((hMdη _ (convMoll_mem_Icc hδ
      (hsol.locallyIntegrable hp.1.out.le).aestronglyMeasurable
      (hρ_range p.1 hp.1.out.le) p.2)).trans (le_max_left Mdη 0))
      (hFδ_bd p.1 hp.1.out.le p.2) (abs_nonneg _) (le_max_right Mdη 0)
  have hint_x : (∫ x : ℝ, (η (convMoll δ ρ₀ x) * φ (0, x) +
      ∫ t in Set.Ioi (0 : ℝ), η (convMoll δ (ρ t) x) * deriv (fun s ↦ φ (s, x)) t)) =
      ∫ x : ℝ, ∫ t in Set.Ioi (0 : ℝ), deriv η (convMoll δ (ρ t) x) * Fδ t x * φ (t, x) :=
    integral_congr_ae (Eventually.of_forall hslice_eq)
  rw [integral_add hi_0 hi_dt.integral_prod_right] at hint_x
  rw [← integral_prod_symm _ hi_dt, integral_prod _ hi_dt] at hint_x
  rw [← integral_prod_symm _ hi_rhs, integral_prod _ hi_rhs] at hint_x
  exact hint_x

/-- Convergence of `∫ g(convMoll ((k + 1)⁻¹) f x) * ψ x dx` to `∫ g(f x) * ψ x dx` as `k → ∞`
for bounded measurable `f`, continuous `g`, and compactly supported continuous `ψ`. -/
theorem tendsto_integral_comp_convMoll {R ρJam : ℝ} (_hR : 0 ≤ R) {f ψ : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_range : ∀ᵐ x ∂volume, f x ∈ Set.Icc 0 ρJam)
    {g : ℝ → ℝ} (hg : Continuous g) (hψ : Continuous ψ)
    (hψ_supp : ∀ x ∉ Set.Icc (-R) R, ψ x = 0) :
    Tendsto (fun k : ℕ ↦ ∫ x : ℝ, g (convMoll ((k + 1 : ℝ)⁻¹) f x) * ψ x)
      atTop (𝓝 (∫ x : ℝ, g (f x) * ψ x)) := by
  let μR : Measure ℝ := volume.restrict (Set.Icc (-R) R)
  have : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hf_bd : ∀ᵐ x ∂volume, |f x| ≤ max ρJam 0 :=
    hf_range.mono fun _ hx ↦ abs_le.mpr
      ⟨by linarith [hx.1, le_max_right ρJam 0], hx.2.trans (le_max_left ρJam 0)⟩
  have hl1 := tendsto_convMoll_setIntegral_l1 (R := R) hf_meas hf_bd
  have hf_loc : LocallyIntegrable f volume := fun x₀ ↦
    ⟨Set.Icc (x₀ - 1) (x₀ + 1), Icc_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (C := max ρJam 0) (by simp)).mono'
        (hf_meas.mono_measure Measure.restrict_le_self)
        ((ae_restrict_of_ae hf_bd).mono fun _ hx ↦ Real.norm_eq_abs _ ▸ hx)⟩
  have heLp : Tendsto (fun k : ℕ ↦ eLpNorm (convMoll ((k + 1 : ℝ)⁻¹) f - f) 1 μR) atTop (𝓝 0) := by
    have hconv : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (∫ x in Set.Icc (-R) R, |convMoll ((k + 1 : ℝ)⁻¹) f x - f x|))
        atTop (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl1
    rw [ENNReal.ofReal_zero] at hconv
    refine hconv.congr fun k ↦ ?_
    have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
    have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ hf_loc).1
    have hdiff_i : Integrable (convMoll ((k + 1 : ℝ)⁻¹) f - f) μR :=
      (hcd.continuous.integrableOn_Icc).sub (hf_loc.integrableOn_isCompact isCompact_Icc)
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_i.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_i]
    congr 1
  have htim : TendstoInMeasure μR (fun k : ℕ ↦ convMoll ((k + 1 : ℝ)⁻¹) f) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.coe_ne_top heLp
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hg.continuousOn (s := Set.Icc 0 (max ρJam 0))
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hψ.continuousOn (s := Set.Icc (-R) R)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hms_ae⟩ := (htim.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hout_eq : ∀ k : ℕ, ∫ x : ℝ, g (convMoll ((k + 1 : ℝ)⁻¹) f x) * ψ x =
      ∫ x in Set.Icc (-R) R, g (convMoll ((k + 1 : ℝ)⁻¹) f x) * ψ x := fun _ ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hψ_supp x hx, mul_zero]).symm
  have hout_lim : ∫ x : ℝ, g (f x) * ψ x = ∫ x in Set.Icc (-R) R, g (f x) * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hψ_supp x hx, mul_zero]).symm
  have hcomp_eq : (fun j ↦ ∫ x : ℝ, g (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) f x) * ψ x) =
      fun j ↦ ∫ x in Set.Icc (-R) R, g (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) f x) * ψ x :=
    funext fun j ↦ hout_eq (ns (ms j))
  change Tendsto (fun j ↦ ∫ x : ℝ, g (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) f x) * ψ x)
    atTop (𝓝 (∫ x : ℝ, g (f x) * ψ x))
  rw [hcomp_eq, hout_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max Mg 0 * max Mψ 0) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
  · refine Eventually.of_forall fun j ↦ ?_
    have hδ : 0 < (((ns (ms j)) + 1 : ℝ)⁻¹) := by positivity
    exact (((hg.comp
      (hasDerivAt_convMoll_of_locallyIntegrable hδ hf_loc).1.continuous).mul
      hψ).aestronglyMeasurable)
  · refine Eventually.of_forall fun j ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hδ : 0 < (((ns (ms j)) + 1 : ℝ)⁻¹) := by positivity
    have hm := convMoll_mem_Icc hδ hf_meas
      (hf_range.mono fun _ hy ↦ ⟨hy.1, hy.2.trans (le_max_left ρJam 0)⟩) x
    rw [norm_mul]
    exact mul_le_mul ((hMg _ hm).trans (le_max_left Mg 0))
      ((hMψ x hx).trans (le_max_left Mψ 0)) (norm_nonneg _) (le_max_right Mg 0)
  · filter_upwards [hms_ae] with x hx
    exact (hg.continuousAt.tendsto.comp hx).mul tendsto_const_nhds

/-- Spatial integration-by-parts and Friedrichs-commutator decomposition of the mollified
nonlocal flux derivative against `ψ` at scale `δ > 0`. -/
theorem spatial_flux_conv_decomp {ε ρJam δ : ℝ} (hε : 0 < ε) (hρJam : 0 < ρJam)
    (hδ : 0 < δ) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {f ψ : ℝ → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_range : ∀ᵐ x ∂volume, f x ∈ Set.Icc 0 ρJam)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hψ : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    (∫ x : ℝ, deriv η (convMoll δ f x) *
      (∫ y : ℝ, f y * w (nonlocalTrafficAvg ε f y) * deriv (scaledMoll δ) (x - y)) * ψ x) =
      -(∫ x : ℝ, η (convMoll δ f x) * w (nonlocalTrafficAvg ε f x) * deriv ψ x) -
        (∫ x : ℝ, (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) *
          deriv w (nonlocalTrafficAvg ε f x) * (ε⁻¹ * (nonlocalTrafficAvg ε f x - f x)) * ψ x) +
        ∫ x : ℝ, deriv η (convMoll δ f x) *
          friedrichsComm (fun y ↦ w (nonlocalTrafficAvg ε f y))
            (fun y ↦ deriv w (nonlocalTrafficAvg ε f y) *
              (ε⁻¹ * (nonlocalTrafficAvg ε f y - f y))) δ f x * ψ x := by
  let q := nonlocalTrafficAvg ε f
  let a : ℝ → ℝ := fun y ↦ w (q y)
  let a' : ℝ → ℝ := fun y ↦ deriv w (q y) * (ε⁻¹ * (q y - f y))
  have hf_meas : AEStronglyMeasurable f volume := hf_loc.aestronglyMeasurable
  have hf_bd : ∀ᵐ y ∂volume, |f y| ≤ ρJam :=
    hf_range.mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  let Lq : ℝ≥0 := ⟨2 * ρJam / ε, div_nonneg (mul_nonneg zero_le_two hρJam.le) hε.le⟩
  have hLq : LipschitzWith Lq q := lipschitzWith_nonlocalTrafficAvg hε hρJam.le hf_meas hf_bd
  obtain ⟨Lw, hLw⟩ := exists_lipschitzOnWith_of_contDiff hw 0 ρJam
  have hq_mem : ∀ y, q y ∈ Set.Icc 0 ρJam := nonlocalTrafficAvg_mem_Icc hε hf_meas hf_range
  have ha_lip : LipschitzWith (Lw * Lq) a := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (w (q x)) (w (q y))
        ≤ (Lw : ℝ) * dist (q x) (q y) := hLw.dist_le_mul (q x) (hq_mem x) (q y) (hq_mem y)
      _ ≤ (Lw : ℝ) * ((Lq : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hLq.dist_le_mul x y) (NNReal.coe_nonneg Lw)
      _ = ↑(Lw * Lq) * dist x y := by push_cast; ring
  have hd_a : ∀ᵐ y ∂volume, HasDerivAt a (a' y) y := by
    filter_upwards [ae_hasDerivAt_nonlocalTrafficAvg hε hf_meas hf_bd] with y hy
    exact (hw.differentiable one_ne_zero (q y)).hasDerivAt.comp y hy
  obtain ⟨fδ_cd, hd_fδ⟩ := hasDerivAt_convMoll_of_locallyIntegrable hδ hf_loc
  obtain ⟨Rψ, hRψ⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max Rψ 0 + 1
  have hψ_out : ∀ x ∉ Set.Ioo (-R₀) R₀, ψ x = 0 ∧ deriv ψ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ψ := fun hm ↦ by
      have hb := hRψ hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
      have hx_ge : R₀ ≤ |x| := le_of_not_gt fun hlt ↦ hx (abs_lt.mp hlt)
      dsimp only [R₀] at hx_ge; linarith [le_max_left Rψ 0]
    exact ⟨eq_zero_of_notMem_tsupport hnot, deriv_eq_zero_of_notMem_tsupport hnot⟩
  let G : ℝ → ℝ := fun x ↦ (η (convMoll δ f x) * a x) * ψ x
  let G' : ℝ → ℝ := fun x ↦
    ((deriv η (convMoll δ f x) * (∫ y : ℝ, f y * deriv (scaledMoll δ) (x - y)) * a x +
        η (convMoll δ f x) * a' x) * ψ x) +
      η (convMoll δ f x) * a x * deriv ψ x
  obtain ⟨LG, hLG⟩ := exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
    (exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
      (exists_lipschitzOnWith_of_contDiff (hη.comp fδ_cd) (-R₀) R₀)
      ⟨Lw * Lq, ha_lip.lipschitzOnWith⟩)
    (exists_lipschitzOnWith_of_contDiff hψ (-R₀) R₀)
  obtain ⟨hi_G', hG'_zero⟩ := integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt
    (G := G) (G' := G') (by dsimp only [R₀]; positivity) hLG
    (by dsimp only [G]; rw [(hψ_out (-R₀) (by simp)).1, mul_zero])
    (by dsimp only [G]; rw [(hψ_out R₀ (by simp)).1, mul_zero])
    (fun x hx ↦ by
      have hx' : x ∉ Set.Ioo (-R₀) R₀ := fun hm ↦ hx ⟨hm.1, hm.2.le⟩
      dsimp only [G']; rw [(hψ_out x hx').1, (hψ_out x hx').2]; ring)
    (hd_a.mono fun x hx _ ↦ by
      have hd1 := ((hη.differentiable one_ne_zero (convMoll δ f x)).hasDerivAt.comp x
        (hd_fδ x)).fun_mul hx
      exact (hd1.fun_mul (hψ.differentiable one_ne_zero x).hasDerivAt).congr_deriv
        (by dsimp only [G', Function.comp_def]))
  have hag_loc : LocallyIntegrable (fun y ↦ f y * a y) volume := fun x₀ ↦
    ⟨Set.Icc (x₀ - 1) (x₀ + 1), Icc_mem_nhds (by linarith) (by linarith), by
      obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ha_lip.continuous.continuousOn (s := Set.Icc (x₀ - 1) (x₀ + 1))
      refine ((hf_loc.integrableOn_isCompact isCompact_Icc).norm.mul_const (max Ma 0)).mono'
        ((hf_meas.mono_measure Measure.restrict_le_self).mul
          ha_lip.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hMa y hy).trans (le_max_left Ma 0)) (norm_nonneg _)⟩
  have hpt_alg : ∀ x : ℝ,
      deriv η (convMoll δ f x) *
          (∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) * ψ x =
        -(η (convMoll δ f x) * a x * deriv ψ x) -
          (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x +
          deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x + G' x := fun x ↦ by
    have hcs := hasCompactSupport_scaledMoll hδ
    have hi1 : Integrable (fun y ↦ (f y * a y) * deriv (scaledMoll δ) (x - y)) volume :=
      hcs.deriv.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hag_loc
        ((contDiff_scaledMoll δ).of_le (by simp) |>.continuous_deriv le_rfl) x
    have hi2 : Integrable (fun y ↦ f y * deriv (scaledMoll δ) (x - y)) volume :=
      hcs.deriv.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf_loc
        ((contDiff_scaledMoll δ).of_le (by simp) |>.continuous_deriv le_rfl) x
    have hcomm_split : (∫ y : ℝ, (a y - a x) * f y * deriv (scaledMoll δ) (x - y)) =
        (∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) -
          a x * ∫ y : ℝ, f y * deriv (scaledMoll δ) (x - y) := by
      rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul (a x))]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    simp only [friedrichsComm_apply, hcomm_split, G']
    ring
  have hψ_i : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hψ_cs
  have hi_t1 : Integrable (fun x ↦ η (convMoll δ f x) * a x * deriv ψ x) volume :=
    (((hη.continuous.comp fδ_cd.continuous).mul ha_lip.continuous).mul
      (hψ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hψ_cs.deriv.mul_left
  have hq_cont : Continuous q := continuous_nonlocalTrafficAvg hε hf_meas hf_bd
  have ha'_meas : AEStronglyMeasurable a' volume :=
    ((hw.continuous_deriv le_rfl).comp hq_cont).aestronglyMeasurable.mul
      ((hq_cont.aestronglyMeasurable.sub hf_meas).const_mul ε⁻¹)
  obtain ⟨Mdw, hMdw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  let Ca' : ℝ := max Mdw 0 * (ε⁻¹ * (2 * ρJam))
  have ha'_bd : ∀ᵐ x ∂volume, |a' x| ≤ Ca' := by
    filter_upwards [hf_range] with x hx
    dsimp only [a']
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have h1 : |deriv w (q x)| ≤ max Mdw 0 :=
      (Real.norm_eq_abs _ ▸ hMdw _ (hq_mem x)).trans (le_max_left Mdw 0)
    have h2 : |q x - f x| ≤ 2 * ρJam :=
      abs_le.mpr ⟨by linarith [(hq_mem x).1, hx.2], by linarith [(hq_mem x).2, hx.1]⟩
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le))
      (by positivity) (le_max_right Mdw 0)
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdη, hMdη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  have hi_t2 : Integrable
      (fun x ↦ (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x)
      volume := by
    refine (hψ_i.norm.const_mul ((max Mη 0 + ρJam * max Mdη 0) * Ca')).mono'
      ((((hη.continuous.comp fδ_cd.continuous).sub
        (fδ_cd.continuous.mul
          ((hη.continuous_deriv le_rfl).comp fδ_cd.continuous))).aestronglyMeasurable
        |>.mul ha'_meas).mul hψ.continuous.aestronglyMeasurable) ?_
    filter_upwards [ha'_bd] with x hx
    have hm := convMoll_mem_Icc hδ hf_meas hf_range x
    have hb1 : |η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)| ≤
        max Mη 0 + ρJam * max Mdη 0 := by
      refine (abs_sub _ _).trans (add_le_add
        ((Real.norm_eq_abs _ ▸ hMη _ hm).trans (le_max_left Mη 0)) ?_)
      rw [abs_mul, abs_of_nonneg hm.1]
      exact mul_le_mul hm.2 ((Real.norm_eq_abs _ ▸ hMdη _ hm).trans (le_max_left Mdη 0))
        (abs_nonneg _) hρJam.le
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (a' x)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb1 hx (abs_nonneg _) (by positivity)) (norm_nonneg _)
  have hi_lhs : Integrable (fun x ↦ deriv η (convMoll δ f x) *
      (∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) * ψ x) volume := by
    have hconv_cont : Continuous (fun x ↦ ∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) :=
      (hasCompactSupport_scaledMoll hδ).deriv.continuous_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) hag_loc
        ((contDiff_scaledMoll δ).of_le (by simp) |>.continuous_deriv le_rfl)
    exact ((((hη.continuous_deriv le_rfl).comp fδ_cd.continuous).mul hconv_cont).mul
      hψ.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
  have hi_t3 : Integrable (fun x ↦ deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x)
      volume := by
    refine (((hi_lhs.sub hi_G').add hi_t1).add hi_t2).congr (Eventually.of_forall fun x ↦ ?_)
    change ((deriv η (convMoll δ f x) * ∫ y, f y * a y * deriv (scaledMoll δ) (x - y)) * ψ x -
        G' x) + η (convMoll δ f x) * a x * deriv ψ x +
        (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x = _
    linarith [hpt_alg x]
  have hint_eq : ∫ x : ℝ, deriv η (convMoll δ f x) *
      (∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) * ψ x =
      ∫ x : ℝ, (((-(η (convMoll δ f x) * a x * deriv ψ x) -
          (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x) +
          deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x) + G' x) :=
    integral_congr_ae (Eventually.of_forall hpt_alg)
  have hs1 := integral_add ((hi_t1.neg.sub hi_t2).add hi_t3) hi_G'
  have hs2 := integral_add (hi_t1.neg.sub hi_t2) hi_t3
  have hs3 := integral_sub hi_t1.neg hi_t2
  have hs4 := integral_neg (fun x ↦ η (convMoll δ f x) * a x * deriv ψ x) (μ := volume)
  have h_assoc : ∫ x : ℝ, ((η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) *
      deriv w (q x) * (ε⁻¹ * (q x - f x))) * ψ x =
      ∫ x : ℝ, (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [a']; ring)
  change ∫ x : ℝ, (((-(η (convMoll δ f x) * a x * deriv ψ x) -
      (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x) +
      deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x) + G' x) =
    (∫ x : ℝ, ((-(η (convMoll δ f x) * a x * deriv ψ x) -
      (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x) +
      deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x)) + ∫ x : ℝ, G' x at hs1
  change ∫ x : ℝ, ((-(η (convMoll δ f x) * a x * deriv ψ x) -
      (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x) +
      deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x) =
    (∫ x : ℝ, (-(η (convMoll δ f x) * a x * deriv ψ x) -
      (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x)) +
      ∫ x : ℝ, deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x at hs2
  change ∫ x : ℝ, (-(η (convMoll δ f x) * a x * deriv ψ x) -
      (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x) =
    (∫ x : ℝ, -(η (convMoll δ f x) * a x * deriv ψ x)) -
      ∫ x : ℝ, (η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) * a' x * ψ x at hs3
  change (∫ x : ℝ, deriv η (convMoll δ f x) *
      (∫ y : ℝ, f y * a y * deriv (scaledMoll δ) (x - y)) * ψ x) =
    -(∫ x : ℝ, η (convMoll δ f x) * a x * deriv ψ x) -
      (∫ x : ℝ, ((η (convMoll δ f x) - convMoll δ f x * deriv η (convMoll δ f x)) *
        deriv w (q x) * (ε⁻¹ * (q x - f x))) * ψ x) +
      ∫ x : ℝ, deriv η (convMoll δ f x) * friedrichsComm a a' δ f x * ψ x
  linarith

end MollifiedBalance

end Papers.arxiv_2011_05430
