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

public import Papers.arxiv_2011_05430.CauchyBridge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Essential $L^1_{\mathrm{loc}}$ Initial Trace at $t \to 0^+$

Establishes time-averaged $L^1_{\mathrm{loc}}$ initial trace convergence at $t \to 0^+$
(`Papers.«arxiv-2011.05430».tendsto_average_l1_initial_trace`) for boundary-inclusive
entropy-admissible weak
solutions `Papers.«arxiv-2011.05430».IsEntropyAdmissibleWeakSolution1D` of one-dimensional scalar
conservation
laws $\partial_t \rho + \partial_x f(\rho) = 0$ with $C^1$ flux and $L^\infty$ initial datum.

## Main declarations

* `Papers.«arxiv-2011.05430».tendsto_average_l1_initial_trace`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{Claw}`, `\label{s:2}`: essential $L^1_{\mathrm{loc}}$ initial trace at $t = 0^+$.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

section InitialTrace

private lemma exists_measurable_bdd_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ᵐ x ∂μ, |g x| ≤ B) :
    ∃ g_rep : α → ℝ, Measurable g_rep ∧ (∀ x, |g_rep x| ≤ B) ∧ g =ᵐ[μ] g_rep := by
  let g_rep : α → ℝ := fun x ↦ max (-B) (min B (hg.mk g x))
  refine ⟨g_rep,
    measurable_const.max (measurable_const.min hg.stronglyMeasurable_mk.measurable),
    fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hbd, hg.ae_eq_mk] with x hxb hxeq
  have hmk : |hg.mk g x| ≤ B := hxeq ▸ hxb
  dsimp only [g_rep]
  rw [min_eq_right (abs_le.mp hmk).2, max_eq_right (abs_le.mp hmk).1, hxeq]

private lemma ae_slice_integral_congr_Ioo {F₁ F₂ : ℝ × ℝ → ℝ}
    (hEq : F₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] F₂)
    {a b : ℝ} (ha : 0 ≤ a) (S : Set ℝ) :
    (∫ t in Set.Ioo a b, ∫ x in S, F₁ (t, x)) =
      ∫ t in Set.Ioo a b, ∫ x in S, F₂ (t, x) := by
  have hsub : Set.Ioo a b ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    fun _ hp ↦ ⟨lt_of_le_of_lt ha hp.1.1, trivial⟩
  have hres : F₁ =ᵐ[(volume.restrict (Set.Ioo a b)).prod volume] F₂ := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hEq
    rwa [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h1
  refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hres).mono fun _ ht ↦ ?_)
  exact integral_congr_ae (ae_restrict_of_ae ht)

private lemma exists_initial_wedge {τ : ℝ} (hτ : 0 < τ) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ 1 Θ ∧ HasCompactSupport Θ ∧
      (∀ t, 0 ≤ Θ t) ∧ Θ 0 ≤ 2 * τ ∧
      (∀ t ≥ 2 * τ, Θ t = 0) ∧ (∀ t ≥ 0, Θ t ≤ 2 * τ) ∧
      (∀ t > 0, deriv Θ t ≤ 0) ∧ (∀ t ∈ Set.Ioo 0 τ, deriv Θ t = -1) := by
  obtain ⟨α, hα_cd, _, hα0, hα1, hα_01, _⟩ := exists_smooth_ramp
  let w : ℝ → ℝ := fun s ↦ 1 - α ((s - τ) / τ)
  have hw_cont : Continuous w :=
    continuous_const.sub (hα_cd.continuous.comp ((continuous_id.sub continuous_const).div_const τ))
  have hw_01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s ↦
    ⟨sub_nonneg.mpr (hα_01 _).2, sub_le_self 1 (hα_01 _).1⟩
  have hw_one : ∀ s ≤ τ, w s = 1 := fun s hs ↦ by
    dsimp only [w]; rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le), sub_zero]
  have hw_zero : ∀ s ≥ 2 * τ, w s = 0 := fun s hs ↦ by
    dsimp only [w]; rw [hα1 _ ((one_le_div hτ).mpr (by linarith)), sub_self]
  let W : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  have hdW : ∀ t : ℝ, HasDerivAt W (w t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hw_cont.continuousAt
  have hW_cd : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hdW t).differentiableAt, (show deriv W = w from funext fun t ↦ (hdW t).deriv) ▸
      hw_cont⟩
  have hW_sub : ∀ t : ℝ, W (2 * τ) - W t = ∫ s in t..(2 * τ), w s := fun t ↦ by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 t)
      (hw_cont.intervalIntegrable (μ := volume) t (2 * τ))
    dsimp only [W]; linarith
  let Θ : ℝ → ℝ := fun t ↦ α (t + 2) * (W (2 * τ) - W t)
  have hΘ_cd : ContDiff ℝ 1 Θ :=
    ((hα_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)).mul (contDiff_const.sub hW_cd)
  have hΘ_ge2 : ∀ t ≥ 2 * τ, Θ t = 0 := fun t ht ↦ by
    have hz : ∫ s in (2 * τ)..t, w s = 0 := by
      rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le ht] at hs; exact hw_zero s hs.1
    dsimp only [Θ]; rw [hW_sub t, intervalIntegral.integral_symm, hz, neg_zero, mul_zero]
  have hΘ_cs : HasCompactSupport Θ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2 * τ))
      fun t ht ↦ ⟨le_of_not_gt fun hlt ↦ ht (by dsimp only [Θ]; rw [hα0 _ (by linarith), zero_mul]),
        le_of_not_gt fun hgt ↦ ht (hΘ_ge2 t hgt.le)⟩
  have hΘ_nn : ∀ t, 0 ≤ Θ t := fun t ↦ by
    rcases le_or_gt t (2 * τ) with hle | hgt
    · dsimp only [Θ]; rw [hW_sub t]
      exact mul_nonneg (hα_01 _).1 (intervalIntegral.integral_nonneg hle fun s _ ↦ (hw_01 s).1)
    · rw [hΘ_ge2 t hgt.le]
  have hΘ_le : ∀ t ≥ 0, Θ t ≤ 2 * τ := fun t _ ↦ by
    rcases le_or_gt t (2 * τ) with hle | hgt
    · dsimp only [Θ]; rw [hα1 (t + 2) (by linarith), one_mul, hW_sub t]
      have h1 : ∫ s in t..(2 * τ), w s ≤ ∫ _s in t..(2 * τ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle (hw_cont.intervalIntegrable t (2 * τ))
          intervalIntegrable_const fun s _ ↦ (hw_01 s).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1; linarith
    · rw [hΘ_ge2 t hgt.le]; linarith
  have hΘ_deriv : ∀ t > 0, deriv Θ t = -w t := fun t _ ↦ by
    have hd : HasDerivAt (fun s ↦ W (2 * τ) - W s) (-w t) t :=
      ((hasDerivAt_const t (W (2 * τ))).sub (hdW t)).congr_deriv (zero_sub (w t))
    have heq : Θ =ᶠ[𝓝 t] fun s ↦ W (2 * τ) - W s :=
      eventually_of_mem (Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)) fun s (hs : -1 < s) ↦ by
        dsimp only [Θ]; rw [hα1 (s + 2) (by linarith), one_mul]
    exact (hd.congr_of_eventuallyEq heq).deriv
  exact ⟨Θ, hΘ_cd, hΘ_cs, hΘ_nn, hΘ_le 0 le_rfl, hΘ_ge2, hΘ_le,
    fun t ht ↦ by rw [hΘ_deriv t ht]; linarith [(hw_01 t).1],
    fun t ht ↦ by rw [hΘ_deriv t ht.1, hw_one t ht.2.le]⟩

private lemma mollified_trace_bound_at_y {f : ℝ → ℝ} (hf : Continuous f) {B Mf : ℝ}
    (hMf : ∀ s ∈ Set.Icc (-B) B, |f s| ≤ Mf)
    {ρ₀ g₀ : ℝ → ℝ} (hg₀_b : ∀ x, |g₀ x| ≤ B) (hg₀_eq : ρ₀ =ᵐ[volume] g₀)
    {ρ : ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u) (hu_b : ∀ p, |u p| ≤ B)
    (hu_eq : Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] u)
    (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ)
    {moll : ℝ → ℝ} (hmoll_cd : ContDiff ℝ 1 moll) (hmoll_cs : HasCompactSupport moll)
    (hmoll_nn : ∀ z, 0 ≤ moll z)
    {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Set.univ, |u p - g₀ y| * moll (p.2 - y) ≤
      2 * τ * (∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) +
        8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2 := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  obtain ⟨Θ, hΘ_cd, hΘ_cs, hΘ_nn, hΘ0_le, hΘ_ge2, hΘ_le, hΘd_np, hΘd_eq⟩ :=
    exists_initial_wedge hτ
  let φ : ℝ × ℝ → ℝ := fun p ↦ Θ p.1 * moll (p.2 - y)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (hΘ_cd.comp contDiff_fst).mul (hmoll_cd.comp (contDiff_snd.sub contDiff_const))
  have hmoll_sub_cs : HasCompactSupport (fun x : ℝ ↦ moll (x - y)) :=
    hmoll_cs.comp_homeomorph (Homeomorph.subRight y)
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (hΘ_cs.isCompact.prod hmoll_sub_cs.isCompact)
      fun _ hp ↦ ⟨subset_tsupport Θ fun h0 ↦ hp (by simp [φ, h0]),
        subset_tsupport (fun x ↦ moll (x - y)) fun h0 ↦ hp (by simp [φ, h0])⟩
  have hφ_nn : ∀ p, 0 ≤ φ p := fun p ↦ mul_nonneg (hΘ_nn p.1) (hmoll_nn _)
  have hineq := h.entropy_ineq (g₀ y) hφ_cd hφ_cs hφ_nn
  have h0_eq : (∫ x : ℝ, |ρ₀ x - g₀ y| * φ (0, x)) =
      Θ 0 * ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y) := by
    have hc : (fun x : ℝ ↦ |ρ₀ x - g₀ y| * φ (0, x)) =ᵐ[volume]
        fun x ↦ Θ 0 * (|g₀ x - g₀ y| * moll (x - y)) :=
      hg₀_eq.mono fun x hx ↦ by dsimp only [φ]; rw [hx]; ring
    rw [integral_congr_ae hc, integral_const_mul]
  have h0_le : Θ 0 * (∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) ≤
      2 * τ * ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y) :=
    mul_le_mul_of_nonneg_right hΘ0_le
      (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hmoll_nn _))
  have hdt_φ : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = deriv Θ p.1 * moll (p.2 - y) :=
    fun p ↦ ((hΘ_cd.differentiable one_ne_zero p.1).hasDerivAt.mul_const (moll (p.2 - y))).deriv
  have hdx_φ : ∀ p : ℝ × ℝ, deriv (fun z ↦ φ (p.1, z)) p.2 = Θ p.1 * deriv moll (p.2 - y) :=
    fun p ↦ by
      have hd : HasDerivAt (fun z ↦ moll (z - y)) (deriv moll (p.2 - y)) p.2 := by
        have hc := (hmoll_cd.differentiable one_ne_zero (p.2 - y)).hasDerivAt.comp p.2
          ((hasDerivAt_id p.2).sub_const y)
        exact hc.congr_deriv (mul_one _)
      exact (hd.const_mul (Θ p.1)).deriv
  have hmoll_int : Integrable (fun x : ℝ ↦ moll (x - y)) volume :=
    (hmoll_cd.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      hmoll_sub_cs
  have hdω_int : Integrable (fun z : ℝ ↦ |deriv moll z|) volume :=
    ((hmoll_cd.continuous_deriv le_rfl).abs).integrable_of_hasCompactSupport hmoll_cs.deriv.abs
  have hi_tD : IntegrableOn
      (fun p : ℝ × ℝ ↦ |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y))) D volume := by
    have heq : (fun p : ℝ × ℝ ↦ |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y))) =
        fun p ↦ |u p - g₀ y| * deriv (fun s ↦ φ (s, p.2)) p.1 := funext fun p ↦ by rw [hdt_φ p]
    rw [heq]
    exact integrable_mul_of_ae_abs_le (C := 2 * B)
      (continuous_abs.measurable.comp (hu_meas.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hu_b p, hg₀_b y]))
      (integrable_deriv_fst_1d hφ_cd hφ_cs).integrableOn
  have hkf_b : ∀ p : ℝ × ℝ, |kruzkovFlux f (g₀ y) (u p)| ≤ 2 * max Mf 0 := fun p ↦ by
    have habs : |kruzkovFlux f (g₀ y) (u p)| = |f (u p) - f (g₀ y)| := by
      rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
    have h1 : |f (u p)| ≤ max Mf 0 := (hMf _ (abs_le.mp (hu_b p))).trans (le_max_left Mf 0)
    have h2 : |f (g₀ y)| ≤ max Mf 0 := (hMf _ (abs_le.mp (hg₀_b y))).trans (le_max_left Mf 0)
    rw [habs]; exact (abs_sub _ _).trans (by linarith)
  have hi_xD : IntegrableOn
      (fun p : ℝ × ℝ ↦ kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y))) D volume := by
    have heq : (fun p : ℝ × ℝ ↦ kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y))) =
        fun p ↦ kruzkovFlux f (g₀ y) (u p) * deriv (fun z ↦ φ (p.1, z)) p.2 :=
      funext fun p ↦ by rw [hdx_φ p]
    rw [heq]
    exact integrable_mul_of_ae_abs_le
      ((continuous_kruzkovFlux hf (g₀ y)).measurable.comp hu_meas).aestronglyMeasurable
      (Eventually.of_forall hkf_b) (integrable_deriv_snd_1d hφ_cd hφ_cs).integrableOn
  have hD_congr : ∫ p in D, (|ρ p.1 p.2 - g₀ y| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f (g₀ y) (ρ p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2) =
      (∫ p in D, |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y))) +
        ∫ p in D, kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) := by
    rw [← integral_add hi_tD hi_xD]
    refine integral_congr_ae (hu_eq.mono fun p hp ↦ ?_)
    have hp' : ρ p.1 p.2 = u p := hp
    change |ρ p.1 p.2 - g₀ y| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f (g₀ y) (ρ p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2 =
        |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y)) +
        kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y))
    rw [hp', hdt_φ p, hdx_φ p]
  have hsub_Ioo : Set.Ioo (0 : ℝ) τ ×ˢ (Set.univ : Set ℝ) ⊆ D := fun _ hp ↦ ⟨hp.1.1, trivial⟩
  have h_time_split : (∫ p in D, |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y))) ≤
      -(∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Set.univ, |u p - g₀ y| * moll (p.2 - y)) := by
    let G : ℝ × ℝ → ℝ := fun p ↦ if p.1 < τ then -(|u p - g₀ y| * moll (p.2 - y)) else 0
    have h_eq : Set.indicator (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ)
        (fun p : ℝ × ℝ ↦ -(|u p - g₀ y| * moll (p.2 - y))) =ᵐ[volume.restrict D] G := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      dsimp only [G]
      by_cases hlt : p.1 < τ
      · rw [Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) τ ×ˢ (Set.univ : Set ℝ) from
          ⟨⟨hp.1, hlt⟩, trivial⟩),
          ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
      · rw [Set.indicator_of_notMem
          (fun (hm : p ∈ Set.Ioo (0 : ℝ) τ ×ˢ (Set.univ : Set ℝ)) ↦ hlt hm.1.2),
          ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim]
    have hG_int : IntegrableOn G D volume := by
      have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ |u p - g₀ y| * moll (p.2 - y))
          (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ) volume :=
        integrable_mul_of_ae_abs_le (C := 2 * B)
          (continuous_abs.measurable.comp (hu_meas.sub measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hu_b p, hg₀_b y]))
          (by
            have hm_prod : Integrable (fun p : ℝ × ℝ ↦ moll (p.2 - y))
                ((volume.restrict (Set.Ioo (0 : ℝ) τ)).prod volume) :=
              ((integrableOn_const (C := (1 : ℝ))
                  (by simp : volume (Set.Ioo (0 : ℝ) τ) ≠ (∞ : ℝ≥0∞))).mul_prod
                hmoll_int).congr (Eventually.of_forall fun p ↦ one_mul _)
            change Integrable (fun p : ℝ × ℝ ↦ moll (p.2 - y))
              (volume.restrict (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ))
            rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ])
      rw [integrableOn_congr_fun_ae (g := Set.indicator (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ)
          (fun p : ℝ × ℝ ↦ -(|u p - g₀ y| * moll (p.2 - y)))) h_eq.symm]
      exact (h1.neg.integrable_indicator (measurableSet_Ioo.prod MeasurableSet.univ)).integrableOn
    have hle_pt : (fun p : ℝ × ℝ ↦ |u p - g₀ y| * (deriv Θ p.1 * moll (p.2 - y))) ≤ᵐ[
        volume.restrict D]
        G := by
      filter_upwards [ae_restrict_mem hD_meas] with p hp
      dsimp only [G]
      by_cases hlt : p.1 < τ
      · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim, hΘd_eq p.1 ⟨hp.1, hlt⟩]; linarith
      · rw [ite_eq_right_iff.mpr fun hc ↦ (hlt hc).elim]
        exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
          (mul_nonpos_of_nonpos_of_nonneg (hΘd_np p.1 hp.1) (hmoll_nn (p.2 - y)))
    have hG_eq : ∫ p in D, G p =
        -(∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Set.univ, |u p - g₀ y| * moll (p.2 - y)) := by
      rw [← integral_congr_ae h_eq,
        setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.inter_eq_right.mpr hsub_Ioo, integral_neg]
    exact (integral_mono_ae hi_tD hG_int hle_pt).trans_eq hG_eq
  have h_flux_bound : (∫ p in D, kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y))) ≤
      8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2 := by
    let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (2 * τ) ×ˢ Set.univ
    have hS_sub : S ⊆ D := fun _ hp ↦ ⟨hp.1.1, trivial⟩
    let B_fn : ℝ × ℝ → ℝ := fun p ↦ (2 * max Mf 0 * (2 * τ)) * |deriv moll (p.2 - y)|
    have hB_int : IntegrableOn B_fn S volume := by
      have hdw : Integrable (fun z : ℝ ↦ |deriv moll (z - y)|) volume := hdω_int.comp_sub_right y
      have hprod : Integrable B_fn ((volume.restrict (Set.Ioo (0 : ℝ) (2 * τ))).prod volume) :=
        ((integrableOn_const (C := 2 * max Mf 0 * (2 * τ))
            (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 2 * τ)).ne).mul_prod hdw).congr
          (Eventually.of_forall fun p ↦ rfl)
      change Integrable B_fn (volume.restrict S)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hB_eval : ∫ p in S, B_fn p = 8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2 := by
      have hprod : (volume : Measure (ℝ × ℝ)).restrict S =
          (volume.restrict (Set.Ioo (0 : ℝ) (2 * τ))).prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      change ∫ p, B_fn p ∂volume.restrict S = _
      rw [hprod, integral_prod_mul (f := fun _ : ℝ ↦ 2 * max Mf 0 * (2 * τ))
        (g := fun z : ℝ ↦ |deriv moll (z - y)|),
        setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by linarith),
        integral_sub_right_eq_self (fun z ↦ |deriv moll z|) y]
      ring
    have hout : ∀ p ∈ D, p ∉ S →
        kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) = 0 := fun p hp hpS ↦ by
      have hge : 2 * τ ≤ p.1 := by
        by_contra hlt; exact hpS ⟨⟨hp.1, not_le.mp hlt⟩, trivial⟩
      rw [hΘ_ge2 p.1 hge, zero_mul, mul_zero]
    have h_eq_S : ∫ p in D, kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) =
        ∫ p in S, kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) := by
      have hind : Set.indicator S (fun p ↦ kruzkovFlux f (g₀ y) (u p) *
          (Θ p.1 * deriv moll (p.2 - y))) =ᵐ[volume.restrict D]
          fun p ↦ kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) := by
        filter_upwards [ae_restrict_mem hD_meas] with p hp
        by_cases hpS : p ∈ S
        · rw [Set.indicator_of_mem hpS]
        · rw [Set.indicator_of_notMem hpS, hout p hp hpS]
      rw [← integral_congr_ae hind,
        setIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
        Set.inter_eq_right.mpr hS_sub]
    rw [h_eq_S]
    have hpt : ∀ p ∈ S,
        kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y)) ≤ B_fn p := fun p hp ↦ by
      have h1 : |kruzkovFlux f (g₀ y) (u p) * (Θ p.1 * deriv moll (p.2 - y))| ≤ B_fn p := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hΘ_nn p.1)]
        have hΘp : Θ p.1 ≤ 2 * τ := hΘ_le p.1 hp.1.1.le
        have hmul1 : |kruzkovFlux f (g₀ y) (u p)| * (Θ p.1 * |deriv moll (p.2 - y)|) ≤
            (2 * max Mf 0) * ((2 * τ) * |deriv moll (p.2 - y)|) :=
          mul_le_mul (hkf_b p) (mul_le_mul_of_nonneg_right hΘp (abs_nonneg _))
            (mul_nonneg (hΘ_nn p.1) (abs_nonneg _)) (by positivity)
        exact hmul1.trans_eq (by dsimp only [B_fn]; ring)
      exact (le_abs_self _).trans h1
    exact (setIntegral_mono_on (hi_xD.mono_set hS_sub) hB_int
      (measurableSet_Ioo.prod MeasurableSet.univ)
      hpt).trans_eq hB_eval
  rw [h0_eq, hD_congr] at hineq
  linarith

private lemma prod_abs_diff_mollified_integrable {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀)
    {B : ℝ} (hg₀_b : ∀ x, |g₀ x| ≤ B) {S : Set ℝ} (hS_fin : volume S ≠ (∞ : ℝ≥0∞))
    {moll : ℝ → ℝ} (hmoll_cd : ContDiff ℝ 1 moll) (hmoll_int : Integrable moll volume)
    (hmoll_nn : ∀ z, 0 ≤ moll z) :
    Integrable (fun q : ℝ × ℝ ↦ |g₀ q.2 - g₀ q.1| * moll (q.2 - q.1))
      ((volume.restrict S).prod volume) := by
  have hm : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 - q.1))
      ((volume.restrict S).prod volume) ((volume.restrict S).prod volume) :=
    (MeasurePreserving.id _).skew_product (by fun_prop)
      (Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).map_eq)
  have h0 : Integrable (fun q : ℝ × ℝ ↦ (2 * B) * moll q.2) ((volume.restrict S).prod volume) :=
    (integrableOn_const (C := 2 * B) hS_fin).mul_prod hmoll_int
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    ⟨⟨fun q ↦ (q.1, q.2 - q.1), fun q ↦ (q.1, q.2 + q.1), fun q ↦ by simp, fun q ↦ by simp⟩,
      by fun_prop, by fun_prop⟩
  have h0' : Integrable ((fun q : ℝ × ℝ ↦ (2 * B) * moll q.2) ∘ e)
      ((volume.restrict S).prod volume) := by
    change Integrable (fun q : ℝ × ℝ ↦ (2 * B) * moll (q.2 - q.1))
      ((volume.restrict S).prod volume)
    exact hm.integrable_comp_emb e.measurableEmbedding |>.mpr h0
  have hdom : Integrable (fun q : ℝ × ℝ ↦ (2 * B) * moll (q.2 - q.1))
      ((volume.restrict S).prod volume) := h0'
  refine hdom.mono (((continuous_abs.measurable.comp ((hg₀_meas.comp measurable_snd).sub
    (hg₀_meas.comp measurable_fst))).mul
    (hmoll_cd.continuous.measurable.comp
      (measurable_snd.sub measurable_fst))).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun q ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hmoll_nn _),
    Real.norm_of_nonneg (mul_nonneg (by linarith [abs_nonneg (g₀ q.1), hg₀_b q.1]) (hmoll_nn _))]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hg₀_b q.2, hg₀_b q.1]))
    (hmoll_nn _)

/-- Essential time-averaged $L^1_{\mathrm{loc}}$ initial trace convergence at $t \to 0^+$: for any
$C^1$ flux `f`, $L^\infty(\mathbb{R})$ initial datum `ρ₀`, boundary-inclusive entropy-admissible
weak solution `ρ`, and radius `R > 0`,
`τ⁻¹ * ∫ t in Ioo 0 τ, ∫ x in Icc (-R) R, |ρ t x - ρ₀ x| → 0` as `τ → 0⁺`. -/
theorem tendsto_average_l1_initial_trace {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ : ℝ → ℝ}
    (hρ₀ : MemLp ρ₀ ∞ volume) {ρ : ℝ → ℝ → ℝ} (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ * ∫ t in Set.Ioo 0 τ, ∫ x in Set.Icc (-R) R, |ρ t x - ρ₀ x|)
      (𝓝[>] 0) (𝓝 0) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B : ℝ := max (eLpNorm ρ₀ ∞ volume).toReal
    (eLpNorm (Function.uncurry ρ) ∞ (volume.restrict D)).toReal
  have hB : 0 ≤ B := le_max_of_le_left ENNReal.toReal_nonneg
  obtain ⟨g₀, hg₀_meas, hg₀_b, hg₀_eq⟩ := exists_measurable_bdd_ae_eq hρ₀.aestronglyMeasurable hB
    ((ae_abs_le_of_memLp_top hρ₀).mono fun _ hx ↦ hx.trans (le_max_left _ _))
  obtain ⟨u, hu_meas, hu_b, hu_eq⟩ := exists_measurable_bdd_ae_eq h.memLp_top.aestronglyMeasurable
    hB ((ae_abs_le_of_memLp_top h.memLp_top).mono fun _ hp ↦ hp.trans (le_max_right _ _))
  obtain ⟨Mf, hMf0⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hMf : ∀ s ∈ Set.Icc (-B) B, |f s| ≤ Mf := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using hMf0 s hs
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let g₀K : ℝ → ℝ := Set.indicator (Set.Icc (-(R + 2)) (R + 2)) g₀
  have hg₀K_b : ∀ x, |g₀K x| ≤ B := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-(R + 2)) (R + 2)
    · simp only [g₀K, Set.indicator_of_mem hx]; exact hg₀_b x
    · simp only [g₀K, Set.indicator_of_notMem hx, abs_zero]; exact hB
  have hg₀K_int : Integrable g₀K volume := by
    have h0 : IntegrableOn g₀ (Set.Icc (-(R + 2)) (R + 2)) volume :=
      Integrable.mono' (integrableOn_const (C := B)
          (by simp : volume (Set.Icc (-(R + 2)) (R + 2)) ≠ (∞ : ℝ≥0∞)))
        hg₀_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hg₀_b x)
    exact h0.integrable_indicator measurableSet_Icc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_comp_sub hg₀K_int)
      (ε / 8) (div_pos hε (by norm_num))
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  obtain ⟨moll, hmoll_cd, hmoll_cs, hmoll_nn, hmoll_ts, hmoll_one⟩ :=
    exists_unit_mollifier (E := ℝ) hδ_pos
  have hω1 : ContDiff ℝ 1 moll := hmoll_cd.of_le (by simp)
  have hmoll_int : Integrable moll volume :=
    hmoll_cd.continuous.integrable_of_hasCompactSupport hmoll_cs
  have hmoll_sub_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ moll (x - y)) volume := fun x ↦ by
    simpa using hmoll_int.comp_sub_left x
  have hdω_int : Integrable (fun z : ℝ ↦ |deriv moll z|) volume :=
    ((hω1.continuous_deriv le_rfl).abs).integrable_of_hasCompactSupport hmoll_cs.deriv.abs
  let C_flux : ℝ := 8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * (2 * (R + 1)) + 1
  have hC_flux_pos : 0 < C_flux := by positivity
  refine ⟨ε / (4 * C_flux), div_pos hε (by positivity), fun τ hτ_pos hτ_dist ↦ ?_⟩
  have hτ : 0 < τ := hτ_pos
  have hτ_lt : τ < ε / (4 * C_flux) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ] at hτ_dist; exact hτ_dist
  have h_congr_outer : (∫ t in Set.Ioo 0 τ, ∫ x in Set.Icc (-R) R, |ρ t x - ρ₀ x|) =
      ∫ t in Set.Ioo 0 τ, ∫ x in Set.Icc (-R) R, |u (t, x) - g₀ x| := by
    have h1 := ae_slice_integral_congr_Ioo (b := τ)
      (F₁ := fun p ↦ |ρ p.1 p.2 - ρ₀ p.2|) (F₂ := fun p ↦ |u p - ρ₀ p.2|)
      (hu_eq.mono fun p hp ↦ by
        change |ρ p.1 p.2 - ρ₀ p.2| = |u p - ρ₀ p.2|
        rw [show ρ p.1 p.2 = u p from hp]) le_rfl (Set.Icc (-R) R)
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ integral_congr_ae
      ((ae_restrict_of_ae hg₀_eq).mono fun x hx ↦ by dsimp only; rw [hx]))
  let Sx : Set ℝ := Set.Icc (-R) R
  let Sy : Set ℝ := Set.Icc (-(R + 1)) (R + 1)
  have hSx_fin : volume Sx ≠ (∞ : ℝ≥0∞) := by dsimp only [Sx]; exact measure_Icc_lt_top.ne
  have hSy_fin : volume Sy ≠ (∞ : ℝ≥0∞) := by dsimp only [Sy]; exact measure_Icc_lt_top.ne
  have h_omega_Sy : ∀ x ∈ Sx, ∫ y in Sy, moll (x - y) = 1 := fun x hx ↦ by
    rw [← hmoll_one]
    have h_eq : ∫ y in Sy, moll (x - y) = ∫ y : ℝ, moll (x - y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        refine eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
        have h1 := hmoll_ts hm
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
        exact ⟨by linarith [hx.1, (abs_le.mp h1).2, hδ_le1],
          by linarith [hx.2, (abs_le.mp h1).1, hδ_le1]⟩
    rw [h_eq, integral_sub_left_eq_self moll volume x]
  have h_pt_tri : ∀ t : ℝ, ∀ x ∈ Sx, |u (t, x) - g₀ x| ≤
      (∫ y in Sy, |u (t, x) - g₀ y| * moll (x - y)) + ∫ y in Sy, |g₀ y - g₀ x| * moll (x - y) := by
    intro t x hx
    have hi1 : IntegrableOn (fun y : ℝ ↦ |u (t, x) - g₀ y| * moll (x - y)) Sy volume :=
      (integrable_mul_of_ae_abs_le
        (continuous_abs.measurable.comp (measurable_const.sub hg₀_meas)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          change |(|u (t, x) - g₀ y|)| ≤ 2 * B; rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [hu_b (t, x), hg₀_b y]))
        (hmoll_sub_int x)).integrableOn
    have hi2 : IntegrableOn (fun y : ℝ ↦ |g₀ y - g₀ x| * moll (x - y)) Sy volume :=
      (integrable_mul_of_ae_abs_le
        (continuous_abs.measurable.comp (hg₀_meas.sub measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          change |(|g₀ y - g₀ x|)| ≤ 2 * B; rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [hg₀_b y, hg₀_b x]))
        (hmoll_sub_int x)).integrableOn
    calc |u (t, x) - g₀ x|
        = |u (t, x) - g₀ x| * ∫ y in Sy, moll (x - y) := by rw [h_omega_Sy x hx, mul_one]
      _ = ∫ y in Sy, |u (t, x) - g₀ x| * moll (x - y) := (integral_const_mul _ _).symm
      _ ≤ ∫ y in Sy, (|u (t, x) - g₀ y| * moll (x - y) + |g₀ y - g₀ x| * moll (x - y)) := by
          refine setIntegral_mono_on ((hmoll_sub_int x).integrableOn.const_mul _) (hi1.add hi2)
            measurableSet_Icc fun y _ ↦ ?_
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (abs_sub_le (u (t, x)) (g₀ y) (g₀ x)) (hmoll_nn _)
      _ = _ := integral_add hi1 hi2
  obtain ⟨Mmoll, hMmoll⟩ := hmoll_cs.exists_bound_of_continuous hmoll_cd.continuous
  have hMmoll_b : ∀ z, |moll z| ≤ max Mmoll 0 := fun z ↦ by
    have hm : |moll z| ≤ Mmoll := by simpa only [Real.norm_eq_abs] using hMmoll z
    exact hm.trans (le_max_left Mmoll 0)
  let Q1 : ℝ := ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, ∫ y in Sy, |u p - g₀ y| * moll (p.2 - y)
  let Q2 : ℝ := ∫ x in Sx, ∫ y in Sy, |g₀ y - g₀ x| * moll (x - y)
  have hQ1_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ |u p.1 - g₀ p.2| * moll (p.1.2 - p.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) τ ×ˢ Sx)).prod (volume.restrict Sy)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hfin : volume ((Set.Ioo (0 : ℝ) τ ×ˢ Sx) ×ˢ Sy) ≠ (∞ : ℝ≥0∞) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hSx_fin) hSy_fin
    refine Integrable.mono' (integrableOn_const (C := 2 * B * max Mmoll 0) hfin) ?_ ?_
    · exact ((continuous_abs.measurable.comp ((hu_meas.comp measurable_fst).sub
        (hg₀_meas.comp measurable_snd))).mul
        (hmoll_cd.continuous.measurable.comp
          ((measurable_snd.comp measurable_fst).sub measurable_snd))).aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [hu_b p.1, hg₀_b p.2]))
        (hMmoll_b (p.1.2 - p.2)) (abs_nonneg _) (by positivity)
  have hQ2_int : Integrable (fun p : ℝ × ℝ ↦ |g₀ p.2 - g₀ p.1| * moll (p.1 - p.2))
      ((volume.restrict Sx).prod (volume.restrict Sy)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hfin : volume (Sx ×ˢ Sy) ≠ (∞ : ℝ≥0∞) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hSx_fin hSy_fin
    refine Integrable.mono' (integrableOn_const (C := 2 * B * max Mmoll 0) hfin) ?_ ?_
    · exact ((continuous_abs.measurable.comp ((hg₀_meas.comp measurable_snd).sub
        (hg₀_meas.comp measurable_fst))).mul
        (hmoll_cd.continuous.measurable.comp
          (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    · refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [hg₀_b p.2, hg₀_b p.1]))
        (hMmoll_b (p.1 - p.2)) (abs_nonneg _) (by positivity)
  have hprod_Ioo_Sx : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) τ ×ˢ Sx) =
      (volume.restrict (Set.Ioo (0 : ℝ) τ)).prod (volume.restrict Sx) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hQ2_slice_int : Integrable (fun p : ℝ × ℝ ↦ ∫ y in Sy, |g₀ y - g₀ p.2| * moll (p.2 - y))
      ((volume.restrict (Set.Ioo (0 : ℝ) τ)).prod (volume.restrict Sx)) := by
    rw [← hprod_Ioo_Sx]
    have hfin : volume (Set.Ioo (0 : ℝ) τ ×ˢ Sx) ≠ (∞ : ℝ≥0∞) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) hSx_fin
    refine Integrable.mono'
      (integrableOn_const (C := (2 * B * max Mmoll 0) * volume.real Sy) hfin)
      (by
        rw [hprod_Ioo_Sx]
        exact hQ2_int.integral_prod_left.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hmoll_nn _))]
    have hle : ∫ y in Sy, |g₀ y - g₀ p.2| * moll (p.2 - y) ≤ ∫ _y in Sy, 2 * B * max Mmoll 0 :=
      setIntegral_mono_on (integrable_mul_of_ae_abs_le (C := 2 * B)
        (continuous_abs.measurable.comp (hg₀_meas.sub measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          change |(|g₀ y - g₀ p.2|)| ≤ 2 * B; rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [hg₀_b y, hg₀_b p.2]))
        (hmoll_sub_int p.2)).integrableOn (integrableOn_const hSy_fin) measurableSet_Icc
        fun y _ ↦ by
          change |g₀ y - g₀ p.2| * moll (p.2 - y) ≤ 2 * B * max Mmoll 0
          rw [← abs_of_nonneg (hmoll_nn (p.2 - y))]
          exact mul_le_mul ((abs_sub _ _).trans (by linarith [hg₀_b y, hg₀_b p.2]))
            (hMmoll_b (p.2 - y)) (abs_nonneg _) (by positivity)
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have h_time_Sx : (∫ t in Set.Ioo 0 τ, ∫ x in Sx, |u (t, x) - g₀ x|) ≤ Q1 + τ * Q2 := by
    have hu_g₀_int : Integrable (fun p : ℝ × ℝ ↦ |u p - g₀ p.2|)
        ((volume.restrict (Set.Ioo (0 : ℝ) τ)).prod (volume.restrict Sx)) := by
      rw [← hprod_Ioo_Sx]
      have hfin : volume (Set.Ioo (0 : ℝ) τ ×ˢ Sx) ≠ (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) hSx_fin
      exact Integrable.mono' (integrableOn_const (C := 2 * B) hfin)
        (continuous_abs.measurable.comp
          (hu_meas.sub (hg₀_meas.comp measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by linarith [hu_b p, hg₀_b p.2]))
    have hLHS : ∫ t in Set.Ioo 0 τ, ∫ x in Sx, |u (t, x) - g₀ x| =
        ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, |u p - g₀ p.2| := by
      rw [hprod_Ioo_Sx, ← integral_prod _ hu_g₀_int]
    have h_tau_Q2 : τ * Q2 =
        ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, ∫ y in Sy, |g₀ y - g₀ p.2| * moll (p.2 - y) := by
      rw [hprod_Ioo_Sx, integral_prod _ hQ2_slice_int]
      have hconst : ∫ t in Set.Ioo (0 : ℝ) τ,
          ∫ x in Sx, ∫ y in Sy, |g₀ y - g₀ x| * moll (x - y) = τ * Q2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hτ.le]
      exact hconst.symm
    have hQ2_on : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ y in Sy, |g₀ y - g₀ p.2| * moll (p.2 - y))
        (Set.Ioo (0 : ℝ) τ ×ˢ Sx) volume := by
      change Integrable _ (volume.restrict (Set.Ioo (0 : ℝ) τ ×ˢ Sx))
      rwa [hprod_Ioo_Sx]
    have hu_g₀_on : IntegrableOn (fun p : ℝ × ℝ ↦ |u p - g₀ p.2|)
        (Set.Ioo (0 : ℝ) τ ×ˢ Sx) volume := by
      change Integrable _ (volume.restrict (Set.Ioo (0 : ℝ) τ ×ˢ Sx))
      rwa [hprod_Ioo_Sx]
    rw [hLHS, h_tau_Q2, ← integral_add hQ1_int.integral_prod_left hQ2_on]
    refine setIntegral_mono_on hu_g₀_on
      (hQ1_int.integral_prod_left.add hQ2_on) (measurableSet_Ioo.prod measurableSet_Icc)
      fun p hp ↦ h_pt_tri p.1 p.2 hp.2
  have hQ1_bound : Q1 ≤ 2 * τ * (ε / 8) + 8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) *
      (2 * (R + 1)) * τ ^ 2 := by
    have hQ1_swap : Q1 = ∫ y in Sy, ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, |u p - g₀ y| * moll (p.2 - y) :=
      integral_integral_swap hQ1_int
    have h_mono_y : ∀ y ∈ Sy,
        (∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, |u p - g₀ y| * moll (p.2 - y)) ≤
          2 * τ * (∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) +
            8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2 := fun y _ ↦ by
      have hm_sub_right : Integrable (fun z : ℝ ↦ moll (z - y)) volume :=
        hmoll_int.comp_sub_right y
      have hbig : IntegrableOn (fun p : ℝ × ℝ ↦ |u p - g₀ y| * moll (p.2 - y))
          (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ) volume :=
        integrable_mul_of_ae_abs_le (C := 2 * B)
          (continuous_abs.measurable.comp (hu_meas.sub measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hu_b p, hg₀_b y]))
          (by
            have hm_prod : Integrable (fun p : ℝ × ℝ ↦ moll (p.2 - y))
                ((volume.restrict (Set.Ioo (0 : ℝ) τ)).prod volume) :=
              ((integrableOn_const (C := (1 : ℝ))
                  (by simp : volume (Set.Ioo (0 : ℝ) τ) ≠ (∞ : ℝ≥0∞))).mul_prod
                hm_sub_right).congr (Eventually.of_forall fun p ↦ one_mul _)
            change Integrable (fun p : ℝ × ℝ ↦ moll (p.2 - y))
              (volume.restrict (Set.Ioo (0 : ℝ) τ ×ˢ Set.univ))
            rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ])
      have hsub : Set.Ioo (0 : ℝ) τ ×ˢ Sx ⊆ Set.Ioo (0 : ℝ) τ ×ˢ Set.univ :=
        Set.prod_mono Subset.rfl (Set.subset_univ _)
      exact (setIntegral_mono_set hbig (Eventually.of_forall fun p ↦
        mul_nonneg (abs_nonneg _) (hmoll_nn _)) (Eventually.of_forall hsub)).trans
        (mollified_trace_bound_at_y hf.continuous hMf hg₀_b hg₀_eq hu_meas hu_b hu_eq h hω1 hmoll_cs
          hmoll_nn hτ y)
    have hprod_Sy : Integrable (fun q : ℝ × ℝ ↦ |g₀ q.2 - g₀ q.1| * moll (q.2 - q.1))
        ((volume.restrict Sy).prod volume) :=
      prod_abs_diff_mollified_integrable hg₀_meas hg₀_b hSy_fin hω1 hmoll_int hmoll_nn
    have h_int_y : IntegrableOn (fun y : ℝ ↦ ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) Sy volume :=
      hprod_Sy.integral_prod_left
    have h_trans_Sy : (∫ y in Sy, ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) ≤ ε / 8 := by
      have h_sub : ∀ y ∈ Sy, ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y) =
          ∫ z : ℝ, moll (-z) * |g₀K (y - z) - g₀K y| := fun y hy ↦ by
        have heq1 : (∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) =
            ∫ z : ℝ, |g₀ (y - z) - g₀ y| * moll (-z) := by
          have he := integral_sub_left_eq_self (fun x ↦ |g₀ x - g₀ y| * moll (x - y)) volume y
          rw [← he]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          have hsub_eq : y - z - y = -z := by ring
          change |g₀ (y - z) - g₀ y| * moll (y - z - y) = |g₀ (y - z) - g₀ y| * moll (-z)
          rw [hsub_eq]
        rw [heq1]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : -z ∈ tsupport moll
        · have hz_b := hmoll_ts hz
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg] at hz_b
          have hy_mem : y ∈ Set.Icc (-(R + 2)) (R + 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hyz_mem : y - z ∈ Set.Icc (-(R + 2)) (R + 2) :=
            ⟨by linarith [hy.1, (abs_le.mp hz_b).2, hδ_le1],
              by linarith [hy.2, (abs_le.mp hz_b).1, hδ_le1]⟩
          simp only [g₀K, Set.indicator_of_mem hy_mem, Set.indicator_of_mem hyz_mem]; ring
        · change |g₀ (y - z) - g₀ y| * moll (-z) =
              moll (-z) * |g₀K (y - z) - g₀K y|
          rw [eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul]
      have h_swap_int : Integrable (fun q : ℝ × ℝ ↦ moll (-q.2) * |g₀K (q.1 - q.2) - g₀K q.1|)
          ((volume.restrict Sy).prod volume) := by
        have hdom_z : Integrable (fun q : ℝ × ℝ ↦ moll (-q.2) * (2 * B))
            ((volume.restrict Sy).prod volume) :=
          ((integrableOn_const hSy_fin (C := (2 * B : ℝ))).mul_prod hmoll_int.comp_neg).congr
            (Eventually.of_forall fun q ↦ mul_comm _ _)
        refine hdom_z.mono (((hmoll_cd.continuous.measurable.comp measurable_neg).comp
          measurable_snd).mul (continuous_abs.measurable.comp
            (((hg₀_meas.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd)).sub
              ((hg₀_meas.indicator measurableSet_Icc).comp measurable_fst)))
          |>.aestronglyMeasurable) ?_
        refine Eventually.of_forall fun q ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hmoll_nn _),
          Real.norm_of_nonneg (mul_nonneg (hmoll_nn _) (by positivity))]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hg₀K_b (q.1 - q.2), hg₀K_b q.1])) (hmoll_nn _)
      calc ∫ y in Sy, ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)
          = ∫ y in Sy, ∫ z : ℝ, moll (-z) * |g₀K (y - z) - g₀K y| :=
              setIntegral_congr_fun measurableSet_Icc h_sub
        _ = ∫ z : ℝ, ∫ y in Sy, moll (-z) * |g₀K (y - z) - g₀K y| :=
            integral_integral_swap h_swap_int
        _ = ∫ z : ℝ, moll (-z) * ∫ y in Sy, |g₀K (y - z) - g₀K y| :=
              integral_congr_ae (Eventually.of_forall fun z ↦ integral_const_mul _ _)
        _ ≤ ∫ z : ℝ, moll (-z) * (ε / 8) := by
              have hi_L : Integrable (fun z : ℝ ↦ moll (-z) * ∫ y in Sy, |g₀K (y - z) - g₀K y|)
                  volume :=
                h_swap_int.integral_prod_right.congr
                  (Eventually.of_forall fun z ↦
                    (integral_const_mul (moll (-z)) (fun y ↦ |g₀K (y - z) - g₀K y|)))
              refine integral_mono hi_L (hmoll_int.comp_neg.mul_const (ε / 8)) fun z ↦ ?_
              by_cases hz : -z ∈ tsupport moll
              · have hz_b := hmoll_ts hz
                rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg] at hz_b
                have hz_lt : dist z 0 < δ₀ := by
                  rw [Real.dist_eq, sub_zero]; exact hz_b.trans_lt hδ_lt
                have htr := hδ₀ hz_lt
                rw [Real.dist_eq, sub_zero,
                  abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
                have h_le_all : ∫ y in Sy, |g₀K (y - z) - g₀K y| ≤
                    ∫ y : ℝ, |g₀K (y - z) - g₀K y| :=
                  setIntegral_le_integral ((hg₀K_int.comp_sub_right z).sub hg₀K_int).abs
                    (Eventually.of_forall fun _ ↦ abs_nonneg _)
                have htr' : ∫ y : ℝ, |g₀K (y - z) - g₀K y| < ε / 8 := by
                  simpa only [Real.norm_eq_abs] using htr
                exact mul_le_mul_of_nonneg_left (h_le_all.trans htr'.le) (hmoll_nn _)
              · rw [eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
        _ = ε / 8 := by rw [integral_mul_const, integral_neg_eq_self, hmoll_one, one_mul]
    calc Q1
        = ∫ y in Sy, ∫ p in Set.Ioo (0 : ℝ) τ ×ˢ Sx, |u p - g₀ y| * moll (p.2 - y) := hQ1_swap
      _ ≤ ∫ y in Sy, (2 * τ * (∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) +
            8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2) :=
          setIntegral_mono_on hQ1_int.integral_prod_right
            (by
              exact (h_int_y.const_mul (2 * τ)).add
                (integrableOn_const (C := 8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2)
                  hSy_fin))
            measurableSet_Icc h_mono_y
      _ = 2 * τ * (∫ y in Sy, ∫ x : ℝ, |g₀ x - g₀ y| * moll (x - y)) +
            (8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * τ ^ 2) * volume.real Sy := by
          rw [integral_add (h_int_y.const_mul (2 * τ)) (integrableOn_const hSy_fin),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real Sy)]
      _ ≤ 2 * τ * (ε / 8) + 8 * max Mf 0 * (∫ z : ℝ, |deriv moll z|) * (2 * (R + 1)) * τ ^ 2 := by
          have hvol : volume.real Sy = 2 * (R + 1) := by
            simp only [Sy, Measure.real_def, Real.volume_Icc]
            rw [ENNReal.toReal_ofReal (by linarith)]; ring
          rw [hvol]
          have hmul_le := mul_le_mul_of_nonneg_left h_trans_Sy (by positivity : 0 ≤ 2 * τ)
          linarith
  have hQ2_bound : Q2 ≤ ε / 8 := by
    have h_sub : ∀ x ∈ Sx, ∫ y in Sy, |g₀ y - g₀ x| * moll (x - y) ≤
        ∫ z : ℝ, moll z * |g₀K (x - z) - g₀K x| := fun x hx ↦ by
      have hi_y : Integrable (fun y : ℝ ↦ |g₀ y - g₀ x| * moll (x - y)) volume :=
        integrable_mul_of_ae_abs_le (C := 2 * B)
          (continuous_abs.measurable.comp (hg₀_meas.sub measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hg₀_b y, hg₀_b x]))
          (hmoll_sub_int x)
      have h_full : (∫ y in Sy, |g₀ y - g₀ x| * moll (x - y)) ≤
          ∫ y : ℝ, |g₀ y - g₀ x| * moll (x - y) :=
        setIntegral_le_integral hi_y
          (Eventually.of_forall fun y ↦ mul_nonneg (abs_nonneg _) (hmoll_nn _))
      refine h_full.trans_eq ?_
      rw [← integral_sub_left_eq_self (fun y ↦ |g₀ y - g₀ x| * moll (x - y)) volume x]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [sub_sub_cancel]
      by_cases hz : z ∈ tsupport moll
      · have hz_b := hmoll_ts hz
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hz_b
        have hx_mem : x ∈ Set.Icc (-(R + 2)) (R + 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hxz_mem : x - z ∈ Set.Icc (-(R + 2)) (R + 2) :=
          ⟨by linarith [hx.1, (abs_le.mp hz_b).2, hδ_le1],
            by linarith [hx.2, (abs_le.mp hz_b).1, hδ_le1]⟩
        simp only [g₀K, Set.indicator_of_mem hx_mem, Set.indicator_of_mem hxz_mem]; ring
      · change |g₀ (x - z) - g₀ x| * moll z = moll z * |g₀K (x - z) - g₀K x|
        rw [eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul]
    have h_swap_int : Integrable (fun q : ℝ × ℝ ↦ moll q.2 * |g₀K (q.1 - q.2) - g₀K q.1|)
        ((volume.restrict Sx).prod volume) := by
      have hdom_z : Integrable (fun q : ℝ × ℝ ↦ moll q.2 * (2 * B))
          ((volume.restrict Sx).prod volume) :=
        ((integrableOn_const hSx_fin (C := (2 * B : ℝ))).mul_prod hmoll_int).congr
          (Eventually.of_forall fun q ↦ mul_comm _ _)
      refine hdom_z.mono (((hmoll_cd.continuous.measurable.comp measurable_snd).mul
        (continuous_abs.measurable.comp
          (((hg₀_meas.indicator measurableSet_Icc).comp (measurable_fst.sub measurable_snd)).sub
            ((hg₀_meas.indicator measurableSet_Icc).comp measurable_fst))))
        |>.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun q ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hmoll_nn _),
        Real.norm_of_nonneg (mul_nonneg (hmoll_nn _) (by positivity))]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hg₀K_b (q.1 - q.2), hg₀K_b q.1])) (hmoll_nn _)
    calc Q2
        ≤ ∫ x in Sx, ∫ z : ℝ, moll z * |g₀K (x - z) - g₀K x| :=
          setIntegral_mono_on hQ2_int.integral_prod_left h_swap_int.integral_prod_left
            measurableSet_Icc h_sub
      _ = ∫ z : ℝ, ∫ x in Sx, moll z * |g₀K (x - z) - g₀K x| := integral_integral_swap h_swap_int
      _ = ∫ z : ℝ, moll z * ∫ x in Sx, |g₀K (x - z) - g₀K x| :=
          integral_congr_ae (Eventually.of_forall fun z ↦ integral_const_mul _ _)
      _ ≤ ∫ z : ℝ, moll z * (ε / 8) := by
          have hi_L : Integrable (fun z : ℝ ↦ moll z * ∫ x in Sx, |g₀K (x - z) - g₀K x|) volume :=
            h_swap_int.integral_prod_right.congr
              (Eventually.of_forall fun z ↦
                (integral_const_mul (moll z) (fun x ↦ |g₀K (x - z) - g₀K x|)))
          refine integral_mono hi_L (hmoll_int.mul_const (ε / 8)) fun z ↦ ?_
          by_cases hz : z ∈ tsupport moll
          · have hz_b := hmoll_ts hz
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hz_b
            have htr := hδ₀ (by rw [Real.dist_eq, sub_zero]; exact hz_b.trans_lt hδ_lt)
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
            have h_le_all : ∫ x in Sx, |g₀K (x - z) - g₀K x| ≤
                ∫ x : ℝ, |g₀K (x - z) - g₀K x| :=
              setIntegral_le_integral ((hg₀K_int.comp_sub_right z).sub hg₀K_int).abs
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
            have htr' : ∫ x : ℝ, |g₀K (x - z) - g₀K x| < ε / 8 := by
              simpa only [Real.norm_eq_abs] using htr
            exact mul_le_mul_of_nonneg_left (h_le_all.trans htr'.le) (hmoll_nn _)
          · rw [eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
      _ = ε / 8 := by rw [integral_mul_const, hmoll_one, one_mul]
  have h_nn : 0 ≤ τ⁻¹ * ∫ t in Set.Ioo 0 τ, ∫ x in Sx, |ρ t x - ρ₀ x| :=
    mul_nonneg (inv_nonneg.mpr hτ.le)
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  have h_tot : τ⁻¹ * ∫ t in Set.Ioo 0 τ, ∫ x in Sx, |ρ t x - ρ₀ x| ≤
      3 * (ε / 8) + C_flux * τ := by
    rw [h_congr_outer]
    have h1 : (∫ t in Set.Ioo 0 τ, ∫ x in Sx, |u (t, x) - g₀ x|) ≤
        3 * (ε / 8) * τ + C_flux * τ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hQ2_bound hτ.le
      dsimp only [C_flux]; nlinarith [sq_nonneg τ]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hτ.le)
    refine hmul.trans_eq ?_
    field_simp [hτ.ne']
  have hC_lt : C_flux * τ < ε / 4 :=
    (mul_lt_mul_of_pos_left hτ_lt hC_flux_pos).trans_eq (by field_simp [hC_flux_pos.ne'])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
  linarith

end InitialTrace

end Papers.arxiv_2011_05430
