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

public import Papers.arxiv_2011_05430.InitialTrace

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Space-Time a.e. Uniqueness and Traffic Existence/Uniqueness

Establishes global two-dimensional space-time a.e. uniqueness for boundary-inclusive
entropy-admissible weak solutions without assuming a priori time-slice continuity, and specializes
existence and uniqueness to admissible traffic velocities
`Papers.«arxiv-2011.05430».IsAdmissibleTrafficVelocity`:

1. Global 2D space-time a.e. uniqueness for boundary-inclusive entropy-admissible weak solutions
   with $C^1$ flux and $L^\infty$ initial datum
   (`Papers.«arxiv-2011.05430».isEntropyAdmissibleWeakSolution1D_unique_ae`).
2. Specialization to admissible traffic velocities
`Papers.«arxiv-2011.05430».IsAdmissibleTrafficVelocity`:
   global existence of a $[0, \rho_{\mathrm{jam}}]$-valued entropy solution and space-time a.e.
   uniqueness among all $[0, \rho_{\mathrm{jam}}]$-valued boundary-inclusive entropy-admissible
   weak solutions (`Papers.«arxiv-2011.05430».exists_unique_traffic_entropy_solution`,
   `Papers.«arxiv-2011.05430».traffic_entropy_solution_unique_ae`).

## Main declarations

* `Papers.«arxiv-2011.05430».isEntropyAdmissibleWeakSolution1D_unique_ae`.
* `Papers.«arxiv-2011.05430».exists_unique_traffic_entropy_solution`,
  `Papers.«arxiv-2011.05430».traffic_entropy_solution_unique_ae`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{Claw}`, `\label{s:2}`: Kružkov cone uniqueness and global space-time a.e. uniqueness
  of the entropy-admissible traffic solution.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Global 2D-a.e. Uniqueness via Kružkov Doubling -/

section Uniqueness

private lemma satisfiesKruzkovEntropyOn_euclid1_of_1d {f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f u) :
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (euclid1Equiv ∘ f)
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2)) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_open : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hD_pre : Prod.map id euclid1Equiv.symm ⁻¹' D =
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext ⟨t, x⟩; simp [D]
  have hFu : LocallyIntegrableOn ((euclid1Equiv ∘ f) ∘ u) D volume := by
    intro p hp
    obtain ⟨U, hU, hint⟩ := hu.locallyIntegrableOn_flux p hp
    exact ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hint⟩
  rw [← hD_pre]
  refine satisfiesKruzkovEntropyOn_euclid1_of_forall_lax hD_open hu.locallyIntegrableOn hFu
    fun k ↦ ?_
  refine ⟨by simpa only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs] using
      (hu.locallyIntegrableOn.sub (locallyIntegrableOn_const k)).norm, ?_, fun φ hφ ↦ ?_⟩
  · intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ D := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hK_comp : IsCompact K := isCompact_closedBall p (r / 2)
    have hi₁ : IntegrableOn u K volume :=
      hu.locallyIntegrableOn.integrableOn_compact_subset hK_sub hK_comp
    have hi₂ : IntegrableOn (f ∘ u) K volume :=
      hu.locallyIntegrableOn_flux.integrableOn_compact_subset hK_sub hK_comp
    have hdom : IntegrableOn (fun q ↦ |f (u q) - f k|) K volume := by
      have hn : IntegrableOn (fun q ↦ ‖(f ∘ u) q - f k‖) K volume :=
        (hi₂.sub (integrableOn_const (C := f k) hK_comp.measure_lt_top.ne)).norm
      simpa only [Function.comp_def, Real.norm_eq_abs] using hn
    refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      hdom.mono' ?_ (Eventually.of_forall fun q ↦ ?_)⟩
    · have hsgn : AEStronglyMeasurable (fun q ↦ Real.sign (u q - k)) (volume.restrict K) := by
        have h_eq : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
          ext s; rcases lt_trichotomy s 0 with h | rfl | h
          · simp [Real.sign_of_neg h, h]
          · simp
          · simp [Real.sign_of_pos h, not_lt.mpr h.le, h]
        rw [h_eq]
        exact (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
            measurable_const) |>.comp_aemeasurable
          (hi₁.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
      have hsub : AEStronglyMeasurable (fun q ↦ (euclid1Equiv ∘ f) (u q) 0 -
          (euclid1Equiv ∘ f) k 0) (volume.restrict K) := by
        have heq : (fun q ↦ (euclid1Equiv ∘ f) (u q) 0 - (euclid1Equiv ∘ f) k 0) =
            fun q ↦ f (u q) - f k := funext fun q ↦ by simp
        rw [heq]; exact hi₂.aestronglyMeasurable.sub aestronglyMeasurable_const
      exact hsgn.mul hsub
    · dsimp only [Function.comp_def]
      have hfc1 : (euclid1Equiv (f (u q))).ofLp 0 = f (u q) := by simp
      have hfc2 : (euclid1Equiv (f k)).ofLp 0 = f k := by simp
      rw [Real.norm_eq_abs, hfc1, hfc2, real_sign_mul_sub_eq_kruzkovFlux, kruzkovFlux_apply]
      split_ifs <;> simp [abs_sub_comm]
  · have hflux_comp : ∀ s : ℝ, (euclid1Equiv ∘ f) s 0 = f s := fun s ↦ by simp
    simpa only [hflux_comp, real_sign_mul_sub_eq_kruzkovFlux] using hu.entropy_ineq k hφ

private lemma kruzkov_doubling_pos_ineq_1d {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u v : ℝ × ℝ → ℝ}
    (hu : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f u)
    (hv : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f v)
    {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p| ≤ B)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (max (u p - v p) 0 * deriv (fun t ↦ φ (t, p.2)) p.1 +
        (f (max (u p) (v p)) - f (v p)) * deriv (fun x ↦ φ (p.1, x)) p.2) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let D₁ : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let e : ℝ × ℝ ≃ₜ ℝ × EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.refl ℝ).prodCongr euclid1Equiv.toHomeomorph
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.measurePreserving
  have hmp_symm : MeasurePreserving e.symm volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.symm.measurePreserving
  have hpre : e.symm ⁻¹' D = D₁ := by ext ⟨t, x⟩; simp [D, D₁, e]
  have hmp_res : MeasurePreserving e.symm (volume.restrict D₁) (volume.restrict D) := by
    rw [← hpre]; exact hmp_symm.restrict_preimage (isOpen_Ioi.prod isOpen_univ).measurableSet
  have hF : ContDiff ℝ 1 (euclid1Equiv ∘ f) := euclid1Equiv.contDiff.comp hf
  have hu₁ := satisfiesKruzkovEntropyOn_euclid1_of_1d hu
  have hv₁ := satisfiesKruzkovEntropyOn_euclid1_of_1d hv
  have hub₁ : ∀ᵐ p ∂volume.restrict D₁, |u (p.1, euclid1Equiv.symm p.2)| ≤ B :=
    hmp_res.quasiMeasurePreserving.ae hub
  have hvb₁ : ∀ᵐ p ∂volume.restrict D₁, |v (p.1, euclid1Equiv.symm p.2)| ≤ B :=
    hmp_res.quasiMeasurePreserving.ae hvb
  let ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := φ ∘ e.symm
  have hψ : IsNonnegSmoothCompactTestOn D₁ ψ :=
    isNonnegSmoothCompactTestOn_comp_symm (D₁ := D) (D₂ := D₁) e
      (contDiff_fst.prodMk (euclid1Equiv.symm.contDiff.comp contDiff_snd))
      (fun _ hp hm ↦ hp ⟨hm.1, trivial⟩) hφ
  have hdoub := kruzkov_doubling_pos_ineq hF hu₁ hv₁ hB hub₁ hvb₁ hψ
  have hpre_e : e ⁻¹' D₁ = D := by ext ⟨t, x⟩; simp [D, D₁, e]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre_e] at hdoub
  refine hdoub.trans_eq (setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
    fun p _ ↦ ?_)
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have h1 : ContDiff ℝ 1 (fun r ↦ φ (p.1, r)) := hφ1.comp (contDiff_const.prodMk contDiff_id)
  have hdt : deriv (fun s ↦ ψ (s, euclid1Equiv p.2)) p.1 = deriv (fun s ↦ φ (s, p.2)) p.1 :=
    congrArg (fun g ↦ deriv g p.1) (funext fun s ↦ by simp [ψ, e])
  have hf_eq : fderiv ℝ (fun x ↦ ψ (p.1, x)) (euclid1Equiv p.2) =
      (fderiv ℝ (fun r ↦ φ (p.1, r)) p.2).comp
        euclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((h1.differentiable one_ne_zero p.2).hasFDerivAt.comp (euclid1Equiv p.2)
      euclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hdx : fderiv ℝ (fun x ↦ ψ (p.1, x)) (euclid1Equiv p.2)
      (kruzkovPosFlux (euclid1Equiv ∘ f) (u p) (v p)) =
      (f (max (u p) (v p)) - f (v p)) * deriv (fun r ↦ φ (p.1, r)) p.2 := by
    rw [hf_eq, kruzkovPosFlux_apply]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, euclid1Equiv_symm_apply, Function.comp_apply,
      PiLp.sub_apply, euclid1Equiv_apply, PiLp.single_apply, Fin.isValue,
      fderiv_eq_smul_deriv, smul_eq_mul, ↓reduceIte]
  have he_p : e p = (p.1, euclid1Equiv p.2) := rfl
  rw [he_p, euclid1Equiv.symm_apply_apply, hdt, hdx]

private lemma integrableOn_max_sub_rect {B : ℝ} (hB : 0 ≤ B) {u v : ℝ × ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hv : LocallyIntegrableOn v (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p| ≤ B)
    {a b c d : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun p : ℝ × ℝ ↦ max (u p - v p) 0) (Set.Ioo a b ×ˢ Set.Icc c d) volume := by
  have hsub : Set.Ioo a b ×ˢ Set.Icc c d ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    fun _ hp ↦ ⟨lt_of_le_of_lt ha hp.1.1, trivial⟩
  have hfin : volume (Set.Ioo a b ×ˢ Set.Icc c d) ≠ (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  refine Integrable.mono' (integrableOn_const (C := 2 * B) hfin)
    (((hu.aestronglyMeasurable.mono_set hsub).sub
      (hv.aestronglyMeasurable.mono_set hsub)).sup aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hub,
    ae_restrict_of_ae_restrict_of_subset hsub hvb] with p hp hq
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith)

private lemma doubling_cone_decay_step {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B L : ℝ} (hB : 0 ≤ B)
    (hL : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → |f (max a b) - f b| ≤ L * max (a - b) 0)
    (hL_nn : 0 ≤ L)
    {u v : ℝ × ℝ → ℝ}
    (hu : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f u)
    (hv : SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f v)
    (hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p| ≤ B)
    (hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p| ≤ B)
    {R T : ℝ} (hT : 0 < T) :
    ∃ C_α ≥ 0, ∀ {τ : ℝ}, 0 < τ → 2 * τ < T →
      ∫ p in Set.Ioo (2 * τ) T ×ˢ Set.Icc (-R) R, max (u p - v p) 0 ≤
        (2 * T * C_α) * (τ⁻¹ * ∫ p in Set.Ioo τ (2 * τ) ×ˢ
          Set.Icc (-(R + 2 * L * T + 2)) (R + 2 * L * T + 2), max (u p - v p) 0) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  have hα_cs : HasCompactSupport (deriv α) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun _ hs ↦ ⟨(hα_ts (subset_tsupport (deriv α) hs)).1.le,
        (hα_ts (subset_tsupport (deriv α) hs)).2.le⟩
  obtain ⟨C₀, hC₀⟩ := hα_cs.exists_bound_of_continuous (hα1_cd.continuous_deriv le_rfl)
  let C_α : ℝ := max C₀ 0
  have hC_α_nn : 0 ≤ C_α := le_max_right _ _
  have hα_d_le : ∀ s : ℝ, deriv α s ≤ C_α := fun s ↦ by
    have hs : |deriv α s| ≤ C₀ := by simpa only [Real.norm_eq_abs] using hC₀ s
    exact (le_abs_self _).trans (hs.trans (le_max_left _ _))
  refine ⟨C_α, hC_α_nn, fun {τ} hτ _ ↦ ?_⟩
  let w : ℝ → ℝ := fun s ↦ 1 - α ((s - T) / T)
  have hw_cd : ContDiff ℝ ∞ w :=
    contDiff_const.sub (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const T))
  have hw_01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s ↦
    ⟨sub_nonneg.mpr (hα_01 _).2, sub_le_self 1 (hα_01 _).1⟩
  have hw_one : ∀ s ≤ T, w s = 1 := fun s hs ↦ by
    dsimp only [w]; rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le), sub_zero]
  have hw_zero : ∀ s ≥ 2 * T, w s = 0 := fun s hs ↦ by
    dsimp only [w]; rw [hα1 _ ((one_le_div hT).mpr (by linarith)), sub_self]
  let W : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  have hdW : ∀ t : ℝ, HasDerivAt W (w t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cd.continuous.intervalIntegrable 0 t)
      (hw_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hw_cd.continuous.continuousAt
  have hW_cd : ContDiff ℝ ∞ W := contDiff_infty_iff_deriv.mpr
    ⟨fun t ↦ (hdW t).differentiableAt, (show deriv W = w from funext fun t ↦ (hdW t).deriv) ▸ hw_cd⟩
  let Θ : ℝ → ℝ := fun t ↦ W (2 * T) - W t
  have hΘ_cd : ContDiff ℝ ∞ Θ := contDiff_const.sub hW_cd
  have hΘ_sub : ∀ t : ℝ, Θ t = ∫ s in t..(2 * T), w s := fun t ↦ by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hw_cd.continuous.intervalIntegrable (μ := volume) 0 t)
      (hw_cd.continuous.intervalIntegrable (μ := volume) t (2 * T))
    dsimp only [Θ, W]; linarith
  have hΘ_ge : ∀ t ≥ 2 * T, Θ t = 0 := fun t ht ↦ by
    have hz : ∫ s in (2 * T)..t, w s = 0 := by
      rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le ht] at hs; exact hw_zero s hs.1
    rw [hΘ_sub t, intervalIntegral.integral_symm, hz, neg_zero]
  have hΘ_nn : ∀ t, 0 ≤ Θ t := fun t ↦ by
    rcases le_or_gt t (2 * T) with hle | hgt
    · rw [hΘ_sub t]; exact intervalIntegral.integral_nonneg hle fun s _ ↦ (hw_01 s).1
    · rw [hΘ_ge t hgt.le]
  have hΘ_le : ∀ t ≥ 0, Θ t ≤ 2 * T := fun t _ ↦ by
    rcases le_or_gt t (2 * T) with hle | hgt
    · rw [hΘ_sub t]
      have h1 : ∫ s in t..(2 * T), w s ≤ ∫ _s in t..(2 * T), (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle (hw_cd.continuous.intervalIntegrable t (2 * T))
          intervalIntegrable_const fun s _ ↦ (hw_01 s).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1; linarith
    · rw [hΘ_ge t hgt.le]; linarith
  have hdΘ : ∀ t : ℝ, HasDerivAt Θ (-w t) t := fun t ↦
    ((hasDerivAt_const t (W (2 * T))).sub (hdW t)).congr_deriv (zero_sub (w t))
  let g : ℝ → ℝ := fun t ↦ α ((t - τ) / τ) * Θ t
  have hg_cd : ContDiff ℝ ∞ g :=
    (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const τ)).mul hΘ_cd
  have hg1_cd : ContDiff ℝ 1 g := hg_cd.of_le (by simp)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (hα_01 _).1 (hΘ_nn t)
  have hdg : ∀ t : ℝ, deriv g t =
      (τ⁻¹ * deriv α ((t - τ) / τ)) * Θ t + α ((t - τ) / τ) * (-w t) := fun t ↦ by
    have hd1 : HasDerivAt (fun s ↦ α ((s - τ) / τ)) (τ⁻¹ * deriv α ((t - τ) / τ)) t := by
      have hc := (hα1_cd.differentiable one_ne_zero ((t - τ) / τ)).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const τ).div_const τ)
      exact hc.congr_deriv (by ring)
    exact (hd1.mul (hdΘ t)).deriv
  let r : ℝ → ℝ := fun x ↦ √(x ^ 2 + 1)
  have hr_pos : ∀ x : ℝ, 0 < x ^ 2 + 1 := fun x ↦ by positivity
  have hr_cd : ContDiff ℝ ∞ r :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun x ↦ (hr_pos x).ne'
  have hdr : ∀ x : ℝ, HasDerivAt r (x / r x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 1) (2 * x ^ 1) x :=
      ((hasDerivAt_pow 2 x).add_const 1).congr_deriv (by ring)
    have h2 := (Real.hasDerivAt_sqrt (hr_pos x).ne').comp x h1
    have hrt : r x ≠ 0 := (Real.sqrt_pos.mpr (hr_pos x)).ne'
    exact h2.congr_deriv (by dsimp only [r]; field_simp)
  have hdr_abs : ∀ x : ℝ, |deriv r x| ≤ 1 := fun x ↦ by
    rw [(hdr x).deriv, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hr_pos x)),
      div_le_one (Real.sqrt_pos.mpr (hr_pos x)), ← Real.sqrt_sq (abs_nonneg x), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_bounds : ∀ x : ℝ, |x| ≤ r x ∧ r x ≤ |x| + 1 := fun x ↦ by
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (abs_nonneg x), sq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    · have h1 : x ^ 2 + 1 ≤ (|x| + 1) ^ 2 := by
        rw [add_sq, sq_abs, one_pow]; linarith [abs_nonneg x]
      calc r x ≤ √((|x| + 1) ^ 2) := Real.sqrt_le_sqrt h1
        _ = |x| + 1 := Real.sqrt_sq (by positivity)
  let χ : ℝ → ℝ := fun s ↦ 1 - α s
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub hα_cd
  have hχ1_cd : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
  have hχ_01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s ↦
    ⟨sub_nonneg.mpr (hα_01 s).2, sub_le_self 1 (hα_01 s).1⟩
  have hdχ : ∀ s, deriv χ s = -deriv α s := fun s ↦
    ((hasDerivAt_const s (1 : ℝ)).sub (hα1_cd.differentiable one_ne_zero s).hasDerivAt).congr_deriv
      (zero_sub _) |>.deriv
  let s_cone : ℝ × ℝ → ℝ := fun p ↦ r p.2 - (R + 1 + L * (2 * T - p.1))
  let φ : ℝ × ℝ → ℝ := fun p ↦ g p.1 * χ (s_cone p)
  let R_big : ℝ := R + 2 * L * T + 2
  have hts_φ : tsupport φ ⊆ Set.Icc τ (2 * T) ×ˢ Set.Icc (-R_big) R_big :=
    closure_minimal (fun p hp ↦ by
      have hg_nz : g p.1 ≠ 0 := fun h0 ↦ hp (by simp [φ, h0])
      have hχ_nz : χ (s_cone p) ≠ 0 := fun h0 ↦ hp (by simp [φ, h0])
      have ht1 : τ ≤ p.1 := by
        by_contra hlt
        exact hg_nz (by
          dsimp only [g]
          rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le), zero_mul])
      have ht2 : p.1 ≤ 2 * T := by
        by_contra hgt; exact hg_nz (by dsimp only [g]; rw [hΘ_ge p.1 (by linarith), mul_zero])
      have hs_lt : s_cone p < 1 := by
        by_contra hge; exact hχ_nz (by dsimp only [χ]; rw [hα1 _ (not_lt.mp hge), sub_self])
      have hL_le : L * (2 * T - p.1) ≤ 2 * L * T := by nlinarith
      have h_abs : |p.2| ≤ R_big := by
        have h1 := (hr_bounds p.2).1
        dsimp only [s_cone, R_big] at hs_lt ⊢; linarith
      exact ⟨⟨ht1, ht2⟩, abs_le.mp h_abs⟩) (isClosed_Icc.prod isClosed_Icc)
  have hφ_test : IsNonnegSmoothCompactTestOn D φ :=
    ⟨⟨(hg_cd.comp contDiff_fst).mul
        (hχ_cd.comp ((hr_cd.comp contDiff_snd).sub
          (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_fst))))),
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        ((subset_tsupport φ).trans hts_φ),
      fun p hp ↦ ⟨lt_of_lt_of_le hτ (hts_φ hp).1.1, trivial⟩⟩,
      fun p ↦ mul_nonneg (hg_nn p.1) (hχ_01 _).1⟩
  have hdoub := kruzkov_doubling_pos_ineq_1d hf hu hv hB hub hvb hφ_test
  have hdt_φ : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 =
      deriv g p.1 * χ (s_cone p) + g p.1 * (-deriv α (s_cone p) * L) := fun p ↦ by
    have h1 : HasDerivAt g (deriv g p.1) p.1 := (hg1_cd.differentiable one_ne_zero p.1).hasDerivAt
    have hs_d : HasDerivAt (fun s ↦ s_cone (s, p.2)) L p.1 := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * T - s) (-1) p.1 :=
        (hasDerivAt_id p.1).const_sub (2 * T)
      exact (((ha.const_mul L).const_add (R + 1)).const_sub (r p.2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ χ (s_cone (s, p.2))) (-deriv α (s_cone p) * L) p.1 := by
      have hc := (hχ1_cd.differentiable one_ne_zero (s_cone p)).hasDerivAt.comp p.1 hs_d
      rwa [hdχ] at hc
    exact (h1.mul h2).deriv
  have hdx_φ : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 =
      g p.1 * (-deriv α (s_cone p) * deriv r p.2) := fun p ↦ by
    have hs_d : HasDerivAt (fun y ↦ s_cone (p.1, y)) (deriv r p.2) p.2 := by
      simpa only [s_cone, ← (hdr p.2).deriv] using ((hdr p.2).sub_const _)
    have h2 : HasDerivAt (fun y ↦ χ (s_cone (p.1, y)))
        (-deriv α (s_cone p) * deriv r p.2) p.2 := by
      have hc := (hχ1_cd.differentiable one_ne_zero (s_cone p)).hasDerivAt.comp p.2 hs_d
      rwa [hdχ] at hc
    exact (h2.const_mul (g p.1)).deriv
  let S_hi : Set (ℝ × ℝ) := Set.Ioo (2 * τ) T ×ˢ Set.Icc (-R) R
  let S_lo : Set (ℝ × ℝ) := Set.Ioo τ (2 * τ) ×ˢ Set.Icc (-R_big) R_big
  let RHS_fn : ℝ × ℝ → ℝ := fun p ↦
    (2 * T * C_α) * (τ⁻¹ * Set.indicator S_lo (fun q ↦ max (u q - v q) 0) p) -
      Set.indicator S_hi (fun q ↦ max (u q - v q) 0) p
  have h_pt_ae : (fun p : ℝ × ℝ ↦ max (u p - v p) 0 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        (f (max (u p) (v p)) - f (v p)) * deriv (fun y ↦ φ (p.1, y)) p.2) ≤ᵐ[volume.restrict D]
      RHS_fn := by
    filter_upwards [hub, hvb, ae_restrict_mem hD_meas] with p hp hq hpD
    rw [hdt_φ p, hdx_φ p]
    have h_cone_nonpos :
        max (u p - v p) 0 * (g p.1 * (-deriv α (s_cone p) * L)) +
          (f (max (u p) (v p)) - f (v p)) * (g p.1 * (-deriv α (s_cone p) * deriv r p.2)) ≤ 0 := by
      have hrew : max (u p - v p) 0 * (g p.1 * (-deriv α (s_cone p) * L)) +
          (f (max (u p) (v p)) - f (v p)) * (g p.1 * (-deriv α (s_cone p) * deriv r p.2)) =
          -(g p.1 * deriv α (s_cone p)) *
            (L * max (u p - v p) 0 + (f (max (u p) (v p)) - f (v p)) * deriv r p.2) := by ring
      rw [hrew]
      have h1 : 0 ≤ g p.1 * deriv α (s_cone p) := mul_nonneg (hg_nn p.1) (hα_d_nn _)
      have h2 : 0 ≤ L * max (u p - v p) 0 + (f (max (u p) (v p)) - f (v p)) * deriv r p.2 := by
        have hfl := hL (u p) (v p) hp hq
        have habs : |(f (max (u p) (v p)) - f (v p)) * deriv r p.2| ≤ L * max (u p - v p) 0 := by
          rw [abs_mul]
          exact (mul_le_mul hfl (hdr_abs p.2) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        linarith [(abs_le.mp habs).1]
      nlinarith
    have h_time_le : max (u p - v p) 0 * (deriv g p.1 * χ (s_cone p)) ≤ RHS_fn p := by
      have hmax_nn : 0 ≤ max (u p - v p) 0 := le_max_right _ _
      by_cases hp_hi : p ∈ S_hi
      · have hs_le0 : s_cone p ≤ 0 := by
          have hr_le : r p.2 ≤ R + 1 := by
            have := (hr_bounds p.2).2; have hab : |p.2| ≤ R := abs_le.mpr hp_hi.2; linarith
          have hL_nn' : 0 ≤ L * (2 * T - p.1) := mul_nonneg hL_nn (by linarith [hp_hi.1.2])
          dsimp only [s_cone]; linarith
        have hχ1 : χ (s_cone p) = 1 := by dsimp only [χ]; rw [hα0 _ hs_le0, sub_zero]
        have hα_t : α ((p.1 - τ) / τ) = 1 :=
          hα1 _ ((one_le_div hτ).mpr (by linarith [hp_hi.1.1]))
        have hαd_t : deriv α ((p.1 - τ) / τ) = 0 := eq_zero_of_notMem_tsupport fun hm ↦ by
          have hoo := hα_ts hm
          rw [Set.mem_Ioo, div_lt_iff₀ hτ] at hoo
          linarith [hp_hi.1.1]
        have hw_t : w p.1 = 1 := hw_one p.1 hp_hi.1.2.le
        have hdg_t : deriv g p.1 = -1 := by rw [hdg, hαd_t, mul_zero, zero_mul, hα_t, hw_t]; ring
        have hp_not_lo : p ∉ S_lo := fun hm ↦ by linarith [hp_hi.1.1, hm.1.2]
        dsimp only [RHS_fn]
        rw [hχ1, hdg_t, Set.indicator_of_mem hp_hi, Set.indicator_of_notMem hp_not_lo]
        linarith
      · have h_not_hi : Set.indicator S_hi (fun q ↦ max (u q - v q) 0) p = 0 :=
          Set.indicator_of_notMem hp_hi (fun q ↦ max (u q - v q) 0)
        by_cases hp_lo : p ∈ S_lo
        · dsimp only [RHS_fn]
          rw [h_not_hi, sub_zero, Set.indicator_of_mem hp_lo]
          have hdg_le : deriv g p.1 ≤ 2 * T * C_α * τ⁻¹ := by
            rw [hdg]
            have h1 : (τ⁻¹ * deriv α ((p.1 - τ) / τ)) * Θ p.1 ≤ 2 * T * C_α * τ⁻¹ := by
              have ha := mul_le_mul_of_nonneg_left (hα_d_le ((p.1 - τ) / τ))
                (inv_nonneg.mpr hτ.le)
              have hb := mul_le_mul ha (hΘ_le p.1 (by linarith [hp_lo.1.1, hτ]))
                (hΘ_nn p.1) (by positivity)
              exact hb.trans_eq (by ring)
            have h2 : α ((p.1 - τ) / τ) * (-w p.1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hα_01 _).1 (neg_nonpos.mpr (hw_01 _).1)
            linarith
          have hχ_le : deriv g p.1 * χ (s_cone p) ≤ 2 * T * C_α * τ⁻¹ :=
            (mul_le_mul_of_nonneg_right hdg_le (hχ_01 _).1).trans
              ((mul_le_mul_of_nonneg_left (hχ_01 _).2 (by positivity)).trans_eq (mul_one _))
          exact (mul_le_mul_of_nonneg_left hχ_le hmax_nn).trans_eq (by ring)
        · dsimp only [RHS_fn]
          rw [h_not_hi, sub_zero, Set.indicator_of_notMem hp_lo, mul_zero, mul_zero]
          have hprod_np : deriv g p.1 * χ (s_cone p) ≤ 0 := by
            by_cases ht_lo : p.1 ∈ Set.Ioo τ (2 * τ)
            · have hx_out : p.2 ∉ Set.Icc (-R_big) R_big := fun hx ↦ hp_lo ⟨ht_lo, hx⟩
              have hs_ge1 : 1 ≤ s_cone p := by
                have h1 : R_big < |p.2| := not_le.mp fun hle ↦ hx_out (abs_le.mp hle)
                have h2 := (hr_bounds p.2).1
                have h3 : L * (2 * T - p.1) ≤ 2 * L * T := by
                  have htp : 0 < p.1 := hpD.1; nlinarith
                dsimp only [s_cone, R_big] at h1 ⊢; linarith
              have hχ0 : χ (s_cone p) = 0 := by dsimp only [χ]; rw [hα1 _ hs_ge1, sub_self]
              rw [hχ0, mul_zero]
            · have hαd0 : deriv α ((p.1 - τ) / τ) = 0 :=
                eq_zero_of_notMem_tsupport fun hm ↦ ht_lo (by
                  have hoo := hα_ts hm
                  rw [Set.mem_Ioo, lt_div_iff₀ hτ, div_lt_iff₀ hτ] at hoo
                  exact ⟨by linarith, by linarith⟩)
              have hdg0 : deriv g p.1 ≤ 0 := by
                rw [hdg, hαd0, mul_zero, zero_mul, zero_add]
                exact mul_nonpos_of_nonneg_of_nonpos (hα_01 _).1 (neg_nonpos.mpr (hw_01 _).1)
              exact mul_nonpos_of_nonpos_of_nonneg hdg0 (hχ_01 _).1
          exact mul_nonpos_of_nonneg_of_nonpos hmax_nn hprod_np
    linarith
  have hLHS_int : IntegrableOn (fun p : ℝ × ℝ ↦ max (u p - v p) 0 * deriv (fun s ↦ φ (s, p.2)) p.1 +
      (f (max (u p) (v p)) - f (v p)) * deriv (fun y ↦ φ (p.1, y)) p.2) D volume := by
    have hφ1 : ContDiff ℝ 1 φ := hφ_test.isSmoothCompactTestOn.contDiff.of_le (by simp)
    have hcs := hφ_test.isSmoothCompactTestOn.hasCompactSupport
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    have hu_m := hu.locallyIntegrableOn.aestronglyMeasurable
    have hv_m := hv.locallyIntegrableOn.aestronglyMeasurable
    have hmax_b : ∀ᵐ p ∂volume.restrict D, |max (u p - v p) 0| ≤ 2 * B := by
      filter_upwards [hub, hvb] with p hp hq
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]) (by linarith)
    have hflux_b : ∀ᵐ p ∂volume.restrict D, |f (max (u p) (v p)) - f (v p)| ≤ 2 * max Mf 0 := by
      filter_upwards [hub, hvb] with p hp hq
      have hmax : |max (u p) (v p)| ≤ B := by
        rw [abs_le] at hp hq ⊢; exact ⟨le_max_of_le_left hp.1, max_le hp.2 hq.2⟩
      have h1 : |f (max (u p) (v p))| ≤ max Mf 0 := by
        have hm := hMf _ (abs_le.mp hmax)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left _ _)
      have h2 : |f (v p)| ≤ max Mf 0 := by
        have hm := hMf _ (abs_le.mp hq)
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left _ _)
      exact (abs_sub _ _).trans (by linarith)
    exact (integrable_mul_of_ae_abs_le ((hu_m.sub hv_m).sup aestronglyMeasurable_const)
      hmax_b (integrable_deriv_fst_1d hφ1 hcs).integrableOn).add
      (integrable_mul_of_ae_abs_le
        ((hf.continuous.comp_aestronglyMeasurable (hu_m.sup hv_m)).sub
          (hf.continuous.comp_aestronglyMeasurable hv_m))
        hflux_b (integrable_deriv_snd_1d hφ1 hcs).integrableOn)
  have hi_Slo : IntegrableOn (Set.indicator S_lo (fun q ↦ max (u q - v q) 0)) D volume :=
    ((integrableOn_max_sub_rect hB hu.locallyIntegrableOn hv.locallyIntegrableOn hub hvb
      hτ.le).integrable_indicator (measurableSet_Ioo.prod measurableSet_Icc)).integrableOn
  have hi_Shi : IntegrableOn (Set.indicator S_hi (fun q ↦ max (u q - v q) 0)) D volume :=
    ((integrableOn_max_sub_rect hB hu.locallyIntegrableOn hv.locallyIntegrableOn hub hvb
      (by positivity)).integrable_indicator (measurableSet_Ioo.prod measurableSet_Icc)).integrableOn
  have hRHS_int : IntegrableOn RHS_fn D volume :=
    ((hi_Slo.const_mul τ⁻¹).const_mul (2 * T * C_α)).sub hi_Shi
  have hineq := hdoub.trans (integral_mono_ae hLHS_int hRHS_int h_pt_ae)
  have hSlo_eq : ∫ p in D, Set.indicator S_lo (fun q ↦ max (u q - v q) 0) p =
      ∫ p in S_lo, max (u p - v p) 0 := by
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
      Set.inter_eq_right.mpr (show S_lo ⊆ D from fun _ hp ↦
        ⟨lt_trans hτ hp.1.1, trivial⟩)]
  have hShi_eq : ∫ p in D, Set.indicator S_hi (fun q ↦ max (u q - v q) 0) p =
      ∫ p in S_hi, max (u p - v p) 0 := by
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
      Set.inter_eq_right.mpr (show S_hi ⊆ D from fun _ hp ↦
        ⟨lt_trans (by positivity) hp.1.1, trivial⟩)]
  dsimp only [RHS_fn] at hineq
  rw [integral_sub ((hi_Slo.const_mul τ⁻¹).const_mul (2 * T * C_α)) hi_Shi,
    integral_const_mul, integral_const_mul, hSlo_eq, hShi_eq] at hineq
  linarith

/-- **Global 2D-a.e. Uniqueness of Entropy-Admissible Weak Solutions**: for any $C^1$ flux `f`
and $L^\infty(\mathbb{R})$ initial datum `ρ₀`, any two boundary-inclusive entropy-admissible weak
solutions `ρ₁, ρ₂` (`IsEntropyAdmissibleWeakSolution1D f ρ₀ ρᵢ`) agree almost everywhere on
`(0, +∞) × ℝ` (without assuming a priori time-slice continuity). -/
theorem isEntropyAdmissibleWeakSolution1D_unique_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {ρ₀ : ℝ → ℝ} (hρ₀ : MemLp ρ₀ ∞ volume) {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ₁)
    (h₂ : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ₂) :
    Function.uncurry ρ₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] Function.uncurry ρ₂ := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  let B : ℝ := max (eLpNorm (Function.uncurry ρ₁) ∞ (volume.restrict D)).toReal
    (eLpNorm (Function.uncurry ρ₂) ∞ (volume.restrict D)).toReal
  have hB : 0 ≤ B := le_max_of_le_left ENNReal.toReal_nonneg
  have hρ₁_b : ∀ᵐ p ∂volume.restrict D, |Function.uncurry ρ₁ p| ≤ B :=
    (ae_abs_le_of_memLp_top h₁.memLp_top).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hρ₂_b : ∀ᵐ p ∂volume.restrict D, |Function.uncurry ρ₂ p| ≤ B :=
    (ae_abs_le_of_memLp_top h₂.memLp_top).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  let L : ℝ := sSup ((fun s : ℝ ↦ |deriv f s|) '' Set.Icc (-B) B)
  have hL_nn : 0 ≤ L := by
    have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      (hf.continuous_deriv le_rfl).abs.continuousOn
    exact (abs_nonneg (deriv f 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hB⟩, rfl⟩)
  have hL : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B → |f (max a b) - f b| ≤ L * max (a - b) 0 := by
    intro a b ha hb
    have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      (hf.continuous_deriv le_rfl).abs.continuousOn
    have hM : ∀ s ∈ Set.Icc (-B) B, ‖deriv f s‖ ≤ L := fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact le_csSup hbdd ⟨s, hs, rfl⟩
    have hmax : |max a b| ≤ B := by
      rw [abs_le] at ha hb ⊢; exact ⟨le_max_of_le_left ha.1, max_le ha.2 hb.2⟩
    have hsub : |max a b - b| = max (a - b) 0 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right a b))]
      rcases le_total a b with h | h
      · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    rw [← hsub]
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ hf.differentiable one_ne_zero s) hM (convex_Icc (-B) B)
      (abs_le.mp hb) (abs_le.mp hmax)
  have h_half_zero : ∀ (R T : ℝ) (hR : 0 < R) (hT : 0 < T)
      {ρa ρb : ℝ → ℝ → ℝ} (ha : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρa)
      (hb : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρb)
      (ha_b : ∀ᵐ p ∂volume.restrict D, |Function.uncurry ρa p| ≤ B)
      (hb_b : ∀ᵐ p ∂volume.restrict D, |Function.uncurry ρb p| ≤ B),
      ∫ p in Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (-R) R, max (ρa p.1 p.2 - ρb p.1 p.2) 0 = 0 := by
    intro R T hR hT ρa ρb ha hb ha_b hb_b
    let R_big : ℝ := R + 2 * L * T + 2
    have hR_big_pos : 0 < R_big := by positivity
    have htr_a := tendsto_average_l1_initial_trace hf hρ₀ ha hR_big_pos
    have htr_b := tendsto_average_l1_initial_trace hf hρ₀ hb hR_big_pos
    obtain ⟨C_α, _, hdecay⟩ := doubling_cone_decay_step hf hB hL hL_nn
      ha.satisfiesKruzkovEntropy1DOn hb.satisfiesKruzkovEntropy1DOn ha_b hb_b hT
    let τ_seq : ℕ → ℝ := fun m ↦ T / (4 * ((m : ℝ) + 1))
    have hτ_pos : ∀ m, 0 < τ_seq m := fun m ↦ by dsimp only [τ_seq]; positivity
    have hτ_lt : ∀ m, 2 * τ_seq m < T := fun m ↦ by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp only [τ_seq]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1))]
      nlinarith
    have hτ_lim : Tendsto (fun m ↦ 2 * τ_seq m) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ show 0 < 2 * τ_seq m by dsimp only [τ_seq]; positivity)
      have heq : (fun m : ℕ ↦ 2 * τ_seq m) = fun m : ℕ ↦ (T / 2) * ((m : ℝ) + 1)⁻¹ :=
        funext fun m ↦ by dsimp only [τ_seq]; field_simp; ring
      rw [heq]
      have hlim : Tendsto (fun m : ℕ ↦ (T / 2) * ((m : ℝ) + 1)⁻¹) atTop (𝓝 ((T / 2) * 0)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
          (T / 2)
      simpa only [mul_zero] using hlim
    have h_step_m : ∀ m : ℕ,
        ∫ p in Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R, max (ρa p.1 p.2 - ρb p.1 p.2) 0 ≤
          (2 * T * C_α) * (2 * ((2 * τ_seq m)⁻¹ *
            ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρa t x - ρ₀ x|) +
            2 * ((2 * τ_seq m)⁻¹ *
            ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρb t x - ρ₀ x|)) := by
      intro m
      refine (hdecay (hτ_pos m) (hτ_lt m)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      let S_lo := Set.Ioo (τ_seq m) (2 * τ_seq m) ×ˢ Set.Icc (-R_big) R_big
      let S_02 := Set.Ioo (0 : ℝ) (2 * τ_seq m) ×ˢ Set.Icc (-R_big) R_big
      have hS_sub : S_lo ⊆ S_02 := fun p hp ↦ ⟨⟨lt_trans (hτ_pos m) hp.1.1, hp.1.2⟩, hp.2⟩
      have hS02_sub : S_02 ⊆ D := fun p hp ↦ ⟨hp.1.1, trivial⟩
      have hS02_fin : volume S_02 ≠ (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 2 * τ_seq m)).ne
          measure_Icc_lt_top.ne
      have hi_ab : IntegrableOn (fun p : ℝ × ℝ ↦ max (ρa p.1 p.2 - ρb p.1 p.2) 0) S_02 volume :=
        integrableOn_max_sub_rect hB ha.locallyIntegrableOn hb.locallyIntegrableOn ha_b hb_b le_rfl
      have h_mono : ∫ p in S_lo, max (ρa p.1 p.2 - ρb p.1 p.2) 0 ≤
          ∫ p in S_02, max (ρa p.1 p.2 - ρb p.1 p.2) 0 :=
        setIntegral_mono_set hi_ab (Eventually.of_forall fun _ ↦ le_max_right _ _)
          (Eventually.of_forall hS_sub)
      have h_tri_int : ∫ p in S_02, max (ρa p.1 p.2 - ρb p.1 p.2) 0 ≤
          (∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρa t x - ρ₀ x|) +
            ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρb t x - ρ₀ x| := by
        have hρ₀_b : ∀ᵐ x ∂volume, |ρ₀ x| ≤ (eLpNorm ρ₀ ∞ volume).toReal :=
          ae_abs_le_of_memLp_top hρ₀
        have hprod_S02 : volume.restrict S_02 =
            (volume.restrict (Set.Ioo (0 : ℝ) (2 * τ_seq m))).prod
              (volume.restrict (Set.Icc (-R_big) R_big)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hi_02 : ∀ {ρc : ℝ → ℝ → ℝ}, IsEntropyAdmissibleWeakSolution1D f ρ₀ ρc →
            (∀ᵐ p ∂volume.restrict D, |Function.uncurry ρc p| ≤ B) →
            IntegrableOn (fun p : ℝ × ℝ ↦ |ρc p.1 p.2 - ρ₀ p.2|) S_02 volume := fun hc hc_b ↦ by
          have hqmp : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (volume.restrict S_02) volume :=
            Measure.quasiMeasurePreserving_snd.mono_left (by
              rw [hprod_S02]
              exact (Measure.prod_mono Measure.restrict_le_self
                Measure.restrict_le_self).absolutelyContinuous)
          refine Integrable.mono'
            (integrableOn_const (C := B + (eLpNorm ρ₀ ∞ volume).toReal) hS02_fin)
            (continuous_abs.comp_aestronglyMeasurable
              ((hc.locallyIntegrableOn.aestronglyMeasurable.mono_set hS02_sub).sub
                (hρ₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp))) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hS02_sub hc_b,
            hqmp.ae hρ₀_b] with p hp hq
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (add_le_add hp hq)
        have hia := hi_02 ha ha_b
        have hib := hi_02 hb hb_b
        have hle_pt : (fun p : ℝ × ℝ ↦ max (ρa p.1 p.2 - ρb p.1 p.2) 0) ≤
            fun p : ℝ × ℝ ↦ |ρa p.1 p.2 - ρ₀ p.2| + |ρb p.1 p.2 - ρ₀ p.2| := fun p ↦ by
          have htri : ρa p.1 p.2 - ρb p.1 p.2 ≤
              |ρa p.1 p.2 - ρ₀ p.2| + |ρb p.1 p.2 - ρ₀ p.2| := by
            linarith [le_abs_self (ρa p.1 p.2 - ρ₀ p.2), neg_le_abs (ρb p.1 p.2 - ρ₀ p.2)]
          exact max_le htri (by positivity)
        have h_sum_int := (integral_mono hi_ab (hia.add hib) hle_pt).trans_eq (integral_add hia hib)
        have hfub_a : ∫ p in S_02, |ρa p.1 p.2 - ρ₀ p.2| =
            ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρa t x - ρ₀ x| := by
          rw [hprod_S02, integral_prod _ (hprod_S02 ▸ hia)]
        have hfub_b : ∫ p in S_02, |ρb p.1 p.2 - ρ₀ p.2| =
            ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρb t x - ρ₀ x| := by
          rw [hprod_S02, integral_prod _ (hprod_S02 ▸ hib)]
        rw [hfub_a, hfub_b] at h_sum_int
        exact h_sum_int
      have h1 := mul_le_mul_of_nonneg_left (h_mono.trans h_tri_int) (inv_nonneg.mpr (hτ_pos m).le)
      refine h1.trans_eq ?_
      have hne : τ_seq m ≠ 0 := (hτ_pos m).ne'
      field_simp [hne]
    have h_lhs_lim : Tendsto (fun m : ℕ ↦
        ∫ p in Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R, max (ρa p.1 p.2 - ρb p.1 p.2) 0)
        atTop (𝓝 (∫ p in Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (-R) R,
          max (ρa p.1 p.2 - ρb p.1 p.2) 0)) := by
      let S_all := Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (-R) R
      have hi_all : IntegrableOn (fun p : ℝ × ℝ ↦ max (ρa p.1 p.2 - ρb p.1 p.2) 0) S_all volume :=
        integrableOn_max_sub_rect hB ha.locallyIntegrableOn hb.locallyIntegrableOn ha_b hb_b le_rfl
      have heq_m : ∀ m : ℕ,
          ∫ p in Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R, max (ρa p.1 p.2 - ρb p.1 p.2) 0 =
            ∫ p in S_all, Set.indicator (Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R)
              (fun q ↦ max (ρa q.1 q.2 - ρb q.1 q.2) 0) p := fun m ↦ by
        have hsub : Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R ⊆ S_all := fun p hp ↦
          ⟨⟨lt_trans (by positivity) hp.1.1, hp.1.2⟩, hp.2⟩
        rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Icc),
          Set.inter_eq_right.mpr hsub]
      simp_rw [heq_m]
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ max (ρa p.1 p.2 - ρb p.1 p.2) 0)
        (fun m ↦ hi_all.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Icc))
        hi_all (fun m ↦ Eventually.of_forall fun p ↦ ?_) ?_
      · by_cases hp : p ∈ Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (le_max_right _ _)]
        · rw [Set.indicator_of_notMem hp, norm_zero]; exact le_max_right _ _
      · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
        have hp1 : 0 < p.1 := hp.1.1
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
          (tendsto_nhdsWithin_iff.mp hτ_lim).1 (p.1 / 2) (half_pos hp1)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
        have hlt := hM m hm
        rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [τ_seq]; positivity)] at hlt
        have hmem : p ∈ Set.Ioo (2 * τ_seq m) T ×ˢ Set.Icc (-R) R := ⟨⟨by linarith, hp.1.2⟩, hp.2⟩
        dsimp only; rw [Set.indicator_of_mem hmem]
    have h_rhs_lim : Tendsto (fun m : ℕ ↦ (2 * T * C_α) * (2 * ((2 * τ_seq m)⁻¹ *
        ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρa t x - ρ₀ x|) +
        2 * ((2 * τ_seq m)⁻¹ *
        ∫ t in Set.Ioo 0 (2 * τ_seq m), ∫ x in Set.Icc (-R_big) R_big, |ρb t x - ρ₀ x|)))
        atTop (𝓝 0) := by
      have h1 := (htr_a.comp hτ_lim).const_mul 2
      have h2 := (htr_b.comp hτ_lim).const_mul 2
      have h12 := (h1.add h2).const_mul (2 * T * C_α)
      simpa only [Function.comp_def, mul_zero, add_zero] using h12
    have h_le_zero : ∫ p in Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (-R) R,
        max (ρa p.1 p.2 - ρb p.1 p.2) 0 ≤ 0 :=
      le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim (Eventually.of_forall h_step_m)
    exact le_antisymm h_le_zero (integral_nonneg fun _ ↦ le_max_right _ _)
  have hS_full : ∀ (R T : ℝ) (hR : 0 < R) (hT : 0 < T),
      ∀ᵐ p ∂volume.restrict (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (-R) R), ρ₁ p.1 p.2 = ρ₂ p.1 p.2 := by
    intro R T hR hT
    have h12 := h_half_zero R T hR hT h₁ h₂ hρ₁_b hρ₂_b
    have h21 := h_half_zero R T hR hT h₂ h₁ hρ₂_b hρ₁_b
    have hae12 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ le_max_right _ _)
      (integrableOn_max_sub_rect hB h₁.locallyIntegrableOn h₂.locallyIntegrableOn
        hρ₁_b hρ₂_b le_rfl)).mp h12
    have hae21 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ le_max_right _ _)
      (integrableOn_max_sub_rect hB h₂.locallyIntegrableOn h₁.locallyIntegrableOn
        hρ₂_b hρ₁_b le_rfl)).mp h21
    filter_upwards [hae12, hae21] with p hp12 hp21
    have hle12 : ρ₁ p.1 p.2 ≤ ρ₂ p.1 p.2 := sub_nonpos.mp (max_eq_right_iff.mp hp12)
    have hle21 : ρ₂ p.1 p.2 ≤ ρ₁ p.1 p.2 := sub_nonpos.mp (max_eq_right_iff.mp hp21)
    exact le_antisymm hle12 hle21
  rw [EventuallyEq, ae_iff]
  have hcover : {p : ℝ × ℝ | ¬ Function.uncurry ρ₁ p = Function.uncurry ρ₂ p} ∩ D ⊆
      ⋃ n : ℕ, ({p : ℝ × ℝ | ¬ ρ₁ p.1 p.2 = ρ₂ p.1 p.2} ∩
        (Set.Ioo (0 : ℝ) ((n : ℝ) + 1) ×ˢ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))) := by
    intro p ⟨hp_ne, hpD⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max p.1 |p.2|)
    refine Set.mem_iUnion.mpr ⟨N, hp_ne, ⟨hpD.1, ?_⟩, abs_le.mp ?_⟩
    · exact (le_max_left _ _).trans_lt (hN.trans (by linarith))
    · exact ((le_max_right _ _).trans_lt (hN.trans (by linarith))).le
  rw [Measure.restrict_apply' hD_meas]
  refine measure_mono_null hcover (measure_iUnion_null fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hres := ae_iff.mp (hS_full ((n : ℝ) + 1) ((n : ℝ) + 1) hn_pos hn_pos)
  rwa [Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Icc)] at hres

end Uniqueness

/-! ### Section 2: Traffic Existence & Uniqueness Specialization -/

section TrafficExistenceAndUniqueness

/-- **Traffic Existence and Uniqueness Theorem**: for any admissible traffic velocity `v`
(`IsAdmissibleTrafficVelocity ρJam δStar v`) and measurable initial density `ρ₀` taking values in
`[0, ρJam]` almost everywhere on `ℝ`, there exists a global profile `u : ℝ → ℝ → ℝ` such that:
1. `u` is a global 1D Kružkov entropy solution for the extended flux
   `trafficFlux (extTrafficVelocity ρJam v)`,
2. `u t x ∈ [0, ρJam]` almost everywhere at every time `t ≥ 0` and on `(0, +∞) × ℝ`,
3. `u` is a boundary-inclusive entropy-admissible weak solution for the physical flux
   `trafficFlux v` with initial datum `ρ₀`, and
4. every boundary-inclusive entropy-admissible weak solution `ρ` for `trafficFlux v` with initial
   datum `ρ₀` taking values in `[0, ρJam]` almost everywhere on `(0, +∞) × ℝ` agrees with `u`
   almost everywhere on `(0, +∞) × ℝ`. -/
theorem exists_unique_traffic_entropy_solution {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ₀ : ℝ → ℝ}
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume) (hρ₀ : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam) :
    ∃ u : ℝ → ℝ → ℝ,
      IsKruzkovEntropySolution1D (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ u ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume, u t x ∈ Set.Icc 0 ρJam) ∧
      (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), u p.1 p.2 ∈ Set.Icc 0 ρJam) ∧
      IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ u ∧
      ∀ ρ : ℝ → ℝ → ℝ,
        (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc 0 ρJam) →
        IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ →
        Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
          Function.uncurry u := by
  have hF_cd : ContDiff ℝ 1 (trafficFlux (extTrafficVelocity ρJam v)) :=
    contDiff_trafficFlux_of_contDiff (contDiff_extTrafficVelocity hv)
  have hF_vec : ContDiff ℝ 1 (euclid1Equiv ∘ trafficFlux (extTrafficVelocity ρJam v)) :=
    euclid1Equiv.contDiff.comp hF_cd
  have hρ₀_mem : MemLp ρ₀ ∞ volume :=
    memLp_top_of_bound hρ₀_meas ρJam (hρ₀.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hρ₀'_mem : MemLp (ρ₀ ∘ euclid1Equiv.symm) ∞ volume :=
    hρ₀_mem.comp_measurePreserving euclid1Equiv.symm.measurePreserving
  obtain ⟨U, hU⟩ := kruzkov_exists_entropySolution_proof (d := 1) le_rfl hF_vec hρ₀'_mem
  let u : ℝ → ℝ → ℝ := fun t x ↦ U t (euclid1Equiv x)
  have hu_kruz : IsKruzkovEntropySolution1D (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ u :=
    isKruzkovEntropySolution1D_iff_euclid1.mpr (by
      simpa only [u, euclid1Equiv.apply_symm_apply] using hU)
  have hu_slice_mem : ∀ t ≥ 0, ∀ᵐ x ∂volume, u t x ∈ Set.Icc 0 ρJam := fun t ht ↦ by
    have h0_le : (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ≤ᵐ[volume] (ρ₀ ∘ euclid1Equiv.symm) :=
      euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae (hρ₀.mono fun _ hx ↦ hx.1)
    have h_le_J : (ρ₀ ∘ euclid1Equiv.symm) ≤ᵐ[volume] fun _ ↦ ρJam :=
      euclid1Equiv.symm.measurePreserving.quasiMeasurePreserving.ae (hρ₀.mono fun _ hx ↦ hx.2)
    have h_lo := kruzkov_comparison_ae_le le_rfl hF_vec (memLp_top_const 0) hρ₀'_mem
      (isKruzkovEntropySolution_const _ 0) hU h0_le ht
    have h_hi := kruzkov_comparison_ae_le le_rfl hF_vec hρ₀'_mem (memLp_top_const ρJam)
      hU (isKruzkovEntropySolution_const _ ρJam) h_le_J ht
    have h1 := euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae h_lo
    have h2 := euclid1Equiv.measurePreserving.quasiMeasurePreserving.ae h_hi
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hu_prod_mem : ∀ᵐ p ∂volume.restrict D, u p.1 p.2 ∈ Set.Icc 0 ρJam := by
    have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict D =
        (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    let g := hu_kruz.memLp_top.aestronglyMeasurable.aemeasurable.mk (Function.uncurry u)
    have hfg : Function.uncurry u =ᵐ[(volume.restrict (Set.Ioi 0)).prod volume] g :=
      hprod_eq ▸ hu_kruz.memLp_top.aestronglyMeasurable.aemeasurable.ae_eq_mk
    have hg_prod : ∀ᵐ p ∂(volume.restrict (Set.Ioi 0)).prod volume, g p ∈ Set.Icc 0 ρJam := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage
        hu_kruz.memLp_top.aestronglyMeasurable.aemeasurable.measurable_mk)]
      filter_upwards [Measure.ae_ae_of_ae_prod hfg, ae_restrict_mem measurableSet_Ioi]
        with t hteq ht
      filter_upwards [hteq, hu_slice_mem t ht.le] with x hxeq hxp
      have hxp' : Function.uncurry u (t, x) ∈ Set.Icc 0 ρJam := hxp
      rwa [hxeq] at hxp'
    rw [hprod_eq]
    filter_upwards [hfg, hg_prod] with p hp hgp
    have hgp' : g p ∈ Set.Icc 0 ρJam := hgp
    rwa [← hp] at hgp'
  have hflux_eq : ∀ s ∈ Set.Icc 0 ρJam,
      trafficFlux (extTrafficVelocity ρJam v) s = trafficFlux v s := fun s hs ↦ by
    rw [trafficFlux_apply, trafficFlux_apply, extTrafficVelocity_eq_on_Icc hs]
  have hu_ext_adm : IsEntropyAdmissibleWeakSolution1D
      (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ u :=
    IsKruzkovEntropySolution1D.isEntropyAdmissibleWeakSolution1D hF_cd hρ₀_mem hu_kruz
  have hu_adm : IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ u :=
    (isEntropyAdmissibleWeakSolution1D_congr_on_Icc hflux_eq hu_prod_mem).mp hu_ext_adm
  refine ⟨u, hu_kruz, hu_slice_mem, hu_prod_mem, hu_adm, fun ρ hρ_mem hρ_adm ↦ ?_⟩
  have hρ_ext_adm : IsEntropyAdmissibleWeakSolution1D
      (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ ρ :=
    (isEntropyAdmissibleWeakSolution1D_congr_on_Icc (fun s hs ↦ (hflux_eq s hs).symm)
      hρ_mem).mp hρ_adm
  exact isEntropyAdmissibleWeakSolution1D_unique_ae hF_cd hρ₀_mem hρ_ext_adm hu_ext_adm

/-- **Space-Time a.e. Uniqueness of Traffic Entropy-Admissible Weak Solutions**: for any
admissible traffic velocity `v`, any two boundary-inclusive entropy-admissible weak solutions
`ρ₁, ρ₂` for `trafficFlux v` with $L^\infty$ initial datum `ρ₀` taking values in `[0, ρJam]`
almost everywhere on `(0, +∞) × ℝ` agree almost everywhere on `(0, +∞) × ℝ`. -/
theorem traffic_entropy_solution_unique_ae {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ₀ : ℝ → ℝ} (hρ₀ : MemLp ρ₀ ∞ volume)
    {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hρ₁_mem : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ₁ p.1 p.2 ∈ Set.Icc 0 ρJam)
    (hρ₂_mem : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ₂ p.1 p.2 ∈ Set.Icc 0 ρJam)
    (h₁ : IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ₁)
    (h₂ : IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ₂) :
    Function.uncurry ρ₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] Function.uncurry ρ₂ := by
  have hF_cd : ContDiff ℝ 1 (trafficFlux (extTrafficVelocity ρJam v)) :=
    contDiff_trafficFlux_of_contDiff (contDiff_extTrafficVelocity hv)
  have hflux_eq : ∀ s ∈ Set.Icc 0 ρJam,
      trafficFlux v s = trafficFlux (extTrafficVelocity ρJam v) s := fun s hs ↦ by
    rw [trafficFlux_apply, trafficFlux_apply, extTrafficVelocity_eq_on_Icc hs]
  exact isEntropyAdmissibleWeakSolution1D_unique_ae hF_cd hρ₀
    ((isEntropyAdmissibleWeakSolution1D_congr_on_Icc hflux_eq hρ₁_mem).mp h₁)
    ((isEntropyAdmissibleWeakSolution1D_congr_on_Icc hflux_eq hρ₂_mem).mp h₂)

end TrafficExistenceAndUniqueness

end Papers.arxiv_2011_05430

