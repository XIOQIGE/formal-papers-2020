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

public import Papers.arxiv_2011_05430.MollifiedBalance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Renormalization of Nonlocal Traffic Solutions

Passes to the $\delta \to 0^+$ spatial mollification limit in
`Papers.«arxiv-2011.05430».mollified_nonlocalTraffic_entropy_eq` via
`Papers.«arxiv-2011.05430».spatial_flux_conv_decomp`
and `Papers.«arxiv-2011.05430».tendsto_setIntegral_abs_friedrichsComm`, establishing the exact
renormalized
transport identity `Papers.«arxiv-2011.05430».nonlocalTraffic_renormalized_transport_eq` for
arbitrary
bounded weak solutions `Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution` (including
discontinuous $BV$ and
piecewise-constant solutions) and every $C^1$ entropy $\eta$.

## Main declarations

* `Papers.«arxiv-2011.05430».nonlocalTraffic_renormalized_transport_eq`: exact renormalized
  transport identity
  for $\eta(\rho)$ under any $C^1$ entropy $\eta$.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{1}`, `\label{2}`, `\label{id}`:
  `Papers.«arxiv-2011.05430».nonlocalTraffic_renormalized_transport_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

section RenormalizedTransport

/-- Exact renormalized transport identity for any weak nonlocal traffic solution `ρ` and any $C^1$
entropy `η`: for every $C^1$ compactly supported test function `φ` on `ℝ × ℝ`,
`∫ η(ρ₀) φ(0, ·) + ∬_{(0,+∞)×ℝ} [η(ρ) ∂_t φ + η(ρ) v(q_ε) ∂_x φ] =
  -∬_{(0,+∞)×ℝ} (η(ρ) - ρ η'(ρ)) v'(q_ε) (ε⁻¹ (q_ε - ρ)) φ`. -/
theorem nonlocalTraffic_renormalized_transport_eq {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {ρ : ℝ → ℝ → ℝ}
    (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
      -∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hvol_Ω : volume.restrict Ω = μ_t.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  obtain ⟨Rφ, hRφ⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max Rφ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hφ_out_x : ∀ t : ℝ, ∀ x ∉ Set.Icc (-R) R, φ (t, x) = 0 ∧
      deriv (fun s ↦ φ (s, x)) t = 0 ∧ deriv (fun y ↦ φ (t, y)) x = 0 := fun t x hx ↦ by
    have hnot : (t, x) ∉ tsupport φ := fun hm ↦ by
      have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
      have hx_gt : R < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
      dsimp only [R] at hx_gt; linarith [(le_max_right |t| |x|).trans hb, le_max_left Rφ 0]
    refine ⟨eq_zero_of_notMem_tsupport hnot, ?_, ?_⟩
    · rw [deriv_fst_eq_fderiv hφ (t, x), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
    · rw [deriv_snd_eq_fderiv hφ (t, x), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
  have hφ_out_t : ∀ t ≥ R, ∀ x : ℝ, φ (t, x) = 0 ∧
      deriv (fun s ↦ φ (s, x)) t = 0 ∧ deriv (fun y ↦ φ (t, y)) x = 0 := fun t ht x ↦ by
    have hnot : (t, x) ∉ tsupport φ := fun hm ↦ by
      have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
      dsimp only [R] at ht
      linarith [le_abs_self t, (le_max_left |t| |x|).trans hb, le_max_left Rφ 0]
    refine ⟨eq_zero_of_notMem_tsupport hnot, ?_, ?_⟩
    · rw [deriv_fst_eq_fderiv hφ (t, x), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
    · rw [deriv_snd_eq_fderiv hφ (t, x), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
  have hlim_0 : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) ρ₀ x) * φ (0, x))
      atTop (𝓝 (∫ x : ℝ, η (ρ₀ x) * φ (0, x))) :=
    tendsto_integral_comp_convMoll hR_pos.le hρ₀_meas hρ₀_range hη.continuous
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))
      (fun x hx ↦ (hφ_out_x 0 x hx).1)
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdη, hMdη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hv.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdv, hMdv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  let Lv : ℝ≥0 := ⟨max Mdv 0, le_max_right Mdv 0⟩
  have hLv : LipschitzOnWith Lv v (Set.Icc 0 ρJam) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ hv.differentiable one_ne_zero s)
        (fun s hs ↦ (hMdv s hs).trans (le_max_left Mdv 0)) (convex_Icc 0 ρJam) hy hx
      change |v x - v y| ≤ max Mdv 0 * |x - y|
      simpa [Real.norm_eq_abs] using hmvt
  let Lq : ℝ≥0 := ⟨2 * ρJam / ε, div_nonneg (mul_nonneg zero_le_two hρJam.le) hsol.ε_pos.le⟩
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
  obtain ⟨Mφ, hMφ⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Mdt, hMdt⟩ := hsupp.isCompact.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hsupp.isCompact.exists_bound_of_continuousOn hdx_c.continuousOn
  have hφ_bd_all : ∀ p : ℝ × ℝ, ‖φ p‖ ≤ max Mφ 0 ∧
      ‖deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤ max Mdt 0 ∧
      ‖deriv (fun y ↦ φ (p.1, y)) p.2‖ ≤ max Mdx 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact ⟨(hMφ p hp).trans (le_max_left Mφ 0),
        (hMdt p hp).trans (le_max_left Mdt 0), (hMdx p hp).trans (le_max_left Mdx 0)⟩
    · refine ⟨by simp [eq_zero_of_notMem_tsupport hp, le_max_right Mφ 0], ?_, ?_⟩
      · rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
      · rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
  have hρ_Ω_meas : AEStronglyMeasurable (Function.uncurry ρ) (volume.restrict Ω) :=
    hsol.locallyIntegrableOn.aestronglyMeasurable
  have hq_Ω_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg ε (ρ p.1) p.2) (volume.restrict Ω) :=
    aestronglyMeasurable_nonlocalTrafficAvg_uncurry ε hρ_Ω_meas
  have hρ_Ω_range : ∀ᵐ p ∂volume.restrict Ω, ρ p.1 p.2 ∈ Set.Icc 0 ρJam :=
    hsol.ae_mem_Icc_uncurry fun t ht ↦ hρ_range t ht.le
  have hq_Ω_range : ∀ᵐ p ∂volume.restrict Ω,
      nonlocalTrafficAvg ε (ρ p.1) p.2 ∈ Set.Icc 0 ρJam := by
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    exact nonlocalTrafficAvg_mem_Icc hsol.ε_pos
      (hsol.locallyIntegrable hp.1.out.le).aestronglyMeasurable (hρ_range p.1 hp.1.out.le) p.2
  have hdt_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        change deriv (fun s ↦ φ (s, p.2)) p.1 = 0
        rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
  have hdx_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
        rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
  have hi_Ω_dt : IntegrableOn
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := Mη)
      (hη.continuous.comp_aestronglyMeasurable hρ_Ω_meas)
      (hρ_Ω_range.mono fun _ hp ↦ hMη _ hp) hdt_c hdt_cs
  have hi_Ω_dx : IntegrableOn
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := max Mη 0 * max Mv 0)
      ((hη.continuous.comp_aestronglyMeasurable hρ_Ω_meas).mul
        (hv.continuous.comp_aestronglyMeasurable hq_Ω_meas))
      ((hρ_Ω_range.and hq_Ω_range).mono fun _ ⟨hpρ, hpq⟩ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hMη _ hpρ).trans (le_max_left Mη 0))
          ((hMv _ hpq).trans (le_max_left Mv 0)) (norm_nonneg _) (le_max_right Mη 0))
      hdx_c hdx_cs
  let C_src : ℝ := (max Mη 0 + ρJam * max Mdη 0) * max Mdv 0 * (ε⁻¹ * (2 * ρJam))
  have hC_src_nn : 0 ≤ C_src := by
    dsimp only [C_src]
    exact mul_nonneg (mul_nonneg (add_nonneg (le_max_right Mη 0)
      (mul_nonneg hρJam.le (le_max_right Mdη 0))) (le_max_right Mdv 0))
      (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (mul_nonneg zero_le_two hρJam.le))
  have hi_Ω_src : IntegrableOn
      (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := C_src)
      ((((hη.continuous.comp_aestronglyMeasurable hρ_Ω_meas).sub
        (hρ_Ω_meas.mul ((hη.continuous_deriv le_rfl).comp_aestronglyMeasurable hρ_Ω_meas))).mul
        ((hv.continuous_deriv le_rfl).comp_aestronglyMeasurable hq_Ω_meas)).mul
        ((hq_Ω_meas.sub hρ_Ω_meas).const_mul ε⁻¹))
      ((hρ_Ω_range.and hq_Ω_range).mono fun p ⟨hpρ, hpq⟩ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
        have hb1 : ‖η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)‖ ≤
            max Mη 0 + ρJam * max Mdη 0 :=
          (norm_sub_le _ _).trans (add_le_add ((hMη _ hpρ).trans (le_max_left Mη 0)) (by
            rw [norm_mul, Real.norm_of_nonneg hpρ.1]
            exact mul_le_mul hpρ.2 ((hMdη _ hpρ).trans (le_max_left Mdη 0))
              (norm_nonneg _) hρJam.le))
        have hb2 : ‖deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2)‖ ≤ max Mdv 0 :=
          (hMdv _ hpq).trans (le_max_left Mdv 0)
        have hb3 : ‖nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2‖ ≤ 2 * ρJam := by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hpq.1, hpρ.2], by linarith [hpq.2, hpρ.1]⟩
        exact mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _)
          (add_nonneg (le_max_right Mη 0) (mul_nonneg hρJam.le (le_max_right Mdη 0))))
          (mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr hsol.ε_pos.le))
          (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (norm_nonneg _))
          (mul_nonneg (add_nonneg (le_max_right Mη 0)
            (mul_nonneg hρJam.le (le_max_right Mdη 0))) (le_max_right Mdv 0)))
      hφ.continuous hsupp
  let F_rhs : ℕ → ℝ → ℝ := fun k t ↦
    ∫ x : ℝ, deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
      (∫ y : ℝ, ρ t y * v (nonlocalTrafficAvg ε (ρ t) y) *
        deriv (scaledMoll ((k + 1 : ℝ)⁻¹)) (x - y)) * φ (t, x)
  let G_lim : ℝ → ℝ := fun t ↦
    -(∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x) -
      ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
        deriv v (nonlocalTrafficAvg ε (ρ t) x) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)
  have hsub_qmp : QuasiMeasurePreserving (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2 - q.2))
      ((μ_t.prod volume).prod volume) (μ_t.prod volume) :=
    QuasiMeasurePreserving.prod_of_left
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).aemeasurable
      (Eventually.of_forall fun z ↦ ((MeasurePreserving.id μ_t).prod
        (measurePreserving_sub_right volume z)).quasiMeasurePreserving)
  have hρδ_joint_m : ∀ k : ℕ,
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ convMoll ((k + 1 : ℝ)⁻¹) (ρ p.1) p.2)
        (μ_t.prod volume) := fun k ↦ by
    let κ := scaledMoll ((k + 1 : ℝ)⁻¹)
    have hκ_c := (contDiff_scaledMoll ((k + 1 : ℝ)⁻¹)).continuous
    rw [show (fun p : ℝ × ℝ ↦ convMoll ((k + 1 : ℝ)⁻¹) (ρ p.1) p.2) =
        fun p ↦ ∫ z : ℝ, Function.uncurry ρ (p.1, p.2 - z) * κ z from funext fun p ↦ by
      rw [convMoll_apply]
      have hs := integral_sub_left_eq_self (fun z ↦ ρ p.1 (p.2 - z) * κ z) volume p.2
      simpa only [sub_sub_cancel, κ, scaledMoll_apply, Function.uncurry_apply_pair] using hs]
    exact (((hvol_Ω ▸ hρ_Ω_meas).comp_quasiMeasurePreserving hsub_qmp).mul
      (hκ_c.aestronglyMeasurable.comp_snd)).integral_prod_right'
  have hF_rhs_m : ∀ k : ℕ, AEStronglyMeasurable (F_rhs k) μ_t := fun k ↦ by
    let κ := scaledMoll ((k + 1 : ℝ)⁻¹)
    have hκ1 : ContDiff ℝ 1 κ := (contDiff_scaledMoll ((k + 1 : ℝ)⁻¹)).of_le (by simp)
    have hFk_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        ∫ y : ℝ, ρ p.1 y * v (nonlocalTrafficAvg ε (ρ p.1) y) * deriv κ (p.2 - y))
        (μ_t.prod volume) := by
      rw [show (fun p : ℝ × ℝ ↦
          ∫ y : ℝ, ρ p.1 y * v (nonlocalTrafficAvg ε (ρ p.1) y) * deriv κ (p.2 - y)) =
          fun p ↦ ∫ z : ℝ, (Function.uncurry ρ (p.1, p.2 - z) *
            v (nonlocalTrafficAvg ε (ρ p.1) (p.2 - z))) * deriv κ z from funext fun p ↦ by
        simpa using integral_sub_left_eq_self (fun z ↦ ρ p.1 (p.2 - z) *
          v (nonlocalTrafficAvg ε (ρ p.1) (p.2 - z)) * deriv κ z) volume p.2]
      exact (((((hvol_Ω ▸ hρ_Ω_meas).mul
        (hv.continuous.comp_aestronglyMeasurable (hvol_Ω ▸ hq_Ω_meas))).comp_quasiMeasurePreserving
        hsub_qmp)).mul
        ((hκ1.continuous_deriv le_rfl).aestronglyMeasurable.comp_snd)).integral_prod_right'
    exact ((((hη.continuous_deriv le_rfl).comp_aestronglyMeasurable (hρδ_joint_m k)).mul
      hFk_m).mul hφ.continuous.aestronglyMeasurable).integral_prod_right'
  -- Dominated convergence for ∫ t, Ik_dt k t ∂μ_t
  have hlim_dt : Tendsto
      (fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        ∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * deriv (fun s ↦ φ (s, x)) t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ∫ x : ℝ, η (ρ t x) * deriv (fun s ↦ φ (s, x)) t)) := by
    let B_dt : ℝ := max Mη 0 * max Mdt 0 * (2 * R)
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc 0 R).indicator fun _ ↦ B_dt) ?_ ?_
      (((integrableOn_const (C := B_dt) (by simp)).integrable_indicator
        measurableSet_Ioc).integrableOn) ?_
    · exact Eventually.of_forall fun k ↦
        ((hη.continuous.comp_aestronglyMeasurable (hρδ_joint_m k)).mul
          hdt_c.aestronglyMeasurable).integral_prod_right'
    · refine Eventually.of_forall fun k ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases htR : t ≤ R
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htR⟩)]
        have hout : ∀ x ∉ Set.Icc (-R) R,
            η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * deriv (fun s ↦ φ (s, x)) t = 0 := fun x hx ↦ by
          rw [(hφ_out_x t x hx).2.1, mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
        have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
        have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ
          (hsol.locallyIntegrable ht.out.le)).1
        have hc_dt : Continuous (fun x ↦ deriv (fun s ↦ φ (s, x)) t) :=
          hdt_c.comp (continuous_const.prodMk continuous_id)
        have hi_x : IntegrableOn
            (fun x ↦ η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * deriv (fun s ↦ φ (s, x)) t)
            (Set.Icc (-R) R) volume :=
          ((hη.continuous.comp hcd.continuous).mul hc_dt).continuousOn.integrableOn_Icc
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x in Set.Icc (-R) R,
              ‖η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * deriv (fun s ↦ φ (s, x)) t‖
            ≤ ∫ _ in Set.Icc (-R) R, max Mη 0 * max Mdt 0 :=
              setIntegral_mono_on hi_x.norm (integrableOn_const
                (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
                fun x _ ↦ by
                  have hm := convMoll_mem_Icc hδ
                    (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                    (hρ_range t ht.out.le) x
                  rw [norm_mul]
                  exact mul_le_mul ((hMη _ hm).trans (le_max_left Mη 0))
                    (hφ_bd_all (t, x)).2.1 (norm_nonneg _) (le_max_right Mη 0)
          _ = B_dt := by
              rw [setIntegral_const, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; dsimp only [B_dt]; ring
      · rw [Set.indicator_of_notMem fun (hm : t ∈ Set.Ioc 0 R) ↦ htR hm.2]
        have h0 : (∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            deriv (fun s ↦ φ (s, x)) t) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.zero_apply]; rw [(hφ_out_t t (le_of_not_ge htR) x).2.1, mul_zero])
        rw [h0, norm_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tendsto_integral_comp_convMoll hR_pos.le
        (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le)
        hη.continuous (hdt_c.comp (continuous_const.prodMk continuous_id))
        (fun x hx ↦ (hφ_out_x t x hx).2.1)
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F_rhs k t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), G_lim t)) := by
    let C_comm : ℝ := max Mdη 0 * max Mφ 0 *
      (↑(Lv * Lq) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) * (max ρJam 0 * (2 * (R + 2))))
    let B_rhs : ℝ := max Mη 0 * max Mv 0 * max Mdx 0 * (2 * R) +
      C_src * max Mφ 0 * (2 * R) + C_comm
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc 0 R).indicator fun _ ↦ B_rhs) (Eventually.of_forall hF_rhs_m) ?_
      (((integrableOn_const (C := B_rhs) (by simp)).integrable_indicator
        measurableSet_Ioc).integrableOn) ?_
    · refine Eventually.of_forall fun k ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
      have hδ1 : ((k + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      by_cases htR : t ≤ R
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htR⟩)]
        have hψ_cd : ContDiff ℝ 1 (fun x ↦ φ (t, x)) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hψ_cs : HasCompactSupport (fun x ↦ φ (t, x)) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
            by_contra fun hnot ↦ hx ((hφ_out_x t x hnot).1)
        have hdec := spatial_flux_conv_decomp hsol.ε_pos hρJam hδ hv
          (hsol.locallyIntegrable ht.out.le) (hρ_range t ht.out.le) hη hψ_cd hψ_cs
        dsimp only [F_rhs]
        rw [hdec]
        have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ
          (hsol.locallyIntegrable ht.out.le)).1
        have hq_c := continuous_nonlocalTrafficAvg hsol.ε_pos
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
          ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
        have hb_dx : ‖∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x‖ ≤
            max Mη 0 * max Mv 0 * max Mdx 0 * (2 * R) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [(hφ_out_x t x hx).2.2, mul_zero]]
          have hi1 : IntegrableOn
              (fun x ↦ η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
                v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x)
              (Set.Icc (-R) R) volume :=
            (((hη.continuous.comp hcd.continuous).mul (hv.continuous.comp hq_c)).mul
              (hdx_c.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ x in Set.Icc (-R) R, ‖η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
                v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x‖
              ≤ ∫ _ in Set.Icc (-R) R, max Mη 0 * max Mv 0 * max Mdx 0 :=
                setIntegral_mono_on hi1.norm (integrableOn_const
                  (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
                  fun x _ ↦ by
                    have hm := convMoll_mem_Icc hδ
                      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                      (hρ_range t ht.out.le) x
                    have hqm := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
                      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                      (hρ_range t ht.out.le) x
                    rw [norm_mul, norm_mul]
                    exact mul_le_mul (mul_le_mul ((hMη _ hm).trans (le_max_left Mη 0))
                      ((hMv _ hqm).trans (le_max_left Mv 0)) (norm_nonneg _) (le_max_right Mη 0))
                      (hφ_bd_all (t, x)).2.2 (norm_nonneg _)
                      (mul_nonneg (le_max_right Mη 0) (le_max_right Mv 0))
            _ = max Mη 0 * max Mv 0 * max Mdx 0 * (2 * R) := by
                rw [setIntegral_const, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
        have hb_src : ‖∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
            convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)‖ ≤
            C_src * max Mφ 0 * (2 * R) := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [(hφ_out_x t x hx).1, mul_zero]]
          have hi2 : IntegrableOn
              (fun x ↦ (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
                convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
                deriv v (nonlocalTrafficAvg ε (ρ t) x) *
                (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))
              (Set.Icc (-R) R) volume := by
            refine (integrableOn_const (C := C_src * max Mφ 0)
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
              (((((hη.continuous.comp hcd.continuous).sub
                (hcd.continuous.mul ((hη.continuous_deriv le_rfl).comp hcd.continuous))).mul
                ((hv.continuous_deriv le_rfl).comp hq_c)).aestronglyMeasurable.mul
                ((hq_c.aestronglyMeasurable.sub
                  (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable).const_mul ε⁻¹)).mul
                hψ_cd.continuous.aestronglyMeasurable |>.mono_measure Measure.restrict_le_self) ?_
            filter_upwards [ae_restrict_of_ae (hρ_range t ht.out.le)] with x hx
            have hm := convMoll_mem_Icc hδ
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
            have hqm := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
            rw [norm_mul, norm_mul, norm_mul, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
            have hb1 : ‖η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
                convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ ≤
                max Mη 0 + ρJam * max Mdη 0 :=
              (norm_sub_le _ _).trans (add_le_add ((hMη _ hm).trans (le_max_left Mη 0)) (by
                rw [norm_mul, Real.norm_of_nonneg hm.1]
                exact mul_le_mul hm.2 ((hMdη _ hm).trans (le_max_left Mdη 0))
                  (norm_nonneg _) hρJam.le))
            have hb2 : ‖deriv v (nonlocalTrafficAvg ε (ρ t) x)‖ ≤ max Mdv 0 :=
              (hMdv _ hqm).trans (le_max_left Mdv 0)
            have hb3 : ‖nonlocalTrafficAvg ε (ρ t) x - ρ t x‖ ≤ 2 * ρJam := by
              rw [Real.norm_eq_abs]
              exact abs_le.mpr ⟨by linarith [hqm.1, hx.2], by linarith [hqm.2, hx.1]⟩
            exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _)
              (add_nonneg (le_max_right Mη 0) (mul_nonneg hρJam.le (le_max_right Mdη 0))))
              (mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr hsol.ε_pos.le))
              (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (norm_nonneg _))
              (mul_nonneg (add_nonneg (le_max_right Mη 0)
                (mul_nonneg hρJam.le (le_max_right Mdη 0))) (le_max_right Mdv 0)))
              (hφ_bd_all (t, x)).1 (norm_nonneg _) hC_src_nn
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ x in Set.Icc (-R) R, ‖(η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
                convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
                deriv v (nonlocalTrafficAvg ε (ρ t) x) *
                (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)‖
              ≤ ∫ _ in Set.Icc (-R) R, C_src * max Mφ 0 :=
                integral_mono_ae hi2.norm
                  (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                  ((ae_restrict_of_ae (hρ_range t ht.out.le)).mono fun x hx ↦ by
                    dsimp only
                    have hm := convMoll_mem_Icc hδ
                      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                      (hρ_range t ht.out.le) x
                    have hqm := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
                      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                      (hρ_range t ht.out.le) x
                    rw [norm_mul, norm_mul, norm_mul, norm_mul,
                      Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
                    have hb1 : ‖η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
                        convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x *
                          deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ ≤
                        max Mη 0 + ρJam * max Mdη 0 :=
                      (norm_sub_le _ _).trans (add_le_add ((hMη _ hm).trans (le_max_left Mη 0)) (by
                        rw [norm_mul, Real.norm_of_nonneg hm.1]
                        exact mul_le_mul hm.2 ((hMdη _ hm).trans (le_max_left Mdη 0))
                          (norm_nonneg _) hρJam.le))
                    have hb2 : ‖deriv v (nonlocalTrafficAvg ε (ρ t) x)‖ ≤ max Mdv 0 :=
                      (hMdv _ hqm).trans (le_max_left Mdv 0)
                    have hb3 : ‖nonlocalTrafficAvg ε (ρ t) x - ρ t x‖ ≤ 2 * ρJam := by
                      rw [Real.norm_eq_abs]
                      exact abs_le.mpr ⟨by linarith [hqm.1, hx.2], by linarith [hqm.2, hx.1]⟩
                    exact mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _)
                      (add_nonneg (le_max_right Mη 0) (mul_nonneg hρJam.le (le_max_right Mdη 0))))
                      (mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr hsol.ε_pos.le))
                      (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (norm_nonneg _))
                      (mul_nonneg (add_nonneg (le_max_right Mη 0)
                        (mul_nonneg hρJam.le (le_max_right Mdη 0))) (le_max_right Mdv 0)))
                      (hφ_bd_all (t, x)).1 (norm_nonneg _) hC_src_nn)
            _ = C_src * max Mφ 0 * (2 * R) := by
                rw [setIntegral_const, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
        have ha_lip_t : LipschitzWith (Lv * Lq) (fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y)) := by
          have hLq_t := lipschitzWith_nonlocalTrafficAvg hsol.ε_pos hρJam.le
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
            ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
          exact LipschitzWith.of_dist_le_mul fun x y ↦ by
            have hqx := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
            have hqy := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) y
            calc dist (v (nonlocalTrafficAvg ε (ρ t) x)) (v (nonlocalTrafficAvg ε (ρ t) y))
                ≤ (Lv : ℝ) * dist (nonlocalTrafficAvg ε (ρ t) x) (nonlocalTrafficAvg ε (ρ t) y) :=
                  hLv.dist_le_mul _ hqx _ hqy
              _ ≤ (Lv : ℝ) * ((Lq : ℝ) * dist x y) :=
                  mul_le_mul_of_nonneg_left (hLq_t.dist_le_mul x y) (NNReal.coe_nonneg Lv)
              _ = ↑(Lv * Lq) * dist x y := by push_cast; ring
        have ha'_meas_t : AEStronglyMeasurable
            (fun y ↦ deriv v (nonlocalTrafficAvg ε (ρ t) y) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y))) volume :=
          ((hv.continuous_deriv le_rfl).comp hq_c).aestronglyMeasurable.mul
            ((hq_c.aestronglyMeasurable.sub
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable).const_mul ε⁻¹)
        have ha'_bd_t : ∀ᵐ y ∂volume,
            |deriv v (nonlocalTrafficAvg ε (ρ t) y) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y))| ≤ ↑(Lv * Lq) := by
          filter_upwards [hρ_range t ht.out.le] with y hy
          have hqy := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) y
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsol.ε_pos)]
          have hb1 : |deriv v (nonlocalTrafficAvg ε (ρ t) y)| ≤ (Lv : ℝ) :=
            (Real.norm_eq_abs _ ▸ hMdv _ hqy).trans (le_max_left Mdv 0)
          have hb2 : |nonlocalTrafficAvg ε (ρ t) y - ρ t y| ≤ 2 * ρJam :=
            abs_le.mpr ⟨by linarith [hqy.1, hy.2], by linarith [hqy.2, hy.1]⟩
          calc |deriv v (nonlocalTrafficAvg ε (ρ t) y)| *
                (ε⁻¹ * |nonlocalTrafficAvg ε (ρ t) y - ρ t y|)
              ≤ (Lv : ℝ) * (ε⁻¹ * (2 * ρJam)) :=
                mul_le_mul hb1 (mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hsol.ε_pos.le))
                  (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (abs_nonneg _)) (NNReal.coe_nonneg Lv)
            _ = ↑(Lv * Lq) := by
                rw [NNReal.coe_mul]
                change (Lv : ℝ) * (ε⁻¹ * (2 * ρJam)) = (Lv : ℝ) * (2 * ρJam / ε)
                ring
        have hd_a_t : ∀ᵐ y ∂volume, HasDerivAt (fun z ↦ v (nonlocalTrafficAvg ε (ρ t) z))
            (deriv v (nonlocalTrafficAvg ε (ρ t) y) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y))) y := by
          filter_upwards [ae_hasDerivAt_nonlocalTrafficAvg hsol.ε_pos
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
            ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)]
            with y hy
          exact (hv.differentiable one_ne_zero _).hasDerivAt.comp y hy
        obtain ⟨hcomm_unif, hcomm_lim⟩ := tendsto_setIntegral_abs_friedrichsComm ha_lip_t
          ha'_meas_t ha'_bd_t hd_a_t hR_pos.le
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
          ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
        obtain ⟨hcomm_i, hcomm_bd⟩ := hcomm_unif hδ hδ1
        have hb_comm : ‖∫ x : ℝ, deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            friedrichsComm (fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y))
              (fun y ↦ deriv v (nonlocalTrafficAvg ε (ρ t) y) *
                (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y)))
              ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x)‖ ≤ C_comm := by
          let Fc := friedrichsComm (fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y))
            (fun y ↦ deriv v (nonlocalTrafficAvg ε (ρ t) y) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y))) ((k + 1 : ℝ)⁻¹) (ρ t)
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [(hφ_out_x t x hx).1, mul_zero]]
          have hprod_i : IntegrableOn
              (fun x ↦ deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * Fc x * φ (t, x))
              (Set.Icc (-R) R) volume := by
            refine (hcomm_i.norm.const_mul (max Mdη 0 * max Mφ 0)).mono' ?_ ?_
            · exact ((((hη.continuous_deriv le_rfl).comp
                hcd.continuous).continuousOn.aestronglyMeasurable
                measurableSet_Icc).mul hcomm_i.aestronglyMeasurable).mul
                (hψ_cd.continuous.continuousOn.aestronglyMeasurable measurableSet_Icc)
            · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
              have hm := convMoll_mem_Icc hδ
                (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
              rw [norm_mul, norm_mul]
              calc ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ * ‖Fc x‖ * ‖φ (t, x)‖
                  ≤ max Mdη 0 * ‖Fc x‖ * max Mφ 0 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right
                      ((hMdη _ hm).trans (le_max_left Mdη 0)) (norm_nonneg _))
                      (hφ_bd_all (t, x)).1 (norm_nonneg _)
                      (mul_nonneg (le_max_right Mdη 0) (norm_nonneg _))
                _ = max Mdη 0 * max Mφ 0 * ‖Fc x‖ := by ring
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ x in Set.Icc (-R) R, ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * Fc x * φ (t, x)‖
              ≤ ∫ x in Set.Icc (-R) R, (max Mdη 0 * max Mφ 0) * |Fc x| :=
                setIntegral_mono_on hprod_i.norm (hcomm_i.abs.const_mul _) measurableSet_Icc
                  fun x _ ↦ by
                    have hm := convMoll_mem_Icc hδ
                      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                      (hρ_range t ht.out.le) x
                    rw [norm_mul, norm_mul, Real.norm_eq_abs (Fc x)]
                    calc ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ * |Fc x| * ‖φ (t, x)‖
                        ≤ max Mdη 0 * |Fc x| * max Mφ 0 :=
                          mul_le_mul (mul_le_mul_of_nonneg_right
                            ((hMdη _ hm).trans (le_max_left Mdη 0)) (abs_nonneg _))
                            (hφ_bd_all (t, x)).1 (norm_nonneg _)
                            (mul_nonneg (le_max_right Mdη 0) (abs_nonneg _))
                      _ = (max Mdη 0 * max Mφ 0) * |Fc x| := by ring
            _ = (max Mdη 0 * max Mφ 0) * ∫ x in Set.Icc (-R) R, |Fc x| :=
                integral_const_mul _ _
            _ ≤ C_comm := by
                refine mul_le_mul_of_nonneg_left hcomm_bd
                  (mul_nonneg (le_max_right Mdη 0) (le_max_right Mφ 0))
        have htri := norm_add_le
          (-(∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
              v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x) -
            ∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
              convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
              deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))
          (∫ x : ℝ, deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            friedrichsComm (fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y))
              (fun y ↦ deriv v (nonlocalTrafficAvg ε (ρ t) y) *
                (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y)))
              ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x))
        have htri2 := norm_sub_le
          (-(∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
              v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x))
          (∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
            convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))
        rw [norm_neg] at htri2
        linarith
      · rw [Set.indicator_of_notMem fun (hm : t ∈ Set.Ioc 0 R) ↦ htR hm.2]
        have h0 : F_rhs k t = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
          dsimp only [F_rhs, Pi.zero_apply]
          rw [(hφ_out_t t (le_of_not_ge htR) x).1, mul_zero])
        rw [h0, norm_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      let a_t : ℝ → ℝ := fun y ↦ v (nonlocalTrafficAvg ε (ρ t) y)
      let a'_t : ℝ → ℝ := fun y ↦ deriv v (nonlocalTrafficAvg ε (ρ t) y) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) y - ρ t y))
      have hq_c := continuous_nonlocalTrafficAvg hsol.ε_pos
        (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
        ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
      have ha_lip_t : LipschitzWith (Lv * Lq) a_t := by
        have hLq_t := lipschitzWith_nonlocalTrafficAvg hsol.ε_pos hρJam.le
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
          ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
        exact LipschitzWith.of_dist_le_mul fun x y ↦ by
          have hqx := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
          have hqy := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) y
          calc dist (a_t x) (a_t y)
              ≤ (Lv : ℝ) * dist (nonlocalTrafficAvg ε (ρ t) x) (nonlocalTrafficAvg ε (ρ t) y) :=
                hLv.dist_le_mul _ hqx _ hqy
            _ ≤ (Lv : ℝ) * ((Lq : ℝ) * dist x y) :=
                mul_le_mul_of_nonneg_left (hLq_t.dist_le_mul x y) (NNReal.coe_nonneg Lv)
            _ = ↑(Lv * Lq) * dist x y := by push_cast; ring
      have ha'_meas_t : AEStronglyMeasurable a'_t volume :=
        ((hv.continuous_deriv le_rfl).comp hq_c).aestronglyMeasurable.mul
          ((hq_c.aestronglyMeasurable.sub
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable).const_mul ε⁻¹)
      have ha'_bd_t : ∀ᵐ y ∂volume, |a'_t y| ≤ ↑(Lv * Lq) := by
        filter_upwards [hρ_range t ht.out.le] with y hy
        have hqy := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) y
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsol.ε_pos)]
        have hb1 : |deriv v (nonlocalTrafficAvg ε (ρ t) y)| ≤ (Lv : ℝ) :=
          (Real.norm_eq_abs _ ▸ hMdv _ hqy).trans (le_max_left Mdv 0)
        have hb2 : |nonlocalTrafficAvg ε (ρ t) y - ρ t y| ≤ 2 * ρJam :=
          abs_le.mpr ⟨by linarith [hqy.1, hy.2], by linarith [hqy.2, hy.1]⟩
        calc |deriv v (nonlocalTrafficAvg ε (ρ t) y)| *
              (ε⁻¹ * |nonlocalTrafficAvg ε (ρ t) y - ρ t y|)
            ≤ (Lv : ℝ) * (ε⁻¹ * (2 * ρJam)) :=
              mul_le_mul hb1 (mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr hsol.ε_pos.le))
                (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (abs_nonneg _)) (NNReal.coe_nonneg Lv)
          _ = ↑(Lv * Lq) := by
              rw [NNReal.coe_mul]
              change (Lv : ℝ) * (ε⁻¹ * (2 * ρJam)) = (Lv : ℝ) * (2 * ρJam / ε)
              ring
      have hd_a_t : ∀ᵐ y ∂volume, HasDerivAt a_t (a'_t y) y := by
        filter_upwards [ae_hasDerivAt_nonlocalTrafficAvg hsol.ε_pos
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
          ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)]
          with y hy
        exact (hv.differentiable one_ne_zero _).hasDerivAt.comp y hy
      obtain ⟨hcomm_unif, hcomm_lim⟩ := tendsto_setIntegral_abs_friedrichsComm ha_lip_t
        ha'_meas_t ha'_bd_t hd_a_t hR_pos.le (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
        ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
      have h_eq_t : (fun k : ℕ ↦ F_rhs k t) = fun k : ℕ ↦
          -(∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
              v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x) -
            (∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
              convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
              deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) +
            ∫ x : ℝ, deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
              friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x) := by
        ext k
        have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
        have hψ_cd : ContDiff ℝ 1 (fun x ↦ φ (t, x)) :=
          hφ.comp (contDiff_const.prodMk contDiff_id)
        have hψ_cs : HasCompactSupport (fun x ↦ φ (t, x)) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
            by_contra fun hnot ↦ hx ((hφ_out_x t x hnot).1)
        exact spatial_flux_conv_decomp hsol.ε_pos hρJam hδ hv
          (hsol.locallyIntegrable ht.out.le) (hρ_range t ht.out.le) hη hψ_cd hψ_cs
      rw [h_eq_t]
      -- Limit of first term: η(ρ_δ) * v(q) ∂_x φ -> η(ρ) * v(q) ∂_x φ
      have ht1 : Tendsto (fun k : ℕ ↦
          ∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            (v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x)) atTop
          (𝓝 (∫ x : ℝ, η (ρ t x) *
            (v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x))) :=
        tendsto_integral_comp_convMoll hR_pos.le
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le)
          hη.continuous ((hv.continuous.comp hq_c).mul
            (hdx_c.comp (continuous_const.prodMk continuous_id)))
          (fun x hx ↦ by rw [(hφ_out_x t x hx).2.2, mul_zero])
      have ht1' : Tendsto (fun k : ℕ ↦
          ∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x) atTop
          (𝓝 (∫ x : ℝ, η (ρ t x) *
            v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x)) := by
        simpa only [mul_assoc] using ht1
      -- Limit of second term via a.e. subsequence + DCT on [-R, R]
      have ht2 : Tendsto (fun k : ℕ ↦
          ∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
            convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))) atTop
          (𝓝 (∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)))) := by
        let μR : Measure ℝ := volume.restrict (Set.Icc (-R) R)
        have : IsFiniteMeasure μR :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        have hl1_t := tendsto_convMoll_setIntegral_l1 (R := R)
          (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
          ((hρ_range t ht.out.le).mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
        have heLp_t : Tendsto
            (fun k : ℕ ↦ eLpNorm (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) - ρ t) 1 μR)
            atTop (𝓝 0) := by
          have hconv : Tendsto (fun k : ℕ ↦
              ENNReal.ofReal (∫ x in Set.Icc (-R) R,
                |convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x - ρ t x|))
              atTop (𝓝 (ENNReal.ofReal 0)) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl1_t
          rw [ENNReal.ofReal_zero] at hconv
          refine hconv.congr fun k ↦ ?_
          have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
          have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ
            (hsol.locallyIntegrable ht.out.le)).1
          have hdiff_i : Integrable (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) - ρ t) μR :=
            (hcd.continuous.integrableOn_Icc).sub
              ((hsol.locallyIntegrable ht.out.le).integrableOn_isCompact isCompact_Icc)
          rw [eLpNorm_one_eq_lintegral_eNorm hdiff_i.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_i]
          congr 1
        have htim_t : TendstoInMeasure μR (fun k : ℕ ↦ convMoll ((k + 1 : ℝ)⁻¹) (ρ t))
            atTop (ρ t) :=
          tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.coe_ne_top heLp_t
        refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
        obtain ⟨ms, _, hms_ae⟩ := (htim_t.comp hns).exists_seq_tendsto_ae
        refine ⟨ms, ?_⟩
        let w_t : ℝ → ℝ := fun x ↦ deriv v (nonlocalTrafficAvg ε (ρ t) x) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)
        have hout_eq : ∀ k : ℕ, ∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
            convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
            w_t x =
            ∫ x in Set.Icc (-R) R, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
              convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
              w_t x := fun _ ↦
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            dsimp only [w_t]; rw [(hφ_out_x t x hx).1, mul_zero, mul_zero]).symm
        have hout_lim : ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) * w_t x =
            ∫ x in Set.Icc (-R) R, (η (ρ t x) - ρ t x * deriv η (ρ t x)) * w_t x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            dsimp only [w_t]; rw [(hφ_out_x t x hx).1, mul_zero, mul_zero]).symm
        have hcomp_eq2 : (fun j ↦ ∫ x : ℝ, (η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x) -
            convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x *
              deriv η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))) =
            fun j ↦ ∫ x in Set.Icc (-R) R, (η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x) -
              convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x *
                deriv η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x)) * w_t x :=
          funext fun j ↦ by
            simpa only [w_t] using hout_eq (ns (ms j))
        have hout_lim' : ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) =
            ∫ x in Set.Icc (-R) R, (η (ρ t x) - ρ t x * deriv η (ρ t x)) * w_t x := hout_lim
        change Tendsto (fun j ↦ ∫ x : ℝ, (η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x) -
            convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x *
              deriv η (convMoll (((ns (ms j) : ℝ) + 1)⁻¹) (ρ t) x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)))
          atTop (𝓝 (∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            (deriv v (nonlocalTrafficAvg ε (ρ t) x) *
              (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))))
        rw [hcomp_eq2, hout_lim']
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ (max Mη 0 + ρJam * max Mdη 0) * (max Mdv 0 * (ε⁻¹ * (2 * ρJam)) * max Mφ 0))
          ?_ ?_ (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) ?_
        · refine Eventually.of_forall fun j ↦ ?_
          have hδ : 0 < (((ns (ms j)) + 1 : ℝ)⁻¹) := by positivity
          have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ
            (hsol.locallyIntegrable ht.out.le)).1
          exact (((((hη.continuous.comp hcd.continuous).sub
            (hcd.continuous.mul ((hη.continuous_deriv le_rfl).comp hcd.continuous)))
            |>.aestronglyMeasurable).mul
            ((ha'_meas_t.mono_measure Measure.restrict_le_self).mul
              (hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)))
        · refine Eventually.of_forall fun j ↦ ?_
          filter_upwards [ae_restrict_of_ae (hρ_range t ht.out.le)] with x hx
          have hδ : 0 < (((ns (ms j)) + 1 : ℝ)⁻¹) := by positivity
          have hm := convMoll_mem_Icc hδ
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
          have hqm := nonlocalTrafficAvg_mem_Icc hsol.ε_pos
            (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
          rw [norm_mul]
          have hb1 : ‖η (convMoll ((ns (ms j) + 1 : ℝ)⁻¹) (ρ t) x) -
              convMoll ((ns (ms j) + 1 : ℝ)⁻¹) (ρ t) x *
                deriv η (convMoll ((ns (ms j) + 1 : ℝ)⁻¹) (ρ t) x)‖ ≤
              max Mη 0 + ρJam * max Mdη 0 :=
            (norm_sub_le _ _).trans (add_le_add ((hMη _ hm).trans (le_max_left Mη 0)) (by
              rw [norm_mul, Real.norm_of_nonneg hm.1]
              exact mul_le_mul hm.2 ((hMdη _ hm).trans (le_max_left Mdη 0))
                (norm_nonneg _) hρJam.le))
          have hb2 : ‖w_t x‖ ≤ max Mdv 0 * (ε⁻¹ * (2 * ρJam)) * max Mφ 0 := by
            dsimp only [w_t]
            rw [norm_mul, norm_mul, norm_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
            have h3 : ‖nonlocalTrafficAvg ε (ρ t) x - ρ t x‖ ≤ 2 * ρJam := by
              rw [Real.norm_eq_abs]
              exact abs_le.mpr ⟨by linarith [hqm.1, hx.2], by linarith [hqm.2, hx.1]⟩
            exact mul_le_mul (mul_le_mul ((hMdv _ hqm).trans (le_max_left Mdv 0))
              (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hsol.ε_pos.le))
              (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (norm_nonneg _))
              (le_max_right Mdv 0)) (hφ_bd_all (t, x)).1 (norm_nonneg _)
              (mul_nonneg (le_max_right Mdv 0) (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le)
                (mul_nonneg zero_le_two hρJam.le)))
          exact mul_le_mul hb1 hb2 (norm_nonneg _)
            (add_nonneg (le_max_right Mη 0) (mul_nonneg hρJam.le (le_max_right Mdη 0)))
        · filter_upwards [hms_ae] with x hx
          have hcf : Continuous (fun r : ℝ ↦ η r - r * deriv η r) :=
            hη.continuous.sub (continuous_id.mul (hη.continuous_deriv le_rfl))
          exact (hcf.continuousAt.tendsto.comp hx).mul tendsto_const_nhds
      have ht2' : Tendsto (fun k : ℕ ↦
          ∫ x : ℝ, (η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) -
            convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x * deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) atTop
          (𝓝 (∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x))) := by
        simpa only [mul_assoc] using ht2
      have ht3 : Tendsto (fun k : ℕ ↦
          ∫ x : ℝ, deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
            friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x)) atTop (𝓝 0) := by
        have hup : Tendsto (fun k : ℕ ↦ (max Mdη 0 * max Mφ 0) *
            ∫ x in Set.Icc (-R) R, |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x|)
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := max Mdη 0 * max Mφ 0)).mul hcomm_lim
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds hup (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
        rw [sub_zero]
        have hδ : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
        have hδ1 : ((k + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hcd := (hasDerivAt_convMoll_of_locallyIntegrable hδ
          (hsol.locallyIntegrable ht.out.le)).1
        obtain ⟨hcomm_i, _⟩ := hcomm_unif hδ hδ1
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [(hφ_out_x t x hx).1, mul_zero]]
        have hprod_i : IntegrableOn
            (fun x ↦ deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
              friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x))
            (Set.Icc (-R) R) volume := by
          refine (hcomm_i.norm.const_mul (max Mdη 0 * max Mφ 0)).mono' ?_ ?_
          · exact ((((hη.continuous_deriv le_rfl).comp
                hcd.continuous).continuousOn.aestronglyMeasurable
              measurableSet_Icc).mul hcomm_i.aestronglyMeasurable).mul
              ((hφ.continuous.comp
                (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
                measurableSet_Icc)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
            have hm := convMoll_mem_Icc hδ
              (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le) x
            rw [norm_mul, norm_mul]
            calc ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ *
                  ‖friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x‖ * ‖φ (t, x)‖
                ≤ max Mdη 0 * ‖friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x‖ * max Mφ 0 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    ((hMdη _ hm).trans (le_max_left Mdη 0)) (norm_nonneg _))
                    (hφ_bd_all (t, x)).1 (norm_nonneg _)
                    (mul_nonneg (le_max_right Mdη 0) (norm_nonneg _))
              _ = max Mdη 0 * max Mφ 0 *
                  ‖friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x‖ := by ring
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x in Set.Icc (-R) R,
              ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) *
                friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x * φ (t, x)‖
            ≤ ∫ x in Set.Icc (-R) R,
                (max Mdη 0 * max Mφ 0) * |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x| :=
              setIntegral_mono_on hprod_i.norm (hcomm_i.abs.const_mul _) measurableSet_Icc
                fun x _ ↦ by
                  have hm := convMoll_mem_Icc hδ
                    (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable
                    (hρ_range t ht.out.le) x
                  rw [norm_mul, norm_mul, Real.norm_eq_abs (friedrichsComm _ _ _ _ _)]
                  calc ‖deriv η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x)‖ *
                        |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x| * ‖φ (t, x)‖
                      ≤ max Mdη 0 * |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x| * max Mφ 0 :=
                        mul_le_mul (mul_le_mul_of_nonneg_right
                          ((hMdη _ hm).trans (le_max_left Mdη 0)) (abs_nonneg _))
                          (hφ_bd_all (t, x)).1 (norm_nonneg _)
                          (mul_nonneg (le_max_right Mdη 0) (abs_nonneg _))
                    _ = (max Mdη 0 * max Mφ 0) *
                        |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x| := by ring
          _ = (max Mdη 0 * max Mφ 0) *
                ∫ x in Set.Icc (-R) R, |friedrichsComm a_t a'_t ((k + 1 : ℝ)⁻¹) (ρ t) x| :=
              integral_const_mul _ _
      simpa [G_lim] using ((ht1'.neg.sub ht2').add ht3)
  have hmoll_eq_k : ∀ k : ℕ,
      (∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) ρ₀ x) * φ (0, x)) +
        (∫ t in Set.Ioi (0 : ℝ),
          ∫ x : ℝ, η (convMoll ((k + 1 : ℝ)⁻¹) (ρ t) x) * deriv (fun s ↦ φ (s, x)) t) =
        ∫ t in Set.Ioi (0 : ℝ), F_rhs k t := fun k ↦
    mollified_nonlocalTraffic_entropy_eq hρJam hv hsol hρ₀_meas hρ₀_range hρ_range
      (by positivity) hη hφ hsupp
  have hlim_eq : (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, η (ρ t x) * deriv (fun s ↦ φ (s, x)) t) =
      ∫ t in Set.Ioi (0 : ℝ), G_lim t :=
    tendsto_nhds_unique ((hlim_0.add hlim_dt).congr fun k ↦ hmoll_eq_k k) hlim_rhs
  have hi_dt_prod : Integrable
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1) (μ_t.prod volume) := by
    rw [← hvol_Ω]; exact hi_Ω_dt
  have hi_dx_prod : Integrable
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) (μ_t.prod volume) := by
    rw [← hvol_Ω]; exact hi_Ω_dx
  have hi_src_prod : Integrable
      (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) (μ_t.prod volume) := by
    rw [← hvol_Ω]; exact hi_Ω_src
  have h_dt_prod : (∫ p in Ω, η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, η (ρ t x) * deriv (fun s ↦ φ (s, x)) t := by
    rw [hvol_Ω, integral_prod _ hi_dt_prod]
  have h_G_prod : (∫ t in Set.Ioi (0 : ℝ), G_lim t) =
      -(∫ p in Ω, η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) -
        ∫ p in Ω, (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p := by
    have h_dx_prod : (∫ p in Ω, η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x := by
      rw [hvol_Ω, integral_prod _ hi_dx_prod]
    have h_src_prod : (∫ p in Ω, (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x) := by
      rw [hvol_Ω, integral_prod _ hi_src_prod]
    have h1 := integral_neg (fun t : ℝ ↦
      ∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) * deriv (fun y ↦ φ (t, y)) x)
      (μ := μ_t)
    have h2 := integral_sub hi_dx_prod.integral_prod_left.neg hi_src_prod.integral_prod_left
    have hG_def : (∫ t in Set.Ioi (0 : ℝ), G_lim t) =
        ∫ t : ℝ, (-(∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) *
            deriv (fun y ↦ φ (t, y)) x) -
          ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) ∂μ_t := rfl
    have hneg_def : (∫ t : ℝ, -(∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) *
          deriv (fun y ↦ φ (t, y)) x) ∂μ_t) =
        -∫ t : ℝ, (∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) *
            deriv (fun y ↦ φ (t, y)) x) ∂μ_t := h1
    have hsub_def : (∫ t : ℝ, (-(∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) *
            deriv (fun y ↦ φ (t, y)) x) -
          ∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) ∂μ_t) =
        (∫ t : ℝ, -(∫ x : ℝ, η (ρ t x) * v (nonlocalTrafficAvg ε (ρ t) x) *
            deriv (fun y ↦ φ (t, y)) x) ∂μ_t) -
          ∫ t : ℝ, (∫ x : ℝ, (η (ρ t x) - ρ t x * deriv η (ρ t x)) *
            deriv v (nonlocalTrafficAvg ε (ρ t) x) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ t) x - ρ t x)) * φ (t, x)) ∂μ_t := h2
    rw [hG_def, hsub_def, hneg_def, ← h_dx_prod, ← h_src_prod]
  have hi_dt_dx := integral_add hi_dt_prod hi_dx_prod
  rw [← hvol_Ω] at hi_dt_dx
  change (∫ p in Ω, η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) = _ at hi_dt_dx
  linarith [hlim_eq, h_dt_prod, h_G_prod, hi_dt_dx]

end RenormalizedTransport

end Papers.arxiv_2011_05430
