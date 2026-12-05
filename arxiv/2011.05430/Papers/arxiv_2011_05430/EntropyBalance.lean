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

public import Papers.arxiv_2011_05430.Renormalization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-$\varepsilon$ Distributional Convex and Quadratic Entropy Balance Inequalities

Establishes the exact finite-$\varepsilon$ distributional entropy balance and entropy dissipation
inequalities for arbitrary bounded weak solutions
`Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution`
(including discontinuous $BV$ and piecewise-constant solutions), bridging
`Papers.«arxiv-2011.05430».nonlocalTraffic_renormalized_transport_eq` directly to the entropy flux
pairs
`(η, Papers.«arxiv-2011.05430».convexTrafficEntropyFlux v η)` and
`(Papers.«arxiv-2011.05430».quadraticTrafficEntropy,
Papers.«arxiv-2011.05430».quadraticTrafficEntropyFlux v)`:

1. **Exact finite-$\varepsilon$ convex entropy balance**
   (`Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_balance`): combines the renormalized
   transport
   identity for $\eta(\rho)$ with spatial Lipschitz integration by parts on $W_\eta(q_\varepsilon)$
   via `Papers.«arxiv-2011.05430».ae_hasDerivAt_nonlocalTrafficAvg` ($q_x = \varepsilon^{-1}(q -
   \rho)$),
   separating the $W_\eta(\rho) - W_\eta(q_\varepsilon)$ and
   $\eta(\rho)(v(\rho) - v(q_\varepsilon))$ nonlocal remainders from the Legendre-defect
   dissipation integral.
2. **Boundary-inclusive and interior convex entropy inequalities**: when $v' \le 0$ and
   `MonotoneOn (convexLegendreDefect η) (Icc 0 ρJam)` (in particular for every $C^2$ entropy
   convex on $[0, +\infty)$), the Legendre-defect dissipation integrand is non-negative, yielding
   `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq` and
   `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq_interior`.
3. **Quadratic traffic entropy inequalities**: specializing to `η = quadraticTrafficEntropy`,
   recovering the exact finite-$\varepsilon$ inequalities
   `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq` and
   `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq_interior` matching
   Eqs. (2.8) and (2.9) in the source paper.

## Main declarations

* `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_balance`: exact distributional entropy
  balance on
  `[0, +∞) × ℝ` for any weak nonlocal traffic solution and any $C^2$ entropy `η`.
* `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq`,
  `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq_interior`: boundary-inclusive and
  interior
  finite-`ε` entropy inequalities for $C^2$ entropies convex on `[0, +∞)`.
* `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq`,
  `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq_interior`: boundary-inclusive
  and interior
  finite-`ε` quadratic traffic entropy inequalities.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{1}`, `\label{2}`, `\label{a1}`, `\label{id}`:
  `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_balance`.
* `\label{eep}`, `\label{dr}`, `\label{VW}`, `\label{ee5}`, `\label{JJ}`, `\label{J22}`,
  `\label{J222}`, `\label{J23}`, `\label{J34}`:
  `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq`,
  `Papers.«arxiv-2011.05430».nonlocalTraffic_convex_entropy_ineq_interior`,
  `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq`,
  `Papers.«arxiv-2011.05430».nonlocalTraffic_quadratic_entropy_ineq_interior`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

section EntropyBalance

private lemma hasDerivAt_convexAuxPotentialW {v η : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hη : ContDiff ℝ 1 η) (s : ℝ) :
    HasDerivAt (convexAuxPotentialW v η) (convexLegendreDefect η s * deriv v s) s := by
  have hc : Continuous (fun r : ℝ ↦ convexLegendreDefect η r * deriv v r) :=
    ((continuous_id.mul (hη.continuous_deriv le_rfl)).sub hη.continuous).mul
      (hv.continuous_deriv le_rfl)
  rw [convexAuxPotentialW_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt

private lemma slice_convexAuxPotentialW_ibp {ε ρJam : ℝ} (hε : 0 < ε) (hρJam : 0 < ρJam)
    {v η : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hη : ContDiff ℝ 1 η)
    {f ψ : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_range : ∀ᵐ x ∂volume, f x ∈ Set.Icc 0 ρJam)
    (hψ : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x : ℝ, convexAuxPotentialW v η (nonlocalTrafficAvg ε f x) * deriv ψ x =
      -∫ x : ℝ, convexLegendreDefect η (nonlocalTrafficAvg ε f x) *
        deriv v (nonlocalTrafficAvg ε f x) *
        (ε⁻¹ * (nonlocalTrafficAvg ε f x - f x)) * ψ x := by
  let q := nonlocalTrafficAvg ε f
  let W : ℝ → ℝ := convexAuxPotentialW v η
  let Lq : ℝ≥0 := ⟨2 * ρJam / ε, div_nonneg (mul_nonneg zero_le_two hρJam.le) hε.le⟩
  have hf_bd : ∀ᵐ y ∂volume, |f y| ≤ ρJam :=
    hf_range.mono fun _ hy ↦ abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hLq : LipschitzWith Lq q := lipschitzWith_nonlocalTrafficAvg hε hρJam.le hf_meas hf_bd
  have hq_mem : ∀ x, q x ∈ Set.Icc 0 ρJam := nonlocalTrafficAvg_mem_Icc hε hf_meas hf_range
  have hW_cd : ContDiff ℝ 1 W := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη s).differentiableAt,
      (show deriv W = fun s ↦ convexLegendreDefect η s * deriv v s from
        funext fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη s).deriv) ▸
          ((continuous_id.mul (hη.continuous_deriv le_rfl)).sub hη.continuous).mul
            (hv.continuous_deriv le_rfl)⟩
  obtain ⟨Lw, hLw⟩ := exists_lipschitzOnWith_of_contDiff hW_cd 0 ρJam
  have hWq_lip : LipschitzWith (Lw * Lq) (fun x ↦ W (q x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      calc dist (W (q x)) (W (q y))
          ≤ (Lw : ℝ) * dist (q x) (q y) := hLw.dist_le_mul (q x) (hq_mem x) (q y) (hq_mem y)
        _ ≤ (Lw : ℝ) * ((Lq : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left (hLq.dist_le_mul x y) (NNReal.coe_nonneg Lw)
        _ = ↑(Lw * Lq) * dist x y := by push_cast; ring
  obtain ⟨Rψ, hRψ⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ := max Rψ 0 + 1
  have hψ_out : ∀ x ∉ Set.Ioo (-R₀) R₀, ψ x = 0 ∧ deriv ψ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ψ := fun hm ↦ by
      have hb := hRψ hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
      have hx_ge : R₀ ≤ |x| := le_of_not_gt fun hlt ↦ hx (abs_lt.mp hlt)
      dsimp only [R₀] at hx_ge; linarith [le_max_left Rψ 0]
    exact ⟨eq_zero_of_notMem_tsupport hnot, deriv_eq_zero_of_notMem_tsupport hnot⟩
  let G : ℝ → ℝ := fun x ↦ W (q x) * ψ x
  let G' : ℝ → ℝ := fun x ↦
    convexLegendreDefect η (q x) * deriv v (q x) * (ε⁻¹ * (q x - f x)) * ψ x +
      W (q x) * deriv ψ x
  obtain ⟨LG, hLG⟩ := exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
    ⟨Lw * Lq, hWq_lip.lipschitzOnWith⟩ (exists_lipschitzOnWith_of_contDiff hψ (-R₀) R₀)
  obtain ⟨hi_G', hG'_zero⟩ := integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt
    (G := G) (G' := G') (by dsimp only [R₀]; positivity) hLG
    (by dsimp only [G]; rw [(hψ_out (-R₀) (by simp)).1, mul_zero])
    (by dsimp only [G]; rw [(hψ_out R₀ (by simp)).1, mul_zero])
    (fun x hx ↦ by
      have hx' : x ∉ Set.Ioo (-R₀) R₀ := fun hm ↦ hx ⟨hm.1, hm.2.le⟩
      dsimp only [G']; rw [(hψ_out x hx').1, (hψ_out x hx').2]; ring)
    ((ae_hasDerivAt_nonlocalTrafficAvg hε hf_meas hf_bd).mono fun x hx _ ↦ by
      have hd1 := (hasDerivAt_convexAuxPotentialW hv hη (q x)).comp x hx
      exact (hd1.fun_mul (hψ.differentiable one_ne_zero x).hasDerivAt).congr_deriv
        (by dsimp only [G', W, Function.comp_def]))
  have hi_t2 : Integrable (fun x ↦ W (q x) * deriv ψ x) volume :=
    ((hW_cd.continuous.comp hLq.continuous).mul
      (hψ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hψ_cs.deriv.mul_left
  have hi_t1 : Integrable
      (fun x ↦ convexLegendreDefect η (q x) * deriv v (q x) * (ε⁻¹ * (q x - f x)) * ψ x)
      volume := by
    refine (hi_G'.sub hi_t2).congr (Eventually.of_forall fun x ↦ ?_)
    change G' x - W (q x) * deriv ψ x = _
    dsimp only [G']; ring
  have hadd := integral_add hi_t1 hi_t2
  change ∫ x : ℝ, G' x = _ at hadd
  linarith

/-- Exact finite-`ε` distributional entropy balance for any weak nonlocal traffic solution `ρ`,
any $C^1$ velocity `v`, and any $C^2$ entropy `η`:
`∫ η(ρ₀) φ(0, ·) + ∬_{(0,+∞)×ℝ} [η(ρ) ∂_t φ + convexTrafficEntropyFlux v η (ρ) ∂_x φ] =
  ∬_{(0,+∞)×ℝ} [(η(ρ) * (v(ρ) - v(q_ε)) + W_η(ρ) - W_η(q_ε)) ∂_x φ +
    (convexLegendreDefect η (ρ) - convexLegendreDefect η (q_ε)) * v'(q_ε) *
      (ε⁻¹ (q_ε - ρ)) φ]`. -/
theorem nonlocalTraffic_convex_entropy_balance {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {ρ : ℝ → ℝ → ℝ}
    (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
            (convexAuxPotentialW v η (ρ p.1 p.2) -
              convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
            deriv (fun y ↦ φ (p.1, y)) p.2 +
          (convexLegendreDefect η (ρ p.1 p.2) -
              convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
            deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hren := nonlocalTraffic_renormalized_transport_eq hρJam hv hsol hρ₀_meas hρ₀_range
    hρ_range hη1 hφ hsupp
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hvol_Ω : volume.restrict Ω = μ_t.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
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
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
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
  have hW_c : Continuous (convexAuxPotentialW v η) :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη1 s).differentiableAt,
      (show deriv (convexAuxPotentialW v η) = fun s ↦ convexLegendreDefect η s * deriv v s from
        funext fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη1 s).deriv) ▸
          ((continuous_id.mul (hη1.continuous_deriv le_rfl)).sub hη1.continuous).mul
            (hv.continuous_deriv le_rfl)⟩ |>.continuous
  have hψ_c : Continuous (convexTrafficEntropyFlux v η) := by
    rw [show convexTrafficEntropyFlux v η =
        fun r ↦ v r * η r - v 0 * η 0 + convexAuxPotentialW v η r from
      funext (convexTrafficEntropyFlux_eq hv hη)]
    exact ((hv.continuous.mul hη1.continuous).sub continuous_const).add hW_c
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη1.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdη, hMdη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη1.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hv.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdv, hMdv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hW_c.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hψ_c.continuousOn (s := Set.Icc 0 ρJam)
  -- Integrability of each component on Ω
  have hi_dt : IntegrableOn
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := Mη)
      (hη1.continuous.comp_aestronglyMeasurable hρ_Ω_meas)
      (hρ_Ω_range.mono fun _ hp ↦ hMη _ hp) hdt_c hdt_cs
  have hi_ψ : IntegrableOn
      (fun p : ℝ × ℝ ↦ convexTrafficEntropyFlux v η (ρ p.1 p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := Mψ)
      (hψ_c.comp_aestronglyMeasurable hρ_Ω_meas)
      (hρ_Ω_range.mono fun _ hp ↦ hMψ _ hp) hdx_c hdx_cs
  have hi_ηv_q : IntegrableOn
      (fun p : ℝ × ℝ ↦ η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := max Mη 0 * max Mv 0)
      ((hη1.continuous.comp_aestronglyMeasurable hρ_Ω_meas).mul
        (hv.continuous.comp_aestronglyMeasurable hq_Ω_meas))
      ((hρ_Ω_range.and hq_Ω_range).mono fun _ ⟨hpρ, hpq⟩ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hMη _ hpρ).trans (le_max_left Mη 0))
          ((hMv _ hpq).trans (le_max_left Mv 0)) (norm_nonneg _) (le_max_right Mη 0))
      hdx_c hdx_cs
  have hi_Wq : IntegrableOn
      (fun p : ℝ × ℝ ↦ convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := MW)
      (hW_c.comp_aestronglyMeasurable hq_Ω_meas)
      (hq_Ω_range.mono fun _ hpq ↦ hMW _ hpq) hdx_c hdx_cs
  have hi_v0η0 : IntegrableOn
      (fun p : ℝ × ℝ ↦ (v 0 * η 0) * deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := ‖v 0 * η 0‖)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ le_rfl) hdx_c hdx_cs
  have h_v0η0_zero : ∫ p in Ω, (v 0 * η 0) * deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
    have hi_p : Integrable (fun p : ℝ × ℝ ↦ (v 0 * η 0) * deriv (fun y ↦ φ (p.1, y)) p.2)
        (μ_t.prod volume) := by rw [← hvol_Ω]; exact hi_v0η0
    rw [hvol_Ω, integral_prod _ hi_p]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [integral_const_mul]
    obtain ⟨Rφ, hRφ⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let R₀ := max Rφ 0 + 1
    have hψ_cd : ContDiff ℝ 1 (fun y : ℝ ↦ φ (t, y)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hψ_out : ∀ y ∉ Set.Ioo (-R₀) R₀, φ (t, y) = 0 ∧ deriv (fun r ↦ φ (t, r)) y = 0 :=
      fun y hy ↦ by
        have hnot : (t, y) ∉ tsupport φ := fun hm ↦ by
          have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
          have hy_ge : R₀ ≤ |y| := le_of_not_gt fun hlt ↦ hy (abs_lt.mp hlt)
          dsimp only [R₀] at hy_ge; linarith [(le_max_right |t| |y|).trans hb, le_max_left Rφ 0]
        refine ⟨eq_zero_of_notMem_tsupport hnot, ?_⟩
        rw [deriv_snd_eq_fderiv hφ (t, y), fderiv_eq_zero_of_notMem_tsupport hnot]; simp
    obtain ⟨LG, hLG⟩ := exists_lipschitzOnWith_of_contDiff hψ_cd (-R₀) R₀
    obtain ⟨_, h0⟩ := integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt
      (G := fun y ↦ φ (t, y)) (G' := fun y ↦ deriv (fun r ↦ φ (t, r)) y)
      (by dsimp only [R₀]; positivity) hLG (hψ_out (-R₀) (by simp)).1 (hψ_out R₀ (by simp)).1
      (fun y hy ↦ (hψ_out y (fun hm ↦ hy ⟨hm.1, hm.2.le⟩)).2)
      (Eventually.of_forall fun y _ ↦ (hψ_cd.differentiable one_ne_zero y).hasDerivAt)
    rw [h0, mul_zero]
  let C_src : ℝ := (max Mη 0 + ρJam * max Mdη 0) * max Mdv 0 * (ε⁻¹ * (2 * ρJam))
  have hi_src_ρ : IntegrableOn
      (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := C_src)
      ((((hη1.continuous.comp_aestronglyMeasurable hρ_Ω_meas).sub
        (hρ_Ω_meas.mul ((hη1.continuous_deriv le_rfl).comp_aestronglyMeasurable hρ_Ω_meas))).mul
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
  have hi_src_q : IntegrableOn
      (fun p : ℝ × ℝ ↦ convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := C_src)
      (((((hq_Ω_meas.mul ((hη1.continuous_deriv le_rfl).comp_aestronglyMeasurable hq_Ω_meas)).sub
        (hη1.continuous.comp_aestronglyMeasurable hq_Ω_meas)).mul
        ((hv.continuous_deriv le_rfl).comp_aestronglyMeasurable hq_Ω_meas)).mul
        ((hq_Ω_meas.sub hρ_Ω_meas).const_mul ε⁻¹)))
      ((hρ_Ω_range.and hq_Ω_range).mono fun p ⟨hpρ, hpq⟩ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
        have hb1 : ‖convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)‖ ≤
            max Mη 0 + ρJam * max Mdη 0 := by
          rw [convexLegendreDefect_apply]
          refine (norm_sub_le _ _).trans (by
            rw [add_comm]; refine add_le_add ((hMη _ hpq).trans (le_max_left Mη 0)) ?_
            rw [norm_mul, Real.norm_of_nonneg hpq.1]
            exact mul_le_mul hpq.2 ((hMdη _ hpq).trans (le_max_left Mdη 0))
              (norm_nonneg _) hρJam.le)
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
  -- Apply slicewise W_η(q) IBP and integrate over t > 0
  have hWq_ibp : ∫ p in Ω, convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
      deriv (fun y ↦ φ (p.1, y)) p.2 =
      -∫ p in Ω, convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p := by
    have hi_Wq_p : Integrable (fun p : ℝ × ℝ ↦
        convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) (μ_t.prod volume) := by rw [← hvol_Ω]; exact hi_Wq
    have hi_sq_p : Integrable (fun p : ℝ × ℝ ↦
        convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) (μ_t.prod volume) := by
      rw [← hvol_Ω]; exact hi_src_q
    rw [hvol_Ω, integral_prod _ hi_Wq_p, integral_prod _ hi_sq_p, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    obtain ⟨Rφ, hRφ⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let R := max Rφ 0 + 1
    have hψ_cs : HasCompactSupport (fun y : ℝ ↦ φ (t, y)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun y hy ↦ by
          by_contra hnot; apply hy
          have hnot' : (t, y) ∉ tsupport φ := fun hm ↦ by
            have hb := hRφ hm; rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
            have hy_gt : R < |y| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
            dsimp only [R] at hy_gt; linarith [(le_max_right |t| |y|).trans hb, le_max_left Rφ 0]
          exact eq_zero_of_notMem_tsupport hnot'
    exact slice_convexAuxPotentialW_ibp hsol.ε_pos hρJam hv hη1
      (hsol.locallyIntegrable ht.out.le).aestronglyMeasurable (hρ_range t ht.out.le)
      (hφ.comp (contDiff_const.prodMk contDiff_id)) hψ_cs
  -- Combine algebraic flux identity ψ_η(ρ) = v(ρ) η(ρ) - v 0 η 0 + W_η(ρ) with hren and hWq_ibp
  have hi_rem : IntegrableOn
      (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
        (convexAuxPotentialW v η (ρ p.1 p.2) -
          convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume := by
    refine (((hi_ψ.add hi_v0η0).sub hi_ηv_q).sub hi_Wq).congr (Eventually.of_forall fun p ↦ ?_)
    change (convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2 +
        (v 0 * η 0) * deriv (fun y ↦ φ (p.1, y)) p.2 -
        η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) -
      convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2 = _
    rw [convexTrafficEntropyFlux_eq hv hη]; ring
  have hflux_alg : ∫ p in Ω, convexTrafficEntropyFlux v η (ρ p.1 p.2) *
      deriv (fun y ↦ φ (p.1, y)) p.2 =
      (∫ p in Ω, η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2) +
        (∫ p in Ω, (η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
          (convexAuxPotentialW v η (ρ p.1 p.2) -
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) +
        ∫ p in Ω, convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2 := by
    have ha1 := integral_add hi_ηv_q hi_rem
    have ha2 := integral_add (hi_ηv_q.add hi_rem) hi_Wq
    have hs := integral_sub ((hi_ηv_q.add hi_rem).add hi_Wq) hi_v0η0
    have heq : ∫ p in Ω, convexTrafficEntropyFlux v η (ρ p.1 p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2 =
        ∫ p in Ω, (((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv (fun y ↦ φ (q.1, y)) q.2) +
          (fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
              (convexAuxPotentialW v η (ρ q.1 q.2) -
                convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
            deriv (fun y ↦ φ (q.1, y)) q.2)) +
          (fun q : ℝ × ℝ ↦ convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv (fun y ↦ φ (q.1, y)) q.2) -
          (fun q : ℝ × ℝ ↦ (v 0 * η 0) * deriv (fun y ↦ φ (q.1, y)) q.2)) p :=
      setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ by
        change convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2 =
          (η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
              deriv (fun y ↦ φ (p.1, y)) p.2 +
            (η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
              (convexAuxPotentialW v η (ρ p.1 p.2) -
                convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
              deriv (fun y ↦ φ (p.1, y)) p.2) +
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
              deriv (fun y ↦ φ (p.1, y)) p.2 -
            (v 0 * η 0) * deriv (fun y ↦ φ (p.1, y)) p.2
        rw [convexTrafficEntropyFlux_eq hv hη]; ring
    have hs1 : (∫ a in Ω, (((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv (fun y ↦ φ (q.1, y)) q.2) +
        (fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
            (convexAuxPotentialW v η (ρ q.1 q.2) -
              convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
          deriv (fun y ↦ φ (q.1, y)) q.2)) +
        (fun q : ℝ × ℝ ↦ convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv (fun y ↦ φ (q.1, y)) q.2) -
        (fun q : ℝ × ℝ ↦ (v 0 * η 0) * deriv (fun y ↦ φ (q.1, y)) q.2)) a) =
        (∫ a in Ω, (((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv (fun y ↦ φ (q.1, y)) q.2) +
          (fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
              (convexAuxPotentialW v η (ρ q.1 q.2) -
                convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
            deriv (fun y ↦ φ (q.1, y)) q.2)) +
          (fun q : ℝ × ℝ ↦ convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv (fun y ↦ φ (q.1, y)) q.2)) a) -
        ∫ a in Ω, (v 0 * η 0) * deriv (fun y ↦ φ (a.1, y)) a.2 := hs
    have ha1' : (∫ a in Ω, ((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv (fun y ↦ φ (q.1, y)) q.2) +
        fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
          (convexAuxPotentialW v η (ρ q.1 q.2) -
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
          deriv (fun y ↦ φ (q.1, y)) q.2) a) =
        (∫ p in Ω, η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) +
        ∫ p in Ω, (η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
          (convexAuxPotentialW v η (ρ p.1 p.2) -
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2 := ha1
    have ha2' : (∫ a in Ω, (((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv (fun y ↦ φ (q.1, y)) q.2) +
        fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
          (convexAuxPotentialW v η (ρ q.1 q.2) -
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
          deriv (fun y ↦ φ (q.1, y)) q.2) +
        fun q : ℝ × ℝ ↦ convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv (fun y ↦ φ (q.1, y)) q.2) a) =
        (∫ a in Ω, ((fun q : ℝ × ℝ ↦ η (ρ q.1 q.2) * v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv (fun y ↦ φ (q.1, y)) q.2) +
          fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) * (v (ρ q.1 q.2) - v (nonlocalTrafficAvg ε (ρ q.1) q.2)) +
            (convexAuxPotentialW v η (ρ q.1 q.2) -
              convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ q.1) q.2))) *
            deriv (fun y ↦ φ (q.1, y)) q.2) a) +
        ∫ p in Ω, convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2 := ha2
    rw [heq, hs1, ha2', ha1', h_v0η0_zero, sub_zero]
  have hi_dt_ηvq := integral_add hi_dt hi_ηv_q
  have hi_dt_ψ := integral_add hi_dt hi_ψ
  have hi_diss : IntegrableOn
      (fun p : ℝ × ℝ ↦ (convexLegendreDefect η (ρ p.1 p.2) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) Ω volume := by
    refine (hi_src_ρ.neg.sub hi_src_q).congr (Eventually.of_forall fun p ↦ ?_)
    change -((η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) -
      convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p =
      (convexLegendreDefect η (ρ p.1 p.2) -
        convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p
    rw [convexLegendreDefect_apply, convexLegendreDefect_apply]; ring
  have h_diss_eq : (∫ p in Ω, (convexLegendreDefect η (ρ p.1 p.2) -
        convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
      deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
      (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) =
      -(∫ p in Ω, (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) -
        ∫ p in Ω, convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p := by
    have hs := integral_sub hi_src_ρ.neg hi_src_q
    have hn := integral_neg (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
      deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
      (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) (μ := volume.restrict Ω)
    have heq : (∫ p in Ω, (convexLegendreDefect η (ρ p.1 p.2) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) =
        ∫ p in Ω, ((-fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) - ρ q.1 q.2 * deriv η (ρ q.1 q.2)) *
            deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) -
          fun q : ℝ × ℝ ↦ convexLegendreDefect η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) p :=
      setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ by
        change (convexLegendreDefect η (ρ p.1 p.2) -
            convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p =
          -((η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
            deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
            (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p
        rw [convexLegendreDefect_apply, convexLegendreDefect_apply]; ring
    have hs1 : (∫ a in Ω, ((-fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) - ρ q.1 q.2 * deriv η (ρ q.1 q.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) -
        fun q : ℝ × ℝ ↦ convexLegendreDefect η (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) a) =
        (∫ a in Ω, (-fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) - ρ q.1 q.2 * deriv η (ρ q.1 q.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) a) -
        ∫ a in Ω, convexLegendreDefect η (nonlocalTrafficAvg ε (ρ a.1) a.2) *
          deriv v (nonlocalTrafficAvg ε (ρ a.1) a.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ a.1) a.2 - ρ a.1 a.2)) * φ a := hs
    have hn1 : (∫ a in Ω, (-fun q : ℝ × ℝ ↦ (η (ρ q.1 q.2) - ρ q.1 q.2 * deriv η (ρ q.1 q.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ q.1) q.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ q.1) q.2 - ρ q.1 q.2)) * φ q) a) =
        -∫ p in Ω, (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
          deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p := hn
    rw [heq, hs1, hn1]
  have h_rhs_add := integral_add hi_rem hi_diss
  change (∫ p in Ω, (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        deriv (fun y ↦ φ (p.1, y)) p.2)) = _ at hi_dt_ηvq
  change (∫ p in Ω, (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) = _ at hi_dt_ψ
  change (∫ p in Ω, ((η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
      (convexAuxPotentialW v η (ρ p.1 p.2) -
        convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
      deriv (fun y ↦ φ (p.1, y)) p.2 +
      (convexLegendreDefect η (ρ p.1 p.2) -
        convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
      deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
      (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p)) = _ at h_rhs_add
  change (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      ∫ p in Ω, (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        η (ρ p.1 p.2) * v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) =
      -∫ p in Ω, (η (ρ p.1 p.2) - ρ p.1 p.2 * deriv η (ρ p.1 p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p at hren
  linarith

/-- Finite-`ε` boundary-inclusive distributional entropy dissipation inequality for any weak
nonlocal traffic solution `ρ`, any $C^1$ decreasing velocity `v` (`deriv v ≤ 0` on `[0, ρJam]`),
and any $C^2$ entropy `η` convex on `[0, +∞)` (`0 ≤ η''` on `[0, +∞)`). -/
theorem nonlocalTraffic_convex_entropy_ineq {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv' : ∀ s ∈ Set.Icc 0 ρJam, deriv v s ≤ 0)
    {ρ : ℝ → ℝ → ℝ} (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv η) s)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
            (convexAuxPotentialW v η (ρ p.1 p.2) -
              convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) ≤
      (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hbal := nonlocalTraffic_convex_entropy_balance hρJam hv hsol hρ₀_meas hρ₀_range
    hρ_range hη hφ hsupp
  rw [hbal]
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hmono : MonotoneOn (convexLegendreDefect η) (Set.Ici 0) :=
    monotoneOn_convexLegendreDefect_Ici hη hη''
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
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
  have hW_c : Continuous (convexAuxPotentialW v η) :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη1 s).differentiableAt,
      (show deriv (convexAuxPotentialW v η) = fun s ↦ convexLegendreDefect η s * deriv v s from
        funext fun s ↦ (hasDerivAt_convexAuxPotentialW hv hη1 s).deriv) ▸
          ((continuous_id.mul (hη1.continuous_deriv le_rfl)).sub hη1.continuous).mul
            (hv.continuous_deriv le_rfl)⟩ |>.continuous
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
  have hdx_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
        rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη1.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdη, hMdη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη1.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hv.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mdv, hMdv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hW_c.continuousOn (s := Set.Icc 0 ρJam)
  have hi_rem : IntegrableOn
      (fun p : ℝ × ℝ ↦ (η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
        (convexAuxPotentialW v η (ρ p.1 p.2) -
          convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
        deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    integrableOn_mul_of_ae_bound_cs (C := 2 * max Mη 0 * max Mv 0 + 2 * max MW 0)
      (((hη1.continuous.comp_aestronglyMeasurable hρ_Ω_meas).mul
        ((hv.continuous.comp_aestronglyMeasurable hρ_Ω_meas).sub
          (hv.continuous.comp_aestronglyMeasurable hq_Ω_meas))).add
        ((hW_c.comp_aestronglyMeasurable hρ_Ω_meas).sub
          (hW_c.comp_aestronglyMeasurable hq_Ω_meas)))
      ((hρ_Ω_range.and hq_Ω_range).mono fun p ⟨hpρ, hpq⟩ ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2))| ≤
            2 * max Mη 0 * max Mv 0 := by
          rw [abs_mul]
          have h1a : |η (ρ p.1 p.2)| ≤ max Mη 0 :=
            (Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)
          have h1b : |v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)| ≤ 2 * max Mv 0 :=
            (abs_sub _ _).trans (by
              linarith [(Real.norm_eq_abs _ ▸ hMv _ hpρ).trans (le_max_left Mv 0),
                (Real.norm_eq_abs _ ▸ hMv _ hpq).trans (le_max_left Mv 0)])
          calc |η (ρ p.1 p.2)| * |v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)|
              ≤ max Mη 0 * (2 * max Mv 0) :=
                mul_le_mul h1a h1b (abs_nonneg _) (le_max_right Mη 0)
            _ = 2 * max Mη 0 * max Mv 0 := by ring
        have h2 : |convexAuxPotentialW v η (ρ p.1 p.2) -
            convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2)| ≤ 2 * max MW 0 :=
          (abs_sub _ _).trans (by
            linarith [(Real.norm_eq_abs _ ▸ hMW _ hpρ).trans (le_max_left MW 0),
              (Real.norm_eq_abs _ ▸ hMW _ hpq).trans (le_max_left MW 0)])
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
      hdx_c hdx_cs
  have hi_diss : IntegrableOn
      (fun p : ℝ × ℝ ↦ (convexLegendreDefect η (ρ p.1 p.2) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
        (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p) Ω volume :=
    integrableOn_mul_of_ae_bound_cs
      (C := 2 * (max Mη 0 + ρJam * max Mdη 0) * max Mdv 0 * (ε⁻¹ * (2 * ρJam)))
      (((((hρ_Ω_meas.mul ((hη1.continuous_deriv le_rfl).comp_aestronglyMeasurable hρ_Ω_meas)).sub
        (hη1.continuous.comp_aestronglyMeasurable hρ_Ω_meas)).sub
        ((hq_Ω_meas.mul ((hη1.continuous_deriv le_rfl).comp_aestronglyMeasurable hq_Ω_meas)).sub
          (hη1.continuous.comp_aestronglyMeasurable hq_Ω_meas))).mul
        ((hv.continuous_deriv le_rfl).comp_aestronglyMeasurable hq_Ω_meas)).mul
        ((hq_Ω_meas.sub hρ_Ω_meas).const_mul ε⁻¹))
      ((hρ_Ω_range.and hq_Ω_range).mono fun p ⟨hpρ, hpq⟩ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hsol.ε_pos.le)]
        have hbd : ∀ s ∈ Set.Icc 0 ρJam,
            ‖convexLegendreDefect η s‖ ≤ max Mη 0 + ρJam * max Mdη 0 := fun s hs ↦ by
          rw [convexLegendreDefect_apply]
          refine (norm_sub_le _ _).trans (by
            rw [add_comm]; refine add_le_add ((hMη _ hs).trans (le_max_left Mη 0)) ?_
            rw [norm_mul, Real.norm_of_nonneg hs.1]
            exact mul_le_mul hs.2 ((hMdη _ hs).trans (le_max_left Mdη 0))
              (norm_nonneg _) hρJam.le)
        have hb1 : ‖convexLegendreDefect η (ρ p.1 p.2) -
            convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)‖ ≤
            2 * (max Mη 0 + ρJam * max Mdη 0) :=
          (norm_sub_le _ _).trans (by linarith [hbd _ hpρ, hbd _ hpq])
        have hb2 : ‖deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2)‖ ≤ max Mdv 0 :=
          (hMdv _ hpq).trans (le_max_left Mdv 0)
        have hb3 : ‖nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2‖ ≤ 2 * ρJam := by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [hpq.1, hpρ.2], by linarith [hpq.2, hpρ.1]⟩
        exact mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _)
          (mul_nonneg zero_le_two (add_nonneg (le_max_right Mη 0)
            (mul_nonneg hρJam.le (le_max_right Mdη 0)))))
          (mul_le_mul_of_nonneg_left hb3 (inv_nonneg.mpr hsol.ε_pos.le))
          (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (norm_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two (add_nonneg (le_max_right Mη 0)
            (mul_nonneg hρJam.le (le_max_right Mdη 0)))) (le_max_right Mdv 0)))
      hφ.continuous hsupp
  rw [integral_add hi_rem hi_diss, le_add_iff_nonneg_right]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  filter_upwards [hρ_Ω_range, hq_Ω_range] with p hpρ hpq
  have hprod_nonneg : 0 ≤ (convexLegendreDefect η (ρ p.1 p.2) -
      convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
      (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2) *
      deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) := by
    have hdv := hv' _ hpq
    rcases le_or_gt (ρ p.1 p.2) (nonlocalTrafficAvg ε (ρ p.1) p.2) with hle | hgt
    · have hm : convexLegendreDefect η (ρ p.1 p.2) ≤
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) := hmono hpρ.1 hpq.1 hle
      have h12 : (convexLegendreDefect η (ρ p.1 p.2) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
          (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (sub_nonneg.mpr hle)
      exact mul_nonneg_of_nonpos_of_nonpos h12 hdv
    · have hm : convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2) ≤
          convexLegendreDefect η (ρ p.1 p.2) := hmono hpq.1 hpρ.1 hgt.le
      have h12 : (convexLegendreDefect η (ρ p.1 p.2) -
          convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
          (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (sub_nonpos.mpr hgt.le)
      exact mul_nonneg_of_nonpos_of_nonpos h12 hdv
  have hrewrite : (convexLegendreDefect η (ρ p.1 p.2) -
      convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
      deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2) *
      (ε⁻¹ * (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2)) * φ p =
      ((convexLegendreDefect η (ρ p.1 p.2) -
        convexLegendreDefect η (nonlocalTrafficAvg ε (ρ p.1) p.2)) *
        (nonlocalTrafficAvg ε (ρ p.1) p.2 - ρ p.1 p.2) *
        deriv v (nonlocalTrafficAvg ε (ρ p.1) p.2)) * (ε⁻¹ * φ p) := by ring
  rw [hrewrite]
  exact mul_nonneg hprod_nonneg (mul_nonneg (inv_nonneg.mpr hsol.ε_pos.le) (hφ_nn p))

/-- Interior finite-`ε` distributional entropy dissipation inequality for test functions supported
in `(0, +∞) × ℝ` (`φ(0, ·) = 0`). -/
theorem nonlocalTraffic_convex_entropy_ineq_interior {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv' : ∀ s ∈ Set.Icc 0 ρJam, deriv v s ≤ 0)
    {ρ : ℝ → ℝ → ℝ} (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv η) s)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hsupp_int : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((η (ρ p.1 p.2) * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
            (convexAuxPotentialW v η (ρ p.1 p.2) -
              convexAuxPotentialW v η (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hineq := nonlocalTraffic_convex_entropy_ineq hρJam hv hv' hsol hρ₀_meas hρ₀_range
    hρ_range hη hη'' hφ hsupp hφ_nn
  have h0 : ∫ x : ℝ, η (ρ₀ x) * φ (0, x) = 0 := by
    have hzero : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
      eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (hsupp_int hm).1
    simp [hzero]
  rwa [h0, zero_add] at hineq

/-- Boundary-inclusive finite-`ε` quadratic traffic entropy inequality (`η(ρ) = ρ^2 / 2`,
`ψ = quadraticTrafficEntropyFlux v`, `W = auxPotentialW v`), matching Eqs. (2.8) and (2.9)
in Bressan–Shen (2020) with factor `2` cleared. -/
theorem nonlocalTraffic_quadratic_entropy_ineq {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv' : ∀ s ∈ Set.Icc 0 ρJam, deriv v s ≤ 0)
    {ρ : ℝ → ℝ → ℝ} (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((ρ p.1 p.2 ^ 2 * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
            (auxPotentialW v (ρ p.1 p.2) -
              auxPotentialW v (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) ≤
      2 * ((∫ x : ℝ, quadraticTrafficEntropy (ρ₀ x) * φ (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            quadraticTrafficEntropyFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) := by
  have hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv quadraticTrafficEntropy) s := fun s _ ↦ by
    have hd1 : deriv quadraticTrafficEntropy = id := funext fun r ↦
      (hasDerivAt_quadraticTrafficEntropy r).deriv
    rw [hd1, deriv_id]
    exact zero_le_one
  have hineq := nonlocalTraffic_convex_entropy_ineq hρJam hv hv' hsol hρ₀_meas hρ₀_range hρ_range
    contDiff_quadraticTrafficEntropy hη'' hφ hsupp hφ_nn
  have hlhs : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      ((ρ p.1 p.2 ^ 2 * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
          (auxPotentialW v (ρ p.1 p.2) -
            auxPotentialW v (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
        deriv (fun y ↦ φ (p.1, y)) p.2)) =
      2 * ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((quadraticTrafficEntropy (ρ p.1 p.2) *
            (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
          (convexAuxPotentialW v quadraticTrafficEntropy (ρ p.1 p.2) -
            convexAuxPotentialW v quadraticTrafficEntropy
              (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ ?_
    rw [quadraticTrafficEntropy_apply, convexAuxPotentialW_quadraticTrafficEntropy,
      convexAuxPotentialW_quadraticTrafficEntropy]
    ring
  have hrhs : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        convexTrafficEntropyFlux v quadraticTrafficEntropy (ρ p.1 p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
    setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ by
      rw [convexTrafficEntropyFlux_quadraticTrafficEntropy]
  linarith

/-- Interior finite-`ε` quadratic traffic entropy inequality for test functions supported in
`(0, +∞) × ℝ`. -/
theorem nonlocalTraffic_quadratic_entropy_ineq_interior {ε ρJam : ℝ} (hρJam : 0 < ρJam)
    {v ρ₀ : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv' : ∀ s ∈ Set.Icc 0 ρJam, deriv v s ≤ 0)
    {ρ : ℝ → ℝ → ℝ} (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hsupp_int : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        ((ρ p.1 p.2 ^ 2 * (v (ρ p.1 p.2) - v (nonlocalTrafficAvg ε (ρ p.1) p.2)) +
            (auxPotentialW v (ρ p.1 p.2) -
              auxPotentialW v (nonlocalTrafficAvg ε (ρ p.1) p.2))) *
          deriv (fun y ↦ φ (p.1, y)) p.2) ≤
      2 * ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hineq := nonlocalTraffic_quadratic_entropy_ineq hρJam hv hv' hsol hρ₀_meas hρ₀_range
    hρ_range hφ hsupp hφ_nn
  have h0 : ∫ x : ℝ, quadraticTrafficEntropy (ρ₀ x) * φ (0, x) = 0 := by
    have hzero : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
      eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (hsupp_int hm).1
    simp [hzero]
  rwa [h0, zero_add] at hineq

end EntropyBalance

end Papers.arxiv_2011_05430
