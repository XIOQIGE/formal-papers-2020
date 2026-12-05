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

public import Papers.arxiv_2011_05430.Defs

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary-Inclusive Kružkov Entropy Bridges and Range-Restricted Flux Agreement

Establishes the foundational equivalences for the boundary-inclusive Cauchy entropy solution
predicate `Papers.«arxiv-2011.05430».IsEntropyAdmissibleWeakSolution1D` on $[0, +\infty) \times
\mathbb{R}$:

1. Every boundary-inclusive entropy-admissible weak solution with continuous flux and $L^\infty$
   initial datum satisfies the distributional Cauchy conservation identity
   (`Papers.«arxiv-2011.05430».IsEntropyAdmissibleWeakSolution1D.isWeakCauchySolution1D`).
2. Every global 1D Kružkov entropy solution with $C^1$ flux and $L^\infty$ initial datum satisfies
   the boundary-inclusive entropy inequalities up to $t = 0$ against arbitrary non-negative
   $C_c^1(\mathbb{R}^2)$ test functions
   (`Papers.«arxiv-2011.05430».IsKruzkovEntropySolution1D.isEntropyAdmissibleWeakSolution1D`).
3. Range-restricted flux invariance: if two fluxes agree on $[a, b]$ and $\rho$ takes values in
   $[a, b]$ almost everywhere on $(0, +\infty) \times \mathbb{R}$, then
   `Papers.«arxiv-2011.05430».IsEntropyAdmissibleWeakSolution1D` is equivalent for the two fluxes
   (`Papers.«arxiv-2011.05430».isEntropyAdmissibleWeakSolution1D_congr_on_Icc`).

## Main declarations

* `Papers.«arxiv-2011.05430».IsEntropyAdmissibleWeakSolution1D.isWeakCauchySolution1D`.
* `Papers.«arxiv-2011.05430».IsKruzkovEntropySolution1D.isEntropyAdmissibleWeakSolution1D`.
* `Papers.«arxiv-2011.05430».isEntropyAdmissibleWeakSolution1D_congr_on_Icc`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{a1}`, `\label{id}`, `\label{Claw}`, `\label{s:2}`: Cauchy conservation, Kružkov entropy
  bridge, and $[0, \rho_{\mathrm{jam}}]$ flux invariance.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Section 0: Shared Space-Time Test-Function and Integrability Helpers -/

section Preliminaries

lemma ae_abs_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) :
    ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  have hle : ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]; exact hx
  have hto := ENNReal.toReal_mono hg.eLpNorm_lt_top.ne hle
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg (g x))] using hto

private lemma continuous_deriv_fst_1d {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext (deriv_fst_eq_fderiv hφ)]
  fun_prop

private lemma continuous_deriv_snd_1d {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext (deriv_snd_eq_fderiv hφ)]
  fun_prop

private lemma deriv_fst_zero_outside {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {p : ℝ × ℝ}
    (hp : p ∉ tsupport φ) : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
  rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp

private lemma deriv_snd_zero_outside {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {p : ℝ × ℝ}
    (hp : p ∉ tsupport φ) : deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]; simp

lemma integrable_deriv_fst_1d {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) volume :=
  (continuous_deriv_fst_1d hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp (deriv_fst_zero_outside hφ hnp))

lemma integrable_deriv_snd_1d {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) volume :=
  (continuous_deriv_snd_1d hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp (deriv_snd_zero_outside hφ hnp))

private lemma integrable_slice_zero {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    Integrable (fun x : ℝ ↦ φ (0, x)) volume :=
  (hφ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun x hx ↦ ⟨(0, x), subset_tsupport φ hx, rfl⟩)

lemma integrable_mul_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g ψ : α → ℝ} (hg_m : AEStronglyMeasurable g μ) {C : ℝ} (hg_b : ∀ᵐ x ∂μ, |g x| ≤ C)
    (hψ : Integrable ψ μ) :
    Integrable (fun x ↦ g x * ψ x) μ := by
  refine (hψ.norm.const_mul (max C 0)).mono (hg_m.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [hg_b] with x hx
  rw [norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg (ψ x)))]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left C 0)) (norm_nonneg (ψ x))

private lemma integral_Ioi_prod_deriv_snd_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := (integrable_deriv_snd_1d hφ hsupp).integrableOn
  have hprod : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    change Integrable _ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hi
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  change ∫ p, deriv (fun y ↦ φ (p.1, y)) p.2
      ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = 0
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hprod]
  have hslice : ∀ t : ℝ, ∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x = 0 := fun t ↦
    integral_deriv_eq_zero_of_hasCompactSupport (hφ.comp (contDiff_const.prodMk contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)
  simp only [hslice, integral_zero]

private lemma integral_Ioi_prod_deriv_fst_eq_neg_slice {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun s ↦ φ (s, p.2)) p.1 =
      -∫ x : ℝ, φ (0, x) := by
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := (integrable_deriv_fst_1d hφ hsupp).integrableOn
  have hprod : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    change Integrable _ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hi
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  change ∫ p, deriv (fun s ↦ φ (s, p.2)) p.1
      ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = -∫ x : ℝ, φ (0, x)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod_symm _ hprod]
  have hslice : ∀ x : ℝ, ∫ t in Set.Ioi (0 : ℝ), deriv (fun s ↦ φ (s, x)) t = -φ (0, x) :=
    fun x ↦ by
      have hc : ContinuousWithinAt (fun s ↦ φ (s, x)) (Set.Ici 0) 0 :=
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun s ↦ φ (s, x)) (deriv (fun s ↦ φ (s, x)) t) t := fun t _ ↦
        ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt
      have hint : IntegrableOn (fun t ↦ deriv (fun s ↦ φ (s, x)) t) (Set.Ioi 0) volume := by
        have hcx : Continuous (fun t ↦ deriv (fun s ↦ φ (s, x)) t) :=
          (continuous_deriv_fst_1d hφ).comp (continuous_id.prodMk continuous_const)
        have hcsx : HasCompactSupport (fun t ↦ deriv (fun s ↦ φ (s, x)) t) :=
          HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
            fun t ht ↦ ⟨(t, x), Classical.byContradiction fun hnp ↦
              ht (deriv_fst_zero_outside hφ hnp), rfl⟩
        exact (hcx.integrable_of_hasCompactSupport hcsx).integrableOn
      have htop : Tendsto (fun s ↦ φ (s, x)) atTop (𝓝 0) := by
        have hcs0 : HasCompactSupport (fun s ↦ φ (s, x)) :=
          HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
            fun s hs ↦ ⟨(s, x), subset_tsupport φ hs, rfl⟩
        rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcs0
        exact (hcs0.filter_mono atTop_le_cocompact).tendsto
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint htop
  simp_rw [hslice, integral_neg]

end Preliminaries

/-! ### Section 1: Entropy-Admissible Weak Solutions Imply Weak Cauchy Conservation -/

section WeakCauchyFromEntropy

private lemma weak_eq_of_nonneg_test {f : ℝ → ℝ} (hf : Continuous f) {ρ₀ : ℝ → ℝ}
    (hρ₀ : MemLp ρ₀ ∞ volume) {ρ : ℝ → ℝ → ℝ}
    (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (hnn : ∀ p, 0 ≤ ψ p) :
    (∫ x : ℝ, ρ₀ x * ψ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) = 0 := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B : ℝ := max (eLpNorm ρ₀ ∞ volume).toReal
    (eLpNorm (Function.uncurry ρ) ∞ (volume.restrict D)).toReal
  have hρ₀_b : ∀ᵐ x ∂volume, |ρ₀ x| ≤ B :=
    (ae_abs_le_of_memLp_top hρ₀).mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hρ_b : ∀ᵐ p ∂volume.restrict D, |ρ p.1 p.2| ≤ B :=
    (ae_abs_le_of_memLp_top h.memLp_top).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  have hf_b : ∀ᵐ p ∂volume.restrict D, |f (ρ p.1 p.2)| ≤ Mf :=
    hρ_b.mono fun _ hp ↦ by simpa only [Real.norm_eq_abs] using hMf _ (abs_le.mp hp)
  have hi_0 : Integrable (fun x : ℝ ↦ ψ (0, x)) volume :=
    integrable_slice_zero hψ.continuous hsupp
  have hi_ρ₀ : Integrable (fun x : ℝ ↦ ρ₀ x * ψ (0, x)) volume :=
    integrable_mul_of_ae_abs_le hρ₀.aestronglyMeasurable hρ₀_b hi_0
  have hi_dt : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) D volume :=
    (integrable_deriv_fst_1d hψ hsupp).integrableOn
  have hi_dx : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ (p.1, y)) p.2) D volume :=
    (integrable_deriv_snd_1d hψ hsupp).integrableOn
  have hi_W : IntegrableOn (fun p : ℝ × ℝ ↦
      ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) D volume :=
    (integrable_mul_of_ae_abs_le h.memLp_top.aestronglyMeasurable hρ_b hi_dt).add
      (integrable_mul_of_ae_abs_le h.locallyIntegrableOn_flux.aestronglyMeasurable hf_b hi_dx)
  have hdt_eq := integral_Ioi_prod_deriv_fst_eq_neg_slice hψ hsupp
  have hdx_eq := integral_Ioi_prod_deriv_snd_eq_zero hψ hsupp
  have hge : 0 ≤ (∫ x : ℝ, ρ₀ x * ψ (0, x)) +
      ∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
    have hineq := h.entropy_ineq (-B) hψ hsupp hnn
    have hc0 : (fun x : ℝ ↦ |ρ₀ x - (-B)| * ψ (0, x)) =ᵐ[volume]
        fun x ↦ ρ₀ x * ψ (0, x) + B * ψ (0, x) := by
      filter_upwards [hρ₀_b] with x hx
      rw [abs_of_nonneg (by linarith [(abs_le.mp hx).1])]; ring
    have hcD : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - (-B)| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        kruzkovFlux f (-B) (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) =ᵐ[volume.restrict D]
        fun p ↦ (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) +
          (B * deriv (fun s ↦ ψ (s, p.2)) p.1 - f (-B) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
      filter_upwards [hρ_b] with p hp
      have hle : -B ≤ ρ p.1 p.2 := (abs_le.mp hp).1
      rw [abs_of_nonneg (by linarith), kruzkovFlux_apply]
      simp only [hle, ↓reduceIte]; ring
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ B * deriv (fun s ↦ ψ (s, p.2)) p.1) D volume :=
      hi_dt.const_mul B
    have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ f (-B) * deriv (fun y ↦ ψ (p.1, y)) p.2)
        D volume := hi_dx.const_mul (f (-B))
    have h12 : ∫ p in D, (B * deriv (fun s ↦ ψ (s, p.2)) p.1 -
        f (-B) * deriv (fun y ↦ ψ (p.1, y)) p.2) = -B * ∫ x : ℝ, ψ (0, x) := by
      have hs := (integral_sub h1 h2).symm
      rw [integral_const_mul, integral_const_mul, hdt_eq, hdx_eq] at hs
      simpa only [Pi.sub_apply] using hs.symm.trans (by ring)
    have hW_eq : ∫ p in D, ((ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) +
          (B * deriv (fun s ↦ ψ (s, p.2)) p.1 - f (-B) * deriv (fun y ↦ ψ (p.1, y)) p.2)) =
        (∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2)) +
        ∫ p in D, (B * deriv (fun s ↦ ψ (s, p.2)) p.1 -
          f (-B) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
      exact integral_add hi_W (h1.sub h2)
    rw [integral_congr_ae hc0, integral_add hi_ρ₀ (hi_0.const_mul B), integral_const_mul,
      integral_congr_ae hcD, hW_eq, h12] at hineq
    linarith
  have hle : (∫ x : ℝ, ρ₀ x * ψ (0, x)) +
      ∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) ≤ 0 := by
    have hineq := h.entropy_ineq B hψ hsupp hnn
    have hc0 : (fun x : ℝ ↦ |ρ₀ x - B| * ψ (0, x)) =ᵐ[volume]
        fun x ↦ B * ψ (0, x) - ρ₀ x * ψ (0, x) := by
      filter_upwards [hρ₀_b] with x hx
      rw [abs_of_nonpos (by linarith [(abs_le.mp hx).2])]; ring
    have hcD : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - B| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        kruzkovFlux f B (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) =ᵐ[volume.restrict D]
        fun p ↦ (B * deriv (fun s ↦ ψ (s, p.2)) p.1 + f B * deriv (fun y ↦ ψ (p.1, y)) p.2) -
          (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
            f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
      filter_upwards [hρ_b] with p hp
      have hub : ρ p.1 p.2 ≤ B := (abs_le.mp hp).2
      have hkf : kruzkovFlux f B (ρ p.1 p.2) = f B - f (ρ p.1 p.2) := by
        rw [kruzkovFlux_apply]
        rcases eq_or_lt_of_le hub with heq | hlt
        · rw [heq]; simp
        · simp only [not_le.mpr hlt, ↓reduceIte]
      rw [abs_of_nonpos (by linarith), hkf]; ring
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ B * deriv (fun s ↦ ψ (s, p.2)) p.1) D volume :=
      hi_dt.const_mul B
    have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ f B * deriv (fun y ↦ ψ (p.1, y)) p.2) D volume :=
      hi_dx.const_mul (f B)
    have h12 : ∫ p in D, (B * deriv (fun s ↦ ψ (s, p.2)) p.1 +
        f B * deriv (fun y ↦ ψ (p.1, y)) p.2) = -B * ∫ x : ℝ, ψ (0, x) := by
      have ha := (integral_add h1 h2).symm
      rw [integral_const_mul, integral_const_mul, hdt_eq, hdx_eq] at ha
      simpa only [Pi.add_apply] using ha.symm.trans (by ring)
    have hW_eq : ∫ p in D, ((B * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f B * deriv (fun y ↦ ψ (p.1, y)) p.2) -
          (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
            f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2)) =
        (∫ p in D, (B * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f B * deriv (fun y ↦ ψ (p.1, y)) p.2)) -
        ∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          f (ρ p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
      exact integral_sub (h1.add h2) hi_W
    rw [integral_congr_ae hc0, integral_sub (hi_0.const_mul B) hi_ρ₀, integral_const_mul,
      integral_congr_ae hcD, hW_eq, h12] at hineq
    linarith
  exact le_antisymm hle hge

/-- Every boundary-inclusive Kružkov entropy-admissible weak solution `ρ` for a continuous scalar
flux `f` and $L^\infty(\mathbb{R})$ initial datum `ρ₀` is a distributional weak Cauchy solution
(`IsWeakCauchySolution1D f ρ₀ ρ`). -/
theorem IsEntropyAdmissibleWeakSolution1D.isWeakCauchySolution1D {f : ℝ → ℝ} (hf : Continuous f)
    {ρ₀ : ℝ → ℝ} (hρ₀ : MemLp ρ₀ ∞ volume) {ρ : ℝ → ℝ → ℝ}
    (h : IsEntropyAdmissibleWeakSolution1D f ρ₀ ρ) :
    IsWeakCauchySolution1D f ρ₀ ρ := by
  rw [isWeakCauchySolution1D_iff]
  refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_flux, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨R₁, R₁ + 1, hR₁_pos, by linarith⟩
  have hb1 : ContDiff ℝ 1 (b : ℝ × ℝ → ℝ) := b.contDiff (n := (1 : ℕ∞))
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  let C : ℝ := max M 0
  let ψ₁ : ℝ × ℝ → ℝ := fun p ↦ φ p + C * b p
  let ψ₂ : ℝ × ℝ → ℝ := fun p ↦ C * b p
  have hψ₂_cd : ContDiff ℝ 1 ψ₂ := contDiff_const.mul hb1
  have hψ₁_cd : ContDiff ℝ 1 ψ₁ := hφ.add hψ₂_cd
  have hψ₂_cs : HasCompactSupport ψ₂ := b.hasCompactSupport.mul_left
  have hψ₁_cs : HasCompactSupport ψ₁ := hsupp.add hψ₂_cs
  have hψ₂_nn : ∀ p, 0 ≤ ψ₂ p := fun _ ↦ mul_nonneg (le_max_right M 0) b.nonneg
  have hψ₁_nn : ∀ p, 0 ≤ ψ₁ p := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · have hb_one : b p = 1 := b.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hp))
      have hφ_m : |φ p| ≤ M := by simpa only [Real.norm_eq_abs] using hM p
      have hφ_le : |φ p| ≤ C := hφ_m.trans (le_max_left M 0)
      dsimp only [ψ₁]; rw [hb_one, mul_one]; linarith [(abs_le.mp hφ_le).1]
    · dsimp only [ψ₁]; rw [eq_zero_of_notMem_tsupport hp, zero_add]; exact hψ₂_nn p
  have hW₁ := weak_eq_of_nonneg_test hf hρ₀ h hψ₁_cd hψ₁_cs hψ₁_nn
  have hW₂ := weak_eq_of_nonneg_test hf hρ₀ h hψ₂_cd hψ₂_cs hψ₂_nn
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B : ℝ := max (eLpNorm ρ₀ ∞ volume).toReal
    (eLpNorm (Function.uncurry ρ) ∞ (volume.restrict D)).toReal
  have hρ₀_b : ∀ᵐ x ∂volume, |ρ₀ x| ≤ B :=
    (ae_abs_le_of_memLp_top hρ₀).mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hρ_b : ∀ᵐ p ∂volume.restrict D, |ρ p.1 p.2| ≤ B :=
    (ae_abs_le_of_memLp_top h.memLp_top).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  have hf_b : ∀ᵐ p ∂volume.restrict D, |f (ρ p.1 p.2)| ≤ Mf :=
    hρ_b.mono fun _ hp ↦ by simpa only [Real.norm_eq_abs] using hMf _ (abs_le.mp hp)
  have hi0_1 : Integrable (fun x : ℝ ↦ ρ₀ x * ψ₁ (0, x)) volume :=
    integrable_mul_of_ae_abs_le hρ₀.aestronglyMeasurable hρ₀_b
      (integrable_slice_zero hψ₁_cd.continuous hψ₁_cs)
  have hi0_2 : Integrable (fun x : ℝ ↦ ρ₀ x * ψ₂ (0, x)) volume :=
    integrable_mul_of_ae_abs_le hρ₀.aestronglyMeasurable hρ₀_b
      (integrable_slice_zero hψ₂_cd.continuous hψ₂_cs)
  have hiD : ∀ {η : ℝ × ℝ → ℝ}, ContDiff ℝ 1 η → HasCompactSupport η →
      IntegrableOn (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * deriv (fun s ↦ η (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ η (p.1, y)) p.2) D volume := fun hη hη_cs ↦
    (integrable_mul_of_ae_abs_le h.memLp_top.aestronglyMeasurable hρ_b
      (integrable_deriv_fst_1d hη hη_cs).integrableOn).add
      (integrable_mul_of_ae_abs_le h.locallyIntegrableOn_flux.aestronglyMeasurable hf_b
        (integrable_deriv_snd_1d hη hη_cs).integrableOn)
  have h0_sub : (∫ x : ℝ, ρ₀ x * φ (0, x)) =
      (∫ x : ℝ, ρ₀ x * ψ₁ (0, x)) - ∫ x : ℝ, ρ₀ x * ψ₂ (0, x) := by
    rw [← integral_sub hi0_1 hi0_2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [ψ₁, ψ₂]; ring)
  have hD_sub : (∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) =
      (∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ₁ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ ψ₁ (p.1, y)) p.2)) -
      ∫ p in D, (ρ p.1 p.2 * deriv (fun s ↦ ψ₂ (s, p.2)) p.1 +
        f (ρ p.1 p.2) * deriv (fun y ↦ ψ₂ (p.1, y)) p.2) := by
    rw [← integral_sub (hiD hψ₁_cd hψ₁_cs) (hiD hψ₂_cd hψ₂_cs)]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ ?_
    have hdt : deriv (fun s ↦ ψ₁ (s, p.2)) p.1 =
        deriv (fun s ↦ φ (s, p.2)) p.1 + deriv (fun s ↦ ψ₂ (s, p.2)) p.1 :=
      (((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1).hasDerivAt.add
        ((hψ₂_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable
          one_ne_zero p.1).hasDerivAt).deriv
    have hdx : deriv (fun y ↦ ψ₁ (p.1, y)) p.2 =
        deriv (fun y ↦ φ (p.1, y)) p.2 + deriv (fun y ↦ ψ₂ (p.1, y)) p.2 :=
      (((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2).hasDerivAt.add
        ((hψ₂_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero p.2).hasDerivAt).deriv
    rw [hdt, hdx]; ring
  rw [h0_sub, hD_sub]; linarith

end WeakCauchyFromEntropy

/-! ### Section 2: Bridge from `IsKruzkovEntropySolution1D` to `IsEntropyAdmissibleWeakSolution1D`
-/

section AdmissibleFromKruzkov

private lemma continuousOn_slice_abs_integral {f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) (k : ℝ) {ψ : ℝ × ℝ → ℝ}
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, |u t x - k| * ψ (t, x)) (Set.Ici 0) := by
  intro t₀ ht₀
  let K : Set ℝ := (tsupport ψ).image Prod.snd
  have hK_comp : IsCompact K := hsupp.isCompact.image continuous_snd
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hout : ∀ t : ℝ, ∀ x ∉ K, |u t x - k| * ψ (t, x) = 0 := fun t x hx ↦ by
    rw [eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(t, x), hm, rfl⟩, mul_zero]
  obtain ⟨Mψ, hMψ⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).exists_bound_of_continuousOn
      hψ.continuousOn
  let Cψ : ℝ := max Mψ 0 + 1
  have hCψ_pos : 0 < Cψ := by positivity
  have huc :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).uniformContinuousOn_of_continuous
      hψ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hi_u0 := (hu.locallyIntegrable ht₀).integrableOn_isCompact hK_comp
  have hi_abs0 : IntegrableOn (fun x ↦ |u t₀ x - k|) K volume :=
    (hi_u0.sub (integrableOn_const hK_comp.measure_lt_top.ne)).abs
  let I₀ : ℝ := (∫ x in K, |u t₀ x - k|) + 1
  have hI₀_pos : 0 < I₀ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := huc (ε / (2 * I₀)) (div_pos hε (by positivity))
  have hε2_pos : 0 < ε / (2 * Cψ) := div_pos hε (by positivity)
  have hmem_u : {t | eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (2 * Cψ))} ∈ 𝓝[Set.Ici 0] t₀ :=
    (hu.tendsto_l1 hK_comp ht₀).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε2_pos))
  rw [Metric.mem_nhdsWithin_iff] at hmem_u
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := hmem_u
  refine ⟨min δ_u (min δ_ψ 1), lt_min hδ_u_pos (lt_min hδ_ψ_pos zero_lt_one),
    fun t ht hdist ↦ ?_⟩
  have htu' : eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) <
      ENNReal.ofReal (ε / (2 * Cψ)) :=
    hδ_u ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)), ht⟩
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := by
      simpa only [Real.dist_eq] using hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  have ht_ψ : dist t t₀ < δ_ψ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [Real.dist_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hout t),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hout t₀)]
  have hi_ut := (hu.locallyIntegrable ht).integrableOn_isCompact hK_comp
  have hi_abst : IntegrableOn (fun x ↦ |u t x - k|) K volume :=
    (hi_ut.sub (integrableOn_const hK_comp.measure_lt_top.ne)).abs
  have hi_prod : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ + 1), IntegrableOn (fun x ↦ |u s x - k|) K volume →
      IntegrableOn (fun x ↦ |u s x - k| * ψ (s, x)) K volume := fun s hs hi ↦
    Integrable.mono (hi.norm.const_mul Cψ)
      (hi.aestronglyMeasurable.mul
        (hψ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((ae_restrict_mem hK_meas).mono fun x hx ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hCψ_pos.le (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMψ (s, x) ⟨hs, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0]))
          (norm_nonneg _))
  have hi_t := hi_prod t ⟨ht, ht_le⟩ hi_abst
  have hi_0 := hi_prod t₀ ⟨ht₀, by linarith⟩ hi_abs0
  have hi_diff : IntegrableOn (fun x ↦ |u t x - u t₀ x|) K volume := (hi_ut.sub hi_u0).abs
  have h1_u : ∫ x in K, |u t x - u t₀ x| < ε / (2 * Cψ) := by
    have hu_sub : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume := hi_ut.sub hi_u0
    have h_eq : ENNReal.ofReal (∫ x in K, ‖u t x - u t₀ x‖) =
        eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hu_sub.aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm hu_sub]
    rw [← h_eq] at htu'
    simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_lt_ofReal_iff hε2_pos).mp htu'
  rw [← integral_sub hi_t hi_0, ← Real.norm_eq_abs]
  have hpt : ∀ x ∈ K, ‖|u t x - k| * ψ (t, x) - |u t₀ x - k| * ψ (t₀, x)‖ ≤
      Cψ * |u t x - u t₀ x| + (ε / (2 * I₀)) * |u t₀ x - k| := fun x hx ↦ by
    have hψm : |ψ (t, x)| ≤ Mψ := by
      simpa only [Real.norm_eq_abs] using hMψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩
    have hψt : |ψ (t, x)| ≤ Cψ := hψm.trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0])
    have hψd : |ψ (t, x) - ψ (t₀, x)| ≤ ε / (2 * I₀) := by
      have hd := hδ_ψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩ (t₀, x) ⟨⟨ht₀, by linarith⟩, hx⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt ht_ψ hδ_ψ_pos)
      rw [Real.dist_eq] at hd; exact hd.le
    have hrew : |u t x - k| * ψ (t, x) - |u t₀ x - k| * ψ (t₀, x) =
        (|u t x - k| - |u t₀ x - k|) * ψ (t, x) + |u t₀ x - k| * (ψ (t, x) - ψ (t₀, x)) := by ring
    rw [hrew, Real.norm_eq_abs]
    have hA : |(|u t x - k| - |u t₀ x - k|) * ψ (t, x)| ≤ Cψ * |u t x - u t₀ x| := by
      rw [abs_mul, mul_comm]
      have hsub_eq : |(u t x - k) - (u t₀ x - k)| = |u t x - u t₀ x| := congrArg abs (by ring)
      exact mul_le_mul hψt ((abs_abs_sub_abs_le_abs_sub (u t x - k) (u t₀ x - k)).trans_eq hsub_eq)
        (abs_nonneg _) hCψ_pos.le
    have hB : |(|u t₀ x - k| * (ψ (t, x) - ψ (t₀, x)))| ≤ (ε / (2 * I₀)) * |u t₀ x - k| := by
      rw [abs_mul, abs_abs, mul_comm]; exact mul_le_mul_of_nonneg_right hψd (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  have hbound : ∫ x in K, ‖|u t x - k| * ψ (t, x) - |u t₀ x - k| * ψ (t₀, x)‖ ≤
      Cψ * (∫ x in K, |u t x - u t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |u t₀ x - k| := by
    calc ∫ x in K, ‖|u t x - k| * ψ (t, x) - |u t₀ x - k| * ψ (t₀, x)‖
        ≤ ∫ x in K, (Cψ * |u t x - u t₀ x| + (ε / (2 * I₀)) * |u t₀ x - k|) :=
          setIntegral_mono_on (hi_t.sub hi_0).norm
            ((hi_diff.const_mul Cψ).add (hi_abs0.const_mul (ε / (2 * I₀)))) hK_meas hpt
      _ = Cψ * (∫ x in K, |u t x - u t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |u t₀ x - k| := by
          rw [integral_add (hi_diff.const_mul Cψ) (hi_abs0.const_mul (ε / (2 * I₀))),
            integral_const_mul, integral_const_mul]
  have h1 : Cψ * (∫ x in K, |u t x - u t₀ x|) < ε / 2 :=
    (mul_lt_mul_of_pos_left h1_u hCψ_pos).trans_eq (by field_simp)
  have h2 : (ε / (2 * I₀)) * ∫ x in K, |u t₀ x - k| < ε / 2 := by
    have hlt : ∫ x in K, |u t₀ x - k| < I₀ := by dsimp only [I₀]; linarith
    exact (mul_lt_mul_of_pos_left hlt (div_pos hε (by positivity))).trans_eq (by field_simp)
  exact (norm_integral_le_integral_norm _).trans_lt (by linarith)

private lemma entropy_ineq_up_to_zero_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    (k : ℝ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hnn : ∀ p, 0 ≤ ψ p) :
    0 ≤ (∫ x : ℝ, |u₀ x - k| * ψ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|u p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
          kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  let B : ℝ := (eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal
  have hu_b : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B := ae_abs_le_of_memLp_top hu.memLp_top
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hkf_b : ∀ᵐ p ∂volume.restrict D, |kruzkovFlux f k (u p.1 p.2)| ≤ max Mf 0 + |f k| := by
    filter_upwards [hu_b] with p hp
    have habs : |kruzkovFlux f k (u p.1 p.2)| = |f (u p.1 p.2) - f k| := by
      rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
    have hfp : |f (u p.1 p.2)| ≤ Mf := by simpa only [Real.norm_eq_abs] using hMf _ (abs_le.mp hp)
    rw [habs]
    exact (abs_sub _ _).trans (add_le_add (hfp.trans (le_max_left Mf 0)) le_rfl)
  let H : ℝ × ℝ → ℝ := fun p ↦
    |u p.1 p.2 - k| * deriv (fun s ↦ ψ (s, p.2)) p.1 +
      kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ ψ (p.1, y)) p.2
  have hH_int : IntegrableOn H D volume := by
    have habs_b : ∀ᵐ p ∂volume.restrict D, |(|u p.1 p.2 - k|)| ≤ B + |k| :=
      hu_b.mono fun p hp ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add hp le_rfl)
    exact (integrable_mul_of_ae_abs_le
      (continuous_abs.comp_aestronglyMeasurable
        (hu.memLp_top.aestronglyMeasurable.sub aestronglyMeasurable_const))
      habs_b (integrable_deriv_fst_1d hψ1 hsupp).integrableOn).add
      (integrable_mul_of_ae_abs_le
        ((continuous_kruzkovFlux hf.continuous k).comp_aestronglyMeasurable
          hu.memLp_top.aestronglyMeasurable)
        hkf_b (integrable_deriv_snd_1d hψ1 hsupp).integrableOn)
  let J : ℝ → ℝ := fun t ↦ ∫ x : ℝ, |u t x - k| * ψ (t, x)
  have hJ_cont : ContinuousOn J (Set.Ici 0) :=
    continuousOn_slice_abs_integral hu k hψ.continuous hsupp
  have hJ0 : J 0 = ∫ x : ℝ, |u₀ x - k| * ψ (0, x) :=
    integral_congr_ae (hu.ae_eq_zero.mono fun x hx ↦ by dsimp only; rw [hx])
  let τ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hτ_pos : ∀ m, 0 < τ m := fun m ↦ by dsimp only [τ]; positivity
  have hτ_lim : Tendsto τ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let g : ℕ → ℝ → ℝ := fun m t ↦ (τ m)⁻¹ * deriv α ((t - τ m) / τ m)
  have hg_nn : ∀ m t, 0 ≤ g m t := fun m t ↦
    mul_nonneg (inv_nonneg.mpr (hτ_pos m).le) (hα_d_nn _)
  have hg_zero : ∀ m, ∀ t ∉ Set.Icc (τ m) (2 * τ m), g m t = 0 := fun m t ht ↦ by
    have hnot : (t - τ m) / τ m ∉ tsupport (deriv α) := fun hm ↦ by
      have hoo := hα_ts hm
      rw [Set.mem_Ioo, lt_div_iff₀ (hτ_pos m), div_lt_iff₀ (hτ_pos m)] at hoo
      exact ht ⟨by linarith, by linarith⟩
    simp [g, eq_zero_of_notMem_tsupport hnot]
  have hg_cont : ∀ m, Continuous (g m) := fun m ↦
    continuous_const.mul ((hα1_cd.continuous_deriv le_rfl).comp
      ((continuous_id.sub continuous_const).div_const (τ m)))
  have hg_cs : ∀ m, HasCompactSupport (g m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := τ m) (b := 2 * τ m))
      fun t ht ↦ Classical.byContradiction fun hnt ↦ ht (hg_zero m t hnt)
  have hg_one : ∀ m, ∫ t : ℝ, g m t = 1 := fun m ↦ by
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ α ((s - τ m) / τ m)) (g m t) t := fun t ↦ by
      have hc := (hα1_cd.differentiable one_ne_zero ((t - τ m) / τ m)).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const (τ m)).div_const (τ m))
      exact hc.congr_deriv (by dsimp only [g]; ring)
    have hout : ∀ t ∉ Set.Ioc (τ m) (2 * τ m), g m t = 0 := fun t ht ↦ by
      have hnot : (t - τ m) / τ m ∉ tsupport (deriv α) := fun hm ↦ by
        have hoo := hα_ts hm
        rw [Set.mem_Ioo, lt_div_iff₀ (hτ_pos m), div_lt_iff₀ (hτ_pos m)] at hoo
        exact ht ⟨by linarith, by linarith⟩
      simp [g, eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
      ← intervalIntegral.integral_of_le (by linarith [hτ_pos m]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((hg_cont m).intervalIntegrable _ _)]
    have h1 : (2 * τ m - τ m) / τ m = 1 := by field_simp [(hτ_pos m).ne']; ring
    rw [h1, sub_self, zero_div, hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]
  have hstep : ∀ m : ℕ,
      0 ≤ (∫ t : ℝ, g m t * J t) + ∫ p in D, α ((p.1 - τ m) / τ m) * H p := fun m ↦ by
    let ψm : ℝ × ℝ → ℝ := fun p ↦ α ((p.1 - τ m) / τ m) * ψ p
    have hψm_test : IsNonnegSmoothCompactTestOn D ψm := by
      refine isNonnegSmoothCompactTestOn_iff.mpr ⟨isSmoothCompactTestOn_iff.mpr
        ⟨(hα_cd.comp ((contDiff_fst.sub contDiff_const).div_const (τ m))).mul hψ,
          hsupp.mul_left, fun p hp ↦ ?_⟩,
        fun p ↦ mul_nonneg (hα_01 _).1 (hnn p)⟩
      have hsub : tsupport ψm ⊆ Set.Ici (τ m / 2) ×ˢ Set.univ :=
        closure_minimal (fun q hq ↦ ⟨le_of_not_gt fun hlt ↦ hq (by
          have hle0 : (q.1 - τ m) / τ m ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [hτ_pos m]) (hτ_pos m).le
          simp [ψm, hα0 _ hle0]), trivial⟩) (isClosed_Ici.prod isClosed_univ)
      exact ⟨lt_of_lt_of_le (half_pos (hτ_pos m)) (hsub hp).1, trivial⟩
    have hineq := hu.satisfiesKruzkovEntropy1DOn.entropy_ineq k hψm_test
    have hrew : ∀ p : ℝ × ℝ,
        |u p.1 p.2 - k| * deriv (fun s ↦ ψm (s, p.2)) p.1 +
          kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ ψm (p.1, y)) p.2 =
        g m p.1 * (|u p.1 p.2 - k| * ψ p) + α ((p.1 - τ m) / τ m) * H p := fun p ↦ by
      have hd1 : HasDerivAt (fun s ↦ α ((s - τ m) / τ m)) (g m p.1) p.1 := by
        have hc := (hα1_cd.differentiable one_ne_zero ((p.1 - τ m) / τ m)).hasDerivAt.comp p.1
          (((hasDerivAt_id p.1).sub_const (τ m)).div_const (τ m))
        exact hc.congr_deriv (by dsimp only [g]; ring)
      have hd2 : HasDerivAt (fun s ↦ ψ (s, p.2)) (deriv (fun s ↦ ψ (s, p.2)) p.1) p.1 :=
        ((hψ1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1).hasDerivAt
      have hdt : deriv (fun s ↦ ψm (s, p.2)) p.1 =
          g m p.1 * ψ p + α ((p.1 - τ m) / τ m) * deriv (fun s ↦ ψ (s, p.2)) p.1 :=
        (hd1.mul hd2).deriv
      have hdx : deriv (fun y ↦ ψm (p.1, y)) p.2 =
          α ((p.1 - τ m) / τ m) * deriv (fun y ↦ ψ (p.1, y)) p.2 :=
        (((hψ1.comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero p.2).hasDerivAt.const_mul (α ((p.1 - τ m) / τ m))).deriv
      rw [hdt, hdx]; dsimp only [H]; ring
    have hi_A : IntegrableOn (fun p : ℝ × ℝ ↦ g m p.1 * (|u p.1 p.2 - k| * ψ p)) D volume := by
      have hi_ψ : IntegrableOn ψ D volume :=
        (hψ.continuous.integrable_of_hasCompactSupport hsupp).integrableOn
      obtain ⟨Cg, hCg⟩ := (hg_cs m).exists_bound_of_continuous (hg_cont m)
      have hgb : ∀ᵐ p ∂volume.restrict D, |g m p.1 * (|u p.1 p.2 - k|)| ≤ max Cg 0 * (B + |k|) := by
        filter_upwards [hu_b] with p hp
        have hgp : |g m p.1| ≤ Cg := by simpa only [Real.norm_eq_abs] using hCg p.1
        rw [abs_mul, abs_abs]
        exact mul_le_mul (hgp.trans (le_max_left _ _))
          ((abs_sub _ _).trans (add_le_add hp le_rfl)) (abs_nonneg _) (le_max_right _ _)
      refine (integrable_mul_of_ae_abs_le
        (((hg_cont m).comp continuous_fst).aestronglyMeasurable.mul
          (continuous_abs.comp_aestronglyMeasurable
            (hu.memLp_top.aestronglyMeasurable.sub aestronglyMeasurable_const)))
        hgb hi_ψ).congr (Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Function.uncurry]
          ring)
    have hi_B : IntegrableOn (fun p : ℝ × ℝ ↦ α ((p.1 - τ m) / τ m) * H p) D volume :=
      integrable_mul_of_ae_abs_le
        ((hα_cd.continuous.comp
          ((continuous_fst.sub continuous_const).div_const (τ m))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [abs_of_nonneg (hα_01 _).1]; exact (hα_01 _).2) hH_int
    have hfub : ∫ p in D, g m p.1 * (|u p.1 p.2 - k| * ψ p) = ∫ t : ℝ, g m t * J t := by
      have hprod : (volume : Measure (ℝ × ℝ)).restrict D =
          (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      change ∫ p, g m p.1 * (|u p.1 p.2 - k| * ψ p) ∂volume.restrict D = ∫ t : ℝ, g m t * J t
      rw [hprod, integral_prod _ (hprod ▸ hi_A)]
      have h1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, g m t * (|u t x - k| * ψ (t, x)) =
          ∫ t in Set.Ioi (0 : ℝ), g m t * J t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ integral_const_mul (g m t) _
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        change g m t * J t = 0
        rw [hg_zero m t fun hm ↦ ht (lt_of_lt_of_le (hτ_pos m) hm.1), zero_mul]
    have hineq' : 0 ≤ ∫ p in D, (g m p.1 * (|u p.1 p.2 - k| * ψ p) +
        α ((p.1 - τ m) / τ m) * H p) := by
      refine hineq.trans_eq (setIntegral_congr_fun hD_meas fun p _ ↦ hrew p)
    rwa [integral_add hi_A hi_B, hfub] at hineq'
  have hlim_A : Tendsto (fun m : ℕ ↦ ∫ t : ℝ, g m t * J t) atTop (𝓝 (J 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc0 := hJ_cont 0 le_rfl
    rw [Metric.continuousWithinAt_iff] at hc0
    obtain ⟨δ, hδ_pos, hδ⟩ := hc0 (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hτ_lim (δ / 2) (half_pos hδ_pos)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hτ_lt : 2 * τ m < δ := by
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_pos (hτ_pos m)] at h1
      linarith
    have hg_int : Integrable (g m) volume := (hg_cont m).integrable_of_hasCompactSupport (hg_cs m)
    have hgJ_int : Integrable (fun t ↦ g m t * J t) volume := by
      have hio : IntegrableOn (fun t ↦ g m t * J t) (Set.Icc (τ m) (2 * τ m)) volume :=
        ((hg_cont m).continuousOn.mul
          (hJ_cont.mono fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1, hτ_pos m]))
          ).integrableOn_compact isCompact_Icc
      rw [← integrable_indicator_iff measurableSet_Icc] at hio
      refine hio.congr (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc (τ m) (2 * τ m)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; exact (mul_eq_zero_of_left (hg_zero m t ht) _).symm
    have hdiff_eq : (∫ t : ℝ, g m t * J t) - J 0 = ∫ t : ℝ, g m t * (J t - J 0) := by
      have h0 : J 0 = ∫ t : ℝ, g m t * J 0 := by rw [integral_mul_const, hg_one m, one_mul]
      conv_lhs => rw [h0]
      rw [← integral_sub hgJ_int (hg_int.mul_const (J 0))]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
    have hpt : ∀ t : ℝ, ‖g m t * (J t - J 0)‖ ≤ g m t * (ε / 2) := fun t ↦ by
      by_cases ht : t ∈ Set.Icc (τ m) (2 * τ m)
      · have ht_pos : 0 < t := by linarith [ht.1, hτ_pos m]
        have hmem : t ∈ Set.Ici 0 := Set.mem_Ici.mpr ht_pos.le
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith [ht.2]
        have hd := hδ hmem hdist
        rw [Real.dist_eq] at hd
        rw [norm_mul, Real.norm_of_nonneg (hg_nn m t), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hd.le (hg_nn m t)
      · rw [hg_zero m t ht, zero_mul, norm_zero]
        exact mul_nonneg (le_rfl) (half_pos hε).le
    calc ‖∫ t : ℝ, g m t * (J t - J 0)‖
        ≤ ∫ t : ℝ, ‖g m t * (J t - J 0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, g m t * (ε / 2) :=
          integral_mono ((hgJ_int.sub (hg_int.mul_const (J 0))).norm.congr
            (Eventually.of_forall fun t ↦ congrArg norm
              (show g m t * J t - g m t * J 0 = g m t * (J t - J 0) by ring)))
            (hg_int.mul_const (ε / 2)) hpt
      _ = ε / 2 := by rw [integral_mul_const, hg_one m, one_mul]
      _ < ε := half_lt_self hε
  have hlim_B : Tendsto (fun m : ℕ ↦ ∫ p in D, α ((p.1 - τ m) / τ m) * H p) atTop
      (𝓝 (∫ p in D, H p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖H p‖)
      (fun m ↦ ((hα_cd.continuous.comp
        ((continuous_fst.sub continuous_const).div_const (τ m))).aestronglyMeasurable).mul
        hH_int.aestronglyMeasurable) hH_int.norm
      (fun m ↦ Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hα_01 _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hα_01 _).2) ?_
    filter_upwards [ae_restrict_mem hD_meas] with p hp
    have hp1 : 0 < p.1 := hp.1
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hτ_lim (p.1 / 2) (half_pos hp1)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
    have hlt := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (hτ_pos m)] at hlt
    have hge1 : 1 ≤ (p.1 - τ m) / τ m := (one_le_div (hτ_pos m)).mpr (by linarith)
    dsimp only; rw [hα1 _ hge1, one_mul]
  rw [← hJ0]
  exact ge_of_tendsto (hlim_A.add hlim_B) (Eventually.of_forall hstep)

private lemma exists_smooth_nonneg_approx_c1 {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hnn : ∀ p, 0 ≤ φ p) :
    ∃ (ψ : ℕ → ℝ × ℝ → ℝ) (R C : ℝ),
      0 ≤ C ∧
      (∀ n : ℕ, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧ (∀ p : ℝ × ℝ, 0 ≤ ψ n p) ∧
        tsupport (ψ n) ⊆ Metric.closedBall 0 R ∧
        ∀ p : ℝ × ℝ, |ψ n p| ≤ C ∧ |deriv (fun s ↦ ψ n (s, p.2)) p.1| ≤ C ∧
          |deriv (fun y ↦ ψ n (p.1, y)) p.2| ≤ C) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun n ↦ ψ n p) atTop (𝓝 (φ p))) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun n ↦ deriv (fun s ↦ ψ n (s, p.2)) p.1) atTop
        (𝓝 (deriv (fun s ↦ φ (s, p.2)) p.1))) ∧
      (∀ p : ℝ × ℝ, Tendsto (fun n ↦ deriv (fun y ↦ ψ n (p.1, y)) p.2) atTop
        (𝓝 (deriv (fun y ↦ φ (p.1, y)) p.2))) := by
  let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  let eFun : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    eLin.toContinuousLinearEquivOfBounds 1 1
      (fun p ↦ by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg p)]
        intro i; fin_cases i
        · exact (le_max_left |p.1| |p.2|)
        · exact (le_max_right |p.1| |p.2|))
      (fun f ↦ by
        rw [one_mul, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (norm_le_pi_norm f 0) (norm_le_pi_norm f 1))
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eFun.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he_apply : ∀ p : ℝ × ℝ, (e p) 0 = p.1 ∧ (e p) 1 = p.2 := fun p ↦ by
    change ((EuclideanSpace.equiv (Fin 2) ℝ).symm (eLin p)).ofLp 0 = p.1 ∧
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (eLin p)).ofLp 1 = p.2
    exact ⟨rfl, rfl⟩
  have he_norm : ∀ p : ℝ × ℝ, ‖p‖ ≤ ‖e p‖ := fun p ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : |p.1| ≤ ‖e p‖ := by
      simpa only [Real.norm_eq_abs, (he_apply p).1] using PiLp.norm_apply_le (e p) (0 : Fin 2)
    have h1 : |p.2| ≤ ‖e p‖ := by
      simpa only [Real.norm_eq_abs, (he_apply p).2] using PiLp.norm_apply_le (e p) (1 : Fin 2)
    exact max_le h0 h1
  let φE : EuclideanSpace ℝ (Fin 2) → ℝ := φ ∘ e.symm
  have hφE_cd : ContDiff ℝ 1 φE := hφ.comp e.symm.contDiff
  have hφE_cs : HasCompactSupport φE := hsupp.comp_homeomorph e.toHomeomorph.symm
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hr_le1 : ∀ n, r n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := fun n ↦
    ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  let ψE : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦
    (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φE
  let ψ : ℕ → ℝ × ℝ → ℝ := fun n ↦ ψE n ∘ e
  obtain ⟨R₀, hR₀⟩ := hφE_cs.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R : ℝ := max R₀ 0 + 1
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp (deriv_fst_zero_outside hφ hnp)
      ).exists_bound_of_continuous (continuous_deriv_fst_1d hφ)
  obtain ⟨M₂, hM₂⟩ :=
    (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hp ↦
      Classical.byContradiction fun hnp ↦ hp (deriv_snd_zero_outside hφ hnp)
      ).exists_bound_of_continuous (continuous_deriv_snd_1d hφ)
  let C : ℝ := max 0 (max M₀ (max M₁ M₂))
  have hC_nn : 0 ≤ C := le_max_left _ _
  have hb0 : ∀ q : EuclideanSpace ℝ (Fin 2), |φE q| ≤ C := fun q ↦ by
    have hm0 : |φE q| ≤ M₀ := by
      simpa only [Real.norm_eq_abs, φE, Function.comp_apply] using hM₀ (e.symm q)
    exact hm0.trans ((le_max_left M₀ _).trans (le_max_right 0 _))
  have hb1 : ∀ q : EuclideanSpace ℝ (Fin 2), |fderiv ℝ φE q (e (1, 0))| ≤ C := fun q ↦ by
    have hq : fderiv ℝ φE q (e (1, 0)) = fderiv ℝ φ (e.symm q) (1, 0) := by
      have hc := (hφ.differentiable one_ne_zero (e.symm q)).hasFDerivAt.comp q
        e.symm.toContinuousLinearMap.hasFDerivAt
      have hcomp : φE = φ ∘ e.symm := rfl
      rw [hcomp, hc.fderiv]; rfl
    have hm1 : |fderiv ℝ φ (e.symm q) (1, 0)| ≤ M₁ := by
      simpa only [Real.norm_eq_abs, deriv_fst_eq_fderiv hφ] using hM₁ (e.symm q)
    rw [hq]
    exact hm1.trans (((le_max_left M₁ M₂).trans (le_max_right M₀ _)).trans (le_max_right 0 _))
  have hb2 : ∀ q : EuclideanSpace ℝ (Fin 2), |fderiv ℝ φE q (e (0, 1))| ≤ C := fun q ↦ by
    have hq : fderiv ℝ φE q (e (0, 1)) = fderiv ℝ φ (e.symm q) (0, 1) := by
      have hc := (hφ.differentiable one_ne_zero (e.symm q)).hasFDerivAt.comp q
        e.symm.toContinuousLinearMap.hasFDerivAt
      have hcomp : φE = φ ∘ e.symm := rfl
      rw [hcomp, hc.fderiv]; rfl
    have hm2 : |fderiv ℝ φ (e.symm q) (0, 1)| ≤ M₂ := by
      simpa only [Real.norm_eq_abs, deriv_snd_eq_fderiv hφ] using hM₂ (e.symm q)
    rw [hq]
    exact hm2.trans (((le_max_right M₁ M₂).trans (le_max_right M₀ _)).trans (le_max_right 0 _))
  have hconv_bound : ∀ (n : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous g →
      (∀ q, |g q| ≤ C) → ∀ w,
      |((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) w| ≤ C := by
    intro n g hg_cont hg_b w
    have hint : Integrable (fun q ↦ (b n).normed volume q * g (w - q)) volume :=
      integrable_mul_of_ae_abs_le
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ hg_b (w - q)) (b n).integrable_normed
        |>.congr (Eventually.of_forall fun q ↦ mul_comm _ _)
    change |∫ q, (b n).normed volume q * g (w - q)| ≤ C
    calc |∫ q, (b n).normed volume q * g (w - q)|
        ≤ ∫ q, |(b n).normed volume q * g (w - q)| := abs_integral_le_integral_abs
      _ ≤ ∫ q, (b n).normed volume q * C := by
          refine integral_mono hint.abs ((b n).integrable_normed.mul_const C) fun q ↦ ?_
          rw [abs_mul, abs_of_nonneg ((b n).nonneg_normed q)]
          exact mul_le_mul_of_nonneg_left (hg_b (w - q)) ((b n).nonneg_normed q)
      _ = C := by rw [integral_mul_const, (b n).integral_normed, one_mul]
  have hfderiv_eq : ∀ (n : ℕ) (v w : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (ψE n) w v =
        ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun q ↦ fderiv ℝ φE q v)) w := by
    intro n v w
    have hfd := (hφE_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((b n).integrable_normed (μ := volume)).locallyIntegrable
      hφE_cd w).fderiv
    rw [hfd]
    let ev : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hint := (hφE_cs.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin 2)))
      ((b n).integrable_normed (μ := volume)).locallyIntegrable
      (hφE_cd.continuous_fderiv one_ne_zero) w
    exact (ev.integral_comp_comm hint).symm
  have hψE_cd : ∀ n, ContDiff ℝ ∞ (ψE n) := fun n ↦
    (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((b n).contDiff_normed (n := (⊤ : ℕ∞))) hφE_cd.continuous.locallyIntegrable
  have hψ1_all : ∀ n, ContDiff ℝ 1 (ψ n) := fun n ↦
    ((hψE_cd n).of_le (by simp)).comp e.contDiff
  have h_deriv_comp : ∀ (n : ℕ) (p v : ℝ × ℝ),
      fderiv ℝ (ψ n) p v = fderiv ℝ (ψE n) (e p) (e v) := fun n p v ↦ by
    have hc := (((hψE_cd n).of_le (by simp)).differentiable one_ne_zero (e p)).hasFDerivAt.comp p
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hcomp : ψ n = ψE n ∘ e := rfl
    rw [hcomp, hc.fderiv]
    rfl
  refine ⟨ψ, R, C, hC_nn, fun n ↦ ?_,
    fun p ↦ ContDiffBump.convolution_tendsto_right_of_continuous hr_lim hφE_cd.continuous (e p),
    fun p ↦ ?_, fun p ↦ ?_⟩
  · refine ⟨(hψE_cd n).comp e.contDiff,
      ((b n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        hφE_cs).comp_homeomorph e.toHomeomorph,
      fun p ↦ integral_nonneg fun q ↦ mul_nonneg ((b n).nonneg_normed q) (hnn (e.symm (e p - q))),
      closure_minimal (fun p hp ↦ ?_) Metric.isClosed_closedBall, fun p ↦ ?_⟩
    · by_contra hnp
      refine hp (integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_))
      by_cases hq : q ∈ Function.support ((b n).normed volume)
      · rw [(b n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hq
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnp
        have heq : e p - q ∉ tsupport φE := fun hm ↦ by
          have h1 := hR₀ hm
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          have htr := norm_add_le (e p - q) q
          rw [sub_add_cancel] at htr
          have h_norm_ep : ‖e p‖ ≤ R := by
            dsimp only [R]; linarith [le_max_left R₀ 0, hr_le1 n]
          exact hnp.not_ge ((he_norm p).trans h_norm_ep)
        change (b n).normed volume q * φE (e p - q) = 0
        rw [eq_zero_of_notMem_tsupport heq, mul_zero]
      · rw [Function.notMem_support] at hq
        change (b n).normed volume q * φE (e p - q) = 0
        rw [hq, zero_mul]
    · refine ⟨hconv_bound n hφE_cd.continuous hb0 (e p), ?_, ?_⟩
      · rw [deriv_fst_eq_fderiv (hψ1_all n) p, h_deriv_comp n p (1, 0),
          hfderiv_eq n (e (1, 0)) (e p)]
        exact hconv_bound n
          ((hφE_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) hb1 (e p)
      · rw [deriv_snd_eq_fderiv (hψ1_all n) p, h_deriv_comp n p (0, 1),
          hfderiv_eq n (e (0, 1)) (e p)]
        exact hconv_bound n
          ((hφE_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) hb2 (e p)
  · have heq : ∀ n, deriv (fun s ↦ ψ n (s, p.2)) p.1 =
        ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun q ↦ fderiv ℝ φE q (e (1, 0)))) (e p) := fun n ↦ by
      rw [deriv_fst_eq_fderiv (hψ1_all n) p, h_deriv_comp n p (1, 0), hfderiv_eq n (e (1, 0)) (e p)]
    have hval : fderiv ℝ φE (e p) (e (1, 0)) = deriv (fun s ↦ φ (s, p.2)) p.1 := by
      have hc := (hφ.differentiable one_ne_zero (e.symm (e p))).hasFDerivAt.comp (e p)
        e.symm.toContinuousLinearMap.hasFDerivAt
      have hcomp : φE = φ ∘ e.symm := rfl
      have hce : fderiv ℝ φE (e p) =
          (fderiv ℝ φ p).comp e.symm.toContinuousLinearMap := by
        rw [hcomp, hc.fderiv, e.symm_apply_apply]
      rw [deriv_fst_eq_fderiv hφ p, hce]; rfl
    simp_rw [heq, ← hval]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr_lim
      ((hφE_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) (e p)
  · have heq : ∀ n, deriv (fun y ↦ ψ n (p.1, y)) p.2 =
        ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun q ↦ fderiv ℝ φE q (e (0, 1)))) (e p) := fun n ↦ by
      rw [deriv_snd_eq_fderiv (hψ1_all n) p, h_deriv_comp n p (0, 1), hfderiv_eq n (e (0, 1)) (e p)]
    have hval : fderiv ℝ φE (e p) (e (0, 1)) = deriv (fun y ↦ φ (p.1, y)) p.2 := by
      have hc := (hφ.differentiable one_ne_zero (e.symm (e p))).hasFDerivAt.comp (e p)
        e.symm.toContinuousLinearMap.hasFDerivAt
      have hcomp : φE = φ ∘ e.symm := rfl
      have hce : fderiv ℝ φE (e p) =
          (fderiv ℝ φ p).comp e.symm.toContinuousLinearMap := by
        rw [hcomp, hc.fderiv, e.symm_apply_apply]
      rw [deriv_snd_eq_fderiv hφ p, hce]; rfl
    simp_rw [heq, ← hval]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hr_lim
      ((hφE_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) (e p)

/-- Every global 1D Kružkov entropy solution `u` (`IsKruzkovEntropySolution1D f ρ₀ u`) for a $C^1$
scalar flux `f` and $L^\infty(\mathbb{R})$ initial datum `ρ₀` is a boundary-inclusive
entropy-admissible weak solution (`IsEntropyAdmissibleWeakSolution1D f ρ₀ u`). -/
theorem IsKruzkovEntropySolution1D.isEntropyAdmissibleWeakSolution1D {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {ρ₀ : ℝ → ℝ} (hρ₀ : MemLp ρ₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f ρ₀ u) :
    IsEntropyAdmissibleWeakSolution1D f ρ₀ u := by
  rw [isEntropyAdmissibleWeakSolution1D_iff]
  refine ⟨hu.memLp_top, hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux,
    fun k φ hφ hsupp hnn ↦ ?_⟩
  obtain ⟨ψ, R, C, _, hψ_spec, hψ_lim, hdt_lim, hdx_lim⟩ :=
    exists_smooth_nonneg_approx_c1 hφ hsupp hnn
  have hstep : ∀ n : ℕ,
      0 ≤ (∫ x : ℝ, |ρ₀ x - k| * ψ n (0, x)) +
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          (|u p.1 p.2 - k| * deriv (fun s ↦ ψ n (s, p.2)) p.1 +
            kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ ψ n (p.1, y)) p.2) :=
    fun n ↦ entropy_ineq_up_to_zero_smooth hf hu k (hψ_spec n).1 (hψ_spec n).2.1
      (hψ_spec n).2.2.1
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B₀ : ℝ := (eLpNorm ρ₀ ∞ volume).toReal
  let Bu : ℝ := (eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal
  have hB₀_nn : 0 ≤ B₀ := ENNReal.toReal_nonneg
  have hBu_nn : 0 ≤ Bu := ENNReal.toReal_nonneg
  have hρ₀_b : ∀ᵐ x ∂volume, |ρ₀ x| ≤ B₀ := ae_abs_le_of_memLp_top hρ₀
  have hu_b : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ Bu := ae_abs_le_of_memLp_top hu.memLp_top
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -Bu) (b := Bu)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let R₁ : ℝ := max R 0
  have hlim0 : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, |ρ₀ x - k| * ψ n (0, x)) atTop
      (𝓝 (∫ x : ℝ, |ρ₀ x - k| * φ (0, x))) := by
    let dom0 : ℝ → ℝ := Set.indicator (Metric.closedBall (0 : ℝ) R₁) fun _ ↦ (B₀ + |k|) * C
    have hdom0_int : Integrable dom0 volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    refine tendsto_integral_of_dominated_convergence dom0
      (fun n ↦ (continuous_abs.comp_aestronglyMeasurable
        (hρ₀.aestronglyMeasurable.sub aestronglyMeasurable_const)).mul
        (((hψ_spec n).1.continuous.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      hdom0_int (fun n ↦ hρ₀_b.mono fun x hx ↦ ?_)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (hψ_lim (0, x)))
    by_cases hxR : x ∈ Metric.closedBall (0 : ℝ) R₁
    · dsimp only [dom0]
      rw [Set.indicator_of_mem hxR, norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add hx le_rfl))
        ((hψ_spec n).2.2.2.2 (0, x)).1 (abs_nonneg _) (add_nonneg hB₀_nn (abs_nonneg k))
    · dsimp only [dom0]
      rw [Set.indicator_of_notMem hxR]
      have hnot : (0, x) ∉ tsupport (ψ n) := fun hm ↦ hxR (by
        have h1 := (hψ_spec n).2.2.2.1 hm
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at h1
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (le_max_right _ _).trans (h1.trans (le_max_left R 0)))
      rw [eq_zero_of_notMem_tsupport hnot, mul_zero, norm_zero]
  have hlimD : Tendsto (fun n : ℕ ↦ ∫ p in D,
      (|u p.1 p.2 - k| * deriv (fun s ↦ ψ n (s, p.2)) p.1 +
        kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ ψ n (p.1, y)) p.2)) atTop
      (𝓝 (∫ p in D, (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (u p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2))) := by
    let C_D : ℝ := (Bu + |k|) * C + (max Mf 0 + |f k|) * C
    let domD : ℝ × ℝ → ℝ := Set.indicator (Metric.closedBall (0 : ℝ × ℝ) R₁) fun _ ↦ C_D
    have hdomD_int : IntegrableOn domD D volume :=
      ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall).integrableOn
    refine tendsto_integral_of_dominated_convergence domD
      (fun n ↦ by
        have hψ1 : ContDiff ℝ 1 (ψ n) := (hψ_spec n).1.of_le (by simp)
        exact (((continuous_abs.comp_aestronglyMeasurable
          (hu.memLp_top.aestronglyMeasurable.sub aestronglyMeasurable_const)).mul
          (continuous_deriv_fst_1d hψ1).aestronglyMeasurable).add
          (((continuous_kruzkovFlux hf.continuous k).comp_aestronglyMeasurable
            hu.memLp_top.aestronglyMeasurable).mul
            (continuous_deriv_snd_1d hψ1).aestronglyMeasurable)))
      hdomD_int (fun n ↦ hu_b.mono fun p hp ↦ ?_)
      (Eventually.of_forall fun p ↦
        (tendsto_const_nhds.mul (hdt_lim p)).add (tendsto_const_nhds.mul (hdx_lim p)))
    have hψ1 : ContDiff ℝ 1 (ψ n) := (hψ_spec n).1.of_le (by simp)
    by_cases hpR : p ∈ Metric.closedBall (0 : ℝ × ℝ) R₁
    · dsimp only [domD, C_D]
      rw [Set.indicator_of_mem hpR]
      have hkf : |kruzkovFlux f k (u p.1 p.2)| ≤ max Mf 0 + |f k| := by
        have habs : |kruzkovFlux f k (u p.1 p.2)| = |f (u p.1 p.2) - f k| := by
          rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
        have hfp : |f (u p.1 p.2)| ≤ Mf := by
          simpa only [Real.norm_eq_abs] using hMf _ (abs_le.mp hp)
        rw [habs]
        exact (abs_sub _ _).trans (add_le_add (hfp.trans (le_max_left Mf 0)) le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
        exact mul_le_mul ((abs_sub _ _).trans (add_le_add hp le_rfl))
          ((hψ_spec n).2.2.2.2 p).2.1 (abs_nonneg _) (add_nonneg hBu_nn (abs_nonneg k))
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul hkf ((hψ_spec n).2.2.2.2 p).2.2 (abs_nonneg _)
          (add_nonneg (le_max_right Mf 0) (abs_nonneg (f k)))
    · dsimp only [domD]
      rw [Set.indicator_of_notMem hpR]
      have hnot : p ∉ tsupport (ψ n) := fun hm ↦ hpR
        (Metric.closedBall_subset_closedBall (le_max_left R 0) ((hψ_spec n).2.2.2.1 hm))
      rw [deriv_fst_zero_outside hψ1 hnot, deriv_snd_zero_outside hψ1 hnot]
      simp
  exact ge_of_tendsto (hlim0.add hlimD) (Eventually.of_forall hstep)

end AdmissibleFromKruzkov

/-! ### Section 3: Range-Restricted Flux Agreement -/

section FluxCongr

private lemma integral_congr_ae_add_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H₁ H₂ G : α → ℝ} (hEq : H₂ =ᵐ[μ] fun x ↦ H₁ x + G x)
    (hG_int : Integrable G μ) (hG_zero : ∫ x, G x ∂μ = 0) :
    ∫ x, H₂ x ∂μ = ∫ x, H₁ x ∂μ := by
  rw [integral_congr_ae hEq]
  by_cases hH₁ : Integrable H₁ μ
  · rw [integral_add hH₁ hG_int, hG_zero, add_zero]
  · have hnot : ¬ Integrable (fun x ↦ H₁ x + G x) μ := fun hsum ↦
      hH₁ ((hsum.sub hG_int).congr
        (Eventually.of_forall fun x ↦ add_sub_cancel_right (H₁ x) (G x)))
    rw [integral_undef hnot, integral_undef hH₁]

private lemma locallyIntegrableOn_congr_open {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {D : Set α} (hD : IsOpen D) {g₁ g₂ : α → ℝ}
    (hg : LocallyIntegrableOn g₁ D μ) (hEq : g₁ =ᵐ[μ.restrict D] g₂) :
    LocallyIntegrableOn g₂ D μ := fun p hp ↦ by
  obtain ⟨U, hU, hi⟩ := hg p hp
  rw [hD.nhdsWithin_eq hp] at hU ⊢
  refine ⟨U ∩ D, Filter.inter_mem hU (hD.mem_nhds hp), ?_⟩
  exact (hi.mono_set Set.inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hEq)

/-- Range-restricted flux invariance of `IsEntropyAdmissibleWeakSolution1D`: if `f₁` and `f₂`
agree on `Set.Icc a b` and `ρ` takes values in `Set.Icc a b` almost everywhere on
`(0, +∞) × ℝ`, then `IsEntropyAdmissibleWeakSolution1D f₁ ρ₀ ρ` and
`IsEntropyAdmissibleWeakSolution1D f₂ ρ₀ ρ` are equivalent. -/
theorem isEntropyAdmissibleWeakSolution1D_congr_on_Icc {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc a b, f₁ s = f₂ s) {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_mem : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc a b) :
    IsEntropyAdmissibleWeakSolution1D f₁ ρ₀ ρ ↔ IsEntropyAdmissibleWeakSolution1D f₂ ρ₀ ρ := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  suffices hdir : ∀ {g₁ g₂ : ℝ → ℝ}, (∀ s ∈ Set.Icc a b, g₁ s = g₂ s) →
      IsEntropyAdmissibleWeakSolution1D g₁ ρ₀ ρ → IsEntropyAdmissibleWeakSolution1D g₂ ρ₀ ρ from
    ⟨hdir hf, hdir fun s hs ↦ (hf s hs).symm⟩
  intro g₁ g₂ hg hsol
  rw [isEntropyAdmissibleWeakSolution1D_iff]
  refine ⟨hsol.memLp_top,
    locallyIntegrableOn_congr_open (isOpen_Ioi.prod isOpen_univ) hsol.locallyIntegrableOn_flux
      (hρ_mem.mono fun p hp ↦ hg (ρ p.1 p.2) hp),
    fun k φ hφ hsupp hnn ↦ ?_⟩
  let ck : ℝ := if k < a then g₁ k - g₂ k else if b < k then g₂ k - g₁ k else 0
  have hEq : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      kruzkovFlux g₂ k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =ᵐ[volume.restrict D]
      fun p ↦ (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux g₁ k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) +
        ck * deriv (fun y ↦ φ (p.1, y)) p.2 := by
    filter_upwards [hρ_mem] with p hp
    have hgu : g₂ (ρ p.1 p.2) = g₁ (ρ p.1 p.2) := (hg (ρ p.1 p.2) hp).symm
    have hkf : kruzkovFlux g₂ k (ρ p.1 p.2) = kruzkovFlux g₁ k (ρ p.1 p.2) + ck := by
      dsimp only [ck]
      by_cases hka : k < a
      · have hku : k ≤ ρ p.1 p.2 := hka.le.trans hp.1
        simp only [hka, ↓reduceIte, kruzkovFlux_apply, hku, hgu]; ring
      · by_cases hbk : b < k
        · have hnk : ¬ k ≤ ρ p.1 p.2 := not_le.mpr (hp.2.trans_lt hbk)
          simp only [hka, hbk, ↓reduceIte, kruzkovFlux_apply, hnk, hgu]; ring
        · have hk_mem : k ∈ Set.Icc a b := ⟨not_lt.mp hka, not_lt.mp hbk⟩
          simp only [hka, hbk, ↓reduceIte, kruzkovFlux_apply, hgu, hg k hk_mem, add_zero]
    rw [hkf]; ring
  have hck_int : IntegrableOn (fun p : ℝ × ℝ ↦ ck * deriv (fun y ↦ φ (p.1, y)) p.2) D volume :=
    ((integrable_deriv_snd_1d hφ hsupp).const_mul ck).integrableOn
  have hck_zero : ∫ p in D, ck * deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
    rw [integral_const_mul, integral_Ioi_prod_deriv_snd_eq_zero hφ hsupp, mul_zero]
  rw [integral_congr_ae_add_zero hEq hck_int hck_zero]
  exact hsol.entropy_ineq k hφ hsupp hnn

end FluxCongr

end Papers.arxiv_2011_05430
