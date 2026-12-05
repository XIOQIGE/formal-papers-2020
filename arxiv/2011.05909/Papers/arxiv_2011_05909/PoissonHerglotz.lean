module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2011_05909.HarmonicPrimitives
import TauCeti.Analysis.Complex.Pick.Nevanlinna
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Basic.Real.Sign

/-!
# Poisson–Herglotz Representation and Harnack Comparisons on the Upper Half-Plane

This module establishes the Poisson–Herglotz integral representation with explicit measurable
asymptotic linear slope and two-sided vertical Harnack comparisons for nonnegative harmonic
functions on the upper half-plane under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_05909.poissonLinearSlope`,
  `Papers.arxiv_2011_05909.measurable_poissonLinearSlope`,
  `Papers.arxiv_2011_05909.poissonLinearSlope_nonneg`: explicit vertical asymptotic linear slope
  `liminf_{n → ∞} F((n + 1)i) / (n + 1)`, its measurability on measurable families, and its
  nonnegativity.
* `Papers.arxiv_2011_05909.integrable_boundary_mul_poissonKernel`,
  `Papers.arxiv_2011_05909.harmonic_eq_poisson_integral_add_linear`: weighted boundary
  integrability `∫ |F(t)| / (1 + t²) dt < ∞` and exact Poisson–Herglotz formula
  `F(u + i v) = poissonLinearSlope F * v + π⁻¹ ∫_ℝ F(t) * v / ((u - t)² + v²) dt`.
* `Papers.arxiv_2011_05909.harmonic_upperHalfPlane_height_comparison`,
  `Papers.arxiv_2011_05909.harmonic_upperHalfPlane_scale_comparison`: two-sided vertical Harnack
  height and scale comparisons on `{z : ℂ | 0 < z.im}`.

## Source correspondence

* `lelong.tex`, Section 5 (`lines 605–609`, `781–785`, and vertical
  height/scale comparisons in Sections 5.1–5.2): `integrable_boundary_mul_poissonKernel`,
  `poissonLinearSlope_nonneg`, `harmonic_eq_poisson_integral_add_linear`,
  `harmonic_upperHalfPlane_height_comparison`, `harmonic_upperHalfPlane_scale_comparison`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real Topology ENNReal Interval

namespace Papers.arxiv_2011_05909

/-- Explicit asymptotic linear slope `liminf_{n → ∞} F ((n + 1) i) / (n + 1)` of a nonnegative
harmonic function `F` on the upper half-plane. -/
def poissonLinearSlope (F : ℂ → ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ F (((n : ℝ) + 1) * Complex.I) / ((n : ℝ) + 1)) atTop

/-- Unfolding identity for `poissonLinearSlope`. -/
theorem poissonLinearSlope_def (F : ℂ → ℝ) :
    poissonLinearSlope F =
      Filter.liminf (fun n : ℕ ↦ F (((n : ℝ) + 1) * Complex.I) / ((n : ℝ) + 1)) atTop := by
  rfl

/-- Measurability of `α ↦ poissonLinearSlope (F α)` for families whose vertical-ray evaluations
`x ↦ F x ((n + 1) i)` are measurable for all `n : ℕ`. -/
theorem measurable_poissonLinearSlope {α : Type*} [MeasurableSpace α] {F : α → ℂ → ℝ}
    (hF : ∀ n : ℕ, Measurable (fun x : α ↦ F x (((n : ℝ) + 1) * Complex.I))) :
    Measurable (fun x : α ↦ poissonLinearSlope (F x)) := by
  exact Measurable.liminf fun n ↦ (hF n).div_const ((n : ℝ) + 1)

private theorem holomorphic_pick_of_harmonic_nonneg {F : ℂ → ℝ}
    (hF_harm : HarmonicOnNhd F UpperHalfPlane.upperHalfPlaneSet)
    (hF_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (H z).im = F z ∧ 0 ≤ (H z).im := by
  let g : ℂ → ℂ := complexWirtingerGrad F
  have hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_complexWirtingerGrad hF_harm
  let bpt : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let G : ℂ → ℂ := fun z ↦ (F Complex.I : ℂ) + Complex.wedgeIntegral (bpt : ℂ) z g
  have hG_diff : DifferentiableOn ℂ G UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦
    ((hg_diff.hasDerivAt_wedgeIntegral_upperHalfPlane bpt hz).const_add
      (F Complex.I : ℂ)).differentiableAt.differentiableWithinAt
  have hG_re : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (G z).re = F z := by
    intro z hz
    have hz_pos : 0 < z.im := hz
    have hh : ∀ x ∈ [[(bpt : ℂ).re, z.re]],
        (x : ℂ) + ((bpt : ℂ).im : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      intro x _; simp [bpt, UpperHalfPlane.upperHalfPlaneSet]
    have hv : ∀ y ∈ [[(bpt : ℂ).im, z.im]],
        (z.re : ℂ) + (y : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      intro y hy
      have h1 : (0 : ℝ) < min 1 z.im := lt_min one_pos hz_pos
      have hy_lo : min 1 z.im ≤ y := by simpa [bpt, uIcc] using hy.1
      simpa [UpperHalfPlane.upperHalfPlaneSet] using lt_of_lt_of_le h1 hy_lo
    have hw := wedgeIntegral_complexWirtingerGrad_re hF_harm hh hv
    change (F Complex.I : ℂ).re + (Complex.wedgeIntegral (bpt : ℂ) z g).re = F z
    rw [ofReal_re, hw]
    simp [bpt]
  refine ⟨fun z ↦ Complex.I * G z, hG_diff.const_mul Complex.I, fun z hz ↦ ?_⟩
  have him : (Complex.I * G z).im = F z := by simp [mul_im, hG_re z hz]
  exact ⟨him, him ▸ hF_nonneg z hz⟩

private theorem norm_nevanlinnaKernel_div_mul_I_le (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ‖TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x / ((y : ℂ) * Complex.I)‖ ≤ 2 := by
  rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div]
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hnum : ‖(1 : ℂ) + (x : ℂ) * ((y : ℂ) * Complex.I)‖ ≤ 1 + |x| * y :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_pos hypos])
  have hden1 : |x| ≤ ‖(x : ℂ) - (y : ℂ) * Complex.I‖ := by
    simpa using abs_re_le_norm ((x : ℂ) - (y : ℂ) * Complex.I)
  have hden2 : y ≤ ‖(x : ℂ) - (y : ℂ) * Complex.I‖ := by
    simpa [abs_of_pos hypos] using abs_im_le_norm ((x : ℂ) - (y : ℂ) * Complex.I)
  have hden_norm :
      ‖((x : ℂ) - (y : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)‖ =
        ‖(x : ℂ) - (y : ℂ) * Complex.I‖ * y := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hypos]
  rw [hden_norm, div_le_iff₀ (mul_pos (hypos.trans_le hden2) hypos)]
  nlinarith

private theorem tendsto_nevanlinnaKernel_im_div_atTop (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun y : ℝ ↦ (∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im ∂ρ) / y)
      atTop (𝓝 (0 : ℝ)) := by
  have hinv_I : Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have hy : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [mul_inv, mul_comm] using hy.mul_const Complex.I⁻¹
  have hpt : ∀ x : ℝ,
      Tendsto (fun y : ℝ ↦
        TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x / ((y : ℂ) * Complex.I))
        atTop (𝓝 (0 : ℂ)) := by
    intro x
    have hnum : Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹ + (x : ℂ)) atTop (𝓝 (x : ℂ)) := by
      simpa [zero_add] using hinv_I.add tendsto_const_nhds
    have hden : Tendsto (fun y : ℝ ↦ ((x : ℂ) - (y : ℂ) * Complex.I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [norm_inv]
      exact inv_anti₀ hy
        (by simpa [abs_of_pos hy] using abs_im_le_norm ((x : ℂ) - (y : ℂ) * Complex.I))
    refine (by simpa using hnum.mul hden :
      Tendsto (fun y : ℝ ↦ (((y : ℂ) * Complex.I)⁻¹ + (x : ℂ)) *
        ((x : ℂ) - (y : ℂ) * Complex.I)⁻¹) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have hyI : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero hy0 Complex.I_ne_zero
    have hxz : (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    rw [TauCeti.nevanlinnaKernel_def]; field_simp [hy0, Complex.I_ne_zero, hyI, hxz]
  have hlimC := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (fun _ ↦ (2 : ℝ))
    (Filter.Eventually.of_forall fun y ↦
      ((TauCeti.measurable_nevanlinnaKernel _).div_const _).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hy ↦
      ae_of_all _ fun x ↦ norm_nevanlinnaKernel_div_mul_I_le x hy)
    (integrable_const 2) (ae_of_all _ hpt)
  rw [integral_zero] at hlimC
  have hre : Tendsto (fun y : ℝ ↦
      ((∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x ∂ρ) / ((y : ℂ) * Complex.I)).re)
      atTop (𝓝 0) := by
    have h1 := (Complex.continuous_re.tendsto 0).comp
      (hlimC.congr fun y ↦ by rw [integral_div])
    exact h1
  refine hre.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
  have hz : (y : ℂ) * Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [UpperHalfPlane.upperHalfPlaneSet] using hy
  have hint := TauCeti.integrable_nevanlinnaKernel hz ρ
  have hswap : (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x ∂ρ).im =
      ∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im ∂ρ := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  have hdiv_re : ∀ w : ℂ, (w / ((y : ℂ) * Complex.I)).re = w.im / y := by
    intro w
    rw [div_eq_mul_inv, mul_inv, inv_I, ← ofReal_inv]
    simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  change (((∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x ∂ρ) /
    ((y : ℂ) * Complex.I)).re) =
    (∫ x, (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im ∂ρ) / y
  rw [hdiv_re, hswap]

private theorem nevanlinna_im_and_stieltjes_inversion
    {F : ℂ → ℝ} (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) :
    0 ≤ poissonLinearSlope F ∧
      Integrable (fun t : ℝ ↦ F (t : ℂ) / (1 + t ^ 2)) volume ∧
      ∀ u v : ℝ, 0 < v →
        F ((u : ℂ) + (v : ℂ) * Complex.I) =
          poissonLinearSlope F * v +
            Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) := by
  let U : Set ℂ := {z : ℂ | 0 ≤ z.im}
  have hUH : {z : ℂ | 0 ≤ z.im} ⊆ U := Subset.rfl
  have hUHP_sub : UpperHalfPlane.upperHalfPlaneSet ⊆ U :=
    fun z (hz : 0 < z.im) ↦ hUH hz.le
  obtain ⟨H, hH_diff, hH_im⟩ := holomorphic_pick_of_harmonic_nonneg (hF.mono hUHP_sub) hnonneg
  obtain ⟨ρ, c, hρ_fin, hc_nonneg, hH_rep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hH_diff fun z hz ↦ (hH_im z hz).2
  let _ : IsFiniteMeasure ρ := hρ_fin
  have hF_rep : ∀ u v : ℝ, 0 < v →
      F ((u : ℂ) + (v : ℂ) * Complex.I) =
        c * v + ∫ x : ℝ, v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) ∂ρ := by
    intro u v hv
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simpa [z, UpperHalfPlane.upperHalfPlaneSet] using hv
    have hint := TauCeti.integrable_nevanlinnaKernel hz ρ
    have hswap : (∫ x, TauCeti.nevanlinnaKernel z x ∂ρ).im =
        ∫ x, (TauCeti.nevanlinnaKernel z x).im ∂ρ := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    have him_eq := (hH_im z hz).1.symm
    rw [him_eq, hH_rep z hz]
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hswap]
    have hz_im : z.im = v := by simp [z]
    rw [hz_im]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (TauCeti.nevanlinnaKernel z x).im = v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2)
    rw [TauCeti.nevanlinnaKernel_im, hz_im]
    congr 1
    simp only [z, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, add_re, add_im,
      mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_add]
    ring
  have hc_eq : c = poissonLinearSlope F := by
    have hlim_y : Tendsto (fun y : ℝ ↦ F ((y : ℂ) * Complex.I) / y) atTop (𝓝 c) := by
      have h0 := (tendsto_const_nhds (x := c)).add (tendsto_nevanlinnaKernel_im_div_atTop ρ)
      rw [add_zero] at h0
      refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
      have hrep_y := hF_rep 0 y hy
      simp only [ofReal_zero, zero_add, sub_zero] at hrep_y
      have hker_y : ∫ x : ℝ, (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im ∂ρ =
          ∫ x : ℝ, y * (1 + x ^ 2) / (x ^ 2 + y ^ 2) ∂ρ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im =
          y * (1 + x ^ 2) / (x ^ 2 + y ^ 2)
        rw [TauCeti.nevanlinnaKernel_im]
        simp [normSq_apply, sq]
      change c + (∫ x : ℝ, (TauCeti.nevanlinnaKernel ((y : ℂ) * Complex.I) x).im ∂ρ) / y =
        F ((y : ℂ) * Complex.I) / y
      rw [hrep_y, ← hker_y, add_div, mul_div_cancel_right₀ c hy.ne']
    have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlim_n : Tendsto (fun n : ℕ ↦ F (((n : ℝ) + 1) * Complex.I) / ((n : ℝ) + 1))
        atTop (𝓝 c) :=
      (hlim_y.comp hseq).congr fun n ↦ by simp
    exact hlim_n.liminf_eq.symm
  subst hc_eq
  have hF_cont : ContinuousOn F U := fun z hz ↦ ((hF z hz).1.continuousAt).continuousWithinAt
  have hF_bd_nonneg : ∀ t : ℝ, 0 ≤ F (t : ℂ) := by
    intro t
    have hc_t : ContinuousAt F (t : ℂ) := (hF (t : ℂ) (hUH (by simp))).1.continuousAt
    have hseq : Tendsto (fun n : ℕ ↦ (t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (t : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℂ))).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp
          tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I)
    refine ge_of_tendsto (hc_t.tendsto.comp hseq) (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_im : ((t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im =
        1 / ((n : ℝ) + 1) := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
        add_zero, zero_add]
    exact hnonneg _ (by rw [hn_im]; positivity)
  have hρ_eq : ρ = volume.withDensity
      (fun t : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2))) := by
    let g_dens : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2))
    let μ_F : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ)))
    have hF_real_cont : Continuous (fun t : ℝ ↦ F (t : ℂ)) :=
      hF_cont.comp_continuous Complex.continuous_ofReal fun t ↦ hUH (by simp)
    have hμF_fin_Ioc : ∀ a b : ℝ, μ_F (Ioc a b) < ⊤ := by
      intro a b
      rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        (hF_real_cont.const_mul Real.pi⁻¹).integrableOn_Ioc
        (ae_of_all _ fun u ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hF_bd_nonneg u))]
      exact ENNReal.ofReal_lt_top
    have h_Ioc_eq : ∀ a b : ℝ, a < b →
        (ρ.withDensity (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2))) (Ioc a b) = μ_F (Ioc a b) := by
      have h_avg_eq : ∀ a b : ℝ, a < b →
          ∫ t : ℝ, ((1 + t ^ 2) *
            ((Real.sign (b - t) - Real.sign (a - t)) / 2)) ∂ρ =
            Real.pi⁻¹ * ∫ u in a..b, F (u : ℂ) := by
        intro a b hab
        let R : ℝ := max |a| |b| + 1
        have hR_pos : 0 < R := by positivity
        let M_bound : ℝ := (1 + R ^ 2) + (b - a) * (1 + (R + 1) ^ 2)
        have h_ker_le : ∀ (v : ℝ), 0 < v → v ≤ 1 → ∀ u ∈ Ioc a b, ∀ x : ℝ,
            v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) ≤
              (1 + R ^ 2) / v + (1 + (R + 1) ^ 2) := by
          intro v hv hv1 u hu x
          rcases le_or_gt |x| R with hxR | hxR
          · have h1 : 1 + x ^ 2 ≤ 1 + R ^ 2 := by
              have hsq : x ^ 2 ≤ R ^ 2 :=
                (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) hxR 2)
              linarith
            have h2 : v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) ≤ v * (1 + R ^ 2) / v ^ 2 := by
              refine (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 hv.le) (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by nlinarith [sq_nonneg (x - u)])
            have h3 : v * (1 + R ^ 2) / v ^ 2 = (1 + R ^ 2) / v := by field_simp [hv.ne']
            linarith [show 0 ≤ 1 + (R + 1) ^ 2 by positivity]
          · have hu_abs : |u| ≤ max |a| |b| := by
              rw [abs_le]
              exact ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, hu.1],
                by linarith [le_abs_self b, le_max_right |a| |b|, hu.2]⟩
            have hxu_ge : 1 ≤ |x - u| ∧ |x| ≤ (R + 1) * |x - u| := by
              have htri : |x| - |u| ≤ |x - u| := abs_sub_abs_le_abs_sub x u
              have h1 : 1 < |x| - |u| := by dsimp [R] at hxR; linarith
              refine ⟨h1.le.trans htri, ?_⟩
              have h2 : |x| ≤ |x - u| + max |a| |b| := by linarith
              have h3 : max |a| |b| ≤ R * |x - u| := by
                calc max |a| |b| ≤ R * 1 := by dsimp [R]; linarith
                  _ ≤ R * |x - u| := mul_le_mul_of_nonneg_left (h1.le.trans htri) hR_pos.le
              nlinarith
            have hsq_xu : 1 ≤ (x - u) ^ 2 := by
              have := pow_le_pow_left₀ zero_le_one hxu_ge.1 2; simpa [sq_abs] using this
            have hsq_x : x ^ 2 ≤ (R + 1) ^ 2 * (x - u) ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg x) hxu_ge.2 2
              simpa [mul_pow, sq_abs] using this
            have hnum : v * (1 + x ^ 2) ≤ 1 * ((1 + (R + 1) ^ 2) * ((x - u) ^ 2 + v ^ 2)) := by
              nlinarith [hv, hv1, sq_nonneg v]
            have hdiv : v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) ≤ 1 + (R + 1) ^ 2 :=
              (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hpos1 : 0 ≤ (1 + R ^ 2) / v := by positivity
            linarith
        have h_swap : ∀ v : ℝ, 0 < v → v ≤ 1 →
            ∫ u in a..b, (∫ x : ℝ, v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) ∂ρ) =
              ∫ x : ℝ, (1 + x ^ 2) *
                (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v)) ∂ρ := by
          intro v hv hv1
          have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
            isFiniteMeasure_restrict.mpr (by
              rw [uIoc_of_le hab.le]; exact measure_Ioc_lt_top.ne)
          have hcont_ker : Continuous
              (fun p : ℝ × ℝ ↦ v * (1 + p.2 ^ 2) / ((p.2 - p.1) ^ 2 + v ^ 2)) :=
            (continuous_const.mul (continuous_const.add (continuous_snd.pow 2))).div
              (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
              fun p ↦ by positivity
          have hprod_int : Integrable
              (Function.uncurry fun u x : ℝ ↦ v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2))
              ((volume.restrict (uIoc a b)).prod ρ) := by
            refine Integrable.of_bound hcont_ker.aestronglyMeasurable
              ((1 + R ^ 2) / v + (1 + (R + 1) ^ 2)) ?_
            rw [Measure.ae_prod_iff_ae_ae]
            · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
              rw [uIoc_of_le hab.le] at hu
              refine ae_of_all _ fun x ↦ ?_
              rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact h_ker_le v hv hv1 u hu x
            · exact measurableSet_le hcont_ker.norm.measurable measurable_const
          rw [intervalIntegral_integral_swap hprod_int]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          change ∫ u in a..b, v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2) =
            (1 + x ^ 2) * (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v))
          have hmul : (fun u : ℝ ↦ v * (1 + x ^ 2) / ((x - u) ^ 2 + v ^ 2)) =
              fun u : ℝ ↦ (1 + x ^ 2) * (v / ((x - u) ^ 2 + v ^ 2)) := by
            ext u; ring
          rw [hmul, intervalIntegral.integral_const_mul, Real.integral_div_sub_sq_add_sq]
        have h_atan_bound : ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ x : ℝ,
            ‖Real.pi⁻¹ * ((1 + x ^ 2) *
              (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v)))‖ ≤ M_bound := by
          intro v hv hv1 x
          have hsub_eq : Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v) =
              ∫ u in a..b, v / ((x - u) ^ 2 + v ^ 2) :=
            (Real.integral_div_sub_sq_add_sq a b x v).symm
          have hpos_atan : 0 ≤ Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v) := by
            rw [hsub_eq]
            exact intervalIntegral.integral_nonneg hab.le fun u _ ↦ by positivity
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
            (mul_nonneg (by positivity) hpos_atan))]
          rcases le_or_gt |x| R with hxR | hxR
          · have h1 : 1 + x ^ 2 ≤ 1 + R ^ 2 := by
              have hsq : x ^ 2 ≤ R ^ 2 :=
                (sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) hxR 2)
              linarith
            have h2 : Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v) ≤ Real.pi := by
              linarith [Real.arctan_lt_pi_div_two ((b - x) / v),
                Real.neg_pi_div_two_lt_arctan ((a - x) / v)]
            have h3 : Real.pi⁻¹ * ((1 + x ^ 2) *
                (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v))) ≤ 1 + R ^ 2 := by
              rw [inv_mul_le_iff₀ Real.pi_pos]
              calc (1 + x ^ 2) * (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v))
                  ≤ (1 + R ^ 2) * Real.pi :=
                    mul_le_mul h1 h2 hpos_atan (by positivity)
                _ = Real.pi * (1 + R ^ 2) := mul_comm _ _
            have h4 : 0 ≤ (b - a) * (1 + (R + 1) ^ 2) :=
              mul_nonneg (sub_nonneg.mpr hab.le) (by positivity)
            dsimp [M_bound]; linarith
          · have hint_bd : (1 + x ^ 2) *
                (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v)) ≤
                (b - a) * (1 + (R + 1) ^ 2) := by
              rw [hsub_eq, ← intervalIntegral.integral_const_mul,
                intervalIntegral.integral_of_le hab.le]
              have hpt : ∀ u ∈ Ioc a b,
                  (1 + x ^ 2) * (v / ((x - u) ^ 2 + v ^ 2)) ≤ 1 + (R + 1) ^ 2 := by
                intro u hu
                have hu_abs : |u| ≤ max |a| |b| := by
                  rw [abs_le]
                  exact ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, hu.1],
                    by linarith [le_abs_self b, le_max_right |a| |b|, hu.2]⟩
                have htri : |x| - |u| ≤ |x - u| := abs_sub_abs_le_abs_sub x u
                have h1 : 1 < |x| - |u| := by dsimp [R] at hxR; linarith
                have hxu_ge : |x| ≤ (R + 1) * |x - u| := by
                  have h3 : max |a| |b| ≤ R * |x - u| := by
                    calc max |a| |b| ≤ R * 1 := by dsimp [R]; linarith
                      _ ≤ R * |x - u| := mul_le_mul_of_nonneg_left (h1.le.trans htri) hR_pos.le
                  linarith
                have hsq_xu : 1 ≤ (x - u) ^ 2 := by
                  have := pow_le_pow_left₀ zero_le_one (h1.le.trans htri) 2
                  simpa [sq_abs] using this
                have hsq_x : x ^ 2 ≤ (R + 1) ^ 2 * (x - u) ^ 2 := by
                  have := pow_le_pow_left₀ (abs_nonneg x) hxu_ge 2
                  simpa [mul_pow, sq_abs] using this
                rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
                nlinarith [hv, hv1, sq_nonneg v]
              have hcont_int : IntegrableOn
                  (fun u : ℝ ↦ (1 + x ^ 2) * (v / ((x - u) ^ 2 + v ^ 2))) (Ioc a b) :=
                Continuous.integrableOn_Ioc (continuous_const.mul
                  (continuous_const.div (((continuous_const.sub continuous_id).pow 2).add
                    continuous_const) fun u ↦ by positivity))
              calc ∫ u in Ioc a b, (1 + x ^ 2) * (v / ((x - u) ^ 2 + v ^ 2))
                  ≤ ∫ _ in Ioc a b, (1 + (R + 1) ^ 2) :=
                    setIntegral_mono_on hcont_int (integrableOn_const (by simp))
                      measurableSet_Ioc hpt
                _ = (b - a) * (1 + (R + 1) ^ 2) := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul]
            have hpi_inv_le : Real.pi⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
            have h3 : Real.pi⁻¹ * ((1 + x ^ 2) *
                (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v))) ≤
                (b - a) * (1 + (R + 1) ^ 2) := by
              calc Real.pi⁻¹ * ((1 + x ^ 2) *
                    (Real.arctan ((b - x) / v) - Real.arctan ((a - x) / v)))
                  ≤ 1 * ((b - a) * (1 + (R + 1) ^ 2)) :=
                    mul_le_mul hpi_inv_le hint_bd
                      (mul_nonneg (by positivity) hpos_atan) zero_le_one
                _ = (b - a) * (1 + (R + 1) ^ 2) := one_mul _
            dsimp [M_bound]; linarith [sq_nonneg R]
        have h_lim_rhs : Tendsto
            (fun v : ℝ ↦ Real.pi⁻¹ * ∫ u in a..b,
              (F ((u : ℂ) + (v : ℂ) * Complex.I) - poissonLinearSlope F * v))
            (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi⁻¹ * ∫ u in a..b, F (u : ℂ))) := by
          have hK_uc : UniformContinuousOn F (Icc a b ×ℂ Icc 0 1) :=
            (isCompact_Icc.reProdIm isCompact_Icc).uniformContinuousOn_of_continuous
              (hF_cont.mono fun z hz ↦ hUH (by simpa using hz.2.1))
          have h_int_F : Tendsto
              (fun v : ℝ ↦ ∫ u in a..b, F ((u : ℂ) + (v : ℂ) * Complex.I))
              (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in a..b, F (u : ℂ))) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have hε' : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
            obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc _ hε'
            filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with v ⟨hv0, hv_lt⟩
            obtain ⟨hvδ, hv1⟩ := lt_min_iff.mp hv_lt
            have hint_v : IntervalIntegrable
                (fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * Complex.I)) volume a b :=
              (hF_cont.comp_continuous (by fun_prop)
                fun u ↦ hUH (by simpa using hv0.le)).intervalIntegrable a b
            have hint_0 : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume a b :=
              hF_real_cont.intervalIntegrable a b
            rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_v hint_0,
              intervalIntegral.integral_of_le hab.le]
            have hpt_le : ∀ u ∈ Ioc a b,
                ‖F ((u : ℂ) + (v : ℂ) * Complex.I) - F (u : ℂ)‖ ≤ ε / (b - a + 1) := by
              intro u hu
              have hm1 : (u : ℂ) + (v : ℂ) * Complex.I ∈ Icc a b ×ℂ Icc 0 1 :=
                ⟨by simpa using Ioc_subset_Icc_self hu, by simp [hv0.le, hv1.le]⟩
              have hm2 : (u : ℂ) ∈ Icc a b ×ℂ Icc 0 1 :=
                ⟨by simpa using Ioc_subset_Icc_self hu, by simp⟩
              have hd : dist ((u : ℂ) + (v : ℂ) * Complex.I) (u : ℂ) < δ := by
                simpa [dist_eq_norm, abs_of_pos hv0] using hvδ
              exact (huc _ hm1 _ hm2 hd).le
            calc |∫ u in Ioc a b, (F ((u : ℂ) + (v : ℂ) * Complex.I) - F (u : ℂ))|
                ≤ ∫ u in Ioc a b, ‖F ((u : ℂ) + (v : ℂ) * Complex.I) - F (u : ℂ)‖ :=
                  (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
              _ ≤ ∫ _ in Ioc a b, (ε / (b - a + 1)) :=
                  setIntegral_mono_on (hint_v.sub hint_0).1.norm (integrableOn_const (by simp))
                    measurableSet_Ioc hpt_le
              _ = (b - a) * (ε / (b - a + 1)) := by
                  rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul]
              _ < (b - a + 1) * (ε / (b - a + 1)) :=
                  mul_lt_mul_of_pos_right (by linarith) hε'
              _ = ε := mul_div_cancel₀ ε (by linarith)
          have h_lin : Tendsto
              (fun v : ℝ ↦ ∫ _ in a..b, poissonLinearSlope F * v)
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
            have h0 : Tendsto (fun v : ℝ ↦ v) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using (h0.const_mul (poissonLinearSlope F)).const_mul (b - a)
          refine ((h_int_F.sub h_lin).const_mul Real.pi⁻¹ |>.congr' ?_).trans_eq (by simp)
          filter_upwards [self_mem_nhdsWithin] with v hv0
          have hint_v : IntervalIntegrable
              (fun u : ℝ ↦ F ((u : ℂ) + (v : ℂ) * Complex.I)) volume a b :=
            (hF_cont.comp_continuous (by fun_prop)
              fun u ↦ hUH (by simpa using (hv0 : 0 < v).le)).intervalIntegrable a b
          rw [intervalIntegral.integral_sub hint_v intervalIntegrable_const]
        have h_lim_lhs : Tendsto
            (fun v : ℝ ↦ ∫ t : ℝ, Real.pi⁻¹ * ((1 + t ^ 2) *
              (Real.arctan ((b - t) / v) - Real.arctan ((a - t) / v))) ∂ρ)
            (𝓝[>] (0 : ℝ))
            (𝓝 (∫ t : ℝ, (1 + t ^ 2) *
              ((Real.sign (b - t) - Real.sign (a - t)) / 2) ∂ρ)) := by
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_bound)
            (Filter.Eventually.of_forall fun v ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
            (Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun v ⟨hv0, hv1⟩ ↦
              ae_of_all _ fun t ↦ h_atan_bound v hv0 hv1.le t)
            (integrable_const M_bound)
            (ae_of_all _ fun t ↦ ?_)
          have h1 := ((Real.tendsto_arctan_div_nhdsGT_zero (b - t)).sub
            (Real.tendsto_arctan_div_nhdsGT_zero (a - t))).const_mul (1 + t ^ 2)
            |>.const_mul Real.pi⁻¹
          refine h1.trans_eq ?_
          congr 1
          field_simp [Real.pi_ne_zero]
        refine tendsto_nhds_unique (h_lim_lhs.congr' ?_) h_lim_rhs
        filter_upwards [Ioo_mem_nhdsGT one_pos] with v ⟨hv0, hv1⟩
        rw [integral_const_mul, ← h_swap v hv0 hv1.le]
        congr 1
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        linarith [hF_rep u v hv0]
      intro a₀ b₀ hab₀
      let ν_w : Measure ℝ := ρ.withDensity (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2))
      have hν_fin_Icc : ∀ p q : ℝ, ν_w (Icc p q) < ⊤ := by
        intro p q
        rw [withDensity_apply _ measurableSet_Icc]
        let Kpq : ℝ := 1 + (max |p| |q|) ^ 2
        have hle : ∫⁻ t in Icc p q, ENNReal.ofReal (1 + t ^ 2) ∂ρ ≤
            ∫⁻ _ in Icc p q, ENNReal.ofReal Kpq ∂ρ := by
          refine setLIntegral_mono (by fun_prop) fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          have habs : |t| ≤ max |p| |q| := by
            rw [abs_le]
            exact ⟨by linarith [le_abs_self (-p), abs_neg p, le_max_left |p| |q|, ht.1],
              by linarith [le_abs_self q, le_max_right |p| |q|, ht.2]⟩
          have hsq : t ^ 2 ≤ (max |p| |q|) ^ 2 :=
            (sq_abs t).symm.trans_le (pow_le_pow_left₀ (abs_nonneg t) habs 2)
          dsimp [Kpq]; linarith
        refine lt_of_le_of_lt hle ?_
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _)
      have hν_sum : ∀ a b : ℝ, a < b →
          (ν_w.real (Ioo a b) + ν_w.real (Icc a b)) / 2 =
            Real.pi⁻¹ * ∫ u in a..b, F (u : ℂ) := by
        intro a b hab
        rw [← h_avg_eq a b hab]
        simp_rw [Real.sign_sub_sub_sign_sub_div_two hab]
        let f_ind : ℝ → ℝ :=
          (Ioo a b).indicator 1 + ((({a} : Set ℝ).indicator 1 + ({b} : Set ℝ).indicator 1) / 2)
        have hint_ν : ∫ t, f_ind t ∂ν_w =
            ∫ t, (1 + t ^ 2) * f_ind t ∂ρ := by
          have hw_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (1 + t ^ 2)) := by fun_prop
          rw [integral_withDensity_eq_integral_toReal_smul hw_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          change (ENNReal.ofReal (1 + t ^ 2)).toReal • f_ind t = (1 + t ^ 2) * f_ind t
          rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have h1_int : IntegrableOn (1 : ℝ → ℝ) (Icc a b) ν_w :=
          integrableOn_const (hν_fin_Icc a b).ne
        have hi_oo : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) ν_w :=
          (integrable_indicator_iff measurableSet_Ioo).mpr
            (h1_int.mono_set Ioo_subset_Icc_self)
        have hi_a : Integrable (({a} : Set ℝ).indicator (1 : ℝ → ℝ)) ν_w :=
          (integrable_indicator_iff (measurableSet_singleton a)).mpr
            (h1_int.mono_set (singleton_subset_iff.mpr (left_mem_Icc.mpr hab.le)))
        have hi_b : Integrable (({b} : Set ℝ).indicator (1 : ℝ → ℝ)) ν_w :=
          (integrable_indicator_iff (measurableSet_singleton b)).mpr
            (h1_int.mono_set (singleton_subset_iff.mpr (right_mem_Icc.mpr hab.le)))
        have hlhs : ∫ t, f_ind t ∂ν_w = (ν_w.real (Ioo a b) + ν_w.real (Icc a b)) / 2 := by
          have hf_eq : f_ind = fun t : ℝ ↦
              (Ioo a b).indicator (1 : ℝ → ℝ) t +
                (({a} : Set ℝ).indicator (1 : ℝ → ℝ) t +
                  ({b} : Set ℝ).indicator (1 : ℝ → ℝ) t) / 2 := by
            ext t; rfl
          have hi_ab : Integrable (fun t : ℝ ↦
              (({a} : Set ℝ).indicator (1 : ℝ → ℝ) t +
                ({b} : Set ℝ).indicator (1 : ℝ → ℝ) t) / 2) ν_w :=
            (hi_a.add hi_b).div_const 2
          rw [hf_eq, integral_add hi_oo hi_ab, integral_div,
            integral_add hi_a hi_b, integral_indicator_one measurableSet_Ioo,
            integral_indicator_one (measurableSet_singleton a),
            integral_indicator_one (measurableSet_singleton b)]
          have hIcc_split : ν_w.real (Icc a b) =
              ν_w.real (Ioo a b) + ν_w.real {a} + ν_w.real {b} := by
            have hfin_b : ν_w {b} ≠ ⊤ :=
              ne_top_of_le_ne_top (hν_fin_Icc a b).ne
                (measure_mono (singleton_subset_iff.mpr (right_mem_Icc.mpr hab.le)))
            have hfin_a : ν_w {a} ≠ ⊤ :=
              ne_top_of_le_ne_top (hν_fin_Icc a b).ne
                (measure_mono (singleton_subset_iff.mpr (left_mem_Icc.mpr hab.le)))
            have hfin_oo : ν_w (Ioo a b) ≠ ⊤ :=
              ne_top_of_le_ne_top (hν_fin_Icc a b).ne (measure_mono Ioo_subset_Icc_self)
            have hfin_co : ν_w (Ico a b) ≠ ⊤ :=
              ne_top_of_le_ne_top (hν_fin_Icc a b).ne (measure_mono Ico_subset_Icc_self)
            rw [← Ico_union_right hab.le,
              measureReal_union (by simp) (measurableSet_singleton b) hfin_co hfin_b,
              ← Ioo_union_left hab,
              measureReal_union (by simp) (measurableSet_singleton a) hfin_oo hfin_a]
          rw [hIcc_split]; ring
        exact hlhs.symm.trans hint_ν
      have hν_atom : ∀ c : ℝ, ν_w {c} = 0 := by
        intro c
        have hle_eps : ∀ n : ℕ,
            ν_w.real {c} ≤ Real.pi⁻¹ *
              ∫ u in (c - 1 / ((n : ℝ) + 1))..(c + 1 / ((n : ℝ) + 1)), F (u : ℂ) := by
          intro n
          let δn : ℝ := 1 / ((n : ℝ) + 1)
          have hδn : 0 < δn := by positivity
          have hab : c - δn < c + δn := by linarith
          rw [← hν_sum (c - δn) (c + δn) hab]
          have h1 : ν_w.real {c} ≤ ν_w.real (Ioo (c - δn) (c + δn)) :=
            measureReal_mono (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
              (ne_top_of_le_ne_top (hν_fin_Icc _ _).ne (measure_mono Ioo_subset_Icc_self))
          have h2 : ν_w.real {c} ≤ ν_w.real (Icc (c - δn) (c + δn)) :=
            measureReal_mono (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
              (hν_fin_Icc _ _).ne
          linarith
        have htend0 : Tendsto
            (fun n : ℕ ↦ Real.pi⁻¹ *
              ∫ u in (c - 1 / ((n : ℝ) + 1))..(c + 1 / ((n : ℝ) + 1)), F (u : ℂ))
            atTop (𝓝 0) := by
          let M_c : ℝ := sSup ((fun u : ℝ ↦ |F (u : ℂ)|) '' Icc (c - 1) (c + 1)) + 1
          refine squeeze_zero (g := fun n : ℕ ↦ Real.pi⁻¹ * (2 * M_c) * (1 / ((n : ℝ) + 1)))
            (fun n ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
              (intervalIntegral.integral_nonneg (by
                have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                linarith) fun u _ ↦ hF_bd_nonneg u)) (fun n ↦ ?_) ?_
          · let δn : ℝ := 1 / ((n : ℝ) + 1)
            have hδn_pos : 0 < δn := by positivity
            have hδn_le1 : δn ≤ 1 :=
              div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            have hbound_u : ∀ u ∈ Ioc (c - δn) (c + δn), F (u : ℂ) ≤ M_c := by
              intro u hu
              have hu_mem : u ∈ Icc (c - 1) (c + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
              have hle_sup : |F (u : ℂ)| ≤
                  sSup ((fun x : ℝ ↦ |F (x : ℂ)|) '' Icc (c - 1) (c + 1)) :=
                le_csSup ((isCompact_Icc.image (hF_real_cont.abs)).bddAbove) ⟨u, hu_mem, rfl⟩
              dsimp [M_c]; linarith [le_abs_self (F (u : ℂ))]
            rw [intervalIntegral.integral_of_le (by linarith)]
            calc Real.pi⁻¹ * ∫ u in Ioc (c - δn) (c + δn), F (u : ℂ)
                ≤ Real.pi⁻¹ * ∫ _ in Ioc (c - δn) (c + δn), M_c :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_mono_on hF_real_cont.integrableOn_Ioc
                      (integrableOn_const (by simp)) measurableSet_Ioc hbound_u)
                    (inv_nonneg.mpr Real.pi_pos.le)
              _ = Real.pi⁻¹ * (2 * M_c) * (1 / ((n : ℝ) + 1)) := by
                  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
                  dsimp [δn]; ring
          · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.pi⁻¹ * (2 * M_c))
        have hreal0 : ν_w.real {c} = 0 :=
          le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hle_eps))
            measureReal_nonneg
        have hfin_c : ν_w {c} ≠ ⊤ :=
          ne_top_of_le_ne_top (hν_fin_Icc c c).ne
            (measure_mono (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩))
        exact (measureReal_eq_zero_iff hfin_c).mp hreal0
      have hν_Ioc_real : ν_w.real (Ioc a₀ b₀) = Real.pi⁻¹ * ∫ u in a₀..b₀, F (u : ℂ) := by
        have hsum0 := hν_sum a₀ b₀ hab₀
        have hoo_m : ν_w (Ioo a₀ b₀) = ν_w (Ioc a₀ b₀) := by
          rw [← Ioo_union_right hab₀,
            measure_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton b₀),
            hν_atom b₀, add_zero]
        have hcc_m : ν_w (Icc a₀ b₀) = ν_w (Ioc a₀ b₀) := by
          rw [← Ioc_union_left hab₀.le,
            measure_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton a₀),
            hν_atom a₀, add_zero]
        have hoo : ν_w.real (Ioo a₀ b₀) = ν_w.real (Ioc a₀ b₀) :=
          congrArg ENNReal.toReal hoo_m
        have hcc : ν_w.real (Icc a₀ b₀) = ν_w.real (Ioc a₀ b₀) :=
          congrArg ENNReal.toReal hcc_m
        rw [hoo, hcc] at hsum0
        linarith
      have hμ_Ioc_real : μ_F (Ioc a₀ b₀) =
          ENNReal.ofReal (Real.pi⁻¹ * ∫ u in a₀..b₀, F (u : ℂ)) := by
        rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
          (hF_real_cont.const_mul Real.pi⁻¹).integrableOn_Ioc
          (ae_of_all _ fun u ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hF_bd_nonneg u)),
          integral_const_mul, ← intervalIntegral.integral_of_le hab₀.le]
      have hfin_Ioc : ν_w (Ioc a₀ b₀) ≠ ⊤ :=
        ne_top_of_le_ne_top (hν_fin_Icc a₀ b₀).ne (measure_mono Ioc_subset_Icc_self)
      rw [hμ_Ioc_real, ← hν_Ioc_real, Measure.real, ENNReal.ofReal_toReal hfin_Ioc]
    have h_ν_eq_μ : ρ.withDensity (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) = μ_F := by
      refine Measure.ext_of_Ioc' _ _ (fun a b hab ↦ ?_) (fun a b hab ↦ h_Ioc_eq a b hab)
      rw [h_Ioc_eq a b hab]
      exact (hμF_fin_Ioc a b).ne
    have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) := by fun_prop
    have hw_ne0 : ∀ᵐ x : ℝ ∂ρ, ENNReal.ofReal (1 + x ^ 2) ≠ 0 :=
      ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hw_netop : ∀ᵐ x : ℝ ∂ρ, ENNReal.ofReal (1 + x ^ 2) ≠ ⊤ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
    have hinv := withDensity_inv_same hw_meas hw_ne0 hw_netop
    rw [← hinv, h_ν_eq_μ]
    have hμF_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hF_real_cont.measurable)
    have hinv_meas : Measurable (fun x : ℝ ↦ (ENNReal.ofReal (1 + x ^ 2))⁻¹) := hw_meas.inv
    dsimp only [μ_F]
    rw [← withDensity_mul volume hμF_meas hinv_meas]
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hF_bd_nonneg t))]
  have h_lint_fin : ∫⁻ t : ℝ, ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2)) < ⊤ := by
    have h1 := measure_lt_top ρ univ
    rwa [hρ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hF_real_cont : Continuous (fun t : ℝ ↦ F (t : ℂ)) :=
    hF_cont.comp_continuous Complex.continuous_ofReal fun t ↦ hUH (by simp)
  have hdens_meas : Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul hF_real_cont.measurable).div
      (measurable_const.add (measurable_id.pow_const 2)))
  have hint_pi : Integrable (fun t : ℝ ↦ Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2)) volume := by
    refine ⟨(hF_real_cont.const_mul Real.pi⁻¹ |>.div (by fun_prop) fun t ↦ by positivity)
      |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦
      div_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hF_bd_nonneg t)) (by positivity))]
    exact h_lint_fin
  have hint_boundary : Integrable (fun t : ℝ ↦ F (t : ℂ) / (1 + t ^ 2)) volume := by
    simpa [mul_div_assoc, mul_inv_cancel_left₀ Real.pi_ne_zero] using hint_pi.const_mul Real.pi
  refine ⟨hc_nonneg, hint_boundary, fun u v hv ↦ ?_⟩
  rw [hF_rep u v hv]
  congr 1
  rw [hρ_eq, integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change (ENNReal.ofReal (Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2))).toReal •
      (v * (1 + t ^ 2) / ((t - u) ^ 2 + v ^ 2)) =
    Real.pi⁻¹ * (F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)))
  have hnn : 0 ≤ Real.pi⁻¹ * F (t : ℂ) / (1 + t ^ 2) :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hF_bd_nonneg t)) (by positivity)
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have htu : (t - u) ^ 2 + v ^ 2 = (u - t) ^ 2 + v ^ 2 := by ring
  rw [htu]
  field_simp [h1t, Real.pi_ne_zero]

/-- Weighted boundary integrability `∫ |F(t)| / (1 + t²) dt < ∞` of a harmonic function on a
neighborhood of the closed upper half-plane that is nonnegative on `{z : ℂ | 0 < z.im}`. -/
theorem integrable_boundary_mul_poissonKernel {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) :
    Integrable (fun t : ℝ ↦ F (t : ℂ) / (1 + t ^ 2)) volume := by
  exact (nevanlinna_im_and_stieltjes_inversion hF hnonneg).2.1

/-- Nonnegativity of the asymptotic linear slope `poissonLinearSlope F` when `F` is harmonic on a
neighborhood of `{z : ℂ | 0 ≤ z.im}` and nonnegative on `{z : ℂ | 0 < z.im}`. -/
theorem poissonLinearSlope_nonneg {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) :
    0 ≤ poissonLinearSlope F := by
  exact (nevanlinna_im_and_stieltjes_inversion hF hnonneg).1

/-- Poisson–Herglotz integral representation on the upper half-plane: every harmonic function `F`
in a neighborhood of `{z : ℂ | 0 ≤ z.im}` that is nonnegative on `{z : ℂ | 0 < z.im}` equals
`poissonLinearSlope F * v + π⁻¹ ∫_ℝ F(t) * v / ((u - t)² + v²) dt` for all `u ∈ ℝ` and `v > 0`. -/
theorem harmonic_eq_poisson_integral_add_linear {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    F ((u : ℂ) + (v : ℂ) * Complex.I) =
      poissonLinearSlope F * v +
        Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) := by
  exact (nevanlinna_im_and_stieltjes_inversion hF hnonneg).2.2 u v hv

private theorem boundary_nonneg_and_poisson_integrable {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) (u : ℝ) :
    (∀ t : ℝ, 0 ≤ F (t : ℂ)) ∧
      ∀ {y : ℝ}, 0 < y →
        Integrable (fun t : ℝ ↦ F (t : ℂ) * (y / ((u - t) ^ 2 + y ^ 2))) volume := by
  let U : Set ℂ := {z : ℂ | 0 ≤ z.im}
  have hUH : {z : ℂ | 0 ≤ z.im} ⊆ U := Subset.rfl
  have hint_bd := integrable_boundary_mul_poissonKernel hF hnonneg
  have hF_cont : ContinuousOn F U := fun z hz ↦ ((hF z hz).1.continuousAt).continuousWithinAt
  have hF_bd_nn : ∀ t : ℝ, 0 ≤ F (t : ℂ) := by
    intro t
    have hc_t : ContinuousAt F (t : ℂ) := (hF (t : ℂ) (hUH (by simp))).1.continuousAt
    have hseq : Tendsto (fun n : ℕ ↦ (t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (t : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (t : ℂ))).add
        ((Complex.continuous_ofReal.tendsto 0 |>.comp
          tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I)
    refine ge_of_tendsto (hc_t.tendsto.comp hseq) (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_im : ((t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im =
        1 / ((n : ℝ) + 1) := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
        add_zero, zero_add]
    exact hnonneg _ (by rw [hn_im]; positivity)
  refine ⟨hF_bd_nn, fun {y} hy ↦ ?_⟩
  let Cy : ℝ := y * (1 + (|u| + 1) ^ 2) / (min 1 (y ^ 2))
  have hCy_pos : 0 < min 1 (y ^ 2) := lt_min one_pos (sq_pos_of_pos hy)
  refine (hint_bd.const_mul Cy).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · have hF_real_cont : Continuous (fun t : ℝ ↦ F (t : ℂ)) :=
      hF_cont.comp_continuous Complex.continuous_ofReal fun t ↦ hUH (by simp)
    have hker_cont : Continuous (fun t : ℝ ↦ y / ((u - t) ^ 2 + y ^ 2)) :=
      continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun t ↦ by positivity
    exact (hF_real_cont.mul hker_cont).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF_bd_nn t) (by positivity))]
    have hrat : y / ((u - t) ^ 2 + y ^ 2) ≤ Cy / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rcases le_or_gt |t| (|u| + 1) with ht_le | ht_gt
      · have ht_sq : 1 + t ^ 2 ≤ 1 + (|u| + 1) ^ 2 := by
          have := (sq_abs t).symm.trans_le (pow_le_pow_left₀ (abs_nonneg t) ht_le 2)
          linarith
        have hmin : min 1 (y ^ 2) ≤ (u - t) ^ 2 + y ^ 2 :=
          (min_le_right 1 (y ^ 2)).trans (by linarith [sq_nonneg (u - t)])
        calc y * (1 + t ^ 2)
            ≤ y * (1 + (|u| + 1) ^ 2) := mul_le_mul_of_nonneg_left ht_sq hy.le
          _ = Cy * min 1 (y ^ 2) := by dsimp [Cy]; field_simp [hCy_pos.ne']
          _ ≤ Cy * ((u - t) ^ 2 + y ^ 2) :=
              mul_le_mul_of_nonneg_left hmin (by dsimp [Cy]; positivity)
      · have htri : |t| - |u| ≤ |u - t| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub t u
        have ht_ut : |t| ≤ (|u| + 1) * |u - t| := by
          have h1 : 1 < |t| - |u| := by linarith
          have h2 : |u| ≤ |u| * |u - t| := by
            calc |u| = |u| * 1 := (mul_one _).symm
              _ ≤ |u| * |u - t| :=
                mul_le_mul_of_nonneg_left (h1.le.trans htri) (abs_nonneg u)
          linarith
        have hsq_t : t ^ 2 ≤ (|u| + 1) ^ 2 * (u - t) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg t) ht_ut 2
          simpa [mul_pow, sq_abs] using this
        have hmin_ut : min 1 (y ^ 2) * (1 + t ^ 2) ≤
            (1 + (|u| + 1) ^ 2) * ((u - t) ^ 2 + y ^ 2) := by
          have hm1 : min 1 (y ^ 2) ≤ 1 := min_le_left _ _
          have hm2 : min 1 (y ^ 2) ≤ y ^ 2 := min_le_right _ _
          have hm_nn : 0 ≤ min 1 (y ^ 2) := hCy_pos.le
          nlinarith [sq_nonneg (u - t), sq_nonneg t]
        calc y * (1 + t ^ 2)
            = (y / min 1 (y ^ 2)) * (min 1 (y ^ 2) * (1 + t ^ 2)) := by
              field_simp [hCy_pos.ne']
          _ ≤ (y / min 1 (y ^ 2)) * ((1 + (|u| + 1) ^ 2) * ((u - t) ^ 2 + y ^ 2)) :=
              mul_le_mul_of_nonneg_left hmin_ut (by positivity)
          _ = Cy * ((u - t) ^ 2 + y ^ 2) := by dsimp [Cy]; ring
    calc F (t : ℂ) * (y / ((u - t) ^ 2 + y ^ 2))
        ≤ F (t : ℂ) * (Cy / (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hrat (hF_bd_nn t)
      _ = Cy * (F (t : ℂ) / (1 + t ^ 2)) := by ring

/-- Two-sided Harnack height comparison on vertical lines in the upper half-plane: for `v, w > 0`
with `|w - v| < v / 3`, `(1 / 2) * F(u + i v) ≤ F(u + i w) ≤ 2 * F(u + i v)`. -/
theorem harmonic_upperHalfPlane_height_comparison {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) (u : ℝ) {v w : ℝ} (hv : 0 < v)
    (hwv : |w - v| < v / 3) :
    (1 / 2 : ℝ) * F ((u : ℂ) + (v : ℂ) * Complex.I) ≤
      F ((u : ℂ) + (w : ℂ) * Complex.I) ∧
      F ((u : ℂ) + (w : ℂ) * Complex.I) ≤
        2 * F ((u : ℂ) + (v : ℂ) * Complex.I) := by
  have hw_bounds := abs_lt.mp hwv
  have hw_lo : (2 / 3 : ℝ) * v < w := by linarith
  have hw_hi : w < (4 / 3 : ℝ) * v := by linarith
  have hw : 0 < w := by linarith
  have hc_nn := poissonLinearSlope_nonneg hF hnonneg
  obtain ⟨hF_bd_nn, hint_P⟩ := boundary_nonneg_and_poisson_integrable hF hnonneg u
  have hker_cmp : ∀ t : ℝ,
      (1 / 2 : ℝ) * (v / ((u - t) ^ 2 + v ^ 2)) ≤ w / ((u - t) ^ 2 + w ^ 2) ∧
        w / ((u - t) ^ 2 + w ^ 2) ≤ 2 * (v / ((u - t) ^ 2 + v ^ 2)) := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - t), mul_pos hv hw]
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (u - t), mul_pos hv hw]
  rw [harmonic_eq_poisson_integral_add_linear hF hnonneg u hv,
    harmonic_eq_poisson_integral_add_linear hF hnonneg u hw]
  have hint_v := hint_P hv
  have hint_w := hint_P hw
  have hI_lo : (1 / 2 : ℝ) * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) ≤
      ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_v.const_mul (1 / 2 : ℝ)) hint_w fun t ↦ ?_
    calc (1 / 2 : ℝ) * (F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)))
        = F (t : ℂ) * ((1 / 2 : ℝ) * (v / ((u - t) ^ 2 + v ^ 2))) := by ring
      _ ≤ F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) :=
          mul_le_mul_of_nonneg_left (hker_cmp t).1 (hF_bd_nn t)
  have hI_hi : ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) ≤
      2 * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_mono hint_w (hint_v.const_mul 2) fun t ↦ ?_
    calc F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2))
        ≤ F (t : ℂ) * (2 * (v / ((u - t) ^ 2 + v ^ 2))) :=
          mul_le_mul_of_nonneg_left (hker_cmp t).2 (hF_bd_nn t)
      _ = 2 * (F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2))) := by ring
  have hpi_lo := mul_le_mul_of_nonneg_left hI_lo (inv_nonneg.mpr Real.pi_pos.le)
  have hpi_hi := mul_le_mul_of_nonneg_left hI_hi (inv_nonneg.mpr Real.pi_pos.le)
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Two-sided Harnack scale comparison on vertical lines in the upper half-plane: for
`0 < lam ≤ 1`, `v > 0`, and `v ≤ w ≤ v / lam`,
`lam ^ 2 * F(u + i v) ≤ F(u + i w) ∧ F(u + i w) ≤ lam⁻¹ * F(u + i v)`. -/
theorem harmonic_upperHalfPlane_scale_comparison {F : ℂ → ℝ}
    (hF : HarmonicOnNhd F {z : ℂ | 0 ≤ z.im})
    (hnonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ F z) (u : ℝ) {lam v w : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hv : 0 < v)
    (hvw_lo : v ≤ w) (hvw_hi : w ≤ v / lam) :
    lam ^ 2 * F ((u : ℂ) + (v : ℂ) * Complex.I) ≤
      F ((u : ℂ) + (w : ℂ) * Complex.I) ∧
      F ((u : ℂ) + (w : ℂ) * Complex.I) ≤
        lam⁻¹ * F ((u : ℂ) + (v : ℂ) * Complex.I) := by
  have hw : 0 < w := hv.trans_le hvw_lo
  have hlw : lam * w ≤ v := by
    have := (le_div_iff₀ hlam0).mp hvw_hi
    linarith
  have hlam_sq : lam ^ 2 ≤ 1 := by nlinarith
  have hlam2w : lam ^ 2 * w ≤ v := by
    have h1 : lam ^ 2 * w ≤ lam * w := by nlinarith
    exact h1.trans hlw
  have hw_inv : w ≤ lam⁻¹ * v := by rwa [div_eq_inv_mul] at hvw_hi
  have hlam_v_le_w : lam ^ 2 * v ≤ w := (mul_le_of_le_one_left hv.le hlam_sq).trans hvw_lo
  have hc_nn := poissonLinearSlope_nonneg hF hnonneg
  obtain ⟨hF_bd_nn, hint_P⟩ := boundary_nonneg_and_poisson_integrable hF hnonneg u
  have hker_cmp : ∀ t : ℝ,
      lam ^ 2 * (v / ((u - t) ^ 2 + v ^ 2)) ≤ w / ((u - t) ^ 2 + w ^ 2) ∧
        w / ((u - t) ^ 2 + w ^ 2) ≤ lam⁻¹ * (v / ((u - t) ^ 2 + v ^ 2)) := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (lam ^ 2 * v) * (u - t) ^ 2 ≤ w * (u - t) ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_v_le_w (sq_nonneg _)
      have h2 : (lam ^ 2 * v) * w ^ 2 ≤ w * v ^ 2 := by
        calc (lam ^ 2 * v) * w ^ 2 = (v * w) * (lam ^ 2 * w) := by ring
          _ ≤ (v * w) * v := mul_le_mul_of_nonneg_left hlam2w (mul_pos hv hw).le
          _ = w * v ^ 2 := by ring
      linarith
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_vw : v ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hv.le hvw_lo 2
      exact mul_le_mul hw_inv (by linarith) (by positivity) (by positivity)
  rw [harmonic_eq_poisson_integral_add_linear hF hnonneg u hv,
    harmonic_eq_poisson_integral_add_linear hF hnonneg u hw]
  have hint_v := hint_P hv
  have hint_w := hint_P hw
  have hI_lo : lam ^ 2 * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) ≤
      ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_v.const_mul (lam ^ 2)) hint_w fun t ↦ ?_
    calc lam ^ 2 * (F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)))
        = F (t : ℂ) * (lam ^ 2 * (v / ((u - t) ^ 2 + v ^ 2))) := by ring
      _ ≤ F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) :=
          mul_le_mul_of_nonneg_left (hker_cmp t).1 (hF_bd_nn t)
  have hI_hi : ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) ≤
      lam⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_mono hint_w (hint_v.const_mul lam⁻¹) fun t ↦ ?_
    calc F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2))
        ≤ F (t : ℂ) * (lam⁻¹ * (v / ((u - t) ^ 2 + v ^ 2))) :=
          mul_le_mul_of_nonneg_left (hker_cmp t).2 (hF_bd_nn t)
      _ = lam⁻¹ * (F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2))) := by ring
  have hpi_lo := mul_le_mul_of_nonneg_left hI_lo (inv_nonneg.mpr Real.pi_pos.le)
  have hpi_hi := mul_le_mul_of_nonneg_left hI_hi (inv_nonneg.mpr Real.pi_pos.le)
  have hlin_lo : lam ^ 2 * (poissonLinearSlope F * v) ≤ poissonLinearSlope F * w := by
    calc lam ^ 2 * (poissonLinearSlope F * v)
        = poissonLinearSlope F * (lam ^ 2 * v) := by ring
      _ ≤ poissonLinearSlope F * w := mul_le_mul_of_nonneg_left hlam_v_le_w hc_nn
  have hlin_hi : poissonLinearSlope F * w ≤ lam⁻¹ * (poissonLinearSlope F * v) := by
    calc poissonLinearSlope F * w
        ≤ poissonLinearSlope F * (lam⁻¹ * v) := mul_le_mul_of_nonneg_left hw_inv hc_nn
      _ = lam⁻¹ * (poissonLinearSlope F * v) := by ring
  refine ⟨?_, ?_⟩
  · calc lam ^ 2 * (poissonLinearSlope F * v +
          Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2)))
        = lam ^ 2 * (poissonLinearSlope F * v) +
            Real.pi⁻¹ * (lam ^ 2 * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2))) := by ring
      _ ≤ poissonLinearSlope F * w +
            Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2)) :=
          add_le_add hlin_lo hpi_lo
  · calc poissonLinearSlope F * w +
          Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (w / ((u - t) ^ 2 + w ^ 2))
        ≤ lam⁻¹ * (poissonLinearSlope F * v) +
            Real.pi⁻¹ * (lam⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2))) :=
          add_le_add hlin_hi hpi_hi
      _ = lam⁻¹ * (poissonLinearSlope F * v +
            Real.pi⁻¹ * ∫ t : ℝ, F (t : ℂ) * (v / ((u - t) ^ 2 + v ^ 2))) := by ring

end Papers.arxiv_2011_05909

end
