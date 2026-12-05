module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ConformalRadius
public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Papers.arxiv_2011_15022.SpanMetric

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Explicit Model Domains, Real-Analyticity, and Metric Comparisons for the Span Metric

This module establishes under standard Lean axioms the explicit model-domain formulas,
conformal-radius identity, bivariate real-analyticity and anti-diagonal uniqueness, and
Carathéodory–Kobayashi comparison bounds for the reduced Bergman kernel and span metric from
Amar Deep Sarkar, *Boundary behaviour of the Span metric and its higher-order curvatures*
(`arXiv:2011.15022v1`):

1. **Explicit formulas and conformal radius**: closed-form reduced Bergman kernels and span
   metrics on `Metric.ball (0 : ℂ) 1`, general Euclidean balls `Metric.ball z₀ r₀`,
   `UpperHalfPlane.upperHalfPlaneSet`, and general open half-spaces `openHalfSpace ω`, together
   with `spanMetric D z = (Complex.conformalRadius z D)⁻¹ ^ 2` on simply connected proper domains.
2. **Bivariate holomorphic polarization, real-analyticity, and anti-diagonal uniqueness**:
   joint analyticity of locally bounded separately holomorphic maps on `ℂ × ℂ`, analyticity of
   `reducedBergmanPolar D`, real-analyticity and `C^∞` smoothness of `spanMetric D`, and the
   anti-diagonal identity theorem on `U ×ˢ (starRingEnd ℂ '' U)`.
3. **Uniform comparability and Carathéodory–Kobayashi bounds**: `UniformlyComparableOn`,
   `caratheodoryReiffenOn_le_kobayashiMetric` (comparing `Complex.caratheodoryReiffenOn D z 1` and
   `Complex.kobayashiMetric D z 1`), and `kobayashiMetric_le_inv_infDist`.

## Main declarations

* `Papers.arxiv_2011_15022.reducedBergmanKernel_unitDisk`,
  `Papers.arxiv_2011_15022.spanMetric_unitDisk`,
  `Papers.arxiv_2011_15022.reducedBergmanKernel_ball`,
  `Papers.arxiv_2011_15022.spanMetric_ball`.
* `Papers.arxiv_2011_15022.reducedBergmanKernel_upperHalfPlane`,
  `Papers.arxiv_2011_15022.spanMetric_upperHalfPlane`,
  `Papers.arxiv_2011_15022.openHalfSpace`,
  `Papers.arxiv_2011_15022.reducedBergmanKernel_openHalfSpace`,
  `Papers.arxiv_2011_15022.spanMetric_openHalfSpace`.
* `Papers.arxiv_2011_15022.spanMetric_eq_inv_conformalRadius_sq`.
* `Papers.arxiv_2011_15022.reducedBergmanPolar`,
  `Papers.arxiv_2011_15022.analyticOnNhd_reducedBergmanPolar`,
  `Papers.arxiv_2011_15022.analyticOnNhd_real_spanMetric`,
  `Papers.arxiv_2011_15022.contDiffOn_spanMetric`,
  `Papers.arxiv_2011_15022.eqOn_of_analyticOnNhd_prod_conj_of_diag_eq`.
* `Papers.arxiv_2011_15022.UniformlyComparableOn`,
  `Papers.arxiv_2011_15022.caratheodoryReiffenOn_le_kobayashiMetric`,
  `Papers.arxiv_2011_15022.kobayashiMetric_le_inv_infDist`.

## Source correspondence

* `main.tex`, Section 1 (lines 242–253, 290), Section 2 (line 395),
  and Section 3 (lines 451–475, 553–595).

## Formalization Notes

In `main.tex` line 555 (`arXiv:2011.15022v1`), the display writes
`s_{B(z_0, r_0)}(z) = (r_0 / (r_0^2 - |z|^2))^2` (omitting the center shift `z_0` in the norm);
the translation-invariant ball formula is `(r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2)) ^ 2`, proved in
`spanMetric_ball`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2011_15022

/-! ### 1. Explicit Formulas on Model Domains and Conformal Radius -/

private lemma bijOn_unitDiscMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    BijOn (fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w)) (ball 0 1) (ball 0 1) := by
  refine ⟨TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha,
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha).injOn, fun w hw ↦ ?_⟩
  have ha_neg : ‖-a‖ < 1 := by simpa using ha
  refine ⟨(w - -a) / (1 - starRingEnd ℂ (-a) * w),
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw, ?_⟩
  simpa only [neg_neg] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_neg hw

private lemma volume_real_ball_complex (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.toReal_ofReal (by positivity), NNReal.coe_real_pi, mul_comm]

private lemma integral_ball_one_eq_pi_smul_of_differentiableOn {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hint : IntegrableOn g (ball (0 : ℂ) 1) volume) :
    ∫ w in ball (0 : ℂ) 1, g w = Real.pi • g 0 := by
  have hharm : InnerProductSpace.HarmonicOnNhd g (ball (0 : ℂ) 1) := fun w hw ↦
    (hg.analyticAt (isOpen_ball.mem_nhds hw)).harmonicAt
  have htend_lhs : Tendsto (fun r : ℝ ↦ ∫ w in ball (0 : ℂ) r, g w)
      (𝓝[<] 1) (𝓝 (∫ w in ball (0 : ℂ) 1, g w)) := by
    have hmeas_ind : ∀ᶠ r : ℝ in 𝓝[<] 1,
        AEStronglyMeasurable ((ball (0 : ℂ) r).indicator g) volume := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((hint.mono_set (ball_subset_ball (le_of_lt hr))).integrable_indicator
        measurableSet_ball).aestronglyMeasurable
    have hdom : ∀ᶠ r : ℝ in 𝓝[<] 1,
        ∀ᵐ w ∂volume, ‖(ball (0 : ℂ) r).indicator g w‖ ≤
          ‖(ball (0 : ℂ) 1).indicator g w‖ := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine Eventually.of_forall fun w ↦ ?_
      by_cases hwr : w ∈ ball (0 : ℂ) r
      · have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (le_of_lt hr) hwr
        simp [hwr, hw1]
      · simp [hwr]
    have hlim : ∀ᵐ w ∂volume, Tendsto (fun r : ℝ ↦ (ball (0 : ℂ) r).indicator g w)
        (𝓝[<] 1) (𝓝 ((ball (0 : ℂ) 1).indicator g w)) := by
      refine Eventually.of_forall fun w ↦ ?_
      by_cases hw1 : w ∈ ball (0 : ℂ) 1
      · refine tendsto_const_nhds.congr' ?_
        have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw1
        filter_upwards [Ioo_mem_nhdsLT hw_norm] with r hr
        rw [indicator_of_mem hw1, indicator_of_mem (mem_ball_zero_iff.mpr hr.1)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hwr : w ∉ ball (0 : ℂ) r := fun h ↦ hw1 (ball_subset_ball (le_of_lt hr) h)
        rw [indicator_of_notMem hw1, indicator_of_notMem hwr]
    simpa only [integral_indicator measurableSet_ball] using
      tendsto_integral_filter_of_dominated_convergence
        (fun w ↦ ‖(ball (0 : ℂ) 1).indicator g w‖) hmeas_ind hdom
        (hint.integrable_indicator measurableSet_ball).norm hlim
  have htend_rhs : Tendsto (fun r : ℝ ↦ (Real.pi * r ^ 2) • g 0)
      (𝓝[<] 1) (𝓝 (Real.pi • g 0)) := by
    have hc : Continuous (fun r : ℝ ↦ (Real.pi * r ^ 2) • g 0) := by fun_prop
    have ht := (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [one_pow, mul_one] using ht
  refine tendsto_nhds_unique htend_lhs (htend_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hmvt := (hharm.mono (closedBall_subset_ball hr.2)).setIntegral_ball_eq (μ := volume)
  rw [volume_real_ball_complex 0 hr.1.le] at hmvt
  exact hmvt.symm

private lemma reducedBergmanKernel_unitDisk_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reducedBergmanKernel (ball (0 : ℂ) 1) z 0 = (Real.pi : ℂ)⁻¹ := by
  have hfin : Fact (volume (ball (0 : ℂ) 1) < ⊤) := ⟨isBounded_ball.measure_lt_top⟩
  let K : ℂ → ℂ := fun _ ↦ (Real.pi : ℂ)⁻¹
  have hG_der : EqOn (deriv (fun w : ℂ ↦ (Real.pi : ℂ)⁻¹ * w)) K (ball (0 : ℂ) 1) := fun w _ ↦ by
    have hd := ((hasDerivAt_id w).const_mul (Real.pi : ℂ)⁻¹).deriv
    dsimp only [id] at hd
    simpa only [K, mul_one] using hd
  refine (eqOn_reducedBergmanKernel_of_reproducing isOpen_ball (mem_ball_self zero_lt_one)
    ⟨fun w ↦ (Real.pi : ℂ)⁻¹ * w, (differentiable_id.const_mul _).differentiableOn,
      hG_der, memLp_const _⟩ (fun f hf ↦ ?_) hz).symm
  have hmvt := integral_ball_one_eq_pi_smul_of_differentiableOn
    (hf.differentiableOn.deriv isOpen_ball) (hf.memLp_deriv.integrable one_le_two)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc deriv f 0 = (Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) * deriv f 0) := by field_simp [hpi_ne]
    _ = (Real.pi : ℂ)⁻¹ * ∫ w in ball (0 : ℂ) 1, deriv f w := by
        rw [← Complex.real_smul, hmvt]
    _ = ∫ w in ball (0 : ℂ) 1, deriv f w * starRingEnd ℂ (K w) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        simp [K, mul_comm]

/-- Explicit closed-form formula for the reduced Bergman kernel of the open unit disk
`Metric.ball (0 : ℂ) 1`:
`\tilde{K}_{\mathbb{D}}(z, ζ) = 1 / (π * (1 - z * conj ζ) ^ 2)`. -/
theorem reducedBergmanKernel_unitDisk {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    reducedBergmanKernel (ball (0 : ℂ) 1) z ζ =
      1 / ((Real.pi : ℂ) * (1 - z * starRingEnd ℂ ζ) ^ 2) := by
  have hζ_norm : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let φ : ℂ → ℂ := fun w ↦ (w - ζ) / (1 - starRingEnd ℂ ζ * w)
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hζ_norm
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    bijOn_unitDiscMoebius hζ_norm
  have hφζ : φ ζ = 0 := by simp [φ]
  have hden_z : 1 - starRingEnd ℂ ζ * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz_norm.le hζ_norm
  have hden_ζ : 1 - starRingEnd ℂ ζ * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ_norm.le hζ_norm
  have hdφ_z : deriv φ z = (1 - starRingEnd ℂ ζ * ζ) / (1 - starRingEnd ℂ ζ * z) ^ 2 :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula ζ z hden_z).deriv
  have hdφ_ζ : deriv φ ζ = (1 - starRingEnd ℂ ζ * ζ) / (1 - starRingEnd ℂ ζ * ζ) ^ 2 :=
    (TauCeti.hasDerivAt_unitDiscMoebiusFormula ζ ζ hden_ζ).deriv
  rw [reducedBergmanKernel_biholomorph isOpen_ball isOpen_ball hφ_diff hφ_bij hz hζ,
    hφζ, reducedBergmanKernel_unitDisk_zero (hφ_bij.mapsTo hz), hdφ_z, hdφ_ζ]
  have hself_real : starRingEnd ℂ (1 - starRingEnd ℂ ζ * ζ) = 1 - starRingEnd ℂ ζ * ζ := by
    simp [mul_comm]
  have hden_z' : 1 - z * starRingEnd ℂ ζ ≠ 0 := by rwa [mul_comm] at hden_z
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [map_div₀, map_pow, hself_real]
  field_simp [hden_z, hden_z', hden_ζ, hpi_ne]

/-- Explicit closed-form formula for the span metric of the open unit disk `Metric.ball (0 : ℂ) 1`:
`spanMetric (ball 0 1) z = 1 / (1 - ‖z‖ ^ 2) ^ 2`. -/
theorem spanMetric_unitDisk {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    spanMetric (ball (0 : ℂ) 1) z = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel isOpen_ball hz,
    reducedBergmanKernel_unitDisk hz hz]
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : (1 : ℂ) - z * starRingEnd ℂ z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsq, Complex.ofReal_sub, Complex.ofReal_one]
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [h1]
  have hcast : (1 : ℂ) / ((Real.pi : ℂ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) =
      ((1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  field_simp [hpi_ne, hden_pos.ne']

/-- Explicit closed-form formula for the reduced Bergman kernel of a general Euclidean ball
`Metric.ball z₀ r₀` (`0 < r₀`). -/
theorem reducedBergmanKernel_ball {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {z ζ : ℂ}
    (hz : z ∈ ball z₀ r₀) (hζ : ζ ∈ ball z₀ r₀) :
    reducedBergmanKernel (ball z₀ r₀) z ζ =
      (r₀ : ℂ) ^ 2 / ((Real.pi : ℂ) * ((r₀ : ℂ) ^ 2 - (z - z₀) * starRingEnd ℂ (ζ - z₀)) ^ 2) := by
  let φ : ℂ → ℂ := fun w ↦ (w - z₀) / (r₀ : ℂ)
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hφ_diff : DifferentiableOn ℂ φ (ball z₀ r₀) :=
    ((differentiable_id.sub_const z₀).div_const (r₀ : ℂ)).differentiableOn
  have hφ_bij : BijOn φ (ball z₀ r₀) (ball 0 1) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ h ↦ ?_, fun u hu ↦ ?_⟩
    · rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hw
      simp [φ, Complex.norm_real, Real.norm_of_nonneg hr₀.le, div_lt_one hr₀, hw]
    · exact sub_left_inj.mp ((div_left_inj₀ hr₀_ne).mp h)
    · refine ⟨z₀ + (r₀ : ℂ) * u, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr₀.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hr₀).trans_eq (mul_one r₀)
      · dsimp only [φ]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr₀_ne]
  have hdφ : ∀ w, deriv φ w = (r₀ : ℂ)⁻¹ := fun w ↦ by
    have hd := (((hasDerivAt_id w).sub_const z₀).div_const (r₀ : ℂ)).deriv
    dsimp only [id] at hd
    simpa only [φ, one_div] using hd
  rw [reducedBergmanKernel_biholomorph isOpen_ball isOpen_ball hφ_diff hφ_bij hz hζ,
    reducedBergmanKernel_unitDisk (hφ_bij.mapsTo hz) (hφ_bij.mapsTo hζ), hdφ z, hdφ ζ]
  have hconj_r₀ : starRingEnd ℂ ((r₀ : ℂ)⁻¹) = (r₀ : ℂ)⁻¹ := by simp
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden1 : 1 - φ z * starRingEnd ℂ (φ ζ) ≠ 0 := by
    have hz1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hz)
    have hζ1 : ‖φ ζ‖ < 1 := mem_ball_zero_iff.mp (hφ_bij.mapsTo hζ)
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le hζ1
    rwa [mul_comm] at h
  have hden2 : (r₀ : ℂ) ^ 2 - (z - z₀) * starRingEnd ℂ (ζ - z₀) ≠ 0 := by
    have heq : (r₀ : ℂ) ^ 2 - (z - z₀) * starRingEnd ℂ (ζ - z₀) =
        (r₀ : ℂ) ^ 2 * (1 - φ z * starRingEnd ℂ (φ ζ)) := by
      dsimp only [φ]
      rw [map_div₀, Complex.conj_ofReal]
      field_simp [hr₀_ne]
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hr₀_ne) hden1
  rw [hconj_r₀]
  dsimp only [φ]
  rw [map_div₀, Complex.conj_ofReal]
  field_simp [hr₀_ne, hpi_ne, hden1, hden2]

/-- Explicit closed-form formula for the span metric of a Euclidean ball `Metric.ball z₀ r₀`
(`0 < r₀`): `spanMetric (ball z₀ r₀) z = (r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2)) ^ 2`. -/
theorem spanMetric_ball {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : z ∈ ball z₀ r₀) :
    spanMetric (ball z₀ r₀) z = (r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2)) ^ 2 := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel isOpen_ball hz,
    reducedBergmanKernel_ball hr₀ hz hz]
  have hz_dist : ‖z - z₀‖ < r₀ := by rwa [mem_ball, dist_eq_norm] at hz
  have hsq : (z - z₀) * starRingEnd ℂ (z - z₀) = ((‖z - z₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hden_pos : 0 < r₀ ^ 2 - ‖z - z₀‖ ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hcast : ((r₀ : ℂ) ^ 2 /
      ((Real.pi : ℂ) * ((r₀ : ℂ) ^ 2 - (z - z₀) * starRingEnd ℂ (z - z₀)) ^ 2)) =
      ((r₀ ^ 2 / (Real.pi * (r₀ ^ 2 - ‖z - z₀‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
    rw [hsq]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  field_simp [hpi_ne, hden_pos.ne']

private lemma isOpen_upperHalfPlaneSet : IsOpen UpperHalfPlane.upperHalfPlaneSet :=
  isOpen_lt continuous_const Complex.continuous_im

/-- Explicit closed-form formula for the reduced Bergman kernel of the upper half-plane
`UpperHalfPlane.upperHalfPlaneSet = {z : ℂ | 0 < z.im}`:
`\tilde{K}_{\mathbb{H}}(z, ζ) = -1 / (π * (z - conj ζ) ^ 2)`. -/
theorem reducedBergmanKernel_upperHalfPlane {z ζ : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (hζ : ζ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    reducedBergmanKernel UpperHalfPlane.upperHalfPlaneSet z ζ =
      -1 / ((Real.pi : ℂ) * (z - starRingEnd ℂ ζ) ^ 2) := by
  have hz_im : 0 < z.im := hz
  have hζ_im : 0 < ζ.im := hζ
  let φ : ℂ → ℂ := fun w ↦ (w - Complex.I) / (w + Complex.I)
  have hφ_bij : BijOn φ UpperHalfPlane.upperHalfPlaneSet (ball 0 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hφ_diff : DifferentiableOn ℂ φ UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    have hden : w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)
    exact (differentiableWithinAt_id.sub (differentiableWithinAt_const _)).div
      (differentiableWithinAt_id.add (differentiableWithinAt_const _)) hden
  have hdφ : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      deriv φ w = 2 * Complex.I / (w + Complex.I) ^ 2 := fun w hw ↦ by
    have hden : w + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw)
    have hq := ((hasDerivAt_id w).sub_const Complex.I).div
      ((hasDerivAt_id w).add_const Complex.I) hden
    have heq : (1 * (w + Complex.I) - (w - Complex.I) * 1) / (w + Complex.I) ^ 2 =
        2 * Complex.I / (w + Complex.I) ^ 2 := by ring
    rw [← heq]
    exact hq.deriv
  rw [reducedBergmanKernel_biholomorph isOpen_upperHalfPlaneSet isOpen_ball
      hφ_diff hφ_bij hz hζ,
    reducedBergmanKernel_unitDisk (hφ_bij.mapsTo hz) (hφ_bij.mapsTo hζ),
    hdφ z hz, hdφ ζ hζ]
  let w₁ : ℂ := starRingEnd ℂ ζ
  have hzI : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_im.le
  have hζI : ζ + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hζ_im.le
  have hw₁I : w₁ - Complex.I ≠ 0 := by
    intro h0
    apply hζI
    have h1 := congrArg (starRingEnd ℂ) h0
    simpa [w₁] using h1
  have hz_sub_w₁ : z - w₁ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [w₁, Complex.conj_im] at him
    linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconj_φ : starRingEnd ℂ (φ ζ) = (w₁ + Complex.I) / (w₁ - Complex.I) := by
    dsimp only [φ, w₁]
    rw [map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
  have h1_sub : 1 - φ z * starRingEnd ℂ (φ ζ) =
      -2 * Complex.I * (z - w₁) / ((z + Complex.I) * (w₁ - Complex.I)) := by
    rw [hconj_φ]
    dsimp only [φ]
    rw [eq_div_iff (mul_ne_zero hzI hw₁I)]
    field_simp [hzI, hw₁I]
    ring
  have hconj_dφ : starRingEnd ℂ (2 * Complex.I / (ζ + Complex.I) ^ 2) =
      -2 * Complex.I / (w₁ - Complex.I) ^ 2 := by
    simp only [w₁, map_div₀, map_mul, map_pow, Complex.conj_ofNat, Complex.conj_I, map_add,
      ← sub_eq_add_neg]
    ring
  rw [h1_sub, hconj_dφ]
  change 1 / ((Real.pi : ℂ) * (-2 * Complex.I * (z - w₁) /
      ((z + Complex.I) * (w₁ - Complex.I))) ^ 2) *
      (2 * Complex.I / (z + Complex.I) ^ 2) * (-2 * Complex.I / (w₁ - Complex.I) ^ 2) =
    -1 / ((Real.pi : ℂ) * (z - w₁) ^ 2)
  have hsq_num : (-2 * Complex.I * (z - w₁)) ^ 2 = -4 * (z - w₁) ^ 2 := by
    calc (-2 * Complex.I * (z - w₁)) ^ 2
        = 4 * Complex.I ^ 2 * (z - w₁) ^ 2 := by ring
      _ = -4 * (z - w₁) ^ 2 := by rw [Complex.I_sq]; ring
  have hmul_der : (2 * Complex.I / (z + Complex.I) ^ 2) *
      (-2 * Complex.I / (w₁ - Complex.I) ^ 2) =
      4 / ((z + Complex.I) * (w₁ - Complex.I)) ^ 2 := by
    have hmul_num : (2 * Complex.I) * (-2 * Complex.I) = (4 : ℂ) := by
      calc (2 * Complex.I) * (-2 * Complex.I) = -4 * Complex.I ^ 2 := by ring
        _ = 4 := by rw [Complex.I_sq]; ring
    rw [div_mul_div_comm, hmul_num, mul_pow]
  rw [mul_assoc (1 / _), hmul_der, div_pow, hsq_num]
  field_simp [hzI, hw₁I, hz_sub_w₁, hpi_ne]

/-- Explicit closed-form formula for the span metric of the upper half-plane
`UpperHalfPlane.upperHalfPlaneSet`:
`spanMetric UpperHalfPlane.upperHalfPlaneSet z = 1 / (4 * z.im ^ 2)`. -/
theorem spanMetric_upperHalfPlane {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    spanMetric UpperHalfPlane.upperHalfPlaneSet z = 1 / (4 * z.im ^ 2) := by
  have hz_im : 0 < z.im := hz
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel isOpen_upperHalfPlaneSet hz,
    reducedBergmanKernel_upperHalfPlane hz hz]
  have hsub : z - starRingEnd ℂ z = 2 * (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [two_mul]
  have hsq : (z - starRingEnd ℂ z) ^ 2 = -((4 * z.im ^ 2 : ℝ) : ℂ) := by
    rw [hsub]
    push_cast
    calc (2 * (z.im : ℂ) * Complex.I) ^ 2
        = 4 * (z.im : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -((4 : ℂ) * (z.im : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  rw [hsq]
  have hcast : (-1 : ℂ) / ((Real.pi : ℂ) * -((4 * z.im ^ 2 : ℝ) : ℂ)) =
      ((1 / (Real.pi * (4 * z.im ^ 2)) : ℝ) : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have him_ne : ((4 * z.im ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hpi_ne, him_ne]
  rw [hcast, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero, hz_im.ne']

/-- The limiting open half-space `\mathcal{H}_\omega = {z : ℂ | (starRingEnd ℂ ω * z - 1).re < 0}`
associated to a complex normal parameter `ω`. -/
@[expose] def openHalfSpace (ω : ℂ) : Set ℂ :=
  {z : ℂ | (starRingEnd ℂ ω * z - 1).re < 0}

/-- Definitional expansion of `openHalfSpace`. -/
theorem openHalfSpace_def (ω : ℂ) :
    openHalfSpace ω = {z : ℂ | (starRingEnd ℂ ω * z - 1).re < 0} :=
  rfl

@[simp, grind =]
theorem mem_openHalfSpace_iff {ω z : ℂ} :
    z ∈ openHalfSpace ω ↔ (starRingEnd ℂ ω * z).re < 1 := by
  rw [openHalfSpace_def, mem_ofPred_eq, Complex.sub_re, Complex.one_re, sub_lt_zero]

/-- Openness of `openHalfSpace ω`. -/
theorem isOpen_openHalfSpace (ω : ℂ) : IsOpen (openHalfSpace ω) :=
  isOpen_lt (Complex.continuous_re.comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_const

/-- Real convexity of `openHalfSpace ω`. -/
theorem convex_openHalfSpace (ω : ℂ) : Convex ℝ (openHalfSpace ω) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_openHalfSpace_iff] at hz₁ hz₂ ⊢
  have hlin : (starRingEnd ℂ ω * (a • z₁ + b • z₂)).re =
      a * (starRingEnd ℂ ω * z₁).re + b * (starRingEnd ℂ ω * z₂).re := by
    simp [mul_add, Complex.real_smul, mul_left_comm]
  rw [hlin]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hz₂
  · calc a * (starRingEnd ℂ ω * z₁).re + b * (starRingEnd ℂ ω * z₂).re
        < a * 1 + b * 1 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha_pos)
            (mul_le_mul_of_nonneg_left hz₂.le hb)
      _ = 1 := by linarith

/-- The origin belongs to `openHalfSpace ω`. -/
theorem zero_mem_openHalfSpace (ω : ℂ) : (0 : ℂ) ∈ openHalfSpace ω := by
  simp

/-- Simple connectedness of `openHalfSpace ω`. -/
theorem isSimplyConnected_openHalfSpace (ω : ℂ) : IsSimplyConnected (openHalfSpace ω) := by
  have : ContractibleSpace (openHalfSpace ω) :=
    (convex_openHalfSpace ω).contractibleSpace ⟨0, zero_mem_openHalfSpace ω⟩
  exact SimplyConnectedSpace.ofContractible _

/-- For `ω ≠ 0`, `openHalfSpace ω` is a proper subset of `ℂ`. -/
theorem openHalfSpace_ne_univ {ω : ℂ} (hω : ω ≠ 0) : openHalfSpace ω ≠ Set.univ := by
  intro huniv
  let z : ℂ := (2 : ℂ) / starRingEnd ℂ ω
  have hz : z ∈ openHalfSpace ω := huniv ▸ mem_univ z
  rw [mem_openHalfSpace_iff] at hz
  have hconj_ne : starRingEnd ℂ ω ≠ 0 := map_ne_zero_iff _ (RingHom.injective _) |>.mpr hω
  have hmul : starRingEnd ℂ ω * z = 2 := mul_div_cancel₀ 2 hconj_ne
  rw [hmul] at hz
  norm_num at hz

private lemma bijOn_openHalfSpace_to_upperHalfPlane {ω : ℂ} (hω : ω ≠ 0) :
    BijOn (fun z : ℂ ↦ Complex.I * (1 - starRingEnd ℂ ω * z))
      (openHalfSpace ω) UpperHalfPlane.upperHalfPlaneSet := by
  have hconj_ne : starRingEnd ℂ ω ≠ 0 := map_ne_zero_iff _ (RingHom.injective _) |>.mpr hω
  refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun w hw ↦ ?_⟩
  · rw [mem_openHalfSpace_iff] at hz
    change 0 < (Complex.I * (1 - starRingEnd ℂ ω * z)).im
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.sub_re, Complex.one_re]
    linarith
  · have h1 := mul_left_cancel₀ Complex.I_ne_zero h
    exact mul_left_cancel₀ hconj_ne (sub_right_inj.mp h1)
  · refine ⟨(1 + Complex.I * w) / starRingEnd ℂ ω, ?_, ?_⟩
    · rw [mem_openHalfSpace_iff, mul_div_cancel₀ _ hconj_ne]
      have hw_im : 0 < w.im := hw
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub]
      linarith
    · dsimp only
      rw [mul_div_cancel₀ _ hconj_ne]
      have hI : Complex.I * (1 - (1 + Complex.I * w)) = -Complex.I ^ 2 * w := by ring
      rw [hI, Complex.I_sq]
      ring

/-- Explicit closed-form formula for the reduced Bergman kernel of `openHalfSpace ω` (`ω ≠ 0`):
`\tilde{K}_{\mathcal{H}_\omega}(z, ζ) = ‖ω‖ ^ 2 / (π * (2 - conj ω * z - ω * conj ζ) ^ 2)`. -/
theorem reducedBergmanKernel_openHalfSpace {ω z ζ : ℂ} (hω : ω ≠ 0)
    (hz : z ∈ openHalfSpace ω) (hζ : ζ ∈ openHalfSpace ω) :
    reducedBergmanKernel (openHalfSpace ω) z ζ =
      ((‖ω‖ ^ 2 : ℝ) : ℂ) /
        ((Real.pi : ℂ) * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2) := by
  let φ : ℂ → ℂ := fun u ↦ Complex.I * (1 - starRingEnd ℂ ω * u)
  have hφ_bij : BijOn φ (openHalfSpace ω) UpperHalfPlane.upperHalfPlaneSet :=
    bijOn_openHalfSpace_to_upperHalfPlane hω
  have hφ_diff : DifferentiableOn ℂ φ (openHalfSpace ω) :=
    ((differentiable_const (1 : ℂ)).sub (differentiable_id.const_mul _)).const_mul
      Complex.I |>.differentiableOn
  have hdφ : ∀ u, deriv φ u = -Complex.I * starRingEnd ℂ ω := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℂ ↦ 1 - starRingEnd ℂ ω * x) (-starRingEnd ℂ ω) u := by
      simpa using ((hasDerivAt_id u).const_mul (starRingEnd ℂ ω)).const_sub 1
    have hd2 := hd1.const_mul Complex.I
    have heq : Complex.I * -starRingEnd ℂ ω = -Complex.I * starRingEnd ℂ ω := by ring
    rw [← heq]
    exact hd2.deriv
  rw [reducedBergmanKernel_biholomorph (isOpen_openHalfSpace ω) isOpen_upperHalfPlaneSet
      hφ_diff hφ_bij hz hζ,
    reducedBergmanKernel_upperHalfPlane (hφ_bij.mapsTo hz) (hφ_bij.mapsTo hζ),
    hdφ z, hdφ ζ]
  have hsub : φ z - starRingEnd ℂ (φ ζ) =
      Complex.I * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) := by
    dsimp only [φ]
    simp only [map_mul, map_sub, map_one, Complex.conj_I, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  have hden_ne : 2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hz_re := mem_openHalfSpace_iff.mp hz
    have hζ_re := mem_openHalfSpace_iff.mp hζ
    have hζ_re' : (ω * starRingEnd ℂ ζ).re < 1 := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ ω * ζ) = ω * starRingEnd ℂ ζ := by simp
      rw [← hconj, Complex.conj_re]
      exact hζ_re
    rw [Complex.sub_re, Complex.sub_re, Complex.zero_re] at hre
    have h2_re : (2 : ℂ).re = 2 := by norm_num
    linarith
  have hnorm_w : starRingEnd ℂ ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hsub]
  simp only [map_mul, map_neg, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply,
    neg_neg]
  have hI_sq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hnum : (-Complex.I * starRingEnd ℂ ω) * (Complex.I * ω) = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
    calc (-Complex.I * starRingEnd ℂ ω) * (Complex.I * ω)
        = -(Complex.I ^ 2) * (starRingEnd ℂ ω * ω) := by ring
      _ = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by rw [hI_sq, hnorm_w]; ring
  have hsq_I : (Complex.I * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ)) ^ 2 =
      -(2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2 := by
    calc (Complex.I * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ)) ^ 2
        = Complex.I ^ 2 * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2 := by ring
      _ = -(2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2 := by rw [hI_sq]; ring
  rw [hsq_I]
  calc -1 / ((Real.pi : ℂ) * -(2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2) *
          (-Complex.I * starRingEnd ℂ ω) * (Complex.I * ω)
      = -1 / ((Real.pi : ℂ) * -(2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2) *
          ((‖ω‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, hnum]
    _ = ((‖ω‖ ^ 2 : ℝ) : ℂ) /
          ((Real.pi : ℂ) * (2 - starRingEnd ℂ ω * z - ω * starRingEnd ℂ ζ) ^ 2) := by
        field_simp [hpi_ne, hden_ne]

/-- Explicit closed-form formula for the span metric of `openHalfSpace ω` (`ω ≠ 0`):
`spanMetric (openHalfSpace ω) z = ‖ω‖ ^ 2 / (2 - 2 * (starRingEnd ℂ ω * z).re) ^ 2`. -/
theorem spanMetric_openHalfSpace {ω z : ℂ} (hω : ω ≠ 0) (hz : z ∈ openHalfSpace ω) :
    spanMetric (openHalfSpace ω) z =
      ‖ω‖ ^ 2 / (2 - 2 * (starRingEnd ℂ ω * z).re) ^ 2 := by
  rw [spanMetric_eq_pi_mul_reducedBergmanKernel (isOpen_openHalfSpace ω) hz,
    reducedBergmanKernel_openHalfSpace hω hz hz]
  have hz_re : (starRingEnd ℂ ω * z).re < 1 := mem_openHalfSpace_iff.mp hz
  have hden_eq : (2 : ℂ) - starRingEnd ℂ ω * z - ω * starRingEnd ℂ z =
      ((2 - 2 * (starRingEnd ℂ ω * z).re : ℝ) : ℂ) := by
    have hconj : ω * starRingEnd ℂ z = starRingEnd ℂ (starRingEnd ℂ ω * z) := by simp
    rw [hconj]
    apply Complex.ext <;> simp [two_mul] <;> ring
  have hden_pos : 0 < 2 - 2 * (starRingEnd ℂ ω * z).re := by linarith
  rw [hden_eq]
  have hcast : ((‖ω‖ ^ 2 : ℝ) : ℂ) /
      ((Real.pi : ℂ) * ((2 - 2 * (starRingEnd ℂ ω * z).re : ℝ) : ℂ) ^ 2) =
      ((‖ω‖ ^ 2 / (Real.pi * (2 - 2 * (starRingEnd ℂ ω * z).re) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero, hden_pos.ne']

@[simp]
theorem spanMetric_openHalfSpace_zero {ω : ℂ} (hω : ω ≠ 0) :
    spanMetric (openHalfSpace ω) 0 = ‖ω‖ ^ 2 / 4 := by
  rw [spanMetric_openHalfSpace hω (zero_mem_openHalfSpace ω)]
  norm_num

/-- On any simply connected proper open domain `D ⊊ ℂ`, the span metric coincides with the
squared reciprocal of the conformal radius:
`spanMetric D z = (Complex.conformalRadius z D)⁻¹ ^ 2`. -/
theorem spanMetric_eq_inv_conformalRadius_sq {D : Set ℂ} {z : ℂ}
    (hDo : IsOpen D) (hDs : IsSimplyConnected D) (hD : D ≠ Set.univ) (hz : z ∈ D) :
    spanMetric D z = (Complex.conformalRadius z D)⁻¹ ^ 2 := by
  obtain ⟨f, hf⟩ := Complex.exists_hasConformalMap_of_isSimplyConnected hDo hDs hD hz
  have hpull := spanMetric_pullback isOpen_ball hDo hf.differentiableOn hf.bijOn
    (mem_ball_self zero_lt_one)
  rw [hf.apply_zero, spanMetric_unitDisk (mem_ball_self zero_lt_one), norm_zero,
     ← hf.conformalRadius_eq_norm_deriv] at hpull
  have hcr_pos : 0 < Complex.conformalRadius z D := hf.conformalRadius_pos
  norm_num at hpull
  field_simp [hcr_pos.ne']
  linear_combination hpull

/-! ### 2. Bivariate Holomorphic Polarization, Real-Analyticity, and Anti-Diagonal Uniqueness -/

/-- Separate holomorphy + local boundedness on an open subset of `ℂ × ℂ` implies joint
analyticity (`AnalyticOnNhd ℂ`), proved via Cauchy's derivative bound in the second variable to
establish joint continuity followed by Osgood's lemma. -/
theorem analyticOnNhd_of_separately_differentiableOn_of_locallyBounded
    {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) {F : ℂ × ℂ → ℂ}
    (h1 : ∀ p ∈ Ω, DifferentiableAt ℂ (fun z ↦ F (z, p.2)) p.1)
    (h2 : ∀ p ∈ Ω, DifferentiableAt ℂ (fun w ↦ F (p.1, w)) p.2)
    (hbdd : ∀ p ∈ Ω, ∃ U ∈ 𝓝 p, ∃ M : ℝ, ∀ q ∈ U, ‖F q‖ ≤ M) :
    AnalyticOnNhd ℂ F Ω := by
  have hcont : ContinuousOn F Ω := by
    refine continuousOn_of_forall_continuousAt fun p₀ hp₀ ↦ ?_
    obtain ⟨U, hU_nhds, M, hM⟩ := hbdd p₀ hp₀
    have h_inter : U ∩ Ω ∈ 𝓝 p₀ := Filter.inter_mem hU_nhds (hΩ.mem_nhds hp₀)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h_inter
    have hM_nn : 0 ≤ M :=
      (norm_nonneg (F p₀)).trans (hM p₀ (hr_sub (mem_closedBall_self hr_pos.le)).1)
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hf1_cont : ContinuousAt (fun z ↦ F (z, p₀.2)) p₀.1 := (h1 p₀ hp₀).continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hf1_cont (ε / 2) (half_pos hε)
    let δ₂ : ℝ := min (r / 2) ((ε / 2) * (r / 2) / (M + 1))
    have hδ₂_pos : 0 < δ₂ :=
      lt_min (half_pos hr_pos) (div_pos (mul_pos (half_pos hε) (half_pos hr_pos)) (by positivity))
    refine ⟨min (min r δ₁) δ₂, lt_min (lt_min hr_pos hδ₁_pos) hδ₂_pos, fun q hq ↦ ?_⟩
    have hq_max : max (dist q.1 p₀.1) (dist q.2 p₀.2) < min (min r δ₁) δ₂ := by
      rwa [← Prod.dist_eq]
    have hq_r : dist q.1 p₀.1 < r :=
      (le_max_left _ _).trans_lt ((hq_max.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    have hq_δ₁ : dist q.1 p₀.1 < δ₁ :=
      (le_max_left _ _).trans_lt ((hq_max.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    have hq_δ₂ : dist q.2 p₀.2 < δ₂ :=
      (le_max_right _ _).trans_lt (hq_max.trans_le (min_le_right _ _))
    have hq2_r2 : dist q.2 p₀.2 < r / 2 := hq_δ₂.trans_le (min_le_left _ _)
    have hball_mem : ∀ w ∈ closedBall p₀.2 r, (q.1, w) ∈ U ∩ Ω := fun w hw ↦
      hr_sub (by
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le hq_r.le hw)
    have hdiff_w : DifferentiableOn ℂ (fun w ↦ F (q.1, w)) (closedBall p₀.2 r) := fun w hw ↦
      (h2 (q.1, w) (hball_mem w hw).2).differentiableWithinAt
    have hderiv_le : ∀ u ∈ ball p₀.2 (r / 2),
        ‖deriv (fun w ↦ F (q.1, w)) u‖ ≤ M / (r / 2) := fun u hu ↦ by
      have hsub_u : closedBall u (r / 2) ⊆ closedBall p₀.2 r := fun w hw ↦ by
        rw [mem_closedBall] at hw ⊢
        calc dist w p₀.2 ≤ dist w u + dist u p₀.2 := dist_triangle w u p₀.2
          _ ≤ r / 2 + r / 2 := add_le_add hw (mem_ball.mp hu).le
          _ = r := add_halves r
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr_pos)
        ((hdiff_w.mono hsub_u).diffContOnCl_ball subset_rfl)
        (fun w hw ↦ hM (q.1, w) (hball_mem w (hsub_u (sphere_subset_closedBall hw))).1)
    have hmv : ‖F (q.1, q.2) - F (q.1, p₀.2)‖ ≤ (M / (r / 2)) * ‖q.2 - p₀.2‖ :=
      (convex_ball p₀.2 (r / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun u hu ↦ (h2 (q.1, u) (hball_mem u (ball_subset_closedBall
          (ball_subset_ball (by linarith) hu))).2))
        hderiv_le (mem_ball_self (half_pos hr_pos)) (mem_ball.mpr hq2_r2)
    have hstep2 : ‖F (q.1, q.2) - F (q.1, p₀.2)‖ < ε / 2 := by
      have hd_lt : ‖q.2 - p₀.2‖ < (ε / 2) * (r / 2) / (M + 1) := by
        rw [← dist_eq_norm]
        exact hq_δ₂.trans_le (min_le_right _ _)
      calc ‖F (q.1, q.2) - F (q.1, p₀.2)‖
          ≤ (M / (r / 2)) * ‖q.2 - p₀.2‖ := hmv
        _ ≤ ((M + 1) / (r / 2)) * ‖q.2 - p₀.2‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)
        _ < ((M + 1) / (r / 2)) * ((ε / 2) * (r / 2) / (M + 1)) :=
            mul_lt_mul_of_pos_left hd_lt (by positivity)
        _ = ε / 2 := by
            have hr2_ne : r / 2 ≠ 0 := (half_pos hr_pos).ne'
            have hM1_ne : M + 1 ≠ 0 := by positivity
            field_simp [hr2_ne, hM1_ne]
    calc dist (F q) (F p₀)
        ≤ dist (F (q.1, q.2)) (F (q.1, p₀.2)) + dist (F (q.1, p₀.2)) (F (p₀.1, p₀.2)) :=
          dist_triangle (F q) (F (q.1, p₀.2)) (F p₀)
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) (hδ₁ hq_δ₁)
      _ = ε := add_halves ε
  let e : (ℂ × ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  have he_symm : ∀ y : Fin 2 → ℂ, e.symm y = (y 0, y 1) := fun _ ↦ rfl
  have hΩ' : IsOpen (e.symm ⁻¹' Ω) := e.symm.continuous.isOpen_preimage _ hΩ
  have hcont' : ContinuousOn (F ∘ e.symm) (e.symm ⁻¹' Ω) :=
    hcont.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have h_an' : AnalyticOnNhd ℂ (F ∘ e.symm) (e.symm ⁻¹' Ω) := by
    refine hcont'.analyticOnNhd_of_differentiableAt_update hΩ' fun y hy i ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hfun : (fun x ↦ (F ∘ e.symm) (Function.update y 0 x)) =
          fun x ↦ F (x, (e.symm y).2) := by
        ext x; simp [he_symm]
      rw [hfun]
      exact h1 (e.symm y) hy
    · have hfun : (fun x ↦ (F ∘ e.symm) (Function.update y 1 x)) =
          fun x ↦ F ((e.symm y).1, x) := by
        ext x; simp [he_symm]
      rw [hfun]
      exact h2 (e.symm y) hy
  intro p hp
  have hcomp : ((F ∘ e.symm) ∘ e) = F := funext fun q ↦ congrArg F (e.symm_apply_apply q)
  rw [← hcomp]
  exact (h_an' (e p) (by simpa using hp)).comp (e.analyticAt p)

/-- Holomorphic polarization `(z, w) ↦ reducedBergmanKernel D z (starRingEnd ℂ w)` of the reduced
Bergman kernel on `D ×ˢ ((starRingEnd ℂ) '' D)`. -/
@[expose] noncomputable def reducedBergmanPolar (D : Set ℂ) (p : ℂ × ℂ) : ℂ :=
  reducedBergmanKernel D p.1 (starRingEnd ℂ p.2)

/-- Definitional expansion of `reducedBergmanPolar`. -/
theorem reducedBergmanPolar_def (D : Set ℂ) (p : ℂ × ℂ) :
    reducedBergmanPolar D p = reducedBergmanKernel D p.1 (starRingEnd ℂ p.2) :=
  rfl

@[simp]
theorem reducedBergmanPolar_apply (D : Set ℂ) (z w : ℂ) :
    reducedBergmanPolar D (z, w) = reducedBergmanKernel D z (starRingEnd ℂ w) :=
  rfl

private lemma isOpen_image_conj {U : Set ℂ} (hU : IsOpen U) :
    IsOpen ((starRingEnd ℂ) '' U) := by
  have heq : (starRingEnd ℂ) '' U = (starRingEnd ℂ) ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hw
      exact ⟨starRingEnd ℂ w, hw, by simp⟩
  rw [heq]
  exact Complex.continuous_conj.isOpen_preimage _ hU

/-- Joint complex analyticity of `reducedBergmanPolar D` on `D ×ˢ ((starRingEnd ℂ) '' D)`. -/
theorem analyticOnNhd_reducedBergmanPolar {D : Set ℂ} (hDo : IsOpen D) :
    AnalyticOnNhd ℂ (reducedBergmanPolar D) (D ×ˢ ((starRingEnd ℂ) '' D)) := by
  have hΩ_open : IsOpen (D ×ˢ ((starRingEnd ℂ) '' D)) :=
    hDo.prod (isOpen_image_conj hDo)
  refine analyticOnNhd_of_separately_differentiableOn_of_locallyBounded hΩ_open ?_ ?_ ?_
  · rintro ⟨z, w⟩ ⟨hz, hw⟩
    exact (differentiableOn_reducedBergmanKernel_left hDo (starRingEnd ℂ w)).differentiableAt
      (hDo.mem_nhds hz)
  · rintro ⟨z, w⟩ ⟨_, hw⟩
    exact (differentiableOn_reducedBergmanKernel_conj_right hDo z).differentiableAt
      ((isOpen_image_conj hDo).mem_nhds hw)
  · rintro ⟨z₀, w₀⟩ ⟨hz₀, ζ₀, hζ₀, rfl⟩
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hDo z₀ hz₀
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hDo ζ₀ hζ₀
    let r₀ : ℝ := min r₁ r₂
    have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
    let U : Set (ℂ × ℂ) := ball z₀ (r₀ / 2) ×ˢ ball (starRingEnd ℂ ζ₀) (r₀ / 2)
    have hU_nhds : U ∈ 𝓝 (z₀, starRingEnd ℂ ζ₀) :=
      prod_mem_nhds (ball_mem_nhds z₀ (half_pos hr₀))
        (ball_mem_nhds (starRingEnd ℂ ζ₀) (half_pos hr₀))
    let C : ℝ := Real.pi⁻¹ * (r₀ / (r₀ ^ 2 - (r₀ / 2) ^ 2)) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨U, hU_nhds, C, ?_⟩
    rintro ⟨z, w⟩ ⟨hz_ball, hw_ball⟩
    have hz_r₀ : z ∈ ball z₀ r₀ := ball_subset_ball (by linarith) hz_ball
    have hd_w : dist (starRingEnd ℂ w) ζ₀ < r₀ / 2 := by
      have := mem_ball.mp hw_ball
      rwa [dist_eq_norm, ← Complex.norm_conj, map_sub, RingHomCompTriple.comp_apply,
        RingHom.id_apply, ← dist_eq_norm] at this
    have hw_conj_r₀ : starRingEnd ℂ w ∈ ball ζ₀ r₀ :=
      ball_subset_ball (by linarith) (mem_ball.mpr hd_w)
    have hsub₁ : ball z₀ r₀ ⊆ D := (ball_subset_ball (min_le_left r₁ r₂)).trans hb₁
    have hsub₂ : ball ζ₀ r₀ ⊆ D := (ball_subset_ball (min_le_right r₁ r₂)).trans hb₂
    have hs_z : (reducedBergmanKernel D z z).re ≤ C := by
      have hmono := spanMetric_anti isOpen_ball hsub₁ hz_r₀
      rw [spanMetric_eq_pi_mul_reducedBergmanKernel hDo (hsub₁ hz_r₀),
        spanMetric_ball hr₀ hz_r₀] at hmono
      have hz_norm : ‖z - z₀‖ ≤ r₀ / 2 := (mem_ball_iff_norm.mp hz_ball).le
      have hden1 : 0 < r₀ ^ 2 - (r₀ / 2) ^ 2 := by nlinarith
      have hden2 : r₀ ^ 2 - (r₀ / 2) ^ 2 ≤ r₀ ^ 2 - ‖z - z₀‖ ^ 2 := by
        nlinarith [norm_nonneg (z - z₀)]
      have hdiv_nn : 0 ≤ r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2) := div_nonneg hr₀.le (hden1.le.trans hden2)
      have hdiv : r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2) ≤ r₀ / (r₀ ^ 2 - (r₀ / 2) ^ 2) :=
        div_le_div_of_nonneg_left hr₀.le hden1 hden2
      have hsq_le : (r₀ / (r₀ ^ 2 - ‖z - z₀‖ ^ 2)) ^ 2 ≤ (r₀ / (r₀ ^ 2 - (r₀ / 2) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hdiv_nn hdiv 2
      have hpi_le : Real.pi * (reducedBergmanKernel D z z).re ≤ Real.pi * C := by
        dsimp only [C]
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
        exact hmono.trans hsq_le
      exact le_of_mul_le_mul_left hpi_le Real.pi_pos
    have hs_w : (reducedBergmanKernel D (starRingEnd ℂ w) (starRingEnd ℂ w)).re ≤ C := by
      have hmono := spanMetric_anti isOpen_ball hsub₂ hw_conj_r₀
      rw [spanMetric_eq_pi_mul_reducedBergmanKernel hDo (hsub₂ hw_conj_r₀),
        spanMetric_ball hr₀ hw_conj_r₀] at hmono
      have hw_norm : ‖starRingEnd ℂ w - ζ₀‖ ≤ r₀ / 2 := by
        rw [← dist_eq_norm]
        exact hd_w.le
      have hden1 : 0 < r₀ ^ 2 - (r₀ / 2) ^ 2 := by nlinarith
      have hden2 : r₀ ^ 2 - (r₀ / 2) ^ 2 ≤ r₀ ^ 2 - ‖starRingEnd ℂ w - ζ₀‖ ^ 2 := by
        nlinarith [norm_nonneg (starRingEnd ℂ w - ζ₀)]
      have hdiv_nn : 0 ≤ r₀ / (r₀ ^ 2 - ‖starRingEnd ℂ w - ζ₀‖ ^ 2) :=
        div_nonneg hr₀.le (hden1.le.trans hden2)
      have hdiv : r₀ / (r₀ ^ 2 - ‖starRingEnd ℂ w - ζ₀‖ ^ 2) ≤ r₀ / (r₀ ^ 2 - (r₀ / 2) ^ 2) :=
        div_le_div_of_nonneg_left hr₀.le hden1 hden2
      have hsq_le : (r₀ / (r₀ ^ 2 - ‖starRingEnd ℂ w - ζ₀‖ ^ 2)) ^ 2 ≤
          (r₀ / (r₀ ^ 2 - (r₀ / 2) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hdiv_nn hdiv 2
      have hpi_le : Real.pi *
          (reducedBergmanKernel D (starRingEnd ℂ w) (starRingEnd ℂ w)).re ≤ Real.pi * C := by
        dsimp only [C]
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
        exact hmono.trans hsq_le
      exact le_of_mul_le_mul_left hpi_le Real.pi_pos
    have hcs := norm_reducedBergmanKernel_sq_le_re D z (starRingEnd ℂ w)
    have hprod : (reducedBergmanKernel D z z).re *
        (reducedBergmanKernel D (starRingEnd ℂ w) (starRingEnd ℂ w)).re ≤ C ^ 2 := by
      rw [sq]
      exact mul_le_mul hs_z hs_w (reducedBergmanKernel_diag_re_nonneg _ _) hC_nn
    exact (abs_le_of_sq_le_sq' (hcs.trans hprod) hC_nn).2

/-- Real-analyticity (`AnalyticOnNhd ℝ`) of `spanMetric D` on any open set `D ⊆ ℂ`. -/
theorem analyticOnNhd_real_spanMetric {D : Set ℂ} (hDo : IsOpen D) :
    AnalyticOnNhd ℝ (spanMetric D) D := by
  let diagL : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap
  have hpolar_real : AnalyticOnNhd ℝ (reducedBergmanPolar D) (D ×ˢ ((starRingEnd ℂ) '' D)) :=
    (analyticOnNhd_reducedBergmanPolar hDo).restrictScalars
  intro z hz
  have hmem : diagL z ∈ D ×ˢ ((starRingEnd ℂ) '' D) :=
    ⟨hz, z, hz, rfl⟩
  have hcomp : AnalyticAt ℝ
      (fun w ↦ Real.pi * Complex.reCLM (reducedBergmanPolar D (diagL w))) z :=
    analyticAt_const.mul (Complex.reCLM.analyticAt _ |>.comp
      ((hpolar_real (diagL z) hmem).comp (diagL.analyticAt z)))
  refine hcomp.congr ?_
  filter_upwards [hDo.mem_nhds hz] with w hw
  change Real.pi * (reducedBergmanKernel D w (starRingEnd ℂ (starRingEnd ℂ w))).re =
    spanMetric D w
  simp [spanMetric_eq_pi_mul_reducedBergmanKernel hDo hw]

/-- Smoothness (`ContDiffOn ℝ n` for all `n : WithTop ℕ∞`, including `∞`) of `spanMetric D` on
any open set `D ⊆ ℂ`. -/
theorem contDiffOn_spanMetric {D : Set ℂ} (hDo : IsOpen D) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (spanMetric D) D :=
  ((analyticOnNhd_real_spanMetric hDo).contDiffOn hDo.uniqueDiffOn).of_le le_top

/-- **Anti-diagonal uniqueness for bivariate holomorphic functions**: if `F, G : ℂ × ℂ → ℂ` are
jointly complex-analytic on `U ×ˢ ((starRingEnd ℂ) '' U)` for a connected open set `U ⊆ ℂ` and
satisfy `F (z, conj z) = G (z, conj z)` for all `z ∈ U`, then `F` and `G` agree on all of
`U ×ˢ ((starRingEnd ℂ) '' U)`. -/
theorem eqOn_of_analyticOnNhd_prod_conj_of_diag_eq {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsConnected U) {F G : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (U ×ˢ ((starRingEnd ℂ) '' U)))
    (hG : AnalyticOnNhd ℂ G (U ×ˢ ((starRingEnd ℂ) '' U)))
    (hdiag : ∀ z ∈ U, F (z, starRingEnd ℂ z) = G (z, starRingEnd ℂ z)) :
    EqOn F G (U ×ˢ ((starRingEnd ℂ) '' U)) := by
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  let H : ℂ × ℂ → ℂ := F - G
  have hH : AnalyticOnNhd ℂ H (U ×ˢ ((starRingEnd ℂ) '' U)) := hF.sub hG
  let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦
    (z₀ + q.1 + Complex.I * q.2, starRingEnd ℂ z₀ + q.1 - Complex.I * q.2)
  let Ψ : ℂ × ℂ → ℂ × ℂ := fun p ↦
    (((p.1 - z₀) + (p.2 - starRingEnd ℂ z₀)) / 2,
     ((p.1 - z₀) - (p.2 - starRingEnd ℂ z₀)) / (2 * Complex.I))
  have hΦ_Ψ : ∀ p, Φ (Ψ p) = p := fun ⟨p₁, p₂⟩ ↦ by
    ext <;> dsimp only [Φ, Ψ] <;> field_simp [Complex.I_ne_zero] <;> ring
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.prodMk ?_ ?_ <;> fun_prop
  have hΦ_an : ∀ q, AnalyticAt ℂ Φ q := fun q ↦ by
    refine AnalyticAt.prod ?_ ?_
    · exact (analyticAt_const.add analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)
    · exact (analyticAt_const.add analyticAt_fst).sub (analyticAt_const.mul analyticAt_snd)
  let δ : ℝ := r / 3
  have hδ : 0 < δ := by positivity
  have hΦ_maps : ∀ q ∈ ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ,
      Φ q ∈ U ×ˢ ((starRingEnd ℂ) '' U) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu_norm : ‖u‖ < δ := mem_ball_zero_iff.mp hu
    have hv_norm : ‖v‖ < δ := mem_ball_zero_iff.mp hv
    refine ⟨hball ?_, starRingEnd ℂ (starRingEnd ℂ z₀ + u - Complex.I * v), hball ?_,
      Complex.conj_conj _⟩
    · rw [mem_ball, dist_eq_norm]
      have heq : z₀ + u + Complex.I * v - z₀ = u + Complex.I * v := by ring
      rw [heq]
      calc ‖u + Complex.I * v‖ ≤ ‖u‖ + ‖Complex.I * v‖ := norm_add_le _ _
        _ = ‖u‖ + ‖v‖ := by simp
        _ < δ + δ := add_lt_add hu_norm hv_norm
        _ < r := by dsimp [δ]; linarith
    · rw [mem_ball, dist_eq_norm]
      have heq : starRingEnd ℂ (starRingEnd ℂ z₀ + u - Complex.I * v) - z₀ =
          starRingEnd ℂ u + Complex.I * starRingEnd ℂ v := by
        simp [map_add, map_sub, map_mul]; ring
      rw [heq]
      calc ‖starRingEnd ℂ u + Complex.I * starRingEnd ℂ v‖
          ≤ ‖starRingEnd ℂ u‖ + ‖Complex.I * starRingEnd ℂ v‖ := norm_add_le _ _
        _ = ‖u‖ + ‖v‖ := by simp
        _ < δ + δ := add_lt_add hu_norm hv_norm
        _ < r := by dsimp [δ]; linarith
  have h_real_y : ∀ y : ℝ, |y| < δ → ∀ u ∈ ball (0 : ℂ) δ, H (Φ (u, (y : ℂ))) = 0 := by
    intro y hy u hu
    have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hy
    let g₁ : ℂ → ℂ := fun w ↦ H (Φ (w, (y : ℂ)))
    have hg₁_an : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) δ) := fun w hw ↦
      ((hH _ (hΦ_maps (w, (y : ℂ)) ⟨hw, hy_ball⟩)).comp (hΦ_an (w, (y : ℂ)))).curry_left
    have hg₁_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g₁ w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hWo, h0W, hWV⟩ := hV
      obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.mp hWo 0 h0W
      let x : ℝ := min (ε / 2) (δ / 2)
      have hx_pos : 0 < x := lt_min (half_pos hε) (half_pos hδ)
      have hx_W : (x : ℂ) ∈ V := hWV ⟨hballW (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)),
        Complex.ofReal_ne_zero.mpr hx_pos.ne'⟩
      refine ⟨(x : ℂ), hx_W, ?_⟩
      have hx_δ : ‖(x : ℂ)‖ < δ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      let z : ℂ := z₀ + (x : ℂ) + Complex.I * (y : ℂ)
      have hz_U : z ∈ U := (hΦ_maps ((x : ℂ), (y : ℂ)) ⟨mem_ball_zero_iff.mpr hx_δ, hy_ball⟩).1
      have hconj_z : starRingEnd ℂ z = starRingEnd ℂ z₀ + (x : ℂ) - Complex.I * (y : ℂ) := by
        dsimp only [z]
        simp [map_add, map_mul]
        ring
      change F (z, starRingEnd ℂ z₀ + (x : ℂ) - Complex.I * (y : ℂ)) -
          G (z, starRingEnd ℂ z₀ + (x : ℂ) - Complex.I * (y : ℂ)) = 0
      rw [← hconj_z, sub_eq_zero]
      exact hdiag z hz_U
    exact hg₁_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 δ).isPreconnected (mem_ball_self hδ) hg₁_freq hu
  have h_all_uv : ∀ q ∈ ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ, H (Φ q) = 0 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    let g₂ : ℂ → ℂ := fun w ↦ H (Φ (u, w))
    have hg₂_an : AnalyticOnNhd ℂ g₂ (ball (0 : ℂ) δ) := fun w hw ↦
      ((hH _ (hΦ_maps (u, w) ⟨hu, hw⟩)).comp (hΦ_an (u, w))).curry_right
    have hg₂_freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g₂ w = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hWo, h0W, hWV⟩ := hV
      obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.mp hWo 0 h0W
      let y : ℝ := min (ε / 2) (δ / 2)
      have hy_pos : 0 < y := lt_min (half_pos hε) (half_pos hδ)
      have hy_V : (y : ℂ) ∈ V := hWV ⟨hballW (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)),
        Complex.ofReal_ne_zero.mpr hy_pos.ne'⟩
      have hy_abs : |y| < δ := by
        rw [abs_of_pos hy_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      exact ⟨(y : ℂ), hy_V, h_real_y y hy_abs u hu⟩
    exact hg₂_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 δ).isPreconnected (mem_ball_self hδ) hg₂_freq hv
  have hH_ev : H =ᶠ[𝓝 (z₀, starRingEnd ℂ z₀)] 0 := by
    have hΨ0 : Ψ (z₀, starRingEnd ℂ z₀) = (0, 0) := by simp [Ψ]
    have hpre : Ψ ⁻¹' (ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ) ∈ 𝓝 (z₀, starRingEnd ℂ z₀) :=
      hΨ_cont.continuousAt.preimage_mem_nhds
        (hΨ0.symm ▸ prod_mem_nhds (ball_mem_nhds 0 hδ) (ball_mem_nhds 0 hδ))
    filter_upwards [hpre] with p hp
    rw [← hΦ_Ψ p]
    exact h_all_uv (Ψ p) hp
  have hprec : IsPreconnected (U ×ˢ ((starRingEnd ℂ) '' U)) :=
    hUc.isPreconnected.prod (hUc.isPreconnected.image _ Complex.continuous_conj.continuousOn)
  have hp₀_mem : (z₀, starRingEnd ℂ z₀) ∈ U ×ˢ ((starRingEnd ℂ) '' U) :=
    ⟨hz₀, z₀, hz₀, rfl⟩
  intro p hp
  exact sub_eq_zero.mp (hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hprec hp₀_mem hH_ev hp)

/-! ### 3. Uniform Comparability and Carathéodory–Kobayashi Bounds -/

/-- Uniform comparability `f ≈ g` on a set `S`: there exists `C > 1` such that `0 < f z`,
`0 < g z`, `f z ≤ C * g z`, and `g z ≤ C * f z` for all `z ∈ S` (equivalently `f z / g z ≤ C` and
`g z / f z ≤ C` with positive denominators). -/
@[expose] def UniformlyComparableOn (f g : ℂ → ℝ) (S : Set ℂ) : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ z ∈ S, 0 < f z ∧ 0 < g z ∧ f z ≤ C * g z ∧ g z ≤ C * f z

/-- Definitional expansion of `UniformlyComparableOn`. -/
theorem uniformlyComparableOn_def (f g : ℂ → ℝ) (S : Set ℂ) :
    UniformlyComparableOn f g S ↔
      ∃ C : ℝ, 1 < C ∧ ∀ z ∈ S, 0 < f z ∧ 0 < g z ∧ f z ≤ C * g z ∧ g z ≤ C * f z :=
  Iff.rfl

/-- Ratio characterization of `UniformlyComparableOn` via upper bounds on `f / g` and `g / f`. -/
theorem uniformlyComparableOn_iff_div_le {f g : ℂ → ℝ} {S : Set ℂ} :
    UniformlyComparableOn f g S ↔
      ∃ C : ℝ, 1 < C ∧ ∀ z ∈ S, 0 < f z ∧ 0 < g z ∧ f z / g z ≤ C ∧ g z / f z ≤ C := by
  rw [uniformlyComparableOn_def]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  refine ⟨fun ⟨hf, hg, h1, h2⟩ ↦ ⟨hf, hg, (div_le_iff₀ hg).mpr h1, (div_le_iff₀ hf).mpr h2⟩,
    fun ⟨hf, hg, h1, h2⟩ ↦ ⟨hf, hg, (div_le_iff₀ hg).mp h1, (div_le_iff₀ hf).mp h2⟩⟩

/-- Symmetry of `UniformlyComparableOn`. -/
theorem UniformlyComparableOn.symm {f g : ℂ → ℝ} {S : Set ℂ}
    (h : UniformlyComparableOn f g S) : UniformlyComparableOn g f S := by
  obtain ⟨C, hC, hS⟩ := h
  exact ⟨C, hC, fun z hz ↦ ⟨(hS z hz).2.1, (hS z hz).1, (hS z hz).2.2.2, (hS z hz).2.2.1⟩⟩

/-- Restriction of `UniformlyComparableOn` to a subset `T ⊆ S`. -/
theorem UniformlyComparableOn.mono {f g : ℂ → ℝ} {S T : Set ℂ} (hST : T ⊆ S)
    (h : UniformlyComparableOn f g S) : UniformlyComparableOn f g T := by
  obtain ⟨C, hC, hS⟩ := h
  exact ⟨C, hC, fun z hz ↦ hS z (hST hz)⟩

/-- If `f / g` tends to a positive finite limit `L > 0` along `𝓝[D] p`, and `g > 0` near `p` in
`D`, then `f` and `g` are uniformly comparable on `U ∩ D` for some open neighborhood `U` of `p`. -/
theorem exists_nhds_uniformlyComparableOn_of_tendsto_div {D : Set ℂ} {p : ℂ} {f g : ℂ → ℝ}
    {L : ℝ} (hL : 0 < L)
    (hg_pos : ∀ᶠ z in 𝓝[D] p, 0 < g z)
    (htend : Tendsto (fun z ↦ f z / g z) (𝓝[D] p) (𝓝 L)) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ UniformlyComparableOn f g (U ∩ D) := by
  have hev : {z : ℂ | 0 < g z ∧ L / 2 < f z / g z ∧ f z / g z < 2 * L} ∈ 𝓝[D] p := by
    have hIoo : Ioo (L / 2) (2 * L) ∈ 𝓝 L := Ioo_mem_nhds (half_lt_self hL) (by linarith)
    filter_upwards [hg_pos, htend.eventually hIoo] with z hgz ⟨h1, h2⟩
    exact ⟨hgz, h1, h2⟩
  rw [mem_nhdsWithin] at hev
  obtain ⟨U, hUo, hpU, hU_sub⟩ := hev
  let C : ℝ := max 2 (max (2 * L) (2 / L))
  have h1C : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨U, hUo, hpU, C, h1C, fun z hz ↦ ?_⟩
  obtain ⟨hgz, hlow, hhigh⟩ := hU_sub hz
  have hfz : 0 < f z :=
    (mul_pos (half_pos hL) hgz).trans ((lt_div_iff₀ hgz).mp hlow)
  have hfg : f z ≤ C * g z := by
    have h1 : f z ≤ (2 * L) * g z := le_of_lt ((div_lt_iff₀ hgz).mp hhigh)
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hgz.le)
  have hgf : g z ≤ C * f z := by
    have h1 : (L / 2) * g z < f z := (lt_div_iff₀ hgz).mp hlow
    have h2 : g z ≤ (2 / L) * f z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hfz.le)
  exact ⟨hfz, hgz, hfg, hgf⟩

/-- Fundamental Schwarz–Pick comparison `c_D(z) ≤ K_D(z, 1)` between the infinitesimal
Carathéodory–Reiffen metric `Complex.caratheodoryReiffenOn D z 1` and the infinitesimal
Kobayashi–Royden metric `Complex.kobayashiMetric D z 1`. -/
theorem caratheodoryReiffenOn_le_kobayashiMetric {D : Set ℂ} (hDo : IsOpen D) {z : ℂ}
    (hz : z ∈ D) :
    Complex.caratheodoryReiffenOn D z 1 ≤ Complex.kobayashiMetric D z 1 := by
  refine Complex.caratheodoryReiffenOn_le fun f hf hmaps hfz ↦ ?_
  change ‖deriv f z‖ ≤ Complex.kobayashiMetric D z 1
  rw [Complex.kobayashiMetric_def]
  refine le_csInf (Complex.kobayashiMetric_admissible_nonempty (hDo.mem_nhds hz) 1) ?_
  rintro α ⟨hα, g, hg, hgmaps, hg0, hder⟩
  let h : ℂ → ℂ := f ∘ g
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hf.comp hg hgmaps
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := by
    intro w hw
    have h0 : h 0 = 0 := by simp [h, hg0, hfz]
    rw [h0]
    exact ball_subset_closedBall (hmaps (hgmaps hw))
  have hsch : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hh_diff hh_maps zero_lt_one
  have hdh : deriv h 0 = deriv f z * ((α⁻¹ : ℝ) : ℂ) := by
    have hdf : HasDerivAt f (deriv f z) (g 0) := by
      rw [hg0]
      exact (hf.differentiableAt (hDo.mem_nhds hz)).hasDerivAt
    have hdg : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [(hdf.comp 0 hdg).deriv, hder, Complex.real_smul, mul_one]
  rw [hdh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)] at hsch
  calc ‖deriv f z‖ = (‖deriv f z‖ * α⁻¹) * α := by field_simp [hα.ne']
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right hsch hα.le
    _ = α := one_mul α

/-- Quasi-hyperbolic upper bound on the Kobayashi–Royden metric of a proper open planar domain:
`Complex.kobayashiMetric D z v ≤ ‖v‖ / Metric.infDist z Dᶜ`. -/
theorem kobayashiMetric_le_div_infDist {D : Set ℂ} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {z : ℂ} (hz : z ∈ D) (v : ℂ) :
    Complex.kobayashiMetric D z v ≤ ‖v‖ / Metric.infDist z Dᶜ := by
  have hpos : 0 < Metric.infDist z Dᶜ :=
    (hDo.isClosed_compl.notMem_iff_infDist_pos hDc).mp (notMem_compl_iff.mpr hz)
  have hball : ball z (Metric.infDist z Dᶜ) ⊆ D := by
    intro w hw
    by_contra hwD
    have hle : Metric.infDist z Dᶜ ≤ dist z w := Metric.infDist_le_dist_of_mem hwD
    rw [mem_ball, dist_comm] at hw
    linarith
  exact Complex.kobayashiMetric_le_of_ball_subset hpos hball v

/-- Unit-tangent specialization `Complex.kobayashiMetric D z 1 ≤ (Metric.infDist z Dᶜ)⁻¹`. -/
theorem kobayashiMetric_le_inv_infDist {D : Set ℂ} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {z : ℂ} (hz : z ∈ D) :
    Complex.kobayashiMetric D z 1 ≤ (Metric.infDist z Dᶜ)⁻¹ := by
  simpa using kobayashiMetric_le_div_infDist hDo hDc hz 1

end Papers.arxiv_2011_15022
