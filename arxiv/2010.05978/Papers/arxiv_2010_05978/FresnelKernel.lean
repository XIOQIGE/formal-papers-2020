module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scalar Fresnel Diffraction Kernel, Babinet's Principle, and Wave Normalization

This module formalizes the scalar Fresnel diffraction potential, Babinet's principle, unimpeded
plane-wave normalization, and Fresnel phase approximation error from Section 1 of
`arXiv:2010.05978v2`.

## Main declarations

- `Papers.arxiv_2010_05978.fresnelKernel`, `Papers.arxiv_2010_05978.fresnelPotential`,
  `Papers.arxiv_2010_05978.fresnelOcculterPotential`, `Papers.arxiv_2010_05978.fresnelNumber`,
  `Papers.arxiv_2010_05978.geometricShadow`, `Papers.arxiv_2010_05978.dampedFresnelPotential`
- `Papers.arxiv_2010_05978.integrableOn_fresnelKernel`,
  `Papers.arxiv_2010_05978.norm_fresnelPotential_le`,
  `Papers.arxiv_2010_05978.continuous_fresnelPotential`,
  `Papers.arxiv_2010_05978.fresnelPotential_ball`,
  `Papers.arxiv_2010_05978.dampedFresnelPotential_univ`,
  `Papers.arxiv_2010_05978.tendsto_dampedFresnelPotential_univ`,
  `Papers.arxiv_2010_05978.dampedFresnelPotential_add_compl`,
  `Papers.arxiv_2010_05978.babinet_principle`,
  `Papers.arxiv_2010_05978.fresnelPhaseError_bound`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Section 1, Eq. `(1)`: `fresnelKernel`, `fresnelPotential`, `integrableOn_fresnelKernel`,
  `norm_fresnelPotential_le`, `continuous_fresnelPotential`, `fresnelPotential_ball`,
  `dampedFresnelPotential`, `tendsto_dampedFresnelPotential_univ`.
- Section 1, Eq. `(2)`: `fresnelNumber`.
- Section 1 (Kirchhoff-Fresnel phase expansion, lines 237–242): `fresnelPhaseError_bound`.
- Section 1, Eq. `(3)`: `fresnelOcculterPotential`, `babinet_principle`,
  `dampedFresnelPotential_add_compl`.
- Appendix A.1, Eq. `(19)`: `geometricShadow`.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Papers.arxiv_2010_05978

/-! ### Fresnel diffraction potential, Babinet's principle, and wave normalization -/

/-- The oscillatory Fresnel diffraction kernel $\exp(\frac{i\pi}{\lambda z} \|w - \zeta\|^2)$
for parameter $\kappa = \lambda z$ (`lam * z`), target $w \in \mathbb{C}$, and source
$\zeta \in \mathbb{C}$. -/
def fresnelKernel (lam z : ℝ) (w ζ : ℂ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq (w - ζ))

theorem fresnelKernel_def (lam z : ℝ) (w ζ : ℂ) :
    fresnelKernel lam z w ζ =
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq (w - ζ)) := by rfl

/-- Evaluation formula for `fresnelKernel`. -/
theorem fresnelKernel_apply (lam z : ℝ) (w ζ : ℂ) :
    fresnelKernel lam z w ζ =
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq (w - ζ)) := by rfl

/-- The norm of `fresnelKernel` is identically `1`. -/
@[simp]
theorem norm_fresnelKernel (lam z : ℝ) (w ζ : ℂ) : ‖fresnelKernel lam z w ζ‖ = 1 := by
  rw [fresnelKernel_def]
  have hexp : Complex.I * (Real.pi : ℂ) / ((lam : ℂ) * (z : ℂ)) * (Complex.normSq (w - ζ) : ℂ) =
      (((Real.pi / (lam * z) * Complex.normSq (w - ζ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `fresnelKernel lam z` jointly in `(w, ζ)`. -/
theorem continuous_fresnelKernel (lam z : ℝ) :
    Continuous (fun p : ℂ × ℂ ↦ fresnelKernel lam z p.1 p.2) := by
  simp_rw [fresnelKernel_def]
  fun_prop

/-- Scalar Fresnel diffraction potential $\uap(\xi,\eta)$ over a planar aperture $\Omega \subset
\mathbb{C}$ (Eq. `(1)` of `arXiv:2010.05978v2`). -/
def fresnelPotential (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) : ℂ :=
  (1 / (Complex.I * lam * z)) * ∫ ζ in Ω, fresnelKernel lam z w ζ

theorem fresnelPotential_def (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) :
    fresnelPotential lam z Ω w =
      (1 / (Complex.I * lam * z)) * ∫ ζ in Ω, fresnelKernel lam z w ζ := by rfl

@[simp, grind =]
theorem fresnelPotential_apply (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) :
    fresnelPotential lam z Ω w =
      (1 / (Complex.I * lam * z)) * ∫ ζ in Ω, fresnelKernel lam z w ζ := by rfl

/-- Complementary occulter diffraction potential $\uoc = 1 - \uap$ (Babinet's principle,
Eq. `(3)` of `arXiv:2010.05978v2`). -/
def fresnelOcculterPotential (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) : ℂ :=
  1 - fresnelPotential lam z Ω w

theorem fresnelOcculterPotential_def (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) :
    fresnelOcculterPotential lam z Ω w = 1 - fresnelPotential lam z Ω w := by rfl

/-- Evaluation formula for `fresnelOcculterPotential`. -/
theorem fresnelOcculterPotential_apply (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) :
    fresnelOcculterPotential lam z Ω w = 1 - fresnelPotential lam z Ω w := by rfl

/-- Babinet's principle relation $\uoc(w) + \uap(w) = 1$. -/
theorem babinet_principle (lam z : ℝ) (Ω : Set ℂ) (w : ℂ) :
    fresnelOcculterPotential lam z Ω w + fresnelPotential lam z Ω w = 1 := by
  rw [fresnelOcculterPotential_apply]; ring

/-- The Fresnel number $\mathfrak{f} = R^2 / (\lambda z)$ (Eq. `(2)` of `arXiv:2010.05978v2`). -/
def fresnelNumber (R lam z : ℝ) : ℝ := R ^ 2 / (lam * z)

theorem fresnelNumber_def (R lam z : ℝ) : fresnelNumber R lam z = R ^ 2 / (lam * z) := by rfl

@[simp, grind =]
theorem fresnelNumber_apply (R lam z : ℝ) : fresnelNumber R lam z = R ^ 2 / (lam * z) := by rfl

/-- The geometric optics shadow indicator $\uap_{\mathrm{geom}}(w) = \mathbf{1}_\Omega(w)$
(Eq. `(19)` of `arXiv:2010.05978v2`). -/
def geometricShadow (Ω : Set ℂ) (w : ℂ) : ℂ :=
  by classical exact if w ∈ Ω then 1 else 0

theorem geometricShadow_def (Ω : Set ℂ) (w : ℂ) :
    geometricShadow Ω w = by classical exact if w ∈ Ω then 1 else 0 := by rfl

@[simp, grind =]
theorem geometricShadow_of_mem {Ω : Set ℂ} {w : ℂ} (hw : w ∈ Ω) :
    geometricShadow Ω w = 1 := by
  classical simp [geometricShadow_def, hw]

@[simp, grind =]
theorem geometricShadow_of_notMem {Ω : Set ℂ} {w : ℂ} (hw : w ∉ Ω) :
    geometricShadow Ω w = 0 := by
  classical simp [geometricShadow_def, hw]

/-- For any set $\Omega$ of finite measure (`volume Ω ≠ ⊤`), `fresnelKernel lam z w` is
integrable on $\Omega$. -/
theorem integrableOn_fresnelKernel (lam z : ℝ) {Ω : Set ℂ} (hΩf : volume Ω ≠ ⊤) (w : ℂ) :
    IntegrableOn (fresnelKernel lam z w) Ω := by
  have hcont : Continuous (fresnelKernel lam z w) :=
    (continuous_fresnelKernel lam z).comp (continuous_const.prodMk continuous_id)
  have h1 : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) Ω := integrableOn_const
  refine h1.mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ζ ↦ by simp

/-- Uniform amplitude bound $|\uap_\Omega(w)| \le \mathrm{Area}(\Omega) / |\lambda z|$ on any
finite-measure aperture. -/
theorem norm_fresnelPotential_le (lam z : ℝ) {Ω : Set ℂ} (w : ℂ) :
    ‖fresnelPotential lam z Ω w‖ ≤ volume.real Ω / |lam * z| := by
  rw [fresnelPotential_apply, norm_mul, one_div, norm_inv]
  have hpref : ‖Complex.I * (lam : ℂ) * (z : ℂ)‖ = |lam * z| := by
    rw [mul_assoc, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hpref]
  by_cases hκ : lam * z = 0
  · simp [hκ]
  · have hpos : 0 < |lam * z| := abs_pos.mpr hκ
    rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hpos]
    calc ‖∫ ζ in Ω, fresnelKernel lam z w ζ‖
        ≤ ∫ ζ in Ω, ‖fresnelKernel lam z w ζ‖ := norm_integral_le_integral_norm _
      _ = ∫ _ in Ω, (1 : ℝ) := integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by simp)
      _ = volume.real Ω := by simp [Measure.real]

/-- Continuity of the diffracted scalar field $w \mapsto \uap_\Omega(w)$ on $\mathbb{C}$ for any
finite-area aperture $\Omega$. -/
theorem continuous_fresnelPotential (lam z : ℝ) {Ω : Set ℂ} (hΩf : volume Ω ≠ ⊤) :
    Continuous (fresnelPotential lam z Ω) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  have hcont_int : Continuous (fun w : ℂ ↦ ∫ ζ in Ω, fresnelKernel lam z w ζ) := by
    refine continuous_iff_continuousAt.mpr fun w ↦ ?_
    refine continuousAt_of_dominated (μ := volume.restrict Ω) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun u ↦
        ((continuous_fresnelKernel lam z).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u ↦ Filter.Eventually.of_forall fun ζ ↦ by simp
    · exact integrableOn_const
    · exact Filter.Eventually.of_forall fun ζ ↦
        ((continuous_fresnelKernel lam z).comp
          (continuous_id.prodMk continuous_const)).continuousAt
  exact (continuousAt_const.mul hcont_int.continuousAt)

/-- Exact closed form of the Fresnel potential at the center of an open disc of radius $R \ge 0$:
$\uap_{B_R(w)}(w) = 1 - \exp(\frac{i\pi}{\lambda z} R^2)$, displaying unit-amplitude Fresnel zone
oscillations when $\lambda z \ne 0$. -/
theorem fresnelPotential_ball {lam z R : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hR : 0 ≤ R) (w : ℂ) :
    fresnelPotential lam z (Metric.ball w R) w =
      1 - Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (R : ℂ) ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [fresnelPotential_apply]
  have hκ : lam * z ≠ 0 := mul_ne_zero hlam hz
  have hκC : (lam : ℂ) * z ≠ 0 := by exact_mod_cast hκ
  set c : ℂ := Complex.I * Real.pi / ((lam : ℂ) * z)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      hκC
  have htrans : (∫ ζ in Metric.ball w R, fresnelKernel lam z w ζ) =
      ∫ v in Metric.ball (0 : ℂ) R, Complex.exp (c * Complex.normSq v) := by
    have heq : (fun ζ : ℂ ↦ fresnelKernel lam z w ζ) =
        fun ζ ↦ Complex.exp (c * Complex.normSq (ζ - w)) := by
      ext ζ
      rw [fresnelKernel_def, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        norm_sub_rev w ζ]
    rw [heq, ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hmap : (∫ v : ℂ, (Metric.ball (0 : ℂ) R).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) (v - w)) =
        ∫ v : ℂ, (Metric.ball (0 : ℂ) R).indicator
          (fun u ↦ Complex.exp (c * Complex.normSq u)) v :=
      MeasureTheory.integral_sub_right_eq_self
        (fun v : ℂ ↦ (Metric.ball (0 : ℂ) R).indicator
          (fun u ↦ Complex.exp (c * Complex.normSq u)) v) w
    have hpt : ∀ ζ : ℂ,
        (Metric.ball w R).indicator (fun ζ ↦ Complex.exp (c * Complex.normSq (ζ - w))) ζ =
          (Metric.ball (0 : ℂ) R).indicator (fun u ↦ Complex.exp (c * Complex.normSq u))
            (ζ - w) := by
      intro ζ
      by_cases h : ζ ∈ Metric.ball w R
      · have h0 : ζ - w ∈ Metric.ball (0 : ℂ) R := by
          simpa [Metric.mem_ball, dist_eq_norm] using h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h0]
      · have h0 : ζ - w ∉ Metric.ball (0 : ℂ) R := by
          simpa [Metric.mem_ball, dist_eq_norm] using h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h0]
    exact (congrArg (fun g : ℂ → ℂ ↦ ∫ v : ℂ, g v) (funext hpt)).trans hmap
  have hind : (∫ v in Metric.ball (0 : ℂ) R, Complex.exp (c * Complex.normSq v)) =
      ∫ v : ℂ, (Metric.ball (0 : ℂ) R).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) v :=
    (integral_indicator measurableSet_ball).symm
  rw [fresnelPotential_apply, htrans, hind, ← Complex.integral_comp_polarCoord_symm]
  have hpol_meas : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hpol_ind : (∫ p in Complex.polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) R).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • Complex.exp (c * (p.1 : ℂ) ^ 2) := by
    have hsub : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
      rw [Complex.polarCoord_target]
      exact Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
    rw [← integral_indicator hpol_meas,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1
    ext p
    by_cases hp : p ∈ Complex.polarCoord.target
    · have hp' := hp
      rw [Complex.polarCoord_target, Set.mem_prod] at hp'
      have hp1pos : 0 < p.1 := hp'.1
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1pos]
      have hnsq : (Complex.normSq (Complex.polarCoord.symm p) : ℂ) = (p.1 : ℂ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]; push_cast; rfl
      by_cases hr : p.1 < R
      · have hp'' : p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1pos, hr⟩, hp'.2⟩
        have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp'', Set.indicator_of_mem hmem, hnsq]
      · have hp'' : p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          rintro ⟨h1, _⟩; exact hr h1.2
        have hnotmem : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hr
        rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hp'',
          Set.indicator_of_notMem hnotmem, smul_zero]
    · have hp'' : p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hp (hsub h)
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp'']
  change (1 / (Complex.I * lam * z)) * ∫ p in Complex.polarCoord.target,
      p.1 • (Metric.ball (0 : ℂ) R).indicator
        (fun u ↦ Complex.exp (c * Complex.normSq u)) (Complex.polarCoord.symm p) = _
  rw [hpol_ind]
  have hprod : (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • Complex.exp (c * (p.1 : ℂ) ^ 2)) =
      (∫ r in Set.Ioo (0 : ℝ) R, (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) *
        (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) := by
    have hfn : (fun p : ℝ × ℝ ↦ p.1 • Complex.exp (c * (p.1 : ℂ) ^ 2)) =
        fun p ↦ ((p.1 : ℂ) * Complex.exp (c * (p.1 : ℂ) ^ 2)) * (1 : ℂ) := by
      ext p; simp [Complex.real_smul]
    rw [hfn, Measure.volume_eq_prod]
    exact MeasureTheory.setIntegral_prod_mul
      (fun r : ℝ ↦ (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2))
      (fun _ : ℝ ↦ (1 : ℂ)) (Set.Ioo 0 R) (Set.Ioo (-Real.pi) Real.pi)
  rw [hprod]
  have hθ : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) = 2 * Real.pi := by
    rw [setIntegral_const, Complex.real_smul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    push_cast; ring
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt
      (fun t : ℝ ↦ (2 * c)⁻¹ * Complex.exp (c * (t : ℂ) ^ 2))
      ((r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ) ^ 2) (c * (2 * (r : ℂ))) r := by
      have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (r : ℂ)) r := by
        convert hof.pow 2 using 1
        ring
      simpa using hsq.const_mul c
    have h2 := (HasDerivAt.cexp h1).const_mul (2 * c)⁻¹
    convert h2 using 1
    field_simp [hc_ne]
  have hr_cont : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) := by fun_prop
  have hr_int : (∫ r in Set.Ioo (0 : ℝ) R, (r : ℂ) * Complex.exp (c * (r : ℂ) ^ 2)) =
      (2 * c)⁻¹ * (Complex.exp (c * (R : ℂ) ^ 2) - 1) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRpos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hr_cont.intervalIntegrable 0 R)]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Complex.exp_zero]
    ring
  rw [hr_int, hθ]
  dsimp [c]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  field_simp [hpiC, Complex.I_ne_zero, hlamC, hzC]
  rw [Complex.I_sq]; ring

/-- Gaussian-damped Fresnel diffraction potential over $\mathbb{C}$: replaces the oscillatory
factor $\frac{i\pi}{\lambda z}$ by $-\varepsilon + \frac{i\pi}{\lambda z}$ ($\varepsilon > 0$)
so the unimpeded integral over all of $\mathbb{C}$ converges absolutely. -/
def dampedFresnelPotential (lam z ε : ℝ) (Ω : Set ℂ) (w : ℂ) : ℂ :=
  (1 / (Complex.I * lam * z)) *
    ∫ ζ in Ω, Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ))

theorem dampedFresnelPotential_def (lam z ε : ℝ) (Ω : Set ℂ) (w : ℂ) :
    dampedFresnelPotential lam z ε Ω w =
      (1 / (Complex.I * lam * z)) *
        ∫ ζ in Ω,
          Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ)) := by
  rfl

private lemma damped_b_re_pos {lam z ε : ℝ} (hε : 0 < ε) :
    0 < ((ε : ℂ) - Complex.I * Real.pi / ((lam : ℂ) * z)).re := by
  have hsub : (ε : ℂ) - Complex.I * Real.pi / ((lam : ℂ) * z) =
      (ε : ℂ) - (((Real.pi / (lam * z) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsub, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith

/-- Exact evaluation of the Gaussian-damped Fresnel integral over all of $\mathbb{C}$:
for $\varepsilon > 0$ and $\lambda z \neq 0$,
`dampedFresnelPotential lam z ε Set.univ w = (1 + I * lam * z * ε / π)⁻¹`. -/
theorem dampedFresnelPotential_univ {lam z ε : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) (hε : 0 < ε)
    (w : ℂ) :
    dampedFresnelPotential lam z ε Set.univ w =
      (1 + Complex.I * (lam : ℂ) * z * ε / Real.pi)⁻¹ := by
  set b : ℂ := (ε : ℂ) - Complex.I * Real.pi / ((lam : ℂ) * z)
  have hbre : 0 < b.re := damped_b_re_pos hε
  have hint_trans : (∫ ζ : ℂ,
      Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ))) =
      ∫ v : ℂ, Complex.exp (-b * (‖v‖ : ℂ) ^ 2) := by
    have heq : (fun ζ : ℂ ↦
        Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ))) =
        fun ζ ↦ Complex.exp (-b * (‖ζ - w‖ : ℂ) ^ 2) := by
      ext ζ
      have hsq : (Complex.normSq (w - ζ) : ℂ) = (‖ζ - w‖ : ℂ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_sub_rev w ζ]; push_cast; ring
      rw [hsq]
      congr 1; dsimp [b]; ring
    rw [heq]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun v : ℂ ↦ Complex.exp (-b * (‖v‖ : ℂ) ^ 2)) w
  rw [dampedFresnelPotential_def, setIntegral_univ, hint_trans,
    GaussianFourier.integral_cexp_neg_mul_sq_norm hbre]
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hdim, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hκC : (lam : ℂ) * z ≠ 0 := by exact_mod_cast mul_ne_zero hlam hz
  have hmul_b : (Complex.I * (lam : ℂ) * z) * b =
      (Real.pi : ℂ) + Complex.I * (lam : ℂ) * z * ε := by
    dsimp [b]
    rw [mul_sub, show Complex.I * (lam : ℂ) * z * (Complex.I * Real.pi / ((lam : ℂ) * z)) =
        Complex.I * Complex.I * Real.pi * (((lam : ℂ) * z) / ((lam : ℂ) * z)) by ring,
      Complex.I_mul_I, div_self hκC]
    ring
  calc (1 / (Complex.I * (lam : ℂ) * z)) * ((Real.pi : ℂ) / b)
      = ((Real.pi : ℂ) / ((Complex.I * (lam : ℂ) * z) * b)) := by
          rw [one_div, inv_mul_eq_div, div_div, mul_comm b]
    _ = (Real.pi : ℂ) / ((Real.pi : ℂ) + Complex.I * (lam : ℂ) * z * ε) := by rw [hmul_b]
    _ = (1 + Complex.I * (lam : ℂ) * z * ε / Real.pi)⁻¹ := by
          rw [eq_comm, inv_eq_iff_eq_inv, inv_div]
          field_simp [hpiC]

/-- Unimpeded wave normalization (Section 1, Eq. `(1)`): as the Gaussian damping $\varepsilon \to
0^+$, the damped full-plane Fresnel potential converges to `1` for any target $w \in \mathbb{C}$. -/
theorem tendsto_dampedFresnelPotential_univ {lam z : ℝ} (hlam : lam ≠ 0) (hz : z ≠ 0) (w : ℂ) :
    Tendsto (fun ε : ℝ ↦ dampedFresnelPotential lam z ε Set.univ w) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε : ℝ ↦ dampedFresnelPotential lam z ε Set.univ w) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (1 + Complex.I * (lam : ℂ) * z * ε / Real.pi)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact dampedFresnelPotential_univ hlam hz hε w
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (1 + Complex.I * (lam : ℂ) * z * (ε : ℂ) / Real.pi)⁻¹) 0 := by
    refine ContinuousAt.inv₀ ?_ (by simp)
    fun_prop
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Complementary aperture additivity for the damped Fresnel potential:
$\uap_{\Omega,\varepsilon}(w) + \uap_{\Omega^c,\varepsilon}(w) = \uap_{\mathbb{C},\varepsilon}(w)$,
which tends to `1` as $\varepsilon \to 0^+$. -/
theorem dampedFresnelPotential_add_compl {lam z ε : ℝ} (hε : 0 < ε) {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) (w : ℂ) :
    dampedFresnelPotential lam z ε Ω w + dampedFresnelPotential lam z ε Ωᶜ w =
      dampedFresnelPotential lam z ε Set.univ w := by
  set b : ℂ := (ε : ℂ) - Complex.I * Real.pi / ((lam : ℂ) * z)
  have hbre : 0 < b.re := damped_b_re_pos hε
  have hint_all : Integrable (fun ζ : ℂ ↦
      Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ))) := by
    have heq : (fun ζ : ℂ ↦
        Complex.exp ((-ε + Complex.I * Real.pi / ((lam : ℂ) * z)) * Complex.normSq (w - ζ))) =
        fun ζ ↦ Complex.exp (-b * (‖ζ - w‖ : ℂ) ^ 2) := by
      ext ζ
      have hsq : (Complex.normSq (w - ζ) : ℂ) = (‖ζ - w‖ : ℂ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_sub_rev w ζ]; push_cast; ring
      rw [hsq]
      congr 1; dsimp [b]; ring
    rw [heq]
    have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbre (0 : ℂ) (0 : ℂ)
    have h1 : Integrable (fun v : ℂ ↦ Complex.exp (-b * (‖v‖ : ℂ) ^ 2)) := by
      refine h0.congr (Filter.Eventually.of_forall fun v ↦ ?_)
      simp [neg_mul]
    exact h1.comp_sub_right w
  simp only [dampedFresnelPotential_def]
  rw [← mul_add, MeasureTheory.integral_add_compl hΩ hint_all, setIntegral_univ]

/-- Quantitative Fresnel phase-approximation error bound (Section 1, lines 237–242): for
$\lambda > 0$, $z > 0$, $r \ge 0$, and 3D separation $\rho = \sqrt{r^2 + z^2}$,
$\left|\frac{2\pi}{\lambda}(\rho - z) - \frac{\pi r^2}{\lambda z}\right| \le
\frac{\pi r^4}{4 \lambda z^3}$. -/
theorem fresnelPhaseError_bound {lam z r : ℝ} (hlam : 0 < lam) (hz : 0 < z) :
    let ρ := Real.sqrt (r ^ 2 + z ^ 2)
    |2 * Real.pi / lam * (ρ - z) - Real.pi * r ^ 2 / (lam * z)| =
      Real.pi * r ^ 4 / (lam * z * (ρ + z) ^ 2) ∧
    |2 * Real.pi / lam * (ρ - z) - Real.pi * r ^ 2 / (lam * z)| ≤
      Real.pi * r ^ 4 / (4 * lam * z ^ 3) := by
  intro ρ
  have hρz : z ≤ ρ := by
    have hsq : z ^ 2 ≤ r ^ 2 + z ^ 2 := by nlinarith [sq_nonneg r]
    exact (Real.sqrt_sq hz.le).symm ▸ Real.sqrt_le_sqrt hsq
  have hsum_pos : 0 < ρ + z := by linarith
  have hρsq : ρ ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : ρ - z = r ^ 2 / (ρ + z) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [hρsq]
  have hid : 2 * Real.pi / lam * (ρ - z) - Real.pi * r ^ 2 / (lam * z) =
      -(Real.pi * r ^ 4) / (lam * z * (ρ + z) ^ 2) := by
    rw [hdiff, eq_div_iff (by positivity : (lam * z * (ρ + z) ^ 2) ≠ 0)]
    have h4 : r ^ 2 * (ρ - z) * (ρ + z) = r ^ 4 := by
      rw [mul_assoc, show (ρ - z) * (ρ + z) = ρ ^ 2 - z ^ 2 by ring, hρsq]; ring
    have h1 : (2 * Real.pi / lam * (r ^ 2 / (ρ + z)) - Real.pi * r ^ 2 / (lam * z)) *
        (lam * z * (ρ + z) ^ 2) = Real.pi * r ^ 2 * (2 * z - (ρ + z)) * (ρ + z) := by
      field_simp [hlam.ne', hz.ne', hsum_pos.ne']
    rw [h1, show (2 * z - (ρ + z)) = -(ρ - z) by ring]
    calc Real.pi * r ^ 2 * -(ρ - z) * (ρ + z)
        = -(Real.pi * (r ^ 2 * (ρ - z) * (ρ + z))) := by ring
      _ = -(Real.pi * r ^ 4) := by rw [h4]
  have hnonneg : 0 ≤ Real.pi * r ^ 4 / (lam * z * (ρ + z) ^ 2) := by positivity
  have habs : |2 * Real.pi / lam * (ρ - z) - Real.pi * r ^ 2 / (lam * z)| =
      Real.pi * r ^ 4 / (lam * z * (ρ + z) ^ 2) := by
    rw [hid, neg_div, abs_neg, abs_of_nonneg hnonneg]
  refine ⟨habs, ?_⟩
  rw [habs]
  have hden_le : 4 * lam * z ^ 3 ≤ lam * z * (ρ + z) ^ 2 := by
    have h2z : 2 * z ≤ ρ + z := by linarith
    have hsq : (2 * z) ^ 2 ≤ (ρ + z) ^ 2 := by nlinarith
    nlinarith [mul_pos hlam hz]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

end Papers.arxiv_2010_05978
