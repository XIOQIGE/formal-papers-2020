module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02694.HeisenbergB2Uniqueness
public import Papers.arxiv_2012_02694.KoranyiAnnulusGeometry

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Korányi Annulus Examples, Legendrian Foliation Moduli, and `eqlem2.2` Counterexample

Formalization of the explicit Heisenberg annulus calculations from Section 1.1 Example 2 and
Section 2.3 of Robin Timsit, *Moduli of Legendrian foliations and quadratic differentials in the
Heisenberg group* (`arXiv:2012.02694`), together with a real-carrier counterexample showing
that the literal printed form of equation  (omitting `^2` on `\partial_s \Phi_1`
inside the square root) fails while the repaired form in
`heisenberg_volume_decomposition_iff_remark` holds:

1. Regularity (`contMDiffOn_annulusQ0Coeff`, `contMDiffOn_annulusQ0Coeff_puncturedKoranyiAnnulus`)
   and `ker B_{2, H}` (`heisenbergB2_annulusQ0Coeff`).
2. Radial Haar integration (`lintegral_puncturedKoranyiAnnulus_radial`).
3. Horizontal spherical-arc foliation `Γ` on `A_r` (,
   `heisenbergModulus4_koranyiHoriz`, `koranyiHoriz_foliation_nonvacuity`).
4. Vertical radial foliation `Δ` on `A_r` (, `heisenbergModulus4_koranyiVert`).
5. Counterexample to printed  (`scaledHeisenbergBoxDiffeomorph`,
   `scaledHeisenbergBox_volume_decomposition_witness`, `printed_eqlem2_2_counterexample`).

## Source correspondence & errata
* `main.tex`: Section 1.1 Example 2, Section 2.2
  , and Section 2.3 *Explicit computation of moduli*.
* Printed  omits the square on `\partial_s \Phi_1` inside the radical;
  `printed_eqlem2_2_counterexample` refutes this literal formula on
  `scaledHeisenbergBoxDiffeomorph`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

local notation:max "Param3" => ℝ × (ℝ × ℝ)
local notation:max "E3" => EuclideanSpace ℝ (Fin 3)
local notation:max "H1" => CRHeisenberg 1
local notation:max "mk1" => CRHeisenberg.mk1
local notation:max "ofR" => ENNReal.ofReal
local notation:max "rsin" => Real.sin
local notation:max "rcos" => Real.cos
local notation:max "rlog" => Real.log
local notation:max "racos" => Real.arccos

/-! ### 1. Regularity, `ker B_{2, H}`, Monotonicity, and Shared Algebraic Helpers -/

/-- `annulusQ0Coeff` is smooth (`C^∞`) on `{p : CRHeisenberg 1 | p.zCoord ≠ 0}`. -/
theorem contMDiffOn_annulusQ0Coeff :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ annulusQ0Coeff
      {p : CRHeisenberg 1 | p.zCoord ≠ 0} :=
  fun _ hp ↦ (contMDiffAt_annulusQ0Coeff hp).contMDiffWithinAt

/-- `annulusQ0Coeff` is smooth (`C^∞`) on `puncturedKoranyiAnnulus r`. -/
theorem contMDiffOn_annulusQ0Coeff_puncturedKoranyiAnnulus (r : ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ annulusQ0Coeff
      (puncturedKoranyiAnnulus r) :=
  contMDiffOn_annulusQ0Coeff.mono fun _ hp ↦ (mem_puncturedKoranyiAnnulus_iff.mp hp).2

/-- `annulusQ0Coeff` lies in `ker heisenbergB2` everywhere on
`{p : CRHeisenberg 1 | p.zCoord ≠ 0}`. -/
theorem heisenbergB2_annulusQ0Coeff {p : CRHeisenberg 1} (hp : p.zCoord ≠ 0) :
    heisenbergB2 annulusQ0Coeff p = 0 := by
  rw [heisenbergB2_apply]
  exact crZBar1_norm_sq_add_star_mul_crZBar1_annulusQ0Coeff hp

private lemma continuous_zCoord : Continuous (CRHeisenberg.zCoord : H1 → ℂ) :=
  (CRHeisenberg.contMDiff_zCoord (k := 1)).continuous

private lemma continuous_vert : Continuous (CRHeisenberg.vert (n := 1)) :=
  (CRHeisenberg.contMDiff_vert_one (k := 1)).continuous

private lemma measurable_annulusQ0Coeff : Measurable annulusQ0Coeff := by
  have hz : Measurable (fun p : H1 ↦ p.zCoord) := continuous_zCoord.measurable
  have hpot : Measurable (fun p : H1 ↦ p.complexPotential) :=
    (CRHeisenberg.contMDiff_complexPotential (k := 1)).continuous.measurable
  rw [(funext annulusQ0Coeff_def : annulusQ0Coeff = fun p : H1 ↦ star p.zCoord ^ 2 *
    ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4 : ℝ) ^ (2 / 3 : ℝ) : ℝ) /
    (((‖p.zCoord‖ ^ (8 / 3 : ℝ) : ℝ) : ℂ) * p.complexPotential ^ 2))]
  exact ((((continuous_star.measurable.comp hz).pow_const 2).mul
    (Complex.continuous_ofReal.measurable.comp
      (((continuous_vert.measurable.pow_const 2).add
        (hz.norm.pow_const 4)).pow_const (2 / 3 : ℝ)))).div
    ((Complex.continuous_ofReal.measurable.comp (hz.norm.pow_const (8 / 3 : ℝ))).mul
      (hpot.pow_const 2)))

/-- Monotonicity of `heisenbergModulus4` in both domain `Ω` and curve family `Γ`. -/
theorem heisenbergModulus4_mono_domain_family {Ω₁ Ω₂ : Set (CRHeisenberg 1)} (hΩ : Ω₁ ⊆ Ω₂)
    {I : Set ℝ} {Γ₁ Γ₂ : Set (ℝ → CRHeisenberg 1)} (hΓ : Γ₁ ⊆ Γ₂) :
    heisenbergModulus4 Ω₁ I Γ₁ ≤ heisenbergModulus4 Ω₂ I Γ₂ := by
  rw [heisenbergModulus4_def, heisenbergModulus4_def]
  refine le_sInf ?_; rintro _ ⟨ρ, hρ, rfl⟩
  rw [mem_heisenbergAdmissibleDensities_iff] at hρ
  have hρ₁ : ρ ∈ heisenbergAdmissibleDensities Ω₁ I Γ₁ :=
    mem_heisenbergAdmissibleDensities_iff.mpr
      ⟨hρ.1.comp (continuous_inclusion hΩ).measurable, fun γ hγ ↦ hρ.2 γ (hΓ hγ)⟩
  exact (sInf_le (mem_image_of_mem _ hρ₁)).trans (lintegral_mono_set hΩ)

private lemma modulus4_sandwich {Ω₀ Ω : Set H1} {I : Set ℝ} {Γ₀ Γ : Set (ℝ → H1)}
    {M : ℝ≥0∞} (hΩ : Ω₀ ⊆ Ω) (hΓ : Γ₀ ⊆ Γ) (hlow : M ≤ heisenbergModulus4 Ω₀ I Γ₀)
    {ρ : H1 → ℝ≥0∞} (hρ_adm : ρ ∈ heisenbergAdmissibleDensities Ω I Γ)
    (hρ_int : (∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure H1) = M) :
    heisenbergModulus4 Ω I Γ = M :=
  le_antisymm
    ((heisenbergModulus4_def Ω I Γ ▸ sInf_le (mem_image_of_mem _ hρ_adm)).trans_eq hρ_int)
    (hlow.trans (heisenbergModulus4_mono_domain_family hΩ hΓ))

private lemma ennreal_rpow_four (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by simp

private lemma rpow_sqrt_exp_mul_sin {u s a : ℝ} (hs : 0 < rsin s) :
    (√(rexp u * rsin s)) ^ (2 * a) = rexp (a * u) * rsin s ^ a := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos (Real.exp_pos u) hs).le,
    show (1 / 2 : ℝ) * (2 * a) = a by ring, Real.mul_rpow (Real.exp_pos u).le hs.le,
    Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u]

private lemma rexp_rpow (a b x : ℝ) : (rexp (a * x)) ^ b = rexp (a * b * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring

private lemma norm_polar_curve (a : ℝ) {α : ℂ} (hα : ‖α‖ = 1) (ψ : ℝ) :
    ‖(√a : ℂ) * α * cexp ((ψ : ℂ) * I)‖ = √a := by
  rw [norm_mul, norm_mul, hα, mul_one, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma sqrt_inv_four_mul_rpow_four_thirds {x : ℝ} (hx : 0 < x) :
    √((4 * x ^ (4 / 3 : ℝ))⁻¹) = 2⁻¹ * x ^ (-2 / 3 : ℝ) := by
  rw [Real.sqrt_inv, Real.sqrt_mul (by norm_num),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, mul_inv, ← Real.rpow_neg hx.le]
  norm_num

private lemma star_polar_mul_polar {p q a b : ℝ} (hp : 0 < p) {α c : ℂ} (hα : ‖α‖ = 1) :
    star ((√p : ℂ) * α * cexp ((a : ℂ) * I)) *
        (((q / (2 * √p) : ℝ) : ℂ) * c * α * cexp ((b : ℂ) * I)) =
      ((q / 2 : ℝ) : ℂ) * c * cexp (((b - a : ℝ) : ℂ) * I) := by
  have hconj_α : (starRingEnd ℂ) α * α = 1 := by rw [Complex.conj_mul', hα]; norm_num
  have hsr : √p * (q / (2 * √p)) = q / 2 := by field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hcexp : (starRingEnd ℂ) (cexp ((a : ℂ) * I)) * cexp ((b : ℂ) * I) =
      cexp (((b - a : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [show (√p : ℂ) * (starRingEnd ℂ) α * (starRingEnd ℂ) (cexp ((a : ℂ) * I)) *
      (((q / (2 * √p) : ℝ) : ℂ) * c * α * cexp ((b : ℂ) * I)) =
    ((√p * (q / (2 * √p)) : ℝ) : ℂ) * c * ((starRingEnd ℂ) α * α) *
      ((starRingEnd ℂ) (cexp ((a : ℂ) * I)) * cexp ((b : ℂ) * I)) by push_cast; ring,
    hsr, hconj_α, hcexp, mul_one]

private lemma haar_restrict_slit_target {r : ℝ} (hr : 1 < r) (φ : ℝ × ℝ → ℂ)
    (hφ_cd : ContDiffOn ℝ ∞ φ (univ ×ˢ Ioo 0 π)) (hφ_im : ∀ uv, (φ uv).re = 0) :
    (HomogeneousGroup.haarMeasure H1).restrict
        (slitLeafDiffeomorph φ hφ_cd hφ_im (zero_lt_one.trans hr).le).target =
      (HomogeneousGroup.haarMeasure H1).restrict (koranyiAnnulus r) :=
  (Measure.restrict_congr_set (ae_eq_set.mpr ⟨
    measure_mono_null (by rintro _ ⟨⟨hp₁, _⟩, hp₂⟩; exact hp₂ hp₁) measure_empty,
    haar_diff_slit φ hφ_cd hφ_im (zero_lt_one.trans hr).le⟩)).trans
    (haarMeasure_restrict_puncturedKoranyiAnnulus r)

/-! ### 2. Radial Haar Integration Formula on `puncturedKoranyiAnnulus r` -/

private lemma div_bds_rad {rz t : ℝ} (hrz : 0 < rz) :
    -1 < t / √(t ^ 2 + rz ^ 4) ∧ t / √(t ^ 2 + rz ^ 4) < 1 := by
  have hR := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hrz 4))
  have hlt := abs_lt.mp (Real.sqrt_sq_eq_abs t ▸
    Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (pow_pos hrz 4)))
  exact ⟨(lt_div_iff₀ hR).mpr (by linarith [hlt.1]), (div_lt_one hR).mpr hlt.2⟩

private lemma r4_bounds_iff {R4 r : ℝ} (hr : 0 ≤ r) :
    (1 < √√R4 ∧ √√R4 < r) ↔ 1 < √R4 ∧ √R4 < r ^ 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg R4), Real.sqrt_nonneg √R4],
    (Real.sq_sqrt (Real.sqrt_nonneg R4)).symm ▸
      pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero⟩,
   fun ⟨h1, h2⟩ ↦ ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one h1,
    (Real.sqrt_sq hr).symm ▸ Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h2⟩⟩

/-- **2D Polar-Elliptic Haar Integration Formula** on `puncturedKoranyiAnnulus r` (`1 < r`):
integrates out the angular phase `θ ∈ (-π, π)` (`2 * π`) and changes variables `(rz, t) ↔ (u, v)`
along `(u, v) ↦ (√(e^u sin v), e^u cos v)` with Jacobian factor `2⁻¹ e^{2u}`. -/
theorem lintegral_puncturedKoranyiAnnulus_radial {r : ℝ} (hr : 1 < r)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ p in puncturedKoranyiAnnulus r, G p.vert ‖p.zCoord‖
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      ENNReal.ofReal (2 * π) *
        ∫⁻ u in Ioo 0 (2 * Real.log r), ∫⁻ v in Ioo 0 π,
          ENNReal.ofReal (2⁻¹ * Real.exp (2 * u)) *
            G (Real.exp u * Real.cos v) (√(Real.exp u * Real.sin v)) := by
  let T : Set (ℝ × ℝ) :=
    {trz | 0 < trz.1 ∧ 1 < √(trz.2 ^ 2 + trz.1 ^ 4) ∧ √(trz.2 ^ 2 + trz.1 ^ 4) < r ^ 2}
  let U : Set (ℝ × ℝ) := Ioo 0 (2 * rlog r) ×ˢ Ioo 0 π
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun uv ↦ (√(rexp uv.1 * rsin uv.2), rexp uv.1 * rcos uv.2)
  have hT_meas : MeasurableSet T :=
    have hRc : Continuous (fun trz : ℝ × ℝ ↦ √(trz.2 ^ 2 + trz.1 ^ 4)) :=
      ((continuous_snd.pow 2).add (continuous_fst.pow 4)).sqrt
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const hRc).inter (isOpen_lt hRc continuous_const))).measurableSet
  have hnorm_pol : ∀ {rz : ℝ} (hrz : 0 < rz) (θ : ℝ),
      ‖(rz : ℂ) * cexp ((θ : ℂ) * I)‖ = rz := fun hrz θ ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hrz.le, norm_exp_ofReal_mul_I, mul_one]
  have hmem_iff : ∀ {rz : ℝ} (hrz : 0 < rz) (θ t : ℝ),
      mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t ∈ puncturedKoranyiAnnulus r ↔ (rz, t) ∈ T := by
    intro rz hrz θ t
    have hz_ne : (mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t).zCoord ≠ 0 := by
      rw [CRHeisenberg.zCoord_mk1, ← norm_ne_zero_iff, hnorm_pol hrz θ]; exact hrz.ne'
    rw [mem_puncturedKoranyiAnnulus_iff, mem_koranyiAnnulus_iff,
      CRHeisenberg.koranyiNorm_eq_zCoord, CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1,
      hnorm_pol hrz θ, add_comm (rz ^ 4), r4_bounds_iff (zero_lt_one.trans hr).le]
    exact ⟨fun h ↦ ⟨hrz, h.1⟩, fun h ↦ ⟨h.2, hz_ne⟩⟩
  let F : H1 → ℝ≥0∞ := (puncturedKoranyiAnnulus r).indicator (fun p ↦ G p.vert ‖p.zCoord‖)
  have hF_meas : Measurable F :=
    (hG.comp (continuous_vert.measurable.prodMk continuous_zCoord.norm.measurable)).indicator
      (isOpen_puncturedKoranyiAnnulus r).measurableSet
  rw [← lintegral_indicator (isOpen_puncturedKoranyiAnnulus r).measurableSet]
  change ∫⁻ p, F p ∂HomogeneousGroup.haarMeasure H1 = _
  rw [haar_lintegral_polar hF_meas]
  have hpolar_rw : (∫⁻ rz in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ∫⁻ t : ℝ,
      ofR rz * F (mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t)) =
      ofR (2 * π) * ∫⁻ trz in T, ofR trz.1 * G trz.2 trz.1 := by
    have h_inner : ∀ rz ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (-π) π, ∫⁻ t : ℝ,
        ofR rz * F (mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t)) =
        ofR (2 * π) * ∫⁻ t : ℝ,
          T.indicator (fun trz : ℝ × ℝ ↦ ofR trz.1 * G trz.2 trz.1) (rz, t) := fun rz hrz ↦ by
      have ht_eq : ∀ θ t : ℝ, ofR rz * F (mk1 ((rz : ℂ) * cexp ((θ : ℂ) * I)) t) =
          T.indicator (fun trz : ℝ × ℝ ↦ ofR trz.1 * G trz.2 trz.1) (rz, t) := fun θ t ↦ by
        by_cases hm : (rz, t) ∈ T
        · simp only [F, indicator_of_mem ((hmem_iff hrz θ t).mpr hm), indicator_of_mem hm,
            CRHeisenberg.vert_mk1, CRHeisenberg.zCoord_mk1, hnorm_pol hrz θ]
        · simp only [F, indicator_of_notMem (mt (hmem_iff hrz θ t).mp hm),
            indicator_of_notMem hm, mul_zero]
      simp_rw [ht_eq]
      rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
    have hprod_meas :
        Measurable (T.indicator (fun trz : ℝ × ℝ ↦ ofR trz.1 * G trz.2 trz.1)) :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hG.comp (measurable_snd.prodMk measurable_fst))).indicator hT_meas
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [show (∫⁻ rz in Ioi (0 : ℝ), ∫⁻ t : ℝ,
          T.indicator (fun trz : ℝ × ℝ ↦ ofR trz.1 * G trz.2 trz.1) (rz, t)) =
        ∫⁻ rz : ℝ, ∫⁻ t : ℝ,
          T.indicator (fun trz : ℝ × ℝ ↦ ofR trz.1 * G trz.2 trz.1) (rz, t) by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun rz ↦ ?_
      by_cases hrz : 0 < rz
      · rw [indicator_of_mem hrz]
      · rw [indicator_of_notMem hrz]; symm
        exact (lintegral_eq_zero_iff'
          (hprod_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr
          (Eventually.of_forall fun t ↦ indicator_of_notMem (fun (h : (rz, t) ∈ T) ↦ hrz h.1) _),
      ← lintegral_prod _ hprod_meas.aemeasurable, ← Measure.volume_eq_prod,
      lintegral_indicator hT_meas]
  rw [hpolar_rw]; congr 1
  have hU_img : Ψ '' U = T := by
    ext ⟨rz, t⟩; refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩; dsimp only at hu hv
      obtain ⟨hz0, _, _, hR, _, _⟩ := polar_ids (u := u) hv
      dsimp only [Ψ] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
      refine ⟨hz0, ?_, ?_⟩
      · rw [hR]; exact Real.one_lt_exp_iff.mpr hu.1
      · rw [hR, show r ^ 2 = rexp (2 * rlog r) by
          rw [show (2 : ℝ) * rlog r = rlog (r ^ 2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos (zero_lt_one.trans hr) 2)], Real.exp_lt_exp]
        exact hu.2
    · rintro ⟨hrz, hR1, hR2⟩
      set R := √(t ^ 2 + rz ^ 4); have hR_pos : 0 < R := zero_lt_one.trans hR1
      obtain ⟨hn, hd⟩ := div_bds_rad hrz
      refine ⟨(rlog R, racos (t / R)), ⟨⟨Real.log_pos hR1, by
        rw [show (2 : ℝ) * rlog r = rlog (r ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_lt_log hR_pos hR2⟩,
        ⟨Real.arccos_pos.mpr hd, Real.arccos_lt_pi.mpr hn⟩⟩, Prod.ext ?_ ?_⟩
      · have hsin : rsin (racos (t / R)) = rz ^ 2 / R := by
          rw [Real.sin_arccos, div_pow, one_sub_div (pow_ne_zero 2 hR_pos.ne'),
            show R ^ 2 - t ^ 2 = (rz ^ 2) ^ 2 by
              rw [Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hrz 4)).le]; ring,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hR_pos.le]
        dsimp only [Ψ]; rw [Real.exp_log hR_pos, hsin, mul_div_cancel₀ _ hR_pos.ne',
          Real.sqrt_sq hrz.le]
      · dsimp only [Ψ]; rw [Real.exp_log hR_pos, Real.cos_arccos hn.le hd.le,
          mul_div_cancel₀ _ hR_pos.ne']
  have hU_inj : InjOn Ψ U := by
    rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ h; dsimp only at hv₁ hv₂
    obtain ⟨_, _, _, _, hlog₁, harc₁⟩ := polar_ids (u := u₁) hv₁
    obtain ⟨_, _, _, _, hlog₂, harc₂⟩ := polar_ids (u := u₂) hv₂
    have hfst := congrArg Prod.fst h; have hsnd := congrArg Prod.snd h
    dsimp only [Ψ] at hfst hsnd
    exact Prod.ext (hlog₁.symm.trans (by rw [hfst, hsnd, hlog₂]))
      (harc₁.symm.trans (by rw [hfst, hsnd, harc₂]))
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun uv ↦
    let z0 := √(rexp uv.1 * rsin uv.2); let t0 := rexp uv.1 * rcos uv.2
    ((z0 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (t0 / (2 * z0)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (t0 • ContinuousLinearMap.fst ℝ ℝ ℝ - (z0 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf' : ∀ uv ∈ U, HasFDerivWithinAt Ψ (f' uv) U uv := by
    rintro ⟨u, v⟩ ⟨_, hv⟩; dsimp only at hv
    obtain ⟨hz0, hz0sq, _, _, _, _⟩ := polar_ids (u := u) hv
    have hp : rexp u * rsin v ≠ 0 :=
      (mul_pos (Real.exp_pos u) (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2)).ne'
    have hd_exp : HasFDerivAt (fun x : ℝ × ℝ ↦ rexp x.1)
        ((rexp u) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      have h1 := (Real.hasDerivAt_exp u).comp_hasFDerivAt (u, v)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    have hd_sin : HasFDerivAt (fun x : ℝ × ℝ ↦ rsin x.2)
        ((rcos v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      have h1 := (Real.hasDerivAt_sin v).comp_hasFDerivAt (u, v)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    have hd_cos : HasFDerivAt (fun x : ℝ × ℝ ↦ rcos x.2)
        ((-rsin v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      have h1 := (Real.hasDerivAt_cos v).comp_hasFDerivAt (u, v)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [smul_eq_mul])
    refine (((hd_exp.mul hd_sin).sqrt hp).prodMk (hd_exp.mul hd_cos) |>.congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ Prod.ext ?_ ?_)).hasFDerivWithinAt <;>
      simp only [f', ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
        smul_eq_mul, Pi.mul_apply]
    · field_simp [hz0.ne']; rw [hz0sq]; ring
    · rw [hz0sq]; ring
  have hdet_mul : ∀ uv ∈ U, |(f' uv).det| * (Ψ uv).1 = 2⁻¹ * rexp (2 * uv.1) := by
    rintro ⟨u, v⟩ ⟨_, hv⟩; dsimp only at hv
    obtain ⟨hz0, _, hR2, _, _, _⟩ := polar_ids (u := u) hv
    set z0 := √(rexp u * rsin v)
    let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
    have he0 : e (Pi.single 0 1) = (1, 0) := by ext <;> simp [e]
    have he1 : e (Pi.single 1 1) = (0, 1) := by ext <;> simp [e]
    have hmat : (f' (u, v)).det = -(rexp (2 * u)) / (2 * z0) := by
      change (f' (u, v)).toLinearMap.det = _
      rw [(LinearMap.det_conj (f' (u, v)).toLinearMap e.symm).symm,
        ← LinearMap.det_toMatrix', Matrix.det_fin_two]
      let M := LinearMap.toMatrix'
        (e.symm.toLinearMap ∘ₗ (f' (u, v)).toLinearMap ∘ₗ e.toLinearMap)
      have h00 : M 0 0 = z0 / 2 := by
        change (e.symm (f' (u, v) (e (Pi.single 0 1)))) 0 = _; rw [he0]; simp [e, f', z0]
      have h01 : M 0 1 = rexp u * rcos v / (2 * z0) := by
        change (e.symm (f' (u, v) (e (Pi.single 1 1)))) 0 = _; rw [he1]; simp [e, f', z0]
      have h10 : M 1 0 = rexp u * rcos v := by
        change (e.symm (f' (u, v) (e (Pi.single 0 1)))) 1 = _; rw [he0]; simp [e, f']
      have h11 : M 1 1 = -(z0 ^ 2) := by
        change (e.symm (f' (u, v) (e (Pi.single 1 1)))) 1 = _; rw [he1]; simp [e, f', z0]
      change M 0 0 * M 1 1 - M 0 1 * M 1 0 = _
      rw [h00, h01, h10, h11]; field_simp [hz0.ne']; linear_combination -hR2
    rw [hmat, abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos zero_lt_two hz0)]
    change rexp (2 * u) / (2 * z0) * z0 = _; field_simp [hz0.ne']
  have hU_meas : MeasurableSet U := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hH_meas : Measurable (fun uv : ℝ × ℝ ↦
      ofR (2⁻¹ * rexp (2 * uv.1)) * G (rexp uv.1 * rcos uv.2) √(rexp uv.1 * rsin uv.2)) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).measurable).mul
      (hG.comp (((Real.continuous_exp.comp continuous_fst).mul
        (Real.continuous_cos.comp continuous_snd)).prodMk
        ((Real.continuous_exp.comp continuous_fst).mul
          (Real.continuous_sin.comp continuous_snd)).sqrt).measurable)
  rw [← hU_img, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas hf' hU_inj,
    setLIntegral_congr_fun hU_meas fun uv huv ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hdet_mul uv huv],
    Measure.volume_eq_prod]
  dsimp only [U, Ψ]; rw [setLIntegral_prod _ hH_meas.aemeasurable]

/-! ### 3. Horizontal Spherical-Arc Foliation `Γ` on `A_r` -/

/-- Horizontal spherical-arc curve
`γ_{x, α}(s) = (√(e^x sin s) α e^{i s / 2}, e^x cos s)` on `(0, π)`. -/
def koranyiHorizCurve (x : ℝ) (α : ℂ) (s : ℝ) : CRHeisenberg 1 :=
  CRHeisenberg.mk1
    (√(Real.exp x * Real.sin s) * α * Complex.exp ((s : ℂ) * Complex.I / 2))
    (Real.exp x * Real.cos s)

/-- Definitional unfolding of `koranyiHorizCurve`. -/
theorem koranyiHorizCurve_def (x : ℝ) (α : ℂ) (s : ℝ) :
    koranyiHorizCurve x α s = CRHeisenberg.mk1
      (√(Real.exp x * Real.sin s) * α * Complex.exp ((s : ℂ) * Complex.I / 2))
      (Real.exp x * Real.cos s) := rfl

/-- Complex coordinate of `koranyiHorizCurve`. -/
@[simp, grind =] theorem zCoord_koranyiHorizCurve (x : ℝ) (α : ℂ) (s : ℝ) :
    (koranyiHorizCurve x α s).zCoord =
      √(Real.exp x * Real.sin s) * α * Complex.exp ((s : ℂ) * Complex.I / 2) :=
  CRHeisenberg.zCoord_mk1 _ _

/-- Vertical coordinate of `koranyiHorizCurve`. -/
@[simp, grind =] theorem vert_koranyiHorizCurve (x : ℝ) (α : ℂ) (s : ℝ) :
    (koranyiHorizCurve x α s).vert = Real.exp x * Real.cos s :=
  CRHeisenberg.vert_mk1 _ _

/-- Constant `q_0`-length `C = 2⁻¹ ∫_0^π sin(s)^{-2/3} ds` of horizontal leaves on `A_r`. -/
def koranyiHorizLengthConst : ℝ := 2⁻¹ * ∫ s in Ioo 0 π, (Real.sin s) ^ (-2 / 3 : ℝ)

/-- Definitional unfolding of `koranyiHorizLengthConst`. -/
theorem koranyiHorizLengthConst_def :
    koranyiHorizLengthConst = 2⁻¹ * ∫ s in Ioo 0 π, (Real.sin s) ^ (-2 / 3 : ℝ) := rfl

/-- Integrability of `s ↦ (Real.sin s) ^ (-2 / 3 : ℝ)` on `Ioo 0 π`. -/
theorem integrableOn_sin_rpow_neg_two_thirds :
    IntegrableOn (fun s : ℝ ↦ (Real.sin s) ^ (-2 / 3 : ℝ)) (Ioo 0 π) := by
  have h_left : IntegrableOn (fun s : ℝ ↦ (rsin s) ^ (-2 / 3 : ℝ)) (Ioo 0 (π / 2)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (rsin s) ^ (-2 / 3 : ℝ)) (Ioo 0 (π / 2)) := fun s hs ↦
      (Real.continuousAt_rpow_const _ _ (.inl (Real.sin_pos_of_pos_of_lt_pi hs.1
        (hs.2.trans (half_lt_self Real.pi_pos))).ne')).comp
        Real.continuous_sin.continuousAt |>.continuousWithinAt
    have hint_pow : IntegrableOn (fun s : ℝ ↦ s ^ (-2 / 3 : ℝ)) (Ioo 0 (π / 2)) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_div_two_pos).mpr (by norm_num)
    refine (hint_pow.const_mul ((2 / π) ^ (-2 / 3 : ℝ))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos zero_lt_two Real.pi_pos) hs.1)
      (Real.mul_le_sin hs.1.le hs.2.le) (by norm_num : (-2 / 3 : ℝ) ≤ 0)
    rw [Real.mul_rpow (div_pos zero_lt_two Real.pi_pos).le hs.1.le] at hle
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le
      (hs.2.le.trans (half_le_self Real.pi_pos.le))) _)]
  have hi_left : IntervalIntegrable (fun s : ℝ ↦ (rsin s) ^ (-2 / 3 : ℝ)) volume 0 (π / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le).mpr h_left
  have hi_right : IntervalIntegrable (fun s : ℝ ↦ (rsin s) ^ (-2 / 3 : ℝ)) volume (π / 2) π := by
    have hcomp := hi_left.comp_sub_left π
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring,
      show (fun s : ℝ ↦ rsin (π - s) ^ (-2 / 3 : ℝ)) = fun s ↦ rsin s ^ (-2 / 3 : ℝ) from
        funext fun s ↦ by rw [Real.sin_pi_sub]] at hcomp
    exact hcomp.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp (hi_left.trans hi_right)

/-- Positivity `0 < koranyiHorizLengthConst`. -/
theorem koranyiHorizLengthConst_pos : 0 < koranyiHorizLengthConst := by
  rw [koranyiHorizLengthConst_def]
  refine mul_pos (by norm_num) ((setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le _)
    integrableOn_sin_rpow_neg_two_thirds).mpr
    ((isOpen_Ioo.measure_pos volume ⟨π / 2, Real.pi_div_two_pos,
      half_lt_self Real.pi_pos⟩).trans_le (measure_mono fun s hs ↦
        ⟨(Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2) _).ne', hs⟩)))

/-- Horizontal derivative `(zCoord ∘ koranyiHorizCurve x α)'(s)` for `s ∈ Ioo 0 π`. -/
theorem deriv_zCoord_koranyiHorizCurve (x : ℝ) (α : ℂ) {s : ℝ} (hs : s ∈ Ioo 0 π) :
    deriv (CRHeisenberg.zCoord ∘ koranyiHorizCurve x α) s =
      ((Real.exp x / (2 * √(Real.exp x * Real.sin s)) : ℝ) : ℂ) * α *
        Complex.exp (3 * (s : ℂ) * Complex.I / 2) := by
  have hp : 0 < rexp x * rsin s := mul_pos (Real.exp_pos x)
    (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  have hzr : HasDerivAt (fun τ : ℝ ↦ (√(rexp x * rsin τ) : ℂ))
      (((rexp x * rcos s / (2 * √(rexp x * rsin s)) : ℝ) : ℂ)) s :=
    (((Real.hasDerivAt_sin s).const_mul (rexp x)).sqrt hp.ne').ofReal_comp
  have hexp : HasDerivAt (fun τ : ℝ ↦ cexp ((τ : ℂ) * I / 2))
      ((I / 2) * cexp ((s : ℂ) * I / 2)) s :=
    ((((hasDerivAt_id s).ofReal_comp.mul_const I).div_const 2).congr_deriv
      (by simp)).cexp.congr_deriv (mul_comm _ _)
  have heq : CRHeisenberg.zCoord ∘ koranyiHorizCurve x α =
      (fun τ : ℝ ↦ (√(rexp x * rsin τ) : ℂ) * α) * fun τ : ℝ ↦ cexp ((τ : ℂ) * I / 2) :=
    funext fun τ ↦ zCoord_koranyiHorizCurve x α τ
  have hsplit : cexp (3 * (s : ℂ) * I / 2) = cexp ((s : ℂ) * I) * cexp ((s : ℂ) * I / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_s : cexp ((s : ℂ) * I) = (rcos s : ℂ) + (rsin s : ℂ) * I := by
    rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsqrt_ne : (√(rexp x * rsin s) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [heq, ((hzr.mul_const α).mul hexp).deriv, hsplit, hexp_s]
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat]
  have hterm : (√(rexp x * rsin s) : ℂ) * α * (I / 2 * cexp ((s : ℂ) * I / 2)) =
      ((rexp x : ℂ) * (rsin s : ℂ) / (√(rexp x * rsin s) : ℂ)) * α *
        (I / 2 * cexp ((s : ℂ) * I / 2)) := by
    congr 2; exact eq_div_of_mul_eq hsqrt_ne (by
      rw [← sq, ← ofReal_pow, Real.sq_sqrt hp.le, ofReal_mul])
  rw [hterm]; ring

/-- `koranyiHorizCurve x α` is analytic Legendrian on `Ioo 0 π` whenever `‖α‖ = 1`. -/
theorem isAnalyticLegendrianOn_koranyiHorizCurve (x : ℝ) {α : ℂ} (hα : ‖α‖ = 1) :
    CRHeisenberg.IsAnalyticLegendrianOn (Ioo 0 π) (koranyiHorizCurve x α) := by
  have ht_eq : CRHeisenberg.vert ∘ koranyiHorizCurve x α = fun τ ↦ rexp x * rcos τ :=
    funext fun τ ↦ vert_koranyiHorizCurve x α τ
  refine ⟨?_, ?_, fun s hs ↦ ?_⟩
  · rw [show CRHeisenberg.zCoord ∘ koranyiHorizCurve x α = fun τ ↦
        (√(rexp x * rsin τ) : ℂ) * α * cexp ((τ : ℂ) * I / 2) from
      funext fun τ ↦ zCoord_koranyiHorizCurve x α τ]
    intro s hs
    have hsqrt : ContDiffAt ℝ 1 (fun τ ↦ √(rexp x * rsin τ)) s :=
      ((contDiff_const.mul Real.contDiff_sin).of_le le_top).contDiffAt.sqrt
        (mul_pos (Real.exp_pos x) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)).ne'
    have hexp : ContDiff ℝ 1 (fun τ : ℝ ↦ cexp ((τ : ℂ) * I / 2)) :=
      contDiff_exp.comp (((ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const).div_const 2)
    exact (((ofRealCLM.contDiff.of_le le_top).contDiffAt.comp s hsqrt).mul
      contDiffAt_const).mul hexp.contDiffAt |>.contDiffWithinAt
  · rw [ht_eq]; exact ((contDiff_const.mul Real.contDiff_cos).of_le le_top).contDiffOn
  · have hdt : deriv (CRHeisenberg.vert ∘ koranyiHorizCurve x α) s = -(rexp x * rsin s) := by
      rw [ht_eq]; exact (((Real.hasDerivAt_cos s).const_mul (rexp x)).deriv).trans (by ring)
    have h := star_polar_mul_polar (mul_pos (Real.exp_pos x)
        (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)) (q := rexp x)
      (a := s / 2) (b := 3 * s / 2) (c := (1 : ℂ)) hα
    rw [show ((s / 2 : ℝ) : ℂ) * I = (s : ℂ) * I / 2 by push_cast; ring,
      show ((3 * s / 2 : ℝ) : ℂ) * I = 3 * (s : ℂ) * I / 2 by push_cast; ring,
      show 3 * s / 2 - s / 2 = s by ring, exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at h
    simp only [mul_one] at h
    rw [hdt, deriv_zCoord_koranyiHorizCurve x α hs, zCoord_koranyiHorizCurve, h]
    simp only [add_im, mul_im, I_re, I_im, add_re, mul_re, ofReal_re, ofReal_im]; ring

/-- Explicit trajectory calculation `q_0(γ_{x, α}(s)) (z'(s))^2 = 1 / (4 sin^{4/3} s)`. -/
theorem annulusQ0Coeff_mul_deriv_sq_koranyiHorizCurve (x : ℝ) {α : ℂ} (hα : ‖α‖ = 1)
    {s : ℝ} (hs : s ∈ Ioo 0 π) :
    annulusQ0Coeff (koranyiHorizCurve x α s) *
        (deriv (CRHeisenberg.zCoord ∘ koranyiHorizCurve x α) s) ^ 2 =
      (((4 * (Real.sin s) ^ (4 / 3 : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hp : 0 < rexp x * rsin s := mul_pos (Real.exp_pos x) hsin
  have hnz : ‖(koranyiHorizCurve x α s).zCoord‖ = √(rexp x * rsin s) := by
    rw [zCoord_koranyiHorizCurve, show (s : ℂ) * I / 2 = ((s / 2 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_polar_curve _ hα _
  have hR2 : (koranyiHorizCurve x α s).vert ^ 2 + ‖(koranyiHorizCurve x α s).zCoord‖ ^ 4 =
      rexp (2 * x) := by rw [vert_koranyiHorizCurve, hnz]; exact (polar_ids hs).2.2.1
  have hpot : (koranyiHorizCurve x α s).complexPotential = (rexp x : ℂ) * cexp ((s : ℂ) * I) := by
    rw [CRHeisenberg.complexPotential_def, vert_koranyiHorizCurve, hnz, Real.sq_sqrt hp.le,
      exp_mul_I]; push_cast; ring
  have h83 : ‖(koranyiHorizCurve x α s).zCoord‖ ^ (8 / 3 : ℝ) =
      rexp (4 / 3 * x) * rsin s ^ (4 / 3 : ℝ) := by
    rw [hnz, show (8 / 3 : ℝ) = 2 * (4 / 3) by norm_num]; exact rpow_sqrt_exp_mul_sin hsin
  have hnum_pow : (star ((√(rexp x * rsin s) : ℂ) * α * cexp ((s : ℂ) * I / 2))) ^ 2 *
      (((rexp x / (2 * √(rexp x * rsin s)) : ℝ) : ℂ) * α * cexp (3 * (s : ℂ) * I / 2)) ^ 2 =
      ((rexp x ^ 2 / 4 : ℝ) : ℂ) * cexp ((s : ℂ) * I) ^ 2 := by
    have h := star_polar_mul_polar hp (q := rexp x)
      (a := s / 2) (b := 3 * s / 2) (c := (1 : ℂ)) hα
    rw [show ((s / 2 : ℝ) : ℂ) * I = (s : ℂ) * I / 2 by push_cast; ring,
      show ((3 * s / 2 : ℝ) : ℂ) * I = 3 * (s : ℂ) * I / 2 by push_cast; ring,
      show 3 * s / 2 - s / 2 = s by ring] at h
    simp only [mul_one] at h; rw [← mul_pow, h, mul_pow, ← ofReal_pow]; congr 1
    simp only [ofReal_div, ofReal_pow, ofReal_ofNat]; ring
  rw [annulusQ0Coeff_def, hR2, rexp_rpow, show (2 : ℝ) * (2 / 3) * x = 4 / 3 * x by ring,
    h83, hpot, deriv_zCoord_koranyiHorizCurve x α hs, zCoord_koranyiHorizCurve,
    div_mul_eq_mul_div, mul_right_comm _ (rexp (4 / 3 * x) : ℂ), hnum_pow]
  simp only [ofReal_inv, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
  field_simp [ofReal_ne_zero.mpr (Real.exp_pos (4 / 3 * x)).ne',
    ofReal_ne_zero.mpr (Real.exp_pos x).ne',
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hsin _).ne', Complex.exp_ne_zero ((s : ℂ) * I)]

/-- `koranyiHorizCurve x α` is a horizontal trajectory of `annulusQ0Coeff` on `Ioo 0 π`
whenever `‖α‖ = 1`. -/
theorem isHeisenbergHorizontalTrajectoryOn_koranyiHorizCurve (x : ℝ) {α : ℂ} (hα : ‖α‖ = 1) :
    IsHeisenbergHorizontalTrajectoryOn annulusQ0Coeff (Ioo 0 π) (koranyiHorizCurve x α) := by
  refine ⟨isAnalyticLegendrianOn_koranyiHorizCurve x hα, fun s hs ↦ ?_⟩
  rw [annulusQ0Coeff_mul_deriv_sq_koranyiHorizCurve x hα hs, ofReal_im, ofReal_re]
  exact ⟨rfl, inv_pos.mpr (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2) _))⟩

/-- Every horizontal leaf `koranyiHorizCurve x α` (`‖α‖ = 1`) has constant finite `q_0`-length
`ENNReal.ofReal koranyiHorizLengthConst`. -/
theorem heisenbergQLength_koranyiHorizCurve (x : ℝ) {α : ℂ} (hα : ‖α‖ = 1) :
    heisenbergQLength annulusQ0Coeff (Ioo 0 π) (koranyiHorizCurve x α) =
      ENNReal.ofReal koranyiHorizLengthConst := by
  rw [heisenbergQLength_def]
  have htraj := isHeisenbergHorizontalTrajectoryOn_koranyiHorizCurve x hα
  have hcongr : ∀ s ∈ Ioo 0 π, ofR (√‖annulusQ0Coeff (koranyiHorizCurve x α s)‖ *
      ‖deriv (CRHeisenberg.zCoord ∘ koranyiHorizCurve x α) s‖) =
      ofR (2⁻¹ * (rsin s) ^ (-2 / 3 : ℝ)) := fun s hs ↦ by
    rw [← htraj.sqrt_re_mul_deriv_zCoord_sq hs,
      annulusQ0Coeff_mul_deriv_sq_koranyiHorizCurve x hα hs, ofReal_re,
      sqrt_inv_four_mul_rpow_four_thirds (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_sin_rpow_neg_two_thirds.const_mul 2⁻¹)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ mul_nonneg (by norm_num)
        (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).le _)),
    integral_const_mul, ← koranyiHorizLengthConst_def]

/-- Smooth (`C^2`) slit partial diffeomorphism parametrizing the horizontal spherical-arc
foliation `koranyiHorizCurve` on `puncturedKoranyiAnnulus r` (`1 < r`). -/
def koranyiHorizSlitDiffeomorph (r : ℝ) (hr : 1 < r) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2 :=
  let φ : ℝ × ℝ → ℂ := fun uv ↦ ((uv.2 / 2 : ℝ) : ℂ) * I
  let d := slitLeafDiffeomorph φ
    (((Complex.ofRealCLM.contDiff.comp (contDiff_snd.div_const 2)).mul contDiff_const).contDiffOn)
    (fun uv ↦ by simp [φ]) (zero_lt_one.trans hr).le
  let e : Param3 ≃L[ℝ] Param3 :=
    { toFun := fun sxθ ↦ (sxθ.2.1, (sxθ.1, sxθ.2.2))
      invFun := fun xsθ ↦ (xsθ.2.1, (xsθ.1, xsθ.2.2))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let heq : ∀ s x θ : ℝ,
      koranyiHorizCurve x (cexp ((θ : ℂ) * I)) s = slitLeafMap φ (x, (s, θ)) := fun s x θ ↦ by
    change mk1 (√(rexp x * rsin s) * cexp ((θ : ℂ) * I) * cexp ((s : ℂ) * I / 2))
        (rexp x * rcos s) =
      mk1 (√(rexp x * rsin s) * cexp ((θ : ℂ) * I) * cexp (((s / 2 : ℝ) : ℂ) * I))
        (rexp x * rcos s)
    rw [show (s : ℂ) * I / 2 = ((s / 2 : ℝ) : ℂ) * I by push_cast; ring]
  { toFun := fun sxθ ↦ koranyiHorizCurve sxθ.2.1 (cexp ((sxθ.2.2 : ℂ) * I)) sxθ.1
    invFun := fun p ↦ e.symm (d.invFun p)
    source := Ioo 0 π ×ˢ (Ioo 0 (2 * rlog r) ×ˢ Ioo (-π) π)
    target := d.target
    map_source' := by rintro ⟨s, x, θ⟩ ⟨hs, hx, hθ⟩; rw [heq]; exact d.map_source ⟨hx, hs, hθ⟩
    map_target' := fun _ hp ↦ have hm := d.map_target hp; ⟨hm.2.1, hm.1, hm.2.2⟩
    left_inv' := by
      rintro ⟨s, x, θ⟩ ⟨hs, hx, hθ⟩; dsimp only; rw [heq]
      have hl : d.symm (d (x, (s, θ))) = (x, (s, θ)) := d.left_inv ⟨hx, hs, hθ⟩
      exact congrArg e.symm hl
    right_inv' := by intro p hp; dsimp only [e]; rw [heq]; exact d.right_inv hp
    open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    open_target := d.open_target
    contMDiffOn_toFun := by
      rw [show (fun sxθ : Param3 ↦ koranyiHorizCurve sxθ.2.1 (cexp ((sxθ.2.2 : ℂ) * I)) sxθ.1) =
          d.toFun ∘ e from funext fun ⟨s, x, θ⟩ ↦ heq s x θ]
      refine (d.contMDiffOn_toFun.of_le (by simp)).comp
        (e.contDiff.of_le le_top).contMDiff.contMDiffOn ?_
      rintro ⟨s, x, θ⟩ ⟨hs, hx, hθ⟩; exact ⟨hx, hs, hθ⟩
    contMDiffOn_invFun := (e.symm.contDiff.of_le le_top).contMDiff.comp_contMDiffOn
      (d.contMDiffOn_invFun.of_le (by simp)) }

/-- Pointwise evaluation of `koranyiHorizSlitDiffeomorph`. -/
@[simp, grind =] theorem koranyiHorizSlitDiffeomorph_apply (r : ℝ) (hr : 1 < r)
    (s : ℝ) (p : ℝ × ℝ) :
    koranyiHorizSlitDiffeomorph r hr (s, p) =
      koranyiHorizCurve p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)) s := rfl

/-- Source set of `koranyiHorizSlitDiffeomorph`. -/
@[simp, grind =] theorem koranyiHorizSlitDiffeomorph_source (r : ℝ) (hr : 1 < r) :
    (koranyiHorizSlitDiffeomorph r hr).source =
      Ioo 0 π ×ˢ (Ioo 0 (2 * Real.log r) ×ˢ Ioo (-π) π) := rfl

private lemma koranyiHorizSlitDiffeomorph_target_subset (r : ℝ) (hr : 1 < r) :
    (koranyiHorizSlitDiffeomorph r hr).target ⊆ puncturedKoranyiAnnulus r :=
  fun _ hp ↦ hp.1

private lemma haar_restrict_koranyiHorizSlit (r : ℝ) (hr : 1 < r) :
    Measure.restrict (HomogeneousGroup.haarMeasure (CRHeisenberg 1))
        (koranyiHorizSlitDiffeomorph r hr).target =
      Measure.restrict (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) (koranyiAnnulus r) :=
  haar_restrict_slit_target hr (fun uv ↦ ((uv.2 / 2 : ℝ) : ℂ) * I)
    (((Complex.ofRealCLM.contDiff.comp (contDiff_snd.div_const 2)).mul contDiff_const).contDiffOn)
    (fun uv ↦ by simp)

/-- Exact `q_0`-volume `Vol_{q_0}(A_r \ ({0} × ℝ)) = 4 π C log r`. -/
theorem heisenbergQVolume_annulusQ0Coeff_puncturedKoranyiAnnulus {r : ℝ} (hr : 1 < r) :
    heisenbergQVolume annulusQ0Coeff (puncturedKoranyiAnnulus r) =
      ENNReal.ofReal (4 * π * koranyiHorizLengthConst * Real.log r) := by
  rw [heisenbergQVolume_def]
  let G : ℝ → ℝ → ℝ≥0∞ := fun t rz ↦ ofR (rz ^ (-4 / 3 : ℝ) * (t ^ 2 + rz ^ 4) ^ (-2 / 3 : ℝ))
  have hG : Measurable (Function.uncurry G) := ((measurable_snd.pow_const _).mul
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 4)).pow_const _)).ennreal_ofReal
  rw [setLIntegral_congr_fun (isOpen_puncturedKoranyiAnnulus r).measurableSet
    (fun p hp ↦ by rw [norm_annulusQ0Coeff_sq hp.2]),
    lintegral_puncturedKoranyiAnnulus_radial hr hG]
  have hinner : ∀ u ∈ Ioo 0 (2 * rlog r), (∫⁻ v in Ioo 0 π,
      ofR (2⁻¹ * rexp (2 * u)) * G (rexp u * rcos v) (√(rexp u * rsin v))) =
      ofR koranyiHorizLengthConst := fun u _ ↦ by
    have hcv : ∀ v ∈ Ioo 0 π, ofR (2⁻¹ * rexp (2 * u)) *
        G (rexp u * rcos v) (√(rexp u * rsin v)) = ofR (2⁻¹ * (rsin v) ^ (-2 / 3 : ℝ)) :=
      fun v hv ↦ by
        have hsin := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
        obtain ⟨_, _, hR2, _, _, _⟩ := polar_ids hv
        dsimp only [G]; rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
        congr 1
        rw [show (-4 / 3 : ℝ) = 2 * (-2 / 3) by norm_num, rpow_sqrt_exp_mul_sin hsin, hR2,
          rexp_rpow, show 2⁻¹ * rexp (2 * u) *
              (rexp (-2 / 3 * u) * rsin v ^ (-2 / 3 : ℝ) * rexp (2 * (-2 / 3) * u)) =
            2⁻¹ * (rexp (2 * u) * rexp (-2 / 3 * u) * rexp (2 * (-2 / 3) * u)) *
              rsin v ^ (-2 / 3 : ℝ) by ring,
          ← Real.exp_add, ← Real.exp_add,
          show 2 * u + -2 / 3 * u + 2 * (-2 / 3) * u = 0 by ring, Real.exp_zero, mul_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcv, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_sin_rpow_neg_two_thirds.const_mul 2⁻¹)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ mul_nonneg (by norm_num)
          (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).le _)),
      integral_const_mul, ← koranyiHorizLengthConst_def]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul koranyiHorizLengthConst_pos.le,
    ← ENNReal.ofReal_mul (mul_pos zero_lt_two Real.pi_pos).le]; congr 1; ring

/-- Exact `q_0`-volume `Vol_{q_0}(A_r) = 4 π C log r`. -/
theorem heisenbergQVolume_annulusQ0Coeff_koranyiAnnulus {r : ℝ} (hr : 1 < r) :
    heisenbergQVolume annulusQ0Coeff (koranyiAnnulus r) =
      ENNReal.ofReal (4 * π * koranyiHorizLengthConst * Real.log r) := by
  rw [← heisenbergQVolume_annulusQ0Coeff_puncturedKoranyiAnnulus hr, heisenbergQVolume_def,
    heisenbergQVolume_def, haarMeasure_restrict_puncturedKoranyiAnnulus]

/-- Exact `4`-modulus of the slit horizontal spherical-arc foliation on `A_r`. -/
theorem heisenbergModulus4_koranyiHorizSlit {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (koranyiHorizSlitDiffeomorph r hr).target (Ioo 0 π)
        ((fun (p : ℝ × ℝ) (s : ℝ) ↦ koranyiHorizSlitDiffeomorph r hr (s, p)) ''
          (Ioo 0 (2 * Real.log r) ×ˢ Ioo (-π) π)) =
      ENNReal.ofReal (4 * π * Real.log r / koranyiHorizLengthConst ^ 3) := by
  have hC := koranyiHorizLengthConst_pos
  have hmod := heisenbergModulus4_foliation_of_const_length isOpen_Ioo ordConnected_Ioo
    ⟨π / 2, Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩ (isOpen_Ioo.prod isOpen_Ioo)
    (koranyiHorizSlitDiffeomorph r hr) (koranyiHorizSlitDiffeomorph_source r hr) rfl
    ((contMDiffOn_annulusQ0Coeff_puncturedKoranyiAnnulus r).mono
      (koranyiHorizSlitDiffeomorph_target_subset r hr) |>.of_le (by simp))
    (fun p hp ↦ heisenbergB2_annulusQ0Coeff (koranyiHorizSlitDiffeomorph_target_subset r hr hp).2)
    (fun ⟨x, θ⟩ _ ↦ by
      simpa only [koranyiHorizSlitDiffeomorph_apply] using
        isHeisenbergHorizontalTrajectoryOn_koranyiHorizCurve x (Complex.norm_exp_ofReal_mul_I θ))
    hC (by rintro _ ⟨⟨x, θ⟩, _, rfl⟩
           simpa only [koranyiHorizSlitDiffeomorph_apply] using
             heisenbergQLength_koranyiHorizCurve x (Complex.norm_exp_ofReal_mul_I θ))
  rw [hmod, heisenbergQVolume_def, haar_restrict_koranyiHorizSlit r hr,
    ← heisenbergQVolume_def, heisenbergQVolume_annulusQ0Coeff_koranyiAnnulus hr,
    ← ENNReal.ofReal_div_of_pos (pow_pos hC 4)]
  congr 1; field_simp [hC.ne']

private lemma horiz_rho0_mem_adm (Ω : Set H1) (r : ℝ) :
    (fun p : H1 ↦ ofR √‖annulusQ0Coeff p‖ / ofR koranyiHorizLengthConst) ∈
      heisenbergAdmissibleDensities Ω (Ioo 0 π)
        ((fun (p : ℝ × ℂ) ↦ koranyiHorizCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 (2 * rlog r) ∧ ‖p.2‖ = 1}) := by
  rw [mem_heisenbergAdmissibleDensities_iff]
  refine ⟨((measurable_annulusQ0Coeff.norm.sqrt.ennreal_ofReal).div measurable_const).comp
    measurable_subtype_coe, ?_⟩
  rintro _ ⟨⟨x, α⟩, ⟨_, hα⟩, rfl⟩; rw [heisenbergLineIntegral_def]
  simp_rw [fun s : ℝ ↦ show (ofR √‖annulusQ0Coeff (koranyiHorizCurve x α s)‖ /
      ofR koranyiHorizLengthConst) *
      ofR ‖deriv (CRHeisenberg.zCoord ∘ koranyiHorizCurve x α) s‖ =
      (ofR koranyiHorizLengthConst)⁻¹ * ofR (√‖annulusQ0Coeff (koranyiHorizCurve x α s)‖ *
        ‖deriv (CRHeisenberg.zCoord ∘ koranyiHorizCurve x α) s‖) by
    rw [div_eq_mul_inv, mul_comm (ofR _), mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr koranyiHorizLengthConst_pos).ne'),
    ← heisenbergQLength_def, heisenbergQLength_koranyiHorizCurve x hα,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr koranyiHorizLengthConst_pos).ne'
      ENNReal.ofReal_ne_top]

private lemma horiz_rho0_energy {r : ℝ} (hr : 1 < r) :
    (∫⁻ p in koranyiAnnulus r, (ofR √‖annulusQ0Coeff p‖ / ofR koranyiHorizLengthConst) ^
        (4 : ℝ) ∂HomogeneousGroup.haarMeasure H1) =
      ofR (4 * π * rlog r / koranyiHorizLengthConst ^ 3) := by
  simp_rw [fun p : H1 ↦ show (ofR √‖annulusQ0Coeff p‖ / ofR koranyiHorizLengthConst) ^ (4 : ℝ) =
      ofR (‖annulusQ0Coeff p‖ ^ 2) * (ofR (koranyiHorizLengthConst ^ 4))⁻¹ by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ennreal_rpow_four, ennreal_rpow_four,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow koranyiHorizLengthConst_pos.le,
      show √‖annulusQ0Coeff p‖ ^ 4 = (√‖annulusQ0Coeff p‖ ^ 2) ^ 2 by ring,
      Real.sq_sqrt (norm_nonneg _), div_eq_mul_inv]]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (pow_pos koranyiHorizLengthConst_pos 4)).ne'),
    ← heisenbergQVolume_def, heisenbergQVolume_annulusQ0Coeff_koranyiAnnulus hr,
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (pow_pos koranyiHorizLengthConst_pos 4)]
  congr 1; field_simp [koranyiHorizLengthConst_pos.ne']

/-- **Horizontal spherical-arc foliation `4`-modulus on `puncturedKoranyiAnnulus r`**
(, full unslit family `Γ`). -/
theorem heisenbergModulus4_koranyiHoriz_puncturedKoranyiAnnulus {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (puncturedKoranyiAnnulus r) (Ioo 0 π)
        ((fun (p : ℝ × ℂ) ↦ koranyiHorizCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 (2 * Real.log r) ∧ ‖p.2‖ = 1}) =
      ENNReal.ofReal (4 * π * Real.log r / koranyiHorizLengthConst ^ 3) := by
  refine modulus4_sandwich (koranyiHorizSlitDiffeomorph_target_subset r hr)
    (by rintro _ ⟨⟨x, θ⟩, ⟨hx, _⟩, rfl⟩
        exact ⟨(x, cexp ((θ : ℂ) * I)), ⟨hx, Complex.norm_exp_ofReal_mul_I θ⟩, rfl⟩)
    (heisenbergModulus4_koranyiHorizSlit hr).ge
    (horiz_rho0_mem_adm (puncturedKoranyiAnnulus r) r) ?_
  rw [haarMeasure_restrict_puncturedKoranyiAnnulus r]; exact horiz_rho0_energy hr

/-- **Horizontal spherical-arc foliation `4`-modulus on `koranyiAnnulus r`**
(, full unslit family `Γ`). -/
theorem heisenbergModulus4_koranyiHoriz {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (koranyiAnnulus r) (Ioo 0 π)
        ((fun (p : ℝ × ℂ) ↦ koranyiHorizCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 (2 * Real.log r) ∧ ‖p.2‖ = 1}) =
      ENNReal.ofReal (4 * π * Real.log r / koranyiHorizLengthConst ^ 3) :=
  modulus4_sandwich (puncturedKoranyiAnnulus_subset_koranyiAnnulus r) Subset.rfl
    (heisenbergModulus4_koranyiHoriz_puncturedKoranyiAnnulus hr).ge
    (horiz_rho0_mem_adm (koranyiAnnulus r) r) (horiz_rho0_energy hr)

/-- **Non-vacuity witness for the Korányi annulus horizontal foliation** at `r = 2`. -/
theorem koranyiHoriz_foliation_nonvacuity :
    let Ω := koranyiAnnulus 2
    let Ω₀ := puncturedKoranyiAnnulus 2
    let Γ := (fun (p : ℝ × ℂ) ↦ koranyiHorizCurve p.1 p.2) ''
      {p : ℝ × ℂ | p.1 ∈ Ioo 0 (2 * Real.log 2) ∧ ‖p.2‖ = 1}
    let ρ₀ : CRHeisenberg 1 → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal √‖annulusQ0Coeff p‖ / ENNReal.ofReal koranyiHorizLengthConst
    IsOpen Ω ∧ IsOpen Ω₀ ∧ Ω₀.Nonempty ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ annulusQ0Coeff Ω₀ ∧
      (∀ p ∈ Ω₀, heisenbergB2 annulusQ0Coeff p = 0) ∧
      (∀ γ ∈ Γ, IsHeisenbergHorizontalTrajectoryOn annulusQ0Coeff (Ioo 0 π) γ) ∧
      0 < heisenbergModulus4 Ω (Ioo 0 π) Γ ∧
      heisenbergModulus4 Ω (Ioo 0 π) Γ =
        ENNReal.ofReal (4 * π * Real.log 2 / koranyiHorizLengthConst ^ 3) ∧
      IsExtremalHeisenbergDensity Ω (Ioo 0 π) Γ ρ₀ := by
  intro Ω Ω₀ Γ ρ₀; have h12 : (1 : ℝ) < 2 := one_lt_two
  have hne : Ω₀.Nonempty := ⟨mk1 (√2) 0, by
    rw [mem_puncturedKoranyiAnnulus_iff, mem_koranyiAnnulus_iff,
      CRHeisenberg.koranyiNorm_eq_zCoord, CRHeisenberg.zCoord_mk1, CRHeisenberg.vert_mk1,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), zero_pow two_ne_zero, add_zero,
      show √(2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num),
      Real.sqrt_sq (by norm_num)]
    exact ⟨⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]⟩,
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'⟩⟩
  have hmod := heisenbergModulus4_koranyiHoriz h12
  refine ⟨isOpen_koranyiAnnulus 2, isOpen_puncturedKoranyiAnnulus 2, hne,
    contMDiffOn_annulusQ0Coeff_puncturedKoranyiAnnulus 2,
    fun p hp ↦ heisenbergB2_annulusQ0Coeff hp.2,
    by rintro _ ⟨⟨x, α⟩, ⟨_, hα⟩, rfl⟩
       exact isHeisenbergHorizontalTrajectoryOn_koranyiHorizCurve x hα,
    by rw [hmod, ENNReal.ofReal_pos]
       exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.log_pos h12))
         (pow_pos koranyiHorizLengthConst_pos 3),
    hmod, ⟨horiz_rho0_mem_adm Ω 2, (horiz_rho0_energy h12).trans hmod.symm⟩⟩

/-! ### 4. Vertical Radial Foliation `Δ` on `A_r` -/

/-- Vertical radial Legendrian curve
`δ_{y, β}(s) = (√(e^s sin y) β e^{-i (s/2) cot y}, e^s cos y)` on `(0, 2 log r)`. -/
def koranyiVertCurve (y : ℝ) (β : ℂ) (s : ℝ) : CRHeisenberg 1 :=
  CRHeisenberg.mk1
    (√(Real.exp s * Real.sin y) * β *
      Complex.exp (-((s / 2 * Real.cot y : ℝ) : ℂ) * Complex.I))
    (Real.exp s * Real.cos y)

/-- Definitional unfolding of `koranyiVertCurve`. -/
theorem koranyiVertCurve_def (y : ℝ) (β : ℂ) (s : ℝ) :
    koranyiVertCurve y β s = CRHeisenberg.mk1
      (√(Real.exp s * Real.sin y) * β *
        Complex.exp (-((s / 2 * Real.cot y : ℝ) : ℂ) * Complex.I))
      (Real.exp s * Real.cos y) := rfl

/-- Complex coordinate of `koranyiVertCurve`. -/
@[simp, grind =] theorem zCoord_koranyiVertCurve (y : ℝ) (β : ℂ) (s : ℝ) :
    (koranyiVertCurve y β s).zCoord =
      √(Real.exp s * Real.sin y) * β *
        Complex.exp (-((s / 2 * Real.cot y : ℝ) : ℂ) * Complex.I) :=
  CRHeisenberg.zCoord_mk1 _ _

/-- Vertical coordinate of `koranyiVertCurve`. -/
@[simp, grind =] theorem vert_koranyiVertCurve (y : ℝ) (β : ℂ) (s : ℝ) :
    (koranyiVertCurve y β s).vert = Real.exp s * Real.cos y :=
  CRHeisenberg.vert_mk1 _ _

/-- Horizontal derivative `(zCoord ∘ koranyiVertCurve y β)'(s)` for `y ∈ Ioo 0 π`. -/
theorem deriv_zCoord_koranyiVertCurve {y : ℝ} (hy : y ∈ Ioo 0 π) (β : ℂ) (s : ℝ) :
    deriv (CRHeisenberg.zCoord ∘ koranyiVertCurve y β) s =
      ((Real.exp s / (2 * √(Real.exp s * Real.sin y)) : ℝ) : ℂ) * (-Complex.I) * β *
        Complex.exp (((y - s / 2 * Real.cot y : ℝ) : ℂ) * Complex.I) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hp : 0 < rexp s * rsin y := mul_pos (Real.exp_pos s) hsin
  have hzr : HasDerivAt (fun τ : ℝ ↦ (√(rexp τ * rsin y) : ℂ))
      (((rexp s * rsin y / (2 * √(rexp s * rsin y)) : ℝ) : ℂ)) s :=
    (((Real.hasDerivAt_exp s).mul_const (rsin y)).sqrt hp.ne').ofReal_comp
  have hexp : HasDerivAt (fun τ : ℝ ↦ cexp (-((τ / 2 * Real.cot y : ℝ) : ℂ) * I))
      ((-((Real.cot y / 2 : ℝ) : ℂ) * I) * cexp (-((s / 2 * Real.cot y : ℝ) : ℂ) * I)) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ / 2 * Real.cot y)) (-(Real.cot y / 2)) s :=
      ((((hasDerivAt_id s).div_const 2).mul_const (Real.cot y)).neg).congr_deriv (by ring)
    exact ((by simpa only [ofReal_neg] using h1.ofReal_comp.mul_const I :
      HasDerivAt (fun τ : ℝ ↦ -((τ / 2 * Real.cot y : ℝ) : ℂ) * I) _ s)).cexp.congr_deriv
      (mul_comm _ _)
  have heq : CRHeisenberg.zCoord ∘ koranyiVertCurve y β =
      (fun τ : ℝ ↦ (√(rexp τ * rsin y) : ℂ) * β) *
        fun τ : ℝ ↦ cexp (-((τ / 2 * Real.cot y : ℝ) : ℂ) * I) :=
    funext fun τ ↦ zCoord_koranyiVertCurve y β τ
  have hsplit : cexp (((y - s / 2 * Real.cot y : ℝ) : ℂ) * I) =
      cexp ((y : ℂ) * I) * cexp (-((s / 2 * Real.cot y : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_y : cexp ((y : ℂ) * I) = (rcos y : ℂ) + (rsin y : ℂ) * I := by
    rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [heq, ((hzr.mul_const β).mul hexp).deriv, hsplit, hexp_y, Real.cot_eq_cos_div_sin]
  set ce := cexp (-((s / 2 * (rcos y / rsin y) : ℝ) : ℂ) * I)
  have hsqrt_ne : (√(rexp s * rsin y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat]
  have hterm : (√(rexp s * rsin y) : ℂ) * β *
      (-((rcos y : ℂ) / (rsin y : ℂ) / 2) * I * ce) =
      -((rexp s : ℂ) * (rcos y : ℂ) / (2 * (√(rexp s * rsin y) : ℂ))) * β * I * ce := by
    have hsq : (√(rexp s * rsin y) : ℂ) =
        (rexp s : ℂ) * (rsin y : ℂ) / (√(rexp s * rsin y) : ℂ) :=
      eq_div_of_mul_eq hsqrt_ne (by rw [← sq, ← ofReal_pow, Real.sq_sqrt hp.le, ofReal_mul])
    have hsin_ne : (rsin y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin.ne'
    conv_lhs => rw [hsq]
    field_simp [hsin_ne, hsqrt_ne]
  rw [hterm]; ring_nf; simp only [Complex.I_sq]; ring

/-- `koranyiVertCurve y β` is analytic Legendrian on any set `I` whenever `y ∈ Ioo 0 π` and
`‖β‖ = 1`. -/
theorem isAnalyticLegendrianOn_koranyiVertCurve {y : ℝ} (hy : y ∈ Ioo 0 π) {β : ℂ}
    (hβ : ‖β‖ = 1) (I : Set ℝ) :
    CRHeisenberg.IsAnalyticLegendrianOn I (koranyiVertCurve y β) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have ht_eq : CRHeisenberg.vert ∘ koranyiVertCurve y β = fun τ ↦ rexp τ * rcos y :=
    funext fun τ ↦ vert_koranyiVertCurve y β τ
  refine ⟨?_, ?_, fun s _ ↦ ?_⟩
  · rw [show CRHeisenberg.zCoord ∘ koranyiVertCurve y β = fun τ ↦ (√(rexp τ * rsin y) : ℂ) * β *
        cexp (-((τ / 2 * Real.cot y : ℝ) : ℂ) * Complex.I) from
      funext fun τ ↦ zCoord_koranyiVertCurve y β τ]
    intro s _
    have hsqrt : ContDiffAt ℝ 1 (fun τ ↦ √(rexp τ * rsin y)) s :=
      ((Real.contDiff_exp.mul contDiff_const).of_le le_top).contDiffAt.sqrt
        (mul_pos (Real.exp_pos s) hsin).ne'
    have hexp : ContDiff ℝ 1
        (fun τ : ℝ ↦ cexp (-((τ / 2 * Real.cot y : ℝ) : ℂ) * Complex.I)) := by
      rw [show (fun τ : ℝ ↦ cexp (-((τ / 2 * Real.cot y : ℝ) : ℂ) * Complex.I)) =
          fun τ : ℝ ↦ cexp (Complex.ofRealCLM (-(τ / 2 * Real.cot y)) * Complex.I) from
        funext fun τ ↦ by simp]
      exact contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_id.div_const 2).mul contDiff_const).neg).mul contDiff_const)
    exact (((ofRealCLM.contDiff.of_le le_top).contDiffAt.comp s hsqrt).mul
      contDiffAt_const).mul hexp.contDiffAt |>.contDiffWithinAt
  · rw [ht_eq]; exact ((Real.contDiff_exp.mul contDiff_const).of_le le_top).contDiffOn
  · have hdt : deriv (CRHeisenberg.vert ∘ koranyiVertCurve y β) s = rexp s * rcos y := by
      rw [ht_eq]; exact ((Real.hasDerivAt_exp s).mul_const (rcos y)).deriv
    have h := star_polar_mul_polar (mul_pos (Real.exp_pos s) hsin) (q := rexp s)
      (a := -(s / 2 * Real.cot y)) (b := y - s / 2 * Real.cot y) (c := -Complex.I) hβ
    have hexp_y : cexp ((y : ℂ) * Complex.I) = (rcos y : ℂ) + (rsin y : ℂ) * Complex.I := by
      rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((-(s / 2 * Real.cot y) : ℝ) : ℂ) * Complex.I =
        -((s / 2 * Real.cot y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show y - s / 2 * Real.cot y - -(s / 2 * Real.cot y) = y by ring, hexp_y] at h
    rw [hdt, deriv_zCoord_koranyiVertCurve hy β s, zCoord_koranyiVertCurve, h]
    simp only [mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, mul_re]
    ring

/-- Explicit trajectory calculation `q_0(δ_{y, β}(s)) (z'(s))^2 = -(4 sin^{4/3} y)⁻¹`. -/
theorem annulusQ0Coeff_mul_deriv_sq_koranyiVertCurve {y : ℝ} (hy : y ∈ Ioo 0 π) {β : ℂ}
    (hβ : ‖β‖ = 1) (s : ℝ) :
    annulusQ0Coeff (koranyiVertCurve y β s) *
        (deriv (CRHeisenberg.zCoord ∘ koranyiVertCurve y β) s) ^ 2 =
      -(((4 * (Real.sin y) ^ (4 / 3 : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hp : 0 < rexp s * rsin y := mul_pos (Real.exp_pos s) hsin
  have hnz : ‖(koranyiVertCurve y β s).zCoord‖ = √(rexp s * rsin y) := by
    rw [zCoord_koranyiVertCurve, show -((s / 2 * Real.cot y : ℝ) : ℂ) * I =
      ((-(s / 2 * Real.cot y) : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_polar_curve _ hβ _
  have hR2 : (koranyiVertCurve y β s).vert ^ 2 + ‖(koranyiVertCurve y β s).zCoord‖ ^ 4 =
      rexp (2 * s) := by rw [vert_koranyiVertCurve, hnz]; exact (polar_ids hy).2.2.1
  have hpot : (koranyiVertCurve y β s).complexPotential = (rexp s : ℂ) * cexp ((y : ℂ) * I) := by
    rw [CRHeisenberg.complexPotential_def, vert_koranyiVertCurve, hnz, Real.sq_sqrt hp.le,
      exp_mul_I]; push_cast; ring
  have h83 : ‖(koranyiVertCurve y β s).zCoord‖ ^ (8 / 3 : ℝ) =
      rexp (4 / 3 * s) * rsin y ^ (4 / 3 : ℝ) := by
    rw [hnz, show (8 / 3 : ℝ) = 2 * (4 / 3) by norm_num]; exact rpow_sqrt_exp_mul_sin hsin
  have hnum_pow : (star ((√(rexp s * rsin y) : ℂ) * β *
        cexp (-((s / 2 * Real.cot y : ℝ) : ℂ) * I))) ^ 2 *
      (((rexp s / (2 * √(rexp s * rsin y)) : ℝ) : ℂ) * (-I) * β *
        cexp (((y - s / 2 * Real.cot y : ℝ) : ℂ) * I)) ^ 2 =
      -((rexp s ^ 2 / 4 : ℝ) : ℂ) * cexp ((y : ℂ) * I) ^ 2 := by
    have h := star_polar_mul_polar hp (q := rexp s) (a := -(s / 2 * Real.cot y))
      (b := y - s / 2 * Real.cot y) (c := -I) hβ
    rw [show ((-(s / 2 * Real.cot y) : ℝ) : ℂ) * I =
        -((s / 2 * Real.cot y : ℝ) : ℂ) * I by push_cast; ring,
      show y - s / 2 * Real.cot y - -(s / 2 * Real.cot y) = y by ring] at h
    rw [← mul_pow, h, mul_pow, mul_pow]
    simp only [neg_sq, Complex.I_sq, ofReal_div, ofReal_pow, ofReal_ofNat]; ring
  rw [annulusQ0Coeff_def, hR2, rexp_rpow, show (2 : ℝ) * (2 / 3) * s = 4 / 3 * s by ring,
    h83, hpot, deriv_zCoord_koranyiVertCurve hy β s, zCoord_koranyiVertCurve,
    div_mul_eq_mul_div, mul_right_comm _ (rexp (4 / 3 * s) : ℂ), hnum_pow]
  simp only [ofReal_inv, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
  field_simp [ofReal_ne_zero.mpr (Real.exp_pos (4 / 3 * s)).ne',
    ofReal_ne_zero.mpr (Real.exp_pos s).ne',
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hsin _).ne', Complex.exp_ne_zero ((y : ℂ) * I)]

/-- `koranyiVertCurve y β` is a vertical trajectory of `annulusQ0Coeff` on `I` whenever
`y ∈ Ioo 0 π` and `‖β‖ = 1`. -/
theorem isHeisenbergVerticalTrajectoryOn_koranyiVertCurve {y : ℝ} (hy : y ∈ Ioo 0 π)
    {β : ℂ} (hβ : ‖β‖ = 1) (I : Set ℝ) :
    IsHeisenbergVerticalTrajectoryOn annulusQ0Coeff I (koranyiVertCurve y β) := by
  refine ⟨isAnalyticLegendrianOn_koranyiVertCurve hy hβ I, fun s _ ↦ ?_⟩
  rw [annulusQ0Coeff_mul_deriv_sq_koranyiVertCurve hy hβ s, neg_im, ofReal_im, neg_zero, neg_re,
    ofReal_re, Left.neg_neg_iff]
  exact ⟨rfl, inv_pos.mpr (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) _))⟩

/-- Every vertical leaf `koranyiVertCurve y β` (`y ∈ Ioo 0 π`, `‖β‖ = 1`) on `Ioo 0 (2 log r)`
has exact `q_0`-length `ENNReal.ofReal (Real.log r / (Real.sin y) ^ (2 / 3 : ℝ))`. -/
theorem heisenbergQLength_koranyiVertCurve {r : ℝ} (hr : 1 < r) {y : ℝ} (hy : y ∈ Ioo 0 π)
    {β : ℂ} (hβ : ‖β‖ = 1) :
    heisenbergQLength annulusQ0Coeff (Ioo 0 (2 * Real.log r)) (koranyiVertCurve y β) =
      ENNReal.ofReal (Real.log r / (Real.sin y) ^ (2 / 3 : ℝ)) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hhor := isHeisenbergVerticalTrajectoryOn_iff_neg.mp
    (isHeisenbergVerticalTrajectoryOn_koranyiVertCurve hy hβ (Ioo 0 (2 * rlog r)))
  rw [heisenbergQLength_def]
  have hcongr : ∀ s ∈ Ioo 0 (2 * rlog r),
      ofR (√‖annulusQ0Coeff (koranyiVertCurve y β s)‖ *
          ‖deriv (CRHeisenberg.zCoord ∘ koranyiVertCurve y β) s‖) =
        ofR (2⁻¹ * (rsin y) ^ (-2 / 3 : ℝ)) := fun s hs ↦ by
    have hsq := hhor.sqrt_re_mul_deriv_zCoord_sq hs
    dsimp only [Pi.neg_apply] at hsq; rw [norm_neg] at hsq
    rw [← hsq, neg_mul, neg_re, annulusQ0Coeff_mul_deriv_sq_koranyiVertCurve hy hβ s, neg_re,
      ofReal_re, neg_neg, sqrt_inv_four_mul_rpow_four_thirds hsin]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo,
    sub_zero, mul_comm (ofR _), ← ENNReal.ofReal_mul (mul_nonneg two_pos.le (Real.log_pos hr).le)]
  congr 1; rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hsin.le]; ring

/-- Smooth (`C^2`) slit partial diffeomorphism parametrizing the vertical radial foliation
`koranyiVertCurve` on `puncturedKoranyiAnnulus r` (`1 < r`). -/
def koranyiVertSlitDiffeomorph (r : ℝ) (hr : 1 < r) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2 :=
  let φ : ℝ × ℝ → ℂ := fun uv ↦ -((uv.1 / 2 * Real.cot uv.2 : ℝ) : ℂ) * I
  let d := slitLeafDiffeomorph φ (fun ⟨u, v⟩ ⟨_, hv⟩ ↦
    (show φ = fun p : ℝ × ℝ ↦ Complex.ofRealCLM (-(p.1 / 2 * (rcos p.2 / rsin p.2))) * I from
      funext fun p ↦ by simp [φ, Real.cot_eq_cos_div_sin]) ▸
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (u, v)
      (((contDiff_fst.div_const 2).contDiffAt.mul
        ((Real.contDiff_cos.comp contDiff_snd).contDiffAt.div
          (Real.contDiff_sin.comp contDiff_snd).contDiffAt
          (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne')).neg)).mul
      contDiffAt_const).contDiffWithinAt)
    (fun uv ↦ by simp only [φ, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring)
    (zero_lt_one.trans hr).le
  { toFun := fun syθ ↦ koranyiVertCurve syθ.2.1 (cexp ((syθ.2.2 : ℂ) * I)) syθ.1
    invFun := d.invFun
    source := Ioo 0 (2 * rlog r) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π)
    target := d.target
    map_source' := fun _ h ↦ d.map_source h
    map_target' := fun _ hp ↦ d.map_target hp
    left_inv' := fun _ h ↦ d.left_inv h
    right_inv' := fun _ hp ↦ d.right_inv hp
    open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    open_target := d.open_target
    contMDiffOn_toFun := (d.contMDiffOn_toFun.of_le (by simp)).congr fun ⟨_, _, _⟩ _ ↦ rfl
    contMDiffOn_invFun := d.contMDiffOn_invFun.of_le (by simp) }

/-- Pointwise evaluation of `koranyiVertSlitDiffeomorph`. -/
@[simp, grind =] theorem koranyiVertSlitDiffeomorph_apply (r : ℝ) (hr : 1 < r)
    (s : ℝ) (p : ℝ × ℝ) :
    koranyiVertSlitDiffeomorph r hr (s, p) =
      koranyiVertCurve p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)) s := rfl

/-- Source set of `koranyiVertSlitDiffeomorph`. -/
@[simp, grind =] theorem koranyiVertSlitDiffeomorph_source (r : ℝ) (hr : 1 < r) :
    (koranyiVertSlitDiffeomorph r hr).source =
      Ioo 0 (2 * Real.log r) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π) := rfl

private lemma koranyiVertSlitDiffeomorph_target_subset (r : ℝ) (hr : 1 < r) :
    (koranyiVertSlitDiffeomorph r hr).target ⊆ puncturedKoranyiAnnulus r :=
  fun _ hp ↦ hp.1

private lemma haar_restrict_koranyiVertSlit (r : ℝ) (hr : 1 < r) :
    Measure.restrict (HomogeneousGroup.haarMeasure (CRHeisenberg 1))
        (koranyiVertSlitDiffeomorph r hr).target =
      Measure.restrict (HomogeneousGroup.haarMeasure (CRHeisenberg 1)) (koranyiAnnulus r) := by
  let φ : ℝ × ℝ → ℂ := fun uv ↦ -((uv.1 / 2 * Real.cot uv.2 : ℝ) : ℂ) * I
  refine haar_restrict_slit_target hr φ (fun ⟨u, v⟩ ⟨_, hv⟩ ↦
    (show φ = fun p : ℝ × ℝ ↦ Complex.ofRealCLM (-(p.1 / 2 * (rcos p.2 / rsin p.2))) * I from
      funext fun p ↦ by simp [φ, Real.cot_eq_cos_div_sin]) ▸
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (u, v)
      (((contDiff_fst.div_const 2).contDiffAt.mul
        ((Real.contDiff_cos.comp contDiff_snd).contDiffAt.div
          (Real.contDiff_sin.comp contDiff_snd).contDiffAt
          (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne')).neg)).mul
      contDiffAt_const).contDiffWithinAt)
    (fun uv ↦ by simp only [φ, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring)

private lemma vertLength_of_curve (r s y : ℝ) (hy : y ∈ Ioo 0 π) (β : ℂ) (hβ : ‖β‖ = 1) :
    let p := koranyiVertCurve y β s
    (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * Real.log r / ‖p.zCoord‖ ^ (4 / 3 : ℝ) =
      Real.log r / (Real.sin y) ^ (2 / 3 : ℝ) := by
  intro p
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hnz : ‖p.zCoord‖ = √(rexp s * rsin y) := by
    dsimp only [p]
    rw [zCoord_koranyiVertCurve, show -((s / 2 * Real.cot y : ℝ) : ℂ) * I =
      ((-(s / 2 * Real.cot y) : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_polar_curve _ hβ _
  have hR2 : p.vert ^ 2 + ‖p.zCoord‖ ^ 4 = rexp (2 * s) := by
    dsimp only [p] at hnz ⊢; rw [vert_koranyiVertCurve, hnz]; exact (polar_ids hy).2.2.1
  have h43 : ‖p.zCoord‖ ^ (4 / 3 : ℝ) = rexp (2 / 3 * s) * rsin y ^ (2 / 3 : ℝ) := by
    rw [hnz, show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num]; exact rpow_sqrt_exp_mul_sin hsin
  rw [hR2, rexp_rpow, show (2 : ℝ) * (1 / 3) * s = 2 / 3 * s by ring, h43,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Exact leaf-length formula along `koranyiVertSlitDiffeomorph r hr`:
`l_Δ(z, t) = (t^2 + |z|^4)^{1/3} log(r) / |z|^{4/3}`. -/
theorem heisenbergLeafLength_koranyiVertSlit_eq {r : ℝ} (hr : 1 < r) {p : CRHeisenberg 1}
    (hp : p ∈ (koranyiVertSlitDiffeomorph r hr).target) :
    heisenbergLeafLength annulusQ0Coeff (Ioo 0 (2 * Real.log r))
        (koranyiVertSlitDiffeomorph r hr) p =
      ENNReal.ofReal
        ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * Real.log r /
          ‖p.zCoord‖ ^ (4 / 3 : ℝ)) := by
  let Φ := koranyiVertSlitDiffeomorph r hr; let q := Φ.symm p
  have hsymm : q ∈ Ioo 0 (2 * rlog r) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π) := by
    rw [← koranyiVertSlitDiffeomorph_source r hr]; exact Φ.map_target hp
  have hright : koranyiVertCurve q.2.1 (cexp ((q.2.2 : ℂ) * I)) q.1 = p := by
    have hr1 : Φ q = p := Φ.right_inv hp
    rwa [show q = (q.1, q.2) from rfl, koranyiVertSlitDiffeomorph_apply] at hr1
  have hβ := Complex.norm_exp_ofReal_mul_I q.2.2
  rw [heisenbergLeafLength_def, show (fun s ↦ Φ (s, q.2)) =
      koranyiVertCurve q.2.1 (cexp ((q.2.2 : ℂ) * I)) from rfl,
    heisenbergQLength_koranyiVertCurve hr hsymm.2.1 hβ, ← hright,
    vertLength_of_curve r q.1 q.2.1 hsymm.2.1 _ hβ]

/-- Exact integral `∫_{A_r} |z|^4 / (t^2 + |z|^4)^2 dμ_H = π^2 log r` (`main.tex:541–543`). -/
theorem lintegral_koranyiAnnulus_zCoord_pow_four_div_sq {r : ℝ} (hr : 1 < r) :
    (∫⁻ p in koranyiAnnulus r,
        ENNReal.ofReal (‖p.zCoord‖ ^ 4 / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ 2)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      ENNReal.ofReal (π ^ 2 * Real.log r) := by
  rw [← haarMeasure_restrict_puncturedKoranyiAnnulus r]
  let G : ℝ → ℝ → ℝ≥0∞ := fun t rz ↦ ofR (rz ^ 4 / (t ^ 2 + rz ^ 4) ^ 2)
  have hG : Measurable (Function.uncurry G) := ((measurable_snd.pow_const 4).div
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 4)).pow_const 2)).ennreal_ofReal
  change (∫⁻ p in puncturedKoranyiAnnulus r,
    G p.vert ‖p.zCoord‖ ∂HomogeneousGroup.haarMeasure H1) = _
  rw [lintegral_puncturedKoranyiAnnulus_radial hr hG]
  have hinner : ∀ u ∈ Ioo 0 (2 * rlog r), (∫⁻ v in Ioo 0 π,
      ofR (2⁻¹ * rexp (2 * u)) * G (rexp u * rcos v) (√(rexp u * rsin v))) =
      ofR (π / 4) := fun u _ ↦ by
    have hcv : ∀ v ∈ Ioo 0 π, ofR (2⁻¹ * rexp (2 * u)) *
        G (rexp u * rcos v) (√(rexp u * rsin v)) = ofR (2⁻¹ * (rsin v) ^ 2) := fun v hv ↦ by
      obtain ⟨_, hzsq, hR2, _, _, _⟩ := polar_ids hv
      dsimp only [G]; rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
      congr 1
      have h4 : √(rexp u * rsin v) ^ 4 = rexp (2 * u) * rsin v ^ 2 := by
        rw [show √(rexp u * rsin v) ^ 4 = (√(rexp u * rsin v) ^ 2) ^ 2 by ring, hzsq, mul_pow,
          ← Real.exp_nat_mul]; norm_num
      rw [hR2, h4]; field_simp [(Real.exp_pos (2 * u)).ne']
    have hint : IntegrableOn (fun v : ℝ ↦ 2⁻¹ * (rsin v) ^ 2) (Ioo 0 π) :=
      ((Real.continuous_sin.pow 2).const_mul 2⁻¹).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [setLIntegral_congr_fun measurableSet_Ioo hcv, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ by positivity),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const_mul, integral_sin_sq]
    congr 1; simp [Real.sin_pi, Real.sin_zero]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul (div_pos Real.pi_pos (by norm_num)).le,
    ← ENNReal.ofReal_mul (mul_pos zero_lt_two Real.pi_pos).le]; congr 1; ring

private lemma vert_leafLength_pow4 {r : ℝ} (hr : 1 < r) {p : H1} (hp : p.zCoord ≠ 0) :
    ofR (‖annulusQ0Coeff p‖ ^ 2) /
      ofR ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r / ‖p.zCoord‖ ^ (4 / 3 : ℝ)) ^
        (4 : ℝ) =
      ofR ((rlog r ^ 4)⁻¹) * ofR (‖p.zCoord‖ ^ 4 / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ 2) := by
  have hz_pos : 0 < ‖p.zCoord‖ := norm_pos_iff.mpr hp
  have hR_pos : 0 < p.vert ^ 2 + ‖p.zCoord‖ ^ 4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz_pos 4)
  have hlog : 0 < rlog r := Real.log_pos hr
  have hden_pos :
      0 < (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r / ‖p.zCoord‖ ^ (4 / 3 : ℝ) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hR_pos _) hlog) (Real.rpow_pos_of_pos hz_pos _)
  have hreal : ‖annulusQ0Coeff p‖ ^ 2 /
      ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r / ‖p.zCoord‖ ^ (4 / 3 : ℝ)) ^ 4 =
      (rlog r ^ 4)⁻¹ * (‖p.zCoord‖ ^ 4 / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ 2) := by
    rw [norm_annulusQ0Coeff_sq hp, div_pow, mul_pow,
      ← Real.rpow_natCast ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ)) 4,
      ← Real.rpow_natCast (‖p.zCoord‖ ^ (4 / 3 : ℝ)) 4,
      ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hz_pos.le,
      show (1 / 3 : ℝ) * (4 : ℕ) = 4 / 3 by norm_num,
      show (4 / 3 : ℝ) * (4 : ℕ) = 16 / 3 by norm_num]
    rw [div_div_eq_mul_div, div_eq_mul_inv, mul_inv,
      show ‖p.zCoord‖ ^ (-4 / 3 : ℝ) * (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (-2 / 3 : ℝ) *
          ‖p.zCoord‖ ^ (16 / 3 : ℝ) *
          (((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (4 / 3 : ℝ))⁻¹ * (rlog r ^ 4)⁻¹) =
        (rlog r ^ 4)⁻¹ * (‖p.zCoord‖ ^ (-4 / 3 : ℝ) * ‖p.zCoord‖ ^ (16 / 3 : ℝ)) *
          ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (-2 / 3 : ℝ) /
            (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (4 / 3 : ℝ)) by rw [div_eq_mul_inv]; ring,
      ← Real.rpow_add hz_pos, show (-4 / 3 : ℝ) + 16 / 3 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_sub hR_pos, show (-2 / 3 : ℝ) - 4 / 3 = -2 by norm_num, Real.rpow_neg hR_pos.le,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
  rw [ennreal_rpow_four, ← ENNReal.ofReal_pow hden_pos.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hden_pos 4), hreal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hlog.le 4))]

private lemma vert_rho1_mem_adm (Ω : Set H1) {r : ℝ} (hr : 1 < r) :
    (fun p : H1 ↦ ofR √‖annulusQ0Coeff p‖ /
      ofR ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r / ‖p.zCoord‖ ^ (4 / 3 : ℝ))) ∈
      heisenbergAdmissibleDensities Ω (Ioo 0 (2 * rlog r))
        ((fun (p : ℝ × ℂ) ↦ koranyiVertCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 π ∧ ‖p.2‖ = 1}) := by
  have hlΔ : Measurable (fun p : H1 ↦
      ofR ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r / ‖p.zCoord‖ ^ (4 / 3 : ℝ))) :=
    (((((continuous_vert.measurable.pow_const 2).add
      (continuous_zCoord.norm.measurable.pow_const 4)).pow_const _).mul measurable_const).div
      (continuous_zCoord.norm.measurable.pow_const _)).ennreal_ofReal
  rw [mem_heisenbergAdmissibleDensities_iff]
  refine ⟨((measurable_annulusQ0Coeff.norm.sqrt.ennreal_ofReal).div hlΔ).comp
    measurable_subtype_coe, ?_⟩
  rintro _ ⟨⟨y, β⟩, ⟨hy, hβ⟩, rfl⟩
  have hc_pos : 0 < rlog r / (rsin y) ^ (2 / 3 : ℝ) :=
    div_pos (Real.log_pos hr) (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) _)
  rw [heisenbergLineIntegral_def]
  simp_rw [fun s : ℝ ↦ show (ofR √‖annulusQ0Coeff (koranyiVertCurve y β s)‖ /
      ofR (((koranyiVertCurve y β s).vert ^ 2 + ‖(koranyiVertCurve y β s).zCoord‖ ^ 4) ^
        (1 / 3 : ℝ) * rlog r / ‖(koranyiVertCurve y β s).zCoord‖ ^ (4 / 3 : ℝ))) *
      ofR ‖deriv (CRHeisenberg.zCoord ∘ koranyiVertCurve y β) s‖ =
      (ofR (rlog r / (rsin y) ^ (2 / 3 : ℝ)))⁻¹ *
        ofR (√‖annulusQ0Coeff (koranyiVertCurve y β s)‖ *
          ‖deriv (CRHeisenberg.zCoord ∘ koranyiVertCurve y β) s‖) by
    rw [vertLength_of_curve r s y hy β hβ, div_eq_mul_inv, mul_comm (ofR _), mul_assoc,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne'),
    ← heisenbergQLength_def, heisenbergQLength_koranyiVertCurve hr hy hβ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top]

private lemma vert_rho1_energy {r : ℝ} (hr : 1 < r) :
    (∫⁻ p in koranyiAnnulus r, (ofR √‖annulusQ0Coeff p‖ /
        ofR ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r /
          ‖p.zCoord‖ ^ (4 / 3 : ℝ))) ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure H1) =
      ofR (π ^ 2 / rlog r ^ 3) := by
  rw [← haarMeasure_restrict_puncturedKoranyiAnnulus r]
  have hlog : 0 < rlog r := Real.log_pos hr
  have hpow : ∀ p ∈ puncturedKoranyiAnnulus r, (ofR √‖annulusQ0Coeff p‖ /
      ofR ((p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ (1 / 3 : ℝ) * rlog r /
        ‖p.zCoord‖ ^ (4 / 3 : ℝ))) ^ (4 : ℝ) =
      ofR ((rlog r ^ 4)⁻¹) * ofR (‖p.zCoord‖ ^ 4 / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ 2) := by
    intro p hp; rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
      show (ofR √‖annulusQ0Coeff p‖) ^ (4 : ℝ) = ofR (‖annulusQ0Coeff p‖ ^ 2) by
        rw [ennreal_rpow_four, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          show √‖annulusQ0Coeff p‖ ^ 4 = (√‖annulusQ0Coeff p‖ ^ 2) ^ 2 by ring,
          Real.sq_sqrt (norm_nonneg _)]]
    exact vert_leafLength_pow4 hr hp.2
  rw [setLIntegral_congr_fun (isOpen_puncturedKoranyiAnnulus r).measurableSet hpow,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, haarMeasure_restrict_puncturedKoranyiAnnulus,
    lintegral_koranyiAnnulus_zCoord_pow_four_div_sq hr,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hlog.le 4))]
  congr 1; field_simp [hlog.ne']

/-- Exact `4`-modulus of the slit vertical radial foliation on `A_r`. -/
theorem heisenbergModulus4_koranyiVertSlit {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (koranyiVertSlitDiffeomorph r hr).target (Ioo 0 (2 * Real.log r))
        ((fun (p : ℝ × ℝ) (s : ℝ) ↦ koranyiVertSlitDiffeomorph r hr (s, p)) ''
          (Ioo 0 π ×ˢ Ioo (-π) π)) =
      ENNReal.ofReal (π ^ 2 / Real.log r ^ 3) := by
  let Φ := koranyiVertSlitDiffeomorph r hr
  have hlog : 0 < rlog r := Real.log_pos hr
  have hmod := heisenbergModulus4_vertical_foliation_eq isOpen_Ioo ordConnected_Ioo
    ⟨rlog r, hlog, by linarith⟩ (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl
    ((contMDiffOn_annulusQ0Coeff_puncturedKoranyiAnnulus r).mono
      (koranyiVertSlitDiffeomorph_target_subset r hr) |>.of_le (by simp))
    (fun p hp ↦ heisenbergB2_annulusQ0Coeff (koranyiVertSlitDiffeomorph_target_subset r hr hp).2)
    (fun ⟨y, θ⟩ ⟨hy, _⟩ ↦ isHeisenbergVerticalTrajectoryOn_koranyiVertCurve hy
      (Complex.norm_exp_ofReal_mul_I θ) (Ioo 0 (2 * rlog r)))
  have hcongr : ∀ p ∈ Φ.target,
      ofR (‖annulusQ0Coeff p‖ ^ 2) /
          heisenbergLeafLength annulusQ0Coeff (Ioo 0 (2 * rlog r)) Φ p ^ (4 : ℝ) =
        ofR ((rlog r ^ 4)⁻¹) * ofR (‖p.zCoord‖ ^ 4 / (p.vert ^ 2 + ‖p.zCoord‖ ^ 4) ^ 2) :=
    fun p hp ↦ by
      rw [heisenbergLeafLength_koranyiVertSlit_eq hr hp]
      exact vert_leafLength_pow4 hr (koranyiVertSlitDiffeomorph_target_subset r hr hp).2
  rw [hmod, setLIntegral_congr_fun Φ.open_target.measurableSet hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, haar_restrict_koranyiVertSlit r hr,
    lintegral_koranyiAnnulus_zCoord_pow_four_div_sq hr,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hlog.le 4))]
  congr 1; field_simp [hlog.ne']

/-- **Vertical radial foliation `4`-modulus on `puncturedKoranyiAnnulus r`**
(, full unslit family `Δ`). -/
theorem heisenbergModulus4_koranyiVert_puncturedKoranyiAnnulus {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (puncturedKoranyiAnnulus r) (Ioo 0 (2 * Real.log r))
        ((fun (p : ℝ × ℂ) ↦ koranyiVertCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 π ∧ ‖p.2‖ = 1}) =
      ENNReal.ofReal (π ^ 2 / Real.log r ^ 3) := by
  refine modulus4_sandwich (koranyiVertSlitDiffeomorph_target_subset r hr)
    (by rintro _ ⟨⟨y, θ⟩, ⟨hy, _⟩, rfl⟩
        exact ⟨(y, cexp ((θ : ℂ) * I)), ⟨hy, Complex.norm_exp_ofReal_mul_I θ⟩, rfl⟩)
    (heisenbergModulus4_koranyiVertSlit hr).ge
    (vert_rho1_mem_adm (puncturedKoranyiAnnulus r) hr) ?_
  rw [haarMeasure_restrict_puncturedKoranyiAnnulus r]; exact vert_rho1_energy hr

/-- **Vertical radial foliation `4`-modulus on `koranyiAnnulus r`**
(, full unslit family `Δ`). -/
theorem heisenbergModulus4_koranyiVert {r : ℝ} (hr : 1 < r) :
    heisenbergModulus4 (koranyiAnnulus r) (Ioo 0 (2 * Real.log r))
        ((fun (p : ℝ × ℂ) ↦ koranyiVertCurve p.1 p.2) ''
          {p : ℝ × ℂ | p.1 ∈ Ioo 0 π ∧ ‖p.2‖ = 1}) =
      ENNReal.ofReal (π ^ 2 / Real.log r ^ 3) :=
  modulus4_sandwich (puncturedKoranyiAnnulus_subset_koranyiAnnulus r) Subset.rfl
    (heisenbergModulus4_koranyiVert_puncturedKoranyiAnnulus hr).ge
    (vert_rho1_mem_adm (koranyiAnnulus r) hr) (vert_rho1_energy hr)

/-! ### 5. Real-Carrier Counterexample Disproving Printed  -/

/-- Scaled Heisenberg Darboux box Legendrian foliation diffeomorphism
`Φ(s, (p₁, p₂)) = mk1 (2 s + i p₁) (p₂ + 4 p₁ s)` on `(0, 1) × (0, 1) × (0, 1)`. -/
def scaledHeisenbergBoxDiffeomorph :
    PartialDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (ℝ × (ℝ × ℝ)) (CRHeisenberg 1) 2 where
  toFun sp :=
    CRHeisenberg.mk1 ((2 * sp.1 : ℂ) + Complex.I * (sp.2.1 : ℂ)) (sp.2.2 + 4 * sp.2.1 * sp.1)
  invFun x :=
    (x.zCoord.re / 2, (x.zCoord.im, x.vert - 2 * x.zCoord.re * x.zCoord.im))
  source := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)
  target := {x : CRHeisenberg 1 |
    x.zCoord.re / 2 ∈ Ioo 0 1 ∧ x.zCoord.im ∈ Ioo 0 1 ∧
      x.vert - 2 * x.zCoord.re * x.zCoord.im ∈ Ioo 0 1}
  map_source' := by
    rintro ⟨s, p₁, p₂⟩ ⟨hs, hp₁, hp₂⟩
    have hre : ((2 * s : ℂ) + Complex.I * (p₁ : ℂ)).re = 2 * s := by simp
    have him : ((2 * s : ℂ) + Complex.I * (p₁ : ℂ)).im = p₁ := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [CRHeisenberg.zCoord_mk1, hre, show 2 * s / 2 = s by ring]; exact hs
    · rw [CRHeisenberg.zCoord_mk1, him]; exact hp₁
    · rw [CRHeisenberg.vert_mk1, CRHeisenberg.zCoord_mk1, hre, him,
        show p₂ + 4 * p₁ * s - 2 * (2 * s) * p₁ = p₂ by ring]; exact hp₂
  map_target' := fun _ hx ↦ hx
  left_inv' := by rintro ⟨s, p₁, p₂⟩ _; ext <;> simp; ring
  right_inv' := fun x _ ↦
    CRHeisenberg.ext1 (Complex.ext (by simp; ring) (by simp)) (by simp; ring)
  open_source := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  open_target := by
    let hz := (CRHeisenberg.contMDiff_zCoord (k := 1)).continuous
    let ht := (CRHeisenberg.contMDiff_vert_one (k := 1)).continuous
    exact (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage
      (((Complex.continuous_re.comp hz).div_const 2).prodMk
        ((Complex.continuous_im.comp hz).prodMk
          (ht.sub ((continuous_const.mul (Complex.continuous_re.comp hz)).mul
            (Complex.continuous_im.comp hz)))))
  contMDiffOn_toFun := by
    have hφ : ContDiff ℝ 2 (fun sp : Param3 ↦
        ((2 * sp.1 : ℂ) + Complex.I * (sp.2.1 : ℂ), sp.2.2 + 4 * sp.2.1 * sp.1)) :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_fst.comp contDiff_snd)))).prodMk
        ((contDiff_snd.comp contDiff_snd).add
          ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul contDiff_fst))
    exact ((CRHeisenberg.complexProdDiffeomorph 2).symm.contMDiff.comp hφ.contMDiff).contMDiffOn
  contMDiffOn_invFun := by
    have hre : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 2 (fun x : H1 ↦ x.zCoord.re) :=
      (Complex.reCLM.contDiff.of_le le_top).contMDiff.comp CRHeisenberg.contMDiff_zCoord
    have him : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 2 (fun x : H1 ↦ x.zCoord.im) :=
      (Complex.imCLM.contDiff.of_le le_top).contMDiff.comp CRHeisenberg.contMDiff_zCoord
    have hsub : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 2
        (fun x : H1 ↦ x.vert - 2 * x.zCoord.re * x.zCoord.im) :=
      ((contDiff_fst.sub ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul
        (contDiff_snd.comp contDiff_snd))).of_le le_top).contMDiff.comp
        (CRHeisenberg.contMDiff_vert_one.prodMk_space (hre.prodMk_space him))
    exact ((((contDiff_id.div_const 2).of_le le_top).contMDiff.comp hre).prodMk_space
      (him.prodMk_space hsub)).contMDiffOn

/-- Pointwise evaluation of `scaledHeisenbergBoxDiffeomorph`. -/
@[simp, grind =] theorem scaledHeisenbergBoxDiffeomorph_apply (s : ℝ) (p : ℝ × ℝ) :
    scaledHeisenbergBoxDiffeomorph (s, p) =
      CRHeisenberg.mk1 ((2 * s : ℂ) + Complex.I * (p.1 : ℂ)) (p.2 + 4 * p.1 * s) := rfl

/-- Source set of `scaledHeisenbergBoxDiffeomorph`. -/
@[simp, grind =] theorem scaledHeisenbergBoxDiffeomorph_source :
    scaledHeisenbergBoxDiffeomorph.source = Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1) := rfl

/-- Target set of `scaledHeisenbergBoxDiffeomorph`. -/
@[simp, grind =] theorem scaledHeisenbergBoxDiffeomorph_target :
    scaledHeisenbergBoxDiffeomorph.target = {x : CRHeisenberg 1 |
      x.zCoord.re / 2 ∈ Ioo 0 1 ∧ x.zCoord.im ∈ Ioo 0 1 ∧
        x.vert - 2 * x.zCoord.re * x.zCoord.im ∈ Ioo 0 1} := rfl

private lemma scaledHeisenbergBox_slice_data :
    let Φ := scaledHeisenbergBoxDiffeomorph
    let q : CRHeisenberg 1 → ℂ := fun _ ↦ 1
    (∀ p : ℝ × ℝ, ∀ s : ℝ, deriv (fun τ : ℝ ↦ (Φ (τ, p)).zCoord) s = 2) ∧
    (∀ p ∈ Ioo 0 1 ×ˢ Ioo 0 1, IsHeisenbergHorizontalTrajectoryOn q (Ioo 0 1)
      (fun s ↦ Φ (s, p))) ∧
    (∀ s ∈ Ioo 0 1, ∀ p ∈ Ioo 0 1 ×ˢ Ioo 0 1, heisenbergFoliationJacobian Φ (s, p) = 2) := by
  intro Φ q
  have fz : ∀ p : ℝ × ℝ, (fun τ : ℝ ↦ (Φ (τ, p)).zCoord) =
      fun τ : ℝ ↦ (2 : ℂ) * (τ : ℂ) + Complex.I * (p.1 : ℂ) := fun p ↦ funext fun _ ↦ by simp [Φ]
  have fv : ∀ p : ℝ × ℝ, (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) =
      fun τ ↦ p.2 + 4 * p.1 * τ := fun p ↦ funext fun _ ↦ by simp [Φ]
  have hdz : ∀ p : ℝ × ℝ, ∀ s : ℝ, deriv (fun τ : ℝ ↦ (Φ (τ, p)).zCoord) s = 2 := fun p s ↦ by
    rw [fz]; simpa using (((hasDerivAt_id s).ofReal_comp.const_mul (2 : ℂ)).add_const
      (Complex.I * (p.1 : ℂ))).deriv
  have hleg : ∀ p : ℝ × ℝ, ∀ s : ℝ, deriv (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) s =
      -2 * (star (Φ (s, p)).zCoord * deriv (fun τ ↦ (Φ (τ, p)).zCoord) s).im := fun p s ↦ by
    have hdt : deriv (CRHeisenberg.vert ∘ fun τ : ℝ ↦ Φ (τ, p)) s = 4 * p.1 := by
      rw [fv]; simpa only [mul_one] using
        (((hasDerivAt_id' s).const_mul (4 * p.1)).const_add p.2).deriv
    rw [hdt, hdz p s]; simp [Φ]; ring
  refine ⟨hdz, fun p _ ↦ ⟨⟨by
      rw [show (CRHeisenberg.zCoord ∘ fun τ : ℝ ↦ Φ (τ, p)) = _ from fz p]
      exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const).contDiffOn,
    by rw [fv p]; exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn,
    fun s _ ↦ hleg p s⟩,
    fun s _ ↦ by dsimp only [Function.comp_def]; rw [hdz p s]; dsimp only [q]; norm_num⟩,
    fun s hs p hp ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (CRHeisenberg.euclidCoords 1 ∘ Φ) (s, p) :=
    (((CRHeisenberg.contMDiff_euclidCoords 1 2).contMDiffAt.comp (s, p)
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds ⟨hs, hp⟩))).contDiffAt).differentiableAt
      two_ne_zero
  have hz1 : deriv (fun r ↦ (Φ (s, (r, p.2))).zCoord) p.1 = Complex.I := by
    rw [show (fun r : ℝ ↦ (Φ (s, (r, p.2))).zCoord) =
      fun r : ℝ ↦ (2 * s : ℂ) + Complex.I * (r : ℂ) from funext fun _ ↦ by simp [Φ]]
    simpa using (((hasDerivAt_id' p.1).ofReal_comp.const_mul Complex.I).const_add
      (2 * s : ℂ)).deriv
  have hz2 : deriv (fun r ↦ (Φ (s, (p.1, r))).zCoord) p.2 = 0 := by
    rw [show (fun r : ℝ ↦ (Φ (s, (p.1, r))).zCoord) =
      fun _ : ℝ ↦ (2 * s : ℂ) + Complex.I * (p.1 : ℂ) from funext fun _ ↦ by simp [Φ]]
    exact deriv_const _ _
  have ht2 : deriv (fun r ↦ (Φ (s, (p.1, r))).vert) p.2 = 1 := by
    rw [show (fun r : ℝ ↦ (Φ (s, (p.1, r))).vert) =
      fun r ↦ r + 4 * p.1 * s from funext fun _ ↦ by simp [Φ]]
    exact ((hasDerivAt_id' p.2).add_const (4 * p.1 * s)).deriv
  rw [heisenbergFoliationJacobian_eq_neg_im hdiff (hleg p s), hdz p s,
    heisenbergFoliationA_eq_sub, show heisenbergFoliationW2 Φ (s, p) = 1 by
      change deriv (fun r ↦ (Φ (s, (p.1, r))).vert) p.2 +
        2 * (star (Φ (s, p)).zCoord * deriv (fun r ↦ (Φ (s, (p.1, r))).zCoord) p.2).im = 1
      rw [ht2, hz2]; simp, hz1, hz2]; simp

/-- **Verification of `exists_heisenberg_volume_decomposition` and repaired `eqlem2.2`** on
`scaledHeisenbergBoxDiffeomorph`: `lam p = 1` uniquely for `p ∈ Ioo 0 1 ×ˢ Ioo 0 1`, and the
repaired identity in `heisenberg_volume_decomposition_iff_remark` holds as `16 = 16`. -/
theorem scaledHeisenbergBox_volume_decomposition_witness :
    let I : Set ℝ := Ioo 0 1
    let Λ : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
    let Φ := scaledHeisenbergBoxDiffeomorph
    let Ω := Φ.target
    let q : CRHeisenberg 1 → ℂ := fun _ ↦ 1
    IsOpen I ∧ OrdConnected I ∧ I.Nonempty ∧ IsOpen Λ ∧
      Φ.source = I ×ˢ Λ ∧ Φ.target = Ω ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) 1 q Ω ∧
      (∀ x ∈ Ω, heisenbergB2 q x = 0) ∧
      (∀ p ∈ Λ, IsHeisenbergHorizontalTrajectoryOn q I (fun s ↦ Φ (s, p))) ∧
      ∃! lamOn : Λ → ℝ,
        (∀ s ∈ I, ∀ p : Λ,
          ‖q (Φ (s, p.1))‖ ^ 2 * heisenbergFoliationJacobian Φ (s, p.1) =
            √‖q (Φ (s, p.1))‖ * ‖deriv (fun τ ↦ (Φ (τ, p.1)).zCoord) s‖ * lamOn p) ∧
        (∀ s ∈ I, ∀ p : Λ,
          (√((q (Φ (s, p.1)) * (deriv (fun τ ↦ (Φ (τ, p.1)).zCoord) s) ^ 2).re)) ^ 3 *
              heisenbergFoliationJacobian Φ (s, p.1) =
            lamOn p * ‖deriv (fun τ ↦ (Φ (τ, p.1)).zCoord) s‖ ^ 4) := by
  intro I Λ Φ Ω q
  obtain ⟨hdz, hΓ, hJ⟩ := scaledHeisenbergBox_slice_data
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨isOpen_Ioo, ordConnected_Ioo, ⟨1 / 2, by norm_num, by norm_num⟩,
    isOpen_Ioo.prod isOpen_Ioo, rfl, rfl, contMDiffOn_const,
    fun x _ ↦ congrFun (heisenbergB2_const 1) x, hΓ,
    ⟨fun _ ↦ 1, ⟨fun s hs p ↦ ?_, fun s hs p ↦ ?_⟩, fun lam' ⟨_, hrk⟩ ↦ ?_⟩⟩
  · rw [hJ s hs p.1 p.2, hdz p.1 s]; dsimp only [q]; norm_num
  · rw [hJ s hs p.1 p.2, hdz p.1 s]; dsimp only [q]; norm_num; rw [hsq4]; norm_num
  · ext p; have h := hrk (1 / 2) ⟨by norm_num, by norm_num⟩ p
    rw [hJ (1 / 2) ⟨by norm_num, by norm_num⟩ p.1 p.2, hdz p.1 (1 / 2)] at h
    dsimp only [q] at h; norm_num at h; rw [hsq4] at h; linarith

/-- **Compiling real-carrier counterexample disproving printed **
(`main.tex:386`): on the genuine `C^2` Legendrian foliation `Φ = scaledHeisenbergBoxDiffeomorph`
with `q = fun _ ↦ 1`, all hypotheses of `exists_heisenberg_volume_decomposition` hold, the
unique transverse density is `lam = 1`, the repaired identity
`heisenberg_volume_decomposition_iff_remark` holds (`16 = 16`), and the literal printed formula
omitting `^2` inside the square root fails at every `(s, p) ∈ I ×ˢ Λ` (`(√2)^3 * 2 ≠ 16`). -/
theorem printed_eqlem2_2_counterexample :
    let I : Set ℝ := Ioo 0 1
    let Λ : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
    let Φ := scaledHeisenbergBoxDiffeomorph
    let q : CRHeisenberg 1 → ℂ := fun _ ↦ 1
    ∃ lam : ℝ × ℝ → ℝ,
      ContinuousOn lam Λ ∧ (∀ p ∈ Λ, lam p ≠ 0) ∧
      (∀ s ∈ I, ∀ p ∈ Λ,
        ‖q (Φ (s, p))‖ ^ 2 * heisenbergFoliationJacobian Φ (s, p) =
          √‖q (Φ (s, p))‖ * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ * lam p) ∧
      (∀ s ∈ I, ∀ p ∈ Λ,
        (√((q (Φ (s, p)) * (deriv (fun τ ↦ (Φ (τ, p)).zCoord) s) ^ 2).re)) ^ 3 *
            heisenbergFoliationJacobian Φ (s, p) =
          lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4) ∧
      (∀ p ∈ Λ, lam p = 1) ∧
      (∀ s ∈ I, ∀ p ∈ Λ,
        (√((q (Φ (s, p)) * deriv (fun τ ↦ (Φ (τ, p)).zCoord) s).re)) ^ 3 *
            heisenbergFoliationJacobian Φ (s, p) ≠
          lam p * ‖deriv (fun τ ↦ (Φ (τ, p)).zCoord) s‖ ^ 4) := by
  intro I Λ Φ q
  obtain ⟨hdz, hΓ, hJ⟩ := scaledHeisenbergBox_slice_data
  have hsq4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨lam, hlam_cont, hlam_ne, hlam_vol, hlam_rk⟩ :=
    exists_heisenberg_volume_decomposition isOpen_Ioo ordConnected_Ioo
      ⟨1 / 2, by norm_num, by norm_num⟩ (isOpen_Ioo.prod isOpen_Ioo) Φ rfl rfl
      contMDiffOn_const (fun x _ ↦ congrFun (heisenbergB2_const 1) x) hΓ
  have hlam_one : ∀ p ∈ Λ, lam p = 1 := fun p hp ↦ by
    have h := hlam_rk (1 / 2) ⟨by norm_num, by norm_num⟩ p hp
    rw [hJ (1 / 2) ⟨by norm_num, by norm_num⟩ p hp, hdz p (1 / 2)] at h
    norm_num at h; rw [hsq4] at h; linarith
  refine ⟨lam, hlam_cont, hlam_ne, hlam_vol, hlam_rk, hlam_one, fun s hs p hp hbad ↦ ?_⟩
  rw [hlam_one p hp, hJ s hs p hp, hdz p s] at hbad; norm_num at hbad
  have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt2 : √(2 : ℝ) < 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  nlinarith [show (√(2 : ℝ)) ^ 3 = (√(2 : ℝ)) ^ 2 * √(2 : ℝ) by ring]

end Papers.arxiv_2012_02694
