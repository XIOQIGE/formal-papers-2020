module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Snowball, Sheehan Olver, "Sparse
   spectral methods for partial differential equations on spherical caps", arXiv:2012.11493,
   https://arxiv.org/abs/2012.11493. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2012_11493.UnivariateOP

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Spherical Cap Geometry and Surface-Measure Integration

This module defines the spherical cap domain $\Omega = \{(x, y, z) \in \mathbb{S}^2 \mid
\alpha < z < 1\}$ inside the canonical unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`,
connects it to `Metric.openSphericalCap`, defines the spherical $(\varphi, \theta)$ and cylindrical
$(z, \theta)$ parametrizations, and proves the surface-measure change-of-variables identities of
Proposition 1 (`\label{prop:construction}`) on
`(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`.

## Main declarations

* `Papers.«arxiv-2012.11493».sphericalCap` and
  `Papers.«arxiv-2012.11493».sphericalCap_eq_openSphericalCap_diff_northPole`: the spherical cap
  $\Omega$ and its identity with `Metric.openSphericalCap northPole α \ {northPoleSphere}`.
* `Papers.«arxiv-2012.11493».capParam`, `Papers.«arxiv-2012.11493».capParamZ`, and
  `Papers.«arxiv-2012.11493».exists_capParamZ_eq`: $(\varphi, \theta)$ and $(z, \theta)$
  parametrizations of $\mathbb{S}^2$.
* `Papers.«arxiv-2012.11493».integral_sphericalCap_eq_iterated_phi_theta`,
  `Papers.«arxiv-2012.11493».integral_sphericalCap_eq_iterated_z_theta`, and
  `Papers.«arxiv-2012.11493».integral_sphericalCap_mul_weight_eq`: exact surface-integral
  identities on $\Omega$.

## Source correspondence

`spherical-caps.tex` (`arXiv:2012.11493`):
* Section 1 (lines 38–67): `sphericalCap`, `capParam`, `capParamZ`.
* Proposition `\label{prop:construction}` (lines 120–126):
  `integral_sphericalCap_eq_iterated_phi_theta`, `integral_sphericalCap_eq_iterated_z_theta`,
  `integral_sphericalCap_mul_weight_eq`.

-/

@[expose] public section

open MeasureTheory Set PaperLib
open scoped Real InnerProductSpace

namespace Papers.arxiv_2012_11493

/-- The north pole $(0, 0, 1) \in \mathbb{R}^3$. -/
noncomputable def northPole : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem norm_northPole : ‖northPole‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [northPole, Fin.sum_univ_three]

/-- The north pole as an element of the unit sphere $\mathbb{S}^2$. -/
noncomputable def northPoleSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨northPole, by simp [norm_northPole]⟩

/-- The spherical cap $\Omega = \{(x, y, z) \in \mathbb{S}^2 \mid \alpha < z < 1\}$. -/
def sphericalCap (α : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {u | α < (u : EuclideanSpace ℝ (Fin 3)) 2 ∧ (u : EuclideanSpace ℝ (Fin 3)) 2 < 1}

theorem sphericalCap_def (α : ℝ) :
    sphericalCap α =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        α < (u : EuclideanSpace ℝ (Fin 3)) 2 ∧ (u : EuclideanSpace ℝ (Fin 3)) 2 < 1} := rfl

@[simp, grind =]
theorem mem_sphericalCap_iff (α : ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u ∈ sphericalCap α ↔
      α < (u : EuclideanSpace ℝ (Fin 3)) 2 ∧ (u : EuclideanSpace ℝ (Fin 3)) 2 < 1 := Iff.rfl

theorem isOpen_sphericalCap (α : ℝ) : IsOpen (sphericalCap α) := by
  have hc : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)) 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem measurableSet_sphericalCap (α : ℝ) : MeasurableSet (sphericalCap α) :=
  (isOpen_sphericalCap α).measurableSet

/-- Connection to the canonical `Metric.openSphericalCap` around the north pole: `sphericalCap α`
is `Metric.openSphericalCap northPole α` with the north-pole singleton removed. -/
theorem sphericalCap_eq_openSphericalCap_diff_northPole (α : ℝ) :
    sphericalCap α = Metric.openSphericalCap northPole α \ {northPoleSphere} := by
  ext u
  simp only [mem_sphericalCap_iff, Set.mem_sdiff, Metric.mem_openSphericalCap,
    Set.mem_singleton_iff]
  have hinner : ⟪(u : EuclideanSpace ℝ (Fin 3)), northPole⟫_ℝ =
      (u : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [northPole, dotProduct, Fin.sum_univ_three]
  rw [hinner]
  have hnorm : (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
  have hle : (u : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 := by nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun heq ↦ ?_⟩
    have : (u : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      rw [heq]; simp [northPoleSphere, northPole]
    linarith
  · rintro ⟨h1, hne⟩
    refine ⟨h1, lt_of_le_of_ne hle fun heq ↦ hne ?_⟩
    apply Subtype.ext
    ext i
    have hx0 : (u : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
    have hx1 : (u : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
    fin_cases i
    · simpa [northPoleSphere, northPole] using hx0
    · simpa [northPoleSphere, northPole] using hx1
    · simpa [northPoleSphere, northPole] using heq

/-- Spherical-coordinate parametrization $(\varphi, \theta) \mapsto
(\sin\varphi \cos\theta, \sin\varphi \sin\theta, \cos\varphi)$ of $\mathbb{S}^2$. -/
noncomputable def capParam (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ]

/-- Cylindrical-height parametrization $(z, \theta) \mapsto
(\rho(z) \cos\theta, \rho(z) \sin\theta, z)$ of $\mathbb{S}^2$. -/
noncomputable def capParamZ (z θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![rho z * Real.cos θ, rho z * Real.sin θ, z]

theorem capParam_def (φ θ : ℝ) :
    capParam φ θ =
      WithLp.toLp 2 ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] := rfl

theorem capParamZ_def (z θ : ℝ) :
    capParamZ z θ = WithLp.toLp 2 ![rho z * Real.cos θ, rho z * Real.sin θ, z] := rfl

@[simp, grind =]
theorem capParam_zero (φ θ : ℝ) : capParam φ θ 0 = Real.sin φ * Real.cos θ := rfl

@[simp, grind =]
theorem capParam_one (φ θ : ℝ) : capParam φ θ 1 = Real.sin φ * Real.sin θ := rfl

@[simp, grind =]
theorem capParam_two (φ θ : ℝ) : capParam φ θ 2 = Real.cos φ := rfl

@[simp, grind =]
theorem capParamZ_zero (z θ : ℝ) : capParamZ z θ 0 = rho z * Real.cos θ := rfl

@[simp, grind =]
theorem capParamZ_one (z θ : ℝ) : capParamZ z θ 1 = rho z * Real.sin θ := rfl

@[simp, grind =]
theorem capParamZ_two (z θ : ℝ) : capParamZ z θ 2 = z := rfl

theorem capParam_eq_sphereParam (φ θ : ℝ) :
    capParam φ θ = SphericalHarmonic.sphereParam θ (π / 2 - φ) := by
  rw [capParam_def, SphericalHarmonic.sphereParam_colatitude]

theorem capParamZ_cos {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) (θ : ℝ) :
    capParamZ (Real.cos φ) θ = capParam φ θ := by
  ext i
  fin_cases i <;> simp [capParamZ_def, capParam_def, rho_cos hφ0 hφπ]

theorem norm_capParam (φ θ : ℝ) : ‖capParam φ θ‖ = 1 := by
  rw [capParam_eq_sphereParam]
  exact mem_sphere_zero_iff_norm.mp
    (SphericalHarmonic.sphereParam_mem_sphere θ (π / 2 - φ))

theorem norm_capParamZ {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) (θ : ℝ) : ‖capParamZ z θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h1 : rho z ^ 2 * Real.cos θ ^ 2 + rho z ^ 2 * Real.sin θ ^ 2 + z ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    have hρ := rho_sq hz1 hz2
    nlinarith
  have hsum : ∑ i : Fin 3, ‖capParamZ z θ i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_three, capParamZ_zero, capParamZ_one, capParamZ_two,
      Real.norm_eq_abs, sq_abs]
    linarith [h1]
  rw [hsum, Real.sqrt_one]

theorem continuous_capParam : Continuous (fun p : ℝ × ℝ ↦ capParam p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ capParam p.1 p.2) =
      fun p : ℝ × ℝ ↦ SphericalHarmonic.sphereParam p.2 (π / 2 - p.1) := by
    ext p i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (capParam_eq_sphereParam p.1 p.2)
  rw [h]
  exact SphericalHarmonic.continuous_sphereParam.comp
    (continuous_snd.prodMk (continuous_const.sub continuous_fst))

theorem continuous_capParamZ : Continuous (fun p : ℝ × ℝ ↦ capParamZ p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_rho.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  · exact (continuous_rho.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  · exact continuous_fst

/-- Every point $u \in \mathbb{S}^2$ admits a parametrization `capParamZ (u 2) θ`. -/
theorem exists_capParamZ_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ θ : ℝ, capParamZ ((u : EuclideanSpace ℝ (Fin 3)) 2) θ = (u : EuclideanSpace ℝ (Fin 3)) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hsq : (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  set z := (u : EuclideanSpace ℝ (Fin 3)) 2
  set r := rho z
  have hz1 : -1 ≤ z := by nlinarith
  have hz2 : z ≤ 1 := by nlinarith
  have hr2 : r ^ 2 = (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
    have := rho_sq hz1 hz2
    linarith
  by_cases hr0 : r = 0
  · refine ⟨0, ?_⟩
    have hx0 : (u : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
    have hx1 : (u : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
    ext i
    fin_cases i
    · change r * Real.cos 0 = (u : EuclideanSpace ℝ (Fin 3)) 0; simp [hr0, hx0]
    · change r * Real.sin 0 = (u : EuclideanSpace ℝ (Fin 3)) 1; simp [hr0, hx1]
    · rfl
  · have hrpos : 0 < r := lt_of_le_of_ne (rho_nonneg z) (Ne.symm hr0)
    let c : ℂ := ⟨(u : EuclideanSpace ℝ (Fin 3)) 0 / r, (u : EuclideanSpace ℝ (Fin 3)) 1 / r⟩
    have hnormc : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsum : c.re * c.re + c.im * c.im = 1 := by
        dsimp [c]
        field_simp [hrpos.ne']
        nlinarith [hr2]
      rw [hsum, Real.sqrt_one]
    refine ⟨Complex.arg c, ?_⟩
    have hcos : Real.cos (Complex.arg c) = (u : EuclideanSpace ℝ (Fin 3)) 0 / r := by
      rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hnormc; norm_num at hnormc),
        hnormc, div_one]
    have hsin : Real.sin (Complex.arg c) = (u : EuclideanSpace ℝ (Fin 3)) 1 / r := by
      rw [Complex.sin_arg, hnormc, div_one]
    ext i
    fin_cases i
    · change r * Real.cos (Complex.arg c) = (u : EuclideanSpace ℝ (Fin 3)) 0
      rw [hcos]
      exact mul_div_cancel₀ _ hrpos.ne'
    · change r * Real.sin (Complex.arg c) = (u : EuclideanSpace ℝ (Fin 3)) 1
      rw [hsin]
      exact mul_div_cancel₀ _ hrpos.ne'
    · rfl

/-- Surface integral over the spherical cap $\Omega$ in spherical coordinates $(\varphi, \theta)$
(first identity of `\label{prop:construction}`). -/
theorem integral_sphericalCap_eq_iterated_phi_theta {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    ∫ u in sphericalCap α, f (u : EuclideanSpace ℝ (Fin 3))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ φ in (0 : ℝ)..(Real.arccos α),
        Real.sin φ * ∫ θ in (0 : ℝ)..(2 * π), f (capParam φ θ) := by
  let sCap : Set (EuclideanSpace ℝ (Fin 3)) := {x | α < x 2 ∧ x 2 < 1}
  let gE3 : EuclideanSpace ℝ (Fin 3) → ℝ := sCap.indicator f
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
    (sphericalCap α).indicator (fun u ↦ f (u : EuclideanSpace ℝ (Fin 3)))
  have hg_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g u = gE3 (u : EuclideanSpace ℝ (Fin 3)) := fun u ↦ by
    simp [g, gE3, sCap, sphericalCap, Set.indicator]
  have hg_int : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      gE3 (u : EuclideanSpace ℝ (Fin 3)))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    have h1 : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
      ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (measurableSet_sphericalCap α)
    exact h1.congr (ae_of_all _ hg_eq)
  rw [← integral_indicator (measurableSet_sphericalCap α)]
  change ∫ u, g u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = _
  simp_rw [hg_eq]
  rw [SphericalHarmonic.integral_toSphere_fin_three_real hg_int]
  have hazim (φ : ℝ) :
      ∫ θ in (-π)..π, gE3 (SphericalHarmonic.sphereParam θ φ) =
        ∫ θ in (0 : ℝ)..(2 * π), gE3 (SphericalHarmonic.sphereParam θ φ) := by
    have hper : Function.Periodic
        (fun θ ↦ gE3 (SphericalHarmonic.sphereParam θ φ)) (2 * π) := fun θ ↦ by
      have hs : SphericalHarmonic.sphereParam (θ + 2 * π) φ =
          SphericalHarmonic.sphereParam θ φ := by
        rw [show φ = π / 2 - (π / 2 - φ) by ring,
          SphericalHarmonic.sphereParam_colatitude,
          SphericalHarmonic.sphereParam_colatitude,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only
      rw [hs]
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [hazim]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
    (fun φ : ℝ ↦ Real.cos φ *
      ∫ θ in (0 : ℝ)..(2 * π), gE3 (SphericalHarmonic.sphereParam θ φ)) (π / 2)
  rw [sub_zero, show π / 2 - π = -π / 2 by ring] at hsub
  rw [← hsub]
  have hcos_eq : ∀ ψ : ℝ, Real.cos (π / 2 - ψ) *
      ∫ θ in (0 : ℝ)..(2 * π), gE3 (SphericalHarmonic.sphereParam θ (π / 2 - ψ)) =
      Real.sin ψ *
        ∫ θ in (0 : ℝ)..(2 * π), gE3 (SphericalHarmonic.sphereParam θ (π / 2 - ψ)) :=
    fun ψ ↦ by rw [Real.cos_pi_div_two_sub]
  simp_rw [hcos_eq]
  have harc0 : 0 ≤ Real.arccos α := Real.arccos_nonneg α
  have harcπ : Real.arccos α ≤ π := Real.arccos_le_pi α
  let H : ℝ → ℝ := fun ψ ↦ Real.sin ψ * ∫ θ in (0 : ℝ)..(2 * π), f (capParam ψ θ)
  have hmem_cap : ∀ ψ ∈ Ioo (0 : ℝ) (Real.arccos α), ∀ θ : ℝ,
      SphericalHarmonic.sphereParam θ (π / 2 - ψ) ∈ sCap := by
    intro ψ hψ θ
    rw [← capParam_eq_sphereParam, Set.mem_ofPred_eq, capParam_two]
    constructor
    · have hlt := Real.strictAntiOn_cos ⟨hψ.1.le, hψ.2.le.trans harcπ⟩ ⟨harc0, harcπ⟩ hψ.2
      rwa [Real.cos_arccos hα0 hα1.le] at hlt
    · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hψ.1.le, hψ.2.le.trans harcπ⟩ hψ.1
      rwa [Real.cos_zero] at hlt
  have hnotmem_cap : ∀ ψ ∈ Ioo (Real.arccos α) π, ∀ θ : ℝ,
      SphericalHarmonic.sphereParam θ (π / 2 - ψ) ∉ sCap := by
    intro ψ hψ θ hmem
    rw [← capParam_eq_sphereParam, Set.mem_ofPred_eq, capParam_two] at hmem
    have hlt := Real.strictAntiOn_cos ⟨harc0, harcπ⟩ ⟨harc0.trans hψ.1.le, hψ.2.le⟩ hψ.1
    rw [Real.cos_arccos hα0 hα1.le] at hlt
    linarith [hmem.1]
  have hae_eq :
      (fun ψ : ℝ ↦ Real.sin ψ *
        ∫ θ in (0 : ℝ)..(2 * π), gE3 (SphericalHarmonic.sphereParam θ (π / 2 - ψ)))
      =ᵐ[volume.restrict (Ioo 0 π)]
      (Ioo 0 (Real.arccos α)).indicator H := by
    have hne : ∀ᵐ ψ ∂(volume.restrict (Ioo (0 : ℝ) π)), ψ ≠ Real.arccos α := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hzero : volume ({Real.arccos α} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hzero] with ψ hψ _
      exact hψ
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with ψ hψ hneψ
    rcases lt_or_gt_of_ne hneψ with hlt | hgt
    · have hmem : ψ ∈ Ioo 0 (Real.arccos α) := ⟨hψ.1, hlt⟩
      rw [Set.indicator_of_mem hmem]
      dsimp [H, gE3]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Set.indicator_of_mem (hmem_cap ψ hmem θ), ← capParam_eq_sphereParam]
    · have hnot : ψ ∉ Ioo 0 (Real.arccos α) := fun h ↦ not_lt_of_gt hgt h.2
      rw [Set.indicator_of_notMem hnot]
      have hmem2 : ψ ∈ Ioo (Real.arccos α) π := ⟨hgt, hψ.2⟩
      have hzero : ∫ θ in (0 : ℝ)..(2 * π),
          gE3 (SphericalHarmonic.sphereParam θ (π / 2 - ψ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_]
        · simp
        · dsimp [gE3]
          exact Set.indicator_of_notMem (hnotmem_cap ψ hmem2 θ) _
      rw [hzero, mul_zero]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_ae measurableSet_Ioo (ae_restrict_iff' measurableSet_Ioo |>.mp hae_eq),
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl harcπ),
    setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le harc0]

/-- Surface integral over the spherical cap $\Omega$ in $(z, \theta)$ coordinates
(second identity of `\label{prop:construction}`). -/
theorem integral_sphericalCap_eq_iterated_z_theta {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    ∫ u in sphericalCap α, f (u : EuclideanSpace ℝ (Fin 3))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ z in α..1, ∫ θ in (0 : ℝ)..(2 * π), f (capParamZ z θ) := by
  rw [integral_sphericalCap_eq_iterated_phi_theta hα0 hα1 hf]
  have harc0 : 0 ≤ Real.arccos α := Real.arccos_nonneg α
  have harcπ : Real.arccos α ≤ π := Real.arccos_le_pi α
  let G : ℝ → ℝ := fun z ↦ ∫ θ in (0 : ℝ)..(2 * π), f (capParamZ z θ)
  have hG_cont : Continuous G := by
    have hunc : Continuous (Function.uncurry fun z θ : ℝ ↦ f (capParamZ z θ)) :=
      hf.comp continuous_capParamZ
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc 0 (2 * π)
  have hcongr : EqOn (fun φ ↦ Real.sin φ * ∫ θ in (0 : ℝ)..(2 * π), f (capParam φ θ))
      (fun φ ↦ -(G (Real.cos φ) * (-Real.sin φ))) (uIcc 0 (Real.arccos α)) := by
    intro φ hφ
    rw [Set.uIcc_of_le harc0] at hφ
    have hφπ : φ ≤ π := hφ.2.trans harcπ
    dsimp [G]
    have hinner : ∫ θ in (0 : ℝ)..(2 * π), f (capParam φ θ) =
        ∫ θ in (0 : ℝ)..(2 * π), f (capParamZ (Real.cos φ) θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [capParamZ_cos hφ.1 hφπ]
    rw [hinner]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.arccos α),
      HasDerivAt Real.cos (-Real.sin φ) φ := fun φ _ ↦ Real.hasDerivAt_cos φ
  have hderiv_cont : ContinuousOn (fun φ ↦ -Real.sin φ) (uIcc 0 (Real.arccos α)) :=
    Real.continuous_sin.neg.continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hderiv_cont hG_cont
  rw [Real.cos_zero, Real.cos_arccos hα0 hα1.le] at hsub
  dsimp only [Function.comp] at hsub
  rw [hsub, ← intervalIntegral.integral_symm]

/-- Weighted surface integral over $\Omega$ in $(z, \theta)$ coordinates when $w$ is continuous on
$[\alpha, 1]$. -/
theorem integral_sphericalCap_mul_weight_eq {α : ℝ} (hα0 : -1 ≤ α) (hα1 : α < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc α 1)) :
    ∫ u in sphericalCap α, f (u : EuclideanSpace ℝ (Fin 3)) * w ((u : EuclideanSpace ℝ (Fin 3)) 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫ z in α..1, (∫ θ in (0 : ℝ)..(2 * π), f (capParamZ z θ)) * w z := by
  let wExt : ℝ → ℝ := fun z ↦ w (Set.projIcc α 1 hα1.le z : ℝ)
  have hwExt_cont : Continuous wExt :=
    hw.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun z ↦ (Set.projIcc α 1 hα1.le z).2
  have hwExt_eq : ∀ z ∈ Icc α 1, wExt z = w z := fun z hz ↦ by
    simp [wExt, Set.projIcc_of_mem hα1.le hz]
  have hcongr_cap : Set.EqOn
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f (u : EuclideanSpace ℝ (Fin 3)) * w ((u : EuclideanSpace ℝ (Fin 3)) 2))
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f (u : EuclideanSpace ℝ (Fin 3)) * wExt ((u : EuclideanSpace ℝ (Fin 3)) 2))
      (sphericalCap α) := by
    intro u hu
    rw [mem_sphericalCap_iff] at hu
    dsimp only
    rw [hwExt_eq _ ⟨hu.1.le, hu.2.le⟩]
  rw [setIntegral_congr_fun (measurableSet_sphericalCap α) hcongr_cap]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x * wExt (x 2)) :=
    hf.mul (hwExt_cont.comp (EuclideanSpace.proj (2 : Fin 3)).continuous)
  rw [integral_sphericalCap_eq_iterated_z_theta hα0 hα1 hcont]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le hα1.le] at hz
  simp only [capParamZ_two, hwExt_eq z hz, intervalIntegral.integral_mul_const]

end Papers.arxiv_2012_11493
