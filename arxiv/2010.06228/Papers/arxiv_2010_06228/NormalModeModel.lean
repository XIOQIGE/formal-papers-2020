module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houwang Tu, Yongxian Wang, Qiang Lan, Wei
   Liu, Wenbin Xiao, Shuqing Ma, "A Chebyshev-Tau spectral method for normal modes of underwater
   sound propagation with a layered marine environment", arXiv:2010.06228 (v1),
   https://arxiv.org/abs/2010.06228, DOI: https://doi.org/10.1016/j.jsv.2020.115784. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Layered Marine Normal Mode Model and Cylindrical Helmholtz Separation

This module formalizes Section 2 of Tu et al. (`arXiv:2010.06228v1`), modeling range-independent
underwater acoustic normal modes in a two-layer marine environment consisting of a water column
$[0, h]$ and a bottom sediment layer $[h, H]$.

## Main declarations

* `Papers.arxiv_2010_06228.attenuationUnitFactor`: the attenuation unit conversion factor
  $\eta = (40 \pi \log_{10} e)^{-1}$ converting attenuation from $\mathrm{dB}/\lambda$ to
  $\mathrm{Np}/\lambda$, together with its closed form $\ln(10) / (40\pi)$ and positivity.
* `Papers.arxiv_2010_06228.complexWavenumber`: the complex medium wavenumber
  $k = (1 + i \eta \alpha)\omega / c$ with angular frequency $\omega = 2\pi f$.
* `Papers.arxiv_2010_06228.LayeredEnvironment`: two-layer marine waveguide parameters
  $(h, H, c_w, c_b, \rho_w, \rho_b, \alpha_w, \alpha_b)$ with piecewise depth profiles $c(z)$,
  $\rho(z)$, and $\alpha(z)$ on $[0, h]$ and $[h, H]$.
* `Papers.arxiv_2010_06228.BottomBoundaryCondition`: perfectly free ($\psi(H) = 0$) versus
  perfectly rigid ($\psi'(H) = 0$) lower boundary conditions at $z = H$.
* `Papers.arxiv_2010_06228.cylindricalHelmholtzOp`,
  `Papers.arxiv_2010_06228.radialBesselOp`,
  `Papers.arxiv_2010_06228.depthModalOp`: the 2D cylindrically symmetric Helmholtz operator,
  the zeroth-order radial Bessel operator, and the depth-separated Sturm--Liouville modal
  operator.
* `Papers.arxiv_2010_06228.separation_of_variables_helmholtz`: exact separation of variables
  for $p(r, z) = \psi(z) R(r)$ connecting the cylindrical Helmholtz equation to the radial Bessel
  equation and the depth modal equation for arbitrary complex horizontal wavenumbers
  $k_r \in \mathbb{C}$.
* `Papers.arxiv_2010_06228.hankelH1Zero_solves_radialBessel`: verification that the outgoing
  zeroth-order Hankel function $R(r) = H_0^{(1)}(k_r r)$ solves the radial Bessel equation in the
  lossless propagating regime ($k_r > 0$, $r > 0$).
* `Papers.arxiv_2010_06228.IsTwoLayerNormalMode`,
  `Papers.arxiv_2010_06228.modeNormalizationIntegral`,
  `Papers.arxiv_2010_06228.normalModePressureApprox`,
  `Papers.arxiv_2010_06228.transmissionLoss`: full two-layer normal mode boundary/interface
  problem, modal normalization, Hankel-series Green's function pressure synthesis (for real
  propagating wavenumbers $k_{r,m} \in \mathbb{R}$), and transmission loss
  $\mathrm{TL} = -20 \log_{10}(\lvert p \rvert / \lvert p_0 \rvert)$.

## Source correspondence

`main.tex` (`arXiv:2010.06228v1`, Section 2):
* Cylindrical Helmholtz equation (`Eq. (1)`): `cylindricalHelmholtzOp`.
* Separation of variables and depth modal equation (`Eq. (2)`, `Eq. (3)`):
  `radialBesselOp`, `depthModalOp`, `separation_of_variables_helmholtz`,
  `hankelH1Zero_solves_radialBessel`.
* Complex wavenumber and attenuation conversion (`Eq. (3)` prose):
  `attenuationUnitFactor`, `complexWavenumber`.
* Two-layer piecewise profiles (`Eq. (4)`): `LayeredEnvironment`,
  `LayeredEnvironment.soundSpeed`, `LayeredEnvironment.density`,
  `LayeredEnvironment.attenuation`.
* Boundary and interface conditions (`Eqs. (5)-(9)`):
  `BottomBoundaryCondition`, `IsTwoLayerNormalMode`.
* Modal normalization, fundamental solution, and transmission loss (`Eqs. (10)-(12)`):
  `modeNormalizationIntegral`, `normalModePressureApprox`, `transmissionLoss`.

## Formalization notes

* `hankelH1Zero_solves_radialBessel` (`Eq. (2)`) and `normalModePressureApprox` (`Eq. (11)`)
  specialize to real horizontal wavenumbers `kr : ℝ` (lossless propagating modes), matching the
  real-argument Hankel function `Complex.hankelH1Int` provided by
  `PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel`. By contrast,
  `separation_of_variables_helmholtz`, `radialBesselOp`, `depthModalOp`, and
  `IsTwoLayerNormalMode` hold for arbitrary complex wavenumbers `kr : ℂ` (including attenuated
  media).
-/

public section

namespace Papers.arxiv_2010_06228

/-! ### Section 1: Acoustic Medium Parameters and Two-Layer Waveguide -/

/-- Attenuation unit conversion factor $\eta = (40\pi \log_{10} e)^{-1}$ converting attenuation
from $\mathrm{dB}/\lambda$ to $\mathrm{Np}/\lambda$. -/
noncomputable def attenuationUnitFactor : ℝ :=
  (40 * Real.pi * Real.logb 10 (Real.exp 1))⁻¹

theorem attenuationUnitFactor_def :
    attenuationUnitFactor = (40 * Real.pi * Real.logb 10 (Real.exp 1))⁻¹ := by
  rfl

/-- Closed-form identity $\eta = \ln(10) / (40\pi)$. -/
theorem attenuationUnitFactor_eq_log_ten_div :
    attenuationUnitFactor = Real.log 10 / (40 * Real.pi) := by
  have hlog : Real.logb 10 (Real.exp 1) = (Real.log 10)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  rw [attenuationUnitFactor_def, hlog, mul_inv, inv_inv, div_eq_inv_mul]

/-- Positivity of the attenuation conversion factor $\eta > 0$. -/
theorem attenuationUnitFactor_pos : 0 < attenuationUnitFactor := by
  rw [attenuationUnitFactor_eq_log_ten_div]
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

/-- Complex acoustic wavenumber $k = (1 + i \eta \alpha) \omega / c$ with angular frequency
$\omega = 2\pi f$. -/
noncomputable def complexWavenumber (f c α : ℝ) : ℂ :=
  ((1 : ℂ) + Complex.I * ((attenuationUnitFactor * α : ℝ) : ℂ)) *
    ((2 * Real.pi * f / c : ℝ) : ℂ)

theorem complexWavenumber_def (f c α : ℝ) :
    complexWavenumber f c α =
      ((1 : ℂ) + Complex.I * ((attenuationUnitFactor * α : ℝ) : ℂ)) *
        ((2 * Real.pi * f / c : ℝ) : ℂ) := by
  rfl

/-- When attenuation $\alpha = 0$, the complex wavenumber reduces to the real wavenumber
$\omega / c = 2\pi f / c$. -/
theorem complexWavenumber_zero_attenuation (f c : ℝ) :
    complexWavenumber f c 0 = ((2 * Real.pi * f / c : ℝ) : ℂ) := by
  simp [complexWavenumber_def]

/-- Lower boundary condition type at the bottom depth $z = H$: perfectly free ($\psi(H) = 0$) or
perfectly rigid ($\psi'(H) = 0$). -/
inductive BottomBoundaryCondition : Type
  | free
  | rigid
  deriving DecidableEq, Repr

/-- A range-independent two-layer marine waveguide consisting of a water column $z \in [0, h]$
and a bottom sediment layer $z \in [h, H]$ with $0 < h < H$. -/
structure LayeredEnvironment where
  /-- Water column depth $h > 0$. -/
  h : ℝ
  /-- Total waveguide depth $H > h$. -/
  H : ℝ
  /-- Positivity of water column thickness. -/
  hh : 0 < h
  /-- Strict ordering $h < H$ ensuring positive sediment thickness $H - h > 0$. -/
  hH : h < H
  /-- Sound speed profile $c_w(z)$ in the water column $[0, h]$. -/
  cw : ℝ → ℝ
  /-- Sound speed profile $c_b(z)$ in the bottom sediment $[h, H]$. -/
  cb : ℝ → ℝ
  /-- Density profile $\rho_w(z)$ in the water column $[0, h]$. -/
  ρw : ℝ → ℝ
  /-- Density profile $\rho_b(z)$ in the bottom sediment $[h, H]$. -/
  ρb : ℝ → ℝ
  /-- Attenuation profile $\alpha_w(z)$ in the water column $[0, h]$. -/
  αw : ℝ → ℝ
  /-- Attenuation profile $\alpha_b(z)$ in the bottom sediment $[h, H]$. -/
  αb : ℝ → ℝ

namespace LayeredEnvironment

/-- Bottom sediment layer thickness $H - h > 0$. -/
def bottomThickness (env : LayeredEnvironment) : ℝ :=
  env.H - env.h

theorem bottomThickness_pos (env : LayeredEnvironment) : 0 < env.bottomThickness :=
  sub_pos.mpr env.hH

/-- Piecewise sound speed profile $c(z)$ taking $c_w(z)$ for $z \le h$ and $c_b(z)$ for
$z > h$. -/
noncomputable def soundSpeed (env : LayeredEnvironment) (z : ℝ) : ℝ :=
  if z ≤ env.h then env.cw z else env.cb z

/-- Piecewise density profile $\rho(z)$ taking $\rho_w(z)$ for $z \le h$ and $\rho_b(z)$ for
$z > h$. -/
noncomputable def density (env : LayeredEnvironment) (z : ℝ) : ℝ :=
  if z ≤ env.h then env.ρw z else env.ρb z

/-- Piecewise attenuation profile $\alpha(z)$ taking $\alpha_w(z)$ for $z \le h$ and $\alpha_b(z)$
for $z > h$. -/
noncomputable def attenuation (env : LayeredEnvironment) (z : ℝ) : ℝ :=
  if z ≤ env.h then env.αw z else env.αb z

/-- Complex wavenumber $k_w(z)$ in the water column at source frequency $f$. -/
noncomputable def waterWavenumber (env : LayeredEnvironment) (f z : ℝ) : ℂ :=
  complexWavenumber f (env.cw z) (env.αw z)

/-- Complex wavenumber $k_b(z)$ in the bottom sediment at source frequency $f$. -/
noncomputable def bottomWavenumber (env : LayeredEnvironment) (f z : ℝ) : ℂ :=
  complexWavenumber f (env.cb z) (env.αb z)

/-- Piecewise complex wavenumber $k(z)$ across the two-layer environment at source frequency $f$. -/
noncomputable def wavenumber (env : LayeredEnvironment) (f z : ℝ) : ℂ :=
  complexWavenumber f (env.soundSpeed z) (env.attenuation z)

theorem soundSpeed_of_le (env : LayeredEnvironment) {z : ℝ} (hz : z ≤ env.h) :
    env.soundSpeed z = env.cw z := by
  simp [soundSpeed, hz]

theorem soundSpeed_of_gt (env : LayeredEnvironment) {z : ℝ} (hz : env.h < z) :
    env.soundSpeed z = env.cb z := by
  simp [soundSpeed, not_le_of_gt hz]

theorem density_of_le (env : LayeredEnvironment) {z : ℝ} (hz : z ≤ env.h) :
    env.density z = env.ρw z := by
  simp [density, hz]

theorem density_of_gt (env : LayeredEnvironment) {z : ℝ} (hz : env.h < z) :
    env.density z = env.ρb z := by
  simp [density, not_le_of_gt hz]

theorem attenuation_of_le (env : LayeredEnvironment) {z : ℝ} (hz : z ≤ env.h) :
    env.attenuation z = env.αw z := by
  simp [attenuation, hz]

theorem attenuation_of_gt (env : LayeredEnvironment) {z : ℝ} (hz : env.h < z) :
    env.attenuation z = env.αb z := by
  simp [attenuation, not_le_of_gt hz]

end LayeredEnvironment

/-! ### Section 2: Cylindrical Helmholtz Separation and Hankel Radial Solution -/

/-- The 2D cylindrically symmetric Helmholtz differential operator
$\frac{1}{r}\partial_r(r \partial_r p) + \rho(z)\partial_z(\frac{1}{\rho(z)}\partial_z p)
+ k(z)^2 p(r, z)$. -/
noncomputable def cylindricalHelmholtzOp (ρ : ℝ → ℝ) (k : ℝ → ℂ) (p : ℝ → ℝ → ℂ)
    (r z : ℝ) : ℂ :=
  ((r : ℂ)⁻¹) * deriv (fun r' : ℝ ↦ (r' : ℂ) * deriv (fun r'' : ℝ ↦ p r'' z) r') r +
    ((ρ z : ℂ) * deriv (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv (fun z'' : ℝ ↦ p r z'') z') z) +
    k z ^ 2 * p r z

/-- The zeroth-order radial Bessel operator $\frac{1}{r}\frac{\mathrm{d}}{\mathrm{d}r}
(r R'(r)) + k_r^2 R(r)$. -/
noncomputable def radialBesselOp (kr : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ)⁻¹) * deriv (fun r' : ℝ ↦ (r' : ℂ) * deriv R r') r + kr ^ 2 * R r

/-- The depth-separated Sturm--Liouville modal operator
$\rho(z)\frac{\mathrm{d}}{\mathrm{d}z}(\frac{1}{\rho(z)}\frac{\mathrm{d}\psi}{\mathrm{d}z})
+ k(z)^2 \psi(z)$. -/
noncomputable def depthModalOp (ρ : ℝ → ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  (ρ z : ℂ) * deriv (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv ψ z') z + k z ^ 2 * ψ z

theorem depthModalOp_def (ρ : ℝ → ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    depthModalOp ρ k ψ z =
      (ρ z : ℂ) * deriv (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv ψ z') z + k z ^ 2 * ψ z := by
  rfl

/-- Separation of variables identity for the cylindrical Helmholtz equation (`Eqs. (1)-(3)`):
for $p(r, z) = \psi(z) R(r)$ with differentiable factors, the Helmholtz operator splits cleanly
into the radial Bessel residual and the depth-separated modal residual. -/
theorem separation_of_variables_helmholtz (ρ : ℝ → ℝ) (k : ℝ → ℂ) (kr : ℂ)
    (ψ R : ℝ → ℂ) (r z : ℝ) :
    cylindricalHelmholtzOp ρ k (fun r' z' ↦ ψ z' * R r') r z =
      ψ z * radialBesselOp kr R r + R r * (depthModalOp ρ k ψ z - kr ^ 2 * ψ z) := by
  have hr_eq :
      deriv (fun r' : ℝ ↦ (r' : ℂ) * deriv (fun r'' : ℝ ↦ ψ z * R r'') r') r =
        ψ z * deriv (fun r' : ℝ ↦ (r' : ℂ) * deriv R r') r := by
    have hfun :
        (fun r' : ℝ ↦ (r' : ℂ) * deriv (fun r'' : ℝ ↦ ψ z * R r'') r') =
          fun r' : ℝ ↦ ψ z * ((r' : ℂ) * deriv R r') := by
      ext r'
      rw [deriv_const_mul_field]
      ring
    rw [hfun, deriv_const_mul_field]
  have hz_eq :
      deriv (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv (fun z'' : ℝ ↦ ψ z'' * R r) z') z =
        R r * deriv (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv ψ z') z := by
    have hfun :
        (fun z' : ℝ ↦ ((ρ z' : ℂ)⁻¹) * deriv (fun z'' : ℝ ↦ ψ z'' * R r) z') =
          fun z' : ℝ ↦ R r * (((ρ z' : ℂ)⁻¹) * deriv ψ z') := by
      ext z'
      rw [deriv_mul_const_field]
      ring
    rw [hfun, deriv_const_mul_field]
  simp only [cylindricalHelmholtzOp, radialBesselOp, depthModalOp, hr_eq, hz_eq]
  ring

/-- Product-rule expansion of the radial Bessel operator for $r \neq 0$:
$\frac{1}{r}(r R'(r))' + k_r^2 R(r) = R''(r) + \frac{1}{r} R'(r) + k_r^2 R(r)$. -/
theorem radialBesselOp_eq_deriv_deriv (kr : ℂ) {R : ℝ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hR₂ : DifferentiableAt ℝ (deriv R) r) :
    radialBesselOp kr R r =
      deriv (deriv R) r + ((r : ℂ)⁻¹) * deriv R r + kr ^ 2 * R r := by
  have hid : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)) (1 : ℂ) r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have hmul :
      HasDerivAt (fun r' : ℝ ↦ (r' : ℂ) * deriv R r')
        (1 * deriv R r + (r : ℂ) * deriv (deriv R) r) r :=
    hid.mul hR₂.hasDerivAt
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  simp only [radialBesselOp, hmul.deriv]
  field_simp [hrC]
  ring

/-- For real horizontal wavenumber $k_r > 0$ and range $r > 0$ (lossless propagating regime,
matching `Complex.hankelH1Int`'s real argument domain), the outgoing zeroth-order Hankel
function $R(r) = H_0^{(1)}(k_r r)$ solves the radial Bessel equation `radialBesselOp kr R r = 0`. -/
theorem hankelH1Zero_solves_radialBessel {kr r : ℝ} (hkr : 0 < kr) (hr : 0 < r) :
    radialBesselOp (kr : ℂ) (fun r' : ℝ ↦ Complex.hankelH1Int 0 (kr * r')) r = 0 := by
  have hx : 0 < kr * r := mul_pos hkr hr
  have hd1_pos :
      ∀ {r' : ℝ}, 0 < r' →
        deriv (fun s : ℝ ↦ Complex.hankelH1Int 0 (kr * s)) r' =
          -(kr : ℂ) * Complex.hankelH1Int 1 (kr * r') := by
    intro r' hr'
    have h0 := Complex.hasDerivAt_hankelH1Int 0 (mul_pos hkr hr')
    have hlin : HasDerivAt (fun s : ℝ ↦ kr * s) kr r' := by
      simpa using (hasDerivAt_id r').const_mul kr
    have hcomp := (h0.scomp r' hlin).deriv
    simp only [Function.comp_def, Int.cast_zero, zero_div, zero_add, Complex.real_smul] at hcomp
    rw [hcomp]
    ring
  have hev_d1 :
      deriv (fun s : ℝ ↦ Complex.hankelH1Int 0 (kr * s)) =ᶠ[nhds r]
        fun r' : ℝ ↦ -(kr : ℂ) * Complex.hankelH1Int 1 (kr * r') :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun r' hr' ↦ hd1_pos hr'
  have h1_hasDeriv :
      HasDerivAt (fun r' : ℝ ↦ -(kr : ℂ) * Complex.hankelH1Int 1 (kr * r'))
        (-(kr : ℂ) * ((kr : ℂ) * deriv (Complex.hankelH1Int 1) (kr * r))) r := by
    have h1 := (Complex.hasDerivAt_hankelH1Int 1 hx).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ kr * s) kr r := by
      simpa using (hasDerivAt_id r).const_mul kr
    have hcomp := (h1.scomp r hlin).const_mul (-(kr : ℂ))
    simpa [Function.comp_def, Complex.real_smul] using hcomp
  have hdiff_d1 :
      DifferentiableAt ℝ (deriv (fun s : ℝ ↦ Complex.hankelH1Int 0 (kr * s))) r :=
    h1_hasDeriv.differentiableAt.congr_of_eventuallyEq hev_d1
  have hd2 :
      deriv (deriv (fun s : ℝ ↦ Complex.hankelH1Int 0 (kr * s))) r =
        (kr : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (kr * r) := by
    have hev_h0 :
        deriv (Complex.hankelH1Int 0) =ᶠ[nhds (kr * r)]
          fun y : ℝ ↦ -Complex.hankelH1Int 1 y :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ by
        have hy0 := Complex.deriv_hankelH1Int 0 hy
        simpa using hy0
    have hneg_deriv :
        deriv (fun y : ℝ ↦ -Complex.hankelH1Int 1 y) (kr * r) =
          -deriv (Complex.hankelH1Int 1) (kr * r) :=
      ((Complex.hasDerivAt_hankelH1Int 1 hx).differentiableAt.hasDerivAt.neg).deriv
    have hd2_h0 :
        deriv (deriv (Complex.hankelH1Int 0)) (kr * r) =
          -deriv (Complex.hankelH1Int 1) (kr * r) := by
      rw [hev_h0.deriv_eq, hneg_deriv]
    rw [hev_d1.deriv_eq, h1_hasDeriv.deriv, hd2_h0]
    ring
  have hd1_at_r :
      deriv (fun s : ℝ ↦ Complex.hankelH1Int 0 (kr * s)) r =
        (kr : ℂ) * deriv (Complex.hankelH1Int 0) (kr * r) := by
    have h0 := Complex.deriv_hankelH1Int 0 hx
    simp only [Int.cast_zero, zero_div, zero_add] at h0
    rw [hd1_pos hr, h0]
    ring
  rw [radialBesselOp_eq_deriv_deriv (kr : ℂ) hr.ne' hdiff_d1, hd1_at_r, hd2]
  have hbessel := Complex.sq_mul_deriv_deriv_hankelH1Int_add 0 hx
  have hkrC : (kr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkr.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hbessel' :
      ((kr : ℂ) * (r : ℂ)) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (kr * r) +
        ((kr : ℂ) * (r : ℂ)) * deriv (Complex.hankelH1Int 0) (kr * r) +
        ((kr : ℂ) * (r : ℂ)) ^ 2 * Complex.hankelH1Int 0 (kr * r) = 0 := by
    simpa using hbessel
  calc
    (kr : ℂ) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (kr * r) +
        (r : ℂ)⁻¹ * ((kr : ℂ) * deriv (Complex.hankelH1Int 0) (kr * r)) +
        (kr : ℂ) ^ 2 * Complex.hankelH1Int 0 (kr * r)
      = ((r : ℂ) ^ 2)⁻¹ *
          (((kr : ℂ) * (r : ℂ)) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) (kr * r) +
            ((kr : ℂ) * (r : ℂ)) * deriv (Complex.hankelH1Int 0) (kr * r) +
            ((kr : ℂ) * (r : ℂ)) ^ 2 * Complex.hankelH1Int 0 (kr * r)) := by
          field_simp [hkrC, hrC]
    _ = ((r : ℂ) ^ 2)⁻¹ * 0 := by rw [hbessel']
    _ = 0 := mul_zero _

/-! ### Section 3: Two-Layer Normal Mode Eigenproblem, Normalization, and Transmission Loss -/

/-- Exact mathematical specification of a normal mode `(kr, ψw, ψb)` at frequency `f` in a
two-layer marine environment `env` with bottom boundary condition `bc` (`Eqs. (3)-(9)`). -/
structure IsTwoLayerNormalMode (env : LayeredEnvironment) (bc : BottomBoundaryCondition)
    (f : ℝ) (kr : ℂ) (ψw ψb : ℝ → ℂ) : Prop where
  /-- Depth-separated modal equation in the water column $(0, h)$. -/
  water_ode : ∀ z ∈ Set.Ioo (0 : ℝ) env.h,
    depthModalOp env.ρw (env.waterWavenumber f) ψw z = kr ^ 2 * ψw z
  /-- Depth-separated modal equation in the bottom sediment $(h, H)$. -/
  bottom_ode : ∀ z ∈ Set.Ioo env.h env.H,
    depthModalOp env.ρb (env.bottomWavenumber f) ψb z = kr ^ 2 * ψb z
  /-- Perfectly free sea-surface boundary condition $\psi_w(0) = 0$ (`Eq. (5)`). -/
  surface_bc : ψw 0 = 0
  /-- Lower boundary condition at $z = H$: $\psi_b(H) = 0$ or $\psi_b'(H) = 0$
  (`Eqs. (6)-(7)`). -/
  bottom_bc : match bc with
    | .free => ψb env.H = 0
    | .rigid => deriv ψb env.H = 0
  /-- Continuity of acoustic pressure at the water-sediment interface $z = h$ (`Eq. (8)`). -/
  interface_pressure : ψw env.h = ψb env.h
  /-- Continuity of normal particle velocity at $z = h$ (`Eq. (9)`). -/
  interface_velocity :
    ((env.ρw env.h : ℂ)⁻¹) * deriv ψw env.h = ((env.ρb env.h : ℂ)⁻¹) * deriv ψb env.h

/-- Layered modal normalization integral $\int_0^h \frac{\psi_w(z)^2}{\rho_w(z)}\,\mathrm{d}z
+ \int_h^H \frac{\psi_b(z)^2}{\rho_b(z)}\,\mathrm{d}z$ (`Eq. (10)`). -/
noncomputable def modeNormalizationIntegral (env : LayeredEnvironment) (ψw ψb : ℝ → ℂ) : ℂ :=
  (∫ z in (0 : ℝ)..env.h, ψw z ^ 2 / (env.ρw z : ℂ)) +
    (∫ z in env.h..env.H, ψb z ^ 2 / (env.ρb z : ℂ))

/-- Normal-mode Green's function approximation of the time-independent acoustic pressure field
$p(r, z) \approx \frac{i}{4\rho(z_s)} \sum_{m=0}^{M-1} \psi_m(z_s)\psi_m(z) H_0^{(1)}(k_{r,m} r)$
(`Eq. (11)`), specialized to real horizontal wavenumbers $k_{r,m} \in \mathbb{R}$ (lossless
propagating modes, matching `Complex.hankelH1Int`'s real argument domain). -/
noncomputable def normalModePressureApprox (env : LayeredEnvironment) (M : ℕ)
    (kr : Fin M → ℝ) (ψ : Fin M → ℝ → ℂ) (zs r z : ℝ) : ℂ :=
  (Complex.I / (4 * (env.density zs : ℂ))) *
    ∑ m : Fin M, ψ m zs * ψ m z * Complex.hankelH1Int 0 (kr m * r)

/-- Acoustic transmission loss $\mathrm{TL} = -20 \log_{10}(\lvert p \rvert / \lvert p_0 \rvert)$
in decibels (`Eq. (12)`). -/
noncomputable def transmissionLoss (p p₀ : ℂ) : ℝ :=
  -20 * Real.logb 10 (‖p‖ / ‖p₀‖)

theorem transmissionLoss_def (p p₀ : ℂ) :
    transmissionLoss p p₀ = -20 * Real.logb 10 (‖p‖ / ‖p₀‖) := by
  rfl

/-- At the reference pressure $\lvert p \rvert = \lvert p_0 \rvert > 0$, the transmission loss is
$0\,\mathrm{dB}$. -/
theorem transmissionLoss_eq_zero_of_norm_eq {p p₀ : ℂ} (hp₀ : p₀ ≠ 0) (hnorm : ‖p‖ = ‖p₀‖) :
    transmissionLoss p p₀ = 0 := by
  have hpos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  rw [transmissionLoss_def, hnorm, div_self hpos.ne', Real.logb_one, mul_zero]

/-- Whenever the signal decays below the reference amplitude
($0 < \lvert p \rvert < \lvert p_0 \rvert$), the transmission loss is strictly positive. -/
theorem transmissionLoss_pos_of_norm_lt {p p₀ : ℂ} (hp : p ≠ 0) (hlt : ‖p‖ < ‖p₀‖) :
    0 < transmissionLoss p p₀ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hp₀_pos : 0 < ‖p₀‖ := lt_trans hp_pos hlt
  have hratio_pos : 0 < ‖p‖ / ‖p₀‖ := div_pos hp_pos hp₀_pos
  have hratio_lt : ‖p‖ / ‖p₀‖ < 1 := (div_lt_one hp₀_pos).mpr hlt
  have hlog_neg : Real.logb 10 (‖p‖ / ‖p₀‖) < 0 :=
    Real.logb_neg (by norm_num) hratio_pos hratio_lt
  rw [transmissionLoss_def]
  linarith

end Papers.arxiv_2010_06228

end
