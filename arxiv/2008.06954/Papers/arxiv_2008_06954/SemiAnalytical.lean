module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Karban, David Pánek, Tamás Orosz, Ivo
   Doležel, "Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem",
   arXiv:2008.06954, https://arxiv.org/abs/2008.06954v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Magnetostatics.CircularCoil

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Semi-Analytical Magnetic Field of Circular Current Turns and Coils

Formalization of Section 3 of Karban, Pánek, Orosz, and Doležel,
*Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem* (`arXiv:2008.06954v1`).

## Main declarations

* `Papers.arxiv_2008_06954.turnCurrentDensity`, `Papers.arxiv_2008_06954.turnCoilConstant`,
  `Papers.arxiv_2008_06954.turnVectorPotential`, `Papers.arxiv_2008_06954.turnRadialFlux`,
  `Papers.arxiv_2008_06954.turnAxialFlux`: single-turn inverse-radius azimuthal current density
  $J_\varphi(r)$, coil constant $C$, circumferential vector potential $A_\varphi(R, Z)$, curl
  relations $B_r = -\partial_Z A_\varphi$ and $B_z = R^{-1}\partial_R(R A_\varphi)$, and
  cylindrical triple-integral formulas on the central bore $|R| < R_1$ (Eqs. (3)–(9)).
* `Papers.arxiv_2008_06954.turnRadialFlux_eq_semiAnalytical`,
  `Papers.arxiv_2008_06954.turnAxialFlux_eq_semiAnalytical`,
  `Papers.arxiv_2008_06954.turnRadialFlux_onAxis`,
  `Papers.arxiv_2008_06954.turnAxialFlux_onAxis_pos`: semi-analytical four-corner logarithmic
  reductions for $B_r(R, Z)$ and $B_z(R, Z)$ on $0 \le R < R_1$ and on-axis ($R = 0$) evaluation
  (Eqs. (10)–(14)).
* `Papers.arxiv_2008_06954.turnGaussRadialFlux`,
  `Papers.arxiv_2008_06954.turnGaussAxialFlux`,
  `Papers.arxiv_2008_06954.turnGaussAxialFlux_onAxis_eq`,
  `Papers.arxiv_2008_06954.abs_turnRadialFlux_sub_gauss_le`,
  `Papers.arxiv_2008_06954.abs_turnAxialFlux_sub_gauss_le`,
  `Papers.arxiv_2008_06954.tendsto_turnGaussRadialFlux`,
  `Papers.arxiv_2008_06954.tendsto_turnGaussAxialFlux`: $(M + 1)$-point Gauss--Legendre angular
  quadrature on $[0, 2\pi]$, on-axis exactness, order-$(2M + 2)$ error bounds, and $M \to \infty$
  convergence.
* `Papers.arxiv_2008_06954.solenoidRadialFlux`, `Papers.arxiv_2008_06954.solenoidAxialFlux`,
  `Papers.arxiv_2008_06954.solenoidMeridianFlux`,
  `Papers.arxiv_2008_06954.solenoidConductorVolume`,
  `Papers.arxiv_2008_06954.symmetricPairRadialFlux`,
  `Papers.arxiv_2008_06954.symmetricPairAxialFlux`,
  `Papers.arxiv_2008_06954.symmetricSolenoidRadialFlux`,
  `Papers.arxiv_2008_06954.symmetricSolenoidAxialFlux`,
  `Papers.arxiv_2008_06954.symmetricSolenoidMeridianFlux`,
  `Papers.arxiv_2008_06954.symmetricSolenoidVolume`: multi-turn coaxial solenoid superposition,
  quadrature convergence, and midplane-symmetric coil assembly symmetries.

## Source correspondence

In `pp_main.tex` (`arXiv:2008.06954v1`, Section 3):
- Eq. (3) (line 118): `turnCurrentDensity`, `turnCurrentDensity_eq`, `turnCurrentDensity_integral`.
- Eq. (4) (line 123): `turnVectorPotential`, `turnVectorPotential_eq_volume_integral`,
  `turnVectorPotential_eq_triple_integral`.
- Eqs. (5) & (7) (lines 130, 145): `turnRadialFlux`, `turnRadialFlux_eq_neg_deriv_Z`,
  `turnRadialFlux_eq_triple_integral`.
- Eqs. (6) & (8) (lines 139, 153): `turnAxialFlux`, `turnAxialFlux_eq_one_div_mul_deriv_R`,
  `turnAxialFlux_eq_one_div_mul_triple_integral`, `turnAxialFlux_eq_biotSavart_triple_integral`.
- Eq. (9) (line 161): `turnCoilConstant`, `turnCoilConstant_eq`.
- Eqs. (10)–(14) (lines 182, 189, 194, 197, 201): `turnRadialFlux_eq_semiAnalytical`,
  `turnAxialFlux_eq_semiAnalytical`, `turnRadialFlux_onAxis`, `turnAxialFlux_onAxis_pos`.
- Section 3 (line 204): Gauss--Legendre angular quadrature (`turnGaussRadialFlux`,
  `turnGaussAxialFlux`) and multi-turn coaxial / midplane-symmetric superposition
  (`solenoidRadialFlux`, `solenoidAxialFlux`, `symmetricSolenoidRadialFlux`,
  `symmetricSolenoidAxialFlux`).

## Formalization Notes

None (Eq. (8) divides by $R$ and is stated on the punctured bore $0 < R < R_1$, while the
regularized Biot--Savart formula `turnAxialFlux_eq_biotSavart_triple_integral` extends continuously
across $R = 0$).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Real Topology

namespace Papers.arxiv_2008_06954

open PaperLib.Magnetostatics

/-! ### 1. Single-Turn Current Density, Vector Potential, and Magnetic Flux Density -/

/-- Inverse-radius azimuthal current density
$J_\varphi(r) = I / \bigl(r (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$ of a circular turn `T`
(Eq. (3) of `arXiv:2008.06954v1`). -/
noncomputable def turnCurrentDensity (T : MassiveCircularTurn) (r : ℝ) : ℝ :=
  T.azimuthalCurrentDensity r

theorem turnCurrentDensity_def (T : MassiveCircularTurn) (r : ℝ) :
    turnCurrentDensity T r = T.azimuthalCurrentDensity r := by rfl

/-- Explicit formula $J_\varphi(r) = I / \bigl(r (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$. -/
theorem turnCurrentDensity_eq (T : MassiveCircularTurn) (r : ℝ) :
    turnCurrentDensity T r = T.I / (r * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁)) :=
  T.azimuthalCurrentDensity_def r

/-- Cross-sectional normalization
$\int_{Z_1}^{Z_2} \int_{R_1}^{R_2} J_\varphi(r)\,\mathrm{d}r\,\mathrm{d}z = I$. -/
theorem turnCurrentDensity_integral (T : MassiveCircularTurn) :
    ∫ _ in T.Z₁..T.Z₂, ∫ r in T.R₁..T.R₂, turnCurrentDensity T r = T.I :=
  T.integral_azimuthalCurrentDensity

/-- Magnetostatic coil constant $C = \mu_0 I / \bigl(4\pi (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$ of a
circular turn `T` (Eq. (9) of `arXiv:2008.06954v1`). -/
noncomputable def turnCoilConstant (T : MassiveCircularTurn) (μ₀ : ℝ) : ℝ :=
  T.coilConstant μ₀

theorem turnCoilConstant_def (T : MassiveCircularTurn) (μ₀ : ℝ) :
    turnCoilConstant T μ₀ = T.coilConstant μ₀ := by rfl

/-- Explicit formula $C = \mu_0 I / \bigl(4\pi (Z_2 - Z_1) \ln(R_2 / R_1)\bigr)$. -/
theorem turnCoilConstant_eq (T : MassiveCircularTurn) (μ₀ : ℝ) :
    turnCoilConstant T μ₀ =
      μ₀ * T.I / (4 * Real.pi * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁)) :=
  T.coilConstant_def μ₀

/-- Circumferential component $A_\varphi(R, Z)$ of the magnetic vector potential generated by a
circular turn `T` (Eq. (4) of `arXiv:2008.06954v1`). -/
noncomputable def turnVectorPotential (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  T.meridianPotential μ₀ R Z

theorem turnVectorPotential_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    turnVectorPotential T μ₀ R Z = T.meridianPotential μ₀ R Z := by rfl

private lemma continuousOn_turnPotential_integrand (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (Z : ℝ) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ‖cylPoint R 0 Z - y‖⁻¹ • T.currentDensity3D y) T.volumeDomain := by
  have hcongr : EqOn (fun y ↦ ‖cylPoint R 0 Z - y‖⁻¹ • T.currentDensity3D y)
      (fun y ↦ ‖cylPoint R 0 Z - y‖⁻¹ •
        ((T.azimuthalCurrentDensity (cylRadius y) / cylRadius y) •
          WithLp.toLp 2 ![-y 1, y 0, 0])) T.volumeDomain := fun y hy ↦ by
    dsimp only
    rw [T.currentDensity3D_def, indicator_of_mem hy]
  refine ContinuousOn.congr ?_ hcongr
  have hnorm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖cylPoint R 0 Z - y‖⁻¹)
      T.volumeDomain := by
    refine (continuous_const.sub continuous_id).norm.continuousOn.inv₀ fun y hy hzero ↦ ?_
    have heq : cylPoint R 0 Z = y := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hr1 : cylRadius (cylPoint R 0 Z) = |R| := cylRadius_cylPoint R 0 Z
    rw [heq] at hr1
    have hr2 : T.R₁ ≤ cylRadius y := ((T.mem_volumeDomain_iff y).mp hy).1
    linarith
  have hρ_ne : ∀ y ∈ T.volumeDomain, cylRadius y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le T.hR₁ ((T.mem_volumeDomain_iff y).mp hy).1).ne'
  have hρ_den : ∀ y ∈ T.volumeDomain,
      cylRadius y * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁) ≠ 0 := fun y hy ↦
    mul_ne_zero (mul_ne_zero (hρ_ne y hy) T.sub_Z_pos.ne') T.log_R₂_div_R₁_pos.ne'
  have hJ : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
      T.azimuthalCurrentDensity (cylRadius y)) T.volumeDomain := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ T.azimuthalCurrentDensity (cylRadius y)) =
        fun y ↦ T.I / (cylRadius y * (T.Z₂ - T.Z₁) * Real.log (T.R₂ / T.R₁)) :=
      funext fun y ↦ T.azimuthalCurrentDensity_def (cylRadius y)
    rw [hfun]
    exact continuousOn_const.div
      ((continuous_cylRadius.continuousOn.mul continuousOn_const).mul continuousOn_const) hρ_den
  have hvec : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![-y 1, y 0, 0]) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop
  exact hnorm.smul ((hJ.div continuous_cylRadius.continuousOn hρ_ne).smul hvec.continuousOn)

/-- Volume-integral representation of $A_\varphi(R, Z)$ over `T.volumeDomain` on the central bore
$|R| < R_1$ (Eq. (4) of `arXiv:2008.06954v1`). -/
theorem turnVectorPotential_eq_volume_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnVectorPotential T μ₀ R Z =
      (μ₀ / (4 * Real.pi)) * ∫ y in T.volumeDomain,
        (turnCurrentDensity T (cylRadius y) * (y 0 / cylRadius y)) /
          ‖cylPoint R 0 Z - y‖ := by
  have hint : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖cylPoint R 0 Z - y‖⁻¹ • T.currentDensity3D y)
      T.volumeDomain volume :=
    (continuousOn_turnPotential_integrand T hR Z).integrableOn_compact T.isCompact_volumeDomain
  rw [turnVectorPotential_def, T.meridianPotential_def, T.vectorPotential_def,
    real_inner_smul_left,
    real_inner_comm (unitAzimuthalVec 0)
      (∫ y in T.volumeDomain, ‖cylPoint R 0 Z - y‖⁻¹ • T.currentDensity3D y),
    ← innerSL_apply_apply (𝕜 := ℝ) (unitAzimuthalVec 0),
    ← (innerSL ℝ (unitAzimuthalVec 0)).integral_comp_comm hint]
  simp only [innerSL_apply_apply]
  congr 1
  refine setIntegral_congr_fun T.measurableSet_volumeDomain fun y hy ↦ ?_
  have hinner : inner ℝ (unitAzimuthalVec 0) (WithLp.toLp 2 ![-y 1, y 0, 0]) = y 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, unitAzimuthalVec_apply_zero,
      unitAzimuthalVec_apply_one, unitAzimuthalVec_apply_two, Real.sin_zero, Real.cos_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  rw [T.currentDensity3D_def, indicator_of_mem hy, real_inner_smul_right,
    real_inner_smul_right, hinner, turnCurrentDensity_def]
  ring

/-- Cylindrical triple-integral representation of $A_\varphi(R, Z)$ on the central bore
$|R| < R_1$ (Eq. (4) of `arXiv:2008.06954v1`). -/
theorem turnVectorPotential_eq_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnVectorPotential T μ₀ R Z =
      turnCoilConstant T μ₀ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          Real.cos φ / chordDist r R φ (Z - z) :=
  T.meridianPotential_eq_triple_integral hR μ₀ Z

/-- Radial component $B_r(R, Z)$ of the magnetic flux density generated by a circular turn `T`
(Eqs. (5) and (7) of `arXiv:2008.06954v1`). -/
noncomputable def turnRadialFlux (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  T.radialFluxDensity μ₀ R Z

theorem turnRadialFlux_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    turnRadialFlux T μ₀ R Z = T.radialFluxDensity μ₀ R Z := by rfl

/-- Axisymmetric curl relation $B_r(R, Z) = -\partial_Z A_\varphi(R, Z)$ on the central bore
$|R| < R_1$ (Eq. (5) of `arXiv:2008.06954v1`). -/
theorem turnRadialFlux_eq_neg_deriv_Z (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnRadialFlux T μ₀ R Z = -deriv (fun Z' ↦ turnVectorPotential T μ₀ R Z') Z :=
  T.radialFluxDensity_eq_neg_deriv_Z hR μ₀ Z

/-- Cylindrical triple-integral representation of $B_r(R, Z)$ on the central bore $|R| < R_1$
(Eq. (7) of `arXiv:2008.06954v1`). -/
theorem turnRadialFlux_eq_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnRadialFlux T μ₀ R Z =
      turnCoilConstant T μ₀ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          radialIntegrand r R φ z Z :=
  T.radialFluxDensity_eq_triple_integral hR μ₀ Z

/-- Axial component $B_z(R, Z)$ of the magnetic flux density generated by a circular turn `T`
(Eqs. (6) and (8) of `arXiv:2008.06954v1`). -/
noncomputable def turnAxialFlux (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  T.axialFluxDensity μ₀ R Z

theorem turnAxialFlux_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    turnAxialFlux T μ₀ R Z = T.axialFluxDensity μ₀ R Z := by rfl

/-- Off-axis curl relation $B_z(R, Z) = R^{-1} \partial_R\bigl(R A_\varphi(R, Z)\bigr)$ on the
punctured central bore $0 < |R| < R_1$ (Eq. (6) of `arXiv:2008.06954v1`). -/
theorem turnAxialFlux_eq_one_div_mul_deriv_R (T : MassiveCircularTurn) {R : ℝ}
    (hR₀ : 0 < |R|) (hR₁ : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnAxialFlux T μ₀ R Z =
      R⁻¹ * deriv (fun R' ↦ R' * turnVectorPotential T μ₀ R' Z) R :=
  T.axialFluxDensity_eq_one_div_mul_deriv_R hR₀ hR₁ μ₀ Z

/-- Off-axis cylindrical triple-integral formula for $B_z(R, Z)$ on $0 < R < R_1$
(Eq. (8) of `arXiv:2008.06954v1`). -/
theorem turnAxialFlux_eq_one_div_mul_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 < R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    turnAxialFlux T μ₀ R Z =
      (turnCoilConstant T μ₀ / R) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          axialPotentialIntegrand r R φ z Z :=
  T.axialFluxDensity_eq_one_div_mul_triple_integral hR hR₁ μ₀ Z

/-- Regularized Biot--Savart cylindrical triple-integral formula for $B_z(R, Z)$ across the entire
central bore $|R| < R_1$, including the symmetry axis $R = 0$. -/
theorem turnAxialFlux_eq_biotSavart_triple_integral (T : MassiveCircularTurn) {R : ℝ}
    (hR : |R| < T.R₁) (μ₀ Z : ℝ) :
    turnAxialFlux T μ₀ R Z =
      turnCoilConstant T μ₀ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in T.R₁..T.R₂, ∫ z in T.Z₁..T.Z₂,
          axialBiotSavartIntegrand r R φ z Z :=
  T.axialFluxDensity_eq_triple_integral hR μ₀ Z

/-! ### 2. Semi-Analytical Logarithmic Reduction and Reflection Symmetries (Eqs. (10)–(14)) -/

/-- Semi-analytical four-corner logarithmic formula for $B_r(R, Z)$ on $0 \le R < R_1$
(Eqs. (10) and (12) of `arXiv:2008.06954v1`). -/
theorem turnRadialFlux_eq_semiAnalytical (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    turnRadialFlux T μ₀ R Z =
      turnCoilConstant T μ₀ *
        (radialLogKernel T.R₂ R (T.Z₂ - Z) - radialLogKernel T.R₂ R (T.Z₁ - Z) -
          radialLogKernel T.R₁ R (T.Z₂ - Z) + radialLogKernel T.R₁ R (T.Z₁ - Z)) :=
  T.radialFluxDensity_eq_cornerSum hR hR₁ μ₀ Z

/-- Semi-analytical four-corner logarithmic formula for $B_z(R, Z)$ on $0 \le R < R_1$
(Eqs. (11) and (13) of `arXiv:2008.06954v1`). -/
theorem turnAxialFlux_eq_semiAnalytical (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    turnAxialFlux T μ₀ R Z =
      turnCoilConstant T μ₀ *
        (axialLogKernel T.R₂ R (T.Z₂ - Z) - axialLogKernel T.R₂ R (T.Z₁ - Z) -
          axialLogKernel T.R₁ R (T.Z₂ - Z) + axialLogKernel T.R₁ R (T.Z₁ - Z)) :=
  T.axialFluxDensity_eq_cornerSum hR hR₁ μ₀ Z

/-- Vanishing of the radial magnetic flux density on the symmetry axis $R = 0$. -/
@[simp]
theorem turnRadialFlux_onAxis (T : MassiveCircularTurn) (μ₀ Z : ℝ) :
    turnRadialFlux T μ₀ 0 Z = 0 :=
  T.radialFluxDensity_zero_obs μ₀ Z

/-- Strict positivity of the on-axis axial magnetic flux density $B_z(0, Z)$ whenever
$\mu_0 I > 0$. -/
theorem turnAxialFlux_onAxis_pos (T : MassiveCircularTurn) {μ₀ : ℝ}
    (hμI : 0 < μ₀ * T.I) (Z : ℝ) :
    0 < turnAxialFlux T μ₀ 0 Z :=
  T.axialFluxDensity_zero_obs_pos hμI Z

/-- Odd midplane reflection symmetry $B_r^{\mathrm{refl}}(R, -Z) = -B_r(R, Z)$ on
$0 \le R < R_1$. -/
theorem turnRadialFlux_reflectZ (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    turnRadialFlux T.reflectZ μ₀ R (-Z) = -turnRadialFlux T μ₀ R Z :=
  T.radialFluxDensity_reflectZ hR hR₁ μ₀ Z

/-- Even midplane reflection symmetry $B_z^{\mathrm{refl}}(R, -Z) = B_z(R, Z)$ on
$0 \le R < R_1$. -/
theorem turnAxialFlux_reflectZ (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    turnAxialFlux T.reflectZ μ₀ R (-Z) = turnAxialFlux T μ₀ R Z :=
  T.axialFluxDensity_reflectZ hR hR₁ μ₀ Z

/-! ### 3. Gauss–Legendre Angular Quadrature on `[0, 2π]` -/

/-- $(M + 1)$-point Gauss--Legendre angular quadrature approximation to $B_r(R, Z)$ on $[0, 2\pi]$
(Section 3 of `arXiv:2008.06954v1`). -/
noncomputable def turnGaussRadialFlux (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) : ℝ :=
  T.gaussLegendreRadialFluxDensity M μ₀ R Z

theorem turnGaussRadialFlux_def (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) :
    turnGaussRadialFlux T M μ₀ R Z = T.gaussLegendreRadialFluxDensity M μ₀ R Z := by rfl

/-- $(M + 1)$-point Gauss--Legendre angular quadrature approximation to $B_z(R, Z)$ on $[0, 2\pi]$
(Section 3 of `arXiv:2008.06954v1`). -/
noncomputable def turnGaussAxialFlux (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) : ℝ :=
  T.gaussLegendreAxialFluxDensity M μ₀ R Z

theorem turnGaussAxialFlux_def (T : MassiveCircularTurn) (M : ℕ) (μ₀ R Z : ℝ) :
    turnGaussAxialFlux T M μ₀ R Z = T.gaussLegendreAxialFluxDensity M μ₀ R Z := by rfl

/-- Exactness of $(M + 1)$-point Gauss--Legendre angular quadrature for $B_z(0, Z)$ on the
symmetry axis $R = 0$ for every $M \in \mathbb{N}$. -/
theorem turnGaussAxialFlux_onAxis_eq (T : MassiveCircularTurn) (M : ℕ) (μ₀ Z : ℝ) :
    turnGaussAxialFlux T M μ₀ 0 Z = turnAxialFlux T μ₀ 0 Z :=
  T.gaussLegendreAxialFluxDensity_zero_obs_eq M μ₀ Z

/-- Order-$(2M + 2)$ Gauss--Legendre angular quadrature error bound for $B_r(R, Z)$ on
$0 \le R < R_1$. -/
theorem abs_turnRadialFlux_sub_gauss_le (T : MassiveCircularTurn)
    (M : ℕ) {μ₀ R Z B : ℝ} (hR : 0 ≤ R) (hR₁ : R < T.R₁)
    (hB : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |iteratedDeriv (2 * M + 2) (T.radialCornerAngularIntegrand μ₀ R Z) φ| ≤ B) :
    |turnRadialFlux T μ₀ R Z - turnGaussRadialFlux T M μ₀ R Z| ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * (2 * Real.pi) ^ (2 * M + 3) :=
  T.abs_radialFluxDensity_sub_gaussLegendre_le M hR hR₁ hB

/-- Order-$(2M + 2)$ Gauss--Legendre angular quadrature error bound for $B_z(R, Z)$ on
$0 \le R < R_1$. -/
theorem abs_turnAxialFlux_sub_gauss_le (T : MassiveCircularTurn)
    (M : ℕ) {μ₀ R Z B : ℝ} (hR : 0 ≤ R) (hR₁ : R < T.R₁)
    (hB : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |iteratedDeriv (2 * M + 2) (T.axialCornerAngularIntegrand μ₀ R Z) φ| ≤ B) :
    |turnAxialFlux T μ₀ R Z - turnGaussAxialFlux T M μ₀ R Z| ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * (2 * Real.pi) ^ (2 * M + 3) :=
  T.abs_axialFluxDensity_sub_gaussLegendre_le M hR hR₁ hB

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to $B_r(R, Z)$ as
$M \to \infty$ on the central bore $0 \le R < R_1$. -/
theorem tendsto_turnGaussRadialFlux (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ turnGaussRadialFlux T M μ₀ R Z)
      atTop (nhds (turnRadialFlux T μ₀ R Z)) :=
  T.tendsto_gaussLegendreRadialFluxDensity hR hR₁ μ₀ Z

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to $B_z(R, Z)$ as
$M \to \infty$ on the central bore $0 \le R < R_1$. -/
theorem tendsto_turnGaussAxialFlux (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ turnGaussAxialFlux T M μ₀ R Z)
      atTop (nhds (turnAxialFlux T μ₀ R Z)) :=
  T.tendsto_gaussLegendreAxialFluxDensity hR hR₁ μ₀ Z

/-! ### 4. Multi-Turn Coaxial Solenoid Superposition and Midplane-Symmetric Coils -/

private lemma tendsto_sum_fin {N : ℕ} {u : Fin N → ℕ → ℝ} {l : Fin N → ℝ}
    (h : ∀ k, Tendsto (u k) atTop (nhds (l k))) :
    Tendsto (fun M : ℕ ↦ ∑ k, u k M) atTop (nhds (∑ k, l k)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (ih fun k ↦ h k.succ)

/-- Total radial magnetic flux density generated by a coaxial assembly of `N` circular turns by
superposition (Section 3 of `arXiv:2008.06954v1`). -/
noncomputable def solenoidRadialFlux {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) : ℝ :=
  ∑ k, turnRadialFlux (turns k) μ₀ R Z

theorem solenoidRadialFlux_def {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) :
    solenoidRadialFlux turns μ₀ R Z = ∑ k, turnRadialFlux (turns k) μ₀ R Z := by rfl

/-- Total axial magnetic flux density generated by a coaxial assembly of `N` circular turns by
superposition (Section 3 of `arXiv:2008.06954v1`). -/
noncomputable def solenoidAxialFlux {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) : ℝ :=
  ∑ k, turnAxialFlux (turns k) μ₀ R Z

theorem solenoidAxialFlux_def {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) :
    solenoidAxialFlux turns μ₀ R Z = ∑ k, turnAxialFlux (turns k) μ₀ R Z := by rfl

/-- Meridian magnetic flux density vector $(B_r(R, Z), B_z(R, Z))$ in `EuclideanSpace ℝ (Fin 2)`
for a coaxial assembly of `N` circular turns. -/
noncomputable def solenoidMeridianFlux {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![solenoidRadialFlux turns μ₀ R Z, solenoidAxialFlux turns μ₀ R Z]

theorem solenoidMeridianFlux_def {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) :
    solenoidMeridianFlux turns μ₀ R Z =
      WithLp.toLp 2 ![solenoidRadialFlux turns μ₀ R Z, solenoidAxialFlux turns μ₀ R Z] := by rfl

@[simp]
theorem solenoidMeridianFlux_apply_zero {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) :
    solenoidMeridianFlux turns μ₀ R Z 0 = solenoidRadialFlux turns μ₀ R Z := by rfl

@[simp]
theorem solenoidMeridianFlux_apply_one {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    (μ₀ R Z : ℝ) :
    solenoidMeridianFlux turns μ₀ R Z 1 = solenoidAxialFlux turns μ₀ R Z := by rfl

/-- Total three-dimensional conductor volume $\sum_k \mathrm{vol}(V_k)$ of a coaxial assembly of
`N` circular turns. -/
noncomputable def solenoidConductorVolume {N : ℕ} (turns : Fin N → MassiveCircularTurn) : ℝ :=
  ∑ k, volume.real (turns k).volumeDomain

theorem solenoidConductorVolume_def {N : ℕ} (turns : Fin N → MassiveCircularTurn) :
    solenoidConductorVolume turns = ∑ k, volume.real (turns k).volumeDomain := by rfl

/-- Closed-form expression $\sum_k \pi (R_{2,k}^2 - R_{1,k}^2)(Z_{2,k} - Z_{1,k})$ for the total
conductor volume of a coaxial assembly of `N` circular turns. -/
theorem solenoidConductorVolume_eq {N : ℕ} (turns : Fin N → MassiveCircularTurn) :
    solenoidConductorVolume turns =
      ∑ k, Real.pi * ((turns k).R₂ ^ 2 - (turns k).R₁ ^ 2) * ((turns k).Z₂ - (turns k).Z₁) := by
  simp only [solenoidConductorVolume_def, MassiveCircularTurn.volume_real_volumeDomain]

/-- Semi-analytical four-corner logarithmic superposition formula for `solenoidRadialFlux` on the
common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem solenoidRadialFlux_eq_semiAnalytical {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    {R : ℝ} (hR : ∀ k, 0 ≤ R ∧ R < (turns k).R₁) (μ₀ Z : ℝ) :
    solenoidRadialFlux turns μ₀ R Z =
      ∑ k, turnCoilConstant (turns k) μ₀ *
        (radialLogKernel (turns k).R₂ R ((turns k).Z₂ - Z) -
          radialLogKernel (turns k).R₂ R ((turns k).Z₁ - Z) -
          radialLogKernel (turns k).R₁ R ((turns k).Z₂ - Z) +
          radialLogKernel (turns k).R₁ R ((turns k).Z₁ - Z)) := by
  rw [solenoidRadialFlux_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact turnRadialFlux_eq_semiAnalytical (turns k) (hR k).1 (hR k).2 μ₀ Z

/-- Semi-analytical four-corner logarithmic superposition formula for `solenoidAxialFlux` on the
common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem solenoidAxialFlux_eq_semiAnalytical {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    {R : ℝ} (hR : ∀ k, 0 ≤ R ∧ R < (turns k).R₁) (μ₀ Z : ℝ) :
    solenoidAxialFlux turns μ₀ R Z =
      ∑ k, turnCoilConstant (turns k) μ₀ *
        (axialLogKernel (turns k).R₂ R ((turns k).Z₂ - Z) -
          axialLogKernel (turns k).R₂ R ((turns k).Z₁ - Z) -
          axialLogKernel (turns k).R₁ R ((turns k).Z₂ - Z) +
          axialLogKernel (turns k).R₁ R ((turns k).Z₁ - Z)) := by
  rw [solenoidAxialFlux_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact turnAxialFlux_eq_semiAnalytical (turns k) (hR k).1 (hR k).2 μ₀ Z

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to `solenoidRadialFlux` as
$M \to \infty$ on the common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem tendsto_solenoidGaussRadialFlux {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    {R : ℝ} (hR : ∀ k, 0 ≤ R ∧ R < (turns k).R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ k, turnGaussRadialFlux (turns k) M μ₀ R Z)
      atTop (nhds (solenoidRadialFlux turns μ₀ R Z)) := by
  rw [solenoidRadialFlux_def]
  exact tendsto_sum_fin fun k ↦ tendsto_turnGaussRadialFlux (turns k) (hR k).1 (hR k).2 μ₀ Z

/-- Convergence of $(M + 1)$-point Gauss--Legendre angular quadrature to `solenoidAxialFlux` as
$M \to \infty$ on the common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem tendsto_solenoidGaussAxialFlux {N : ℕ} (turns : Fin N → MassiveCircularTurn)
    {R : ℝ} (hR : ∀ k, 0 ≤ R ∧ R < (turns k).R₁) (μ₀ Z : ℝ) :
    Tendsto (fun M : ℕ ↦ ∑ k, turnGaussAxialFlux (turns k) M μ₀ R Z)
      atTop (nhds (solenoidAxialFlux turns μ₀ R Z)) := by
  rw [solenoidAxialFlux_def]
  exact tendsto_sum_fin fun k ↦ tendsto_turnGaussAxialFlux (turns k) (hR k).1 (hR k).2 μ₀ Z

/-- Radial magnetic flux density generated by a midplane-symmetric pair `(T, T.reflectZ)` of
circular turns. -/
noncomputable def symmetricPairRadialFlux (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  turnRadialFlux T μ₀ R Z + turnRadialFlux T.reflectZ μ₀ R Z

theorem symmetricPairRadialFlux_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricPairRadialFlux T μ₀ R Z =
      turnRadialFlux T μ₀ R Z + turnRadialFlux T.reflectZ μ₀ R Z := by rfl

/-- Axial magnetic flux density generated by a midplane-symmetric pair `(T, T.reflectZ)` of
circular turns. -/
noncomputable def symmetricPairAxialFlux (T : MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  turnAxialFlux T μ₀ R Z + turnAxialFlux T.reflectZ μ₀ R Z

theorem symmetricPairAxialFlux_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricPairAxialFlux T μ₀ R Z =
      turnAxialFlux T μ₀ R Z + turnAxialFlux T.reflectZ μ₀ R Z := by rfl

/-- Odd midplane symmetry $B_r^{\mathrm{pair}}(R, -Z) = -B_r^{\mathrm{pair}}(R, Z)$ of a
symmetric turn pair on $0 \le R < R_1$. -/
theorem symmetricPairRadialFlux_neg_Z (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    symmetricPairRadialFlux T μ₀ R (-Z) = -symmetricPairRadialFlux T μ₀ R Z := by
  have h1 : turnRadialFlux T μ₀ R (-Z) = -turnRadialFlux T.reflectZ μ₀ R Z := by
    conv_lhs => rw [← T.reflectZ_reflectZ]
    exact turnRadialFlux_reflectZ T.reflectZ hR hR₁ μ₀ Z
  have h2 : turnRadialFlux T.reflectZ μ₀ R (-Z) = -turnRadialFlux T μ₀ R Z :=
    turnRadialFlux_reflectZ T hR hR₁ μ₀ Z
  rw [symmetricPairRadialFlux_def, symmetricPairRadialFlux_def, h1, h2]
  ring

/-- Even midplane symmetry $B_z^{\mathrm{pair}}(R, -Z) = B_z^{\mathrm{pair}}(R, Z)$ of a
symmetric turn pair on $0 \le R < R_1$. -/
theorem symmetricPairAxialFlux_neg_Z (T : MassiveCircularTurn) {R : ℝ}
    (hR : 0 ≤ R) (hR₁ : R < T.R₁) (μ₀ Z : ℝ) :
    symmetricPairAxialFlux T μ₀ R (-Z) = symmetricPairAxialFlux T μ₀ R Z := by
  have h1 : turnAxialFlux T μ₀ R (-Z) = turnAxialFlux T.reflectZ μ₀ R Z := by
    conv_lhs => rw [← T.reflectZ_reflectZ]
    exact turnAxialFlux_reflectZ T.reflectZ hR hR₁ μ₀ Z
  have h2 : turnAxialFlux T.reflectZ μ₀ R (-Z) = turnAxialFlux T μ₀ R Z :=
    turnAxialFlux_reflectZ T hR hR₁ μ₀ Z
  rw [symmetricPairAxialFlux_def, symmetricPairAxialFlux_def, h1, h2]
  ring

/-- Radial magnetic flux density generated by a midplane-symmetric coil assembly formed by pairing
each upper turn `upperTurns k` with its midplane reflection `(upperTurns k).reflectZ`. -/
noncomputable def symmetricSolenoidRadialFlux {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  ∑ k, symmetricPairRadialFlux (upperTurns k) μ₀ R Z

theorem symmetricSolenoidRadialFlux_def {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricSolenoidRadialFlux upperTurns μ₀ R Z =
      ∑ k, symmetricPairRadialFlux (upperTurns k) μ₀ R Z := by rfl

/-- Axial magnetic flux density generated by a midplane-symmetric coil assembly formed by pairing
each upper turn `upperTurns k` with its midplane reflection `(upperTurns k).reflectZ`. -/
noncomputable def symmetricSolenoidAxialFlux {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) : ℝ :=
  ∑ k, symmetricPairAxialFlux (upperTurns k) μ₀ R Z

theorem symmetricSolenoidAxialFlux_def {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricSolenoidAxialFlux upperTurns μ₀ R Z =
      ∑ k, symmetricPairAxialFlux (upperTurns k) μ₀ R Z := by rfl

/-- Meridian magnetic flux density vector $(B_r(R, Z), B_z(R, Z))$ in `EuclideanSpace ℝ (Fin 2)`
for a midplane-symmetric coil assembly. -/
noncomputable def symmetricSolenoidMeridianFlux {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![symmetricSolenoidRadialFlux upperTurns μ₀ R Z,
      symmetricSolenoidAxialFlux upperTurns μ₀ R Z]

theorem symmetricSolenoidMeridianFlux_def {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricSolenoidMeridianFlux upperTurns μ₀ R Z =
      WithLp.toLp 2
        ![symmetricSolenoidRadialFlux upperTurns μ₀ R Z,
          symmetricSolenoidAxialFlux upperTurns μ₀ R Z] := by rfl

@[simp]
theorem symmetricSolenoidMeridianFlux_apply_zero {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricSolenoidMeridianFlux upperTurns μ₀ R Z 0 =
      symmetricSolenoidRadialFlux upperTurns μ₀ R Z := by rfl

@[simp]
theorem symmetricSolenoidMeridianFlux_apply_one {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricSolenoidMeridianFlux upperTurns μ₀ R Z 1 =
      symmetricSolenoidAxialFlux upperTurns μ₀ R Z := by rfl

/-- Total three-dimensional conductor volume of a midplane-symmetric coil assembly formed by
pairing each upper turn `upperTurns k` with `(upperTurns k).reflectZ`. -/
noncomputable def symmetricSolenoidVolume {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) : ℝ :=
  ∑ k, (volume.real (upperTurns k).volumeDomain +
    volume.real (upperTurns k).reflectZ.volumeDomain)

theorem symmetricSolenoidVolume_def {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) :
    symmetricSolenoidVolume upperTurns =
      ∑ k, (volume.real (upperTurns k).volumeDomain +
        volume.real (upperTurns k).reflectZ.volumeDomain) := by rfl

/-- The total conductor volume of a midplane-symmetric coil assembly equals twice the conductor
volume of its upper half. -/
theorem symmetricSolenoidVolume_eq_two_mul {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) :
    symmetricSolenoidVolume upperTurns = 2 * solenoidConductorVolume upperTurns := by
  rw [symmetricSolenoidVolume_def, solenoidConductorVolume_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [MassiveCircularTurn.volume_real_volumeDomain,
    MassiveCircularTurn.reflectZ_R₁, MassiveCircularTurn.reflectZ_R₂,
    MassiveCircularTurn.reflectZ_Z₁, MassiveCircularTurn.reflectZ_Z₂]
  ring

/-- Odd axial midplane symmetry $B_r(R, -Z) = -B_r(R, Z)$ of a midplane-symmetric coil assembly
on the common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem symmetricSolenoidRadialFlux_neg_Z {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) {R : ℝ}
    (hR : ∀ k, 0 ≤ R ∧ R < (upperTurns k).R₁) (μ₀ Z : ℝ) :
    symmetricSolenoidRadialFlux upperTurns μ₀ R (-Z) =
      -symmetricSolenoidRadialFlux upperTurns μ₀ R Z := by
  rw [symmetricSolenoidRadialFlux_def, symmetricSolenoidRadialFlux_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact symmetricPairRadialFlux_neg_Z (upperTurns k) (hR k).1 (hR k).2 μ₀ Z

/-- Vanishing of the radial magnetic flux density on the midplane $Z = 0$ for a
midplane-symmetric coil assembly on the common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem symmetricSolenoidRadialFlux_midplane_eq_zero {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) {R : ℝ}
    (hR : ∀ k, 0 ≤ R ∧ R < (upperTurns k).R₁) (μ₀ : ℝ) :
    symmetricSolenoidRadialFlux upperTurns μ₀ R 0 = 0 := by
  have h := symmetricSolenoidRadialFlux_neg_Z upperTurns hR μ₀ 0
  rw [neg_zero] at h
  linarith

/-- Even axial midplane symmetry $B_z(R, -Z) = B_z(R, Z)$ of a midplane-symmetric coil assembly
on the common central bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem symmetricSolenoidAxialFlux_neg_Z {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) {R : ℝ}
    (hR : ∀ k, 0 ≤ R ∧ R < (upperTurns k).R₁) (μ₀ Z : ℝ) :
    symmetricSolenoidAxialFlux upperTurns μ₀ R (-Z) =
      symmetricSolenoidAxialFlux upperTurns μ₀ R Z := by
  rw [symmetricSolenoidAxialFlux_def, symmetricSolenoidAxialFlux_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact symmetricPairAxialFlux_neg_Z (upperTurns k) (hR k).1 (hR k).2 μ₀ Z

/-- On the midplane $Z = 0$, the axial magnetic flux density of a midplane-symmetric coil
assembly equals twice the axial magnetic flux density of its upper half on the common central
bore $\forall k,\ 0 \le R < R_{1,k}$. -/
theorem symmetricSolenoidAxialFlux_midplane_eq_two_mul {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) {R : ℝ}
    (hR : ∀ k, 0 ≤ R ∧ R < (upperTurns k).R₁) (μ₀ : ℝ) :
    symmetricSolenoidAxialFlux upperTurns μ₀ R 0 =
      2 * solenoidAxialFlux upperTurns μ₀ R 0 := by
  rw [symmetricSolenoidAxialFlux_def, solenoidAxialFlux_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrefl : turnAxialFlux (upperTurns k).reflectZ μ₀ R 0 =
      turnAxialFlux (upperTurns k) μ₀ R 0 := by
    have h := turnAxialFlux_reflectZ (upperTurns k) (hR k).1 (hR k).2 μ₀ 0
    rwa [neg_zero] at h
  rw [symmetricPairAxialFlux_def, hrefl, two_mul]

/-- Strict positivity of the center axial magnetic flux density $B_z(0, 0)$ of a nonempty
midplane-symmetric coil assembly when $\mu_0 > 0$ and every upper turn carries positive current
$I_k > 0$. -/
theorem symmetricSolenoidAxialFlux_center_pos {N : ℕ}
    (upperTurns : Fin N → MassiveCircularTurn) (hN : 0 < N)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hI : ∀ k, 0 < (upperTurns k).I) :
    0 < symmetricSolenoidAxialFlux upperTurns μ₀ 0 0 := by
  have hbore : ∀ k, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < (upperTurns k).R₁ :=
    fun k ↦ ⟨le_rfl, (upperTurns k).hR₁⟩
  rw [symmetricSolenoidAxialFlux_midplane_eq_two_mul upperTurns hbore μ₀, solenoidAxialFlux_def]
  have hnonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  have hsum_pos : 0 < ∑ k : Fin N, turnAxialFlux (upperTurns k) μ₀ 0 0 :=
    Finset.sum_pos (fun k _ ↦ turnAxialFlux_onAxis_pos (upperTurns k) (mul_pos hμ₀ (hI k)) 0)
      hnonempty
  linarith

end Papers.arxiv_2008_06954
