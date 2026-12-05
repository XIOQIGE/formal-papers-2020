module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v1),
   https://arxiv.org/abs/2012.12096v1, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic Steady-State Swarm Profile in $d$ Dimensions

Formalization of Section I (, Eqs. (`\ref{deterministicd}`)--(`\ref{outsidex}`)) of
Baruch Meerson and Pavel Sasorov, *Persistent fluctuations of the swarm size of Brownian bees*
(`arXiv:2012.12096v1`, Phys. Rev. E 103, 032140, 2021), together with the explicit $d = 1, 2, 3$
mode formulas of Eq. (`\ref{d123}`).

## Main declarations

* `sphereSurfaceArea_pos`, `sphereSurfaceArea_one`, `sphereSurfaceArea_two`,
  `sphereSurfaceArea_three`: Positivity and exact values $\Omega_1 = 2$, $\Omega_2 = 2\pi$, and
  $\Omega_3 = 4\pi$ of the unit-sphere surface area in $\mathbb{R}^d$.
* `besselSteadyRadius_pos`, `besselJ_besselSteadyRadius`, `besselProfile_besselSteadyRadius`:
  Positivity and root characterization $J_{d/2-1}(\ell_0) = 0$, $F(\ell_0) = 0$ of the
  deterministic swarm radius $\ell_0(d)$.
* `besselProfile_pos_of_lt`, `hasDerivAt_besselProfile`, `deriv_besselProfile`,
  `besselJ_half_dim_pos_of_mem_Ioc`, `besselJ_half_dim_besselSteadyRadius_pos`,
  `besselJ_half_dim_besselSteadyRadius_ne_zero`: Positivity of $F(r)$ on $[0, \ell_0)$, radial
  derivative formula $F'(r) = -J_{d/2}(r)/r^{d/2-1}$, and strict positivity of $J_{d/2}(r)$ on
  $(0, \ell_0]$.
* `radialLaplacian_besselProfile_add_self`: Verification that $F(r)$ solves the radial Helmholtz
  equation $\nabla_r^2 F(r) + F(r) = 0$ for $r > 0$ (Eq. `\ref{Helmholtz}`).
* `integral_rpow_mul_besselProfile`, `sphereSurfaceArea_mul_integral_besselProfile_eq`,
  `integral_steadyStateDensity_eq_one`, `steadyStateDensity_eq_zero_of_le`: Radial integration of
  $r^{d-1} F(r)$ and unit total mass normalization of $U(r)$ (Eqs. `\ref{deterministicd}`,
  `\ref{outside}`).
* `besselProfile_one_eq_cos`, `besselSecondProfile_one_eq_sin`, `besselSteadyRadius_one`,
  `steadyStateDensity_one_eq_half_cos`, `integral_steadyStateDensity_one`,
  `besselProfile_two_eq_besselJ0`, `besselSecondProfile_two_eq_besselY0`,
  `besselProfile_three_eq_sin_div`, `besselSecondProfile_three_eq_neg_cos_div`,
  `besselSteadyRadius_three`: Explicit trigonometric and Bessel specializations for $d = 1, 2, 3$
  (Eqs. `\ref{Ux}`, `\ref{outsidex}`, `\ref{d123}`).

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I,
  Eqs. (`\ref{deterministicd}`)--(`\ref{outsidex}`).
* `BrownianBees_revision_3.tex`, Sec. II, Eq. (`\ref{conservQr}`).
* `BrownianBees_revision_3.tex`, Sec. III.A, Eq. (`\ref{d123}`).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set Topology

/-! ### Unit-sphere surface area $\Omega_d$ -/

/-- The unit-sphere surface area $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$ is strictly positive for
every spatial dimension $d \ge 1$. -/
theorem sphereSurfaceArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereSurfaceArea d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [sphereSurfaceArea_def]
  exact div_pos (mul_pos two_pos (rpow_pos_of_pos pi_pos _)) (Gamma_pos_of_pos hd_pos)

/-- In $d = 1$ dimension, the unit-sphere surface area is $\Omega_1 = 2$. -/
theorem sphereSurfaceArea_one : sphereSurfaceArea 1 = 2 := by
  rw [sphereSurfaceArea_def]
  norm_num only [Nat.cast_one]
  rw [← sqrt_eq_rpow, Gamma_one_half_eq]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi]

/-- In $d = 2$ dimensions, the unit-sphere surface area is $\Omega_2 = 2\pi$. -/
theorem sphereSurfaceArea_two : sphereSurfaceArea 2 = 2 * Real.pi := by
  rw [sphereSurfaceArea_def]
  norm_num

/-- In $d = 3$ dimensions, the unit-sphere surface area is $\Omega_3 = 4\pi$. -/
theorem sphereSurfaceArea_three : sphereSurfaceArea 3 = 4 * Real.pi := by
  rw [sphereSurfaceArea_def]
  have h32 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h32, rpow_add pi_pos, ← sqrt_eq_rpow, rpow_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi]
  ring

/-! ### Deterministic steady-state radius $\ell_0(d)$ and Bessel mode $F(r)$ -/

private lemma neg_one_lt_half_dim_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (-1 : ℝ) < (d : ℝ) / 2 - 1 := by
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- The deterministic steady-state swarm radius $\ell_0(d)$ is strictly positive for all
$d \ge 1$. -/
theorem besselSteadyRadius_pos {d : ℕ} (hd : 1 ≤ d) : 0 < besselSteadyRadius d :=
  besselJOrderZero_pos (neg_one_lt_half_dim_sub_one hd) le_rfl

/-- By definition, $\ell_0(d)$ is a root of $J_{d/2 - 1}$ for all $d \ge 1$. -/
theorem besselJ_besselSteadyRadius {d : ℕ} (hd : 1 ≤ d) :
    Real.besselJ ((d : ℝ) / 2 - 1) (besselSteadyRadius d) = 0 :=
  besselJ_besselJOrderZero (neg_one_lt_half_dim_sub_one hd) le_rfl

/-- The radial Helmholtz mode $F(r)$ vanishes at the steady-state boundary $r = \ell_0(d)$ for all
$d \ge 1$. -/
theorem besselProfile_besselSteadyRadius {d : ℕ} (hd : 1 ≤ d) :
    besselProfile d (besselSteadyRadius d) = 0 := by
  rw [besselProfile_def]
  simp only [(besselSteadyRadius_pos hd).ne', ↓reduceIte, besselJ_besselSteadyRadius hd, zero_div]

private lemma besselProfile_eq_besselJOrderReduced {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    besselProfile d r =
      (2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * besselJOrderReduced ((d : ℝ) / 2 - 1) (r ^ 2) := by
  rw [besselProfile_def]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      besselJOrderReduced_zero, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev, mul_comm]
    have hν1 : ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 := by ring
    rw [hν1]
  · simp only [hr0, ↓reduceIte]
    rw [besselJ_eq_rpow_mul_besselJOrderReduced]
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [div_rpow hr (by norm_num : (0 : ℝ) ≤ 2), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hrν : r ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
    field_simp [hrν]

private lemma continuousOn_besselProfile_Ici (d : ℕ) :
    ContinuousOn (besselProfile d) (Ici 0) :=
  (continuous_const.mul ((contDiff_besselJOrderReduced _).continuous.comp
    (continuous_pow 2))).continuousOn.congr fun _ hr ↦ besselProfile_eq_besselJOrderReduced hr

/-- The fundamental radial mode $F(r)$ is strictly positive throughout the open ball
$0 \le r < \ell_0(d)$ for every $d \ge 1$. -/
theorem besselProfile_pos_of_lt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < besselSteadyRadius d) : 0 < besselProfile d r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h0 : 0 < besselProfile d 0 := by
    rw [besselProfile_def]
    simp only [↓reduceIte]
    exact inv_pos.mpr (mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos hd_pos))
  by_cases heq : r = 0
  · rwa [heq]
  · by_contra hle
    push Not at hle
    have hcont : ContinuousOn (besselProfile d) (Icc 0 r) :=
      (continuousOn_besselProfile_Ici d).mono (fun _ hx ↦ hx.1)
    obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc' hr0 hcont ⟨hle, h0.le⟩
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hcIcc.1 with rfl | hpos
      · linarith
      · exact hpos
    have hJc : Real.besselJ ((d : ℝ) / 2 - 1) c = 0 := by
      rw [besselProfile_def] at hc0
      simp only [hc_pos.ne', ↓reduceIte] at hc0
      exact (div_eq_zero_iff.mp hc0).resolve_right (rpow_pos_of_pos hc_pos _).ne'
    obtain ⟨m, hm1, hcm⟩ :=
      (besselJ_eq_zero_iff_exists_besselJOrderZero (neg_one_lt_half_dim_sub_one hd) hc_pos).mp hJc
    have hle_m : besselSteadyRadius d ≤ c := by
      rw [hcm, besselSteadyRadius_def]
      exact (strictMono_besselJOrderZero (neg_one_lt_half_dim_sub_one hd)).monotone hm1
    linarith [hcIcc.2]

/-- On $r > 0$, the radial Bessel mode $F(r) = J_{d/2-1}(r)/r^{d/2-1}$ has derivative
$F'(r) = -J_{d/2}(r)/r^{d/2-1}$. -/
theorem hasDerivAt_besselProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselProfile d)
      (-Real.besselJ ((d : ℝ) / 2) r / r ^ ((d : ℝ) / 2 - 1)) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hν1 : ν + 1 = (d : ℝ) / 2 := by simp [ν]
  have hbase := (hasDerivAt_rpow_neg_mul_besselJ ν hr).const_mul ((2 : ℝ) ^ (-ν))
  have hfn_eq :
      besselProfile d =ᶠ[𝓝 r]
        (fun y : ℝ ↦ (2 : ℝ) ^ (-ν) * ((y / 2) ^ (-ν) * Real.besselJ ν y)) := by
    filter_upwards [eventually_gt_nhds hr] with y hy
    rw [besselProfile_def]
    simp only [hy.ne', ↓reduceIte]
    dsimp only [ν]
    rw [div_rpow hy.le (by norm_num : (0 : ℝ) ≤ 2),
      rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_neg hy.le]
    have h2ν : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
    have hyν : y ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hy _).ne'
    field_simp [h2ν, hyν]
  have hval_eq :
      (2 : ℝ) ^ (-ν) * (-(r / 2) ^ (-ν) * Real.besselJ (ν + 1) r) =
        -Real.besselJ ((d : ℝ) / 2) r / r ^ ν := by
    rw [hν1, div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
      rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_neg hr.le]
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
    have hrν : r ^ ν ≠ 0 := (rpow_pos_of_pos hr _).ne'
    field_simp [h2ν, hrν]
  exact (hbase.congr_of_eventuallyEq hfn_eq).congr_deriv hval_eq

/-- Explicit derivative formula $F'(r) = -J_{d/2}(r)/r^{d/2-1}$ for $r > 0$. -/
theorem deriv_besselProfile {d : ℕ} {r : ℝ} (hr : 0 < r) :
    deriv (besselProfile d) r = -Real.besselJ ((d : ℝ) / 2) r / r ^ ((d : ℝ) / 2 - 1) :=
  (hasDerivAt_besselProfile hr).deriv

private lemma besselJ_half_dim_ne_zero_of_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ besselSteadyRadius d) :
    Real.besselJ ((d : ℝ) / 2) r ≠ 0 := by
  intro hJ
  have hd_neg1 : (-1 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨m, hm1, hrm⟩ :=
    (besselJ_eq_zero_iff_exists_besselJOrderZero hd_neg1 hr0).mp hJ
  have hle_m : besselJOrderZero ((d : ℝ) / 2) 1 ≤ r := by
    rw [hrm]
    exact (strictMono_besselJOrderZero hd_neg1).monotone hm1
  have hν_eq : ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 := by ring
  have hlt := (besselJOrderZero_lt_add_one_lt_succ (neg_one_lt_half_dim_sub_one hd) le_rfl).1
  rw [hν_eq, ← besselSteadyRadius_def] at hlt
  linarith

/-- By interlacing of Bessel zeros and positivity of $F$ on $[0, \ell_0)$, $J_{d/2}(r) > 0$
throughout the half-open interval $(0, \ell_0(d)]$. -/
theorem besselJ_half_dim_pos_of_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ besselSteadyRadius d) :
    0 < Real.besselJ ((d : ℝ) / 2) r := by
  set ℓ₀ := besselSteadyRadius d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hhalf_lt : ℓ₀ / 2 < ℓ₀ := half_lt_self hℓ₀
  have hhalf_pos : 0 < ℓ₀ / 2 := half_pos hℓ₀
  have hcont_F : ContinuousOn (besselProfile d) (Icc (ℓ₀ / 2) ℓ₀) :=
    (continuousOn_besselProfile_Ici d).mono (fun _ hx ↦ le_trans hhalf_pos.le hx.1)
  have hderiv_F : ∀ x ∈ Ioo (ℓ₀ / 2) ℓ₀,
      HasDerivAt (besselProfile d)
        (-Real.besselJ ((d : ℝ) / 2) x / x ^ ((d : ℝ) / 2 - 1)) x :=
    fun x hx ↦ hasDerivAt_besselProfile (lt_trans hhalf_pos hx.1)
  obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope (besselProfile d)
    (fun x ↦ -Real.besselJ ((d : ℝ) / 2) x / x ^ ((d : ℝ) / 2 - 1)) hhalf_lt hcont_F hderiv_F
  have hc_pos : 0 < c := lt_trans hhalf_pos hcIoo.1
  have hF_half : 0 < besselProfile d (ℓ₀ / 2) := besselProfile_pos_of_lt hd hhalf_pos.le hhalf_lt
  have hF_end : besselProfile d ℓ₀ = 0 := besselProfile_besselSteadyRadius hd
  have hslope_neg : (besselProfile d ℓ₀ - besselProfile d (ℓ₀ / 2)) / (ℓ₀ - ℓ₀ / 2) < 0 := by
    rw [hF_end]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hJc_pos : 0 < Real.besselJ ((d : ℝ) / 2) c := by
    rw [← hc_eq] at hslope_neg
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ -Real.besselJ ((d : ℝ) / 2) c / c ^ ((d : ℝ) / 2 - 1) :=
      div_nonneg (neg_nonneg.mpr hle) (rpow_pos_of_pos hc_pos _).le
    linarith
  by_contra hJr_le
  push Not at hJr_le
  have hcont_J : ContinuousOn (Real.besselJ ((d : ℝ) / 2)) (Ioi 0) :=
    (contDiffOn_besselJ ((d : ℝ) / 2)).continuousOn
  rcases le_total c r with hcr | hrc
  · obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' hcr
      (hcont_J.mono (fun _ hx ↦ lt_of_lt_of_le hc_pos hx.1)) ⟨hJr_le, hJc_pos.le⟩
    exact besselJ_half_dim_ne_zero_of_mem_Ioc hd (lt_of_lt_of_le hc_pos hzIcc.1)
      (le_trans hzIcc.2 hr) hz0
  · obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hrc
      (hcont_J.mono (fun _ hx ↦ lt_of_lt_of_le hr0 hx.1)) ⟨hJr_le, hJc_pos.le⟩
    exact besselJ_half_dim_ne_zero_of_mem_Ioc hd (lt_of_lt_of_le hr0 hzIcc.1)
      (le_trans hzIcc.2 hcIoo.2.le) hz0

/-- In particular, $J_{d/2}(\ell_0(d)) > 0$ for every $d \ge 1$. -/
theorem besselJ_half_dim_besselSteadyRadius_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d) :=
  besselJ_half_dim_pos_of_mem_Ioc hd (besselSteadyRadius_pos hd) le_rfl

/-- Consequently, $J_{d/2}(\ell_0(d)) \ne 0$, so the normalization denominator of $U(r)$ never
vanishes for $d \ge 1$. -/
theorem besselJ_half_dim_besselSteadyRadius_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d) ≠ 0 :=
  (besselJ_half_dim_besselSteadyRadius_pos hd).ne'

/-! ### Radial Helmholtz equation (Eq. `\ref{Helmholtz}`) -/

private lemma hasDerivAt_besselProfile_explicit {d : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (besselProfile d)
      (deriv (Real.besselJ ((d : ℝ) / 2 - 1)) r * r ^ (-((d : ℝ) / 2 - 1)) +
        Real.besselJ ((d : ℝ) / 2 - 1) r *
          (-((d : ℝ) / 2 - 1) * r ^ (-((d : ℝ) / 2 - 1) - 1))) r := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hJ : HasDerivAt (Real.besselJ ν) (deriv (Real.besselJ ν) r) r :=
    (hasDerivAt_besselJ ν hr).congr_deriv (deriv_besselJ ν hr).symm
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-ν)) (-ν * r ^ (-ν - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hfn_eq : besselProfile d =ᶠ[𝓝 r] (fun x : ℝ ↦ Real.besselJ ν x * x ^ (-ν)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [besselProfile_def]
    simp only [hx.ne', ↓reduceIte]
    rw [rpow_neg hx.le, div_eq_mul_inv]
  exact (hJ.mul hrpow).congr_of_eventuallyEq hfn_eq

private lemma differentiableAt_deriv_besselJ {ν r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (Real.besselJ ν)) r := by
  have hd : DifferentiableAt ℝ
      (fun x : ℝ ↦ (Real.besselJ (ν - 1) x - Real.besselJ (ν + 1) x) / 2) r :=
    (((hasDerivAt_besselJ_div (ν - 1) hr).sub
      (hasDerivAt_besselJ_div (ν + 1) hr)).div_const 2).differentiableAt
  have heq : deriv (Real.besselJ ν) =ᶠ[𝓝 r]
      (fun x : ℝ ↦ (Real.besselJ (ν - 1) x - Real.besselJ (ν + 1) x) / 2) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    exact deriv_besselJ_eq_sub_div ν hx
  exact hd.congr_of_eventuallyEq heq

/-- The fundamental radial Bessel mode $F(r) = J_{d/2-1}(r)/r^{d/2-1}$ satisfies the radial
Helmholtz equation $\nabla_r^2 F(r) + F(r) = 0$ on $r > 0$ (Eq. `\ref{Helmholtz}`). -/
theorem radialLaplacian_besselProfile_add_self {d : ℕ} (_hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    radialLaplacian d (besselProfile d) r + besselProfile d r = 0 := by
  set ν : ℝ := (d : ℝ) / 2 - 1
  have hderiv1 : deriv (besselProfile d) r =
      deriv (Real.besselJ ν) r * r ^ (-ν) +
        Real.besselJ ν r * (-ν * r ^ (-ν - 1)) :=
    (hasDerivAt_besselProfile_explicit hr).deriv
  have hJ' : HasDerivAt (deriv (Real.besselJ ν)) (deriv (deriv (Real.besselJ ν)) r) r :=
    (differentiableAt_deriv_besselJ hr).hasDerivAt
  have hJ : HasDerivAt (Real.besselJ ν) (deriv (Real.besselJ ν) r) r :=
    (hasDerivAt_besselJ ν hr).congr_deriv (deriv_besselJ ν hr).symm
  have hrpow1 : HasDerivAt (fun x : ℝ ↦ x ^ (-ν)) (-ν * r ^ (-ν - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hrpow2 : HasDerivAt (fun x : ℝ ↦ x ^ (-ν - 1)) ((-ν - 1) * r ^ (-ν - 1 - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hfn_eq :
      deriv (besselProfile d) =ᶠ[𝓝 r]
        (fun x : ℝ ↦ deriv (Real.besselJ ν) x * x ^ (-ν) +
          -ν * (Real.besselJ ν x * x ^ (-ν - 1))) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    rw [(hasDerivAt_besselProfile_explicit hx).deriv]
    ring
  have hderiv2 :=
    (((hJ'.mul hrpow1).add ((hJ.mul hrpow2).const_mul (-ν))).congr_of_eventuallyEq hfn_eq).deriv
  have hF_r : besselProfile d r = Real.besselJ ν r * r ^ (-ν) := by
    rw [besselProfile_def]
    simp only [hr.ne', ↓reduceIte]
    rw [rpow_neg hr.le, div_eq_mul_inv]
  have hd_sub : (d : ℝ) - 1 = 2 * ν + 1 := by simp [ν]; ring
  have hrpow_m1 : r ^ (-ν - 1) = r ^ (-ν) * r⁻¹ := by
    rw [sub_eq_add_neg, rpow_add hr, rpow_neg_one]
  have hrpow_m2 : r ^ (-ν - 1 - 1) = r ^ (-ν) * (r ^ 2)⁻¹ := by
    have : -ν - 1 - 1 = -ν + (-2 : ℝ) := by ring
    rw [this, rpow_add hr, rpow_neg hr.le]
    norm_cast
  have hbessel := sq_mul_deriv_deriv_besselJ_add ν hr
  rw [radialLaplacian_def, hderiv2, hderiv1, hF_r, hd_sub, hrpow_m1, hrpow_m2]
  have hr_ne : r ≠ 0 := hr.ne'
  calc
    deriv (deriv (Real.besselJ ν)) r * r ^ (-ν) +
        deriv (Real.besselJ ν) r * (-ν * (r ^ (-ν) * r⁻¹)) +
        -ν * (deriv (Real.besselJ ν) r * (r ^ (-ν) * r⁻¹) +
          Real.besselJ ν r * ((-ν - 1) * (r ^ (-ν) * (r ^ 2)⁻¹))) +
        (2 * ν + 1) / r *
          (deriv (Real.besselJ ν) r * r ^ (-ν) +
            Real.besselJ ν r * (-ν * (r ^ (-ν) * r⁻¹))) +
        Real.besselJ ν r * r ^ (-ν)
      = (r ^ (-ν) * (r ^ 2)⁻¹) *
          (r ^ 2 * deriv (deriv (Real.besselJ ν)) r + r * deriv (Real.besselJ ν) r +
            (r ^ 2 - ν ^ 2) * Real.besselJ ν r) := by
        field_simp [hr_ne]
        ring
    _ = 0 := by rw [hbessel, mul_zero]

/-! ### Radial integration and unit-mass normalization
(Eqs. `\ref{deterministicd}`, `\ref{outside}`) -/

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_iff]
  have hsub : {x | ¬ (x ∈ uIoc a b → f x = g x)} ⊆ {b} := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp, uIoc_of_le hab, mem_Ioc] at hx
    rcases eq_or_lt_of_le hx.1.2 with rfl | hlt
    · exact mem_singleton _
    · exact False.elim (hx.2 (h x ⟨hx.1.1, hlt⟩))
  exact measure_mono_null hsub volume_singleton

/-- Exact radial integral $\int_0^R r^{d-1} F(r)\,dr = R^{d/2} J_{d/2}(R)$ for all $d \ge 1$ and
$R \ge 0$. -/
theorem integral_rpow_mul_besselProfile {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0 : ℝ)..R, r ^ (d - 1) * besselProfile d r =
      R ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) R := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [zero_rpow hd_pos.ne']
  · set g : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) r
    have hcont_g : ContinuousOn g (Icc 0 R) := by
      have hcont_aux :
          Continuous (fun r : ℝ ↦ (r * (r / 2)) ^ ((d : ℝ) / 2) *
            besselJOrderReduced ((d : ℝ) / 2) (r ^ 2)) :=
        ((continuous_id.mul (continuous_id.div_const 2)).rpow_const
          (fun _ ↦ Or.inr hd_pos.le)).mul
          ((contDiff_besselJOrderReduced _).continuous.comp (continuous_pow 2))
      refine hcont_aux.continuousOn.congr fun r hr ↦ ?_
      dsimp only [g]
      rw [besselJ_eq_rpow_mul_besselJOrderReduced, ← mul_assoc,
        mul_rpow hr.1 (div_nonneg hr.1 (by norm_num))]
    have hint_f :
        IntervalIntegrable (fun r ↦ r ^ (d - 1) * besselProfile d r) volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact ((continuous_pow (d - 1)).continuousOn.mul
        ((continuousOn_besselProfile_Ici d).mono
          (fun _ (hx : _ ∈ Icc 0 R) ↦ hx.1))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hderiv_g : ∀ r ∈ Ioo (0 : ℝ) R,
        HasDerivAt g (r ^ (d - 1) * besselProfile d r) r := by
      intro r hr
      have h1 := hasDerivAt_rpow_add_one_mul_besselJ_add_one ((d : ℝ) / 2 - 1) hr.1
      have hν1 : ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 := by ring
      rw [hν1] at h1
      refine h1.congr_deriv ?_
      rw [besselProfile_def]
      simp only [hr.1.ne', ↓reduceIte]
      rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
      have hsub : ((d : ℝ) - 1) - ((d : ℝ) / 2 - 1) = (d : ℝ) / 2 := by ring
      have hrpow : r ^ ((d : ℝ) / 2) = r ^ ((d : ℝ) - 1) / r ^ ((d : ℝ) / 2 - 1) := by
        rw [← rpow_sub hr.1, hsub]
      rw [hrpow, div_mul_eq_mul_div, mul_comm]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont_g hderiv_g hint_f]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [zero_rpow hd_pos.ne', zero_mul]
    rw [hg0, sub_zero]

/-- Evaluating the radial integral of $r^{d-1} F(r)$ over $[0, \ell_0(d)]$ and multiplying by
$\Omega_d$ yields $\Omega_d \ell_0(d)^{d/2} J_{d/2}(\ell_0(d))$. -/
theorem sphereSurfaceArea_mul_integral_besselProfile_eq {d : ℕ} (hd : 1 ≤ d) :
    sphereSurfaceArea d *
        ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r =
      sphereSurfaceArea d * (besselSteadyRadius d) ^ ((d : ℝ) / 2) *
        Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d) := by
  rw [integral_rpow_mul_besselProfile hd (besselSteadyRadius_pos hd).le, mul_assoc]

/-- The radial steady-state density $U(r)$ has exact unit total mass over the $d$-dimensional ball
of radius $\ell_0(d)$ for every $d \ge 1$ (Eq. `\ref{deterministicd}`). -/
theorem integral_steadyStateDensity_eq_one {d : ℕ} (hd : 1 ≤ d) :
    sphereSurfaceArea d *
      ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * steadyStateDensity d r = 1 := by
  set ℓ₀ := besselSteadyRadius d
  set C : ℝ := sphereSurfaceArea d * ℓ₀ ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) ℓ₀
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (sphereSurfaceArea_pos hd) (rpow_pos_of_pos hℓ₀ _))
      (besselJ_half_dim_besselSteadyRadius_pos hd)
  have hcongr :
      ∫ r in (0 : ℝ)..ℓ₀, r ^ (d - 1) * steadyStateDensity d r =
        ∫ r in (0 : ℝ)..ℓ₀, C⁻¹ * (r ^ (d - 1) * besselProfile d r) := by
    refine intervalIntegral_congr_Ioo hℓ₀.le fun r hr ↦ ?_
    rw [steadyStateDensity_def]
    have hlt : r < besselSteadyRadius d := hr.2
    simp only [hlt, ↓reduceIte]
    change r ^ (d - 1) * (besselProfile d r / C) = C⁻¹ * (r ^ (d - 1) * besselProfile d r)
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
    mul_comm (sphereSurfaceArea d) C⁻¹, mul_assoc C⁻¹,
    sphereSurfaceArea_mul_integral_besselProfile_eq hd]
  exact inv_mul_cancel₀ hC_pos.ne'

/-- Outside the steady-state ball ($r \ge \ell_0(d)$), the steady-state density vanishes
identically (Eq. `\ref{outside}`). -/
theorem steadyStateDensity_eq_zero_of_le {d : ℕ} {r : ℝ} (hr : besselSteadyRadius d ≤ r) :
    steadyStateDensity d r = 0 := by
  rw [steadyStateDensity_def]
  simp [not_lt.mpr hr]

/-! ### Explicit specializations for $d = 1, 2, 3$
(Eqs. `\ref{Ux}`, `\ref{outsidex}`, `\ref{d123}`) -/

/-- For $d = 1$ and $r > 0$, $F(r) = \sqrt{2/\pi}\cos r$ (Eq. `\ref{d123}`). -/
theorem besselProfile_one_eq_cos {r : ℝ} (hr : 0 < r) :
    besselProfile 1 r = Real.sqrt (2 / Real.pi) * Real.cos r := by
  rw [besselProfile_def]
  simp only [hr.ne', ↓reduceIte]
  have h12 : ((1 : ℕ) : ℝ) / 2 - 1 = -1 / 2 := by norm_num
  have h12' : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
  rw [h12, besselJ_neg_one_half hr, h12', rpow_neg hr.le, ← sqrt_eq_rpow, div_inv_eq_mul,
    sqrt_div (by norm_num), sqrt_mul pi_pos.le, sqrt_div (by norm_num)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hr' : Real.sqrt r ≠ 0 := (sqrt_pos.mpr hr).ne'
  field_simp [hpi, hr']

/-- At $r = 0$, $F(0) = \sqrt{2/\pi} = \sqrt{2/\pi}\cos 0$ in $d = 1$. -/
theorem besselProfile_one_zero :
    besselProfile 1 0 = Real.sqrt (2 / Real.pi) := by
  rw [besselProfile_def]
  simp only [↓reduceIte]
  norm_num only [Nat.cast_one]
  rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_eq_rpow, Gamma_one_half_eq,
    sqrt_div (by norm_num)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp [hpi]

/-- For $d = 1$ and $r > 0$, the second radial mode is $G(r) = \sqrt{2/\pi}\sin r$. -/
theorem besselSecondProfile_one_eq_sin {r : ℝ} (hr : 0 < r) :
    besselSecondProfile 1 r = Real.sqrt (2 / Real.pi) * Real.sin r := by
  rw [besselSecondProfile_def]
  have h12 : ((1 : ℕ) : ℝ) / 2 - 1 = -1 / 2 := by norm_num
  have h12' : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
  rw [h12, besselY_neg_one_half hr, h12', rpow_neg hr.le, ← sqrt_eq_rpow, div_inv_eq_mul,
    sqrt_div (by norm_num), sqrt_mul pi_pos.le, sqrt_div (by norm_num)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hr' : Real.sqrt r ≠ 0 := (sqrt_pos.mpr hr).ne'
  field_simp [hpi, hr']

/-- In $d = 1$ dimension, the first positive root of $J_{-1/2}$ is $\ell_0(1) = \pi / 2$. -/
theorem besselSteadyRadius_one : besselSteadyRadius 1 = Real.pi / 2 := by
  rw [besselSteadyRadius_def]
  have h12 : ((1 : ℕ) : ℝ) / 2 - 1 = -1 / 2 := by norm_num
  rw [h12]
  have hJ_half_pi : Real.besselJ (-1 / 2) (Real.pi / 2) = 0 := by
    rw [besselJ_neg_one_half pi_div_two_pos, cos_pi_div_two, mul_zero]
  obtain ⟨m, hm1, hpi_m⟩ :=
    (besselJ_eq_zero_iff_exists_besselJOrderZero (by norm_num) pi_div_two_pos).mp hJ_half_pi
  have hle : besselJOrderZero (-1 / 2) 1 ≤ Real.pi / 2 := by
    rw [hpi_m]
    exact (strictMono_besselJOrderZero (by norm_num)).monotone hm1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hr0 : 0 < besselJOrderZero (-1 / 2) 1 := besselJOrderZero_pos (by norm_num) le_rfl
  have hJ0 : Real.besselJ (-1 / 2) (besselJOrderZero (-1 / 2) 1) = 0 :=
    besselJ_besselJOrderZero (by norm_num) le_rfl
  rw [besselJ_neg_one_half hr0] at hJ0
  have hcos0 : Real.cos (besselJOrderZero (-1 / 2) 1) = 0 :=
    (mul_eq_zero.mp hJ0).resolve_left
      (sqrt_pos.mpr (div_pos two_pos (mul_pos pi_pos hr0))).ne'
  have hcos_pos : 0 < Real.cos (besselJOrderZero (-1 / 2) 1) :=
    cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

private lemma half_pi_rpow_half_mul_besselJ_one_half :
    (Real.pi / 2) ^ (((1 : ℕ) : ℝ) / 2) *
        Real.besselJ (((1 : ℕ) : ℝ) / 2) (Real.pi / 2) =
      Real.sqrt (2 / Real.pi) := by
  norm_num only [Nat.cast_one]
  rw [besselJ_one_half pi_div_two_pos, sin_pi_div_two, mul_one, ← sqrt_eq_rpow,
    ← sqrt_mul (div_nonneg pi_pos.le (by norm_num))]
  congr 1
  have hpi : Real.pi ≠ 0 := pi_ne_zero
  field_simp [hpi]

/-- In $d = 1$, the steady-state density on $|x| < \pi/2$ is $U(x) = \frac{1}{2}\cos x$
(Eq. `\ref{Ux}`). -/
theorem steadyStateDensity_one_eq_half_cos {x : ℝ} (hx : |x| < Real.pi / 2) :
    steadyStateDensity 1 |x| = (1 / 2 : ℝ) * Real.cos x := by
  rw [steadyStateDensity_def, besselSteadyRadius_one]
  simp only [hx, ↓reduceIte, sphereSurfaceArea_one]
  rw [mul_assoc 2, half_pi_rpow_half_mul_besselJ_one_half]
  have hF : besselProfile 1 |x| = Real.sqrt (2 / Real.pi) * Real.cos x := by
    rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
    · have hx0 : x = 0 := abs_eq_zero.mp h0.symm
      rw [← h0, besselProfile_one_zero, hx0, cos_zero, mul_one]
    · rw [besselProfile_one_eq_cos hpos, cos_abs]
  rw [hF]
  have hsq : Real.sqrt (2 / Real.pi) ≠ 0 :=
    (sqrt_pos.mpr (div_pos two_pos pi_pos)).ne'
  field_simp [hsq]

/-- In $d = 1$, integrating $U(x) = \frac{1}{2}\cos x$ across $(-\pi/2, \pi/2)$ gives unit total
mass (Eqs. `\ref{Ux}`, `\ref{outsidex}`). -/
theorem integral_steadyStateDensity_one :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), steadyStateDensity 1 |x| = 1 := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [pi_pos]
  rw [intervalIntegral_congr_Ioo hle fun x hx ↦
    steadyStateDensity_one_eq_half_cos (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩),
    intervalIntegral.integral_const_mul, integral_cos]
  have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [hneg, sin_neg, sin_pi_div_two]
  norm_num

/-- For $d = 2$, $F(r) = J_0(r)$ for all $r \in \mathbb{R}$ (Eq. `\ref{d123}`). -/
theorem besselProfile_two_eq_besselJ0 (r : ℝ) :
    besselProfile 2 r = Real.besselJ 0 r := by
  rw [besselProfile_def]
  have h22 : ((2 : ℕ) : ℝ) / 2 - 1 = 0 := by norm_num
  rw [h22]
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · simp only [hr0, ↓reduceIte, rpow_zero, div_one]

/-- For $d = 2$, $G(r) = Y_0(r)$ for all $r \in \mathbb{R}$. -/
theorem besselSecondProfile_two_eq_besselY0 (r : ℝ) :
    besselSecondProfile 2 r = Real.besselY 0 r := by
  rw [besselSecondProfile_def]
  have h22 : ((2 : ℕ) : ℝ) / 2 - 1 = 0 := by norm_num
  rw [h22, rpow_zero, div_one]

/-- For $d = 3$ and $r > 0$, $F(r) = \sqrt{2/\pi}\,(\sin r / r)$ (Eq. `\ref{d123}`). -/
theorem besselProfile_three_eq_sin_div {r : ℝ} (hr : 0 < r) :
    besselProfile 3 r = Real.sqrt (2 / Real.pi) * (Real.sin r / r) := by
  rw [besselProfile_def]
  simp only [hr.ne', ↓reduceIte]
  have h32 : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [h32, besselJ_one_half hr, ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_mul pi_pos.le]
  calc
    Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt r) * Real.sin r / Real.sqrt r
      = (Real.sqrt 2 / Real.sqrt Real.pi) * (Real.sin r / (Real.sqrt r * Real.sqrt r)) := by
          ring
    _ = Real.sqrt (2 / Real.pi) * (Real.sin r / r) := by
          rw [mul_self_sqrt hr.le, sqrt_div (by norm_num)]

/-- For $d = 3$ and $r > 0$, the second radial mode is
$G(r) = -\sqrt{2/\pi}\,(\cos r / r)$. -/
theorem besselSecondProfile_three_eq_neg_cos_div {r : ℝ} (hr : 0 < r) :
    besselSecondProfile 3 r = -Real.sqrt (2 / Real.pi) * (Real.cos r / r) := by
  rw [besselSecondProfile_def]
  have h32 : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [h32, besselY_one_half hr, ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_mul pi_pos.le]
  calc
    -(Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt r)) * Real.cos r / Real.sqrt r
      = -(Real.sqrt 2 / Real.sqrt Real.pi) * (Real.cos r / (Real.sqrt r * Real.sqrt r)) := by
          ring
    _ = -Real.sqrt (2 / Real.pi) * (Real.cos r / r) := by
          rw [mul_self_sqrt hr.le, sqrt_div (by norm_num)]

/-- In $d = 3$ dimensions, the first positive root of $J_{1/2}$ is $\ell_0(3) = \pi$. -/
theorem besselSteadyRadius_three : besselSteadyRadius 3 = Real.pi := by
  rw [besselSteadyRadius_def]
  have h32 : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [h32]
  have hJ_pi : Real.besselJ (1 / 2) Real.pi = 0 := by
    rw [besselJ_one_half pi_pos, sin_pi, mul_zero]
  obtain ⟨m, hm1, hpi_m⟩ :=
    (besselJ_eq_zero_iff_exists_besselJOrderZero (by norm_num) pi_pos).mp hJ_pi
  have hle : besselJOrderZero (1 / 2) 1 ≤ Real.pi := by
    rw [hpi_m]
    exact (strictMono_besselJOrderZero (by norm_num)).monotone hm1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hr0 : 0 < besselJOrderZero (1 / 2) 1 := besselJOrderZero_pos (by norm_num) le_rfl
  have hJ0 : Real.besselJ (1 / 2) (besselJOrderZero (1 / 2) 1) = 0 :=
    besselJ_besselJOrderZero (by norm_num) le_rfl
  rw [besselJ_one_half hr0] at hJ0
  have hsin0 : Real.sin (besselJOrderZero (1 / 2) 1) = 0 :=
    (mul_eq_zero.mp hJ0).resolve_left
      (sqrt_pos.mpr (div_pos two_pos (mul_pos pi_pos hr0))).ne'
  have hsin_pos : 0 < Real.sin (besselJOrderZero (1 / 2) 1) :=
    sin_pos_of_mem_Ioo ⟨hr0, hlt⟩
  linarith

end Papers.arxiv_2012_12096

end
