module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.DiskSpace.RadialLipschitz
public import Papers.arxiv_2012_06963.MoebiusInversion
public import Papers.arxiv_2012_06963.Sampling
public import Papers.arxiv_2012_06963.WintnerAFT

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Analytic Functions and Hardy Space $H^1$ Arithmetic Fourier Transform

This module formalizes Section 5 and the first proof of Theorem 6 in Section 6 of Joel L. Schiff,
"The Arithmetic Fourier Transform" (`main.tex`, lines 408–559,
`arXiv:2012.06963`), in Lean with standard Lean axioms:

1. **Analytic functions on the closed unit disk**: proves the Cauchy mean-value identity
   `(2π)⁻¹ ∫_0^{2π} f(e^{iθ}) dθ = f(0)`, establishes Cauchy geometric bounds giving
   `∑_{k=1}^∞ k ‖c_k‖ < ∞`, proves equidistant circle-average harmonic decimation via
   `lemma1_sum_roots_of_unity`, and deduces the AFT Taylor-coefficient formula via
   `theorem1_moebius_inversion` (`theorem5_analytic_closed_disk_aft_series`,
   `theorem5_analytic_closed_disk_aft`, and `theorem5_analytic_closed_disk_aft_tsum`).
2. **Open unit disk and Z-transform corollaries**: deduces the radius-`r` (`0 < r < 1`) AFT
   formula on `Metric.ball 0 1` (`corollary1_analytic_open_disk_aft_series`,
   `corollary1_analytic_open_disk_aft`, and `corollary1_analytic_open_disk_aft_tsum`) and the
   Z-transform formula for `X(z) = ∑_{j=1}^∞ c_j z^{-j}` convergent on `‖z‖ > r` with `r < 1`
   (`corollary2_z_transform_aft` and `corollary2_z_transform_aft_tsum`).
3. **Hardy space $H^1$ AFT via Bruns's cosine formula**: translates Bruns's cosine formula to
   `2π`-periodic functions on the unit circle (`bruns_cosine_unit_circle`), connects
   `Complex.DiskHardySpace 1` Taylor coefficients to real and imaginary boundary cosine
   coefficients using vanishing of negative Fourier modes
   (`taylorCoeffCLM_eq_fourierCosCoeff_re_add_im`), and proves the Hardy $H^1$ AFT theorem via
   real and imaginary parts (`theorem6_hardy_one_aft` and `theorem6_hardy_one_aft_angular`).

The Section 6 Corollary 3 truncation error bounds are formalized in
`Papers.arxiv_2012_06963.HardyErrorBounds`, and the Hardy–Littlewood radial Lipschitz second
proof, shifted-Fourier-spectrum remark, and joint intended-domain witness are formalized in
`Papers.arxiv_2012_06963.RadialHardyAFT`.

## Main declarations

- `Papers.arxiv_2012_06963.analyticTaylorCoeff`,
  `Papers.arxiv_2012_06963.circleAngularAvg`: Taylor coefficients at `0` and angular circle
  averages.
- `Papers.arxiv_2012_06963.theorem5_analytic_closed_disk_aft_series`,
  `Papers.arxiv_2012_06963.theorem5_analytic_closed_disk_aft`,
  `Papers.arxiv_2012_06963.theorem5_analytic_closed_disk_aft_tsum`: closed-unit-disk analytic AFT.
- `Papers.arxiv_2012_06963.corollary1_analytic_open_disk_aft_series`,
  `Papers.arxiv_2012_06963.corollary1_analytic_open_disk_aft`,
  `Papers.arxiv_2012_06963.corollary1_analytic_open_disk_aft_tsum`: open-unit-disk radius-`r` AFT.
- `Papers.arxiv_2012_06963.corollary2_z_transform_aft`,
  `Papers.arxiv_2012_06963.corollary2_z_transform_aft_tsum`: Z-transform AFT.
- `Papers.arxiv_2012_06963.bruns_cosine_unit_circle`,
  `Papers.arxiv_2012_06963.taylorCoeffCLM_eq_fourierCosCoeff_re_add_im`,
  `Papers.arxiv_2012_06963.theorem6_hardy_one_aft`,
  `Papers.arxiv_2012_06963.theorem6_hardy_one_aft_angular`: Hardy $H^1$ AFT via Bruns's cosine
  formula.

## Source correspondence

- `main.tex` (`arXiv:2012.06963`):
  - Section 5, Theorem 5 and eqs. (8)–(9) (lines 408–475): `cauchy_mean_value_unit_circle`,
    `hasSum_circleAngularAvg_analytic`, `theorem5_analytic_closed_disk_aft_series`,
    `theorem5_analytic_closed_disk_aft`, `theorem5_analytic_closed_disk_aft_tsum`.
  - Section 5, Corollary 1 and eq. (10) (lines 477–485):
    `corollary1_analytic_open_disk_aft_series`, `corollary1_analytic_open_disk_aft`,
    `corollary1_analytic_open_disk_aft_tsum`.
  - Section 5, Corollary 2 and eq. (11) (lines 486–499): `corollary2_z_transform_aft`,
    `corollary2_z_transform_aft_tsum`.
  - Section 6, eq. (12) and Theorem 6 first proof (lines 508–559): `bruns_cosine_unit_circle`,
    `taylorCoeffCLM_eq_fourierCosCoeff_re_add_im`, `theorem6_hardy_one_aft`,
    `theorem6_hardy_one_aft_angular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Set Topology PolydiscHardyCore
open scoped ArithmeticFunction.Moebius ENNReal NNReal

/-- Local `Fact (1 ≤ (1 : ℝ))` instance for `Complex.DiskHardySpace 1` inside this paper
namespace. -/
local instance instFactOneLeOneReal : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

/-! ### Section 5: Analytic Functions on the Closed and Open Unit Disks -/

/-- Canonical `n`-th Taylor coefficient `(n!)⁻¹ * iteratedDeriv n f 0` of `f : ℂ → ℂ` at `0`. -/
noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0

/-- Unapplied definitional formula for `analyticTaylorCoeff`. -/
theorem analyticTaylorCoeff_def (f : ℂ → ℂ) :
    analyticTaylorCoeff f = fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := by
  rfl

/-- Pointwise formula for `analyticTaylorCoeff`. -/
@[simp, grind =]
theorem analyticTaylorCoeff_apply (f : ℂ → ℂ) (n : ℕ) :
    analyticTaylorCoeff f n = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 := by
  rfl

/-- Equidistant angular circle average `f_n(θ) = n⁻¹ ∑_{m=1}^n f(e^{i(θ + 2π m / n)})` from the
proof of Theorem 5. -/
noncomputable def circleAngularAvg (f : ℂ → ℂ) (n : ℕ) (θ : ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
    f (Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))))

/-- Unapplied definitional formula for `circleAngularAvg`. -/
theorem circleAngularAvg_def (f : ℂ → ℂ) (n : ℕ) :
    circleAngularAvg f n = fun θ : ℝ ↦
      (n : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
        f (Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ)))) := by
  rfl

/-- Pointwise formula for `circleAngularAvg`. -/
@[simp, grind =]
theorem circleAngularAvg_apply (f : ℂ → ℂ) (n : ℕ) (θ : ℝ) :
    circleAngularAvg f n θ = (n : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 n,
      f (Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ)))) := by
  rfl

/-- At `θ = 0`, `circleAngularAvg` matches `samplingAvgC` applied to `t ↦ f (exp (2π i t))`. -/
theorem circleAngularAvg_zero_eq_samplingAvgC (f : ℂ → ℂ) (n : ℕ) :
    circleAngularAvg f n 0 =
      samplingAvgC (fun t : ℝ ↦ f (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) n 0 := by
  rw [circleAngularAvg_apply, samplingAvgC_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  push_cast
  ring

/-- Cauchy mean-value normalization identity: for `f` holomorphic on `Metric.ball (0 : ℂ) R` with
`1 < R`, the angular mean `(2π)⁻¹ ∫_0^{2π} f(e^{iθ}) dθ` equals `f 0`. -/
theorem cauchy_mean_value_unit_circle {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * (θ : ℂ)))) =
      f 0 := by
  have hdiff_cl : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) 1) :=
    hf.mono (Metric.closedBall_subset_ball hR)
  have hci := hdiff_cl.circleIntegral_sub_inv_smul (mem_ball_self zero_lt_one)
  simp only [sub_zero, smul_eq_mul] at hci
  rw [circleIntegral] at hci
  have hint_eq :
      (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 1) θ • ((circleMap 0 1 θ)⁻¹ * f (circleMap 0 1 θ))) =
        Complex.I * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hexp_comm : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    calc
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
            ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * f (Complex.exp ((θ : ℂ) * Complex.I)))
        = Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) * f (Complex.exp (Complex.I * (θ : ℂ))) := by
            rw [hexp_comm]; ring
      _ = Complex.I * f (Complex.exp (Complex.I * (θ : ℂ))) := by
            rw [mul_inv_cancel₀ hne, mul_one]
  rw [hint_eq] at hci
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  apply mul_left_cancel₀ h2pi
  calc
    (2 * (Real.pi : ℂ)) * (Complex.I *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * (θ : ℂ)))))
      = ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) *
          (Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * (θ : ℂ)))) := by
          ring
    _ = 2 * (Real.pi : ℂ) * Complex.I * f 0 := by rw [mul_inv_cancel₀ h2pi, one_mul, hci]
    _ = (2 * (Real.pi : ℂ)) * (Complex.I * f 0) := by ring

/-- Cauchy geometric bound on the Taylor coefficients of a function holomorphic on
`Metric.ball (0 : ℂ) R` (`1 < R`): on any intermediate radius `1 < r₁ < R`, there exists `M ≥ 0`
such that `‖analyticTaylorCoeff f k‖ ≤ M * r₁⁻¹ ^ k` for all `k : ℕ`. -/
theorem exists_cauchy_bound_analyticTaylorCoeff {f : ℂ → ℂ} {R r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖analyticTaylorCoeff f k‖ ≤ M * r₁⁻¹ ^ k := by
  have hdiff_cl : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r₁) :=
    hf.mono (Metric.closedBall_subset_ball hr₁_lt)
  have hcont_sph : ContinuousOn (fun z : ℂ ↦ ‖f z‖) (Metric.sphere (0 : ℂ) r₁) :=
    (hdiff_cl.continuousOn.mono Metric.sphere_subset_closedBall).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) r₁).exists_bound_of_continuousOn hcont_sph
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  refine ⟨M, hM_nn, fun k ↦ ?_⟩
  have hci := hdiff_cl.circleIntegral_one_div_sub_pow_smul k (mem_ball_self hr₁_pos)
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r₁,
      ‖(1 / (z - 0) ^ (k + 1)) • f z‖ ≤ r₁⁻¹ ^ (k + 1) * M := fun z hz ↦ by
    have hzr : ‖z‖ = r₁ := mem_sphere_zero_iff_norm.mp hz
    have hfz : ‖f z‖ ≤ M := by
      have h1 := hM₀ z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M₀ 0)
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzr, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hfz (pow_nonneg (inv_nonneg.mpr hr₁_pos.le) _)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const hr₁_pos.le hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : analyticTaylorCoeff f k =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, r₁), (1 / (z - 0) ^ (k + 1)) • f z := by
    rw [analyticTaylorCoeff_apply,
      show ∮ z in C(0, r₁), (1 / (z - 0) ^ (k + 1)) • f z =
          ((2 * (Real.pi : ℂ) * Complex.I) / (k.factorial : ℂ)) * iteratedDeriv k f 0 by
        simpa [smul_eq_mul] using hci]
    field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc
    (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r₁), (1 / (z - 0) ^ (k + 1)) • f z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r₁ * (r₁⁻¹ ^ (k + 1) * M)) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M * r₁⁻¹ ^ k := by
        rw [pow_succ]
        field_simp [Real.two_pi_pos.ne', hr₁_pos.ne']

/-- If `∑_{j=0}^∞ c_j z^j` converges on `Metric.ball (0 : ℂ) R` with `1 < R`, then
`∑_{k=1}^∞ k ‖c_k‖ < ∞`. -/
theorem summable_mul_norm_of_hasSum_ball {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hser : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z)) :
    Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖) := by
  let r₁ : ℝ := (1 + min R 2) / 2
  have hmin : 1 < min R 2 := lt_min hR one_lt_two
  have hr₁_gt1 : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_ltR : r₁ < R := by
    dsimp only [r₁]
    have hle : min R 2 ≤ R := min_le_left R 2
    linarith
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  have hmem : (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
    exact hr₁_ltR
  have htend : Tendsto (fun j : ℕ ↦ ‖c j * (r₁ : ℂ) ^ j‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hser (r₁ : ℂ) hmem).summable.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hgeom : Summable (fun j : ℕ ↦ (j : ℝ) * (r₁⁻¹) ^ j) := by
    have hlt1 : ‖r₁⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
      exact inv_lt_one_of_one_lt₀ hr₁_gt1
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hlt1
  have hnat : Summable (fun j : ℕ ↦ (j : ℝ) * ‖c j‖) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_nat_add_iff N₀).mpr hgeom)
    have h1 := hN₀ (j + N₀) (Nat.le_add_left N₀ j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le] at h1
    have hck : ‖c (j + N₀)‖ ≤ r₁⁻¹ ^ (j + N₀) := by
      rw [inv_pow]
      simpa only [one_mul] using (le_mul_inv_iff₀ (pow_pos hr₁_pos (j + N₀))).mpr h1.le
    exact mul_le_mul_of_nonneg_left hck (Nat.cast_nonneg _)
  exact hnat.comp_injective PNat.coe_injective

/-- Harmonic decimation of equidistant angular averages on the unit circle (lines 436–454 of
`main.tex`): if `f(z) = ∑_{j=1}^∞ c_j z^j` on `Metric.ball 0 R` (`1 < R`), then for every
`n : ℕ+` and `θ : ℝ`,
`HasSum (fun k : ℕ+ ↦ c (k * n) * exp (I * (k * n) * θ)) (circleAngularAvg f n θ)`. -/
theorem hasSum_circleAngularAvg_analytic {c : ℕ+ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hser : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun j : ℕ+ ↦ c j * z ^ (j : ℕ)) (f z))
    (n : ℕ+) (θ : ℝ) :
    HasSum (fun k : ℕ+ ↦
      c (k * n) * Complex.exp (Complex.I * (((k * n : ℕ+) : ℕ) : ℂ) * (θ : ℂ)))
      (circleAngularAvg f n θ) := by
  have hpt : ∀ m : ℕ,
      HasSum (fun j : ℕ+ ↦
        c j * Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))) ^ (j : ℕ))
        (f (Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))))) :=
    fun m ↦ hser _ <| by
      rw [mem_ball_zero_iff]
      have hexp : Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ)) =
          ((θ + 2 * Real.pi * (m : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
      exact hR
  have hfin : HasSum
      (fun j : ℕ+ ↦ ((n : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 (n : ℕ),
        c j * Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))) ^ (j : ℕ))
      (circleAngularAvg f n θ) := by
    rw [circleAngularAvg_apply]
    exact (hasSum_sum fun m _ ↦ hpt m).mul_left (((n : ℕ) : ℂ)⁻¹)
  have hterm : ∀ j : ℕ+,
      ((n : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 (n : ℕ),
          c j * Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))) ^ (j : ℕ) =
        if (n : ℕ) ∣ (j : ℕ) then
          c j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))
        else 0 := fun j ↦ by
    have hpow : ∀ m : ℕ,
        c j * Complex.exp (Complex.I * ((θ : ℂ) + 2 * Real.pi * (m : ℂ) / (n : ℂ))) ^ (j : ℕ) =
          (c j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))) *
            Complex.exp (Complex.I * ((j : ℕ) : ℂ) *
              (2 * Real.pi * (m : ℂ) / ((n : ℕ) : ℂ))) := fun m ↦ by
      rw [← Complex.exp_nat_mul,
        show ((j : ℕ) : ℂ) * (Complex.I * ((θ : ℂ) + 2 * (Real.pi : ℂ) * (m : ℂ) / (n : ℂ))) =
            Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ) +
              Complex.I * ((j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * (m : ℂ) / (n : ℂ)) by ring,
        Complex.exp_add]
      ring
    simp_rw [hpow, ← Finset.mul_sum]
    have hroots := lemma1_sum_roots_of_unity_nat (n := (n : ℕ)) n.2 (j : ℕ)
    rw [hroots]
    have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.2.ne'
    split_ifs with hdvd
    · field_simp [hn0]
    · simp
  simp_rw [hterm] at hfin
  let ι : ℕ+ → ℕ+ := fun k ↦ k * n
  have hι_inj : Function.Injective ι := mul_left_injective n
  have hsupp : ∀ j : ℕ+, j ∉ Set.range ι →
      (if (n : ℕ) ∣ (j : ℕ) then
        c j * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))
      else 0) = 0 := fun j hj ↦ by
    rw [ite_eq_right_iff.mpr]
    rintro ⟨k, hk⟩
    exfalso
    apply hj
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk
    · refine ⟨⟨k, Nat.pos_of_ne_zero hk0⟩, Subtype.ext ?_⟩
      change k * (n : ℕ) = (j : ℕ)
      rw [mul_comm, ← hk]
  have hcomp := (Function.Injective.hasSum_iff hι_inj hsupp).mpr hfin
  dsimp only [Function.comp_def] at hcomp
  refine hcomp.congr_fun fun k ↦ ?_
  have hdvd : (n : ℕ) ∣ ((k * n : ℕ+) : ℕ) := ⟨(k : ℕ), mul_comm _ _⟩
  simp only [ι, hdvd, ↓reduceIte]

/-- **Theorem 5 (power-series form, lines 419–472 of `main.tex`)**: if `1 < R` and
`f(z) = ∑_{j=1}^∞ c_j z^j` on `Metric.ball (0 : ℂ) R`, then every Taylor coefficient `c_n`
(`n : ℕ+`) is given by the Arithmetic Fourier Transform on the unit circle. -/
theorem theorem5_analytic_closed_disk_aft_series {c : ℕ+ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hser : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun j : ℕ+ ↦ c j * z ^ (j : ℕ)) (f z))
    (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          f (Complex.exp (Complex.I *
            (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))))
      (c n) := by
  let c₀ : ℕ → ℂ := fun j ↦ if hj : 0 < j then c ⟨j, hj⟩ else 0
  have hc₀_pnat : ∀ j : ℕ+, c₀ (j : ℕ) = c j := fun ⟨j, hj⟩ ↦ by simp [c₀, hj]
  have hser₀ : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun j : ℕ ↦ c₀ j * z ^ j) (f z) := by
    intro z hz
    have hp : HasSum (fun j : ℕ+ ↦ c₀ (j : ℕ) * z ^ (j : ℕ)) (f z) :=
      (hser z hz).congr_fun fun j ↦ by rw [hc₀_pnat]
    rw [hasSum_pnat_iff (f := fun j : ℕ ↦ c₀ j * z ^ j)] at hp
    simpa [c₀] using hp
  have hc_sum : Summable (fun k : ℕ+ ↦ (k : ℝ) * ‖c k‖) := by
    refine (summable_mul_norm_of_hasSum_ball hR hser₀).congr fun k ↦ ?_
    rw [hc₀_pnat]
  have hb : ∀ q : ℕ+, HasSum (fun k : ℕ+ ↦ c (k * q)) (circleAngularAvg f (q : ℕ) 0) := by
    intro q
    refine (hasSum_circleAngularAvg_analytic hR hser q 0).congr_fun fun k ↦ ?_
    simp
  have hinv := theorem1_moebius_inversion hc_sum hb n
  refine hinv.congr_fun fun k ↦ ?_
  rw [PNat.mul_coe, circleAngularAvg_apply]
  push_cast
  simp only [zero_add]
  ring

/-- **Theorem 5 (`DifferentiableOn` form, lines 419–472 of `main.tex`)**: if `1 < R`, `f : ℂ → ℂ`
is holomorphic on `Metric.ball (0 : ℂ) R`, and `f 0 = 0`, then for every `n : ℕ+` the `n`-th Taylor
coefficient `analyticTaylorCoeff f n` is given by the Arithmetic Fourier Transform on `|z| = 1`. -/
theorem theorem5_analytic_closed_disk_aft {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hf0 : f 0 = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          f (Complex.exp (Complex.I *
            (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))))
      (analyticTaylorCoeff f (n : ℕ)) := by
  have hser : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun j : ℕ+ ↦ analyticTaylorCoeff f (j : ℕ) * z ^ (j : ℕ)) (f z) := by
    intro z hz
    rw [hasSum_pnat_iff (f := fun j : ℕ ↦ analyticTaylorCoeff f j * z ^ j)]
    have ht : HasSum (fun j : ℕ ↦ analyticTaylorCoeff f j * z ^ j) (f z) :=
      (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun j ↦ by
        rw [analyticTaylorCoeff_apply, sub_zero, smul_eq_mul, smul_eq_mul]
        ring
    simpa [analyticTaylorCoeff_apply, hf0] using ht
  exact theorem5_analytic_closed_disk_aft_series hR hser n

/-- Closed-form `tsum` statement of Theorem 5. -/
theorem theorem5_analytic_closed_disk_aft_tsum {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (hf0 : f 0 = 0) (n : ℕ+) :
    analyticTaylorCoeff f (n : ℕ) =
      ∑' k : ℕ+,
        ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
            f (Complex.exp (Complex.I *
              (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))) :=
  (theorem5_analytic_closed_disk_aft hR hf hf0 n).tsum_eq.symm

/-- **Corollary 1 (power-series form, lines 477–485 of `main.tex`)**: if `f(z) = ∑_{j=1}^∞ c_j z^j`
on the open unit disk `Metric.ball (0 : ℂ) 1`, then for every radius `0 < r < 1` and `n : ℕ+`,
`c_n = r^{-n} ∑_{k=1}^∞ (μ(k) / (k n)) ∑_{m=1}^{k n} f(r e^{i 2π m / (k n)})`. -/
theorem corollary1_analytic_open_disk_aft_series {c : ℕ+ → ℂ} {f : ℂ → ℂ}
    (hser : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j : ℕ+ ↦ c j * z ^ (j : ℕ)) (f z))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((r : ℂ)⁻¹ ^ (n : ℕ)) *
        (((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
            f ((r : ℂ) * Complex.exp (Complex.I *
              (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ)))))))
      (c n) := by
  have hr_inv_gt1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hser_dil : ∀ z ∈ Metric.ball (0 : ℂ) r⁻¹,
      HasSum (fun j : ℕ+ ↦ (c j * (r : ℂ) ^ (j : ℕ)) * z ^ (j : ℕ)) (f ((r : ℂ) * z)) := by
    intro z hz
    have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hz_lt : ‖z‖ < r⁻¹ := mem_ball_zero_iff.mp hz
      exact (mul_lt_mul_of_pos_left hz_lt hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
    refine (hser ((r : ℂ) * z) hrz).congr_fun fun j ↦ ?_
    rw [mul_pow]
    ring
  have h5 := theorem5_analytic_closed_disk_aft_series hr_inv_gt1 hser_dil n
  have hscaled := h5.mul_left ((r : ℂ)⁻¹ ^ (n : ℕ))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hrhs : ((r : ℂ)⁻¹ ^ (n : ℕ)) * (c n * (r : ℂ) ^ (n : ℕ)) = c n := by
    rw [inv_pow]
    field_simp [pow_ne_zero (n : ℕ) hr_ne]
  rwa [hrhs] at hscaled

/-- **Corollary 1 (`DifferentiableOn` form, lines 477–485 of `main.tex`)**: if `f : ℂ → ℂ` is
holomorphic on the open unit disk `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, then for every
`0 < r < 1` and `n : ℕ+`, `analyticTaylorCoeff f n` is recovered by the radius-`r` AFT series. -/
theorem corollary1_analytic_open_disk_aft {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((r : ℂ)⁻¹ ^ (n : ℕ)) *
        (((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
            f ((r : ℂ) * Complex.exp (Complex.I *
              (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ)))))))
      (analyticTaylorCoeff f (n : ℕ)) := by
  have hser : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ+ ↦ analyticTaylorCoeff f (j : ℕ) * z ^ (j : ℕ)) (f z) := by
    intro z hz
    rw [hasSum_pnat_iff (f := fun j : ℕ ↦ analyticTaylorCoeff f j * z ^ j)]
    have ht : HasSum (fun j : ℕ ↦ analyticTaylorCoeff f j * z ^ j) (f z) :=
      (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun j ↦ by
        rw [analyticTaylorCoeff_apply, sub_zero, smul_eq_mul, smul_eq_mul]
        ring
    simpa [analyticTaylorCoeff_apply, hf0] using ht
  exact corollary1_analytic_open_disk_aft_series hser hr0 hr1 n

/-- Closed-form `tsum` statement of Corollary 1 matching eq. (10) in `main.tex`. -/
theorem corollary1_analytic_open_disk_aft_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ+) :
    analyticTaylorCoeff f (n : ℕ) =
      ((r : ℂ)⁻¹ ^ (n : ℕ)) *
        ∑' k : ℕ+,
          ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
              f ((r : ℂ) * Complex.exp (Complex.I *
                (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))) := by
  have h1 := corollary1_analytic_open_disk_aft hf hf0 hr0 hr1 n
  have hinner : HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          f ((r : ℂ) * Complex.exp (Complex.I *
            (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))))
      (((r : ℂ) ^ (n : ℕ)) * analyticTaylorCoeff f (n : ℕ)) := by
    refine (h1.mul_left ((r : ℂ) ^ (n : ℕ))).congr_fun fun k ↦ ?_
    have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hr0c), one_mul]
  rw [hinner.tsum_eq, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')), one_mul]

/-- **Corollary 2 (Z-transform AFT, lines 486–499 of `main.tex`)**: if `X(z) = ∑_{j=1}^∞ c_j z^{-j}`
converges for `‖z‖ > r` with `r < 1`, then for every `n : ℕ+`, `c_n` is given by the AFT sampled
at `e^{-i (2π m / (k n))}`, deduced via `w = z⁻¹` and Theorem 5. -/
theorem corollary2_z_transform_aft {c : ℕ+ → ℂ} {X : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hX : ∀ z : ℂ, r < ‖z‖ → HasSum (fun j : ℕ+ ↦ c j * z ^ (-(j : ℤ))) (X z))
    (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          X (Complex.exp (-Complex.I *
            (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))))
      (c n) := by
  let r₀ : ℝ := max r (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 2))
  have hr₀_lt1 : r₀ < 1 := max_lt hr (by norm_num)
  have hR : 1 < r₀⁻¹ := (one_lt_inv₀ hr₀_pos).mpr hr₀_lt1
  let f : ℂ → ℂ := fun w ↦ if w = 0 then 0 else X w⁻¹
  have hser : ∀ w ∈ Metric.ball (0 : ℂ) r₀⁻¹,
      HasSum (fun j : ℕ+ ↦ c j * w ^ (j : ℕ)) (f w) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp only [f, ↓reduceIte]
      have hzero : (fun j : ℕ+ ↦ c j * (0 : ℂ) ^ (j : ℕ)) = 0 :=
        funext fun j ↦ by simp
      rw [hzero]
      exact hasSum_zero
    · simp only [f, hw0, ↓reduceIte]
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < r₀⁻¹ := mem_ball_zero_iff.mp hw
      have hwinv_gt : r < ‖w⁻¹‖ := by
        rw [norm_inv]
        have hgt0 : r₀ < ‖w‖⁻¹ := (lt_inv_comm₀ hr₀_pos hw_norm_pos).mpr hw_lt
        exact (le_max_left r (1 / 2)).trans_lt hgt0
      refine (hX w⁻¹ hwinv_gt).congr_fun fun j ↦ ?_
      rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
  refine (theorem5_analytic_closed_disk_aft_series hR hser n).congr_fun fun k ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hne : Complex.exp (Complex.I *
      (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ)))) ≠ 0 :=
    Complex.exp_ne_zero _
  simp only [f, hne, ↓reduceIte, ← Complex.exp_neg, neg_mul]

/-- Closed-form `tsum` statement of Corollary 2 matching eq. (11) in `main.tex`. -/
theorem corollary2_z_transform_aft_tsum {c : ℕ+ → ℂ} {X : ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hX : ∀ z : ℂ, r < ‖z‖ → HasSum (fun j : ℕ+ ↦ c j * z ^ (-(j : ℤ))) (X z))
    (n : ℕ+) :
    c n =
      ∑' k : ℕ+,
        ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
            X (Complex.exp (-Complex.I *
              (2 * Real.pi * (m : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))))) :=
  (corollary2_z_transform_aft hr hX n).tsum_eq.symm

/-! ### Section 6: Hardy Space $H^1$, First Proof of Theorem 6, and Corollary 3 -/

/-- **Equation (12) (`2π`-periodic Bruns cosine formula, lines 514–520 of `main.tex`)**: for a
`2π`-periodic differentiable real function `g : ℝ → ℝ` with `C`-Lipschitz derivative (`0 ≤ C`) and
zero integral on `[0, 2π]`, the `n`-th Fourier cosine coefficient `π⁻¹ ∫_0^{2π} g(θ) cos(n θ) dθ`
equals the unit-circle AFT series `∑_{k=1}^∞ (μ(k) / (k n)) ∑_{m=1}^{k n} g(2π m / (k n))`. -/
theorem bruns_cosine_unit_circle {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) (hg : Differentiable ℝ g) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ θ₁ θ₂ : ℝ, |deriv g θ₁ - deriv g θ₂| ≤ C * |θ₁ - θ₂|)
    (hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          g (2 * Real.pi * (m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
      (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.cos ((n : ℝ) * θ)) := by
  let f : ℝ → ℝ := fun t ↦ g (2 * Real.pi * t)
  have hf_per : Function.Periodic f 1 := fun t ↦ by
    dsimp only [f]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
    exact hper (2 * Real.pi * t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (2 * Real.pi * deriv g (2 * Real.pi * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact ((hg (2 * Real.pi * t)).hasDerivAt.comp t hlin).congr_deriv (by ring)
  have hf_diff : Differentiable ℝ f := fun t ↦ (hf_deriv t).differentiableAt
  have hf_lip : ∀ x y : ℝ, |deriv f x - deriv f y| ≤ ((2 * Real.pi) ^ 2 * C) * |x - y| := by
    intro x y
    rw [(hf_deriv x).deriv, (hf_deriv y).deriv, ← mul_sub, abs_mul,
      abs_of_pos Real.two_pi_pos]
    calc
      2 * Real.pi * |deriv g (2 * Real.pi * x) - deriv g (2 * Real.pi * y)|
        ≤ 2 * Real.pi * (C * |2 * Real.pi * x - 2 * Real.pi * y|) :=
          mul_le_mul_of_nonneg_left (hLip _ _) Real.two_pi_pos.le
      _ = ((2 * Real.pi) ^ 2 * C) * |x - y| := by
          rw [show 2 * Real.pi * x - 2 * Real.pi * y = (2 * Real.pi) * (x - y) by ring,
            abs_mul, abs_of_pos Real.two_pi_pos]
          ring
  have hf_zero : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := (1 : ℝ))
      Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    dsimp only [f]
    rw [hcomp, hzero, mul_zero]
  have hbruns := bruns_cosine_aft hf_per hf_diff (by positivity) hf_lip hf_zero n
  have hcos_eq : fourierCosCoeff f (n : ℕ) =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Real.cos ((n : ℝ) * θ) := by
    rw [fourierCosCoeff_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ g θ * Real.cos ((n : ℝ) * θ)) (a := (0 : ℝ)) (b := (1 : ℝ))
      Real.two_pi_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hcongr :
        (∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (n : ℝ) * t)) =
          ∫ t in (0 : ℝ)..1, g (2 * Real.pi * t) * Real.cos ((n : ℝ) * (2 * Real.pi * t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [f]
        congr 2
        ring
    rw [hcongr, hcomp]
    field_simp [Real.pi_ne_zero]
  rw [hcos_eq] at hbruns
  refine hbruns.congr_fun fun k ↦ ?_
  rw [samplingAvg_def]
  dsimp only [f]
  push_cast
  simp only [zero_add]
  have heq_sum :
      ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          g (2 * Real.pi * ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ)))) =
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          g (2 * Real.pi * (m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_div_assoc]
  rw [heq_sum]
  ring

private lemma fourierCoeff_periodic_lift_eq_intervalIntegral {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (k : ℤ) :
    fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) k =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral _ k 0]
  simp only [zero_add, one_div, inv_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Function.Periodic.lift_coe, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 2
  push_cast
  ring

/-- Equivalence between `taylorCoeffCLM 1 0 f = 0` and `∫ t in 0..1, F t = 0` for the boundary
trace `F` of `f : Complex.DiskHardySpace 1`. -/
theorem taylorCoeffCLM_zero_eq_integral_boundary {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) :
    Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = ∫ t in (0 : ℝ)..1, F t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcongr := fourierCoeff_congr_ae (T := 1) (by simpa only [unitCircleMeasure_def] using hb)
  have h0 := congrFun hcongr 0
  have hfc := Complex.DiskHardySpace.fourierCoeff_boundaryLp_nat 1 0 f
  simp only [Nat.cast_zero] at hfc
  rw [hfc, fourierCoeff_periodic_lift_eq_intervalIntegral hper 0] at h0
  have hint_congr :
      (∫ t in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ)) * F t) =
        ∫ t in (0 : ℝ)..1, F t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  exact h0.trans hint_congr

/-- Zero-mean equivalence `taylorCoeffCLM 1 0 f = 0 ↔ ∫ t in 0..1, F t = 0`. -/
theorem taylorCoeffCLM_zero_eq_zero_iff_integral_eq_zero {f : Complex.DiskHardySpace 1}
    {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift) :
    Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0 ↔ ∫ t in (0 : ℝ)..1, F t = 0 := by
  rw [taylorCoeffCLM_zero_eq_integral_boundary hper hb]

/-- Key Hardy-boundary Fourier identity (lines 530–547 of `main.tex`): because all strictly
negative Fourier coefficients of `boundaryLp 1 f` vanish (`c_{-n} = 0` for `n ≥ 1`), the `n`-th
Taylor coefficient `taylorCoeffCLM 1 n f` equals `fourierCosCoeff u n + I * fourierCosCoeff v n`,
where `u = Re ∘ F` and `v = Im ∘ F`. -/
theorem taylorCoeffCLM_eq_fourierCosCoeff_re_add_im {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hcont : Continuous F)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (n : ℕ+) :
    Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f =
      (fourierCosCoeff (fun t ↦ (F t).re) (n : ℕ) : ℂ) +
        Complex.I * (fourierCosCoeff (fun t ↦ (F t).im) (n : ℕ) : ℂ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hcongr := fourierCoeff_congr_ae (T := 1) (by simpa only [unitCircleMeasure_def] using hb)
  have hpos : Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t := by
    have h := congrFun hcongr (n : ℤ)
    rw [Complex.DiskHardySpace.fourierCoeff_boundaryLp_nat 1 (n : ℕ) f,
      fourierCoeff_periodic_lift_eq_intervalIntegral hper (n : ℤ)] at h
    have hint_congr :
        (∫ t in (0 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ)) * F t) =
          ∫ t in (0 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * (t : ℂ)) * F t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Int.cast_natCast]
    exact h.trans hint_congr
  have hneg : (0 : ℂ) =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t := by
    have h := congrFun hcongr (-(n : ℤ))
    have hlt : -(n : ℤ) < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr n.2)
    rw [Complex.DiskHardySpace.fourierCoeff_boundaryLp_of_lt_zero hlt f,
      fourierCoeff_periodic_lift_eq_intervalIntegral hper (-(n : ℤ))] at h
    refine h.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    congr 2
    push_cast
    ring
  have hsum : Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f =
      ∫ t in (0 : ℝ)..1, ((2 * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) * F t := by
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t)
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t)
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    calc
      Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f
        = Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f + 0 := (add_zero _).symm
      _ = (∫ t in (0 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t) +
          (∫ t in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * F t) := by
          rw [← hpos, ← hneg]
      _ = ∫ t in (0 : ℝ)..1,
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) * F t := by
          rw [← intervalIntegral.integral_add hint1 hint2]
          exact intervalIntegral.integral_congr fun t _ ↦ (add_mul _ _ _).symm
      _ = ∫ t in (0 : ℝ)..1, ((2 * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) * F t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          congr 1
          have harg1 : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
              ((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
              ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I,
            show (-2 * Real.pi * (n : ℝ) * t : ℝ) = -(2 * Real.pi * (n : ℝ) * t) by ring,
            Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
          push_cast
          ring
  rw [hsum, fourierCosCoeff_def, fourierCosCoeff_def]
  have hint_re : IntervalIntegrable
      (fun t : ℝ ↦ (((F t).re * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_im : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * (((F t).im * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hadd_int :
      (∫ t in (0 : ℝ)..1, (((F t).re * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) +
        (∫ t in (0 : ℝ)..1,
          Complex.I * (((F t).im * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..1,
          (((F t).re * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) +
            Complex.I * (((F t).im * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) :=
    (intervalIntegral.integral_add hint_re hint_im).symm
  have hsplit :
      (∫ t in (0 : ℝ)..1, ((2 * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) * F t) =
        (2 : ℂ) * ((∫ t in (0 : ℝ)..1,
            (((F t).re * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) +
          (∫ t in (0 : ℝ)..1,
            Complex.I * (((F t).im * Real.cos (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))) := by
    rw [hadd_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hF_re_im : F t = ((F t).re : ℂ) + ((F t).im : ℂ) * Complex.I :=
      (Complex.re_add_im (F t)).symm
    conv_lhs => rw [hF_re_im]
    push_cast
    ring
  rw [hsplit, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- **Theorem 6 (first proof via Bruns's cosine formula, lines 524–559 of `main.tex`)**: if
`f : Complex.DiskHardySpace 1` has `1`-periodic differentiable boundary trace `F : ℝ → ℂ` with
`C`-Lipschitz derivative (`0 ≤ C`) and zero mean (`taylorCoeffCLM 1 0 f = 0`), then for every
`n : ℕ+`, `taylorCoeffCLM 1 n f` is given by the Arithmetic Fourier Transform of `F`. -/
theorem theorem6_hardy_one_aft {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          F ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
      (Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f) := by
  let u : ℝ → ℝ := fun t ↦ (F t).re
  let v : ℝ → ℝ := fun t ↦ (F t).im
  have hu_per : Function.Periodic u 1 := fun t ↦ congrArg Complex.re (hper t)
  have hv_per : Function.Periodic v 1 := fun t ↦ congrArg Complex.im (hper t)
  have hu_hasDeriv : ∀ t : ℝ, HasDerivAt u (deriv F t).re t := fun t ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  have hv_hasDeriv : ∀ t : ℝ, HasDerivAt v (deriv F t).im t := fun t ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_hasDeriv t).differentiableAt
  have hv_diff : Differentiable ℝ v := fun t ↦ (hv_hasDeriv t).differentiableAt
  have hu_lip : ∀ t₁ t₂ : ℝ, |deriv u t₁ - deriv u t₂| ≤ C * |t₁ - t₂| := fun t₁ t₂ ↦ by
    rw [(hu_hasDeriv t₁).deriv, (hu_hasDeriv t₂).deriv, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hLip t₁ t₂)
  have hv_lip : ∀ t₁ t₂ : ℝ, |deriv v t₁ - deriv v t₂| ≤ C * |t₁ - t₂| := fun t₁ t₂ ↦ by
    rw [(hv_hasDeriv t₁).deriv, (hv_hasDeriv t₂).deriv, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hLip t₁ t₂)
  have hint_F_zero : ∫ t in (0 : ℝ)..1, F t = 0 :=
    (taylorCoeffCLM_zero_eq_zero_iff_integral_eq_zero hper hb).mp hzero
  have hint_F : IntervalIntegrable F volume 0 1 := hdiff.continuous.intervalIntegrable 0 1
  have hu_zero : ∫ t in (0 : ℝ)..1, u t = 0 := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm hint_F
    have hre_eq : (fun t : ℝ ↦ Complex.reCLM (F t)) = u := funext fun _ ↦ rfl
    rw [hre_eq] at hre
    rw [hre, hint_F_zero, map_zero]
  have hv_zero : ∫ t in (0 : ℝ)..1, v t = 0 := by
    have him := Complex.imCLM.intervalIntegral_comp_comm hint_F
    have him_eq : (fun t : ℝ ↦ Complex.imCLM (F t)) = v := funext fun _ ↦ rfl
    rw [him_eq] at him
    rw [him, hint_F_zero, map_zero]
  have ha : HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℝ) *
          samplingAvg u ((k : ℕ) * (n : ℕ)) 0 : ℂ))
      (fourierCosCoeff u (n : ℕ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasSum (bruns_cosine_aft hu_per hu_diff hC hu_lip hu_zero n)
  have hb_im : HasSum (fun k : ℕ+ ↦
      Complex.I * ((ArithmeticFunction.moebius (k : ℕ) : ℝ) *
          samplingAvg v ((k : ℕ) * (n : ℕ)) 0 : ℂ))
      (Complex.I * (fourierCosCoeff v (n : ℕ) : ℂ)) := by
    have hb0 : HasSum (fun k : ℕ+ ↦
        ((ArithmeticFunction.moebius (k : ℕ) : ℝ) *
            samplingAvg v ((k : ℕ) * (n : ℕ)) 0 : ℂ))
        (fourierCosCoeff v (n : ℕ) : ℂ) := by
      simpa [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasSum (bruns_cosine_aft hv_per hv_diff hC hv_lip hv_zero n)
    exact hb0.mul_left Complex.I
  have hcomb := ha.add hb_im
  rw [← taylorCoeffCLM_eq_fourierCosCoeff_re_add_im hper hdiff.continuous hb n] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  rw [samplingAvg_def, samplingAvg_def]
  simp only [zero_add]
  push_cast
  have hsum_F :
      ((∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          (u ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) : ℂ)) +
        Complex.I * ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          (v ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) : ℂ)) =
      ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
        F ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [u, v]
    linear_combination Complex.re_add_im (F ((m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
  rw [← hsum_F]
  ring

/-- Angular `2π`-periodic wrapper for Theorem 6 matching eq. (13) in `main.tex`: if `G : ℝ → ℂ`
is `2π`-periodic and differentiable with `C`-Lipschitz derivative and `F(t) = G(2π t)` represents
`boundaryLp 1 f`, then `taylorCoeffCLM 1 n f` is given by the `2π m / (k n)` circle samples. -/
theorem theorem6_hardy_one_aft_angular {f : Complex.DiskHardySpace 1} {G : ℝ → ℂ}
    (hperG : Function.Periodic G (2 * Real.pi)) (hdiffG : Differentiable ℝ G)
    {C : ℝ} (hC : 0 ≤ C) (hLipG : ∀ θ₁ θ₂ : ℝ, ‖deriv G θ₁ - deriv G θ₂‖ ≤ C * |θ₁ - θ₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (show Function.Periodic (fun t : ℝ ↦ G (2 * Real.pi * t)) 1 from fun t ↦ by
        dsimp only
        rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
        exact hperG _).lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0) (n : ℕ+) :
    HasSum (fun k : ℕ+ ↦
      ((ArithmeticFunction.moebius (k : ℕ) : ℂ) / (((k : ℕ) : ℂ) * ((n : ℕ) : ℂ))) *
        ∑ m ∈ Finset.Icc 1 ((k : ℕ) * (n : ℕ)),
          G (2 * Real.pi * (m : ℝ) / (((k : ℕ) : ℝ) * ((n : ℕ) : ℝ))))
      (Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f) := by
  let F : ℝ → ℂ := fun t ↦ G (2 * Real.pi * t)
  have hperF : Function.Periodic F 1 := fun t ↦ by
    dsimp only [F]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
    exact hperG _
  have hderF : ∀ t : ℝ, HasDerivAt F ((2 * Real.pi : ℂ) * deriv G (2 * Real.pi * t)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hc : HasDerivAt (fun s : ℝ ↦ G (2 * Real.pi * s))
          ((2 * Real.pi : ℝ) • deriv G (2 * Real.pi * t)) t := by
        simpa only [Function.comp_def, Complex.real_smul, smul_eq_mul, mul_comm] using
          (hdiffG (2 * Real.pi * t)).hasDerivAt.scomp t hlin
      refine hc.congr_deriv ?_
      rw [Complex.real_smul]
      push_cast
      ring
  have hdiffF : Differentiable ℝ F := fun t ↦ (hderF t).differentiableAt
  have hLipF : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ ((2 * Real.pi) ^ 2 * C) * |t₁ - t₂| :=
    fun t₁ t₂ ↦ by
      rw [(hderF t₁).deriv, (hderF t₂).deriv, ← mul_sub, norm_mul,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      calc
        2 * Real.pi * ‖deriv G (2 * Real.pi * t₁) - deriv G (2 * Real.pi * t₂)‖
          ≤ 2 * Real.pi * (C * |2 * Real.pi * t₁ - 2 * Real.pi * t₂|) :=
            mul_le_mul_of_nonneg_left (hLipG _ _) Real.two_pi_pos.le
        _ = ((2 * Real.pi) ^ 2 * C) * |t₁ - t₂| := by
            rw [show 2 * Real.pi * t₁ - 2 * Real.pi * t₂ = (2 * Real.pi) * (t₁ - t₂) by ring,
              abs_mul, abs_of_pos Real.two_pi_pos]
            ring
  refine (theorem6_hardy_one_aft hperF hdiffF (by positivity) hLipF hb hzero n).congr_fun fun k ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [F]; rw [mul_div_assoc]

end Papers.arxiv_2012_06963
