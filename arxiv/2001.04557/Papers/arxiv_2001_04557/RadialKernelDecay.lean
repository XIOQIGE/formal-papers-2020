module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.RadialKernelProfiles
public import Papers.arxiv_2001_04557.ScalarSphericalHarmonicsL2

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.NumericalAnalysis.Approximation.HpProjector
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Modal Decay Bounds and Zonal Mercer Bridge for Smooth Radial Kernels on $\mathbb{S}^2$

Formalizes the zonal Legendre / Funk–Hecke Mercer bridge and the global geometric and factorial
modal decay bounds and arbitrary polynomial-moment summability for the four smooth radial kernels
in Table 1 (Section 2.4) of Kathryn P. Drake and Grady B. Wright, *A stable
algorithm for divergence-free radial basis functions in the flat limit* (`arXiv:2001.04557v2`).

1. **Zonal Legendre bridge, Funk–Hecke eigenvalues, and $L^2$-uniqueness**: Connects absolutely
   summable zonal Legendre series to 1D Legendre moments (`integral_zonal_mul_legendre_of_hasSum`),
   3D Funk–Hecke spherical eigenvalues on `SphericalHarmonic.cartesianRealHarmonic`
   (`integral_toSphere_zonal_cartesianRealHarmonic`), halved-order spherical harmonic Mercer series
   on $\mathbb{S}^2$ (`hasSum_mercer_of_hasSum_legendre`), and completeness of continuous Legendre
   expansions (`hasSum_legendre_of_integral_eq`).
2. **Global modal decay and arbitrary degree-moment summability**: Defines the algebraic decay
   parameter $\alpha(\varepsilon) = 2 / (1 + \sqrt{1 + 4\varepsilon^2})$ (`imqAlpha`), proves
   uniform geometric bounds for IMQ (`abs_imqSphericalCoeff_mul_pow_le`), MQ
   (`abs_mqSphericalCoeff_mul_pow_le`), and IQ (`abs_iqSphericalCoeff_mul_pow_le`, via Euler's
   beta integral `iqSphericalCoeff_eq_euler_integral`) with rate
   $(\varepsilon\alpha(\varepsilon))^2 < 1$, super-exponential factorial decay for GA
   (`abs_gaSphericalCoeff_mul_pow_le`, `abs_gaSphericalCoeff_mul_pow_le_div_factorial`), and
   summability of $|c_{\mu,\varepsilon} \varepsilon^{2\mu}| (\mu + 1)^p$ for every
   $\varepsilon \in \mathbb{R}$ and $p \in \mathbb{N}$.

## Main declarations

* `RadialBasis.integral_zonal_mul_legendre_of_hasSum`,
  `RadialBasis.integral_toSphere_zonal_cartesianRealHarmonic`,
  `RadialBasis.hasSum_mercer_of_hasSum_legendre`,
  `RadialBasis.integral_zonal_eq_of_hasSum_legendre`,
  `RadialBasis.hasSum_legendre_of_integral_eq`: zonal Legendre, Funk–Hecke, and Mercer bridge
  theorems on $\mathbb{S}^2$.
* `RadialBasis.imqAlpha`, `RadialBasis.imqAlpha_pos`, `RadialBasis.imqRho_lt_one`,
  `RadialBasis.imqAlpha_quad`, `RadialBasis.imqAlpha_gen_identity`: algebraic properties of
  $\alpha(\varepsilon)$.
* `RadialBasis.iqSphericalCoeff_eq_euler_integral`,
  `RadialBasis.abs_imqSphericalCoeff_mul_pow_le`, `RadialBasis.abs_mqSphericalCoeff_mul_pow_le`,
  `RadialBasis.abs_iqSphericalCoeff_mul_pow_le`, `RadialBasis.abs_gaSphericalCoeff_mul_pow_le`,
  `RadialBasis.abs_gaSphericalCoeff_mul_pow_le_div_factorial`,
  `RadialBasis.summable_imqSphericalCoeff_mul_pow_mul_deg_pow`,
  `RadialBasis.summable_mqSphericalCoeff_mul_pow_mul_deg_pow`,
  `RadialBasis.summable_iqSphericalCoeff_mul_pow_mul_deg_pow`,
  `RadialBasis.summable_gaSphericalCoeff_mul_pow_mul_deg_pow`: global geometric/factorial modal
  decay bounds and arbitrary polynomial-moment summability.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.4, Eq. (13) and Funk–Hecke remark (line 562):
    `integral_zonal_mul_legendre_of_hasSum`, `integral_toSphere_zonal_cartesianRealHarmonic`,
    `hasSum_mercer_of_hasSum_legendre`.
  * Section 2.4, Table 1 (lines 565–576) and modal $\varepsilon^{2\mu}$
    separation (lines 585–589): `abs_imqSphericalCoeff_mul_pow_le`,
    `abs_mqSphericalCoeff_mul_pow_le`, `abs_iqSphericalCoeff_mul_pow_le`,
    `abs_gaSphericalCoeff_mul_pow_le`, and arbitrary polynomial-moment summability theorems.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557


noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Zonal Legendre Integrals, Funk–Hecke Eigenvalues, and Mercer Bridge -/

private lemma inner_mem_Icc_of_mem_sphere (x y : S2) :
    ⟪(x : E3), (y : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : E3) (y : E3)
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
  exact abs_le.mp h

private lemma norm_sub_eq_sqrt_two_sub_two_inner (x y : S2) :
    ‖(x : E3) - (y : E3)‖ = Real.sqrt (2 - 2 * ⟪(x : E3), (y : E3)⟫_ℝ) := by
  rw [MvPolynomial.norm_sub_eq_sqrt_two_mul_one_sub_inner x y]
  congr 1; ring

/-- Termwise integration of an absolutely summable Legendre series on `[-1, 1]`: if
`∑' μ, a μ * P_μ(t) = h t` for all `t ∈ [-1, 1]` with `Summable (fun μ ↦ |a μ|)`, then
`∫_{-1}^1 h(t) P_μ(t) dt = (2 / (2μ + 1)) * a μ`. -/
theorem integral_zonal_mul_legendre_of_hasSum {a : ℕ → ℝ} {h : ℝ → ℝ}
    (ha : Summable (fun μ : ℕ ↦ |a μ|))
    (hsum : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun μ : ℕ ↦ a μ * (Polynomial.legendre μ).eval t) (h t))
    (μ : ℕ) :
    ∫ t in (-1 : ℝ)..1, h t * (Polynomial.legendre μ).eval t =
      (2 / (2 * (μ : ℝ) + 1)) * a μ := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    (a k * (Polynomial.legendre k).eval t) * (Polynomial.legendre μ).eval t
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ |a k|
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_le (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F k t‖ ≤ bound k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a k| * |(Polynomial.legendre k).eval t| * |(Polynomial.legendre μ).eval t|
        ≤ |a k| * 1 * 1 := by
          gcongr
          · exact Polynomial.abs_legendre_eval_le_one k ht'
          · exact Polynomial.abs_legendre_eval_le_one μ ht'
      _ = |a k| := by ring
  have hbound_int : Integrable (fun t ↦ ∑' k, bound k t) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    integrableOn_const (C := ∑' k, |a k|) (by simp)
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun k ↦ F k t) (h t * (Polynomial.legendre μ).eval t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hsum t ⟨ht.1.le, ht.2⟩).mul_right ((Polynomial.legendre μ).eval t)
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ ha) hbound_int hlim
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hterm (k : ℕ) : ∫ t in Ioc (-1 : ℝ) 1, F k t =
      if k = μ then (2 / (2 * (μ : ℝ) + 1)) * a μ else 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show F k = fun t ↦ a k * ((Polynomial.legendre k).eval t * (Polynomial.legendre μ).eval t)
        by ext t; dsimp [F]; ring,
      intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
    split_ifs with hk
    · subst hk; ring
    · ring
  simp_rw [hterm] at hdom
  exact hdom.unique (hasSum_ite_eq μ ((2 / (2 * (μ : ℝ) + 1)) * a μ))

/-- **3D Funk–Hecke eigenvalue identity for radial kernels on $\mathbb{S}^2$**: for any radial
profile `g : ℝ → ℝ` whose chord pullback `t ↦ g (Real.sqrt (2 - 2 * t))` is interval-integrable on
`[-1, 1]`, the spherical integral of `y ↦ g ‖x - y‖ * Y_μ^ν(y)` equals
`MvPolynomial.funkHeckeEigenvalue μ (fun t ↦ g (Real.sqrt (2 - 2 * t))) * Y_μ^ν(x)`, independent of
the azimuthal order `ν`. -/
theorem integral_toSphere_zonal_cartesianRealHarmonic {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun t : ℝ ↦ g (Real.sqrt (2 - 2 * t))) volume (-1) 1)
    (μ : ℕ) (ν : ℤ) (x : S2) :
    ∫ y : S2, g ‖(x : E3) - (y : E3)‖ * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp
        ∂(volume : Measure E3).toSphere =
      MvPolynomial.funkHeckeEigenvalue μ (fun t ↦ g (Real.sqrt (2 - 2 * t))) *
        SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ :=
    ⟨SphericalHarmonic.cartesianRealHarmonicSphere μ ν,
      SphericalHarmonic.cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule μ ν⟩
  have hfh := MvPolynomial.integral_toSphere_funkHecke_fin_three x hg Y
  simpa only [Y, SphericalHarmonic.cartesianRealHarmonicSphere_apply,
    norm_sub_eq_sqrt_two_sub_two_inner] using hfh

/-- **General Zonal-Legendre-to-Mercer Expansion Bridge on $\mathbb{S}^2$**: if
`g (Real.sqrt (2 - 2 * t)) = ∑' μ, (d μ * ((2μ + 1) / (8π))) * P_μ(t)` for every `t ∈ [-1, 1]`,
then for all `x, y ∈ 𝕊²`, `g ‖x - y‖` equals the halved-order spherical harmonic Mercer series
with modal weights `d μ`. -/
theorem hasSum_mercer_of_hasSum_legendre {d : ℕ → ℝ} {g : ℝ → ℝ}
    (hleg : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun μ : ℕ ↦ (d μ * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
        (Polynomial.legendre μ).eval t) (g (Real.sqrt (2 - 2 * t))))
    (x y : S2) :
    HasSum
      (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (d μ * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (g ‖(x : E3) - (y : E3)‖) := by
  rw [norm_sub_eq_sqrt_two_sub_two_inner x y]
  refine (hleg ⟪(x : E3), (y : E3)⟫_ℝ (inner_mem_Icc_of_mem_sphere x y)).congr_fun fun μ ↦ ?_
  have hadd := SphericalHarmonic.sum_halvedOrderWeight_cartesianRealHarmonic_mul μ y x
  rw [real_inner_comm] at hadd
  calc ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (d μ * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp
      = d μ * ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = d μ * ((2 * (μ : ℝ) + 1) / (8 * Real.pi) *
          (Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ) := by rw [hadd]
    _ = (d μ * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ := by ring

/-- Exact `4 * π` zonal Legendre integral formula for any absolutely summable Mercer expansion. -/
theorem integral_zonal_eq_of_hasSum_legendre {d : ℕ → ℝ} {g : ℝ → ℝ}
    (hd : Summable (fun μ : ℕ ↦ |d μ| * (2 * (μ : ℝ) + 1)))
    (hleg : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun μ : ℕ ↦ (d μ * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
        (Polynomial.legendre μ).eval t) (g (Real.sqrt (2 - 2 * t))))
    (μ : ℕ) :
    4 * Real.pi * ∫ t in (-1 : ℝ)..1, g (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      d μ := by
  have ha : Summable (fun k : ℕ ↦ |d k * ((2 * (k : ℝ) + 1) / (8 * Real.pi))|) := by
    refine (hd.mul_right ((8 * Real.pi)⁻¹)).congr fun k ↦ ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * (k : ℝ) + 1) / (8 * Real.pi)), div_eq_mul_inv,
      mul_assoc]
  rw [integral_zonal_mul_legendre_of_hasSum ha hleg μ]
  have h1 : (2 * (μ : ℝ) + 1) ≠ 0 := by positivity
  have h2 : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [h1, h2]
  ring

/-- Completeness / uniqueness bridge on `[-1, 1]`: if `f : ℝ → ℝ` is continuous on `[-1, 1]` and
its candidate Legendre coefficients `a μ` are absolutely summable and match the Legendre moments
`∫_{-1}^1 f(t) P_μ(t) dt = (2 / (2μ + 1)) * a μ` for all `μ : ℕ`, then
`HasSum (fun μ ↦ a μ * P_μ(t)) (f t)` at every `t ∈ [-1, 1]`. -/
theorem hasSum_legendre_of_integral_eq {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (ha : Summable (fun μ : ℕ ↦ |a μ|))
    (hmom : ∀ μ : ℕ,
      ∫ t in (-1 : ℝ)..1, f t * (Polynomial.legendre μ).eval t =
        (2 / (2 * (μ : ℝ) + 1)) * a μ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun μ : ℕ ↦ a μ * (Polynomial.legendre μ).eval t) (f t) := by
  have hs_unif (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      Summable fun μ : ℕ ↦ a μ * (Polynomial.legendre μ).eval s := by
    refine ha.of_norm_bounded fun μ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Polynomial.abs_legendre_eval_le_one μ hs)
  let g : ℝ → ℝ := fun s ↦ ∑' μ : ℕ, a μ * (Polynomial.legendre μ).eval s
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun μ ↦ |a μ|)
      (fun μ ↦ (by fun_prop : Continuous _).continuousOn) ha fun μ s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Polynomial.abs_legendre_eval_le_one μ hs)
  have hg_mom (μ : ℕ) :
      ∫ s in (-1 : ℝ)..1, g s * (Polynomial.legendre μ).eval s =
        (2 / (2 * (μ : ℝ) + 1)) * a μ :=
    integral_zonal_mul_legendre_of_hasSum ha (fun s hs ↦ (hs_unif s hs).hasSum) μ
  have hdiff_cont : ContinuousOn (fun s ↦ f s - g s) (Set.Icc (-1 : ℝ) 1) := hf.sub hg_cont
  have hcoeff_zero (μ : ℕ) : Approximation.legendreCoeffIcc (fun s ↦ f s - g s) μ = 0 := by
    rw [Approximation.legendreCoeffIcc_def]
    have hsub :
        (fun s ↦ (f s - g s) * (Polynomial.legendre μ).eval s) =
          fun s ↦ f s * (Polynomial.legendre μ).eval s - g s * (Polynomial.legendre μ).eval s := by
      ext s; ring
    have hf_int :
        IntervalIntegrable (fun s ↦ f s * (Polynomial.legendre μ).eval s) volume (-1) 1 :=
      (hf.mul (Polynomial.legendre μ).continuous.continuousOn).intervalIntegrable_of_Icc
        (by norm_num)
    have hg_int :
        IntervalIntegrable (fun s ↦ g s * (Polynomial.legendre μ).eval s) volume (-1) 1 :=
      (hg_cont.mul (Polynomial.legendre μ).continuous.continuousOn).intervalIntegrable_of_Icc
        (by norm_num)
    rw [hsub, intervalIntegral.integral_sub hf_int hg_int, hmom μ, hg_mom μ, sub_self, mul_zero]
  have hL2 : ∫ s in (-1 : ℝ)..1, (f s - g s) ^ 2 = 0 := by
    have htend := Approximation.tendsto_integral_sub_legendreProjIcc_sq hdiff_cont
    have hproj (p : ℕ) : Approximation.legendreProjIcc p (fun s ↦ f s - g s) = 0 := by
      rw [Approximation.legendreProjIcc_def]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [hcoeff_zero m, map_zero, zero_mul]
    simp_rw [hproj, Polynomial.eval_zero, sub_zero] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  have hfg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f s - g s = 0 := by
    have hsq_cont : ContinuousOn (fun s ↦ (f s - g s) ^ 2) (Set.Icc (-1 : ℝ) 1) :=
      hdiff_cont.pow 2
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num : (-1 : ℝ) ≤ 1)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _; exact sq_nonneg _)
      (hsq_cont.intervalIntegrable_of_Icc (by norm_num))] at hL2
    have hzero_on : Set.EqOn (fun s ↦ (f s - g s) ^ 2) 0 (Icc (-1 : ℝ) 1) := by
      refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hsq_cont continuousOn_const ?_
      · have hsub : volume.restrict (Icc (-1 : ℝ) 1) = volume.restrict (Ioc (-1 : ℝ) 1) :=
          Measure.restrict_congr_set (Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Ioc)
        rwa [hsub]
      · rw [interior_Icc, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    intro s hs
    exact sq_eq_zero_iff.mp (hzero_on hs)
  have hgt : g t = f t := by linarith [hfg t ht]
  rw [← hgt]
  exact (hs_unif t ht).hasSum

/-! ## Section 2: Global Geometric/Factorial Decay Bounds and Arbitrary Moment Summability -/

/-- Dimensionless algebraic decay parameter
$\alpha(\varepsilon) = 2 / (1 + \sqrt{1 + 4\varepsilon^2})$ satisfying
$\varepsilon^2 \alpha(\varepsilon)^2 + \alpha(\varepsilon) = 1$ and
$(\varepsilon \alpha(\varepsilon))^2 < 1$ for every $\varepsilon \in \mathbb{R}$. -/
def imqAlpha (ε : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 + 4 * ε ^ 2))

/-- Definitional unfolding of `RadialBasis.imqAlpha`. -/
lemma imqAlpha_def (ε : ℝ) : imqAlpha ε = 2 / (1 + Real.sqrt (1 + 4 * ε ^ 2)) := rfl

/-- Positivity `0 < imqAlpha ε` for every `ε : ℝ`. -/
theorem imqAlpha_pos (ε : ℝ) : 0 < imqAlpha ε := by
  rw [imqAlpha_def]; positivity

/-- Upper bound `imqAlpha ε ≤ 1` for every `ε : ℝ`. -/
theorem imqAlpha_le_one (ε : ℝ) : imqAlpha ε ≤ 1 := by
  rw [imqAlpha_def]
  have h1 : 1 ≤ Real.sqrt (1 + 4 * ε ^ 2) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ε] : 1 ≤ 1 + 4 * ε ^ 2)
  rw [div_le_one (by positivity)]; linarith

private lemma abs_mul_imqAlpha_lt_one (ε : ℝ) : |ε| * imqAlpha ε < 1 := by
  rw [imqAlpha_def]
  have hs : 0 < Real.sqrt (1 + 4 * ε ^ 2) := by positivity
  have hsq : (2 * |ε|) ^ 2 < (1 + Real.sqrt (1 + 4 * ε ^ 2)) ^ 2 := by
    have h4 := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * ε ^ 2)
    nlinarith [sq_abs ε]
  have hlt : 2 * |ε| < 1 + Real.sqrt (1 + 4 * ε ^ 2) := by nlinarith [abs_nonneg ε]
  rw [mul_div_assoc', div_lt_one (by positivity)]
  linarith

/-- Strict geometric contraction `(ε * imqAlpha ε) ^ 2 < 1` for every `ε : ℝ`. -/
theorem imqRho_lt_one (ε : ℝ) : (ε * imqAlpha ε) ^ 2 < 1 := by
  have h := abs_mul_imqAlpha_lt_one ε
  have hnn : 0 ≤ |ε| * imqAlpha ε := mul_nonneg (abs_nonneg _) (imqAlpha_pos ε).le
  rw [← sq_abs (ε * imqAlpha ε), abs_mul, abs_of_pos (imqAlpha_pos ε)]
  nlinarith

/-- Quadratic relation `ε ^ 2 * imqAlpha ε ^ 2 + imqAlpha ε - 1 = 0` for every `ε : ℝ`. -/
theorem imqAlpha_quad (ε : ℝ) :
    ε ^ 2 * imqAlpha ε ^ 2 + imqAlpha ε - 1 = 0 := by
  rw [imqAlpha_def]
  have hs : Real.sqrt (1 + 4 * ε ^ 2) ^ 2 = 1 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 1 + Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := by positivity
  have hnum : ε ^ 2 * 4 + 2 * (1 + Real.sqrt (1 + 4 * ε ^ 2)) -
      (1 + Real.sqrt (1 + 4 * ε ^ 2)) ^ 2 = 0 := by
    have hsq : (1 + Real.sqrt (1 + 4 * ε ^ 2)) ^ 2 =
        1 + 2 * Real.sqrt (1 + 4 * ε ^ 2) + Real.sqrt (1 + 4 * ε ^ 2) ^ 2 := by ring
    linarith [hsq, hs]
  rw [show ε ^ 2 * (2 / (1 + Real.sqrt (1 + 4 * ε ^ 2))) ^ 2 +
        2 / (1 + Real.sqrt (1 + 4 * ε ^ 2)) - 1 =
      (ε ^ 2 * 4 + 2 * (1 + Real.sqrt (1 + 4 * ε ^ 2)) -
        (1 + Real.sqrt (1 + 4 * ε ^ 2)) ^ 2) / (1 + Real.sqrt (1 + 4 * ε ^ 2)) ^ 2 by
      field_simp [hden]; ring,
    hnum, zero_div]

/-- Generating-function denominator factorization for IMQ and MQ on the sphere. -/
theorem imqAlpha_gen_identity (ε t : ℝ) :
    1 - 2 * ((ε * imqAlpha ε) ^ 2) * t + ((ε * imqAlpha ε) ^ 2) ^ 2 =
      imqAlpha ε ^ 2 * (1 + ε ^ 2 * (2 - 2 * t)) := by
  have hq := imqAlpha_quad ε
  have halg : (1 - 2 * ((ε * imqAlpha ε) ^ 2) * t + ((ε * imqAlpha ε) ^ 2) ^ 2) -
      imqAlpha ε ^ 2 * (1 + ε ^ 2 * (2 - 2 * t)) =
      (1 + imqAlpha ε - ε ^ 2 * imqAlpha ε ^ 2) * (1 - imqAlpha ε - ε ^ 2 * imqAlpha ε ^ 2) := by
    ring
  linear_combination halg + (1 + imqAlpha ε - ε ^ 2 * imqAlpha ε ^ 2) * (-hq)

private lemma summable_geom_mul_deg_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (p : ℕ) :
    Summable fun μ : ℕ ↦ q ^ μ * ((μ : ℝ) + 1) ^ p := by
  have hpow : Summable fun μ : ℕ ↦ ((μ : ℝ) ^ p) * q ^ μ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using
      summable_pow_mul_geometric_of_norm_lt_one p (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
  refine ((hpow.mul_left ((2 : ℝ) ^ p)).add
    ((summable_geometric_of_lt_one hq0 hq1).mul_left ((2 : ℝ) ^ p))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun μ ↦ ?_
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_pow]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (2 : ℝ) ^ p * (0 : ℝ) ^ p := by positivity
    linarith
  · have hle : (μ : ℝ) + 1 ≤ 2 * (μ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
      linarith
    calc q ^ μ * ((μ : ℝ) + 1) ^ p
        ≤ q ^ μ * (2 * (μ : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle p) (by positivity)
      _ = (2 : ℝ) ^ p * ((μ : ℝ) ^ p * q ^ μ) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ p * ((μ : ℝ) ^ p * q ^ μ) + (2 : ℝ) ^ p * q ^ μ :=
          le_add_of_nonneg_right (by positivity)

/-- Exact geometric bound on the scaled inverse multiquadric modal coefficient: for all `ε : ℝ` and
`μ : ℕ`, `|imqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤ 8 * π * ((ε * imqAlpha ε) ^ 2) ^ μ`. -/
theorem abs_imqSphericalCoeff_mul_pow_le (ε : ℝ) (μ : ℕ) :
    |imqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤
      8 * Real.pi * ((ε * imqAlpha ε) ^ 2) ^ μ := by
  have ha := imqAlpha_pos ε
  have ha1 := imqAlpha_le_one ε
  have hrew : imqSphericalCoeff μ ε =
      (4 * Real.pi / ((μ : ℝ) + 1 / 2)) * (imqAlpha ε) ^ (2 * μ + 1) := by
    rw [imqSphericalCoeff_def, imqAlpha_def, show 4 * ε ^ 2 + 1 = 1 + 4 * ε ^ 2 by ring]
  rw [hrew, pow_succ, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi / ((μ : ℝ) + 1 / 2) *
    (imqAlpha ε ^ (2 * μ) * imqAlpha ε)), abs_pow]
  have h1 : 4 * Real.pi / ((μ : ℝ) + 1 / 2) ≤ 8 * Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := μ.cast_nonneg
    nlinarith [Real.pi_pos]
  have h2 : |ε| ^ (2 * μ) * imqAlpha ε ^ (2 * μ) = ((ε * imqAlpha ε) ^ 2) ^ μ := by
    rw [pow_mul |ε|, pow_mul (imqAlpha ε), ← mul_pow, sq_abs, ← mul_pow]
  calc (4 * Real.pi / ((μ : ℝ) + 1 / 2)) * (imqAlpha ε ^ (2 * μ) * imqAlpha ε) * |ε| ^ (2 * μ)
      ≤ (8 * Real.pi) * (imqAlpha ε ^ (2 * μ) * 1) * |ε| ^ (2 * μ) := by gcongr
    _ = 8 * Real.pi * (|ε| ^ (2 * μ) * imqAlpha ε ^ (2 * μ)) := by ring
    _ = 8 * Real.pi * ((ε * imqAlpha ε) ^ 2) ^ μ := by rw [h2]

/-- Uniform geometric bound on the scaled multiquadric modal coefficient for all `ε : ℝ` and
`μ : ℕ`: `|mqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤ C * ((ε * imqAlpha ε) ^ 2) ^ μ`. -/
theorem abs_mqSphericalCoeff_mul_pow_le (ε : ℝ) (μ : ℕ) :
    |mqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤
      (16 * Real.pi * (2 * ε ^ 2 + 1 + Real.sqrt (1 + 4 * ε ^ 2))) *
        ((ε * imqAlpha ε) ^ 2) ^ μ := by
  have ha := imqAlpha_pos ε
  have ha1 := imqAlpha_le_one ε
  have hrew : mqSphericalCoeff μ ε =
      (-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2))) *
        (imqAlpha ε) ^ (2 * μ + 1) := by
    rw [mqSphericalCoeff_def, imqAlpha_def, show 4 * ε ^ 2 + 1 = 1 + 4 * ε ^ 2 by ring]
  have hpre :
      |-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2))| ≤
        16 * Real.pi * (2 * ε ^ 2 + 1 + Real.sqrt (1 + 4 * ε ^ 2)) := by
    rw [abs_div, show |-2 * Real.pi *
        (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2))| =
        2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) by
      rw [show -2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) =
        -(2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2))) by ring,
        abs_neg, abs_of_pos (by positivity)]]
    have hden_ge : (1 / 2 : ℝ) * ((μ : ℝ) + 1 / 2) ≤
        |((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2)| := by
      rcases Nat.eq_zero_or_pos μ with rfl | hμ
      · norm_num
      · have h1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
        have hpos : 0 < ((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2) :=
          mul_pos (by positivity) (by linarith)
        rw [abs_of_pos hpos]
        have h12 : (1 / 2 : ℝ) ≤ ((μ : ℝ) + 3 / 2) * ((μ : ℝ) - 1 / 2) := by nlinarith
        calc (1 / 2 : ℝ) * ((μ : ℝ) + 1 / 2)
            ≤ (((μ : ℝ) + 3 / 2) * ((μ : ℝ) - 1 / 2)) * ((μ : ℝ) + 1 / 2) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
          _ = ((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2) := by ring
    have hden_pos : 0 < (1 / 2 : ℝ) * ((μ : ℝ) + 1 / 2) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge).trans ?_
    rw [div_le_iff₀ hden_pos]
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := μ.cast_nonneg
    have hsq : 0 ≤ Real.sqrt (1 + 4 * ε ^ 2) := Real.sqrt_nonneg _
    have h1 : 2 * Real.pi * (2 * ε ^ 2 + 1) ≤
        8 * Real.pi * ((μ : ℝ) + 1 / 2) * (2 * ε ^ 2 + 1) := by
      have h2 : (1 : ℝ) ≤ 4 * ((μ : ℝ) + 1 / 2) := by linarith
      calc 2 * Real.pi * (2 * ε ^ 2 + 1)
          = 2 * Real.pi * 1 * (2 * ε ^ 2 + 1) := by ring
        _ ≤ 2 * Real.pi * (4 * ((μ : ℝ) + 1 / 2)) * (2 * ε ^ 2 + 1) := by gcongr
        _ = 8 * Real.pi * ((μ : ℝ) + 1 / 2) * (2 * ε ^ 2 + 1) := by ring
    have h2 : 2 * Real.pi * ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2) ≤
        8 * Real.pi * ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2) := by
      have hle : (2 : ℝ) * Real.pi ≤ 8 * Real.pi := by linarith [Real.pi_pos]
      gcongr
    linarith
  rw [hrew, abs_mul, abs_mul, abs_of_pos (pow_pos ha (2 * μ + 1)), abs_pow]
  have h2 : imqAlpha ε ^ (2 * μ + 1) * |ε| ^ (2 * μ) ≤ ((ε * imqAlpha ε) ^ 2) ^ μ := by
    have hmul : |ε| ^ (2 * μ) * imqAlpha ε ^ (2 * μ) = ((ε * imqAlpha ε) ^ 2) ^ μ := by
      rw [pow_mul |ε|, pow_mul (imqAlpha ε), ← mul_pow, sq_abs, ← mul_pow]
    rw [pow_succ]
    calc imqAlpha ε ^ (2 * μ) * imqAlpha ε * |ε| ^ (2 * μ)
        ≤ imqAlpha ε ^ (2 * μ) * 1 * |ε| ^ (2 * μ) := by gcongr
      _ = ((ε * imqAlpha ε) ^ 2) ^ μ := by linarith [hmul]
  calc |(-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2)))| *
          imqAlpha ε ^ (2 * μ + 1) * |ε| ^ (2 * μ)
      = |(-2 * Real.pi * (2 * ε ^ 2 + 1 + ((μ : ℝ) + 1 / 2) * Real.sqrt (1 + 4 * ε ^ 2)) /
          (((μ : ℝ) + 3 / 2) * ((μ : ℝ) + 1 / 2) * ((μ : ℝ) - 1 / 2)))| *
          (imqAlpha ε ^ (2 * μ + 1) * |ε| ^ (2 * μ)) := by ring
    _ ≤ (16 * Real.pi * (2 * ε ^ 2 + 1 + Real.sqrt (1 + 4 * ε ^ 2))) *
          ((ε * imqAlpha ε) ^ 2) ^ μ :=
        mul_le_mul hpre h2 (by positivity) (by positivity)

private lemma choose_add_le_pow (n j : ℕ) : (n + j).choose n ≤ (j + 1) ^ n := by
  have hnat : n.factorial * (n + j).choose n ≤ n.factorial * (j + 1) ^ n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose (n + j) n]
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [show m + 1 + j = (m + j) + 1 by omega, Nat.succ_descFactorial_succ,
        Nat.factorial_succ, pow_succ]
      have hle : m + j + 1 ≤ (m + 1) * (j + 1) := by nlinarith
      calc (m + j + 1) * (m + j).descFactorial m
          ≤ ((m + 1) * (j + 1)) * (m.factorial * (j + 1) ^ m) := Nat.mul_le_mul hle ihm
        _ = (m + 1) * m.factorial * ((j + 1) ^ m * (j + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hnat (Nat.factorial_pos n)

private lemma hasSum_inv_one_sub_pow (n : ℕ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun j : ℕ ↦ ((n + j).choose j : ℝ) * w ^ j) ((1 - w) ^ (-(n + 1 : ℤ))) := by
  induction n with
  | zero =>
    simpa [zpow_neg, zpow_one] using hasSum_geometric_of_abs_lt_one hw
  | succ n ih =>
    have hgeom := hasSum_geometric_of_abs_lt_one hw
    have hnorm0 : Summable fun j : ℕ ↦ ‖w ^ j‖ := by
      simpa only [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg w) hw
    have hnorm1 : Summable fun j : ℕ ↦ ‖((n + j).choose j : ℝ) * w ^ j‖ := by
      have hbd : Summable fun j : ℕ ↦ |w| ^ j * ((j : ℝ) + 1) ^ n :=
        summable_geom_mul_deg_pow (abs_nonneg w) hw n
      refine hbd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hch : ((n + j).choose j : ℝ) ≤ ((j : ℝ) + 1) ^ n := by
        rw [Nat.add_comm n j, Nat.choose_symm_add, Nat.add_comm j n]
        exact_mod_cast choose_add_le_pow n j
      calc ((n + j).choose j : ℝ) * |w| ^ j
          ≤ ((j : ℝ) + 1) ^ n * |w| ^ j := mul_le_mul_of_nonneg_right hch (by positivity)
        _ = |w| ^ j * ((j : ℝ) + 1) ^ n := by ring
    have hcp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm0 hnorm1
    have h1w : 1 - w ≠ 0 := by linarith [(abs_lt.mp hw).2]
    have hlhs : (∑' j : ℕ, w ^ j) * (∑' j : ℕ, ((n + j).choose j : ℝ) * w ^ j) =
        (1 - w) ^ (-((n + 1 : ℕ) + 1 : ℤ)) := by
      rw [hgeom.tsum_eq, ih.tsum_eq, ← zpow_neg_one, ← zpow_add₀ h1w]
      congr 1; omega
    have hsum_anti : Summable fun m : ℕ ↦
        ∑ kl ∈ Finset.antidiagonal m, w ^ kl.1 * (((n + kl.2).choose kl.2 : ℝ) * w ^ kl.2) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm0 hnorm1).of_norm
    have hanti_eq (m : ℕ) :
        (∑ kl ∈ Finset.antidiagonal m, w ^ kl.1 * (((n + kl.2).choose kl.2 : ℝ) * w ^ kl.2)) =
          ((n + 1 + m).choose m : ℝ) * w ^ m := by
      have hterm (kl : ℕ × ℕ) (hkl : kl ∈ Finset.antidiagonal m) :
          w ^ kl.1 * (((n + kl.2).choose kl.2 : ℝ) * w ^ kl.2) =
            ((n + kl.2).choose n : ℝ) * w ^ m := by
        have hm := Finset.mem_antidiagonal.mp hkl
        rw [mul_left_comm, ← pow_add, hm, Nat.add_comm n kl.2, Nat.choose_symm_add,
          Nat.add_comm kl.2 n]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1; norm_cast
      have hcomb := Finset.sum_antidiagonal_choose_add n m
      rw [hcomb, show n + m + 1 = (n + 1) + m by omega, Nat.choose_symm_add]
    simp_rw [hanti_eq] at hsum_anti hcp
    rw [hlhs] at hcp
    rw [hcp]
    exact hsum_anti.hasSum

private lemma integral_u_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := (a : ℝ) + 1) (b := (b : ℝ) + 1)
    (by positivity) (by positivity)
  rw [ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (a : ℝ) + 1 + ((b : ℝ) + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at hbeta
  rw [← hbeta]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]

/-- Euler beta integral representation for the scaled inverse quadratic coefficient:
`iqSphericalCoeff μ ε * ε ^ (2 * μ)` equals `8 * π` times the `[0, 1]` Euler integral. -/
theorem iqSphericalCoeff_eq_euler_integral (ε : ℝ) (μ : ℕ) :
    iqSphericalCoeff μ ε * ε ^ (2 * μ) =
      8 * Real.pi * ∫ u in (0 : ℝ)..1,
        (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
          (1 + 4 * ε ^ 2 * (1 - u)) := by
  let z : ℝ := 4 * ε ^ 2 / (1 + 4 * ε ^ 2)
  rcases iqArg_mem_Ico ε with ⟨hz0, hz1⟩
  have h1z : 1 + 4 * ε ^ 2 ≠ 0 := by positivity
  have hchoose_sum : Summable fun j : ℕ ↦ ((μ + j).choose j : ℝ) * z ^ j :=
    (hasSum_inv_one_sub_pow μ (by rwa [abs_of_nonneg hz0])).summable
  let F : ℕ → ℝ → ℝ := fun j u ↦ ((μ + j).choose j : ℝ) * z ^ j * (u ^ (μ + j) * (1 - u) ^ μ)
  let bound : ℕ → ℝ → ℝ := fun j _ ↦ ((μ + j).choose j : ℝ) * z ^ j
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous (F j)).aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), ‖F j u‖ ≤ bound j u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 ≤ u := hu.1.le
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hu_pow : u ^ (μ + j) * (1 - u) ^ μ ≤ 1 :=
      calc u ^ (μ + j) * (1 - u) ^ μ
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hu0 hu.2)
            (pow_le_one₀ h1u (by linarith [hu.1])) (pow_nonneg h1u μ) zero_le_one
        _ = 1 := one_mul 1
    have hF_nn : 0 ≤ F j u := by
      dsimp only [F]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _))
        (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg h1u _))
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)) hu_pow
  have hbound_int : Integrable (fun u ↦ ∑' j, bound j u) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (C := ∑' j, ((μ + j).choose j : ℝ) * z ^ j) (by simp)
  have hlim : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      HasSum (fun j ↦ F j u) (u ^ μ * (1 - u) ^ μ / (1 - z * u) ^ (μ + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hzw : |z * u| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hz0 hu.1.le)]
      exact (mul_le_of_le_one_right hz0 hu.2).trans_lt hz1
    have hs := (hasSum_inv_one_sub_pow μ hzw).mul_right (u ^ μ * (1 - u) ^ μ)
    rw [zpow_neg, show ((1 - z * u) ^ ((μ : ℤ) + 1))⁻¹ * (u ^ μ * (1 - u) ^ μ) =
        u ^ μ * (1 - u) ^ μ / (1 - z * u) ^ (μ + 1) by
      rw [show ((μ : ℤ) + 1) = ((μ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; ring] at hs
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [F]; rw [mul_pow, pow_add]; ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ hchoose_sum) hbound_int hlim
  rw [← intervalIntegral.integral_of_le zero_le_one] at hdom
  have hterm (j : ℕ) : ∫ u in Ioc (0 : ℝ) 1, F j u =
      ((μ.factorial : ℝ) ^ 2 / ((2 * μ + 1).factorial : ℝ)) *
        (((j.factorial : ℝ)⁻¹ * (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
            (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) *
            ((ascPochhammer ℝ j).eval (2 * (μ : ℝ) + 2))⁻¹) * z ^ j) := by
    have hFj : F j = fun u ↦ (((μ + j).choose j : ℝ) * z ^ j) * (u ^ (μ + j) * (1 - u) ^ μ) := rfl
    rw [← intervalIntegral.integral_of_le zero_le_one, hFj, intervalIntegral.integral_const_mul,
      integral_u_pow_mul_one_sub_pow]
    have hch : ((μ + j).choose j : ℝ) * ((μ.factorial : ℝ) * (j.factorial : ℝ)) =
        ((μ + j).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ μ + j)
      rw [show μ + j - j = μ by omega] at h
      exact_mod_cast (by
        calc (μ + j).choose j * (μ.factorial * j.factorial)
            = (μ + j).choose j * j.factorial * μ.factorial := by ring
          _ = (μ + j).factorial := h)
    have hp1 : (μ.factorial : ℝ) * (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) =
        ((μ + j).factorial : ℝ) := by exact_mod_cast factorial_mul_ascPochhammer ℝ μ j
    have hp2 : ((2 * μ + 1).factorial : ℝ) * (ascPochhammer ℝ j).eval (2 * (μ : ℝ) + 2) =
        ((2 * μ + 1 + j).factorial : ℝ) := by
      have h := factorial_mul_ascPochhammer ℝ (2 * μ + 1) j
      push_cast at h ⊢; simpa [add_assoc, one_add_one_eq_two] using h
    have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2mf : ((2 * μ + 1).factorial : ℝ) ≠ 0 := by positivity
    have hmj : ((μ + j).factorial : ℝ) ≠ 0 := by positivity
    have h2mj : ((2 * μ + 1 + j).factorial : ℝ) ≠ 0 := by positivity
    rw [show μ + j + μ + 1 = 2 * μ + 1 + j by omega]
    have hch_val : ((μ + j).choose j : ℝ) =
        ((μ + j).factorial : ℝ) / ((μ.factorial : ℝ) * (j.factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hmf hjf)]; exact hch
    have hp1_val : (ascPochhammer ℝ j).eval ((μ : ℝ) + 1) =
        ((μ + j).factorial : ℝ) / (μ.factorial : ℝ) := by
      rw [eq_div_iff hmf, mul_comm]; exact hp1
    have hp2_val : (ascPochhammer ℝ j).eval (2 * (μ : ℝ) + 2) =
        ((2 * μ + 1 + j).factorial : ℝ) / ((2 * μ + 1).factorial : ℝ) := by
      rw [eq_div_iff h2mf, mul_comm]; exact hp2
    rw [hch_val, hp1_val, hp2_val]
    field_simp [hmf, hjf, h2mf, hmj, h2mj]
  simp_rw [hterm] at hdom
  have h2F1 := (hasSum_iqHypergeometric μ (by rwa [abs_of_nonneg hz0])).mul_left
    ((μ.factorial : ℝ) ^ 2 / ((2 * μ + 1).factorial : ℝ))
  have hint_eq : ∫ u in (0 : ℝ)..1, u ^ μ * (1 - u) ^ μ / (1 - z * u) ^ (μ + 1) =
      ((μ.factorial : ℝ) ^ 2 / ((2 * μ + 1).factorial : ℝ)) *
        (₂F₁ ((μ : ℝ) + 1) ((μ : ℝ) + 1) (2 * (μ : ℝ) + 2) z : ℝ) :=
    (h2F1.unique hdom).symm
  have hcongr_int :
      ((1 + 4 * ε ^ 2) ^ (μ + 1))⁻¹ * (4 * ε ^ 2) ^ μ *
          ∫ u in (0 : ℝ)..1, u ^ μ * (1 - u) ^ μ / (1 - z * u) ^ (μ + 1) =
        ∫ u in (0 : ℝ)..1,
          (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
            (1 + 4 * ε ^ 2 * (1 - u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h1zu : 1 - z * u ≠ 0 := by
      have : z * u < 1 := (mul_le_of_le_one_right hz0 hu.2).trans_lt hz1
      linarith
    have hz_u : (1 + 4 * ε ^ 2) * (1 - z * u) = 1 + 4 * ε ^ 2 * (1 - u) := by
      dsimp only [z]; field_simp [h1z]; ring
    have hl : (1 + 4 * ε ^ 2) ^ (μ + 1) * (1 - z * u) ^ (μ + 1) =
        (1 + 4 * ε ^ 2 * (1 - u)) ^ (μ + 1) := by rw [← mul_pow, hz_u]
    calc ((1 + 4 * ε ^ 2) ^ (μ + 1))⁻¹ * (4 * ε ^ 2) ^ μ *
            (u ^ μ * (1 - u) ^ μ / (1 - z * u) ^ (μ + 1))
        = ((4 * ε ^ 2) ^ μ * (u ^ μ * (1 - u) ^ μ)) /
            ((1 + 4 * ε ^ 2) ^ (μ + 1) * (1 - z * u) ^ (μ + 1)) := by
            field_simp [pow_ne_zero (μ + 1) h1z, pow_ne_zero (μ + 1) h1zu]
      _ = (4 * ε ^ 2 * u * (1 - u)) ^ μ / (1 + 4 * ε ^ 2 * (1 - u)) ^ (μ + 1) := by
            rw [hl, mul_pow, mul_pow, mul_pow]; ring
      _ = (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
            (1 + 4 * ε ^ 2 * (1 - u)) := by
            rw [div_pow, pow_succ (1 + 4 * ε ^ 2 * (1 - u)) μ, div_div]
  rw [← hcongr_int, hint_eq, iqSphericalCoeff_def]
  have hpre_eq : 4 * Real.pi ^ (3 / 2 : ℝ) * (μ.factorial : ℝ) /
      Real.Gamma ((μ : ℝ) + 3 / 2) =
      8 * Real.pi * (4 ^ μ * ((μ.factorial : ℝ) ^ 2 / ((2 * μ + 1).factorial : ℝ))) := by
    rw [mul_div_right_comm, ← gaSphericalCoeff_zero, gaSphericalCoeff_zero_eq_factorial]; ring
  rw [div_mul_eq_div_div, hpre_eq, mul_pow (4 : ℝ) (ε ^ 2) μ, ← pow_mul ε 2 μ]
  dsimp only [z]; ring

/-- Global geometric bound for the scaled inverse quadratic modal coefficient via Euler's
integral representation: for all `ε : ℝ` and `μ : ℕ`,
`|iqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤ 8 * π * ((ε * imqAlpha ε) ^ 2) ^ μ`. -/
theorem abs_iqSphericalCoeff_mul_pow_le (ε : ℝ) (μ : ℕ) :
    |iqSphericalCoeff μ ε * ε ^ (2 * μ)| ≤
      8 * Real.pi * ((ε * imqAlpha ε) ^ 2) ^ μ := by
  have hpos := iqSphericalCoeff_pos μ ε
  rw [abs_mul, abs_of_pos hpos, abs_pow, show |ε| ^ (2 * μ) = ε ^ (2 * μ) by
    rw [pow_mul, sq_abs, ← pow_mul], iqSphericalCoeff_eq_euler_integral ε μ]
  have hint_le : ∫ u in (0 : ℝ)..1,
        (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
          (1 + 4 * ε ^ 2 * (1 - u)) ≤
      ∫ _ in (0 : ℝ)..1, ((ε * imqAlpha ε) ^ 2) ^ μ := by
    have hden_ne : ∀ u ∈ Icc (0 : ℝ) 1, 1 + 4 * ε ^ 2 * (1 - u) ≠ 0 := fun u hu ↦ by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu.2; positivity
    have hcont : ContinuousOn (fun u : ℝ ↦
        (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
          (1 + 4 * ε ^ 2 * (1 - u))) (Icc 0 1) :=
      (((by fun_prop : ContinuousOn (fun u : ℝ ↦ 4 * ε ^ 2 * u * (1 - u)) (Icc 0 1)).div
        (by fun_prop) hden_ne).pow μ).div (by fun_prop) hden_ne
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hden : 0 < 1 + 4 * ε ^ 2 * (1 - u) := by positivity
    have hbase : 4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u)) ≤ (ε * imqAlpha ε) ^ 2 := by
      rw [div_le_iff₀ hden]
      have hq := imqAlpha_quad ε
      have hq_mul : 4 * ε ^ 2 * (1 - u) * (ε ^ 2 * imqAlpha ε ^ 2 + imqAlpha ε - 1) = 0 := by
        rw [hq, mul_zero]
      have hid : (ε * imqAlpha ε) ^ 2 * (1 + 4 * ε ^ 2 * (1 - u)) - 4 * ε ^ 2 * u * (1 - u) =
          ε ^ 2 * (imqAlpha ε - 2 * (1 - u)) ^ 2 +
            4 * ε ^ 2 * (1 - u) * (ε ^ 2 * imqAlpha ε ^ 2 + imqAlpha ε - 1) := by ring
      have hsq : 0 ≤ ε ^ 2 * (imqAlpha ε - 2 * (1 - u)) ^ 2 := by positivity
      linarith [hid, hq_mul]
    have hpow : (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ ≤
        ((ε * imqAlpha ε) ^ 2) ^ μ :=
      pow_le_pow_left₀ (by positivity) hbase μ
    exact (div_le_self (by positivity)
      (by linarith [mul_nonneg (by positivity : 0 ≤ 4 * ε ^ 2) hu1])).trans hpow
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_le
  nlinarith [Real.pi_pos]

private lemma besselI_le_rpow_div_gamma_mul_exp {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    Real.besselI ν x ≤ (x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp (x ^ 2 / 4) := by
  have hsum := Real.hasSum_besselI ν x
  have hexp : HasSum (fun j : ℕ ↦ (x ^ 2 / 4) ^ j / (j.factorial : ℝ))
      (Real.exp (x ^ 2 / 4)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 4)
  refine hasSum_le (fun j ↦ ?_) hsum (hexp.mul_left ((x / 2) ^ ν / Real.Gamma (ν + 1)))
  have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hgam : Real.Gamma (ν + 1) ≤ Real.Gamma ((j : ℝ) + ν + 1) := by
    have hGeq : (∏ i ∈ Finset.range j, (ν + 1 + (i : ℝ))) * Real.Gamma (ν + 1) =
        Real.Gamma (ν + 1 + (j : ℝ)) := @Real.prod_range_add_mul_Gamma (ν + 1) (by positivity) j
    rw [show (j : ℝ) + ν + 1 = ν + 1 + (j : ℝ) by ring, ← hGeq]
    refine le_mul_of_one_le_left hG.le ?_
    refine Finset.prod_induction _ (fun y ↦ 1 ≤ y)
      (fun _ _ ha hb ↦ ha.trans (le_mul_of_one_le_right (by linarith) hb)) le_rfl
      fun i _ ↦ by linarith [i.cast_nonneg (α := ℝ)]
  have hpow : (x / 2) ^ (2 * (j : ℝ) + ν) = (x / 2) ^ ν * (x ^ 2 / 4) ^ j := by
    rw [show 2 * (j : ℝ) + ν = ν + ((2 * j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add (half_pos hx), Real.rpow_natCast, div_pow, pow_mul x 2 j, pow_mul 2 2 j,
      show ((2 : ℝ) ^ 2) ^ j = (4 : ℝ) ^ j by norm_num, ← div_pow]
  rw [hpow, show (x / 2) ^ ν / Real.Gamma (ν + 1) * ((x ^ 2 / 4) ^ j / (j.factorial : ℝ)) =
      ((x / 2) ^ ν * (x ^ 2 / 4) ^ j) / ((j.factorial : ℝ) * Real.Gamma (ν + 1)) by ring,
    div_le_div_iff₀ (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
      (by positivity)]
  have hnn : 0 ≤ (x / 2) ^ ν * (x ^ 2 / 4) ^ j := by positivity
  calc (x / 2) ^ ν * (x ^ 2 / 4) ^ j * (↑j ! * Real.Gamma (ν + 1))
      ≤ (x / 2) ^ ν * (x ^ 2 / 4) ^ j * (↑j ! * Real.Gamma (↑j + ν + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgam (by positivity)) hnn

/-- Global super-exponential (factorial) bound on the scaled Gaussian modal coefficient for all
`ε : ℝ` and `μ : ℕ`:
`|gaSphericalCoeff μ ε * ε ^ (2 * μ)| ≤ 4 * π^(3/2) * exp(ε^4 - 2*ε^2) * (ε^2)^μ / Γ(μ + 3/2)`. -/
theorem abs_gaSphericalCoeff_mul_pow_le (ε : ℝ) (μ : ℕ) :
    |gaSphericalCoeff μ ε * ε ^ (2 * μ)| ≤
      4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (ε ^ 4 - 2 * ε ^ 2) * (ε ^ 2) ^ μ /
        Real.Gamma ((μ : ℝ) + 3 / 2) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases Nat.eq_zero_or_pos μ with rfl | hμ
    · have hG : 0 < Real.Gamma ((0 : ℕ) + 3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
      simp only [gaSphericalCoeff_zero, Nat.cast_zero, zero_add, mul_zero, pow_zero, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero, sub_zero]
      rw [abs_of_pos (by positivity)]
    · simp [zero_pow (by omega : 2 * μ ≠ 0), zero_pow hμ.ne']
  · have hpos : 0 < |ε| := abs_pos.mpr hε
    rw [abs_mul, abs_gaSphericalCoeff, gaSphericalCoeff_of_pos μ hpos, abs_pow, sq_abs]
    have hI := besselI_le_rpow_div_gamma_mul_exp (by positivity : 0 < (μ : ℝ) + 1 / 2)
      (by positivity : 0 < 2 * ε ^ 2)
    have hpow2 : |ε| ^ (2 * μ) = (ε ^ 2) ^ μ := by rw [pow_mul, sq_abs]
    have hrpow : (2 * ε ^ 2 / 2) ^ ((μ : ℝ) + 1 / 2) = (ε ^ 2) ^ μ * |ε| := by
      rw [show 2 * ε ^ 2 / 2 = ε ^ 2 by ring, ← sq_abs ε,
        ← Real.rpow_natCast |ε| 2, ← Real.rpow_mul hpos.le,
        show ((2 : ℕ) : ℝ) * ((μ : ℝ) + 1 / 2) = ((2 * μ + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ]
      norm_cast
      rw [pow_mul]
    have hexp_sq : Real.exp (-2 * ε ^ 2) * Real.exp ((2 * ε ^ 2) ^ 2 / 4) =
        Real.exp (ε ^ 4 - 2 * ε ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [hrpow, show ((μ : ℝ) + 1 / 2) + 1 = (μ : ℝ) + 3 / 2 by ring] at hI
    have hpre : 0 ≤ 4 * Real.pi ^ (3 / 2 : ℝ) / |ε| ^ (2 * μ + 1) * Real.exp (-2 * ε ^ 2) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hpre)
      (pow_nonneg hpos.le (2 * μ))
    refine hmul.trans_eq ?_
    have hpow21 : |ε| ^ (2 * μ + 1) = (ε ^ 2) ^ μ * |ε| := by rw [pow_succ, hpow2]
    rw [hpow2, hpow21]
    have hne_den : (ε ^ 2) ^ μ * |ε| ≠ 0 := by positivity
    calc 4 * Real.pi ^ (3 / 2 : ℝ) / ((ε ^ 2) ^ μ * |ε|) * Real.exp (-2 * ε ^ 2) *
          ((ε ^ 2) ^ μ * |ε| / Real.Gamma ((μ : ℝ) + 3 / 2) * Real.exp ((2 * ε ^ 2) ^ 2 / 4)) *
          (ε ^ 2) ^ μ
        = 4 * Real.pi ^ (3 / 2 : ℝ) *
            (Real.exp (-2 * ε ^ 2) * Real.exp ((2 * ε ^ 2) ^ 2 / 4)) *
            (((ε ^ 2) ^ μ * |ε|) / ((ε ^ 2) ^ μ * |ε|)) * (ε ^ 2) ^ μ /
            Real.Gamma ((μ : ℝ) + 3 / 2) := by ring
      _ = 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (ε ^ 4 - 2 * ε ^ 2) * (ε ^ 2) ^ μ /
            Real.Gamma ((μ : ℝ) + 3 / 2) := by rw [hexp_sq, div_self hne_den, mul_one]

/-- Global super-exponential (factorial) bound on the Gaussian modal term:
for all `ε : ℝ` and `μ : ℕ`, `|gaSphericalCoeff μ ε * ε ^ (2 * μ)| ≤ C(ε) * (ε^2)^μ / μ!`. -/
theorem abs_gaSphericalCoeff_mul_pow_le_div_factorial (ε : ℝ) (μ : ℕ) :
    |gaSphericalCoeff μ ε * ε ^ (2 * μ)| ≤
      (4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (ε ^ 4 - 2 * ε ^ 2) / Real.Gamma (3 / 2)) *
        ((ε ^ 2) ^ μ / (μ.factorial : ℝ)) := by
  have hG : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hGμ : Real.Gamma (3 / 2) * (μ.factorial : ℝ) ≤ Real.Gamma ((μ : ℝ) + 3 / 2) := by
    have hGeq : (∏ i ∈ Finset.range μ, ((3 / 2 : ℝ) + (i : ℝ))) * Real.Gamma (3 / 2) =
        Real.Gamma ((3 / 2 : ℝ) + (μ : ℝ)) := @Real.prod_range_add_mul_Gamma (3 / 2) (by norm_num) μ
    rw [add_comm (μ : ℝ) (3 / 2 : ℝ), ← hGeq]
    have hprod : (μ.factorial : ℝ) ≤ ∏ i ∈ Finset.range μ, ((3 / 2 : ℝ) + (i : ℝ)) := by
      clear hGeq
      induction μ with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
        have hstep : ((k + 1 : ℕ) : ℝ) ≤ 3 / 2 + (k : ℝ) := by push_cast; linarith
        exact mul_le_mul ih hstep (by positivity) (by positivity)
    nlinarith [hG]
  have hdiv := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (ε ^ 4 - 2 * ε ^ 2) * (ε ^ 2) ^ μ)
    (mul_pos hG (by positivity)) hGμ
  exact (abs_gaSphericalCoeff_mul_pow_le ε μ).trans (hdiv.trans_eq (by ring))

/-- Arbitrary polynomial-moment summability of the scaled inverse multiquadric modal coefficients
for every `ε : ℝ` and `p : ℕ`. -/
theorem summable_imqSphericalCoeff_mul_pow_mul_deg_pow (ε : ℝ) (p : ℕ) :
    Summable fun μ : ℕ ↦ |imqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p := by
  refine ((summable_geom_mul_deg_pow (sq_nonneg _) (imqRho_lt_one ε) p).mul_left
    (8 * Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
  calc |imqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p
      ≤ (8 * Real.pi * ((ε * imqAlpha ε) ^ 2) ^ μ) * ((μ : ℝ) + 1) ^ p :=
        mul_le_mul_of_nonneg_right (abs_imqSphericalCoeff_mul_pow_le ε μ) (by positivity)
    _ = 8 * Real.pi * (((ε * imqAlpha ε) ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p) := by ring

/-- Arbitrary polynomial-moment summability of the scaled multiquadric modal coefficients for every
`ε : ℝ` and `p : ℕ`. -/
theorem summable_mqSphericalCoeff_mul_pow_mul_deg_pow (ε : ℝ) (p : ℕ) :
    Summable fun μ : ℕ ↦ |mqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p := by
  let C : ℝ := 16 * Real.pi * (2 * ε ^ 2 + 1 + Real.sqrt (1 + 4 * ε ^ 2))
  refine ((summable_geom_mul_deg_pow (sq_nonneg _) (imqRho_lt_one ε) p).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun μ ↦ ?_
  calc |mqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p
      ≤ (C * ((ε * imqAlpha ε) ^ 2) ^ μ) * ((μ : ℝ) + 1) ^ p :=
        mul_le_mul_of_nonneg_right (abs_mqSphericalCoeff_mul_pow_le ε μ) (by positivity)
    _ = C * (((ε * imqAlpha ε) ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p) := by ring

/-- Arbitrary polynomial-moment summability of the scaled inverse quadratic modal coefficients for
every `ε : ℝ` and `p : ℕ`. -/
theorem summable_iqSphericalCoeff_mul_pow_mul_deg_pow (ε : ℝ) (p : ℕ) :
    Summable fun μ : ℕ ↦ |iqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p := by
  refine ((summable_geom_mul_deg_pow (sq_nonneg _) (imqRho_lt_one ε) p).mul_left
    (8 * Real.pi)).of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
  calc |iqSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p
      ≤ (8 * Real.pi * ((ε * imqAlpha ε) ^ 2) ^ μ) * ((μ : ℝ) + 1) ^ p :=
        mul_le_mul_of_nonneg_right (abs_iqSphericalCoeff_mul_pow_le ε μ) (by positivity)
    _ = 8 * Real.pi * (((ε * imqAlpha ε) ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p) := by ring

/-- Arbitrary polynomial-moment summability of the scaled Gaussian modal coefficients for every
`ε : ℝ` and `p : ℕ`. -/
theorem summable_gaSphericalCoeff_mul_pow_mul_deg_pow (ε : ℝ) (p : ℕ) :
    Summable fun μ : ℕ ↦ |gaSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p := by
  let C : ℝ := 4 * Real.pi ^ (3 / 2 : ℝ) * Real.exp (ε ^ 4 - 2 * ε ^ 2) / Real.Gamma (3 / 2)
  have hsum_deg : Summable fun μ : ℕ ↦ (ε ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p / (μ.factorial : ℝ) := by
    have hexp : Summable fun μ : ℕ ↦ (2 * ε ^ 2) ^ μ / (μ.factorial : ℝ) :=
      Real.summable_pow_div_factorial (2 * ε ^ 2)
    have hC2 : ∃ K : ℝ, ∀ μ : ℕ, ((μ : ℝ) + 1) ^ p ≤ K * (2 : ℝ) ^ μ := by
      have hratio : Tendsto (fun μ : ℕ ↦ ((μ : ℝ) + 1) ^ p / (2 : ℝ) ^ μ) atTop (𝓝 0) := by
        have hgeom : Summable fun μ : ℕ ↦ ((1 / 2 : ℝ) ^ μ * ((μ : ℝ) + 1) ^ p) :=
          summable_geom_mul_deg_pow (by norm_num) (by norm_num) p
        simpa [div_eq_mul_inv, inv_pow, mul_comm] using hgeom.tendsto_atTop_zero
      obtain ⟨N, hN⟩ :=
        (hratio.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
      let K : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun m ↦ ((m : ℝ) + 1) ^ p / (2 : ℝ) ^ m)
      refine ⟨K, fun μ ↦ ?_⟩
      rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ μ)]
      rcases le_or_gt N μ with hμ | hμ
      · have hb := hN μ hμ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
        exact hb.le.trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun m : ℕ ↦ ((m : ℝ) + 1) ^ p / (2 : ℝ) ^ m)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    obtain ⟨K, hK⟩ := hC2
    refine (hexp.mul_left K).of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
    have hKμ := hK μ
    rw [mul_pow]
    calc (ε ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p / (μ.factorial : ℝ)
        ≤ (ε ^ 2) ^ μ * (K * (2 : ℝ) ^ μ) / (μ.factorial : ℝ) := by gcongr
      _ = K * ((2 : ℝ) ^ μ * (ε ^ 2) ^ μ / (μ.factorial : ℝ)) := by ring
  refine (hsum_deg.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
  calc |gaSphericalCoeff μ ε * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ p
      ≤ (C * ((ε ^ 2) ^ μ / (μ.factorial : ℝ))) * ((μ : ℝ) + 1) ^ p :=
        mul_le_mul_of_nonneg_right
          (abs_gaSphericalCoeff_mul_pow_le_div_factorial ε μ) (by positivity)
    _ = C * ((ε ^ 2) ^ μ * ((μ : ℝ) + 1) ^ p / (μ.factorial : ℝ)) := by ring

end RadialBasis


end

end Papers.arxiv_2001_04557
