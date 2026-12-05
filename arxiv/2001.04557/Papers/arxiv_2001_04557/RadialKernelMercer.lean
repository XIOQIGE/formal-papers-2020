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

public import Papers.arxiv_2001_04557.RadialKernelDecay

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Exact Spherical Harmonic Mercer Expansions of Smooth Radial Kernels on $\mathbb{S}^2$

Formalizes Eq. (13) and Table 1 of Kathryn P. Drake and
Grady B. Wright, *A stable algorithm for divergence-free radial basis functions in the flat limit*
(`arXiv:2001.04557v2`): exact zonal Legendre `HasSum` expansions on `[-1, 1]` and exact
halved-order spherical harmonic Mercer `HasSum` / `tsum` expansions on $\mathbb{S}^2$ for all
four smooth radial kernels (IMQ, MQ, IQ, and GA) at every $\varepsilon \in \mathbb{R}$.

1. **Inverse multiquadric (IMQ) and multiquadric (MQ)**: Proves `hasSum_legendre_imqProfile`,
   `hasSum_mercer_imqProfile`, and `tsum_mercer_imqProfile` from the Legendre generating function
   and `imqAlpha_gen_identity`, then deduces `mq_moment_eq`, `hasSum_legendre_mqProfile`,
   `hasSum_mercer_mqProfile`, and `tsum_mercer_mqProfile` via Bonnet's three-term recurrence
   (`Polynomial.legendre_three_term_recurrence`) and $L^2$-completeness
   (`hasSum_legendre_of_integral_eq`).
2. **Inverse quadratic (IQ) and Gaussian (GA)**: Establishes a reusable Rodrigues
   integration-by-parts theorem (`integral_mul_iterate_deriv_rodrigues`) for the shifted Legendre
   polynomials, derives exact Legendre moments for IQ (`iq_moment_eq`, matching the Euler beta
   integral) and GA (`ga_moment_eq`, via dominated convergence and modified Bessel series
   `Real.hasSum_besselI`), and concludes exact Legendre and Mercer spherical harmonic expansions
   `hasSum_mercer_iqProfile`, `tsum_mercer_iqProfile`, `hasSum_mercer_gaProfile_abs`,
   `hasSum_mercer_gaProfile`, and `tsum_mercer_gaProfile`.

## Main declarations

* `RadialBasis.hasSum_legendre_imqProfile`, `RadialBasis.hasSum_mercer_imqProfile`,
  `RadialBasis.tsum_mercer_imqProfile`: exact zonal Legendre and spherical harmonic Mercer
  expansions of the inverse multiquadric (IMQ) kernel on $\mathbb{S}^2$ for all
  $\varepsilon \in \mathbb{R}$.
* `RadialBasis.hasSum_legendre_mqProfile`, `RadialBasis.hasSum_mercer_mqProfile`,
  `RadialBasis.tsum_mercer_mqProfile`: exact zonal Legendre and spherical harmonic Mercer
  expansions of the multiquadric (MQ) kernel on $\mathbb{S}^2$ for all
  $\varepsilon \in \mathbb{R}$.
* `RadialBasis.hasSum_legendre_iqProfile`, `RadialBasis.hasSum_mercer_iqProfile`,
  `RadialBasis.tsum_mercer_iqProfile`: exact zonal Legendre and spherical harmonic Mercer
  expansions of the inverse quadratic (IQ) kernel on $\mathbb{S}^2$ for all
  $\varepsilon \in \mathbb{R}$.
* `RadialBasis.hasSum_legendre_gaProfile_abs`, `RadialBasis.hasSum_legendre_gaProfile`,
  `RadialBasis.hasSum_mercer_gaProfile_abs`, `RadialBasis.hasSum_mercer_gaProfile`,
  `RadialBasis.tsum_mercer_gaProfile`: exact zonal Legendre and spherical harmonic Mercer
  expansions of the Gaussian (GA) kernel on $\mathbb{S}^2$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.4, Eq. (13) (lines 558–562) and Table 1 (lines 565–576):
    `hasSum_mercer_imqProfile`, `hasSum_mercer_mqProfile`,
    `hasSum_mercer_iqProfile`, `hasSum_mercer_gaProfile` (and `tsum_mercer_*` forms).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557


noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Nat Polynomial Real Topology

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Inverse Multiquadric (IMQ) and Multiquadric (MQ) Mercer Expansions -/

private lemma imq_leg_coeff_eq (ε : ℝ) (μ : ℕ) :
    imqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi)) =
      imqAlpha ε * ((ε * imqAlpha ε) ^ 2) ^ μ := by
  rw [imqSphericalCoeff_def, show 4 * ε ^ 2 + 1 = 1 + 4 * ε ^ 2 by ring, ← imqAlpha_def ε]
  have hμ : (μ : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpow : imqAlpha ε ^ (2 * μ + 1) * ε ^ (2 * μ) =
      imqAlpha ε * ((ε * imqAlpha ε) ^ 2) ^ μ := by
    rw [pow_succ', mul_assoc (imqAlpha ε)]
    congr 1
    rw [pow_mul (imqAlpha ε) 2 μ, pow_mul ε 2 μ, ← mul_pow, mul_comm (imqAlpha ε ^ 2), ← mul_pow]
  calc (4 * Real.pi / ((μ : ℝ) + 1 / 2)) * imqAlpha ε ^ (2 * μ + 1) * ε ^ (2 * μ) *
        ((2 * (μ : ℝ) + 1) / (8 * Real.pi))
      = (4 * Real.pi / ((μ : ℝ) + 1 / 2) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (imqAlpha ε ^ (2 * μ + 1) * ε ^ (2 * μ)) := by ring
    _ = 1 * (imqAlpha ε * ((ε * imqAlpha ε) ^ 2) ^ μ) := by rw [hpow]; field_simp [hμ, hpi]; ring
    _ = imqAlpha ε * ((ε * imqAlpha ε) ^ 2) ^ μ := one_mul _

/-- Exact Legendre `HasSum` expansion of the inverse multiquadric (IMQ) zonal kernel on
`[-1, 1]` for every `ε : ℝ`. -/
theorem hasSum_legendre_imqProfile (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun μ : ℕ ↦
        (imqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval t)
      (imqProfile ε (Real.sqrt (2 - 2 * t))) := by
  let α : ℝ := imqAlpha ε
  let ρ : ℝ := (ε * α) ^ 2
  have hα : 0 < α := imqAlpha_pos ε
  have habs : |ρ| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact imqRho_lt_one ε
  have hs := (Polynomial.summable_pow_mul_legendre habs ht).hasSum
  rw [Polynomial.tsum_pow_mul_legendre habs ht] at hs
  have hrhs : imqProfile ε (Real.sqrt (2 - 2 * t)) =
      α * (Real.sqrt (1 - 2 * ρ * t + ρ ^ 2))⁻¹ := by
    rw [imqProfile_def, mul_pow, Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 2 - 2 * t),
      imqAlpha_gen_identity ε t, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le, mul_inv,
      mul_inv_cancel_left₀ hα.ne']
  rw [hrhs]
  exact (hs.mul_left α).congr_fun fun μ ↦ by rw [imq_leg_coeff_eq ε μ, mul_assoc]

/-- Exact Mercer spherical harmonic `HasSum` expansion of the inverse multiquadric (IMQ)
radial kernel on $\mathbb{S}^2$ for every `ε : ℝ`. -/
theorem hasSum_mercer_imqProfile (ε : ℝ) (x y : S2) :
    HasSum (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (imqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (imqProfile ε ‖(x : E3) - (y : E3)‖) :=
  hasSum_mercer_of_hasSum_legendre (fun _ ht ↦ hasSum_legendre_imqProfile ε ht) x y

/-- Explicit `tsum` form of the Mercer spherical harmonic expansion for the inverse multiquadric
(IMQ) radial kernel on $\mathbb{S}^2$. -/
theorem tsum_mercer_imqProfile (ε : ℝ) (x y : S2) :
    (∑' μ : ℕ, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (imqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp) =
      imqProfile ε ‖(x : E3) - (y : E3)‖ :=
  (hasSum_mercer_imqProfile ε x y).tsum_eq

private lemma summable_abs_mul_deg_div_eight_pi {c : ℕ → ℝ}
    (hc : Summable fun μ : ℕ ↦ |c μ| * ((μ : ℝ) + 1) ^ 1) :
    Summable fun μ : ℕ ↦ |c μ * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))| := by
  refine (hc.mul_left (1 / (4 * Real.pi))).of_nonneg_of_le (fun _ ↦ by positivity) fun μ ↦ ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * (μ : ℝ) + 1) / (8 * Real.pi))]
  have hle : (2 * (μ : ℝ) + 1) / (8 * Real.pi) ≤ (1 / (4 * Real.pi)) * ((μ : ℝ) + 1) := by
    have hm0 : (0 : ℝ) ≤ (μ : ℝ) := μ.cast_nonneg
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  calc |c μ| * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))
      ≤ |c μ| * ((1 / (4 * Real.pi)) * ((μ : ℝ) + 1)) := by gcongr
    _ = (1 / (4 * Real.pi)) * (|c μ| * ((μ : ℝ) + 1) ^ 1) := by ring

private lemma mq_moment_eq (ε : ℝ) (μ : ℕ) :
    ∫ t in (-1 : ℝ)..1, mqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      (2 / (2 * (μ : ℝ) + 1)) *
        (mqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) := by
  let α : ℝ := imqAlpha ε
  let ρ : ℝ := (ε * α) ^ 2
  have hα : 0 < α := imqAlpha_pos ε
  have hα_ne : α ≠ 0 := hα.ne'
  have hq := imqAlpha_quad ε
  have himq_abs : Summable fun m : ℕ ↦
      |imqSphericalCoeff m ε * ε ^ (2 * m) * ((2 * (m : ℝ) + 1) / (8 * Real.pi))| :=
    summable_abs_mul_deg_div_eight_pi (summable_imqSphericalCoeff_mul_pow_mul_deg_pow ε 1)
  have himq_mom (m : ℕ) :
      ∫ t in (-1 : ℝ)..1, imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre m).eval t =
        (2 / (2 * (m : ℝ) + 1)) * (α * ρ ^ m) := by
    rw [← imq_leg_coeff_eq ε m]
    exact integral_zonal_mul_legendre_of_hasSum himq_abs
      (fun _ ht ↦ hasSum_legendre_imqProfile ε ht) m
  have himq_cont :
      ContinuousOn (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t))) (Icc (-1) 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ (Real.sqrt (1 + ε ^ 2 * (2 - 2 * t)))⁻¹)
      ((ContinuousOn.sqrt (by fun_prop)).inv₀ fun t ht ↦ ?_) fun t ht ↦ ?_
    · have h2t : 0 ≤ 2 - 2 * t := by linarith [ht.2]
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · dsimp only
      rw [imqProfile_def, mul_pow, Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 2 - 2 * t)]
  have hsplit (f_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
      (Polynomial.legendre μ).eval t) volume (-1) 1)
      (ft_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
      (t * (Polynomial.legendre μ).eval t)) volume (-1) 1) :
      ∫ t in (-1 : ℝ)..1, mqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
        (1 + 2 * ε ^ 2) *
          (∫ t in (-1 : ℝ)..1,
            imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t) -
        2 * ε ^ 2 *
          (∫ t in (-1 : ℝ)..1,
            imqProfile ε (Real.sqrt (2 - 2 * t)) * (t * (Polynomial.legendre μ).eval t)) := by
    have hcongr : ∫ t in (-1 : ℝ)..1,
          mqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
        ∫ t in (-1 : ℝ)..1,
          ((1 + 2 * ε ^ 2) *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t) -
            2 * ε ^ 2 *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (t * (Polynomial.legendre μ).eval t))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have h2t : 0 ≤ 2 - 2 * t := by linarith [ht.2]
      have hmul := mqProfile_mul_imqProfile ε (Real.sqrt (2 - 2 * t))
      have hsq : mqProfile ε (Real.sqrt (2 - 2 * t)) ^ 2 = 1 + ε ^ 2 * (2 - 2 * t) := by
        rw [mqProfile_def, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt h2t]
      calc mqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t
          = mqProfile ε (Real.sqrt (2 - 2 * t)) *
              (mqProfile ε (Real.sqrt (2 - 2 * t)) * imqProfile ε (Real.sqrt (2 - 2 * t))) *
              (Polynomial.legendre μ).eval t := by rw [hmul, mul_one]
        _ = (1 + ε ^ 2 * (2 - 2 * t)) * imqProfile ε (Real.sqrt (2 - 2 * t)) *
              (Polynomial.legendre μ).eval t := by
            rw [← mul_assoc, ← sq (mqProfile ε _), hsq]
        _ = (1 + 2 * ε ^ 2) *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t) -
            2 * ε ^ 2 *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (t * (Polynomial.legendre μ).eval t)) := by
            ring
    rw [hcongr, intervalIntegral.integral_sub (f_int.const_mul _) (ft_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
      (Polynomial.legendre μ).eval t) volume (-1) 1 :=
    (himq_cont.mul (Polynomial.legendre μ).continuous.continuousOn).intervalIntegrable_of_Icc
      (by norm_num)
  have hft_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
      (t * (Polynomial.legendre μ).eval t)) volume (-1) 1 :=
    (himq_cont.mul
      (continuous_id.mul (Polynomial.legendre μ).continuous).continuousOn).intervalIntegrable_of_Icc
      (by norm_num)
  rw [hsplit hf_int hft_int, himq_mom μ]
  have hs_eq : Real.sqrt (1 + 4 * ε ^ 2) = 2 / α - 1 := by
    dsimp only [α]; rw [imqAlpha_def]
    have hden : 1 + Real.sqrt (1 + 4 * ε ^ 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases μ with _ | k
  · have ht_int : ∫ t in (-1 : ℝ)..1,
        imqProfile ε (Real.sqrt (2 - 2 * t)) * (t * (Polynomial.legendre 0).eval t) =
        (2 / 3 : ℝ) * (α * ρ) := by
      have hcongr : (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
            (t * (Polynomial.legendre 0).eval t)) =
          fun t ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre 1).eval t := by
        ext t; simp [Polynomial.legendre_zero, Polynomial.legendre_one]
      rw [hcongr, himq_mom 1]; norm_num
    rw [ht_int, mqSphericalCoeff_def, show 4 * ε ^ 2 + 1 = 1 + 4 * ε ^ 2 by ring,
      ← imqAlpha_def ε, hs_eq]
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, pow_one, mul_one]
    have hq_sub : ε ^ 2 * α ^ 2 = 1 - α := by linarith
    have hρ_eq : ρ = 1 - α := by dsimp only [ρ]; rw [mul_pow, hq_sub]
    rw [hρ_eq]
    have h_e2 : ε ^ 2 = (1 - α) / α ^ 2 := by field_simp [hα_ne]; linarith
    rw [h_e2]
    field_simp [hpi, hα_ne]
    ring
  · have hbonnet : ∀ t : ℝ, t * (Polynomial.legendre (k + 1)).eval t =
        (((k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * (Polynomial.legendre (k + 2)).eval t +
        (((k : ℝ) + 1) / (2 * (k : ℝ) + 3)) * (Polynomial.legendre k).eval t := by
      intro t
      have hrec := congr_arg (Polynomial.eval t) (Polynomial.legendre_three_term_recurrence k)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_zero] at hrec
      have h2k3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [h2k3]; linarith
    have ht_int : ∫ t in (-1 : ℝ)..1,
        imqProfile ε (Real.sqrt (2 - 2 * t)) * (t * (Polynomial.legendre (k + 1)).eval t) =
        (((k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * ((2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) *
          (α * ρ ^ (k + 2))) +
        (((k : ℝ) + 1) / (2 * (k : ℝ) + 3)) * ((2 / (2 * (k : ℝ) + 1)) * (α * ρ ^ k)) := by
      have hcongr : (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
            (t * (Polynomial.legendre (k + 1)).eval t)) =
          fun t ↦ (((k : ℝ) + 2) / (2 * (k : ℝ) + 3)) *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre (k + 2)).eval t) +
            (((k : ℝ) + 1) / (2 * (k : ℝ) + 3)) *
              (imqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre k).eval t) := by
        ext t; rw [hbonnet t]; ring
      have h1_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
          (Polynomial.legendre (k + 2)).eval t) volume (-1) 1 :=
        (himq_cont.mul
          (Polynomial.legendre (k + 2)).continuous.continuousOn).intervalIntegrable_of_Icc
          (by norm_num)
      have h2_int : IntervalIntegrable (fun t : ℝ ↦ imqProfile ε (Real.sqrt (2 - 2 * t)) *
          (Polynomial.legendre k).eval t) volume (-1) 1 :=
        (himq_cont.mul (Polynomial.legendre k).continuous.continuousOn).intervalIntegrable_of_Icc
          (by norm_num)
      rw [hcongr, intervalIntegral.integral_add (h1_int.const_mul _) (h2_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        himq_mom (k + 2), himq_mom k]
    rw [ht_int, mqSphericalCoeff_def, show 4 * ε ^ 2 + 1 = 1 + 4 * ε ^ 2 by ring,
      ← imqAlpha_def ε, hs_eq]
    have hpow_mq : α ^ (2 * (k + 1) + 1) * ε ^ (2 * (k + 1)) = α * ρ ^ (k + 1) := by
      dsimp only [ρ]
      rw [pow_succ', mul_assoc α]
      congr 1
      rw [pow_mul α 2 (k + 1), pow_mul ε 2 (k + 1), ← mul_pow, mul_comm (α ^ 2), ← mul_pow]
    rw [mul_assoc _ (α ^ (2 * (k + 1) + 1)) (ε ^ (2 * (k + 1))), hpow_mq]
    have h1 : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
    have h2 : 2 * ((k + 2 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 5 := by push_cast; ring
    have hda : ((k + 1 : ℕ) : ℝ) + 3 / 2 = (2 * (k : ℝ) + 5) / 2 := by push_cast; ring
    have hdb : ((k + 1 : ℕ) : ℝ) + 1 / 2 = (2 * (k : ℝ) + 3) / 2 := by push_cast; ring
    have hdc : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (2 * (k : ℝ) + 1) / 2 := by push_cast; ring
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h2k5 : 2 * (k : ℝ) + 5 ≠ 0 := by positivity
    have hq_sub : ε ^ 2 * α ^ 2 = 1 - α := by linarith
    have hρ_eq : ρ = 1 - α := by dsimp only [ρ]; rw [mul_pow, hq_sub]
    rw [h1, h2, hda, hdb, hdc, hρ_eq,
      show (1 - α) ^ (k + 2) = (1 - α) ^ 2 * (1 - α) ^ k by rw [pow_add]; ring,
      show (1 - α) ^ (k + 1) = (1 - α) * (1 - α) ^ k by rw [pow_succ]; ring]
    have h_e2 : ε ^ 2 = (1 - α) / α ^ 2 := by field_simp [hα_ne]; linarith
    rw [h_e2]
    field_simp [hpi, hα_ne, h2k1, h2k3, h2k5]
    ring

/-- Exact Legendre `HasSum` expansion of the multiquadric (MQ) zonal kernel on `[-1, 1]` for every
`ε : ℝ`. -/
theorem hasSum_legendre_mqProfile (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun μ : ℕ ↦
        (mqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval t)
      (mqProfile ε (Real.sqrt (2 - 2 * t))) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ mqProfile ε (Real.sqrt (2 - 2 * s))) (Icc (-1) 1) := by
    refine ContinuousOn.congr (f := fun s : ℝ ↦ Real.sqrt (1 + ε ^ 2 * (2 - 2 * s)))
      (ContinuousOn.sqrt (by fun_prop)) fun s hs ↦ ?_
    dsimp only; rw [mqProfile_def, mul_pow, Real.sq_sqrt (by linarith [hs.2] : 0 ≤ 2 - 2 * s)]
  exact hasSum_legendre_of_integral_eq hcont
    (summable_abs_mul_deg_div_eight_pi (summable_mqSphericalCoeff_mul_pow_mul_deg_pow ε 1))
    (mq_moment_eq ε) ht

/-- Exact Mercer spherical harmonic `HasSum` expansion of the multiquadric (MQ) radial kernel
on $\mathbb{S}^2$ for every `ε : ℝ`. -/
theorem hasSum_mercer_mqProfile (ε : ℝ) (x y : S2) :
    HasSum (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (mqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (mqProfile ε ‖(x : E3) - (y : E3)‖) :=
  hasSum_mercer_of_hasSum_legendre (fun _ ht ↦ hasSum_legendre_mqProfile ε ht) x y

/-- Explicit `tsum` form of the Mercer spherical harmonic expansion for the multiquadric (MQ)
radial kernel on $\mathbb{S}^2$. -/
theorem tsum_mercer_mqProfile (ε : ℝ) (x y : S2) :
    (∑' μ : ℕ, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (mqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp) =
      mqProfile ε ‖(x : E3) - (y : E3)‖ :=
  (hasSum_mercer_mqProfile ε x y).tsum_eq

/-! ## Section 2: Rodrigues Integration-by-Parts and IQ / GA Mercer Expansions -/

private lemma hasDerivAt_rodrigues_poly (μ j : ℕ) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        (Polynomial.derivative^[j] (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval x)
      ((Polynomial.derivative^[j + 1]
        (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u) u := by
  rw [Function.iterate_succ_apply']
  exact Polynomial.hasDerivAt _ u

private lemma eval_iterate_deriv_pow_mul_one_sub_boundary {μ j : ℕ} (hj : j < μ) {u : ℝ}
    (hu : u = 0 ∨ u = 1) :
    (Polynomial.derivative^[j] (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u = 0 := by
  let P : ℝ[X] := Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ
  have hdvd : ∀ k ≤ j, (Polynomial.X ^ (μ - k) * (1 - Polynomial.X) ^ (μ - k)) ∣
      Polynomial.derivative^[k] P := by
    intro k hk
    induction k with
    | zero => exact ⟨1, by simp [P]⟩
    | succ k ih =>
      have hk' : k < μ := lt_of_le_of_lt (Nat.le_of_succ_le hk) hj
      obtain ⟨Q, hQ⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply', hQ]
      have hx : μ - k = (μ - (k + 1)) + 1 := by omega
      rw [hx, pow_succ (Polynomial.X : ℝ[X]), pow_succ (1 - Polynomial.X : ℝ[X])]
      have hderiv : Polynomial.derivative
          ((Polynomial.X ^ (μ - (k + 1)) * Polynomial.X) *
            ((1 - Polynomial.X) ^ (μ - (k + 1)) * (1 - Polynomial.X)) * Q) =
          Polynomial.X ^ (μ - (k + 1)) * (1 - Polynomial.X) ^ (μ - (k + 1)) *
            ((Polynomial.C ((μ - (k + 1) + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
              Polynomial.C ((μ - (k + 1) + 1 : ℕ) : ℝ) * Polynomial.X) * Q +
              Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative Q) := by
        have h1 : ∀ m : ℕ, Polynomial.derivative (Polynomial.X ^ (m + 1) : ℝ[X]) =
            Polynomial.C ((m + 1 : ℕ) : ℝ) * Polynomial.X ^ m := fun m ↦ by
          simp [Polynomial.derivative_pow, mul_comm]
        have h2 : ∀ m : ℕ, Polynomial.derivative ((1 - Polynomial.X) ^ (m + 1) : ℝ[X]) =
            -(Polynomial.C ((m + 1 : ℕ) : ℝ) * (1 - Polynomial.X) ^ m) := fun m ↦ by
          simp [Polynomial.derivative_pow, mul_comm]
        rw [Polynomial.derivative_mul, Polynomial.derivative_mul,
          ← pow_succ (Polynomial.X : ℝ[X]), ← pow_succ (1 - Polynomial.X : ℝ[X]),
          h1 (μ - (k + 1)), h2 (μ - (k + 1))]
        ring
      exact ⟨_, hderiv⟩
  obtain ⟨Q, hQ⟩ := hdvd j le_rfl
  rw [hQ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rcases hu with rfl | rfl
  · simp [zero_pow (by omega : μ - j ≠ 0)]
  · simp [zero_pow (by omega : μ - j ≠ 0)]

private lemma integral_mul_iterate_deriv_rodrigues {f : ℕ → ℝ → ℝ} (μ : ℕ)
    (hderiv : ∀ k < μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f k) (f (k + 1) u) u)
    (hcont : ∀ k ≤ μ, ContinuousOn (f k) (Set.Icc 0 1)) :
    ∫ u in (0 : ℝ)..1, f 0 u *
        (Polynomial.derivative^[μ] (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u =
      (-1 : ℝ) ^ μ * ∫ u in (0 : ℝ)..1, f μ u * (u ^ μ * (1 - u) ^ μ) := by
  let P : ℝ[X] := Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ
  have hstep : ∀ k ≤ μ,
      ∫ u in (0 : ℝ)..1, f 0 u * (Polynomial.derivative^[μ] P).eval u =
        (-1 : ℝ) ^ k *
          ∫ u in (0 : ℝ)..1, f k u * (Polynomial.derivative^[μ - k] P).eval u := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : k ≤ μ := Nat.le_of_succ_le hk
      have hkm : μ - k = (μ - (k + 1)) + 1 := by omega
      rw [ih hk1]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := f k) (u' := f (k + 1))
        (v := fun u ↦ (Polynomial.derivative^[μ - (k + 1)] P).eval u)
        (v' := fun u ↦ (Polynomial.derivative^[μ - k] P).eval u)
        (a := 0) (b := 1)
        (fun u hu ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hu
          exact hderiv k (by omega) u hu)
        (fun u _ ↦ by
          rw [hkm]
          exact hasDerivAt_rodrigues_poly μ (μ - (k + 1)) u)
        ((hcont (k + 1) hk).intervalIntegrable_of_Icc zero_le_one)
        ((Polynomial.continuous _).continuousOn.intervalIntegrable_of_Icc zero_le_one)
      have hb0 : (Polynomial.derivative^[μ - (k + 1)] P).eval 0 = 0 :=
        eval_iterate_deriv_pow_mul_one_sub_boundary (by omega) (Or.inl rfl)
      have hb1 : (Polynomial.derivative^[μ - (k + 1)] P).eval 1 = 0 :=
        eval_iterate_deriv_pow_mul_one_sub_boundary (by omega) (Or.inr rfl)
      rw [hb0, hb1, mul_zero, mul_zero, sub_self] at hibp
      have hneg : ∫ u in (0 : ℝ)..1,
            f k u * (Polynomial.derivative^[μ - k] P).eval u =
          -(∫ u in (0 : ℝ)..1,
            f (k + 1) u * (Polynomial.derivative^[μ - (k + 1)] P).eval u) := by
        linarith [hibp]
      rw [hneg, pow_succ]
      ring
  have hfin := hstep μ le_rfl
  rw [Nat.sub_self, Function.iterate_zero_apply] at hfin
  refine hfin.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp [P]

private lemma shiftedLegendre_eq_rodrigues (μ : ℕ) (u : ℝ) :
    (μ.factorial : ℝ) * (Polynomial.legendre μ).eval (1 - 2 * u) =
      (Polynomial.derivative^[μ]
        (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u := by
  rw [Polynomial.legendre_eval, show (1 - (1 - 2 * u)) / 2 = u by ring]
  have hrod := congr_arg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq μ)
  have hiter : ∀ n (q : ℤ[X]),
      Polynomial.map (algebraMap ℤ ℝ) (Polynomial.derivative^[n] q) =
        Polynomial.derivative^[n] (Polynomial.map (algebraMap ℤ ℝ) q) := by
    intro n q
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih q]
      simp only [Polynomial.derivative_map]
  rw [Polynomial.map_mul, Polynomial.map_natCast, hiter, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hrod
  have hev := congr_arg (Polynomial.eval u) hrod
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, ← Polynomial.eval₂_eq_eval_map,
    ← Polynomial.aeval_def] at hev
  exact hev

private lemma iq_moment_eq (ε : ℝ) (μ : ℕ) :
    ∫ t in (-1 : ℝ)..1, iqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      (2 / (2 * (μ : ℝ) + 1)) *
        (iqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2m : 2 * (μ : ℝ) + 1 ≠ 0 := by positivity
  rw [show (2 / (2 * (μ : ℝ) + 1)) *
      (iqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) =
      (4 * Real.pi)⁻¹ * (iqSphericalCoeff μ ε * ε ^ (2 * μ)) by
    field_simp [hpi, h2m]; ring]
  rw [iqSphericalCoeff_eq_euler_integral ε μ]
  have hsub : ∫ t in (-1 : ℝ)..1,
        iqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      2 * ∫ u in (0 : ℝ)..1, (1 + 4 * ε ^ 2 * u)⁻¹ * (Polynomial.legendre μ).eval (1 - 2 * u) := by
    have hs := intervalIntegral.integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
      (fun t ↦ iqProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t)
      two_ne_zero 1
    simp only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by ring, smul_eq_mul] at hs
    have hcongr : ∫ u in (0 : ℝ)..1,
          iqProfile ε (Real.sqrt (2 - 2 * (1 - 2 * u))) * (Polynomial.legendre μ).eval (1 - 2 * u) =
        ∫ u in (0 : ℝ)..1, (1 + 4 * ε ^ 2 * u)⁻¹ * (Polynomial.legendre μ).eval (1 - 2 * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hu0 : 0 ≤ u := hu.1
      rw [iqProfile_def, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 - 2 * (1 - 2 * u))]
      congr 2; ring
    rw [← hcongr]; linarith
  rw [hsub]
  let f : ℕ → ℝ → ℝ := fun k u ↦
    (-1 : ℝ) ^ k * (k.factorial : ℝ) * (4 * ε ^ 2) ^ k * (1 + 4 * ε ^ 2 * u) ^ (-(k + 1 : ℤ))
  have hf_deriv (k : ℕ) (_ : k < μ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (f k) (f (k + 1) u) u := by
    have hu0 : 0 ≤ u := hu.1
    have hden : 1 + 4 * ε ^ 2 * u ≠ 0 := by positivity
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 4 * ε ^ 2 * x) (4 * ε ^ 2) u := by
      simpa using ((hasDerivAt_id u).const_mul (4 * ε ^ 2)).const_add 1
    have hzp := (hasDerivAt_zpow (-(k + 1 : ℤ)) (1 + 4 * ε ^ 2 * u) (Or.inl hden)).comp u hlin
    refine ((hzp.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ) * (4 * ε ^ 2) ^ k))).congr_deriv ?_
    dsimp only [f]
    rw [pow_succ (-1 : ℝ) k, Nat.factorial_succ, Nat.cast_mul, pow_succ (4 * ε ^ 2) k]
    push_cast
    rw [show -((k : ℤ) + 1) - 1 = -((k : ℤ) + 1 + 1) by omega]
    ring
  have hf_cont (k : ℕ) (_ : k ≤ μ) : ContinuousOn (f k) (Set.Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.zpow₀ (by fun_prop) _ fun u hu ↦ Or.inl (by have := hu.1; positivity)
  have hibp := integral_mul_iterate_deriv_rodrigues μ hf_deriv hf_cont
  have hrod_int : ∫ u in (0 : ℝ)..1,
        (1 + 4 * ε ^ 2 * u)⁻¹ * (Polynomial.legendre μ).eval (1 - 2 * u) =
      (μ.factorial : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1,
        f 0 u * (Polynomial.derivative^[μ]
          (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← shiftedLegendre_eq_rodrigues μ u]
    have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
    dsimp only [f]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, zpow_neg]
    norm_cast
    field_simp [hmf]
    ring
  rw [hrod_int, hibp]
  have hflip : ∫ u in (0 : ℝ)..1, f μ u * (u ^ μ * (1 - u) ^ μ) =
      (-1 : ℝ) ^ μ * (μ.factorial : ℝ) * ∫ u in (0 : ℝ)..1,
        (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
          (1 + 4 * ε ^ 2 * (1 - u)) := by
    have hsym := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun u ↦ (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * u)) ^ μ / (1 + 4 * ε ^ 2 * u)) 1
    simp only [sub_zero, sub_self] at hsym
    have hcongr_flip : ∫ u in (0 : ℝ)..1,
          (4 * ε ^ 2 * (1 - u) * (1 - (1 - u)) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
            (1 + 4 * ε ^ 2 * (1 - u)) =
        ∫ u in (0 : ℝ)..1,
          (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
            (1 + 4 * ε ^ 2 * (1 - u)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring_nf
    rw [← hcongr_flip, hsym, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hden : 1 + 4 * ε ^ 2 * u ≠ 0 := by positivity
    dsimp only [f]
    rw [zpow_neg, show ((μ : ℤ) + 1) = ((μ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      div_pow, pow_succ (1 + 4 * ε ^ 2 * u) μ, mul_pow, mul_pow, mul_pow]
    field_simp [hden]
    ring
  rw [hflip]
  have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
  have hsign : (-1 : ℝ) ^ μ * (-1 : ℝ) ^ μ = 1 := by rw [← mul_pow]; norm_num
  calc 2 * ((μ.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ μ * ((-1 : ℝ) ^ μ * (μ.factorial : ℝ) *
          ∫ u in (0 : ℝ)..1,
            (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
              (1 + 4 * ε ^ 2 * (1 - u)))))
      = 2 * ((μ.factorial : ℝ)⁻¹ * (μ.factorial : ℝ)) * ((-1 : ℝ) ^ μ * (-1 : ℝ) ^ μ) *
          ∫ u in (0 : ℝ)..1,
            (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
              (1 + 4 * ε ^ 2 * (1 - u)) := by ring
    _ = (4 * Real.pi)⁻¹ * (8 * Real.pi * ∫ u in (0 : ℝ)..1,
          (4 * ε ^ 2 * u * (1 - u) / (1 + 4 * ε ^ 2 * (1 - u))) ^ μ /
            (1 + 4 * ε ^ 2 * (1 - u))) := by
        rw [inv_mul_cancel₀ hmf, hsign]; field_simp [hpi]; ring

/-- Exact Legendre `HasSum` expansion of the inverse quadratic (IQ) zonal kernel on `[-1, 1]` for
every `ε : ℝ`. -/
theorem hasSum_legendre_iqProfile (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun μ : ℕ ↦
        (iqSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval t)
      (iqProfile ε (Real.sqrt (2 - 2 * t))) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ iqProfile ε (Real.sqrt (2 - 2 * s))) (Icc (-1) 1) := by
    refine ContinuousOn.congr (f := fun s : ℝ ↦ (1 + ε ^ 2 * (2 - 2 * s))⁻¹)
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ 1 + ε ^ 2 * (2 - 2 * s)) (Icc (-1) 1)).inv₀
        fun s hs ↦ by have : 0 ≤ 2 - 2 * s := by { linarith [hs.2] }; positivity)
      fun s hs ↦ ?_
    dsimp only; rw [iqProfile_def, mul_pow, Real.sq_sqrt (by linarith [hs.2] : 0 ≤ 2 - 2 * s)]
  exact hasSum_legendre_of_integral_eq hcont
    (summable_abs_mul_deg_div_eight_pi (summable_iqSphericalCoeff_mul_pow_mul_deg_pow ε 1))
    (iq_moment_eq ε) ht

/-- Exact Mercer spherical harmonic `HasSum` expansion of the inverse quadratic (IQ) radial
kernel on $\mathbb{S}^2$ for every `ε : ℝ`. -/
theorem hasSum_mercer_iqProfile (ε : ℝ) (x y : S2) :
    HasSum (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (iqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (iqProfile ε ‖(x : E3) - (y : E3)‖) :=
  hasSum_mercer_of_hasSum_legendre (fun _ ht ↦ hasSum_legendre_iqProfile ε ht) x y

/-- Explicit `tsum` form of the Mercer spherical harmonic expansion for the inverse quadratic (IQ)
radial kernel on $\mathbb{S}^2$. -/
theorem tsum_mercer_iqProfile (ε : ℝ) (x y : S2) :
    (∑' μ : ℕ, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (iqSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp) =
      iqProfile ε ‖(x : E3) - (y : E3)‖ :=
  (hasSum_mercer_iqProfile ε x y).tsum_eq

private lemma integral_neg_one_one_pow_mul_one_sub_sq_pow (n μ : ℕ) :
    ∫ v in (-1 : ℝ)..1, v ^ n * (1 - v ^ 2) ^ μ =
      if Even n then
        Real.Gamma ((n / 2 : ℕ) + 1 / 2 : ℝ) * (μ.factorial : ℝ) /
          Real.Gamma ((n / 2 : ℕ) + (μ : ℝ) + 3 / 2)
      else 0 := by
  split_ifs with hn
  · obtain ⟨j, rfl⟩ := hn
    have heven : ∀ v : ℝ, (-v) ^ (j + j) * (1 - (-v) ^ 2) ^ μ =
        v ^ (j + j) * (1 - v ^ 2) ^ μ := fun v ↦ by
      rw [show j + j = 2 * j by omega, pow_mul, neg_sq, ← pow_mul]
    have hsplit : ∫ v in (-1 : ℝ)..1, v ^ (j + j) * (1 - v ^ 2) ^ μ =
        2 * ∫ v in (0 : ℝ)..1, v ^ (j + j) * (1 - v ^ 2) ^ μ := by
      have hs := intervalIntegral.integral_comp_neg
        (fun v : ℝ ↦ v ^ (j + j) * (1 - v ^ 2) ^ μ) (a := (-1 : ℝ)) (b := 0)
      rw [neg_neg, neg_zero] at hs
      have hcongr_neg : ∫ x in (-1 : ℝ)..0, (-x) ^ (j + j) * (1 - (-x) ^ 2) ^ μ =
          ∫ x in (-1 : ℝ)..0, x ^ (j + j) * (1 - x ^ 2) ^ μ :=
        intervalIntegral.integral_congr fun x _ ↦ heven x
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (-1 : ℝ)) (b := 0) (c := 1)
        ((by fun_prop : Continuous fun v : ℝ ↦
          v ^ (j + j) * (1 - v ^ 2) ^ μ).intervalIntegrable (-1) 0)
        ((by fun_prop : Continuous fun v : ℝ ↦
          v ^ (j + j) * (1 - v ^ 2) ^ μ).intervalIntegrable 0 1)
      linarith
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
      (g := fun u : ℝ ↦ u ^ ((j : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((μ : ℝ) + 1 - 1))
      (continuous_pow 2).continuousOn
      (fun t _ ↦ (hasDerivAt_pow 2 t).congr_deriv (by ring))
      (fun t ht ↦ by rw [min_eq_left zero_le_one] at ht; linarith [ht.1])
    rw [zero_pow two_ne_zero, one_pow,
      TauCeti.integral_rpow_mul_one_sub_rpow (a := (j : ℝ) + 1 / 2) (b := (μ : ℝ) + 1)
        (by positivity) (by positivity),
      ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial,
      show (j : ℝ) + 1 / 2 + ((μ : ℝ) + 1) = (j : ℝ) + (μ : ℝ) + 3 / 2 by ring] at hsub
    rw [show j + j = 2 * j by omega] at hsplit
    rw [show j + j = 2 * j by omega, Nat.mul_div_right _ two_pos]
    dsimp only [Function.comp_apply] at hsub
    have hcongr : ∫ t in (0 : ℝ)..1,
          ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ ((μ : ℝ) + 1 - 1)) * (2 * t) =
        2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ μ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by
        rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ by simpa using hx) (measure_singleton 0)
      filter_upwards [hne0] with t ht0 ht_mem
      rw [Set.uIoc_of_le zero_le_one] at ht_mem
      have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1.le (Ne.symm ht0)
      have ht_pow : (t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * t = t ^ (2 * j) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht_pos, show ((2 : ℕ) : ℝ) * ((j : ℝ) + 1 / 2 - 1) + 1 =
          ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [add_sub_cancel_right, Real.rpow_natCast]
      calc ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ μ) * (2 * t)
          = 2 * (((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * t) * (1 - t ^ 2) ^ μ) := by ring
        _ = 2 * (t ^ (2 * j) * (1 - t ^ 2) ^ μ) := by rw [ht_pow]
    rw [hsplit, ← hcongr, hsub]
  · have hodd : ∀ v : ℝ, (-v) ^ n * (1 - (-v) ^ 2) ^ μ = -(v ^ n * (1 - v ^ 2) ^ μ) := fun v ↦ by
      have hno : Odd n := Nat.not_even_iff_odd.mp hn
      rw [Odd.neg_pow hno, neg_sq]; ring
    have hs := intervalIntegral.integral_comp_neg
      (fun v : ℝ ↦ v ^ n * (1 - v ^ 2) ^ μ) (a := (-1 : ℝ)) (b := 1)
    have hcongr_odd : ∫ x in (-1 : ℝ)..1, (-x) ^ n * (1 - (-x) ^ 2) ^ μ =
        -(∫ x in (-1 : ℝ)..1, x ^ n * (1 - x ^ 2) ^ μ) := by
      simp_rw [hodd, intervalIntegral.integral_neg]
    rw [neg_neg, intervalIntegral.integral_symm] at hs
    have heq : (∫ x in (-1 : ℝ)..1, (-x) ^ n * (1 - (-x) ^ 2) ^ μ) =
        ∫ x in (-1 : ℝ)..1, x ^ n * (1 - x ^ 2) ^ μ := by
      rw [← hs, intervalIntegral.integral_symm]
    linarith [hcongr_odd, heq]

private lemma ga_moment_eq (ε : ℝ) (μ : ℕ) :
    ∫ t in (-1 : ℝ)..1, gaProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      (2 / (2 * (μ : ℝ) + 1)) *
        (gaSphericalCoeff μ |ε| * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2m : 2 * (μ : ℝ) + 1 ≠ 0 := by positivity
  have hmf : (μ.factorial : ℝ) ≠ 0 := by positivity
  rw [show (2 / (2 * (μ : ℝ) + 1)) *
      (gaSphericalCoeff μ |ε| * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) =
      (4 * Real.pi)⁻¹ * (gaSphericalCoeff μ |ε| * ε ^ (2 * μ)) by
    field_simp [hpi, h2m]; ring]
  have hsub : ∫ t in (-1 : ℝ)..1,
        gaProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t =
      2 * ∫ u in (0 : ℝ)..1,
        Real.exp (-4 * ε ^ 2 * u) * (Polynomial.legendre μ).eval (1 - 2 * u) := by
    have hs := intervalIntegral.integral_comp_sub_mul (a := (0 : ℝ)) (b := 1)
      (fun t ↦ gaProfile ε (Real.sqrt (2 - 2 * t)) * (Polynomial.legendre μ).eval t)
      two_ne_zero 1
    simp only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by ring, smul_eq_mul] at hs
    have hcongr : ∫ u in (0 : ℝ)..1,
          gaProfile ε (Real.sqrt (2 - 2 * (1 - 2 * u))) *
            (Polynomial.legendre μ).eval (1 - 2 * u) =
        ∫ u in (0 : ℝ)..1,
          Real.exp (-4 * ε ^ 2 * u) * (Polynomial.legendre μ).eval (1 - 2 * u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [gaProfile_def, mul_pow, Real.sq_sqrt (by linarith [hu.1] : 0 ≤ 2 - 2 * (1 - 2 * u))]
      congr 2; ring
    rw [← hcongr]; linarith
  rw [hsub]
  let f : ℕ → ℝ → ℝ := fun k u ↦ (-4 * ε ^ 2) ^ k * Real.exp (-4 * ε ^ 2 * u)
  have hf_deriv (k : ℕ) (_ : k < μ) (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (f k) (f (k + 1) u) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -4 * ε ^ 2 * x) (-4 * ε ^ 2) u := by
      have h := (hasDerivAt_id u).const_mul (-4 * ε ^ 2)
      simpa only [id, mul_one] using h
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-4 * ε ^ 2 * x))
        (Real.exp (-4 * ε ^ 2 * u) * (-4 * ε ^ 2)) u := hlin.exp
    refine (hexp.const_mul ((-4 * ε ^ 2) ^ k)).congr_deriv ?_
    dsimp only [f]; rw [pow_succ]; ring
  have hf_cont (k : ℕ) (_ : k ≤ μ) : ContinuousOn (f k) (Set.Icc 0 1) := by
    dsimp only [f]; fun_prop
  have hibp := integral_mul_iterate_deriv_rodrigues μ hf_deriv hf_cont
  have hrod_int : ∫ u in (0 : ℝ)..1,
        Real.exp (-4 * ε ^ 2 * u) * (Polynomial.legendre μ).eval (1 - 2 * u) =
      (μ.factorial : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, f 0 u *
        (Polynomial.derivative^[μ] (Polynomial.X ^ μ * (1 - Polynomial.X) ^ μ : ℝ[X])).eval u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← shiftedLegendre_eq_rodrigues μ u]
    dsimp only [f]; simp only [pow_zero, one_mul]; field_simp [hmf]
  rw [hrod_int, hibp]
  have hv_sub : ∫ u in (0 : ℝ)..1, f μ u * (u ^ μ * (1 - u) ^ μ) =
      (-4 * ε ^ 2) ^ μ * Real.exp (-2 * ε ^ 2) / (2 * 4 ^ μ) *
        ∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ := by
    have hs := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      (fun u ↦ Real.exp (-4 * ε ^ 2 * u) * (u ^ μ * (1 - u) ^ μ)) (c := (1 / 2 : ℝ))
      (by norm_num) (1 / 2)
    rw [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, one_div, inv_inv, smul_eq_mul] at hs
    have hcongr_v : ∫ v in (-1 : ℝ)..1,
          Real.exp (-4 * ε ^ 2 * (2⁻¹ * v + 2⁻¹)) *
            ((2⁻¹ * v + 2⁻¹) ^ μ * (1 - (2⁻¹ * v + 2⁻¹)) ^ μ) =
        Real.exp (-2 * ε ^ 2) / (4 ^ μ) *
          ∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hexp_v : Real.exp (-4 * ε ^ 2 * (2⁻¹ * v + 2⁻¹)) =
          Real.exp (-2 * ε ^ 2) * Real.exp (-2 * ε ^ 2 * v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpow_v : (2⁻¹ * v + 2⁻¹) ^ μ * (1 - (2⁻¹ * v + 2⁻¹)) ^ μ = (1 - v ^ 2) ^ μ / 4 ^ μ := by
        rw [← mul_pow, show (2⁻¹ * v + 2⁻¹) * (1 - (2⁻¹ * v + 2⁻¹)) = (1 - v ^ 2) / 4 by ring,
          div_pow]
      rw [hexp_v, hpow_v]; ring
    rw [hcongr_v] at hs
    have hlhs_f : ∫ u in (0 : ℝ)..1, f μ u * (u ^ μ * (1 - u) ^ μ) =
        (-4 * ε ^ 2) ^ μ *
          ∫ u in (0 : ℝ)..1, Real.exp (-4 * ε ^ 2 * u) * (u ^ μ * (1 - u) ^ μ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [f]; ring
    have h4m : (4 : ℝ) ^ μ ≠ 0 := by positivity
    rw [hlhs_f, show ∫ u in (0 : ℝ)..1, Real.exp (-4 * ε ^ 2 * u) * (u ^ μ * (1 - u) ^ μ) =
        (2 : ℝ)⁻¹ * (Real.exp (-2 * ε ^ 2) / 4 ^ μ *
          ∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ) by linarith [hs]]
    ring
  rw [hv_sub]
  let G : ℕ → ℝ → ℝ := fun n v ↦ ((-2 * ε ^ 2) ^ n / (n.factorial : ℝ) * v ^ n) * (1 - v ^ 2) ^ μ
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ (2 * ε ^ 2) ^ n / (n.factorial : ℝ)
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous (G n)).aestronglyMeasurable
  have hG_le (n : ℕ) : ∀ᵐ v ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖G n v‖ ≤ bound n v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv1 : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
    have hv2 : 0 ≤ 1 - v ^ 2 := by nlinarith [sq_abs v, abs_le.mp hv1]
    have h1v2 : (1 - v ^ 2) ^ μ ≤ 1 := pow_le_one₀ hv2 (by linarith [sq_nonneg v])
    have habs_2e : |-2 * ε ^ 2| = 2 * ε ^ 2 := by
      rw [show -2 * ε ^ 2 = -(2 * ε ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, habs_2e,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg (pow_nonneg hv2 μ)]
    calc (2 * ε ^ 2) ^ n / (n.factorial : ℝ) * |v| ^ n * (1 - v ^ 2) ^ μ
        ≤ (2 * ε ^ 2) ^ n / (n.factorial : ℝ) * 1 * 1 := by
          gcongr; exact pow_le_one₀ (abs_nonneg v) hv1
      _ = bound n v := by dsimp [bound]; ring
  have hbound_int : Integrable (fun v ↦ ∑' n, bound n v) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have hs : IntegrableOn (fun _ : ℝ ↦ ∑' n : ℕ, (2 * ε ^ 2) ^ n / (n.factorial : ℝ))
        (Ioc (-1 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    exact hs
  have hlim : ∀ᵐ v ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun n ↦ G n v) (Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    have hexp : HasSum (fun n : ℕ ↦ (-2 * ε ^ 2 * v) ^ n / (n.factorial : ℝ))
        (Real.exp (-2 * ε ^ 2 * v)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-2 * ε ^ 2 * v)
    refine (hexp.mul_right ((1 - v ^ 2) ^ μ)).congr_fun fun n ↦ ?_
    dsimp only [G]; rw [mul_pow]; ring
  have hdom := hasSum_integral_of_dominated_convergence bound hG_meas hG_le
    (Eventually.of_forall fun _ ↦ Real.summable_pow_div_factorial (2 * ε ^ 2)) hbound_int hlim
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
  have hterm (n : ℕ) : ∫ v in Ioc (-1 : ℝ) 1, G n v =
      if Even n then
        ((2 * ε ^ 2) ^ n / (n.factorial : ℝ)) *
          (Real.Gamma ((n / 2 : ℕ) + 1 / 2 : ℝ) * (μ.factorial : ℝ) /
            Real.Gamma ((n / 2 : ℕ) + (μ : ℝ) + 3 / 2))
      else 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show G n = fun v ↦ ((-2 * ε ^ 2) ^ n / (n.factorial : ℝ)) * (v ^ n * (1 - v ^ 2) ^ μ) by
        ext v; dsimp [G]; ring,
      intervalIntegral.integral_const_mul, integral_neg_one_one_pow_mul_one_sub_sq_pow]
    split_ifs with hn
    · obtain ⟨j, rfl⟩ := hn
      rw [show j + j = 2 * j by omega, pow_mul (-2 * ε ^ 2),
        show (-2 * ε ^ 2) ^ 2 = (2 * ε ^ 2) ^ 2 by ring, ← pow_mul]
    · simp
  simp_rw [hterm] at hdom
  have heven_sum : HasSum
      (fun j : ℕ ↦ (2 * ε ^ 2) ^ (2 * j) / ((2 * j).factorial : ℝ) *
        (Real.Gamma ((j : ℝ) + 1 / 2) * (μ.factorial : ℝ) /
          Real.Gamma ((j : ℝ) + (μ : ℝ) + 3 / 2)))
      (∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ) := by
    let g2 : ℕ → ℕ := fun j ↦ 2 * j
    have hinj : Function.Injective g2 := fun a b h ↦ by dsimp [g2] at h; omega
    have hcomp := (hinj.hasSum_iff (f := fun n : ℕ ↦ if Even n then
        (2 * ε ^ 2) ^ n / (n.factorial : ℝ) *
          (Real.Gamma ((n / 2 : ℕ) + 1 / 2 : ℝ) * (μ.factorial : ℝ) /
            Real.Gamma ((n / 2 : ℕ) + (μ : ℝ) + 3 / 2)) else 0)
      (a := ∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ)
      (fun n hn ↦ by
        have hno : ¬ Even n := fun ⟨j, hj⟩ ↦ hn ⟨j, by dsimp [g2]; omega⟩
        simp [hno])).mpr hdom
    refine hcomp.congr_fun fun j ↦ ?_
    have hev : Even (2 * j) := ⟨j, by omega⟩
    change _ = if Even (g2 j) then _ else _
    dsimp only [g2]
    split_ifs
    simp only [Nat.mul_div_right _ two_pos]
  have hterm_j (j : ℕ) :
      (2 * ε ^ 2) ^ (2 * j) / ((2 * j).factorial : ℝ) *
          (Real.Gamma ((j : ℝ) + 1 / 2) * (μ.factorial : ℝ) /
            Real.Gamma ((j : ℝ) + (μ : ℝ) + 3 / 2)) =
        Real.sqrt Real.pi * (μ.factorial : ℝ) *
          ((ε ^ 2) ^ (2 * j) / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (μ : ℝ) + 3 / 2))) := by
    rw [Real.Gamma_nat_add_half_eq_factorial j]
    have h2j : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hG : Real.Gamma ((j : ℝ) + (μ : ℝ) + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [pow_mul (2 * ε ^ 2) 2 j, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_pow 4 ((ε ^ 2) ^ 2) j, ← pow_mul (ε ^ 2) 2 j, mul_comm 2 j]
    field_simp [h2j, hjf, h4j, hG]
  simp_rw [hterm_j] at heven_sum
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases Nat.eq_zero_or_pos μ with rfl | hμ
    · simp only [abs_zero, gaSphericalCoeff_zero, Nat.cast_zero, zero_add, mul_zero, pow_zero,
        mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
        one_mul, Nat.factorial_zero, Nat.cast_one, inv_one] at heven_sum ⊢
      have heq0 : ∫ v in (-1 : ℝ)..1, Real.exp (0 * v) =
          Real.sqrt Real.pi / Real.Gamma (3 / 2) := by
        have h0 : ∀ j : ℕ, (if j = 0 then Real.sqrt Real.pi / Real.Gamma (3 / 2) else 0) =
            Real.sqrt Real.pi * ((0 : ℝ) ^ (2 * j) /
              ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + 0 + 3 / 2))) := by
          intro j
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp [div_eq_mul_inv]
          · simp [zero_pow (by omega : 2 * j ≠ 0), hj.ne']
        simp_rw [← h0] at heven_sum
        exact ((hasSum_ite_eq 0 (Real.sqrt Real.pi / Real.Gamma (3 / 2))).unique heven_sum).symm
      have hsp : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [heq0, hsp]
      field_simp [hpi]
    · simp [zero_pow hμ.ne', zero_pow (by omega : 2 * μ ≠ 0)]
  · have hpos : 0 < |ε| := abs_pos.mpr hε
    have hbessel := Real.hasSum_besselI ((μ : ℝ) + 1 / 2) (2 * |ε| ^ 2)
    have hbes_eq : HasSum
        (fun j : ℕ ↦ (ε ^ 2) ^ (2 * j) /
          ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (μ : ℝ) + 3 / 2)))
        (Real.besselI ((μ : ℝ) + 1 / 2) (2 * |ε| ^ 2) / ((ε ^ 2) ^ μ * |ε|)) := by
      have hb' := hbessel.div_const ((ε ^ 2) ^ μ * |ε|)
      refine hb'.congr_fun fun j ↦ ?_
      rw [sq_abs, show 2 * ε ^ 2 / 2 = ε ^ 2 by ring]
      have hr : (ε ^ 2) ^ (2 * (j : ℝ) + ((μ : ℝ) + 1 / 2)) =
          ((ε ^ 2) ^ μ * |ε|) * (ε ^ 2) ^ (2 * j) := by
        rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_mul hpos.le,
          show ((2 : ℕ) : ℝ) * (2 * (j : ℝ) + ((μ : ℝ) + 1 / 2)) =
            (((2 * μ + 1) + 4 * j : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_add, pow_succ, pow_mul |ε| 2 μ,
          show 4 * j = 2 * (2 * j) by omega, pow_mul |ε| 2 (2 * j)]
        norm_cast
      have hne_d : (ε ^ 2) ^ μ * |ε| ≠ 0 := by positivity
      rw [hr, show (j : ℝ) + ((μ : ℝ) + 1 / 2) + 1 = (j : ℝ) + (μ : ℝ) + 3 / 2 by ring]
      field_simp [hne_d]
    have hint_val : ∫ v in (-1 : ℝ)..1, Real.exp (-2 * ε ^ 2 * v) * (1 - v ^ 2) ^ μ =
        Real.sqrt Real.pi * (μ.factorial : ℝ) *
          (Real.besselI ((μ : ℝ) + 1 / 2) (2 * |ε| ^ 2) / ((ε ^ 2) ^ μ * |ε|)) :=
      heven_sum.unique (hbes_eq.mul_left (Real.sqrt Real.pi * (μ.factorial : ℝ)))
    rw [hint_val, gaSphericalCoeff_of_pos μ hpos, sq_abs]
    have hsp : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hpow_neg : (-4 * ε ^ 2) ^ μ = (-1 : ℝ) ^ μ * 4 ^ μ * (ε ^ 2) ^ μ := by
      rw [show -4 * ε ^ 2 = (-1 : ℝ) * 4 * ε ^ 2 by ring, mul_pow, mul_pow]
    have hsign : (-1 : ℝ) ^ μ * (-1 : ℝ) ^ μ = 1 := by rw [← mul_pow]; norm_num
    have hpow21 : |ε| ^ (2 * μ + 1) = (ε ^ 2) ^ μ * |ε| := by rw [pow_succ, pow_mul, sq_abs]
    have hpow2 : ε ^ (2 * μ) = (ε ^ 2) ^ μ := by rw [pow_mul]
    rw [hpow_neg, hsp, hpow21, hpow2]
    have h4m : (4 : ℝ) ^ μ ≠ 0 := by positivity
    have he2m : (ε ^ 2) ^ μ ≠ 0 := by positivity
    have habs_ne : |ε| ≠ 0 := hpos.ne'
    calc 2 * ((μ.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ μ * ((-1 : ℝ) ^ μ * 4 ^ μ * (ε ^ 2) ^ μ *
          Real.exp (-2 * ε ^ 2) / (2 * 4 ^ μ) *
          (Real.sqrt Real.pi * (μ.factorial : ℝ) *
            (Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) / ((ε ^ 2) ^ μ * |ε|))))))
        = ((μ.factorial : ℝ)⁻¹ * (μ.factorial : ℝ)) * ((-1 : ℝ) ^ μ * (-1 : ℝ) ^ μ) *
            (4 ^ μ / 4 ^ μ) * ((ε ^ 2) ^ μ / (ε ^ 2) ^ μ) *
            (Real.sqrt Real.pi * Real.exp (-2 * ε ^ 2) *
              Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) / |ε|) := by ring
      _ = 1 * 1 * 1 * 1 *
            (Real.sqrt Real.pi * Real.exp (-2 * ε ^ 2) *
              Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) / |ε|) := by
            rw [inv_mul_cancel₀ hmf, hsign, div_self h4m, div_self he2m]
      _ = (4 * Real.pi)⁻¹ * (4 * (Real.pi * Real.sqrt Real.pi) / ((ε ^ 2) ^ μ * |ε|) *
            Real.exp (-2 * ε ^ 2) * Real.besselI ((μ : ℝ) + 1 / 2) (2 * ε ^ 2) * (ε ^ 2) ^ μ) := by
            field_simp [hpi, he2m, habs_ne]

/-- Exact Legendre `HasSum` expansion of the Gaussian (GA) zonal kernel on `[-1, 1]` for every
`ε : ℝ` (using `|ε|` in `gaSphericalCoeff` so negative `ε` matches the even kernel). -/
theorem hasSum_legendre_gaProfile_abs (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun μ : ℕ ↦
        (gaSphericalCoeff μ |ε| * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval t)
      (gaProfile ε (Real.sqrt (2 - 2 * t))) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ gaProfile ε (Real.sqrt (2 - 2 * s))) (Icc (-1) 1) := by
    refine ContinuousOn.congr (f := fun s : ℝ ↦ Real.exp (-(ε ^ 2 * (2 - 2 * s))))
      (by fun_prop) fun s hs ↦ ?_
    dsimp only
    rw [gaProfile_def, mul_pow, Real.sq_sqrt (by linarith [hs.2] : 0 ≤ 2 - 2 * s)]
  have habs : Summable fun μ : ℕ ↦
      |gaSphericalCoeff μ |ε| * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))| := by
    have hs := summable_abs_mul_deg_div_eight_pi
      (summable_gaSphericalCoeff_mul_pow_mul_deg_pow |ε| 1)
    refine hs.congr fun μ ↦ ?_
    rw [show ε ^ (2 * μ) = |ε| ^ (2 * μ) by rw [pow_mul, ← sq_abs ε, ← pow_mul]]
  exact hasSum_legendre_of_integral_eq hcont habs (ga_moment_eq ε) ht

/-- Exact Legendre `HasSum` expansion of the Gaussian (GA) zonal kernel on `[-1, 1]` for all
nonnegative shape parameters `0 ≤ ε`. -/
theorem hasSum_legendre_gaProfile {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun μ : ℕ ↦
        (gaSphericalCoeff μ ε * ε ^ (2 * μ) * ((2 * (μ : ℝ) + 1) / (8 * Real.pi))) *
          (Polynomial.legendre μ).eval t)
      (gaProfile ε (Real.sqrt (2 - 2 * t))) := by
  simpa only [abs_of_nonneg hε] using hasSum_legendre_gaProfile_abs ε ht

/-- Exact Mercer spherical harmonic `HasSum` expansion of the Gaussian (GA) radial kernel on
$\mathbb{S}^2$ for every `ε : ℝ` (with `|ε|` ensuring sign consistency for `ε < 0`). -/
theorem hasSum_mercer_gaProfile_abs (ε : ℝ) (x y : S2) :
    HasSum (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (gaSphericalCoeff μ |ε| * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (gaProfile ε ‖(x : E3) - (y : E3)‖) :=
  hasSum_mercer_of_hasSum_legendre (fun _ ht ↦ hasSum_legendre_gaProfile_abs ε ht) x y

/-- Exact Mercer spherical harmonic `HasSum` expansion of the Gaussian (GA) radial kernel on
$\mathbb{S}^2$ for all nonnegative shape parameters `0 ≤ ε`. -/
theorem hasSum_mercer_gaProfile {ε : ℝ} (hε : 0 ≤ ε) (x y : S2) :
    HasSum (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (gaSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (gaProfile ε ‖(x : E3) - (y : E3)‖) := by
  simpa only [abs_of_nonneg hε] using hasSum_mercer_gaProfile_abs ε x y

/-- Explicit `tsum` form of the Mercer spherical harmonic expansion for the Gaussian (GA) radial
kernel on $\mathbb{S}^2$ for `0 ≤ ε`. -/
theorem tsum_mercer_gaProfile {ε : ℝ} (hε : 0 ≤ ε) (x y : S2) :
    (∑' μ : ℕ, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (gaSphericalCoeff μ ε * ε ^ (2 * μ) *
            SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp) =
      gaProfile ε ‖(x : E3) - (y : E3)‖ :=
  (hasSum_mercer_gaProfile hε x y).tsum_eq

end RadialBasis


end

end Papers.arxiv_2001_04557
