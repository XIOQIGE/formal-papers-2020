module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2010_12875.Defs
public import TauCeti.Probability.Distributions.Nakagami.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Interference-Free CH-UAV RF Link Performance Analysis (Sections II-B & IV-A)

Formalizes the Nakagami-$m$ channel power gain distribution, 3D spherical radial distance
distribution, interference-free CH-UAV SNR cumulative distribution function and coverage
probability, high-SNR asymptotic coverage probability, and diversity order in Sections II-B
and IV-A of
`arXiv:2010.12875v2`.

## Main declarations

* `nakagamiGainPDF_eq_gammaPDFReal`, `integral_nakagamiGainPDF_eq_one`,
  `nakagamiGainCDF_eq_regularizedGamma`, `nakagamiGainCDF_eq_integral`,
  `cdf_nakagamiMeasure_map_sq`, `nakagamiGainCDF_bounds`: Nakagami-$m$ power gain PDF, CDF
  identities in terms of `ProbabilityTheory.gammaPDFReal`, `TauCeti.regularizedGamma`, and
  `TauCeti.Probability.nakagamiMeasure`, and small-argument bounds (Section II-B, Eqs. (12)–(13),
  and Section IV-A, Eq. (25)).
* `ballRadiusCDF_eq_spherical_integral`, `uniform_ball_norm_cdf_eq_ballRadiusCDF`,
  `hasDerivAt_ballRadiusCDF`, `integral_ballRadiusPDF_eq_one`: 3D uniform ball radial distance CDF
  via spherical integration, Euclidean norm pushforward, and derivative relation with the radial PDF
  (Section II-B, Lemma 3, Eqs. (14)–(16)).
* `rfFreeSnrCDF_inner_integral`, `rfFreeSnrCDF_eq_integral`, `rfFreeSnr_prob_le_eq_rfFreeSnrCDF`,
  `rfFreeCovProb_eq_sum`: interference-free CH-UAV SNR CDF, independent random-variable law
  derivation, and coverage probability in terms of lower incomplete gamma functions (Theorem 3,
  Eqs. (21)–(24)).
* `rfFreeAsympCovProb_eq_integral`, `rfFreeDiversityOrder_eq`,
  `rfFreeCovProb_asymp_ratio_tendsto_one`, `rfFreeDiversityOrder_exact_eq`: high-SNR asymptotic
  coverage probability, exact-to-asymptotic outage ratio limit, and exact diversity order $m$ in
  the interference-free case (Section IV-A, Eqs. (25)–(26), and Corollary 2).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-B `\label{nakagamipdf}`, `\label{nakagamicdf}`,
  `\label{pdfdkj}`, Eqs. (12)–(16), Lemma 3; Section IV-A `\label{rflink}`, `\label{cdfrkj}`,
  `\label{cdfrkjnoin}`, `\label{I0}`, `\label{cpkj5}`, `\label{asymnakagamicdf}`,
  `\label{asympcpnoise}`, Eqs. (20)–(26), Theorem 3, Corollary 2).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. Nakagami-$m$ Channel Power Gain Distribution (Section II-B, Eqs. (12)–(13)) -/

/-- For integer fading parameter $m \ge 1$, average power $\Omega > 0$, and $x > 0$, the
Nakagami-$m$ channel power gain PDF `nakagamiGainPDF m Ω x` equals the Gamma PDF
`ProbabilityTheory.gammaPDFReal m (m / Ω) x` (Section II-B, Eq. (12)). -/
theorem nakagamiGainPDF_eq_gammaPDFReal {m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ}
    (hΩ : 0 < Ω) (hx : 0 < x) :
    nakagamiGainPDF m Ω x = ProbabilityTheory.gammaPDFReal m ((m : ℝ) / Ω) x := by
  rw [nakagamiGainPDF_of_pos hm hΩ hx, TauCeti.Probability.gammaPDFReal_nat_eq hm hx.le, neg_mul]
  ring

/-- The Nakagami-$m$ channel power gain PDF integrates to $1$ over $(0, \infty)$ for integer
$m \ge 1$ and $\Omega > 0$ (Section II-B, Eq. (12)). -/
theorem integral_nakagamiGainPDF_eq_one {m : ℕ} (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ x in Ioi (0 : ℝ), nakagamiGainPDF m Ω x = 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm' hΩ
  have hgam := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm' hr (fun _ ↦ (1 : ℝ))
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm' hr
  rw [integral_const, probReal_univ, one_smul] at hgam
  rw [hgam]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, mul_one, ← TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    nakagamiGainPDF_eq_gammaPDFReal hm hΩ hx]

/-- For integer $m \ge 1$, $\Omega > 0$, and $x \ge 0$, the Nakagami-$m$ channel power gain CDF
equals the regularized lower incomplete gamma function $P(m, m x / \Omega)$
(Section II-B, Eq. (13)). -/
theorem nakagamiGainCDF_eq_regularizedGamma {m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ}
    (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    nakagamiGainCDF m Ω x = TauCeti.regularizedGamma m ((m : ℝ) / Ω * x) := by
  have hm0 : m ≠ 0 := by omega
  have harg : 0 ≤ (m : ℝ) / Ω * x :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) hΩ.le) hx
  rw [nakagamiGainCDF_of_nonneg m Ω hx, TauCeti.regularizedGamma_natCast hm0 harg]
  have hsum :
      (∑ i ∈ Finset.range m,
        ((m : ℝ) / Ω) ^ (m - i - 1) * (x ^ (m - i - 1) / ((m - i - 1).factorial : ℝ)) *
          Real.exp (-((m : ℝ) / Ω) * x)) =
      Real.exp (-((m : ℝ) / Ω * x)) *
        ∑ j ∈ Finset.range m, ((m : ℝ) / Ω * x) ^ j / (j.factorial : ℝ) := by
    have hrefl := Finset.sum_range_reflect
      (fun j ↦ ((m : ℝ) / Ω * x) ^ j / (j.factorial : ℝ)) m
    rw [← hrefl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : m - 1 - i = m - i - 1 := by omega
    rw [hidx, mul_pow, neg_mul]
    ring
  rw [hsum]

/-- For integer $m \ge 1$, $\Omega > 0$, and $x \ge 0$, `nakagamiGainCDF m Ω x` equals the
integral $\int_0^x f_g(t)\,dt$ of `nakagamiGainPDF m Ω` (Section II-B, Eqs. (12)–(13)). -/
theorem nakagamiGainCDF_eq_integral {m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ}
    (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    nakagamiGainCDF m Ω x = ∫ t in (0 : ℝ)..x, nakagamiGainPDF m Ω t := by
  rw [nakagamiGainCDF_eq_regularizedGamma hm hΩ hx]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm' hΩ
  let F : ℝ → ℝ := fun t ↦ TauCeti.regularizedGamma m ((m : ℝ) / Ω * t)
  have hF_cont : Continuous F :=
    (TauCeti.continuous_regularizedGamma m).comp (continuous_const.mul continuous_id)
  have hderiv : ∀ t ∈ Ioo (min 0 x) (max 0 x), HasDerivAt F (nakagamiGainPDF m Ω t) t := by
    intro t ht
    rw [min_eq_left hx, max_eq_right hx] at ht
    have h1 := TauCeti.hasDerivAt_regularizedGamma hm' (mul_pos hr ht.1)
    have h2 : HasDerivAt (fun u : ℝ ↦ (m : ℝ) / Ω * u) ((m : ℝ) / Ω) t := by
      simpa using (hasDerivAt_id t).const_mul ((m : ℝ) / Ω)
    have hcomp : HasDerivAt F
        (((m : ℝ) / Ω * t) ^ ((m : ℝ) - 1) * Real.exp (-((m : ℝ) / Ω * t)) / Real.Gamma m *
          ((m : ℝ) / Ω)) t := h1.comp t h2
    convert hcomp using 1
    rw [nakagamiGainPDF_eq_gammaPDFReal hm hΩ ht.1,
      TauCeti.Probability.gammaPDFReal_of_nonneg ht.1.le,
      Real.mul_rpow hr.le ht.1.le]
    have hpow_r : ((m : ℝ) / Ω) ^ (m : ℝ) = ((m : ℝ) / Ω) ^ ((m : ℝ) - 1) * ((m : ℝ) / Ω) := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [hpow_r]
    ring
  have hint : IntervalIntegrable (nakagamiGainPDF m Ω) volume (min 0 x) (max 0 x) := by
    rw [min_eq_left hx, max_eq_right hx]
    refine (TauCeti.Probability.integrable_gammaPDFReal hm' hr).intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, ae_iff]
    have hdiff : {t | ¬ (t ∈ uIoc 0 x →
        ProbabilityTheory.gammaPDFReal m ((m : ℝ) / Ω) t = nakagamiGainPDF m Ω t)} ⊆ {x} := by
      intro t ht
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hx, mem_Ioc] at ht
      by_contra htx
      exact ht.2 (nakagamiGainPDF_eq_gammaPDFReal hm hΩ ht.1.1).symm
    exact measure_mono_null hdiff Real.volume_singleton
  have htend0 : Tendsto F (𝓝[>] min 0 x) (𝓝 (F (min 0 x))) :=
    (hF_cont.tendsto _).mono_left nhdsWithin_le_nhds
  have htendx : Tendsto F (𝓝[<] max 0 x) (𝓝 (F (max 0 x))) :=
    (hF_cont.tendsto _).mono_left nhdsWithin_le_nhds
  have hlt : min 0 x < max 0 x := by rwa [min_eq_left hx, max_eq_right hx]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt
    hderiv hint htend0 htendx
  rw [min_eq_left hx, max_eq_right hx] at hftc
  rw [hftc]
  simp [F, TauCeti.regularizedGamma_eq_zero_of_nonpos_right]

/-- Cumulative distribution function of the squared Nakagami-$m$ measure
`(TauCeti.Probability.nakagamiMeasure m Ω).map (fun r ↦ r ^ 2)` equals `nakagamiGainCDF m Ω`
for integer $m \ge 1$ and $\Omega > 0$ (Section II-B, Eq. (13)). -/
theorem cdf_nakagamiMeasure_map_sq {m : ℕ} (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) (x : ℝ) :
    ProbabilityTheory.cdf
      ((TauCeti.Probability.nakagamiMeasure (m : ℝ) Ω).map (fun r ↦ r ^ 2)) x =
      nakagamiGainCDF m Ω x := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm' hΩ
  rw [TauCeti.Probability.nakagamiMeasure_map_sq hm' hΩ,
    TauCeti.Probability.cdf_gammaMeasure_eq hm' hr x]
  rcases lt_or_ge x 0 with hx | hx
  · rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
      (mul_nonpos_of_nonneg_of_nonpos hr.le hx.le), nakagamiGainCDF_def]
    exact (ite_eq_left_iff.mpr fun h ↦ (h hx).elim).symm
  · exact (nakagamiGainCDF_eq_regularizedGamma hm hΩ hx).symm

/-! ### 2. 3D Ball Radial Distance Distribution (Section II-B, Lemma 3, Eqs. (14)–(16)) -/

/-- Spherical-coordinate triple integral evaluation of the radial distance CDF
$F_{d_{kj}}(x) = \int_0^x \int_0^\pi \int_0^{2\pi} \frac{3}{4\pi D^3} \sin\xi \, r^2
\,d\theta\,d\xi\,dr = x^3 / D^3$ for $0 \le x \le D$ (Lemma 3 proof, Eq. (16)). -/
theorem ballRadiusCDF_eq_spherical_integral {D x : ℝ} (hx₀ : 0 ≤ x) (hxD : x ≤ D) :
    (∫ r in (0 : ℝ)..x, ∫ ξ in (0 : ℝ)..Real.pi, ∫ _θ in (0 : ℝ)..(2 * Real.pi),
      (3 / (4 * Real.pi * D ^ 3)) * Real.sin ξ * r ^ 2) = ballRadiusCDF D x := by
  rw [ballRadiusCDF_of_mem hx₀ hxD]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinner : ∀ r ξ : ℝ,
      (∫ _θ in (0 : ℝ)..(2 * Real.pi), (3 / (4 * Real.pi * D ^ 3)) * Real.sin ξ * r ^ 2) =
        ((3 / (2 * D ^ 3)) * r ^ 2) * Real.sin ξ := by
    intro r ξ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
    norm_num
  have hmid : ∀ r : ℝ,
      (∫ ξ in (0 : ℝ)..Real.pi, ((3 / (2 * D ^ 3)) * r ^ 2) * Real.sin ξ) =
        (3 / D ^ 3) * r ^ 2 := by
    intro r
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  simp_rw [hinner, hmid]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Euclidean norm cumulative distribution function of a uniformly distributed point in the 3D
Euclidean ball of radius $D > 0$ equals `ballRadiusCDF D` (Lemma 3 proof, Eq. (16)). -/
theorem uniform_ball_norm_cdf_eq_ballRadiusCDF {D : ℝ} (hD : 0 < D) (x : ℝ) :
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D))⁻¹ •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D)
    μ.real {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ x} = ballRadiusCDF D x := by
  dsimp only
  have hset : {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ≤ x} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x := by
    ext v
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [hset, Measure.real_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall,
    EuclideanSpace.volume_ball_fin_three (0 : EuclideanSpace ℝ (Fin 3)) D]
  have hpi : 0 < Real.pi * 4 / 3 := by positivity
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hempty : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x = ∅ := by
      ext v
      simp only [Metric.mem_closedBall, dist_zero_right, mem_empty_iff_false, iff_false, not_le]
      exact hx0.trans_le (norm_nonneg v)
    rw [hempty, empty_inter, measure_empty, mul_zero, ENNReal.toReal_zero]
    exact (ballRadiusCDF_of_neg hx0).symm
  · rcases le_or_gt x D with hxD | hxD
    · have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) x ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D := by
        intro v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        exact ⟨by simp [Metric.mem_closedBall, dist_zero_right, hv.le],
          by simp [Metric.mem_ball, dist_zero_right, hv.trans_le hxD]⟩
      have hsub2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x := inter_subset_left
      have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D) =
          ENNReal.ofReal x ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
        refine le_antisymm ?_ ?_
        · exact (measure_mono hsub2).trans_eq (EuclideanSpace.volume_closedBall_fin_three 0 x)
        · exact (EuclideanSpace.volume_ball_fin_three 0 x).symm.trans_le (measure_mono hsub1)
      rw [hvol, ballRadiusCDF_of_mem hx0 hxD, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal hpi.le]
      field_simp [hD.ne', hpi.ne']
    · have hinter : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) x ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) D := by
        refine inter_eq_right.mpr fun v hv ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hv
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hv.trans hxD).le
      rw [hinter, EuclideanSpace.volume_ball_fin_three (0 : EuclideanSpace ℝ (Fin 3)) D,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal hpi.le]
      have hne : D ^ 3 * (Real.pi * 4 / 3) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne]
      exact (ballRadiusCDF_of_gt hD.le hxD).symm

/-- On the open interval $(0, D)$, the radial distance CDF `ballRadiusCDF D` is differentiable with
derivative `ballRadiusPDF D x` (Section II-B, Lemma 3, Eqs. (14)–(16)). -/
theorem hasDerivAt_ballRadiusCDF {D x : ℝ} (hx₀ : 0 < x) (hxD : x < D) :
    HasDerivAt (ballRadiusCDF D) (ballRadiusPDF D x) x := by
  have hmem : Ioo 0 D ∈ 𝓝 x := Ioo_mem_nhds hx₀ hxD
  have heq : ballRadiusCDF D =ᶠ[𝓝 x] fun y ↦ y ^ 3 / D ^ 3 :=
    Filter.eventuallyEq_of_mem hmem fun y hy ↦ ballRadiusCDF_of_mem hy.1.le hy.2.le
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / D ^ 3) ((3 * x ^ 2) / D ^ 3) x := by
    simpa using ((hasDerivAt_pow 3 x).div_const (D ^ 3))
  rw [ballRadiusPDF_of_mem hx₀.le hxD.le]
  convert hd.congr_of_eventuallyEq heq using 1
  ring

/-- The radial distance PDF `ballRadiusPDF D` integrates to $1$ over $[0, D]$ for $D > 0$
(Lemma 3, Eq. (14)). -/
theorem integral_ballRadiusPDF_eq_one {D : ℝ} (hD : 0 < D) :
    ∫ x in (0 : ℝ)..D, ballRadiusPDF D x = 1 := by
  have hcongr : EqOn (ballRadiusPDF D) (fun x ↦ (3 / D ^ 3) * x ^ 2) (uIcc 0 D) := by
    intro x hx
    rw [uIcc_of_le hD.le] at hx
    exact ballRadiusPDF_of_mem hx.1 hx.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  exact hD.ne'

/-! ### 3. Interference-Free CH-UAV SNR CDF & Coverage Probability (Theorem 3, Eqs. (21)–(24)) -/

private lemma rfFreeSnrCDF_formula (m : ℕ) (Ω P_R ρ N_R α_r D x : ℝ) :
    rfFreeSnrCDF m Ω P_R ρ N_R α_r D x =
      1 - (3 / (α_r * D ^ 3)) *
        ((Ω * P_R / ((m : ℝ) * ρ * N_R * x)) ^ (3 / α_r)) *
        ∑ i ∈ Finset.range m,
          let mi := m - i - 1
          (1 / (mi.factorial : ℝ)) *
            TauCeti.lowerIncompleteGamma ((mi : ℝ) + 3 / α_r)
              ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x) :=
  rfFreeSnrCDF_def m Ω P_R ρ N_R α_r D x

/-- Evaluation of the radial inner integral
$I_0 = \int_0^D y^{\alpha_r m_i + 2} \exp\!\left(-\frac{m \rho N_{\rm R}}{\Omega P_{\rm R}} x
y^{\alpha_r}\right) dy$ via the substitution $t = \frac{m \rho N_{\rm R}}{\Omega P_{\rm R}} x
y^{\alpha_r}$ (Theorem 3 proof, Eq. (23)). -/
theorem rfFreeSnrCDF_inner_integral {m : ℕ} (hm : 1 ≤ m)
    {Ω P_R ρ N_R α_r D x : ℝ} (hΩ : 0 < Ω) (hP : 0 < P_R) (hρ : 0 < ρ)
    (hN : 0 < N_R) (hα : 0 < α_r) (hD : 0 < D) (hx : 0 < x) (mi : ℕ) :
    (∫ y in (0 : ℝ)..D,
      y ^ (α_r * (mi : ℝ) + 2) *
        Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r)) =
      (1 / α_r) *
        ((Ω * P_R / ((m : ℝ) * ρ * N_R * x)) ^ ((mi : ℝ) + 3 / α_r)) *
        TauCeti.lowerIncompleteGamma ((mi : ℝ) + 3 / α_r)
          ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := (m : ℝ) * ρ * N_R / (Ω * P_R) * x
  let s : ℝ := (mi : ℝ) + 3 / α_r
  have hc : 0 < c := mul_pos (div_pos (mul_pos (mul_pos hm' hρ) hN) (mul_pos hΩ hP)) hx
  have hs : 0 < s := add_pos_of_nonneg_of_pos (Nat.cast_nonneg mi) (div_pos three_pos hα)
  let psi : ℝ → ℝ := fun y ↦ c * y ^ α_r
  let psi' : ℝ → ℝ := fun y ↦ c * (α_r * y ^ (α_r - 1))
  let g : ℝ → ℝ := fun t ↦ t ^ (s - 1) * Real.exp (-t)
  have hpsi_cont : ContinuousOn psi (uIcc 0 D) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le)).continuousOn
  have hpsi_deriv : ∀ y ∈ Ioo (min 0 D) (max 0 D), HasDerivAt psi (psi' y) y := by
    intro y hy
    rw [min_eq_left hD.le, max_eq_right hD.le] at hy
    exact (Real.hasDerivAt_rpow_const (Or.inl hy.1.ne')).const_mul c
  have hpsi_nonneg : ∀ y ∈ Ioo (min 0 D) (max 0 D), 0 ≤ psi' y := by
    intro y hy
    rw [min_eq_left hD.le, max_eq_right hD.le] at hy
    exact mul_nonneg hc.le (mul_nonneg hα.le (Real.rpow_nonneg hy.1.le _))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := g) hpsi_cont hpsi_deriv hpsi_nonneg
  have hpsi0 : psi 0 = 0 := by simp [psi, Real.zero_rpow hα.ne']
  have hpsiD : psi D = (m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x := by
    dsimp [psi, c]
    ring
  rw [hpsi0, hpsiD, ← TauCeti.lowerIncompleteGamma_eq_integral
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm'.le hρ.le) hN.le)
      (Real.rpow_nonneg hD.le _)) (mul_nonneg hΩ.le hP.le)) hx.le)] at hsub
  have hcongr :
      (∫ y in (0 : ℝ)..D, (g ∘ psi) y * psi' y) =
      (α_r * c ^ s) *
        ∫ y in (0 : ℝ)..D, y ^ (α_r * (mi : ℝ) + 2) *
          Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    have hdiff : {y | ¬ (y ∈ uIoc 0 D → (g ∘ psi) y * psi' y =
        (α_r * c ^ s) * (y ^ (α_r * (mi : ℝ) + 2) *
          Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r)))} ⊆ {D} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hD.le, mem_Ioc] at hy
      by_contra hyD
      have hy_pos : 0 < y := hy.1.1
      exfalso
      apply hy.2
      dsimp [Function.comp, g, psi, psi']
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hy_pos.le _), ← Real.rpow_mul hy_pos.le]
      have hpow_c : c ^ (s - 1) * c = c ^ s := by
        rw [← Real.rpow_add_one hc.ne', sub_add_cancel]
      have hpow_y : y ^ (α_r * (s - 1)) * y ^ (α_r - 1) = y ^ (α_r * (mi : ℝ) + 2) := by
        rw [← Real.rpow_add hy_pos]
        congr 1
        dsimp [s]
        field_simp
        ring
      have hexp : -(c * y ^ α_r) = -((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r := by
        dsimp [c]
        ring
      calc
        c ^ (s - 1) * y ^ (α_r * (s - 1)) * Real.exp (-(c * y ^ α_r)) *
            (c * (α_r * y ^ (α_r - 1)))
          = α_r * (c ^ (s - 1) * c) * (y ^ (α_r * (s - 1)) * y ^ (α_r - 1)) *
              Real.exp (-(c * y ^ α_r)) := by ring
        _ = α_r * c ^ s * (y ^ (α_r * (mi : ℝ) + 2) *
              Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r)) := by
            rw [hpow_c, hpow_y, hexp]
            ring
    exact measure_mono_null hdiff Real.volume_singleton
  rw [hcongr] at hsub
  have hcs_ne : α_r * c ^ s ≠ 0 := mul_ne_zero hα.ne' (Real.rpow_pos_of_pos hc s).ne'
  have hinv_c : Ω * P_R / ((m : ℝ) * ρ * N_R * x) = c⁻¹ := by
    dsimp [c]
    field_simp
  rw [hinv_c, Real.inv_rpow hc.le s]
  calc
    (∫ y in (0 : ℝ)..D,
        y ^ (α_r * (mi : ℝ) + 2) *
          Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r))
      = ((α_r * c ^ s) *
          ∫ y in (0 : ℝ)..D, y ^ (α_r * (mi : ℝ) + 2) *
            Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r)) / (α_r * c ^ s) := by
          field_simp
    _ = TauCeti.lowerIncompleteGamma s ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x) /
          (α_r * c ^ s) := by rw [hsub]
    _ = (1 / α_r) * (c ^ s)⁻¹ *
          TauCeti.lowerIncompleteGamma s ((m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * x) := by
          field_simp

/-- Integral representation of the interference-free CH-UAV SNR CDF
$F_{\gamma_{kj}}(x) = \int_0^D F_g\!\left(\frac{\rho N_{\rm R} x}{P_{\rm R}} y^{\alpha_r}\right)
f_{d_{kj}}(y)\,dy$ for integer $m \ge 1$ and positive $\Omega, P_{\rm R}, \rho, N_{\rm R},
\alpha_r, D, x$ (Theorem 3, Eqs. (21)–(22)). -/
theorem rfFreeSnrCDF_eq_integral {m : ℕ} (hm : 1 ≤ m)
    {Ω P_R ρ N_R α_r D x : ℝ} (hΩ : 0 < Ω) (hP : 0 < P_R) (hρ : 0 < ρ)
    (hN : 0 < N_R) (hα : 0 < α_r) (hD : 0 < D) (hx : 0 < x) :
    rfFreeSnrCDF m Ω P_R ρ N_R α_r D x =
      ∫ y in (0 : ℝ)..D,
        nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := (m : ℝ) * ρ * N_R / (Ω * P_R) * x
  have hc : 0 < c := mul_pos (div_pos (mul_pos (mul_pos hm' hρ) hN) (mul_pos hΩ hP)) hx
  let term : ℕ → ℝ → ℝ := fun i y ↦
    let mi := m - i - 1
    ((3 / D ^ 3) * (c ^ mi / (mi.factorial : ℝ))) *
      (y ^ (α_r * (mi : ℝ) + 2) *
        Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r))
  have hcongr :
      (∫ y in (0 : ℝ)..D,
        nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y) =
      ∫ y in (0 : ℝ)..D, (ballRadiusPDF D y - ∑ i ∈ Finset.range m, term i y) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    have hdiff : {y | ¬ (y ∈ uIoc 0 D →
        nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y =
          ballRadiusPDF D y - ∑ i ∈ Finset.range m, term i y)} ⊆ {D} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hD.le, mem_Ioc] at hy
      by_contra hyD
      have hy_pos : 0 < y := hy.1.1
      exfalso
      apply hy.2
      have harg : 0 ≤ ρ * N_R * x / P_R * y ^ α_r :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hρ.le hN.le) hx.le) hP.le)
          (Real.rpow_nonneg hy_pos.le _)
      rw [nakagamiGainCDF_of_nonneg m Ω harg, ballRadiusPDF_of_mem hy_pos.le hy.1.2,
        sub_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [term, c]
      rw [mul_pow, ← Real.rpow_natCast (y ^ α_r), ← Real.rpow_mul hy_pos.le]
      have hpow_y : y ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * y ^ 2 =
          y ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos]
        norm_num
      have hexp :
          -((m : ℝ) / Ω) * (ρ * N_R * x / P_R * y ^ α_r) =
            -((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r := by ring
      have hcoeff :
          ((m : ℝ) / Ω) ^ (m - i - 1) * (ρ * N_R * x / P_R) ^ (m - i - 1) =
            ((m : ℝ) * ρ * N_R / (Ω * P_R) * x) ^ (m - i - 1) := by
        rw [← mul_pow]
        congr 1
        ring
      calc
        ((m : ℝ) / Ω) ^ (m - i - 1) *
            ((ρ * N_R * x / P_R) ^ (m - i - 1) * y ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) /
              ((m - i - 1).factorial : ℝ)) *
            Real.exp (-((m : ℝ) / Ω) * (ρ * N_R * x / P_R * y ^ α_r)) *
            ((3 / D ^ 3) * y ^ 2)
          = (3 / D ^ 3) *
              ((((m : ℝ) / Ω) ^ (m - i - 1) * (ρ * N_R * x / P_R) ^ (m - i - 1)) /
                ((m - i - 1).factorial : ℝ)) *
              ((y ^ (α_r * ((m - i - 1 : ℕ) : ℝ)) * y ^ 2) *
                Real.exp (-((m : ℝ) / Ω) * (ρ * N_R * x / P_R * y ^ α_r))) := by ring
        _ = (3 / D ^ 3) * (((m : ℝ) * ρ * N_R / (Ω * P_R) * x) ^ (m - i - 1) /
              ((m - i - 1).factorial : ℝ)) *
              (y ^ (α_r * ((m - i - 1 : ℕ) : ℝ) + 2) *
                Real.exp (-((m : ℝ) * ρ * N_R / (Ω * P_R)) * x * y ^ α_r)) := by
            rw [hcoeff, hpow_y, hexp]
    exact measure_mono_null hdiff Real.volume_singleton
  have hint_pdf : IntervalIntegrable (ballRadiusPDF D) volume 0 D := by
    refine (((continuous_pow 2).const_mul (3 / D ^ 3)).intervalIntegrable 0 D).congr ?_
    intro y hy
    rw [uIoc_of_le hD.le] at hy
    exact (ballRadiusPDF_of_mem hy.1.le hy.2).symm
  have hint_term : ∀ i ∈ Finset.range m, IntervalIntegrable (term i) volume 0 D := by
    intro i _
    dsimp [term]
    refine IntervalIntegrable.const_mul ?_ _
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hD.le]
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const continuousOn_id fun y _ ↦ Or.inr ?_
      exact add_nonneg (mul_nonneg hα.le (Nat.cast_nonneg _)) zero_le_two
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).continuousOn
  have hsub_int :=
    intervalIntegral.integral_sub hint_pdf (IntervalIntegrable.sum (Finset.range m) hint_term)
  simp only [Finset.sum_apply] at hsub_int
  rw [hcongr, hsub_int, integral_ballRadiusPDF_eq_one hD,
    intervalIntegral.integral_finsetSum hint_term, rfFreeSnrCDF_formula]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [term]
  rw [intervalIntegral.integral_const_mul,
    rfFreeSnrCDF_inner_integral hm hΩ hP hρ hN hα hD hx (m - i - 1)]
  have hinv_c : Ω * P_R / ((m : ℝ) * ρ * N_R * x) = c⁻¹ := by
    dsimp [c]
    field_simp
  rw [hinv_c, ← Real.rpow_natCast c (m - i - 1), Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  have hpow_c :
      c ^ (-(3 / α_r)) =
        c ^ ((m - i - 1 : ℕ) : ℝ) * c ^ (-(((m - i - 1 : ℕ) : ℝ) + 3 / α_r)) := by
    rw [← Real.rpow_add hc]
    congr 1
    ring
  rw [hpow_c]
  ring

/-- Probabilistic derivation of the interference-free CH-UAV SNR CDF
$\Pr\{\gamma_{kj} \le x\} = F_{\gamma_{kj}}(x)$ for independent Nakagami-$m$ channel power gain
$g_{kj}$ and uniform 3D ball radial distance $d_{kj}$ (Theorem 3, Eqs. (21)–(22)). -/
theorem rfFreeSnr_prob_le_eq_rfFreeSnrCDF {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {g_kj d_kj : Ω₀ → ℝ}
    (h_indep : ProbabilityTheory.IndepFun g_kj d_kj P)
    {m : ℕ} (hm : 1 ≤ m) {Ω P_R ρ N_R α_r D x : ℝ}
    (hΩ : 0 < Ω) (hP : 0 < P_R) (hρ : 0 < ρ) (hN : 0 < N_R)
    (hα : 0 < α_r) (hD : 0 < D) (hx : 0 < x)
    (hg : ProbabilityTheory.HasLaw g_kj
      ((TauCeti.Probability.nakagamiMeasure (m : ℝ) Ω).map (fun r ↦ r ^ 2)) P)
    (hd : ProbabilityTheory.HasLaw d_kj
      ((volume.restrict (Ioo (0 : ℝ) D)).withDensity
        (fun y ↦ ENNReal.ofReal (ballRadiusPDF D y))) P) :
    P.real {ω | P_R * g_kj ω / (ρ * d_kj ω ^ α_r * N_R) ≤ x} =
      rfFreeSnrCDF m Ω P_R ρ N_R α_r D x := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm' hΩ
  let μ_g : Measure ℝ := ProbabilityTheory.gammaMeasure (m : ℝ) ((m : ℝ) / Ω)
  let μ_d : Measure ℝ :=
    (volume.restrict (Ioo (0 : ℝ) D)).withDensity (fun y ↦ ENNReal.ofReal (ballRadiusPDF D y))
  have : IsProbabilityMeasure μ_g := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm' hr
  have hint_pdf : IntegrableOn (ballRadiusPDF D) (Ioo 0 D) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (3 / D ^ 3) * y ^ 2) (Icc 0 D) :=
      ((continuous_pow 2).const_mul _).continuousOn
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun y hy ↦ (ballRadiusPDF_of_mem hy.1.le hy.2.le).symm) measurableSet_Ioo
  have hμd_univ : μ_d Set.univ = 1 := by
    dsimp [μ_d]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_pdf
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
          rw [ballRadiusPDF_of_mem hy.1.le hy.2.le]; positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hD.le,
      integral_ballRadiusPDF_eq_one hD, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ_d := ⟨hμd_univ⟩
  have hg' : ProbabilityTheory.HasLaw g_kj μ_g P := by
    dsimp only [μ_g]
    rwa [← TauCeti.Probability.nakagamiMeasure_map_sq hm' hΩ]
  have hprod : ProbabilityTheory.HasLaw (fun ω ↦ (g_kj ω, d_kj ω)) (μ_g.prod μ_d) P :=
    h_indep.hasLaw_prod hg' hd
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | P_R * p.1 / (ρ * p.2 ^ α_r * N_R) ≤ x}
  have hS_meas : MeasurableSet S :=
    measurableSet_le
      ((measurable_const.mul measurable_fst).div
        ((measurable_const.mul (measurable_snd.pow_const α_r)).mul measurable_const))
      measurable_const
  rw [hprod.measureReal_eq hS_meas, Measure.real_def, Measure.prod_apply_symm hS_meas]
  have hsec_meas : Measurable (fun y : ℝ ↦ μ_g ((fun g ↦ (g, y)) ⁻¹' S)) :=
    measurable_measure_prodMk_right hS_meas
  have hpdf_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (ballRadiusPDF D y)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hpdf_eq : ballRadiusPDF D =
        fun y ↦ if 0 ≤ y ∧ y ≤ D then (3 / D ^ 3) * y ^ 2 else 0 :=
      funext (ballRadiusPDF_def D)
    rw [hpdf_eq]
    refine Measurable.ite ?_ ((measurable_id.pow_const 2).const_mul _) measurable_const
    exact measurableSet_Ici.inter measurableSet_Iic
  have hinner : ∀ y ∈ Ioo (0 : ℝ) D,
      μ_g ((fun g ↦ (g, y)) ⁻¹' S) =
        ENNReal.ofReal (nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r)) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hden : 0 < ρ * y ^ α_r * N_R := by positivity
    have hset : (fun g ↦ (g, y)) ⁻¹' S = {g : ℝ | g ≤ ρ * N_R * x / P_R * y ^ α_r} := by
      ext g
      simp only [mem_preimage, mem_ofPred_eq, S]
      rw [div_le_iff₀ hden, mul_comm P_R g, ← le_div_iff₀ hP]
      constructor <;> intro h <;> linarith [show x * (ρ * y ^ α_r * N_R) / P_R =
        ρ * N_R * x / P_R * y ^ α_r by ring]
    have hu_nn : 0 ≤ ρ * N_R * x / P_R * y ^ α_r := by positivity
    rw [hset, ← MeasureTheory.ofReal_measureReal (μ := μ_g)]
    change ENNReal.ofReal (μ_g.real {g | id g ≤ ρ * N_R * x / P_R * y ^ α_r}) =
      ENNReal.ofReal (nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r))
    rw [TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure hm' hr
        ProbabilityTheory.HasLaw.id _,
      nakagamiGainCDF_eq_regularizedGamma hm hΩ hu_nn]
  have hint_prod : IntegrableOn
      (fun y ↦ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y) (Ioo 0 D)
        := by
    refine hint_pdf.bdd_mul (c := 1) ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_)
    · refine AEMeasurable.aestronglyMeasurable ?_
      have heq : EqOn (fun y ↦ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r))
          (fun y ↦ TauCeti.regularizedGamma m
            ((m : ℝ) / Ω * (ρ * N_R * x / P_R * y ^ α_r))) (Ioo 0 D) := by
        intro y hy
        exact nakagamiGainCDF_eq_regularizedGamma hm hΩ
          (mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _))
      refine AEMeasurable.congr ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (heq hy).symm)
      exact (TauCeti.continuous_regularizedGamma m).measurable.comp
        ((measurable_id.pow_const α_r).const_mul _ |>.const_mul _) |>.aemeasurable
    · have hu_nn : 0 ≤ ρ * N_R * x / P_R * y ^ α_r :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
      rw [nakagamiGainCDF_eq_regularizedGamma hm hΩ hu_nn, Real.norm_eq_abs,
        abs_of_nonneg (TauCeti.regularizedGamma_nonneg _ _)]
      exact TauCeti.regularizedGamma_le_one _ _
  have hnonneg_prod : ∀ᵐ y ∂(volume.restrict (Ioo 0 D)),
      0 ≤ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hu_nn : 0 ≤ ρ * N_R * x / P_R * y ^ α_r :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
    have hcdf_nn : 0 ≤ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) := by
      rw [nakagamiGainCDF_eq_regularizedGamma hm hΩ hu_nn]
      exact TauCeti.regularizedGamma_nonneg _ _
    have hpdf_nn : 0 ≤ ballRadiusPDF D y := by
      rw [ballRadiusPDF_of_mem hy.1.le hy.2.le]; positivity
    exact mul_nonneg hcdf_nn hpdf_nn
  have hlint_eq : (∫⁻ y, μ_g ((fun g ↦ (g, y)) ⁻¹' S) ∂μ_d) =
      ENNReal.ofReal (∫ y in Ioo (0 : ℝ) D,
        nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y) := by
    dsimp [μ_d]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hpdf_meas.aemeasurable hsec_meas.aemeasurable]
    have hcongr :
        ((fun y ↦ ENNReal.ofReal (ballRadiusPDF D y)) *
          fun y ↦ μ_g ((fun g ↦ (g, y)) ⁻¹' S)) =ᵐ[volume.restrict (Ioo 0 D)]
        fun y ↦ ENNReal.ofReal
          (nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) * ballRadiusPDF D y) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
      have hu_nn : 0 ≤ ρ * N_R * x / P_R * y ^ α_r :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
      have hcdf_nn : 0 ≤ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) := by
        rw [nakagamiGainCDF_eq_regularizedGamma hm hΩ hu_nn]
        exact TauCeti.regularizedGamma_nonneg _ _
      simp only [Pi.mul_apply]
      rw [hinner y hy, mul_comm (ENNReal.ofReal (ballRadiusPDF D y)), ← ENNReal.ofReal_mul hcdf_nn]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_prod hnonneg_prod]
  rw [hlint_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ by
      have hu_nn : 0 ≤ ρ * N_R * x / P_R * y ^ α_r :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hy.1.le _)
      have hcdf_nn : 0 ≤ nakagamiGainCDF m Ω (ρ * N_R * x / P_R * y ^ α_r) := by
        rw [nakagamiGainCDF_eq_regularizedGamma hm hΩ hu_nn]
        exact TauCeti.regularizedGamma_nonneg _ _
      have hpdf_nn : 0 ≤ ballRadiusPDF D y := by
        rw [ballRadiusPDF_of_mem hy.1.le hy.2.le]; positivity
      exact mul_nonneg hcdf_nn hpdf_nn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hD.le,
    ← rfFreeSnrCDF_eq_integral hm hΩ hP hρ hN hα hD hx]

/-- Closed-form interference-free CH-UAV coverage probability
$P_{\mathrm{cov},kj}(\gamma_{\rm th}) = 1 - F_{\gamma_{kj}}(\gamma_{\rm th})$
(Section IV-A, Eq. (24)). -/
theorem rfFreeCovProb_eq_sum (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) :
    rfFreeCovProb m Ω P_R ρ N_R α_r D γ_th =
      (3 / (α_r * D ^ 3)) *
        ((Ω * P_R / ((m : ℝ) * ρ * N_R * γ_th)) ^ (3 / α_r)) *
        ∑ i ∈ Finset.range m,
          let mi := m - i - 1
          (1 / (mi.factorial : ℝ)) *
            TauCeti.lowerIncompleteGamma ((mi : ℝ) + 3 / α_r)
              ((m : ℝ) * ρ * N_R * D ^ α_r * γ_th / (Ω * P_R)) := by
  rw [rfFreeCovProb_def, rfFreeSnrCDF_formula]
  have harg :
      (m : ℝ) * ρ * N_R * D ^ α_r / (Ω * P_R) * γ_th =
        (m : ℝ) * ρ * N_R * D ^ α_r * γ_th / (Ω * P_R) := by ring
  simp_rw [harg]
  ring

/-! ### 4. High-SNR Asymptotic Coverage Probability & Diversity Order (Eqs. (25)–(26),
Corollary 2) -/

private lemma rfFreeAsympCovProb_formula (m : ℕ) (Ω P_R ρ N_R α_r D γ_th : ℝ) :
    rfFreeAsympCovProb m Ω P_R ρ N_R α_r D γ_th =
      1 - (3 * (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
        ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) *
        (D ^ (α_r * (m : ℝ)) / (α_r * (m : ℝ) + 3)) :=
  rfFreeAsympCovProb_def m Ω P_R ρ N_R α_r D γ_th

/-- High-SNR asymptotic CH-UAV coverage probability obtained by replacing $F_g(x)$ with its
leading small-argument approximation $F_g^{\infty}(x) = \frac{m^{m-1}}{(m-1)!}(x/\Omega)^m$
(Section IV-A, Eqs. (25)–(26)). -/
theorem rfFreeAsympCovProb_eq_integral (m : ℕ) {Ω P_R ρ N_R α_r D γ_th : ℝ}
    (hα : 0 < α_r) (hD : 0 < D) :
    rfFreeAsympCovProb m Ω P_R ρ N_R α_r D γ_th =
      1 - ∫ y in (0 : ℝ)..D,
        ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * N_R * γ_th * y ^ α_r / (Ω * P_R)) ^ m) *
          ballRadiusPDF D y := by
  rw [rfFreeAsympCovProb_formula]
  congr 1
  let K : ℝ := ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
    ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) * (3 / D ^ 3)
  have hcongr :
      (∫ y in (0 : ℝ)..D,
        ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * N_R * γ_th * y ^ α_r / (Ω * P_R)) ^ m) *
          ballRadiusPDF D y) =
      ∫ y in (0 : ℝ)..D, K * y ^ (α_r * (m : ℝ) + 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    have hdiff : {y | ¬ (y ∈ uIoc 0 D →
        ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * N_R * γ_th * y ^ α_r / (Ω * P_R)) ^ m) *
          ballRadiusPDF D y = K * y ^ (α_r * (m : ℝ) + 2))} ⊆ {D} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hD.le, mem_Ioc] at hy
      by_contra hyD
      have hy_pos : 0 < y := hy.1.1
      exfalso
      apply hy.2
      rw [ballRadiusPDF_of_mem hy_pos.le hy.1.2]
      have hsplit :
          ρ * N_R * γ_th * y ^ α_r / (Ω * P_R) =
            (ρ * N_R * γ_th / (Ω * P_R)) * y ^ α_r := by ring
      rw [hsplit, mul_pow, ← Real.rpow_natCast (y ^ α_r) m, ← Real.rpow_mul hy_pos.le]
      have hpow_y : y ^ (α_r * (m : ℝ)) * y ^ 2 = y ^ (α_r * (m : ℝ) + 2) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy_pos]
        norm_num
      dsimp [K]
      calc
        ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
            ((ρ * N_R * γ_th / (Ω * P_R)) ^ m * y ^ (α_r * (m : ℝ))) *
            ((3 / D ^ 3) * y ^ 2)
          = ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
              ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) * (3 / D ^ 3) *
              (y ^ (α_r * (m : ℝ)) * y ^ 2) := by ring
        _ = ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
              ((ρ * N_R * γ_th / (Ω * P_R)) ^ m) * (3 / D ^ 3) *
              y ^ (α_r * (m : ℝ) + 2) := by rw [hpow_y]
    exact measure_mono_null hdiff Real.volume_singleton
  have hexp_gt : -1 < α_r * (m : ℝ) + 2 := by
    have : 0 ≤ α_r * (m : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg m)
    linarith
  have hexp_pos : 0 < α_r * (m : ℝ) + 2 + 1 := by linarith
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt),
    Real.zero_rpow hexp_pos.ne', sub_zero]
  have heq : α_r * (m : ℝ) + 2 + 1 = α_r * (m : ℝ) + (3 : ℝ) := by ring
  rw [heq, Real.rpow_add hD]
  dsimp [K]
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD.ne'
  have hden : α_r * (m : ℝ) + 2 + 1 ≠ 0 := hexp_pos.ne'
  have hden' : α_r * (m : ℝ) + 3 = α_r * (m : ℝ) + 2 + 1 := by ring
  rw [hden']
  field_simp
  norm_num

/-- Small-argument lower and upper bounds
$e^{-(m/\Omega)x}\frac{m^{m-1}}{(m-1)!}(x/\Omega)^m \le F_g(x) \le
\frac{m^{m-1}}{(m-1)!}(x/\Omega)^m$
for the Nakagami-$m$ power gain CDF with $m \ge 1$, $\Omega > 0$, and $x \ge 0$
(Section IV-A, Eq. (25)). -/
theorem nakagamiGainCDF_bounds {m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ} (hΩ : 0 < Ω) (hx : 0 ≤ x) :
    Real.exp (-((m : ℝ) / Ω) * x) *
        ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (x / Ω) ^ m) ≤
      nakagamiGainCDF m Ω x ∧
    nakagamiGainCDF m Ω x ≤
      (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (x / Ω) ^ m := by
  rw [nakagamiGainCDF_eq_integral hm hΩ hx]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr : (0 : ℝ) < (m : ℝ) / Ω := div_pos hm' hΩ
  let A : ℝ := ((m : ℝ) / Ω) ^ m / ((m - 1).factorial : ℝ)
  have hA : 0 ≤ A := by positivity
  have hint_eq : (∫ t in (0 : ℝ)..x, nakagamiGainPDF m Ω t) =
      ∫ t in (0 : ℝ)..x, A * t ^ (m - 1) * Real.exp (-((m : ℝ) / Ω) * t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_iff]
    have hdiff : {t | ¬ (t ∈ uIoc 0 x → nakagamiGainPDF m Ω t =
        A * t ^ (m - 1) * Real.exp (-((m : ℝ) / Ω) * t))} ⊆ ∅ := by
      intro t ht
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le hx, mem_Ioc] at ht
      apply ht.2
      rw [nakagamiGainPDF_of_pos hm hΩ ht.1.1]
      dsimp [A]
      ring
    exact measure_mono_null hdiff measure_empty
  have hpoly_int : (∫ t in (0 : ℝ)..x, A * t ^ (m - 1)) =
      (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (x / Ω) ^ m := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    have hm_pow : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * (m : ℝ) := by
      conv_lhs => rw [← hm1, pow_succ, hm1]
    rw [hm1, zero_pow hm0, sub_zero, hm_cast]
    dsimp [A]
    rw [div_pow, div_pow, hm_pow]
    field_simp [hm'.ne', hΩ.ne',
      (Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))).ne']
  have hi_lo : IntervalIntegrable
      (fun t ↦ Real.exp (-((m : ℝ) / Ω) * x) * (A * t ^ (m - 1))) volume 0 x :=
    ((continuous_pow (m - 1)).const_mul A).const_mul _ |>.intervalIntegrable 0 x
  have hi_mid : IntervalIntegrable
      (fun t ↦ A * t ^ (m - 1) * Real.exp (-((m : ℝ) / Ω) * t)) volume 0 x :=
    (((continuous_pow (m - 1)).const_mul A).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  have hi_hi : IntervalIntegrable (fun t ↦ A * t ^ (m - 1)) volume 0 x :=
    ((continuous_pow (m - 1)).const_mul A).intervalIntegrable 0 x
  rw [hint_eq]
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-((m : ℝ) / Ω) * x) *
          ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (x / Ω) ^ m)
        = ∫ t in (0 : ℝ)..x, Real.exp (-((m : ℝ) / Ω) * x) * (A * t ^ (m - 1)) := by
          rw [intervalIntegral.integral_const_mul, hpoly_int]
      _ ≤ ∫ t in (0 : ℝ)..x, A * t ^ (m - 1) * Real.exp (-((m : ℝ) / Ω) * t) := by
          refine intervalIntegral.integral_mono_on hx hi_lo hi_mid fun t ht ↦ ?_
          have hexp : Real.exp (-((m : ℝ) / Ω) * x) ≤ Real.exp (-((m : ℝ) / Ω) * t) :=
            Real.exp_le_exp.mpr (by nlinarith [ht.2])
          have hcoeff : 0 ≤ A * t ^ (m - 1) := mul_nonneg hA (pow_nonneg ht.1 _)
          nlinarith
  · calc
      (∫ t in (0 : ℝ)..x, A * t ^ (m - 1) * Real.exp (-((m : ℝ) / Ω) * t))
        ≤ ∫ t in (0 : ℝ)..x, A * t ^ (m - 1) := by
          refine intervalIntegral.integral_mono_on hx hi_mid hi_hi fun t ht ↦ ?_
          have hexp : Real.exp (-((m : ℝ) / Ω) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
          have hcoeff : 0 ≤ A * t ^ (m - 1) := mul_nonneg hA (pow_nonneg ht.1 _)
          nlinarith
      _ = (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) * (x / Ω) ^ m := hpoly_int

private lemma rfFreeAsymp_one_sub_eq {m : ℕ} (hm : 1 ≤ m)
    {Ω ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    ∃ C : ℝ, 0 < C ∧ ∀ snr : ℝ, snr ≠ 0 →
      1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th = C * (snr ^ m)⁻¹ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨(3 * (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
    ((ρ * 1 * γ_th / Ω) ^ m) * (D ^ (α_r * (m : ℝ)) / (α_r * (m : ℝ) + 3)), ?_, ?_⟩
  · refine mul_pos (mul_pos ?_ ?_) ?_
    · exact div_pos (mul_pos three_pos (pow_pos hm' _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    · exact pow_pos (div_pos (mul_pos (mul_pos hρ zero_lt_one) hγ) hΩ) m
    · exact div_pos (Real.rpow_pos_of_pos hD _) (by linarith [mul_pos hα hm'])
  · intro snr _
    rw [rfFreeAsympCovProb_formula]
    have hsplit : ρ * 1 * γ_th / (Ω * snr) = (ρ * 1 * γ_th / Ω) * snr⁻¹ := by field_simp
    rw [sub_sub_cancel, hsplit, mul_pow, inv_pow]
    ring

private lemma rfFreeAsympDiversityOrder_tendsto {m : ℕ} (hm : 1 ≤ m)
    {Ω ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    Tendsto (fun snr ↦ -Real.log (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th) /
      Real.log snr) atTop (𝓝 (m : ℝ)) := by
  obtain ⟨C, hC, h1sub⟩ := rfFreeAsymp_one_sub_eq hm hΩ hρ hα hD hγ
  have hev : (fun snr ↦ -Real.log (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th) /
      Real.log snr) =ᶠ[atTop] fun snr ↦ (m : ℝ) - Real.log C / Real.log snr := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr1
    have hsnr : 0 < snr := zero_lt_one.trans hsnr1
    have hlog_pos : 0 < Real.log snr := Real.log_pos hsnr1
    rw [h1sub snr hsnr.ne', Real.log_mul hC.ne' (inv_ne_zero (pow_ne_zero m hsnr.ne')),
      Real.log_inv, Real.log_pow]
    field_simp
    ring
  rw [tendsto_congr' hev]
  have hlim0 : Tendsto (fun snr : ℝ ↦ Real.log C / Real.log snr) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa using tendsto_const_nhds.sub hlim0

/-- The diversity order of the interference-free CH-UAV link as a function of average transmit
SNR $\bar{\gamma} = P_{\rm R} / N_{\rm R}$ is $m$ (Section IV-A, Corollary 2). -/
theorem rfFreeDiversityOrder_eq {m : ℕ} (hm : 1 ≤ m)
    {Ω ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    diversityOrder (fun snr ↦ rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th) = (m : ℝ) := by
  rw [diversityOrder_def]
  exact (rfFreeAsympDiversityOrder_tendsto hm hΩ hρ hα hD hγ).limUnder_eq

private lemma intervalIntegrable_nakagamiGainCDF_mul_ballRadiusPDF {m : ℕ} (hm : 1 ≤ m)
    {Ω snr ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hsnr : 0 < snr) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    IntervalIntegrable
      (fun y ↦ nakagamiGainCDF m Ω (ρ * 1 * γ_th / snr * y ^ α_r) * ballRadiusPDF D y)
      volume 0 D := by
  have hcont : ContinuousOn
      (fun y ↦ nakagamiGainCDF m Ω (ρ * 1 * γ_th / snr * y ^ α_r) *
        ((3 / D ^ 3) * y ^ 2)) (Icc 0 D) := by
    refine ContinuousOn.mul ?_ ((continuous_pow 2).const_mul _).continuousOn
    have heq : EqOn (fun y ↦ nakagamiGainCDF m Ω (ρ * 1 * γ_th / snr * y ^ α_r))
        (fun y ↦ TauCeti.regularizedGamma m
          ((m : ℝ) / Ω * (ρ * 1 * γ_th / snr * y ^ α_r))) (Icc 0 D) := by
      intro y hy
      exact nakagamiGainCDF_eq_regularizedGamma hm hΩ
        (mul_nonneg (by positivity) (Real.rpow_nonneg hy.1 _))
    refine ContinuousOn.congr ?_ heq
    exact (TauCeti.continuous_regularizedGamma m).comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)))
  refine (uIcc_of_le hD.le ▸ hcont).intervalIntegrable.congr ?_
  intro y hy
  rw [uIoc_of_le hD.le] at hy
  dsimp only
  rw [ballRadiusPDF_of_mem hy.1.le hy.2]

/-- Asymptotic equivalence of the exact and small-SNR-approximated outage probabilities
$(1 - P_{\mathrm{cov},kj}(\bar{\gamma})) / (1 - P_{\mathrm{cov},kj}^{\infty}(\bar{\gamma}))
\to 1$ as $\bar{\gamma} \to \infty$ (Section IV-A, Eqs. (24)–(26)). -/
theorem rfFreeCovProb_asymp_ratio_tendsto_one {m : ℕ} (hm : 1 ≤ m)
    {Ω ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    Tendsto (fun snr ↦ (1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) /
      (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th)) atTop (𝓝 1) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨C, hC, h1sub⟩ := rfFreeAsymp_one_sub_eq hm hΩ hρ hα hD hγ
  let lo : ℝ → ℝ := fun snr ↦ Real.exp (-((m : ℝ) / Ω) * (ρ * 1 * γ_th / snr * D ^ α_r))
  have hlo_tend : Tendsto lo atTop (𝓝 1) := by
    have h0 : Tendsto (fun snr : ℝ ↦ -((m : ℝ) / Ω) * (ρ * 1 * γ_th / snr * D ^ α_r))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun snr : ℝ ↦ ρ * 1 * γ_th / snr) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := -((m : ℝ) / Ω))).mul
        (hdiv.mul tendsto_const_nhds)
    simpa [lo, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hasymp_pos : 0 < 1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th := by
      rw [h1sub snr hsnr.ne']
      exact mul_pos hC (inv_pos.mpr (pow_pos hsnr m))
    rw [le_div_iff₀ hasymp_pos, rfFreeCovProb_def, sub_sub_cancel,
      rfFreeSnrCDF_eq_integral hm hΩ hsnr hρ zero_lt_one hα hD hγ,
      rfFreeAsympCovProb_eq_integral m hα hD, sub_sub_cancel,
      ← intervalIntegral.integral_const_mul]
    have hi_lo : IntervalIntegrable
        (fun y ↦ lo snr * (((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m) * ballRadiusPDF D y)) volume 0 D := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hD.le]
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.pow ?_ m)
        exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
          Or.inr hα.le)).div_const _)
      · refine ((continuous_pow 2).const_mul (3 / D ^ 3)).continuousOn.congr fun y hy ↦ ?_
        exact ballRadiusPDF_of_mem hy.1 hy.2
    have hi_ex :=
      intervalIntegrable_nakagamiGainCDF_mul_ballRadiusPDF hm hΩ hsnr hρ hα hD hγ
    refine intervalIntegral.integral_mono_on hD.le hi_lo hi_ex fun y hy ↦ ?_
    have harg_nn : 0 ≤ ρ * 1 * γ_th / snr * y ^ α_r :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hy.1 _)
    have hbd := (nakagamiGainCDF_bounds hm hΩ harg_nn).1
    have hpdf_nn : 0 ≤ ballRadiusPDF D y := by
      rw [ballRadiusPDF_of_mem hy.1 hy.2]; positivity
    have hy_pow : y ^ α_r ≤ D ^ α_r := Real.rpow_le_rpow hy.1 hy.2 hα.le
    have hexp_le : lo snr ≤ Real.exp (-((m : ℝ) / Ω) * (ρ * 1 * γ_th / snr * y ^ α_r)) := by
      dsimp [lo]
      have hfac_nn : 0 ≤ ρ * 1 * γ_th / snr :=
        div_nonneg (mul_nonneg (mul_nonneg hρ.le zero_le_one) hγ.le) hsnr.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left hy_pow hfac_nn)
        (neg_nonpos.mpr (div_nonneg hm'.le hΩ.le)))
    have hdiv_eq : (ρ * 1 * γ_th / snr * y ^ α_r) / Ω = ρ * 1 * γ_th * y ^ α_r / (Ω * snr) := by
      ring
    rw [hdiv_eq] at hbd
    have hterm_nn : 0 ≤ (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) *
        (ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m :=
      mul_nonneg (div_nonneg (pow_nonneg hm'.le _) (Nat.cast_nonneg _))
        (pow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ.le zero_le_one) hγ.le)
          (Real.rpow_nonneg hy.1 _)) (mul_nonneg hΩ.le hsnr.le)) _)
    calc
      lo snr * (((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m) * ballRadiusPDF D y)
        = (lo snr * (((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
            (ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m)) * ballRadiusPDF D y := by ring
      _ ≤ (Real.exp (-((m : ℝ) / Ω) * (ρ * 1 * γ_th / snr * y ^ α_r)) *
            (((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
              (ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m)) * ballRadiusPDF D y := by
          gcongr
      _ ≤ nakagamiGainCDF m Ω (ρ * 1 * γ_th / snr * y ^ α_r) * ballRadiusPDF D y := by
          gcongr
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hasymp_pos : 0 < 1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th := by
      rw [h1sub snr hsnr.ne']
      exact mul_pos hC (inv_pos.mpr (pow_pos hsnr m))
    rw [div_le_one hasymp_pos, rfFreeCovProb_def, sub_sub_cancel,
      rfFreeSnrCDF_eq_integral hm hΩ hsnr hρ zero_lt_one hα hD hγ,
      rfFreeAsympCovProb_eq_integral m hα hD, sub_sub_cancel]
    have hi_ex :=
      intervalIntegrable_nakagamiGainCDF_mul_ballRadiusPDF hm hΩ hsnr hρ hα hD hγ
    have hi_hi : IntervalIntegrable
        (fun y ↦ ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
          ((ρ * 1 * γ_th * y ^ α_r / (Ω * snr)) ^ m) * ballRadiusPDF D y) volume 0 D := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hD.le]
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.mul continuousOn_const (ContinuousOn.pow ?_ m)
        exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦
          Or.inr hα.le)).div_const _)
      · refine ((continuous_pow 2).const_mul (3 / D ^ 3)).continuousOn.congr fun y hy ↦ ?_
        exact ballRadiusPDF_of_mem hy.1 hy.2
    refine intervalIntegral.integral_mono_on hD.le hi_ex hi_hi fun y hy ↦ ?_
    have harg_nn : 0 ≤ ρ * 1 * γ_th / snr * y ^ α_r :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hy.1 _)
    have hbd := (nakagamiGainCDF_bounds hm hΩ harg_nn).2
    have hpdf_nn : 0 ≤ ballRadiusPDF D y := by
      rw [ballRadiusPDF_of_mem hy.1 hy.2]; positivity
    have hdiv_eq : (ρ * 1 * γ_th / snr * y ^ α_r) / Ω = ρ * 1 * γ_th * y ^ α_r / (Ω * snr) := by
      ring
    rw [hdiv_eq] at hbd
    exact mul_le_mul_of_nonneg_right hbd hpdf_nn

/-- Exact diversity order of the interference-free CH-UAV link using the exact coverage
probability `rfFreeCovProb` (Section IV-A, Corollary 2). -/
theorem rfFreeDiversityOrder_exact_eq {m : ℕ} (hm : 1 ≤ m)
    {Ω ρ α_r D γ_th : ℝ} (hΩ : 0 < Ω) (hρ : 0 < ρ)
    (hα : 0 < α_r) (hD : 0 < D) (hγ : 0 < γ_th) :
    diversityOrder (fun snr ↦ rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) = (m : ℝ) := by
  rw [diversityOrder_def]
  have hratio := rfFreeCovProb_asymp_ratio_tendsto_one hm hΩ hρ hα hD hγ
  have hasymp := rfFreeAsympDiversityOrder_tendsto hm hΩ hρ hα hD hγ
  obtain ⟨C, hC, h1sub⟩ := rfFreeAsymp_one_sub_eq hm hΩ hρ hα hD hγ
  have hlog_ratio :
      Tendsto (fun snr ↦ -Real.log ((1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) /
        (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th)) / Real.log snr) atTop (𝓝 0) := by
    have hnum : Tendsto (fun snr ↦ -Real.log ((1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) /
        (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th))) atTop (𝓝 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio |>.neg
    exact hnum.div_atTop Real.tendsto_log_atTop
  have hev :
      (fun snr ↦ -Real.log (1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) / Real.log snr) =ᶠ[atTop]
      fun snr ↦
        -Real.log ((1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) /
          (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th)) / Real.log snr +
        (-Real.log (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th) / Real.log snr) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hratio.eventually (eventually_gt_nhds zero_lt_one)] with snr hsnr hrat_pos
    have hasymp_eq : 1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th = C * (snr ^ m)⁻¹ :=
      h1sub snr hsnr.ne'
    have hasymp_pos : 0 < 1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th := by
      rw [hasymp_eq]
      exact mul_pos hC (inv_pos.mpr (pow_pos hsnr m))
    have hexact_eq : 1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th =
        ((1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) /
          (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th)) *
        (1 - rfFreeAsympCovProb m Ω snr ρ 1 α_r D γ_th) := by
      field_simp [hasymp_pos.ne']
    conv_lhs => rw [hexact_eq, Real.log_mul hrat_pos.ne' hasymp_pos.ne']
    ring
  have htend :
      Tendsto (fun snr ↦ -Real.log (1 - rfFreeCovProb m Ω snr ρ 1 α_r D γ_th) / Real.log snr)
        atTop (𝓝 (m : ℝ)) :=
    (tendsto_congr' hev).2 (by simpa using hlog_ratio.add hasymp)
  exact htend.limUnder_eq

end Papers.arxiv_2010_12875
