module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Symmetrization
public import Papers.arxiv_2010_12875.FsoDefs
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Spatial Point Processes for Cluster Header Deployment (`arXiv:2010.12875v2`)

Formalizes the homogeneous Poisson point process (HPPP) count PMF law, Matérn type-II hard-core
void probability and thinning intensity, and exchangeability and non-independence of hard-core
configurations in Section II of `arXiv:2010.12875v2`.

## Main declarations

* `hpppCountPMF_nonneg`, `hpppCountPMF_tsum_eq_one`, `hppp_count_prob_eq_hpppCountPMF`,
  `hppp_count_prob_ball`: HPPP count PMF normalization and exact Poisson law on 3D measurable
  sets and open balls (Section II-A, Eq. (1), and Section II-B).
* `maternHardCoreIntensity_eq_integral`, `maternHardCoreIntensity_pos`,
  `maternHardCoreIntensity_lt`, `maternTypeII_void_prob_eq`,
  `maternTypeII_intensity_eq_integral_void_prob`, `maternTypeII_uniform_palm_intensity`: Matérn
  type-II void probability on marked HPPPs, mark-averaging integral representation, intensity
  bounds, and uniform spatial first-order intensity (Section II-A, Eq. (2)).
* `matern_exchangeable_retained_marginal`, `matern_hardCore_event_perm_invariant`,
  `matern_exchangeable_marginal_uniform`, `maternTypeIIRetain_perm`,
  `measurableSet_maternTypeIIRetain`, `maternTypeII_retained_marginal_eq`,
  `not_indepFun_of_hardCore`: permutation equivariance, measurability, identical retained
  marginals, and hard-core violation of pairwise independence (Section II-A, Proposition 1).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-A, Section II-B, Eqs. (1)–(2), Proposition 1,
  and Appendix I).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat NNReal Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. HPPP Count PMF and Matérn Hard-Core Intensity (Section II-A, Eqs. (1)–(2)) -/

/-- Nonnegativity of the homogeneous Poisson point process count PMF for $\lambda \ge 0$ and
volume $V \ge 0$ (Section II-A, Eq. (1)). -/
theorem hpppCountPMF_nonneg {lam V : ℝ} (hlam : 0 ≤ lam) (hV : 0 ≤ V) (n : ℕ) :
    0 ≤ hpppCountPMF lam V n := by
  rw [hpppCountPMF_def]
  exact mul_nonneg
    (div_nonneg (pow_nonneg (mul_nonneg hlam hV) n) (Nat.cast_nonneg n.factorial))
    (Real.exp_nonneg _)

/-- The homogeneous Poisson point process count PMF sums to $1$ over $n \in \mathbb{N}$
(Section II-A, Eq. (1)). -/
theorem hpppCountPMF_tsum_eq_one (lam V : ℝ) :
    ∑' n : ℕ, hpppCountPMF lam V n = 1 := by
  have hsum : HasSum (fun n : ℕ ↦ hpppCountPMF lam V n)
      (Real.exp (lam * V) * Real.exp (-lam * V)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (lam * V)).mul_right (Real.exp (-lam * V))
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa only [hpppCountPMF_def] using h
  rw [hsum.tsum_eq, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

/-- For a 3D homogeneous Poisson point process of intensity $\lambda_{\rm P} \ge 0$ and a
measurable region $A \subset \mathbb{R}^3$ of finite Lebesgue measure $V = \mathrm{vol}(A)$,
the probability of observing $n$ candidate points in $A$ equals `hpppCountPMF lam_P V n`
(Section II-A, Eq. (1)). -/
theorem hppp_count_prob_eq_hpppCountPMF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3))}
    {lam_P : ℝ} (hlam : 0 ≤ lam_P)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam_P • volume))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) (hA_fin : volume A ≠ ⊤)
    (n : ℕ) :
    P.real {ω | N ω A = (n : ℝ≥0∞)} = hpppCountPMF lam_P (volume A).toReal n := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 3)) := ENNReal.ofReal lam_P • volume
  have hfin : Λ A < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hA_fin)
  have hlaw := hN.hasLaw hA hfin
  set r : ℝ≥0 := (Λ A).toNNReal
  have hr_eq : (r : ℝ) = lam_P * (volume A).toReal := by
    change (Λ A).toReal = lam_P * (volume A).toReal
    rw [show Λ A = ENNReal.ofReal lam_P * volume A from rfl,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam]
  have hmeas_eval : Measurable (fun ω ↦ N ω A) := (Measure.measurable_coe hA).comp hN.measurable
  have hpre_nat : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = {n} := by ext k; simp
  have hprob : P {ω | N ω A = (n : ℝ≥0∞)} = ProbabilityTheory.poissonMeasure r {n} := by
    have h1 : P {ω | N ω A = (n : ℝ≥0∞)} = (Measure.map (fun ω ↦ N ω A) P) {(n : ℝ≥0∞)} :=
      (Measure.map_apply hmeas_eval (measurableSet_singleton (n : ℝ≥0∞))).symm
    rw [h1, hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      hpre_nat]
  rw [Measure.real_def, hprob, ← Measure.real_def,
    ProbabilityTheory.poissonMeasure_real_singleton r n, hr_eq, hpppCountPMF_def]
  ring

/-- For a 3D homogeneous Poisson point process of intensity $\lambda_{\rm U} \ge 0$, the number of
points inside an open ball $B(x_0, D)$ of radius $D > 0$ follows the Poisson count PMF with mean
$\lambda_{\rm U} \cdot \frac{4}{3}\pi D^3$ (Section II-A, Eq. (1), and Section II-B). -/
theorem hppp_count_prob_ball {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3))}
    {lam_U D : ℝ} (hlam : 0 ≤ lam_U) (hD : 0 < D)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (ENNReal.ofReal lam_U • volume))
    (ch : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    P.real {ω | N ω (Metric.ball ch D) = (n : ℝ≥0∞)} =
      hpppCountPMF lam_U ((4 / 3) * Real.pi * D ^ 3) n := by
  have hvol_ball : volume (Metric.ball ch D) =
      ENNReal.ofReal ((4 / 3) * Real.pi * D ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hD.le 3,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hfin : volume (Metric.ball ch D) ≠ ⊤ := hvol_ball ▸ ENNReal.ofReal_ne_top
  rw [hppp_count_prob_eq_hpppCountPMF hlam hN Metric.isOpen_ball.measurableSet hfin n,
    hvol_ball, ENNReal.toReal_ofReal (by positivity)]

/-- Mark-averaging integral representation $\lambda_{\rm CH} = \lambda_{\rm P} \int_0^1
\exp(-\frac{4}{3}\pi D_{\min}^3 \lambda_{\rm P} u)\,du$ for the 3D Matérn hard-core point process
type-II thinning intensity (Section II-A, Eq. (2)). -/
theorem maternHardCoreIntensity_eq_integral {lam_P D_min : ℝ}
    (hlam : 0 < lam_P) (hD : 0 < D_min) :
    lam_P * ∫ u in (0 : ℝ)..1,
        Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P * u) =
      maternHardCoreIntensity lam_P D_min := by
  let vB : ℝ := (4 / 3) * Real.pi * D_min ^ 3
  let c : ℝ := vB * lam_P
  have hvB : 0 < vB := by dsimp [vB]; positivity
  have hc : 0 < c := mul_pos hvB hlam
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp (-c * t) / (-c)) (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    simpa [hc.ne'] using ((Real.hasDerivAt_exp (-c * u)).comp u h1).div_const (-c)
  have hint :
      (∫ u in (0 : ℝ)..1, Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P * u)) =
        (Real.exp (-c * 1) - Real.exp (-c * 0)) / (-c) := by
    have hcongr :
        (∫ u in (0 : ℝ)..1, Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P * u)) =
          ∫ u in (0 : ℝ)..1, Real.exp (-c * u) :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp [c, vB]; ring_nf
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun u ↦ Real.exp (-c * u)).intervalIntegrable 0 1)]
    ring
  rw [hint, maternHardCoreIntensity_def]
  have h1 : -c * 1 = -(4 / 3) * Real.pi * D_min ^ 3 * lam_P := by dsimp [c, vB]; ring
  have h0 : -c * 0 = 0 := by ring
  rw [h1, h0, Real.exp_zero]
  have hvB_ne : (4 / 3) * Real.pi * D_min ^ 3 ≠ 0 := hvB.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  dsimp [c, vB] at hc_ne ⊢
  field_simp
  ring

/-- Positivity $\lambda_{\rm CH} > 0$ of the Matérn hard-core intensity for $\lambda_{\rm P} > 0$
and $D_{\min} > 0$ (Section II-A, Eq. (2)). -/
theorem maternHardCoreIntensity_pos {lam_P D_min : ℝ}
    (hlam : 0 < lam_P) (hD : 0 < D_min) :
    0 < maternHardCoreIntensity lam_P D_min := by
  rw [maternHardCoreIntensity_def]
  have hvB : 0 < (4 / 3) * Real.pi * D_min ^ 3 := by positivity
  have hexp : Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  exact div_pos (sub_pos.mpr hexp) hvB

/-- Strict thinning bound $\lambda_{\rm CH} < \lambda_{\rm P}$ for $\lambda_{\rm P} > 0$ and
$D_{\min} > 0$ (Section II-A, Eq. (2)). -/
theorem maternHardCoreIntensity_lt {lam_P D_min : ℝ}
    (hlam : 0 < lam_P) (hD : 0 < D_min) :
    maternHardCoreIntensity lam_P D_min < lam_P := by
  rw [maternHardCoreIntensity_def]
  have hvB : 0 < (4 / 3) * Real.pi * D_min ^ 3 := by positivity
  let x : ℝ := (4 / 3) * Real.pi * D_min ^ 3 * lam_P
  have hx : 0 < x := mul_pos hvB hlam
  have hexp : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have hring : -(4 / 3) * Real.pi * D_min ^ 3 * lam_P = -x := by dsimp [x]; ring
  rw [div_lt_iff₀ hvB, hring]
  have hx_eq : x = lam_P * ((4 / 3) * Real.pi * D_min ^ 3) := by dsimp [x]; ring
  linarith

/-- For a marked 3D HPPP on $\mathbb{R}^3 \times (0, 1)$ of intensity $\lambda_{\rm P} > 0$, the
void probability that no candidate point lies in $B(x_0, D_{\min}) \times (0, u)$ equals
$\exp(-\frac{4}{3}\pi D_{\min}^3 \lambda_{\rm P} u)$, independent of $x_0$
(Section II-A, Eq. (2)). -/
theorem maternTypeII_void_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {lam_P D_min : ℝ} (hlam : 0 < lam_P) (hD : 0 < D_min)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal lam_P • volume).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    (x₀ : EuclideanSpace ℝ (Fin 3)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | N ω (Metric.ball x₀ D_min ×ˢ Ioo 0 u) = 0} =
      Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P * u) := by
  let S : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := Metric.ball x₀ D_min ×ˢ Ioo 0 u
  let Λ : Measure (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (ENNReal.ofReal lam_P • volume).prod (volume.restrict (Ioo (0 : ℝ) 1))
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hvol_ball : volume (Metric.ball x₀ D_min) =
      ENNReal.ofReal ((4 / 3) * Real.pi * D_min ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hD.le 3,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvol_Ioo : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) u) = ENNReal.ofReal u := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl hu.2.le), Real.volume_Ioo, sub_zero]
  have hΛS : Λ S = ENNReal.ofReal ((4 / 3) * Real.pi * D_min ^ 3 * lam_P * u) := by
    rw [Measure.prod_prod, smul_apply, smul_eq_mul, hvol_ball, hvol_Ioo,
      ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hfin : Λ S < ∞ := hΛS ▸ ENNReal.ofReal_lt_top
  have hlaw := hN.hasLaw hS_meas hfin
  set r : ℝ≥0 := (Λ S).toNNReal
  have hr_eq : (r : ℝ) = (4 / 3) * Real.pi * D_min ^ 3 * lam_P * u := by
    have hu₀ : 0 < u := hu.1
    change (Λ S).toReal = (4 / 3) * Real.pi * D_min ^ 3 * lam_P * u
    rw [hΛS, ENNReal.toReal_ofReal (by positivity)]
  have hmeas_eval : Measurable (fun ω ↦ N ω S) :=
    (Measure.measurable_coe hS_meas).comp hN.measurable
  have hpre_zero : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} := by ext k; simp
  have hprob : P {ω | N ω S = 0} = ProbabilityTheory.poissonMeasure r {0} := by
    have h1 : P {ω | N ω S = 0} = (Measure.map (fun ω ↦ N ω S) P) {(0 : ℝ≥0∞)} :=
      (Measure.map_apply hmeas_eval (measurableSet_singleton (0 : ℝ≥0∞))).symm
    rw [h1, hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      hpre_zero]
  rw [Measure.real_def, hprob, ← Measure.real_def,
    TauCeti.Probability.poissonMeasure_real_singleton_zero r, hr_eq]
  ring_nf

/-- Integrating the mark-dependent Matérn type-II void probability against $\lambda_{\rm P}\,du$
over $u \in (0, 1)$ recovers `maternHardCoreIntensity lam_P D_min` (Section II-A, Eq. (2)). -/
theorem maternTypeII_intensity_eq_integral_void_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {lam_P D_min : ℝ} (hlam : 0 < lam_P) (hD : 0 < D_min)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal lam_P • volume).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    lam_P * ∫ u in (0 : ℝ)..1,
        P.real {ω | N ω (Metric.ball x₀ D_min ×ˢ Ioo 0 u) = 0} =
      maternHardCoreIntensity lam_P D_min := by
  have hcongr :
      (∫ u in (0 : ℝ)..1, P.real {ω | N ω (Metric.ball x₀ D_min ×ˢ Ioo 0 u) = 0}) =
        ∫ u in (0 : ℝ)..1, Real.exp (-(4 / 3) * Real.pi * D_min ^ 3 * lam_P * u) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with u hu_ne hu_mem
    rw [uIoc_of_le zero_le_one] at hu_mem
    exact maternTypeII_void_prob_eq hlam hD hN x₀ ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hu_ne⟩
  rw [hcongr, maternHardCoreIntensity_eq_integral hlam hD]

/-- Integrating the Matérn type-II first-order intensity over any measurable finite-volume region
$A \subset \mathbb{R}^3$ yields $\lambda_{\rm CH}\,\mathrm{vol}(A)$, showing that the stationary
retained intensity is spatially uniform with constant density `maternHardCoreIntensity`
(Section II-A, Eq. (2) and Proposition 1). -/
theorem maternTypeII_uniform_palm_intensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {lam_P D_min : ℝ} (hlam : 0 < lam_P) (hD : 0 < D_min)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal lam_P • volume).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) (hA_fin : volume A ≠ ⊤) :
    ∫ x in A,
        (lam_P * ∫ u in (0 : ℝ)..1,
          P.real {ω | N ω (Metric.ball x D_min ×ˢ Ioo 0 u) = 0}) =
      maternHardCoreIntensity lam_P D_min * (volume A).toReal := by
  have hcongr :
      (∫ x in A,
        (lam_P * ∫ u in (0 : ℝ)..1,
          P.real {ω | N ω (Metric.ball x D_min ×ˢ Ioo 0 u) = 0})) =
        ∫ _ in A, maternHardCoreIntensity lam_P D_min := by
    refine setIntegral_congr_fun hA fun x _ ↦ ?_
    exact maternTypeII_intensity_eq_integral_void_prob hlam hD hN x
  have hc_nn : 0 ≤ maternHardCoreIntensity lam_P D_min :=
    (maternHardCoreIntensity_pos hlam hD).le
  have hint : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      maternHardCoreIntensity lam_P D_min) A volume :=
    integrableOn_const hA_fin
  have hnn_int : 0 ≤ ∫ _ in A, maternHardCoreIntensity lam_P D_min :=
    setIntegral_nonneg hA fun _ _ ↦ hc_nn
  have hof : ENNReal.ofReal (∫ _ in A, maternHardCoreIntensity lam_P D_min) =
      ENNReal.ofReal (maternHardCoreIntensity lam_P D_min) * volume A := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ hc_nn),
      setLIntegral_const]
  rw [hcongr, ← ENNReal.toReal_ofReal hnn_int, hof, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc_nn]

/-! ### 2. Exchangeability and Non-Independence of Hard-Core CHs (Proposition 1) -/

/-- For an exchangeable candidate point configuration $\xi : \Omega \to \iota \to \alpha$ and any
measurable permutation-equivariant thinning rule `retain`, the marginal distribution of any
retained coordinate $\xi_i$ coincides with that of $\xi_j$ (Section II-A, Proposition 1). -/
theorem matern_exchangeable_retained_marginal {Ω ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsExchangeable ξ μ) (hξ_meas : Measurable ξ)
    {retain : (ι → α) → ι → Prop}
    (hret_meas : ∀ i : ι, MeasurableSet {x : ι → α | retain x i})
    (hret_perm : ∀ (σ : Equiv.Perm ι) (x : ι → α) (i : ι),
      retain (fun k ↦ x (σ k)) i ↔ retain x (σ i))
    (i j : ι) :
    Measure.map (fun ω ↦ ξ ω i) (μ.restrict {ω | retain (ξ ω) i}) =
      Measure.map (fun ω ↦ ξ ω j) (μ.restrict {ω | retain (ξ ω) j}) := by
  classical
  ext B hB
  let σ : Equiv.Perm ι := Equiv.swap i j
  let Φ : (ι → α) → (ι → α) := fun x k ↦ x (σ k)
  let E : Set (ι → α) := {x | x j ∈ B ∧ retain x j}
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
  have hE_meas : MeasurableSet E := (measurable_pi_apply j hB).inter (hret_meas j)
  have hi_meas : Measurable (fun ω ↦ ξ ω i) := (measurable_pi_apply i).comp hξ_meas
  have hj_meas : Measurable (fun ω ↦ ξ ω j) := (measurable_pi_apply j).comp hξ_meas
  have hpre_i : (fun ω ↦ ξ ω i) ⁻¹' B ∩ {ω | retain (ξ ω) i} = (Φ ∘ ξ) ⁻¹' E := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply, E, Φ, σ,
      Equiv.swap_apply_right, hret_perm (Equiv.swap i j) (ξ ω) j]
  have hpre_j : (fun ω ↦ ξ ω j) ⁻¹' B ∩ {ω | retain (ξ ω) j} = ξ ⁻¹' E := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, E]
  rw [Measure.map_apply hi_meas hB, Measure.map_apply hj_meas hB,
    Measure.restrict_apply (hi_meas hB), Measure.restrict_apply (hj_meas hB),
    hpre_i, hpre_j, ← Measure.map_apply (hΦ_meas.comp hξ_meas) hE_meas,
    ← Measure.map_apply hξ_meas hE_meas]
  exact congr_arg (fun m ↦ m E) (hξ.map_comp_perm σ)

/-- The hard-core minimum-distance separation predicate is invariant under coordinate
permutations (Section II-A, `single.tex:185`, and Proposition 1). -/
theorem matern_hardCore_event_perm_invariant {ι α : Type*} [PseudoMetricSpace α]
    (D_min : ℝ) (σ : Equiv.Perm ι) (x : ι → α) :
    (∀ a b : ι, a ≠ b → D_min ≤ dist (x (σ a)) (x (σ b))) ↔
      (∀ a b : ι, a ≠ b → D_min ≤ dist (x a) (x b)) := by
  constructor
  · intro h a b hab
    simpa only [Equiv.apply_symm_apply] using
      h (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab)
  · intro h a b hab; exact h (σ a) (σ b) (σ.injective.ne hab)

/-- Conditioning i.i.d. uniform candidate points in `sphericalConeShell R H_U ξ₀` on any
measurable permutation-invariant hard-core event yields an exchangeable law whose coordinates share
the exact same marginal distribution (Section II-A, Proposition 1). -/
theorem matern_exchangeable_marginal_uniform {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι]
    {ξ : Ω → ι → EuclideanSpace ℝ (Fin 3)} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hξ_meas : ∀ i : ι, Measurable (fun ω ↦ ξ ω i))
    (h_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ ξ ω i) μ)
    {R H_U ξ₀ : ℝ}
    (h_unif : ∀ i : ι, Measure.map (fun ω ↦ ξ ω i) μ =
      (volume (sphericalConeShell R H_U ξ₀))⁻¹ •
        volume.restrict (sphericalConeShell R H_U ξ₀))
    {S : Set (ι → EuclideanSpace ℝ (Fin 3))}
    (hS_meas : MeasurableSet S)
    (hS_perm : ∀ (σ : Equiv.Perm ι) (x : ι → EuclideanSpace ℝ (Fin 3)),
      (fun k ↦ x (σ k)) ∈ S ↔ x ∈ S) :
    ProbabilityTheory.IsExchangeable ξ μ ∧
      ProbabilityTheory.IsExchangeable ξ (μ.restrict {ω | ξ ω ∈ S}) ∧
      ∀ i j : ι,
        Measure.map (fun ω ↦ ξ ω i) (μ.restrict {ω | ξ ω ∈ S}) =
          Measure.map (fun ω ↦ ξ ω j) (μ.restrict {ω | ξ ω ∈ S}) := by
  have hξ_all_meas : Measurable ξ := Measurable.of_eval hξ_meas
  have h_ident : ∀ i j : ι,
      ProbabilityTheory.IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ :=
    fun i j ↦ ⟨(hξ_meas i).aemeasurable, (hξ_meas j).aemeasurable, (h_unif i).trans (h_unif j).symm⟩
  have h_exch : ProbabilityTheory.IsExchangeable ξ μ :=
    ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident
  have h_exch_cond : ProbabilityTheory.IsExchangeable ξ (μ.restrict {ω | ξ ω ∈ S}) := by
    intro σ
    ext E hE
    let Φ : (ι → EuclideanSpace ℝ (Fin 3)) → (ι → EuclideanSpace ℝ (Fin 3)) := fun x k ↦ x (σ k)
    have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
    have hpre1 : (Φ ∘ ξ) ⁻¹' E ∩ {ω | ξ ω ∈ S} = (Φ ∘ ξ) ⁻¹' (E ∩ S) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply, Φ,
        hS_perm σ (ξ ω)]
    have hpre2 : ξ ⁻¹' E ∩ {ω | ξ ω ∈ S} = ξ ⁻¹' (E ∩ S) := by
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    change (Measure.map (Φ ∘ ξ) (μ.restrict {ω | ξ ω ∈ S})) E =
      (Measure.map ξ (μ.restrict {ω | ξ ω ∈ S})) E
    rw [Measure.map_apply (hΦ_meas.comp hξ_all_meas) hE, Measure.map_apply hξ_all_meas hE,
      Measure.restrict_apply ((hΦ_meas.comp hξ_all_meas) hE),
      Measure.restrict_apply (hξ_all_meas hE),
      hpre1, hpre2, ← Measure.map_apply (hΦ_meas.comp hξ_all_meas) (hE.inter hS_meas),
      ← Measure.map_apply hξ_all_meas (hE.inter hS_meas)]
    exact congr_arg (fun m ↦ m (E ∩ S)) (h_exch.map_comp_perm σ)
  refine ⟨h_exch, h_exch_cond, fun i j ↦ ?_⟩
  exact (h_exch_cond.identDistrib_coord hξ_all_meas.aemeasurable i j).map_eq

/-- Permutation equivariance of the concrete Matérn type-II retention predicate
`maternTypeIIRetain` (Section II-A, `single.tex:185`, and Proposition 1). -/
theorem maternTypeIIRetain_perm {ι : Type*} (D_min : ℝ) (σ : Equiv.Perm ι)
    (cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ) (i : ι) :
    maternTypeIIRetain D_min (fun k ↦ cfg (σ k)) i ↔ maternTypeIIRetain D_min cfg (σ i) := by
  simp only [maternTypeIIRetain_iff]
  constructor
  · intro h j hj hdist
    simpa only [Equiv.apply_symm_apply] using
      h (σ.symm j) (fun heq ↦ hj (by rw [← heq, Equiv.apply_symm_apply]))
        (by simpa only [Equiv.apply_symm_apply] using hdist)
  · intro h j hj hdist
    exact h (σ j) (σ.injective.ne hj) hdist

/-- Measurability of the Matérn type-II retention event for any countable candidate index type
(Section II-A, `single.tex:185`, and Proposition 1). -/
theorem measurableSet_maternTypeIIRetain {ι : Type*} [Countable ι]
    (D_min : ℝ) (i : ι) :
    MeasurableSet {cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ | maternTypeIIRetain D_min cfg i} := by
  have heq :
      {cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ | maternTypeIIRetain D_min cfg i} =
        ⋂ j : ι, ⋂ (_ : j ≠ i),
          ({cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ | D_min ≤ dist (cfg i).1 (cfg j).1} ∪
            {cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ | (cfg i).2 < (cfg j).2}) := by
    ext cfg
    simp only [mem_ofPred_eq, maternTypeIIRetain_iff, mem_iInter, mem_union]
    exact ⟨fun h j hj ↦ or_iff_not_imp_left.mpr fun hlt ↦ h j hj (not_le.mp hlt),
      fun h j hj hlt ↦ (h j hj).resolve_left (not_le.mpr hlt)⟩
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hi1 : Measurable fun cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cfg i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have hj1 : Measurable fun cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cfg j).1 :=
    measurable_fst.comp (measurable_pi_apply j)
  have hi2 : Measurable fun cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cfg i).2 :=
    measurable_snd.comp (measurable_pi_apply i)
  have hj2 : Measurable fun cfg : ι → EuclideanSpace ℝ (Fin 3) × ℝ ↦ (cfg j).2 :=
    measurable_snd.comp (measurable_pi_apply j)
  exact (measurableSet_le measurable_const (hi1.dist hj1)).union (measurableSet_lt hi2 hj2)

/-- For any exchangeable marked candidate configuration, all Matérn type-II retained coordinates
share identical marginal distributions (Section II-A, Proposition 1). -/
theorem maternTypeII_retained_marginal_eq {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι]
    {cfg : Ω → ι → EuclideanSpace ℝ (Fin 3) × ℝ} {μ : Measure Ω}
    (hcfg : ProbabilityTheory.IsExchangeable cfg μ) (hcfg_meas : Measurable cfg)
    (D_min : ℝ) (i j : ι) :
    Measure.map (fun ω ↦ cfg ω i) (μ.restrict {ω | maternTypeIIRetain D_min (cfg ω) i}) =
      Measure.map (fun ω ↦ cfg ω j) (μ.restrict {ω | maternTypeIIRetain D_min (cfg ω) j}) :=
  matern_exchangeable_retained_marginal hcfg hcfg_meas
    (measurableSet_maternTypeIIRetain D_min) (maternTypeIIRetain_perm D_min) i j

/-- Obstruction to exact pairwise independence under hard-core repulsion (Proposition 1,
`single.tex:236`, Appendix I `single.tex:1051`): if two
measurable 3D positions $X_1, X_2$ are independent and both charge a common ball
$B(x_0, D_{\min}/2)$ with positive probability, then the hard-core separation event
$\mathrm{dist}(X_1, X_2) \ge D_{\min}$ occurs with probability strictly less than $1$. -/
theorem not_indepFun_of_hardCore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ (Fin 3)}
    (h_indep : ProbabilityTheory.IndepFun X₁ X₂ P)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    {D_min : ℝ}
    (hpos : ∃ x₀ : EuclideanSpace ℝ (Fin 3),
      0 < P.real {ω | X₁ ω ∈ Metric.ball x₀ (D_min / 2)} ∧
      0 < P.real {ω | X₂ ω ∈ Metric.ball x₀ (D_min / 2)}) :
    P {ω | D_min ≤ dist (X₁ ω) (X₂ ω)} < 1 := by
  obtain ⟨x₀, h1, h2⟩ := hpos
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball x₀ (D_min / 2)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP1 : 0 < P (X₁ ⁻¹' B) := (ENNReal.toReal_pos_iff.mp h1).1
  have hP2 : 0 < P (X₂ ⁻¹' B) := (ENNReal.toReal_pos_iff.mp h2).1
  have hinter_pos : 0 < P (X₁ ⁻¹' B ∩ X₂ ⁻¹' B) := by
    rw [h_indep.measure_inter_preimage_eq_mul B B hB hB]
    exact ENNReal.mul_pos hP1.ne' hP2.ne'
  let S : Set Ω := {ω | D_min ≤ dist (X₁ ω) (X₂ ω)}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (hX₁.dist hX₂)
  have hsub : X₁ ⁻¹' B ∩ X₂ ⁻¹' B ⊆ Sᶜ := by
    intro ω ⟨hω₁, hω₂⟩ hle
    have hd1 : dist (X₁ ω) x₀ < D_min / 2 := Metric.mem_ball.mp hω₁
    have hd2 : dist x₀ (X₂ ω) < D_min / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hω₂
    have htri : dist (X₁ ω) (X₂ ω) < D_min := by
      linarith [dist_triangle (X₁ ω) x₀ (X₂ ω)]
    exact not_lt.mpr hle htri
  have hcompl_pos : 0 < P Sᶜ := lt_of_lt_of_le hinter_pos (measure_mono hsub)
  have hsum : P S + P Sᶜ = 1 := by rw [measure_add_measure_compl hS_meas, measure_univ]
  have hlt : P S < P S + P Sᶜ := ENNReal.lt_add_right (measure_ne_top P S) hcompl_pos.ne'
  rwa [hsum] at hlt


end Papers.arxiv_2010_12875
