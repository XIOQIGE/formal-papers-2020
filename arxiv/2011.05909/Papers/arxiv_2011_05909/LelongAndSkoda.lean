module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.CurrentsAndLelong

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Trivial Extension, Lelong Number, Skoda Finiteness, Bidisc Counterexample, and Periodic Currents

Building on `Papers.arxiv_2011_05909.CurrentsAndLelong`, this module formalizes completely under
standard Lean axioms the pluripotential-theoretic and foliated-current results from `lelong.tex`
(Sections 1 and 2, including Definition 2.9 and Theorem 2.10): trivial extension across `0` and
pointwise `(1,1)`-positivity, Lelong–Jensen / Skoda finiteness (`lelongNumberAtZero S < ⊤`), a
smooth `d`-closed counterexample (`unrepaired_skoda_bidisc_monotonicity_false`) to bidisc
monotonicity, and directed harmonic, pushed-forward, and periodic currents.
-/

public section
noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal Real Manifold BoundedContinuousFunction

namespace Papers.arxiv_2011_05909

/-! ### 1. Trivial Extension Across `0` and Pointwise `(1,1)`-Positivity -/

/-- Continuous `ℂ`-linear functional `φ ↦ ∫ p, φ p ∂μ` on `𝓓(Ω, ℂ)` for a finite measure `μ`. -/
def scalarIntegralCLM (Ω : Opens AmbientSpace) (μ : Measure AmbientSpace) : 𝓓(Ω, ℂ) →L[ℂ] ℂ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) μ (fun _ ↦ (1 : ℂ))

@[simp] theorem scalarIntegralCLM_eq_integral (Ω : Opens AmbientSpace) (μ : Measure AmbientSpace)
    [IsLocallyFiniteMeasure μ] (φ : 𝓓(Ω, ℂ)) : scalarIntegralCLM Ω μ φ = ∫ p, φ p ∂μ := by
  have hloc : LocallyIntegrableOn (fun _ : AmbientSpace ↦ (1 : ℂ)) (Ω : Set AmbientSpace) μ :=
    (continuous_const.locallyIntegrable).locallyIntegrableOn _
  rw [scalarIntegralCLM, TestFunction.integralAgainstBilinCLM_eq_integral hloc]; simp

/-- Trivial extension across `0` by zero of a positive `(1,1)`-current of finite mass on
`𝔻² \ {0}` (`0` outside that domain). -/
def trivialExtension (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    Distribution.CurrentDim (bidiscOpens 1) 2 := by
  classical
  by_cases h : IsPositiveCurrent11 T ∧ HasFiniteMass T
  · exact ∑ k : Fin 4, (scalarIntegralCLM (bidiscOpens 1)
      (posCovectorMeasure T (pos11BasisLinForm k))).comp
      (TestFunction.postcompCLMℂ (covectorCoeffPos k))
  · exact 0

theorem trivialExtension_apply_of_pos_of_finiteMass
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (ω : 𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    trivialExtension T ω = ∑ k : Fin 4,
      ∫ p, covectorCoeffPos k (ω p) ∂(posCovectorMeasure T (pos11BasisLinForm k)) := by
  classical
  dsimp only [trivialExtension]; split_ifs with h
  · have : ∀ k : Fin 4, IsFiniteMeasure (posCovectorMeasure T (pos11BasisLinForm k)) :=
      fun k ↦ isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin _
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      scalarIntegralCLM_eq_integral]
    exact Finset.sum_congr rfl fun k _ ↦ by
      congr 1; ext p; exact TestFunction.postcompCLMℂ_apply _ _ p
  · exact absurd ⟨hpos, hfin⟩ h

private lemma puncturedBidiscOpens_le_bidiscOpens_one :
    puncturedBidiscOpens ≤ bidiscOpens 1 := fun p hp ↦ by
  rw [← SetLike.mem_coe, coe_puncturedBidiscOpens] at hp
  rw [← SetLike.mem_coe, coe_bidiscOpens]; exact hp.1

/-- Restricting `trivialExtension T` back to `𝔻² \ {0}` recovers `T`. -/
theorem currentRestrictCLM_trivialExtension
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) :
    (Distribution.currentRestrictCLM (trivialExtension T) :
      Distribution.CurrentDim puncturedBidiscOpens 2) = T := by
  ext ω; rw [Distribution.currentRestrictCLM_apply,
    trivialExtension_apply_of_pos_of_finiteMass hpos hfin,
    apply_eq_sum_integral_posCovectorMeasure hpos ω]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ext p; rw [TestFunction.monoCLMℂ_apply puncturedBidiscOpens_le_bidiscOpens_one]

private def originBump (r₀ : ℝ) (hr₀ : 0 < r₀) : ContDiffBump (0 : ℝ) :=
  ⟨(r₀ / 2) ^ 2, r₀ ^ 2, by positivity, (sq_lt_sq₀ (by positivity) hr₀.le).mpr (half_lt_self hr₀)⟩
private def originCutoff (r₀ : ℝ) (hr₀ : 0 < r₀) (p : AmbientSpace) : ℝ :=
  originBump r₀ hr₀ (‖p‖ ^ 2)
private lemma contDiff_originCutoff {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ (⊤ : ℕ∞) (originCutoff r₀ hr₀) :=
  ((originBump r₀ hr₀).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ)
private lemma originCutoff_mem_Icc {r₀ : ℝ} (hr₀ : 0 < r₀) (p : AmbientSpace) :
    originCutoff r₀ hr₀ p ∈ Icc 0 1 := ⟨(originBump r₀ hr₀).nonneg, (originBump r₀ hr₀).le_one⟩

private lemma originCutoff_eventuallyEq_one {r₀ : ℝ} (hr₀ : 0 < r₀) :
    originCutoff r₀ hr₀ =ᶠ[𝓝 0] 1 := by
  filter_upwards [ball_mem_nhds (0 : AmbientSpace) (half_pos hr₀)] with q hq
  have hlt : ‖q‖ < r₀ / 2 := by simpa using hq
  refine (originBump r₀ hr₀).one_of_mem_closedBall ?_
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mpr hlt.le

private lemma originCutoff_eq_zero_of_le_norm {r₀ : ℝ} (hr₀ : 0 < r₀) {p : AmbientSpace}
    (hp : r₀ ≤ ‖p‖) : originCutoff r₀ hr₀ p = 0 :=
  (originBump r₀ hr₀).zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ hr₀.le (norm_nonneg p)).mpr hp)

private def puncturedCutoff (r₀ : ℝ) (hr₀ : 0 < r₀) (φ : 𝓓(bidiscOpens 1, ℂ)) :
    𝓓(puncturedBidiscOpens, ℂ) where
  toFun p := ((1 - originCutoff r₀ hr₀ p : ℝ) : ℂ) * φ p
  contDiff' := ((Complex.ofRealCLM.contDiff.of_le le_top).comp
    (contDiff_const.sub (contDiff_originCutoff hr₀))).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' p hp := by
    rw [coe_puncturedBidiscOpens, mem_puncturedBidisc_iff]
    have hp_φ := φ.tsupport_subset (tsupport_mul_subset_right
      (f := fun q ↦ ((1 - originCutoff r₀ hr₀ q : ℝ) : ℂ)) (g := φ) hp)
    rw [coe_bidiscOpens] at hp_φ; refine ⟨hp_φ, fun hp0 ↦ ?_⟩
    subst hp0; refine absurd hp (notMem_tsupport_iff_eventuallyEq.mpr ?_)
    filter_upwards [originCutoff_eventuallyEq_one hr₀] with q hq; simp [hq]

private lemma posCovectorMeasure_punctured_singleton_zero
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) (ℓ : AmbientSpace →L[ℂ] ℂ) :
    posCovectorMeasure T ℓ ({0} : Set AmbientSpace) = 0 :=
  measure_mono_null (t := (puncturedBidiscOpens : Set AmbientSpace)ᶜ) (fun p hp hp' ↦ by
    rw [coe_puncturedBidiscOpens, mem_puncturedBidisc_iff] at hp'
    exact hp'.2 (mem_singleton_iff.mp hp)) (posCovectorMeasure_compl T ℓ)

private lemma trivialExtension_smulConstCovector_pos11Covector
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (ℓ : AmbientSpace →L[ℂ] ℂ) (φ : 𝓓(bidiscOpens 1, ℂ)) :
    trivialExtension T (smulConstCovectorCLM (bidiscOpens 1) (pos11Covector ℓ) φ) =
      ∫ p, φ p ∂(posCovectorMeasure T ℓ) := by
  have : ∀ k : Fin 4, IsFiniteMeasure (posCovectorMeasure T (pos11BasisLinForm k)) :=
    fun k ↦ isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin _
  have : IsFiniteMeasure (posCovectorMeasure T ℓ) :=
    isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin ℓ
  let rn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let φn (n : ℕ) : 𝓓(puncturedBidiscOpens, ℂ) := puncturedCutoff (rn n) (by positivity) φ
  have h_step : ∀ n : ℕ, (∑ k : Fin 4, ∫ p, covectorCoeffPos k (pos11Covector ℓ) * (φn n p)
      ∂(posCovectorMeasure T (pos11BasisLinForm k))) =
      ∫ p, φn n p ∂(posCovectorMeasure T ℓ) := fun n ↦ by
    have h1 := congrArg (fun S : Distribution.CurrentDim puncturedBidiscOpens 2 ↦
      S (smulConstCovectorCLM puncturedBidiscOpens (pos11Covector ℓ) (φn n)))
      (currentRestrictCLM_trivialExtension hpos hfin)
    rw [Distribution.currentRestrictCLM_apply,
      trivialExtension_apply_of_pos_of_finiteMass hpos hfin,
      apply_smulConstCovector_pos11Covector_eq_integral hpos ℓ (φn n)] at h1
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h1
    congr 1; ext p; rw [TestFunction.monoCLMℂ_apply puncturedBidiscOpens_le_bidiscOpens_one,
      smulConstCovectorCLM_apply, map_smul, smul_eq_mul, mul_comm]
  have h_conv : ∀ (μ : Measure AmbientSpace) [IsFiniteMeasure μ], μ ({0} : Set AmbientSpace) = 0 →
      Tendsto (fun n ↦ ∫ p, φn n p ∂μ) atTop (𝓝 (∫ p, φ p ∂μ)) := fun μ _ hμ0 ↦ by
    have hae : ∀ᵐ p ∂μ, p ≠ 0 := by rw [ae_iff]; simpa [Classical.not_not] using hμ0
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖(φ : AmbientSpace →ᵇ ℂ)‖)
      (fun n ↦ (φn n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun p ↦ ?_) ?_
    · have hIcc := originCutoff_mem_Icc (r₀ := rn n) (by positivity) p
      change ‖((1 - originCutoff (rn n) _ p : ℝ) : ℂ) * φ p‖ ≤ ‖(φ : AmbientSpace →ᵇ ℂ)‖
      rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hIcc.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hIcc.1)).trans
        (BoundedContinuousFunction.norm_coe_le_norm (φ : AmbientSpace →ᵇ ℂ) p)
    · filter_upwards [hae] with p hp0; refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖p‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have h1 : rn n ≤ ‖p‖ := (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [(div_lt_iff₀ hp_pos).mp hN, show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
      have h0 : originCutoff (rn n) (by positivity) p = 0 :=
        originCutoff_eq_zero_of_le_norm (by positivity) h1
      change φ p = ((1 - originCutoff (rn n) _ p : ℝ) : ℂ) * φ p; simp [h0]
  have hterm : ∀ k : Fin 4, Tendsto (fun n ↦ ∫ p, covectorCoeffPos k (pos11Covector ℓ) * (φn n p)
        ∂(posCovectorMeasure T (pos11BasisLinForm k))) atTop
      (𝓝 (∫ p, covectorCoeffPos k (smulConstCovectorCLM (bidiscOpens 1) (pos11Covector ℓ) φ p)
        ∂(posCovectorMeasure T (pos11BasisLinForm k)))) := fun k ↦ by
    simp_rw [smulConstCovectorCLM_apply, map_smul, smul_eq_mul,
      mul_comm (φ _) (covectorCoeffPos k (pos11Covector ℓ)), integral_const_mul]
    exact (h_conv _ (posCovectorMeasure_punctured_singleton_zero T _)).const_mul _
  have hlhs : Tendsto (fun n ↦ ∑ k : Fin 4, ∫ p, covectorCoeffPos k (pos11Covector ℓ) * (φn n p)
        ∂(posCovectorMeasure T (pos11BasisLinForm k))) atTop
      (𝓝 (trivialExtension T (smulConstCovectorCLM (bidiscOpens 1) (pos11Covector ℓ) φ))) := by
    rw [trivialExtension_apply_of_pos_of_finiteMass hpos hfin]; simp_rw [Fin.sum_univ_four]
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
  exact tendsto_nhds_unique hlhs ((h_conv (posCovectorMeasure T ℓ)
    (posCovectorMeasure_punctured_singleton_zero T ℓ)).congr fun n ↦ (h_step n).symm)

/-- The trivial extension of any current on `𝔻² \ {0}` is a positive `(1,1)`-current on `𝔻²`. -/
theorem isPositiveCurrent11_trivialExtension
    (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    IsPositiveCurrent11 (trivialExtension T) := by
  by_cases h : IsPositiveCurrent11 T ∧ HasFiniteMass T
  · rw [isPositiveCurrent11_iff, isBidegree11_iff]
    refine ⟨fun φ ↦ ⟨by rw [trivialExtension_apply_of_pos_of_finiteMass h.1 h.2]; simp,
      by rw [trivialExtension_apply_of_pos_of_finiteMass h.1 h.2]; simp⟩, fun ℓ φ hφ ↦ ?_⟩
    rw [trivialExtension_smulConstCovector_pos11Covector h.1 h.2 ℓ φ,
      show (fun p : AmbientSpace ↦ φ p) = fun p ↦ ((φ p).re : ℂ) from
        funext fun p ↦ Complex.ext rfl (by simp [(hφ p).1]), integral_complex_ofReal]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact integral_nonneg fun p ↦ (hφ p).2⟩
  · classical
    have h0 : trivialExtension T = 0 := by dsimp only [trivialExtension]; split_ifs; rfl
    rw [h0]; exact isPositiveCurrent11_zero _

/-- For positive `(1,1)`-currents of finite mass on `𝔻² \ {0}`, `trivialExtension` preserves the
Kähler trace measure on `AmbientSpace`. -/
theorem kahlerMeasure_trivialExtension
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) : kahlerMeasure (trivialExtension T) = kahlerMeasure T := by
  have hc_T : kahlerMeasure T ((bidiscOpens 1 : Set AmbientSpace))ᶜ = 0 :=
    measure_mono_null (t := (puncturedBidiscOpens : Set AmbientSpace)ᶜ) (fun p hp hp' ↦ by
      rw [coe_puncturedBidiscOpens] at hp'; rw [coe_bidiscOpens] at hp; exact hp hp'.1)
      (kahlerMeasure_compl T)
  have : IsFiniteMeasure (kahlerMeasure T) := isFiniteMeasure_kahlerMeasure_of_hasFiniteMass hfin
  refine measure_eq_of_eq_on_testFun (kahlerMeasure_compl (trivialExtension T)) hc_T
    (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top _ hK hKΩ)
    (fun K _ _ ↦ measure_lt_top (kahlerMeasure T) K) fun φ ↦ ?_
  have : IsFiniteMeasure (posCovectorMeasure T zCoordCLM) :=
    isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin zCoordCLM
  have : IsFiniteMeasure (posCovectorMeasure T wCoordCLM) :=
    isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin wCoordCLM
  rw [integral_kahlerMeasure_ofReal (isPositiveCurrent11_trivialExtension T) φ,
    kahlerMeasure_eq_add_posCovectorMeasure T,
    integral_add_measure
      (integrable_testFun_of_compact_lt_top (fun K _ _ ↦ measure_lt_top _ K) φ)
      (integrable_testFun_of_compact_lt_top (fun K _ _ ↦ measure_lt_top _ K) φ)]
  have hadd : smulConstCovectorCLM (bidiscOpens 1) kahlerForm (ofRealTestFun _ φ) =
      smulConstCovectorCLM (bidiscOpens 1) (pos11Covector zCoordCLM) (ofRealTestFun _ φ) +
        smulConstCovectorCLM (bidiscOpens 1) (pos11Covector wCoordCLM) (ofRealTestFun _ φ) := by
    ext p v; simp [kahlerForm_def]
  rw [hadd, map_add, trivialExtension_smulConstCovector_pos11Covector hpos hfin zCoordCLM,
    trivialExtension_smulConstCovector_pos11Covector hpos hfin wCoordCLM]
  simp [integral_complex_ofReal]

/-- `trivialExtension` preserves Kähler mass on every subset `U ⊆ AmbientSpace`. -/
theorem kahlerMass_trivialExtension
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (U : Set AmbientSpace) :
    kahlerMass (trivialExtension T) U = kahlerMass T U := by
  simp [kahlerMass_def, kahlerMeasure_trivialExtension hpos hfin]

/-- Every trivial extension has finite Kähler mass on `𝔻²`. -/
theorem hasFiniteMass_trivialExtension (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    HasFiniteMass (trivialExtension T) := by
  by_cases h : IsPositiveCurrent11 T ∧ HasFiniteMass T
  · have := isFiniteMeasure_kahlerMeasure_of_hasFiniteMass h.2
    rw [hasFiniteMass_iff, kahlerMass_trivialExtension h.1 h.2, kahlerMass_def]
    exact measure_lt_top (kahlerMeasure T) _
  · classical
    have h0 : trivialExtension T = 0 := by dsimp only [trivialExtension]; split_ifs; rfl
    have hmeas0 : kahlerMeasure (0 : Distribution.CurrentDim (bidiscOpens 1) 2) = 0 :=
      measure_eq_of_eq_on_testFun (kahlerMeasure_compl _) (by simp)
        (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top _ hK hKΩ) (by simp) fun φ ↦ by
          rw [integral_kahlerMeasure_ofReal (isPositiveCurrent11_zero _) φ]; simp
    simp [h0, hasFiniteMass_iff, kahlerMass_def, hmeas0]

private lemma measure_compact_le_ofReal_integral_cutoff {Ω : Opens AmbientSpace}
    {μ : Measure AmbientSpace}
    (hfin : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (Ω : Set AmbientSpace) → μ K < ⊤)
    {K : Set AmbientSpace} (hK : IsCompact K) {χ : 𝓓(Ω, ℝ)} (hχ0 : ∀ p, 0 ≤ χ p)
    (hχ1 : ∀ᶠ p in 𝓝ˢ K, χ p = 1) : μ K ≤ ENNReal.ofReal (∫ p, χ p ∂μ) := by
  calc μ K = ∫⁻ _ in K, 1 ∂μ := by simp
    _ ≤ ∫⁻ p, ENNReal.ofReal (χ p) ∂μ := by
        rw [← lintegral_indicator hK.measurableSet]; refine lintegral_mono fun p ↦ ?_
        by_cases hp : p ∈ K <;> simp [hp, hχ1.self_of_nhdsSet p]
    _ = ENNReal.ofReal (∫ p, χ p ∂μ) := (ofReal_integral_eq_lintegral_ofReal
        (integrable_testFun_of_compact_lt_top hfin χ) (.of_forall hχ0)).symm

/-- If `T` is a `dd^c`-closed positive `(1,1)`-current of finite mass on `𝔻² \ {0}` vanishing on a
punctured neighborhood `B(0, δ) \ {0}`, then `trivialExtension T` is `dd^c`-closed on `𝔻²`. -/
theorem isDdcClosed_trivialExtension_of_zero_notMem_closure_support
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (hddc : IsDdcClosed T) {δ : ℝ} (hδ : 0 < δ)
    (hvanish : ∀ ω : 𝓓(puncturedBidiscOpens, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ),
      tsupport ω ⊆ ball 0 δ → T ω = 0) :
    IsDdcClosed (trivialExtension T) := by
  have hmeas_full_ball : ∀ k : Fin 4,
      posCovectorMeasure T (pos11BasisLinForm k) (ball (0 : AmbientSpace) δ) = 0 := fun k ↦ by
    set μ := posCovectorMeasure T (pos11BasisLinForm k)
    have : IsFiniteMeasure μ := isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass hfin _
    have hopen0 : μ (puncturedBidisc ∩ ball 0 δ) = 0 := by
      rw [(innerRegularWRT_isCompact_isOpen μ).measure_eq_iSup
        (isOpen_puncturedBidisc.inter isOpen_ball)]
      simp only [ENNReal.iSup_eq_zero]; intro K hKsub hK
      obtain ⟨χ, hχ01, hχ1, hχ_supp⟩ := TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
        (Ω := puncturedBidiscOpens) hK (isOpen_puncturedBidisc.inter isOpen_ball) hKsub
        (fun p hp ↦ by rw [coe_puncturedBidiscOpens]; exact hp.1)
      have hsupp_ω : tsupport (smulConstCovectorCLM puncturedBidiscOpens
          (pos11Covector (pos11BasisLinForm k)) (ofRealTestFun _ χ)) ⊆ ball 0 δ :=
        (closure_minimal (fun p hp ↦ subset_tsupport _ (mem_support.mpr fun h0 ↦
          mem_support.mp hp (by ext v; simp [smulConstCovectorCLM_apply, h0])))
          isClosed_closure).trans (hχ_supp.trans inter_subset_right)
      have hint0 : ∫ p, χ p ∂μ = 0 := by
        rw [integral_posCovectorMeasure_ofReal hpos (pos11BasisLinForm k) χ,
          hvanish _ hsupp_ω, Complex.zero_re]
      simpa [hint0] using measure_compact_le_ofReal_integral_cutoff
        (fun _ _ _ ↦ measure_lt_top μ _) hK (fun p ↦ (hχ01 p).1) hχ1
    refine measure_mono_null (t := (puncturedBidisc ∩ ball 0 δ) ∪
      (puncturedBidiscOpens : Set AmbientSpace)ᶜ) (fun p hp ↦ ?_)
      (measure_union_null hopen0 (posCovectorMeasure_compl T _))
    by_cases hp' : p ∈ puncturedBidisc
    · exact Or.inl ⟨hp', hp⟩
    · exact Or.inr (by rwa [coe_puncturedBidiscOpens])
  rw [isDdcClosed_iff]; ext φ; rw [ddcCurrent_apply, zero_apply]
  set r₀ : ℝ := min (δ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ) (by norm_num)
  have hη_supp : tsupport (originCutoff r₀ hr₀_pos) ⊆ closedBall (0 : AmbientSpace) r₀ :=
    closure_minimal (fun p hp ↦ by
      by_contra hlt; rw [mem_closedBall, dist_zero_right, not_le] at hlt
      exact mem_support.mp hp (originCutoff_eq_zero_of_le_norm hr₀_pos hlt.le))
      isClosed_closedBall
  let φ₁ : 𝓓(bidiscOpens 1, ℂ) :=
    { toFun := fun p ↦ (originCutoff r₀ hr₀_pos p : ℂ) * φ p
      contDiff' := ((Complex.ofRealCLM.contDiff.of_le le_top).comp
        (contDiff_originCutoff hr₀_pos)).mul φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport.mul_left
      tsupport_subset' := (tsupport_mul_subset_right
        (f := fun p ↦ (originCutoff r₀ hr₀_pos p : ℂ)) (g := φ)).trans φ.tsupport_subset }
  let φ₂ : 𝓓(puncturedBidiscOpens, ℂ) := puncturedCutoff r₀ hr₀_pos φ
  have hsplit : φ = φ₁ + TestFunction.monoCLMℂ φ₂ := by
    ext p; rw [FunLike.coe_add, Pi.add_apply,
      TestFunction.monoCLMℂ_apply puncturedBidiscOpens_le_bidiscOpens_one]
    change φ p = (originCutoff r₀ hr₀_pos p : ℂ) * φ p +
      ((1 - originCutoff r₀ hr₀_pos p : ℝ) : ℂ) * φ p
    push_cast; ring
  rw [hsplit, map_add, map_add]
  have h2 :
      trivialExtension T (ddcTestFormCLM (bidiscOpens 1) (TestFunction.monoCLMℂ φ₂)) = 0 := by
    rw [ddcTestFormCLM_monoCLMℂ puncturedBidiscOpens_le_bidiscOpens_one,
      ← Distribution.currentRestrictCLM_apply, currentRestrictCLM_trivialExtension hpos hfin,
      ← ddcCurrent_apply, isDdcClosed_iff.mp hddc, zero_apply]
  have h1 : trivialExtension T (ddcTestFormCLM (bidiscOpens 1) φ₁) = 0 := by
    rw [trivialExtension_apply_of_pos_of_finiteMass hpos hfin]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsupp₁ : tsupport (ddcTestFormCLM (bidiscOpens 1) φ₁) ⊆ ball 0 δ :=
      (tsupport_ddcTestFormCLM_subset φ₁).trans
        (((tsupport_mul_subset_left (f := fun p ↦ (originCutoff r₀ hr₀_pos p : ℂ)) (g := φ)).trans
          (closure_minimal (fun p hp ↦ hη_supp (subset_tsupport _ (by simpa using hp)))
            isClosed_closedBall)).trans
          (closedBall_subset_ball (min_lt_of_left_lt (half_lt_self hδ))))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 δ) fun p hp ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hsupp₁ h)), map_zero]]
    exact setIntegral_measure_zero _ (hmeas_full_ball k)
  rw [h1, h2, add_zero]

/-- **Pointwise `(1,1)`-positivity**: if `T` is a positive `(1,1)`-current on `Ω` and a test
`2`-form `ω ∈ 𝓓(Ω, ...)` has bidegree `(1,1)` and evaluates to a nonnegative real number along
every complex line `![u, I • u]` at every point, then `(T ω).im = 0` and `0 ≤ (T ω).re`. -/
theorem IsPositiveCurrent11.apply_nonneg_of_pointwise_pos11 {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T)
    {ω : 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)} (hhol : ∀ p, covectorCoeffHol20 (ω p) = 0)
    (hanti : ∀ p, covectorCoeffAntihol02 (ω p) = 0)
    (hpos : ∀ p u, (ω p ![u, Complex.I • u]).im = 0 ∧ 0 ≤ (ω p ![u, Complex.I • u]).re) :
    (T ω).im = 0 ∧ 0 ≤ (T ω).re := by
  obtain ⟨χ₀, hχ₀_one, hχ₀_Icc⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    ω.hasCompactSupport.isCompact ω.tsupport_subset
  let K₀ : Set AmbientSpace := tsupport χ₀
  let C_tot : ℝ := ∑ k : Fin 4, ‖covectorCoeffPos k‖ *
    (posCovectorMeasure T (pos11BasisLinForm k) K₀).toReal
  have hC_div : ∀ {δ : ℝ}, 0 < δ → C_tot * (δ / (|C_tot| + 1)) ≤ δ := fun {δ} hδ ↦
    (mul_le_mul_of_nonneg_right (le_abs_self C_tot) (by positivity)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg C_tot])
  suffices h_approx : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ ‖T ω - z‖ ≤ C_tot * ε by
    refine ⟨eq_of_abs_sub_le_all fun δ hδ ↦ ?_, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
    · obtain ⟨z, hzim, -, hzdist⟩ := h_approx (δ / (|C_tot| + 1)) (by positivity)
      rw [sub_zero, show (T ω).im = (T ω - z).im by rw [Complex.sub_im, hzim, sub_zero]]
      exact (Complex.abs_im_le_norm _).trans (hzdist.trans (hC_div hδ))
    · obtain ⟨z, -, hzre, hzdist⟩ := h_approx (δ / (|C_tot| + 1)) (by positivity)
      have h1 : z.re - (T ω).re ≤ ‖T ω - z‖ := by
        rw [norm_sub_rev, ← Complex.sub_re]; exact Complex.re_le_norm _
      linarith [hC_div hδ]
  intro ε hε; classical
  have hball : ∀ x : AmbientSpace, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, ‖ω y - ω x‖ < ε := fun x ↦ by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp ω.continuous.continuousAt ε hε
    exact ⟨δ, hδ, fun y hy ↦ by simpa [dist_eq_norm] using hd hy⟩
  choose r hr_pos hr_dist using hball
  obtain ⟨s, hs⟩ := ω.hasCompactSupport.isCompact.elim_finite_subcover
    (fun x : AmbientSpace ↦ ball x (r x)) (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hr_pos x)⟩)
  have hs' : tsupport ω ⊆ ⋃ i : s, ball (i : AmbientSpace) (r i) := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx); exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, AmbientSpace)
    (isClosed_tsupport ω) (fun i : s ↦ ball (i : AmbientSpace) (r i)) (fun _ ↦ isOpen_ball) hs'
  let χ (i : s) : 𝓓(Ω, ℝ) :=
    { toFun := fun y ↦ ρ i y * χ₀ y
      contDiff' := ((ρ i).contMDiff.contDiff.of_le (by simp)).mul χ₀.contDiff
      hasCompactSupport' := χ₀.hasCompactSupport.mul_left
      tsupport_subset' :=
        (tsupport_mul_subset_right (f := ρ i) (g := χ₀)).trans χ₀.tsupport_subset }
  let ω_app : 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
    ∑ i : s, smulConstCovectorCLM Ω (ω (i : AmbientSpace)) (ofRealTestFun Ω (χ i))
  have hχ_nn : ∀ (i : s) (y : AmbientSpace),
      (ofRealTestFun Ω (χ i) y).im = 0 ∧ 0 ≤ (ofRealTestFun Ω (χ i) y).re := fun i y ↦ by
    rw [ofRealTestFun_apply]
    exact ⟨Complex.ofReal_im _,
      by rw [Complex.ofReal_re]; exact mul_nonneg (ρ.nonneg i y) (hχ₀_Icc y).1⟩
  have hT_pos := (isPositiveCurrent11_iff.mp hT).2
  have hterm_nn : ∀ i : s,
      (T (smulConstCovectorCLM Ω (ω (i : AmbientSpace)) (ofRealTestFun Ω (χ i)))).im = 0 ∧
        0 ≤ (T (smulConstCovectorCLM Ω (ω (i : AmbientSpace)) (ofRealTestFun Ω (χ i)))).re :=
    fun i ↦ by
      obtain ⟨ℓ₁, ℓ₂, hℓ⟩ := exists_eq_add_pos11Covector_of_nonneg (ω (i : AmbientSpace))
        (hhol _) (hanti _) (hpos _)
      have hsplit_i : smulConstCovectorCLM Ω (ω (i : AmbientSpace)) (ofRealTestFun Ω (χ i)) =
          smulConstCovectorCLM Ω (pos11Covector ℓ₁) (ofRealTestFun Ω (χ i)) +
            smulConstCovectorCLM Ω (pos11Covector ℓ₂) (ofRealTestFun Ω (χ i)) := by
        ext y v; simp [hℓ]
      rw [hsplit_i, map_add, Complex.add_im, Complex.add_re,
        (hT_pos ℓ₁ _ (hχ_nn i)).1, (hT_pos ℓ₂ _ (hχ_nn i)).1, add_zero]
      exact ⟨rfl, add_nonneg (hT_pos ℓ₁ _ (hχ_nn i)).2 (hT_pos ℓ₂ _ (hχ_nn i)).2⟩
  refine ⟨T ω_app,
    by rw [map_sum, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ (hterm_nn i).1,
    by rw [map_sum, Complex.re_sum]; exact Finset.sum_nonneg fun i _ ↦ (hterm_nn i).2, ?_⟩
  have h_pt_bound : ∀ y : AmbientSpace, ‖(ω - ω_app) y‖ ≤ ε := fun y ↦ by
    have hsum_le : ∑ i : s, ρ i y ≤ 1 := by simpa [finsum_eq_sum_of_fintype] using ρ.sum_le_one y
    have hω_sum : ω y = (∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ)) • ω y := by
      by_cases hy : y ∈ tsupport ω
      · have h1 : ∑ i : s, ρ i y * χ₀ y = 1 := by
          simp_rw [hχ₀_one.self_of_nhdsSet y hy, mul_one]
          simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy
        rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_smul]
      · ext v; simp [image_eq_zero_of_notMem_tsupport hy]
    have hdiff_eq : (ω - ω_app) y =
        ∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ) • (ω y - ω (i : AmbientSpace)) := by
      ext v; have hv := congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hω_sum
      simp only [ω_app, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
        smulConstCovectorCLM_apply, ofRealTestFun_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul] at hv ⊢
      conv_lhs => rw [hv]
      change (∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ)) * (ω y) v -
        ∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ) * (ω (i : AmbientSpace)) v =
        ∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ) * ((ω y) v - (ω (i : AmbientSpace)) v)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hdiff_eq]; refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ i : s, ‖((ρ i y * χ₀ y : ℝ) : ℂ) • (ω y - ω (i : AmbientSpace))‖
        ≤ ∑ i : s, ρ i y * ε := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Complex.norm_of_nonneg (mul_nonneg (ρ.nonneg i y) (hχ₀_Icc y).1)]
            by_cases hρ0 : ρ i y = 0
            · simp [hρ0]
            · exact (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right (ρ.nonneg i y) (hχ₀_Icc y).2) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (hr_dist i y
                  (hρ_sub i (subset_tsupport _ (mem_support.mpr hρ0)))).le (ρ.nonneg i y))
      _ = (∑ i : s, ρ i y) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ ε := by nlinarith
  have hsupp_K₀ : ∀ y, y ∉ K₀ → (ω - ω_app) y = 0 := fun y hy ↦ by
    have hχ₀0 : χ₀ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hy_not_ω : y ∉ tsupport ω := fun h ↦ by linarith [hχ₀_one.self_of_nhdsSet y h]
    ext v; simp only [ω_app, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smulConstCovectorCLM_apply, ofRealTestFun_apply, image_eq_zero_of_notMem_tsupport hy_not_ω,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply]
    change 0 - ∑ i : s, ((ρ i y * χ₀ y : ℝ) : ℂ) * ω (i : AmbientSpace) v = 0; simp [hχ₀0]
  rw [← map_sub, apply_eq_sum_integral_posCovectorMeasure hT (ω - ω_app)]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
  set μk := posCovectorMeasure T (pos11BasisLinForm k)
  have hμk_fin : μk K₀ < ⊤ :=
    posCovectorMeasure_compact_lt_top T _ χ₀.hasCompactSupport.isCompact χ₀.tsupport_subset
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K₀) fun y hy ↦ by
    rw [hsupp_K₀ y hy, map_zero]]
  calc ‖∫ y in K₀, covectorCoeffPos k ((ω - ω_app) y) ∂μk‖
      ≤ (‖covectorCoeffPos k‖ * ε) * μk.real K₀ :=
        norm_setIntegral_le_of_norm_le_const hμk_fin fun y _ ↦
          ((covectorCoeffPos k).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (h_pt_bound y) (norm_nonneg _))
    _ = ‖covectorCoeffPos k‖ * (μk K₀).toReal * ε := by rw [Measure.real]; ring

/-! ### 2. Lelong Number at `0` and Skoda Finiteness -/

/-- Lelong number `ν(T, 0) = limsup_{r → 0⁺} (π r²)⁻¹ ‖T‖_{r 𝔻²}` on concentric bidiscs. -/
def lelongNumberAtZero {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r))
    (𝓝[>] 0)

theorem lelongNumberAtZero_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    lelongNumberAtZero T = Filter.limsup
      (fun r : ℝ ↦ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass T (bidisc r)) (𝓝[>] 0) := by
  rfl

private theorem re_leviForm_comp_norm_sq {ψ : ℝ → ℝ} {p : AmbientSpace}
    (hψ : ContDiffAt ℝ 2 ψ (‖p‖ ^ 2)) (v : AmbientSpace) :
    (TauCeti.leviForm (fun q : AmbientSpace ↦ ψ (‖q‖ ^ 2)) p v v).re =
      deriv ψ (‖p‖ ^ 2) * ‖v‖ ^ 2 +
        iteratedDeriv 2 ψ (‖p‖ ^ 2) * ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 := by
  have hsq : ContDiffAt ℝ 2 (fun q : AmbientSpace ↦ ‖q‖ ^ 2) p := (contDiff_norm_sq ℝ).contDiffAt
  have hcomp :=
    TauCeti.leviForm_scalar_comp_apply (f := fun q : AmbientSpace ↦ ‖q‖ ^ 2) hψ hsq v v
  change (TauCeti.leviForm (ψ ∘ fun q : AmbientSpace ↦ ‖q‖ ^ 2) p v v).re = _
  rw [hcomp, TauCeti.leviForm_norm_sq]
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun q : AmbientSpace ↦ ‖q‖ ^ 2) p) v =
      2 * @inner ℂ AmbientSpace _ p v := by
    let _ := InnerProductSpace.complexToReal (G := AmbientSpace)
    rw [StrongDual.extendRCLike_apply, fderiv_norm_sq_apply]
    simp only [smul_apply, innerSL_apply_apply, RCLike.I_to_complex, nsmul_eq_mul]
    have hre1 : @inner ℝ AmbientSpace _ p v = (@inner ℂ AmbientSpace _ p v).re := rfl
    have hre2 : @inner ℝ AmbientSpace _ p (Complex.I • v) =
        -(@inner ℂ AmbientSpace _ p v).im := by
      change (@inner ℂ AmbientSpace _ p (Complex.I • v)).re = _
      rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    rw [hre1, hre2]; apply Complex.ext <;> simp
  rw [hext]; set z : ℂ := @inner ℂ AmbientSpace _ p v
  have hconj : (4 : ℂ)⁻¹ * (starRingEnd ℂ (2 * z) * (2 * z)) = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    calc (4 : ℂ)⁻¹ * (starRingEnd ℂ (2 * z) * (2 * z))
        = z * starRingEnd ℂ z := by rw [map_mul, map_ofNat]; ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hvv : (innerₛₗ ℂ v v : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rw [hvv, hconj]; simp [Complex.add_re, Complex.mul_re, -Complex.ofReal_pow]

private lemma closedBall_subset_unitBidisc {R : ℝ} (hR : R < 1) :
    closedBall (0 : AmbientSpace) R ⊆ bidisc 1 := fun p hp ↦ by
  rw [mem_closedBall, dist_zero_right] at hp
  exact ⟨(norm_zCoord_le p).trans_lt (hp.trans_lt hR),
    (norm_wCoord_le p).trans_lt (hp.trans_lt hR)⟩

private lemma deriv_log_add_const {c t : ℝ} (hpos : 0 < t + c) :
    deriv (fun s : ℝ ↦ Real.log (s + c)) t = (t + c)⁻¹ ∧
      iteratedDeriv 2 (fun s : ℝ ↦ Real.log (s + c)) t = -((t + c) ^ 2)⁻¹ := by
  have hd1 : Filter.EventuallyEq (𝓝 t) (deriv (fun u : ℝ ↦ Real.log (u + c)))
      (fun s ↦ (s + c)⁻¹) := by
    filter_upwards [(continuous_id.add continuous_const).isOpen_preimage (Ioi 0) isOpen_Ioi
      |>.mem_nhds hpos] with s hs
    simpa using (((hasDerivAt_id s).add_const c).log (ne_of_gt hs)).deriv
  refine ⟨hd1.self_of_nhds, ?_⟩; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
  have hd2 := (((hasDerivAt_id' t).add_const c).inv (ne_of_gt hpos)).deriv
  have hfun : ((fun x : ℝ ↦ x + c)⁻¹) = fun s : ℝ ↦ (s + c)⁻¹ := rfl
  rw [← hfun, hd2]; ring

private def skodaBump : ContDiffBump (0 : ℝ) := ⟨5 / 16, 9 / 16, by norm_num, by norm_num⟩
private def skodaTestFun (r : ℝ) (hr_pos : 0 < r) : 𝓓(bidiscOpens 1, ℝ) :=
  let ψ : ℝ → ℝ := fun s ↦ skodaBump s * Real.log (s + r ^ 2)
  have hψ : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ (⊤ : ℕ∞) ψ s := fun s hs ↦
    skodaBump.contDiff.contDiffAt.mul ((contDiffAt_id.add contDiffAt_const).log
      (add_pos_of_nonneg_of_pos hs (sq_pos_of_pos hr_pos)).ne')
  have hzero_out : ∀ p : AmbientSpace, p ∉ closedBall (0 : AmbientSpace) (3 / 4) →
      ψ (‖p‖ ^ 2) = 0 := fun p hp ↦ by
    rw [mem_closedBall, dist_zero_right, not_le] at hp
    have hsq : skodaBump.rOut ≤ dist (‖p‖ ^ 2) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le
        ((sq_le_sq₀ (by norm_num) (norm_nonneg p)).mpr hp.le)
    simp [ψ, skodaBump.zero_of_le_dist hsq]
  { toFun := fun p ↦ ψ (‖p‖ ^ 2)
    contDiff' := contDiff_iff_contDiffAt.mpr fun p ↦
      (hψ (‖p‖ ^ 2) (sq_nonneg _)).comp p (contDiff_norm_sq ℝ).contDiffAt
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : AmbientSpace) (3 / 4)) fun p hp ↦
        by_contra fun hnot ↦ mem_support.mp hp (hzero_out p hnot)
    tsupport_subset' := by
      rw [coe_bidiscOpens]; exact (closure_minimal
        (fun p hp ↦ by_contra fun hnot ↦ mem_support.mp hp (hzero_out p hnot))
        isClosed_closedBall).trans (closedBall_subset_unitBidisc (R := 3 / 4) (by norm_num)) }

private lemma re_leviForm_skodaTestFun_ball {r : ℝ} (hr_pos : 0 < r)
    {p : AmbientSpace} (hp : ‖p‖ ≤ 1 / 2) (v : AmbientSpace) :
    r ^ 2 / (‖p‖ ^ 2 + r ^ 2) ^ 2 * ‖v‖ ^ 2 ≤
      (TauCeti.leviForm (skodaTestFun r hr_pos) p v v).re := by
  have h_eq : (fun s : ℝ ↦ skodaBump s * Real.log (s + r ^ 2)) =ᶠ[𝓝 (‖p‖ ^ 2)]
      fun s ↦ Real.log (s + r ^ 2) := by
    have ht_lt : ‖p‖ ^ 2 < 5 / 16 :=
      ((sq_le_sq₀ (norm_nonneg p) (by norm_num)).mpr hp).trans_lt (by norm_num)
    filter_upwards [Ioo_mem_nhds (by linarith [sq_nonneg ‖p‖] : -(5 / 16 : ℝ) < ‖p‖ ^ 2) ht_lt]
      with s hs
    have hmem : s ∈ closedBall (0 : ℝ) skodaBump.rIn := by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hs.1.le, hs.2.le⟩
    simp [skodaBump.one_of_mem_closedBall hmem]
  have h_eq_p : (skodaTestFun r hr_pos : AmbientSpace → ℝ) =ᶠ[𝓝 p]
      fun q ↦ Real.log (‖q‖ ^ 2 + r ^ 2) :=
    (continuous_norm.pow 2).continuousAt.eventually h_eq
  rw [TauCeti.leviForm_congr_of_eventuallyEq h_eq_p]
  have hp_den : 0 < ‖p‖ ^ 2 + r ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hr_pos)
  rw [re_leviForm_comp_norm_sq (ψ := fun s ↦ Real.log (s + r ^ 2))
    ((contDiffAt_id.add contDiffAt_const).log hp_den.ne') v]
  obtain ⟨hd1, hd2⟩ := deriv_log_add_const (c := r ^ 2) (t := ‖p‖ ^ 2) hp_den
  rw [hd1, hd2]
  have hcs : ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg p) (norm_nonneg v))).mpr
      (@norm_inner_le_norm ℂ AmbientSpace _ _ _ p v)
  calc r ^ 2 / (‖p‖ ^ 2 + r ^ 2) ^ 2 * ‖v‖ ^ 2
      = (‖p‖ ^ 2 + r ^ 2)⁻¹ * ‖v‖ ^ 2 - ((‖p‖ ^ 2 + r ^ 2) ^ 2)⁻¹ * (‖p‖ ^ 2 * ‖v‖ ^ 2) := by
          field_simp [hp_den.ne']; ring
    _ ≤ (‖p‖ ^ 2 + r ^ 2)⁻¹ * ‖v‖ ^ 2 +
        -((‖p‖ ^ 2 + r ^ 2) ^ 2)⁻¹ * ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 := by
          nlinarith [show 0 ≤ ((‖p‖ ^ 2 + r ^ 2) ^ 2)⁻¹ by positivity]

private lemma exists_skodaTestFun_collar_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {r : ℝ} (hr_pos : 0 < r), r ≤ 1 / 4 →
      ∀ {p : AmbientSpace}, 1 / 2 < ‖p‖ → ‖p‖ ≤ 3 / 4 → ∀ v : AmbientSpace,
        -M₀ * ‖v‖ ^ 2 ≤ (TauCeti.leviForm (skodaTestFun r hr_pos) p v v).re := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) skodaBump := skodaBump.contDiff
  let K : Set (ℝ × ℝ) := Icc 0 (1 / 4) ×ˢ Icc (1 / 4) (9 / 16)
  have hK_ne : ∀ q ∈ K, q.2 + q.1 ^ 2 ≠ 0 := fun q hq ↦ by linarith [hq.2.1, sq_nonneg q.1]
  have hsum : Continuous (fun q : ℝ × ℝ ↦ q.2 + q.1 ^ 2) :=
    continuous_snd.add (continuous_fst.pow 2)
  have hlog : ContinuousOn (fun q : ℝ × ℝ ↦ Real.log (q.2 + q.1 ^ 2)) K :=
    hsum.continuousOn.log hK_ne
  have hinv1 : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 + q.1 ^ 2)⁻¹) K :=
    hsum.continuousOn.inv₀ hK_ne
  have hinv2 : ContinuousOn (fun q : ℝ × ℝ ↦ -((q.2 + q.1 ^ 2) ^ 2)⁻¹) K :=
    ((hsum.pow 2).continuousOn.inv₀ fun q hq ↦ pow_ne_zero 2 (hK_ne q hq)).neg
  have hb0 : Continuous (fun q : ℝ × ℝ ↦ skodaBump q.2) := hb.continuous.comp continuous_snd
  have hb1 : Continuous (fun q : ℝ × ℝ ↦ deriv (skodaBump : ℝ → ℝ) q.2) :=
    (hb.continuous_deriv (by norm_num)).comp continuous_snd
  have hb2 : Continuous (fun q : ℝ × ℝ ↦ iteratedDeriv 2 (skodaBump : ℝ → ℝ) q.2) :=
    (hb.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_snd
  let F₁ : ℝ × ℝ → ℝ := fun q ↦
    deriv (skodaBump : ℝ → ℝ) q.2 * Real.log (q.2 + q.1 ^ 2) + skodaBump q.2 * (q.2 + q.1 ^ 2)⁻¹
  let F₂ : ℝ × ℝ → ℝ := fun q ↦
    iteratedDeriv 2 (skodaBump : ℝ → ℝ) q.2 * Real.log (q.2 + q.1 ^ 2) +
      2 * deriv (skodaBump : ℝ → ℝ) q.2 * (q.2 + q.1 ^ 2)⁻¹ +
      skodaBump q.2 * -((q.2 + q.1 ^ 2) ^ 2)⁻¹
  have hG_cont : ContinuousOn (fun q ↦ |F₁ q| + |F₂ q|) K :=
    ((hb1.continuousOn.mul hlog).add (hb0.continuousOn.mul hinv1)).abs.add
      (((hb2.continuousOn.mul hlog).add ((continuous_const.mul hb1).continuousOn.mul hinv1)).add
        (hb0.continuousOn.mul hinv2)).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
  refine ⟨max C 0, le_max_right C 0, fun {r} hr_pos hr_le {p} hp hp_out v ↦ ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ skodaBump s * Real.log (s + r ^ 2)
  set t : ℝ := ‖p‖ ^ 2
  have hrt_K : (r, t) ∈ K := ⟨⟨hr_pos.le, hr_le⟩, ⟨by nlinarith [hp], by nlinarith [hp_out]⟩⟩
  have htr_pos : 0 < t + r ^ 2 := by linarith [hrt_K.2.1, sq_nonneg r]
  have hg_c2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.log (s + r ^ 2)) t :=
    (contDiffAt_id.add contDiffAt_const).log htr_pos.ne'
  change -(max C 0) * ‖v‖ ^ 2 ≤ (TauCeti.leviForm (fun q ↦ ψ (‖q‖ ^ 2)) p v v).re
  rw [re_leviForm_comp_norm_sq ((hb.contDiffAt.of_le (by norm_num)).mul hg_c2) v]
  obtain ⟨hgd1, hgd2⟩ := deriv_log_add_const (c := r ^ 2) (t := t) htr_pos
  have hd_ψ : deriv ψ t = F₁ (r, t) := by
    have hb_d := (hb.contDiffAt (x := t)).differentiableAt (by norm_num) |>.hasDerivAt
    have hg_d : HasDerivAt (fun s : ℝ ↦ Real.log (s + r ^ 2)) (t + r ^ 2)⁻¹ t := by
      simpa [hgd1] using (hg_c2.differentiableAt (by norm_num)).hasDerivAt
    exact (hb_d.mul hg_d).deriv
  have hd2_ψ : iteratedDeriv 2 ψ t = F₂ (r, t) := by
    have h2 := iteratedDeriv_mul (f := (skodaBump : ℝ → ℝ))
      (g := fun s : ℝ ↦ Real.log (s + r ^ 2)) (n := 2) (x := t)
      (hb.contDiffAt.of_le (by norm_num)) hg_c2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, Nat.reduceSub, iteratedDeriv_zero,
      iteratedDeriv_one, hgd1, hgd2, Nat.cast_one, Nat.cast_ofNat, one_mul] at h2
    have hmul_eq : ((skodaBump : ℝ → ℝ) * fun s : ℝ ↦ Real.log (s + r ^ 2)) = ψ := rfl
    rw [hmul_eq] at h2; dsimp [F₂]; linarith
  have hcs : ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 ≤ t * ‖v‖ ^ 2 := by
          simpa [t, mul_pow] using (sq_le_sq₀ (norm_nonneg _)
            (mul_nonneg (norm_nonneg p) (norm_nonneg v))).mpr
            (@norm_inner_le_norm ℂ AmbientSpace _ _ _ p v)
      _ ≤ 1 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hrt_K.2.2]) (sq_nonneg _)
      _ = ‖v‖ ^ 2 := one_mul _
  have hGC : |F₁ (r, t)| + |F₂ (r, t)| ≤ max C 0 := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs] using (hC (r, t) hrt_K).trans (le_max_left C 0)
  have h_abs : |deriv ψ t * ‖v‖ ^ 2 + iteratedDeriv 2 ψ t * ‖@inner ℂ AmbientSpace _ p v‖ ^ 2| ≤
      max C 0 * ‖v‖ ^ 2 := by
    rw [hd_ψ, hd2_ψ]
    calc |F₁ (r, t) * ‖v‖ ^ 2 + F₂ (r, t) * ‖@inner ℂ AmbientSpace _ p v‖ ^ 2|
        ≤ |F₁ (r, t)| * ‖v‖ ^ 2 + |F₂ (r, t)| * ‖@inner ℂ AmbientSpace _ p v‖ ^ 2 :=
          (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)])
            (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖@inner ℂ AmbientSpace _ p v‖)]))
      _ ≤ (|F₁ (r, t)| + |F₂ (r, t)|) * ‖v‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hcs (abs_nonneg (F₂ (r, t)))]
      _ ≤ max C 0 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hGC (sq_nonneg _)
  linarith [(abs_le.mp h_abs).1]

/-- **Lelong–Jensen / Skoda finiteness**: every positive `dd^c`-closed `(1,1)`-current `S` on the
unit bidisc `𝔻²` has finite Lelong number at the origin (`lelongNumberAtZero S < ⊤`). -/
theorem lelongNumberAtZero_lt_top_of_isDdcClosed
    {S : Distribution.CurrentDim (bidiscOpens 1) 2} (hS : IsPositiveCurrent11 S)
    (hddc : IsDdcClosed S) : lelongNumberAtZero S < ⊤ := by
  obtain ⟨M₀, hM₀_nonneg, h_collar⟩ := exists_skodaTestFun_collar_bound
  have hcb_sub : closedBall (0 : AmbientSpace) (3 / 4) ⊆ (bidiscOpens 1 : Set AmbientSpace) := by
    rw [coe_bidiscOpens]; exact closedBall_subset_unitBidisc (by norm_num)
  obtain ⟨χ_c, hχ_c_one, hχ_c_Icc⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := bidiscOpens 1) (isCompact_closedBall (0 : AmbientSpace) (3 / 4)) hcb_sub
  let C_collar : ℝ := ∫ p, χ_c p ∂(kahlerMeasure S)
  set μ₀ := (kahlerMeasure S).restrict (closedBall (0 : AmbientSpace) (3 / 4))
  have : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact kahlerMeasure_compact_lt_top S (isCompact_closedBall _ _) hcb_sub⟩
  have h_mass_bound : ∀ r : ℝ, r ∈ Ioc (0 : ℝ) (1 / 4) →
      kahlerMass S (bidisc r) ≤ ENNReal.ofReal (9 * r ^ 2 * M₀ * C_collar) := by
    intro r ⟨hr_pos, hr_le⟩; let φ_r : 𝓓(bidiscOpens 1, ℝ) := skodaTestFun r hr_pos
    have h_levi_collar : ∀ p : AmbientSpace, 1 / 2 < ‖p‖ → ∀ v : AmbientSpace,
        -M₀ * χ_c p * ‖v‖ ^ 2 ≤ (TauCeti.leviForm φ_r p v v).re := fun p hp v ↦ by
      by_cases hp_out : 3 / 4 < ‖p‖
      · have h0 : (φ_r : AmbientSpace → ℝ) =ᶠ[𝓝 p] 0 := by
          filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hp_out] with q hq
          have hsq : skodaBump.rOut ≤ dist (‖q‖ ^ 2) 0 := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
            exact (by norm_num : (9 / 16 : ℝ) = (3 / 4) ^ 2).trans_le
              ((sq_le_sq₀ (by norm_num) (norm_nonneg q)).mpr hq.le)
          change skodaBump (‖q‖ ^ 2) * Real.log (‖q‖ ^ 2 + r ^ 2) = 0
          simp [skodaBump.zero_of_le_dist hsq]
        rw [TauCeti.leviForm_congr_of_eventuallyEq h0, show (TauCeti.leviForm
          (0 : AmbientSpace → ℝ) p v v).re = 0 by simp [TauCeti.re_leviForm_apply]]
        linarith [mul_nonneg (mul_nonneg hM₀_nonneg (hχ_c_Icc p).1) (sq_nonneg ‖v‖)]
      · push Not at hp_out
        rw [hχ_c_one.self_of_nhdsSet p (by simpa [mem_closedBall, dist_zero_right] using hp_out),
          mul_one]
        exact h_collar hr_pos hr_le hp hp_out v
    have hbr_sub : bidisc r ⊆ closedBall (0 : AmbientSpace) (3 / 4) := fun p hp ↦ by
      rw [mem_closedBall, dist_zero_right]
      linarith [norm_le_norm_zCoord_add_norm_wCoord p, hp.1, hp.2, hr_le]
    rw [kahlerMass_def, ← inter_eq_left.mpr hbr_sub,
      ← Measure.restrict_apply (isOpen_bidisc r).measurableSet,
      (innerRegularWRT_isCompact_isOpen μ₀).measure_eq_iSup (isOpen_bidisc r)]
    refine iSup₂_le fun K hKsub ↦ iSup_le fun hK ↦ (Measure.restrict_apply_le _ K).trans ?_
    obtain ⟨χ_r, hχ_r_Icc, hχ_r_one, hχ_r_supp⟩ := TestFunction.exists_cutoff_tsupport_subset
      (n := (⊤ : ℕ∞)) (Ω := bidiscOpens 1) hK (isOpen_bidisc r) hKsub
      (by rw [coe_bidiscOpens]; exact bidisc_mono (hr_le.trans (by norm_num)))
    let c_r : ℝ := 1 / (9 * r ^ 2)
    let ω : 𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
      ddcTestFormCLM (bidiscOpens 1) (ofRealTestFun _ φ_r) +
        (M₀ : ℂ) • smulConstCovectorCLM (bidiscOpens 1) kahlerForm (ofRealTestFun _ χ_c) -
        (c_r : ℂ) • smulConstCovectorCLM (bidiscOpens 1) kahlerForm (ofRealTestFun _ χ_r)
    have hω_pos : (S ω).im = 0 ∧ 0 ≤ (S ω).re := by
      refine hS.apply_nonneg_of_pointwise_pos11
        (fun p ↦ by
          simp [ω, (covectorCoeff_hol_antihol_ddcTestFormCLM_ofReal φ_r p).1, kahlerForm_def])
        (fun p ↦ by
          simp [ω, (covectorCoeff_hol_antihol_ddcTestFormCLM_ofReal φ_r p).2, kahlerForm_def])
        fun p u ↦ ?_
      have heval : ω p ![u, Complex.I • u] =
          ((2 * ((TauCeti.leviForm φ_r p u u).re + M₀ * χ_c p * ‖u‖ ^ 2 -
            c_r * χ_r p * ‖u‖ ^ 2) : ℝ) : ℂ) := by
        simp only [ω, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_smul, Pi.smul_apply, smulConstCovectorCLM_apply, ofRealTestFun_apply,
          ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, ddcTestFormCLM_ofReal_apply_complexLine,
          kahlerForm_apply_complexLine, smul_eq_mul]; push_cast; ring
      rw [heval]; refine ⟨Complex.ofReal_im _, ?_⟩; rw [Complex.ofReal_re]
      have hMc : 0 ≤ M₀ * χ_c p * ‖u‖ ^ 2 :=
        mul_nonneg (mul_nonneg hM₀_nonneg (hχ_c_Icc p).1) (sq_nonneg ‖u‖)
      by_cases hp_ball : ‖p‖ ≤ 1 / 2
      · have hlb := re_leviForm_skodaTestFun_ball hr_pos hp_ball u
        by_cases hp_br : p ∈ bidisc r
        · have hp_sq : ‖p‖ ^ 2 + r ^ 2 ≤ 3 * r ^ 2 := by
            rw [norm_sq_ambientSpace]
            linarith [(sq_le_sq₀ (norm_nonneg _) hr_pos.le).mpr hp_br.1.le,
              (sq_le_sq₀ (norm_nonneg _) hr_pos.le).mpr hp_br.2.le]
          have hc_le : c_r * χ_r p * ‖u‖ ^ 2 ≤ r ^ 2 / (‖p‖ ^ 2 + r ^ 2) ^ 2 * ‖u‖ ^ 2 := by
            have h1 : c_r * χ_r p ≤ c_r := mul_le_of_le_one_right (by positivity) (hχ_r_Icc p).2
            have h2 : c_r ≤ r ^ 2 / (‖p‖ ^ 2 + r ^ 2) ^ 2 := by
              dsimp [c_r]; exact (by field_simp [hr_pos.ne']; ring :
                1 / (9 * r ^ 2) = r ^ 2 / (3 * r ^ 2) ^ 2).trans_le
                (div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
                  ((sq_le_sq₀ (by positivity) (by positivity)).mpr hp_sq))
            exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg ‖u‖)
          linarith
        · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp_br (hχ_r_supp h))]
          simp only [mul_zero, zero_mul, sub_zero]
          linarith [show 0 ≤ r ^ 2 / (‖p‖ ^ 2 + r ^ 2) ^ 2 * ‖u‖ ^ 2 by positivity]
      · push Not at hp_ball
        have hp_not_br : p ∉ bidisc r := fun hp_br ↦ by
          have hsq : ‖p‖ ^ 2 ≤ 2 * r ^ 2 := by
            rw [norm_sq_ambientSpace]
            linarith [(sq_le_sq₀ (norm_nonneg _) hr_pos.le).mpr hp_br.1.le,
              (sq_le_sq₀ (norm_nonneg _) hr_pos.le).mpr hp_br.2.le]
          nlinarith [hr_le, hr_pos]
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp_not_br (hχ_r_supp h))]
        simp only [mul_zero, zero_mul, sub_zero]; linarith [h_levi_collar p hp_ball u]
    have hS_eval : (S ω).re = M₀ * C_collar - c_r * ∫ p, χ_r p ∂(kahlerMeasure S) := by
      have hddc0 : S (ddcTestFormCLM (bidiscOpens 1) (ofRealTestFun _ φ_r)) = 0 := by
        rw [← ddcCurrent_apply, isDdcClosed_iff.mp hddc, zero_apply]
      simp only [ω, map_sub, map_add, map_smul, hddc0, zero_add, Complex.sub_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← integral_kahlerMeasure_ofReal hS χ_c, ← integral_kahlerMeasure_ofReal hS χ_r]; rfl
    have hint_le : ∫ p, χ_r p ∂(kahlerMeasure S) ≤ 9 * r ^ 2 * M₀ * C_collar := by
      have hle := hω_pos.2; rw [hS_eval] at hle; dsimp [c_r] at hle
      have hpos_9r : 0 < 9 * r ^ 2 := by positivity
      calc ∫ p, χ_r p ∂(kahlerMeasure S)
          = (9 * r ^ 2) * ((1 / (9 * r ^ 2)) * ∫ p, χ_r p ∂(kahlerMeasure S)) := by
              field_simp [hpos_9r.ne']
        _ ≤ (9 * r ^ 2) * (M₀ * C_collar) := mul_le_mul_of_nonneg_left (by linarith) hpos_9r.le
        _ = 9 * r ^ 2 * M₀ * C_collar := by ring
    exact (measure_compact_le_ofReal_integral_cutoff
      (fun K' hK' hK'Ω ↦ kahlerMeasure_compact_lt_top S hK' hK'Ω) hK
      (fun p ↦ (hχ_r_Icc p).1) hχ_r_one).trans (ENNReal.ofReal_le_ofReal hint_le)
  refine lt_of_le_of_lt (b := ENNReal.ofReal (9 * M₀ * C_collar / Real.pi))
    (limsup_le_of_le (by isBoundedDefault) ?_) ENNReal.ofReal_lt_top
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with r hr_lt hr_pos
  rw [mem_Ioi] at hr_pos; rw [mem_Iio] at hr_lt
  calc ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * kahlerMass S (bidisc r)
      ≤ ENNReal.ofReal ((Real.pi * r ^ 2)⁻¹) * ENNReal.ofReal (9 * r ^ 2 * M₀ * C_collar) := by
        gcongr; exact h_mass_bound r ⟨hr_pos, hr_lt.le⟩
    _ = ENNReal.ofReal (9 * M₀ * C_collar / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        field_simp [Real.pi_ne_zero, hr_pos.ne']

/-- Finiteness of the Lelong number at `0` for any positive `(1,1)`-current of finite mass on
`𝔻² \ {0}` whose trivial extension across `0` is `dd^c`-closed. -/
theorem lelongNumberAtZero_lt_top_of_trivialExtension
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} (hpos : IsPositiveCurrent11 T)
    (hfin : HasFiniteMass T) (hddc : IsDdcClosed (trivialExtension T)) :
    lelongNumberAtZero T < ⊤ := by
  have heq : lelongNumberAtZero T = lelongNumberAtZero (trivialExtension T) := by
    simp only [lelongNumberAtZero_def, kahlerMass_trivialExtension hpos hfin]
  rw [heq]
  exact lelongNumberAtZero_lt_top_of_isDdcClosed (isPositiveCurrent11_trivialExtension T) hddc

/-! ### 3. Smooth `d`-Closed Counterexample to Bidisc Monotonicity -/

private def ceBump : ContDiffBump (0 : ℂ) := ⟨1 / 200, 1 / 100, by norm_num, by norm_num⟩
private def ceCurve (ζ z : ℂ) : AmbientSpace := mkVec2 z (ζ + 2 * z ^ 2)
private def ceTangent (z : ℂ) : AmbientSpace := mkVec2 1 (4 * z)

private lemma fderiv_ceCurve_apply (ζ z u : ℂ) :
    fderiv ℝ (ceCurve ζ) z u = u • ceTangent z := by
  have hd : HasDerivAt (ceCurve ζ) (ceTangent z) z := HasDerivAt.mkVec2 (hasDerivAt_id z)
    (by convert ((hasDerivAt_pow 2 z).const_mul (2 : ℂ)).const_add ζ using 1; simp; ring)
  rw [hd.hasFDerivAt.restrictScalars ℝ |>.fderiv]; simp [ceTangent]

private lemma integral_ceCurve_extDeriv_eq_zero (ζ : ℂ)
    (η : 𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 1]→L[ℝ] ℂ)) :
    ∫ z : ℂ, (TestFunction.extDerivCLMℂ η (ceCurve ζ z))
      ![ceTangent z, Complex.I • ceTangent z] = 0 := by
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (ceCurve ζ) :=
    (prodCLE.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (contDiff_id.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))))
  let U : Opens ℂ := ⟨ceCurve ζ ⁻¹' (bidiscOpens 1 : Set AmbientSpace),
    (bidiscOpens 1).isOpen.preimage hγ.continuous⟩
  have hprop : ∀ K : Set AmbientSpace, IsCompact K → K ⊆ (bidiscOpens 1 : Set AmbientSpace) →
      IsCompact ((U : Set ℂ) ∩ ceCurve ζ ⁻¹' K) := fun K hK hK1 ↦ by
    change IsCompact (ceCurve ζ ⁻¹' (bidiscOpens 1 : Set AmbientSpace) ∩ ceCurve ζ ⁻¹' K)
    rw [inter_eq_right.mpr (preimage_mono hK1)]
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hK.isClosed.preimage hγ.continuous) fun z hz ↦ ?_
    have hz1 := hK1 hz; rw [coe_bidiscOpens] at hz1
    rw [mem_closedBall, dist_zero_right]; exact hz1.1.le
  let pb1 := TestFunction.pullbackCLM (k := 1) (F := ℂ) (ceCurve ζ) hγ.contDiffOn hprop η
  let α : 𝓓((⊤ : Opens ℂ), ℂ [⋀^Fin 1]→L[ℝ] ℂ) := TestFunction.monoCLM ℝ pb1
  have hstokes :=
    Distribution.integral_extDerivCLMℂ_top_eq_zero Complex.orthonormalBasisOneI.toBasis α
  rw [OrthonormalBasis.addHaar_eq_volume Complex.orthonormalBasisOneI,
    show (Complex.orthonormalBasisOneI.toBasis : Fin 2 → ℂ) = ![1, Complex.I] by
      rw [← Complex.coe_orthonormalBasisOneI]; rfl] at hstokes
  refine Eq.trans ?_ hstokes; congr 1; ext z
  have hd_eq : (TestFunction.extDerivCLMℂ α : 𝓓((⊤ : Opens ℂ), ℂ [⋀^Fin 2]→L[ℝ] ℂ)) =
      TestFunction.monoCLM ℝ (TestFunction.pullbackCLM (k := 2) (F := ℂ) (ceCurve ζ)
        hγ.contDiffOn hprop (TestFunction.extDerivCLMℂ η)) := by
    rw [TestFunction.extDerivCLMℂ_def, TestFunction.extDerivCLMℂ_def]
    exact (TestFunction.extDerivCLM_monoCLM pb1).trans
      (congrArg (TestFunction.monoCLM ℝ) (TestFunction.extDerivCLM_pullbackCLM η))
  have hmono_eval := congrFun (TestFunction.monoCLM_apply (𝕜 := ℝ) (n₂ := ⊤) (Ω₂ := ⊤)
    (TestFunction.pullbackCLM (k := 2) (F := ℂ) (ceCurve ζ) hγ.contDiffOn hprop
      (TestFunction.extDerivCLMℂ η))) z
  simp only [le_refl, le_top, and_self, ↓reduceIte] at hmono_eval
  rw [congrArg (fun f : 𝓓((⊤ : Opens ℂ), ℂ [⋀^Fin 2]→L[ℝ] ℂ) ↦ f z ![1, Complex.I]) hd_eq,
    hmono_eval]
  by_cases hz : z ∈ U
  · rw [TestFunction.pullbackCLM_apply_of_mem _ hz,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i
    · simpa using (fderiv_ceCurve_apply ζ z 1).symm
    · simpa using (fderiv_ceCurve_apply ζ z Complex.I).symm
  · rw [TestFunction.pullbackCLM_apply_of_notMem _ hz]
    simp [image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz ((TestFunction.extDerivCLMℂ η).tsupport_subset h))]

private def ceShearHomeo : (ℂ × ℂ) ≃ₜ AmbientSpace where
  toFun q := ceCurve q.1 q.2
  invFun p := (wCoord p - 2 * zCoord p ^ 2, zCoord p)
  left_inv := fun ⟨_, _⟩ ↦ by simp [ceCurve]
  right_inv _ := by simp [ceCurve]
  continuous_toFun := prodCLE.continuous.comp
    (continuous_snd.prodMk (continuous_fst.add (continuous_const.mul (continuous_snd.pow 2))))
  continuous_invFun := (continuous_wCoord.sub
    (continuous_const.mul (continuous_zCoord.pow 2))).prodMk continuous_zCoord

private lemma lintegral_closedBall_two_add_32_norm_sq {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in closedBall (0 : ℂ) R, ENNReal.ofReal (2 * (1 + 16 * ‖z‖ ^ 2)) =
      ENNReal.ofReal ((2 * R ^ 2 + 16 * R ^ 4) * Real.pi) := by
  have hc : Continuous (fun z : ℂ ↦ (2 * (1 + 16 * ‖z‖ ^ 2) : ℝ)) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R))
    (.of_forall fun _ ↦ by positivity)]
  congr 1
  rw [show closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} by
      ext z; simp [mem_closedBall, dist_zero_right],
    TauCeti.integral_annulus_eq_integral_circleMap (z₀ := 0) le_rfl hR hc.continuousOn]
  have h_inner : ∀ s : ℝ, s • (∫ θ in -Real.pi..Real.pi,
      (2 * (1 + 16 * ‖circleMap 0 s θ‖ ^ 2) : ℝ)) = 4 * Real.pi * s + 64 * Real.pi * s ^ 3 :=
    fun s ↦ by
      simp_rw [norm_circleMap_zero, sq_abs, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [h_inner]; let F : ℝ → ℝ := fun s ↦ (2 * s ^ 2 + 16 * s ^ 4) * Real.pi
  have hF : ∀ s ∈ uIcc 0 R, HasDerivAt F (4 * Real.pi * s + 64 * Real.pi * s ^ 3) s :=
    fun s _ ↦ by
      convert (((hasDerivAt_pow 2 s).const_mul 2).add
        ((hasDerivAt_pow 4 s).const_mul 16)).mul_const Real.pi using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ 4 * Real.pi * s + 64 * Real.pi * s ^ 3)
      volume 0 R := ((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; dsimp [F]; ring

private lemma covector_apply_ceTangent_eq_sum (A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) (z : ℂ) :
    A ![ceTangent z, Complex.I • ceTangent z] = ∑ k : Fin 4,
      ((2 * ‖pos11BasisLinForm k (ceTangent z)‖ ^ 2 : ℝ) : ℂ) * covectorCoeffPos k A := by
  conv_lhs => rw [covector2_eq_basis_sum A]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, hol20Covector_apply_complexLine,
    antihol02Covector_apply_complexLine, pos11Covector_apply_complexLine, smul_eq_mul,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Bidisc monotonicity counterexample**: there exists a smooth `d`-closed (hence `dd^c`-closed)
positive `(1,1)`-current `S` of finite mass on the unit bidisc `𝔻²` for which the normalized
bidisc mass `(π r²)⁻¹ ‖S‖_{r 𝔻²}` is strictly larger at `r = 1 / 2` than at `r = 1`. -/
theorem unrepaired_skoda_bidisc_monotonicity_false :
    ∃ S : Distribution.CurrentDim (bidiscOpens 1) 2,
      IsPositiveCurrent11 S ∧ Distribution.IsClosedCurrentDim S ∧ IsDdcClosed S ∧
      HasFiniteMass S ∧
      ENNReal.ofReal ((Real.pi * (1 : ℝ) ^ 2)⁻¹) * kahlerMass S (bidisc 1) <
        ENNReal.ofReal ((Real.pi * (1 / 2 : ℝ) ^ 2)⁻¹) * kahlerMass S (bidisc (1 / 2)) := by
  let ν : Measure ℂ := (volume : Measure ℂ).withDensity (fun ζ ↦ ENNReal.ofReal (ceBump ζ))
  have hν_supp : ∀ ζ : ℂ, 1 / 100 < ‖ζ‖ → ceBump ζ = 0 := fun ζ hζ ↦
    ceBump.zero_of_le_dist (by rw [dist_zero_right]; exact hζ.le)
  have hν_univ_lt : ν univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ζ : ℂ, ENNReal.ofReal (ceBump ζ)
        ≤ ∫⁻ _ in closedBall (0 : ℂ) 1, 1 := by
          rw [← lintegral_indicator measurableSet_closedBall]; refine lintegral_mono fun ζ ↦ ?_
          by_cases hζ : ζ ∈ closedBall (0 : ℂ) 1
          · simpa [hζ] using ENNReal.ofReal_le_one.mpr ceBump.le_one
          · have hgt : 1 < ‖ζ‖ := by simpa [mem_closedBall, dist_zero_right] using hζ
            simp [hζ, hν_supp ζ (by linarith)]
      _ < ⊤ := by simp [measure_closedBall_lt_top]
  have : IsFiniteMeasure ν := ⟨hν_univ_lt⟩
  have hν0 : ν univ ≠ 0 := ne_of_gt <|
    calc 0 < (volume : Measure ℂ) (ball 0 (1 / 200)) :=
          Metric.measure_ball_pos volume (0 : ℂ) (by norm_num)
      _ = ∫⁻ ζ in ball (0 : ℂ) (1 / 200), ENNReal.ofReal (ceBump ζ) := by
          rw [setLIntegral_congr_fun (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_ball fun ζ hζ ↦ by
            simp [ceBump.one_of_mem_closedBall (ball_subset_closedBall hζ)],
            lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ν univ := by
          rw [withDensity_apply _ MeasurableSet.univ]; exact lintegral_mono_set (subset_univ _)
  have hν_ae_le : ∀ᵐ ζ ∂ν, ‖ζ‖ ≤ 1 / 100 := by
    rw [ae_iff, show {ζ : ℂ | ¬ ‖ζ‖ ≤ 1 / 100} = {ζ : ℂ | 1 / 100 < ‖ζ‖} by ext; simp]
    have hopen : MeasurableSet {ζ : ℂ | 1 / 100 < ‖ζ‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [withDensity_apply _ hopen]; exact (lintegral_eq_zero_iff
      (ceBump.contDiff (n := (⊤ : ℕ∞))).continuous.measurable.ennreal_ofReal).mpr
      (ae_restrict_of_forall_mem hopen fun ζ hζ ↦ by simp [hν_supp ζ hζ])
  let e_sh := ceShearHomeo.toMeasurableEquiv
  let μ_sh : Measure AmbientSpace := (ν.prod (volume : Measure ℂ)).map e_sh
  let μ_u : Measure AmbientSpace := μ_sh.restrict unitBidisc
  have hμ_u_lt : μ_sh unitBidisc < ⊤ := by
    rw [MeasurableEquiv.map_apply]
    refine lt_of_le_of_lt (measure_mono (t := univ ×ˢ ball (0 : ℂ) 1) fun ⟨ζ, z⟩ h ↦
      ⟨trivial, by rw [mem_ball, dist_zero_right]; exact h.1⟩) ?_
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hν_univ_lt measure_ball_lt_top
  have : IsFiniteMeasure μ_u := ⟨by rw [Measure.restrict_apply_univ]; exact hμ_u_lt⟩
  let f_ce (k : Fin 4) (p : AmbientSpace) : ℂ :=
    ((2 * ‖pos11BasisLinForm k (ceTangent (zCoord p))‖ ^ 2 : ℝ) : ℂ)
  have hf_cont : ∀ k : Fin 4, Continuous (f_ce k) := fun k ↦
    Complex.continuous_ofReal.comp (continuous_const.mul
      (((pos11BasisLinForm k).continuous.comp (prodCLE.continuous.comp
        (continuous_const.prodMk (continuous_const.mul continuous_zCoord)))).norm.pow 2))
  let S : Distribution.CurrentDim (bidiscOpens 1) 2 :=
    ∑ k : Fin 4, (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) μ_u
      (f_ce k)).comp (TestFunction.postcompCLMℂ (covectorCoeffPos k))
  have hS_apply : ∀ ω : 𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ),
      S ω = ∫ p, ω p ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)] ∂μ_u := fun ω ↦ by
    have hterm : ∀ k : Fin 4,
        ((TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) μ_u (f_ce k)).comp
          (TestFunction.postcompCLMℂ (covectorCoeffPos k))) ω =
          ∫ p, f_ce k p * covectorCoeffPos k (ω p) ∂μ_u := fun k ↦ by
      rw [ContinuousLinearMap.comp_apply, TestFunction.integralAgainstBilinCLM_eq_integral
        ((hf_cont k).locallyIntegrable.locallyIntegrableOn _)]
      congr 1; ext p; simp [TestFunction.postcompCLMℂ_apply, mul_comm]
    change (∑ k : Fin 4, (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
      μ_u (f_ce k)).comp (TestFunction.postcompCLMℂ (covectorCoeffPos k))) ω = _
    rw [sum_apply]; simp_rw [hterm]
    have hint_k : ∀ k : Fin 4, Integrable (fun p ↦ f_ce k p * covectorCoeffPos k (ω p)) μ_u :=
      fun k ↦ ((hf_cont k).mul ((covectorCoeffPos k).continuous.comp
        ω.continuous)).integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact ω.hasCompactSupport.isCompact fun p hp ↦
          subset_tsupport _ (mem_support.mpr fun h0 ↦
            mem_support.mp hp (by simp [h0]))).mul_left)
    have hi01 : Integrable (fun p ↦ f_ce 0 p * covectorCoeffPos 0 (ω p) +
        f_ce 1 p * covectorCoeffPos 1 (ω p)) μ_u := (hint_k 0).add (hint_k 1)
    have hi012 : Integrable (fun p ↦ (f_ce 0 p * covectorCoeffPos 0 (ω p) +
        f_ce 1 p * covectorCoeffPos 1 (ω p)) + f_ce 2 p * covectorCoeffPos 2 (ω p)) μ_u :=
      hi01.add (hint_k 2)
    have hsum_eq : (fun p ↦ (ω p) ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)]) =
        fun p ↦ ((f_ce 0 p * covectorCoeffPos 0 (ω p) + f_ce 1 p * covectorCoeffPos 1 (ω p)) +
          f_ce 2 p * covectorCoeffPos 2 (ω p)) + f_ce 3 p * covectorCoeffPos 3 (ω p) :=
      funext fun p ↦ by rw [covector_apply_ceTangent_eq_sum (ω p) (zCoord p), Fin.sum_univ_four]
    rw [hsum_eq, integral_add hi012 (hint_k 3), integral_add hi01 (hint_k 2),
      integral_add (hint_k 0) (hint_k 1), Fin.sum_univ_four]
  have hS_iter : ∀ ω : 𝓓(bidiscOpens 1, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ),
      S ω = ∫ ζ : ℂ, (∫ z : ℂ, ω (ceCurve ζ z) ![ceTangent z, Complex.I • ceTangent z]) ∂ν :=
    fun ω ↦ by
      rw [hS_apply ω, ← integral_indicator isOpen_unitBidisc.measurableSet, show Set.indicator
        unitBidisc (fun p ↦ ω p ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)]) =
        fun p ↦ ω p ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)] by
          ext p; by_cases hp : p ∈ unitBidisc
          · simp [hp]
          · simp [hp, image_eq_zero_of_notMem_tsupport fun h ↦
              hp (by have h' := ω.tsupport_subset h; rwa [coe_bidiscOpens] at h')],
        MeasureTheory.integral_map_equiv e_sh]
      let G : ℂ × ℂ → ℂ := fun q ↦ ω (ceCurve q.1 q.2) ![ceTangent q.2, Complex.I • ceTangent q.2]
      change ∫ q, G q ∂(ν.prod volume) = ∫ ζ, (∫ z, G (ζ, z)) ∂ν
      have hG_cont : Continuous G := by
        have heq : G = fun q ↦ ∑ k : Fin 4, f_ce k (ceShearHomeo q) *
            covectorCoeffPos k (ω (ceShearHomeo q)) := funext fun q ↦ by
          change (ω (ceCurve q.1 q.2)) ![ceTangent q.2, Complex.I • ceTangent q.2] = _
          rw [covector_apply_ceTangent_eq_sum]; simp [f_ce, ceShearHomeo, ceCurve]
        rw [heq]; simp_rw [Fin.sum_univ_four]
        have hct : ∀ k : Fin 4, Continuous (fun q ↦ f_ce k (ceShearHomeo q) *
            covectorCoeffPos k (ω (ceShearHomeo q))) := fun k ↦
          ((hf_cont k).comp ceShearHomeo.continuous).mul
            ((covectorCoeffPos k).continuous.comp (ω.continuous.comp ceShearHomeo.continuous))
        exact (((hct 0).add (hct 1)).add (hct 2)).add (hct 3)
      have hG_supp : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact
        (ω.hasCompactSupport.isCompact.image ceShearHomeo.symm.continuous) fun q hq ↦
          ⟨ceCurve q.1 q.2, subset_tsupport _ (mem_support.mpr fun h0 ↦
            mem_support.mp hq (by simp [G, h0])), ceShearHomeo.left_inv q⟩
      exact MeasureTheory.integral_prod G (hG_cont.integrable_of_hasCompactSupport hG_supp)
  have hS_pos : IsPositiveCurrent11 S := by
    rw [isPositiveCurrent11_iff, isBidegree11_iff]
    refine ⟨fun φ ↦ ⟨by rw [hS_apply]; simp, by rw [hS_apply]; simp⟩, fun ℓ φ hφ ↦ ?_⟩
    rw [hS_apply, show (fun p : AmbientSpace ↦
        (smulConstCovectorCLM (bidiscOpens 1) (pos11Covector ℓ) φ p)
          ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)]) =
        fun p ↦ (((φ p).re * (2 * ‖ℓ (ceTangent (zCoord p))‖ ^ 2) : ℝ) : ℂ) by
          ext p; have hp_re : φ p = ((φ p).re : ℂ) := Complex.ext rfl (by simp [(hφ p).1])
          rw [smulConstCovectorCLM_apply, ContinuousAlternatingMap.smul_apply,
            pos11Covector_apply_complexLine, smul_eq_mul, hp_re]; push_cast; rfl,
      integral_complex_ofReal]
    exact ⟨Complex.ofReal_im _,
      by rw [Complex.ofReal_re]; exact integral_nonneg fun p ↦ mul_nonneg (hφ p).2 (by positivity)⟩
  have hS_closed : Distribution.IsClosedCurrentDim S := by
    rw [Distribution.isClosedCurrentDim_succ]; ext η
    rw [Distribution.currentExtDerivCLM_apply, hS_iter, zero_apply]
    simp_rw [integral_ceCurve_extDeriv_eq_zero, integral_zero, mul_zero]
  let ρ : AmbientSpace → ℝ := fun p ↦ 2 * (1 + 16 * ‖zCoord p‖ ^ 2)
  have hρ_cont : Continuous ρ := continuous_const.mul
    (continuous_const.add (continuous_const.mul (continuous_zCoord.norm.pow 2)))
  have hρ_nn : ∀ p, 0 ≤ ρ p := fun p ↦ by dsimp [ρ]; positivity
  have hρ_le : ∀ p ∈ unitBidisc, ρ p ≤ 34 := fun p hp ↦ by
    dsimp [ρ]; nlinarith [hp.1, norm_nonneg (zCoord p)]
  have hβ_eval : ∀ z : ℂ, kahlerForm ![ceTangent z, Complex.I • ceTangent z] =
      ((2 * (1 + 16 * ‖z‖ ^ 2) : ℝ) : ℂ) := fun z ↦ by
    rw [kahlerForm_apply_complexLine]; congr 1; rw [norm_sq_ambientSpace]
    simp only [ceTangent, zCoord_mkVec2, wCoord_mkVec2, norm_one, norm_mul, RCLike.norm_ofNat,
      mul_pow]; ring
  let κ := μ_u.withDensity (fun p ↦ ENNReal.ofReal (ρ p))
  have hκ_univ : κ univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ p, ENNReal.ofReal (ρ p) ∂μ_u
        ≤ ∫⁻ _ in unitBidisc, (34 : ℝ≥0∞) ∂μ_sh := setLIntegral_mono measurable_const fun p hp ↦
            (ENNReal.ofReal_le_ofReal (hρ_le p hp)).trans (by norm_num)
      _ < ⊤ := by simp [hμ_u_lt, ENNReal.mul_lt_top]
  have h_kahler : kahlerMeasure S = κ := by
    have hc_κ : κ (bidiscOpens 1 : Set AmbientSpace)ᶜ = 0 := by
      rw [coe_bidiscOpens, withDensity_apply _ (isOpen_bidisc 1).isClosed_compl.measurableSet,
        Measure.restrict_restrict (isOpen_bidisc 1).isClosed_compl.measurableSet,
        unitBidisc_def, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    refine measure_eq_of_eq_on_testFun (kahlerMeasure_compl S) hc_κ
      (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top S hK hKΩ)
      (fun K _ _ ↦ (measure_mono (subset_univ K)).trans_lt hκ_univ) fun φ ↦ ?_
    rw [integral_kahlerMeasure_ofReal hS_pos φ, hS_apply,
      integral_withDensity_eq_integral_toReal_smul hρ_cont.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun p : AmbientSpace ↦
          (smulConstCovectorCLM (bidiscOpens 1) kahlerForm (ofRealTestFun _ φ) p)
            ![ceTangent (zCoord p), Complex.I • ceTangent (zCoord p)]) =
          fun p ↦ (((ENNReal.ofReal (ρ p)).toReal * φ p : ℝ) : ℂ) by
        ext p; rw [smulConstCovectorCLM_apply, ofRealTestFun_apply,
          ContinuousAlternatingMap.smul_apply, hβ_eval, smul_eq_mul,
          ENNReal.toReal_ofReal (hρ_nn p)]
        change (φ p : ℂ) * (ρ p : ℂ) = ((ρ p * φ p : ℝ) : ℂ); push_cast; ring,
      integral_complex_ofReal, Complex.ofReal_re]; rfl
  have hS_fin : HasFiniteMass S := by
    rw [hasFiniteMass_iff, kahlerMass_def, h_kahler]
    exact (measure_mono (subset_univ _)).trans_lt hκ_univ
  let I_fn (r : ℝ) (ζ : ℂ) : ℝ≥0∞ :=
    ∫⁻ z in {z : ℂ | ‖z‖ < r ∧ ‖ζ + 2 * z ^ 2‖ < r}, ENNReal.ofReal (2 * (1 + 16 * ‖z‖ ^ 2))
  have h_mass_formula : ∀ r : ℝ, r ≤ 1 → kahlerMass S (bidisc r) = ∫⁻ ζ : ℂ, I_fn r ζ ∂ν :=
    fun r hr_le ↦ by
      have hbr_sub : bidisc r ⊆ unitBidisc := bidisc_mono hr_le
      let Hr : ℂ × ℂ → ℝ≥0∞ := Set.indicator (e_sh ⁻¹' bidisc r)
        (fun q ↦ ENNReal.ofReal (2 * (1 + 16 * ‖q.2‖ ^ 2)))
      have hHr_meas : Measurable Hr := ((continuous_const.mul (continuous_const.add
        (continuous_const.mul (continuous_snd.norm.pow 2)))).measurable.ennreal_ofReal).indicator
        ((isOpen_bidisc r).measurableSet.preimage e_sh.measurable)
      have hind : (fun q : ℂ × ℂ ↦ Set.indicator (bidisc r)
          (fun p ↦ ENNReal.ofReal (ρ p)) (e_sh q)) = Hr := funext fun q ↦ by
        by_cases hq : e_sh q ∈ bidisc r
        · have hq' : q ∈ e_sh ⁻¹' bidisc r := hq
          dsimp only [Hr]; rw [indicator_of_mem hq, indicator_of_mem hq']
          simp [ρ, e_sh, ceShearHomeo, ceCurve]
        · have hq' : q ∉ e_sh ⁻¹' bidisc r := hq
          dsimp only [Hr]; rw [indicator_of_notMem hq, indicator_of_notMem hq']
      rw [kahlerMass_def, h_kahler, withDensity_apply _ (isOpen_bidisc r).measurableSet,
        Measure.restrict_restrict (isOpen_bidisc r).measurableSet, inter_eq_left.mpr hbr_sub,
        ← lintegral_indicator (isOpen_bidisc r).measurableSet,
        MeasureTheory.lintegral_map_equiv _ e_sh, hind,
        MeasureTheory.lintegral_prod Hr hHr_meas.aemeasurable]
      refine lintegral_congr fun ζ ↦ ?_
      have hopen_s : IsOpen {z : ℂ | ‖z‖ < r ∧ ‖ζ + 2 * z ^ 2‖ < r} :=
        (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt
          (continuous_const.add (continuous_const.mul (continuous_pow 2))).norm continuous_const)
      have hslice : (fun z : ℂ ↦ Hr (ζ, z)) = Set.indicator
          {z : ℂ | ‖z‖ < r ∧ ‖ζ + 2 * z ^ 2‖ < r}
          (fun z ↦ ENNReal.ofReal (2 * (1 + 16 * ‖z‖ ^ 2))) := funext fun z ↦ by
        by_cases hz : ‖z‖ < r ∧ ‖ζ + 2 * z ^ 2‖ < r
        · have hz' : (ζ, z) ∈ e_sh ⁻¹' bidisc r := by
            simpa [e_sh, ceShearHomeo, ceCurve, mem_bidisc_iff] using hz
          dsimp only [Hr]; rw [indicator_of_mem hz', indicator_of_mem hz]
        · have hz' : (ζ, z) ∉ e_sh ⁻¹' bidisc r := by
            simpa [e_sh, ceShearHomeo, ceCurve, mem_bidisc_iff] using hz
          dsimp only [Hr]; rw [indicator_of_notMem hz', indicator_of_notMem hz]
      rw [hslice, lintegral_indicator hopen_s.measurableSet]
  have h_lb_half : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 100 →
      ENNReal.ofReal ((561 / 400 : ℝ) * Real.pi) ≤ I_fn (1 / 2) ζ := fun ζ hζ ↦ by
    have hsub : closedBall (0 : ℂ) (49 / 100) ⊆
        {z : ℂ | ‖z‖ < 1 / 2 ∧ ‖ζ + 2 * z ^ 2‖ < 1 / 2} := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right] at hz; refine ⟨by linarith, ?_⟩
      calc ‖ζ + 2 * z ^ 2‖ ≤ ‖ζ‖ + 2 * ‖z‖ ^ 2 := (norm_add_le _ _).trans (by simp)
        _ ≤ 1 / 100 + 2 * (49 / 100) ^ 2 := by nlinarith [norm_nonneg z]
        _ < 1 / 2 := by norm_num
    calc ENNReal.ofReal ((561 / 400 : ℝ) * Real.pi)
        ≤ ENNReal.ofReal ((2 * (49 / 100 : ℝ) ^ 2 + 16 * (49 / 100 : ℝ) ^ 4) * Real.pi) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le)
      _ = ∫⁻ z in closedBall (0 : ℂ) (49 / 100), ENNReal.ofReal (2 * (1 + 16 * ‖z‖ ^ 2)) :=
          (lintegral_closedBall_two_add_32_norm_sq (by norm_num)).symm
      _ ≤ I_fn (1 / 2) ζ := lintegral_mono_set hsub
  have h_ub_one : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 100 →
      I_fn 1 ζ ≤ ENNReal.ofReal ((514 / 100 : ℝ) * Real.pi) := fun ζ hζ ↦ by
    have hsub : {z : ℂ | ‖z‖ < 1 ∧ ‖ζ + 2 * z ^ 2‖ < 1} ⊆ closedBall (0 : ℂ) (57 / 80) :=
      fun z hz ↦ by
        rw [mem_closedBall, dist_zero_right]
        have h := norm_sub_le (ζ + 2 * z ^ 2) ζ
        rw [add_sub_cancel_left, norm_mul, RCLike.norm_ofNat, norm_pow] at h
        exact (sq_le_sq₀ (norm_nonneg z) (by norm_num)).mp (by nlinarith [hz.2, hζ])
    calc I_fn 1 ζ
        ≤ ∫⁻ z in closedBall (0 : ℂ) (57 / 80), ENNReal.ofReal (2 * (1 + 16 * ‖z‖ ^ 2)) :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal ((2 * (57 / 80 : ℝ) ^ 2 + 16 * (57 / 80 : ℝ) ^ 4) * Real.pi) :=
          lintegral_closedBall_two_add_32_norm_sq (by norm_num)
      _ ≤ ENNReal.ofReal ((514 / 100 : ℝ) * Real.pi) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le)
  refine ⟨S, hS_pos, hS_closed, IsClosedCurrentDim.isDdcClosed hS_closed, hS_fin, ?_⟩
  have hpi := Real.pi_pos
  calc ENNReal.ofReal ((Real.pi * (1 : ℝ) ^ 2)⁻¹) * kahlerMass S (bidisc 1)
      ≤ ENNReal.ofReal ((Real.pi * (1 : ℝ) ^ 2)⁻¹) *
          (ENNReal.ofReal ((514 / 100 : ℝ) * Real.pi) * ν univ) := by
        rw [h_mass_formula 1 le_rfl]; gcongr
        exact (lintegral_mono_ae (hν_ae_le.mono h_ub_one)).trans_eq (lintegral_const _)
    _ = ENNReal.ofReal (514 / 100) * ν univ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp [hpi.ne']
    _ < ENNReal.ofReal (561 / 100) * ν univ :=
        ENNReal.mul_lt_mul_left hν0 hν_univ_lt.ne
          ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
    _ = ENNReal.ofReal ((Real.pi * (1 / 2 : ℝ) ^ 2)⁻¹) *
          (ENNReal.ofReal ((561 / 400 : ℝ) * Real.pi) * ν univ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [hpi.ne']; ring
    _ ≤ ENNReal.ofReal ((Real.pi * (1 / 2 : ℝ) ^ 2)⁻¹) * kahlerMass S (bidisc (1 / 2)) := by
        rw [h_mass_formula (1 / 2) (by norm_num)]; gcongr
        exact (lintegral_const _).symm.trans_le (lintegral_mono_ae (hν_ae_le.mono h_lb_half))

end Papers.arxiv_2011_05909
