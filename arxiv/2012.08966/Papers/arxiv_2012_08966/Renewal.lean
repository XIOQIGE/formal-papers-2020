module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs
public import Papers.arxiv_2012_08966.StoppedBrownian

import Mathlib.Analysis.PSeries
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Papers.arxiv_2012_08966.RenewalDenomConcentration
import Papers.arxiv_2012_08966.RenewalMoments
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Renewal Sampling Asymptotics for Brownian Regression LSE (`arXiv:2012.08966`)

Formalizes all renewal sampling results from `arXiv:2012.08966` (`RandomTimes-ARXIV.tex`):
observation-window exit probabilities and conditional Brownian invariance, almost-sure denominator
convergence, $L^2$ convergence of the conditional bracket and normalized numerator, fourth-moment
bound and strong consistency of the LSE, asymptotic normality of $N A_N$ and $N (\hat{a}_N - a)$,
$L^2([0, 1] \times \Omega)$ step-integrand convergence, and an $O(1/\sqrt{N})$ 1-Wasserstein bound
to the Gaussian limit.

## Main declarations

- Section 2.2 (`\label{sec22}`): `tendsto_measureReal_renewalTime_gt_one_half`,
  `tendsto_measureReal_renewalTime_obsCount_gt_one_zero`, `isBrownianReal_cond_renewalTime_le_one`.
- Proposition 1 (`\label{pp1}`): `denomStat_tendsto_ae_renewal`.
- Lemma 1 (`\label{ll1}`) & Proposition 2 (`\label{L2-conv}`):
  `integral_sq_bracketStat_sub_tendsto_zero_renewal`,
  `integral_sq_mul_numStat_eq_integral_bracketStat_renewal`,
  `integral_sq_mul_numStat_tendsto_renewal`.
- Section 4 strong consistency: `integral_pow_four_numStat_le_renewal`,
  `ae_tendsto_numStat_renewal`, `ae_tendsto_lse_renewal`.
- Proposition 3 (`\label{normalidad}`) & Theorem 1 (`\label{an_dn}`):
  `tendstoInDistribution_mul_numStat_renewal`, `tendstoInDistribution_mul_lse_sub_renewal`.
- Section 4 (Remark 1 & Eq. (13)) step integrand & 1-Wasserstein bound:
  `integral_integral_sq_stepIntegrand_sub_tendsto_zero_renewal`,
  `map_mul_numStat_eq_gaussianScaleMixture_renewal`,
  `exists_const_abs_integral_sub_gaussian_le_renewal`.

## Source correspondence

`RandomTimes-ARXIV.tex` (`arXiv:2012.08966v1`, 2020-12-16):
- Section 2.2 (`\label{sec22}`): `tendsto_measureReal_renewalTime_gt_one_half`,
  `tendsto_measureReal_renewalTime_obsCount_gt_one_zero`, `isBrownianReal_cond_renewalTime_le_one`.
- Proposition 1 (`\label{pp1}`, Section 3): `denomStat_tendsto_ae_renewal`.
- Lemma 1 (`\label{ll1}`, Section 3) & Proposition 2 (`\label{L2-conv}`, Section 4):
  `integral_sq_bracketStat_sub_tendsto_zero_renewal`,
  `integral_sq_mul_numStat_eq_integral_bracketStat_renewal`,
  `integral_sq_mul_numStat_tendsto_renewal`.
- Section 4: `integral_pow_four_numStat_le_renewal`,
  `ae_tendsto_numStat_renewal`, `ae_tendsto_lse_renewal`.
- Proposition 3 (`\label{normalidad}`, Section 4) & Theorem 1 (`\label{an_dn}`, Section 4):
  `tendstoInDistribution_mul_numStat_renewal`,
  `tendstoInDistribution_mul_lse_sub_renewal`.
- Section 4 (Remark 1 & Eq. (13)): `integral_integral_sq_stepIntegrand_sub_tendsto_zero_renewal`,
  `map_mul_numStat_eq_gaussianScaleMixture_renewal`,
  `exists_const_abs_integral_sub_gaussian_le_renewal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {t : ℕ → ℕ → Ω → ℝ}

/-! ### 1. Observation-window exit probabilities and conditional Brownian invariance -/

section ExitProbabilities

private lemma cdf_gaussianReal_zero_one_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have hsym : μ.map Neg.neg = μ := by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
    simpa [μ] using h
  have hIio : μ (Set.Iio 0) = μ (Set.Ioi 0) := by
    calc μ (Set.Iio 0) = μ (Neg.neg ⁻¹' Set.Ioi 0) := by congr 1; ext x; simp
      _ = (μ.map Neg.neg) (Set.Ioi 0) := (Measure.map_apply measurable_neg measurableSet_Ioi).symm
      _ = μ (Set.Ioi 0) := by rw [hsym]
  have hzero : μ {0} = 0 := by
    dsimp only [μ]
    rw [gaussianReal_apply 0 one_ne_zero {0},
      setLIntegral_measure_zero (s := {0}) (fun x : ℝ ↦ gaussianPDF 0 1 x) Real.volume_singleton]
  have hIic_eq : μ (Set.Iic 0) = μ (Set.Iio 0) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
      (Set.mem_Iio.mp h1).ne (Set.mem_singleton_iff.mp h2)) (measurableSet_singleton 0),
      hzero, add_zero]
  have hpart : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have hsum : μ (Set.Iic 0) + μ (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hpart, measure_univ]
  rw [hIic_eq, hIio, ← two_mul] at hsum
  have hIoi_enn : μ (Set.Ioi 0) = 2⁻¹ := by
    have hmul := congrArg ((2⁻¹ : ℝ≥0∞) * ·) hsum
    rwa [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul, mul_one] at hmul
  rw [cdf_eq_real, measureReal_def, hIic_eq, hIio, hIoi_enn, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div]

/-- Under renewal sampling of rate `N`, the probability that the `N`-th arrival exceeds `1`
converges to `1 / 2` as `N → ∞` (Section 2.2, Central Limit Theorem). -/
theorem tendsto_measureReal_renewalTime_gt_one_half (ht : IsRenewalIncrements P t) :
    Tendsto (fun N : ℕ ↦ P.real {ω | 1 < (renewalTime N N t ω : ℝ)}) atTop (𝓝 (1 / 2)) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hbnd : ∀ᶠ N : ℕ in atTop,
      ‖P.real {ω | 1 < (renewalTime N N t ω : ℝ)} - 1 / 2‖ ≤ 189 / √(N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let X : ℕ → Ω → ℝ := fun j ω ↦ (N : ℝ) * t N (j + 1) ω
    have hlaw_X (j : ℕ) : HasLaw (X j) (expMeasure 1) P := by
      have h1 : HasLaw (t N (j + 1)) (expMeasure (N : ℝ)) P := ht.hasLaw hN (Nat.succ_pos j)
      have hmap : (expMeasure (N : ℝ)).map (fun x : ℝ ↦ (N : ℝ) * x) = expMeasure 1 := by
        rw [expMeasure_map_const_mul (r := (N : ℝ)) hNpos, div_self hNpos.ne']
      refine ⟨(measurable_const_mul (N : ℝ)).comp_aemeasurable h1.aemeasurable, ?_⟩
      change Measure.map ((fun x : ℝ ↦ (N : ℝ) * x) ∘ t N (j + 1)) P = expMeasure 1
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (N : ℝ)).aemeasurable
        h1.aemeasurable, h1.map_eq, hmap]
    have hind_X : iIndepFun X P :=
      (ht.iIndepFun hN).comp (fun _ x ↦ (N : ℝ) * x) (fun _ ↦ measurable_const_mul _)
    have hident_X (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
      (hlaw_X j).identDistrib (hlaw_X 0)
    have hX0_int3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P := by
      have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := ae_pos_of_hasLaw_expMeasure (hlaw_X 0)
      have hint3 : Integrable (fun ω ↦ X 0 ω ^ 3) P :=
        (integrable_map_measure (measurable_id.pow_const 3).aestronglyMeasurable
          (hlaw_X 0).aemeasurable).mp ((hlaw_X 0).map_eq ▸ integrable_pow_expMeasure one_pos 3)
      exact hint3.congr (hpos.mono fun ω hω ↦ by dsimp only; rw [abs_of_pos hω])
    have hX0_mean : P[X 0] = 1 := by
      change ∫ ω, id (X 0 ω) ∂P = 1
      rw [← integral_map (hlaw_X 0).aemeasurable measurable_id.aestronglyMeasurable,
        (hlaw_X 0).map_eq]
      simp only [id_eq]
      rw [integral_id_expMeasure one_pos, inv_one]
    have hX0_var : Var[X 0; P] = 1 := by
      rw [(hlaw_X 0).variance_eq, variance_id_expMeasure one_pos, one_pow, inv_one]
    have hX0_c3 : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P ≤ 7 := by
      rw [hX0_mean]
      have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := ae_pos_of_hasLaw_expMeasure (hlaw_X 0)
      have hint_abs : Integrable (fun ω ↦ |X 0 ω - 1| ^ 3) P :=
        ((hX0_int3.add (integrable_const 1)).const_mul 4).mono'
          ((continuous_abs.pow 3).measurable.comp_aemeasurable
            ((hlaw_X 0).aemeasurable.sub_const 1)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
            have htri : |X 0 ω - 1| ≤ |X 0 ω| + 1 := by simpa using abs_sub (X 0 ω) 1
            have h3 : (|X 0 ω| + 1) ^ 3 ≤ 4 * (|X 0 ω| ^ 3 + 1) := by
              nlinarith [abs_nonneg (X 0 ω), sq_nonneg (|X 0 ω| - 1)]
            exact (pow_le_pow_left₀ (abs_nonneg _) htri 3).trans h3)
      have hint3 : Integrable (fun ω ↦ X 0 ω ^ 3) P :=
        (integrable_map_measure (measurable_id.pow_const 3).aestronglyMeasurable
          (hlaw_X 0).aemeasurable).mp ((hlaw_X 0).map_eq ▸ integrable_pow_expMeasure one_pos 3)
      refine (integral_mono_ae hint_abs (hint3.add (integrable_const 1))
        (hpos.mono fun ω hω ↦ ?_)).trans_eq ?_
      · simp only [Pi.add_apply]
        rcases le_total (X 0 ω) 1 with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          have h1 : 0 ≤ 1 - X 0 ω := by linarith
          have h2 : 1 - X 0 ω ≤ 1 := by linarith
          linarith [pow_le_one₀ (n := 3) h1 h2, pow_nonneg hω.le 3]
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          have h1 : 0 ≤ X 0 ω - 1 := by linarith
          have h2 : X 0 ω - 1 ≤ X 0 ω := by linarith
          linarith [pow_le_pow_left₀ h1 h2 3]
      · simp only [Pi.add_apply]
        rw [integral_add hint3 (integrable_const 1),
          ← integral_map (f := fun x : ℝ ↦ x ^ 3) (hlaw_X 0).aemeasurable
            (measurable_id.pow_const 3).aestronglyMeasurable,
          (hlaw_X 0).map_eq, integral_pow_expMeasure one_pos 3, integral_const, probReal_univ,
          one_smul]
        norm_num [Nat.factorial]
    have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind_X hident_X hX0_int3
      (by rw [hX0_var]; exact zero_lt_one) hN
    let ZN : Ω → ℝ := fun ω ↦ (√Var[X 0; P] * √(N : ℝ))⁻¹ *
      ∑ j ∈ Finset.range N, (X j ω - P[X 0])
    have hZN_aem : AEMeasurable ZN P :=
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hlaw_X j).aemeasurable.sub_const _).const_mul _
    let ZN' : Ω → ℝ := hZN_aem.mk ZN
    have hZN_ae : ZN =ᵐ[P] ZN' := hZN_aem.ae_eq_mk
    have hscale_pos : 0 < (√Var[X 0; P] * √(N : ℝ))⁻¹ := by
      rw [hX0_var, Real.sqrt_one, one_mul]
      exact inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
    have hset_le : {ω | ZN ω ≤ 0} =ᵐ[P] ZN' ⁻¹' Set.Iic 0 :=
      hZN_ae.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, hω]
    have hset_gt : {ω | 1 < (renewalTime N N t ω : ℝ)} =ᵐ[P] (ZN' ⁻¹' Set.Iic 0)ᶜ := by
      filter_upwards [ht.ae_renewalTime_coe hN (i := N), hZN_ae] with ω hτ hZ
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, ← hZ]
      rw [hτ]
      have hiff1 : 1 < ∑ j ∈ Finset.range N, t N (j + 1) ω ↔
          (N : ℝ) < ∑ j ∈ Finset.range N, X j ω := by
        rw [← mul_lt_mul_iff_of_pos_left hNpos, mul_one, Finset.mul_sum]
      have hiff2 : (N : ℝ) < ∑ j ∈ Finset.range N, X j ω ↔
          0 < ∑ j ∈ Finset.range N, (X j ω - P[X 0]) := by
        rw [hX0_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, sub_pos]
      have hiff3 : 0 < ∑ j ∈ Finset.range N, (X j ω - P[X 0]) ↔ 0 < ZN ω := by
        dsimp only [ZN]
        exact ⟨fun h ↦ mul_pos hscale_pos h, fun h ↦ pos_of_mul_pos_right h hscale_pos.le⟩
      exact hiff1.trans (hiff2.trans hiff3)
    have hcompl_eq : P.real {ω | 1 < (renewalTime N N t ω : ℝ)} =
        1 - P.real {ω | ZN ω ≤ 0} := by
      rw [measureReal_congr hset_gt,
        measureReal_compl (measurableSet_Iic.preimage hZN_aem.measurable_mk), probReal_univ,
        measureReal_congr hset_le]
    rw [Real.norm_eq_abs, hcompl_eq,
      show 1 - P.real {ω | ZN ω ≤ 0} - 1 / 2 = -(P.real {ω | ZN ω ≤ 0} - 1 / 2) by ring,
      abs_neg, ← cdf_gaussianReal_zero_one_zero]
    have hmem : |P.real {ω | ZN ω ≤ 0} - cdf (gaussianReal 0 1) 0| ∈
        Set.range fun x : ℝ ↦
          |P.real {ω | (√Var[X 0; P] * √(N : ℝ))⁻¹ *
            ∑ j ∈ Finset.range N, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| := ⟨0, rfl⟩
    have hle_sup : |P.real {ω | ZN ω ≤ 0} - cdf (gaussianReal 0 1) 0| ≤
        sSup (Set.range fun x : ℝ ↦
          |P.real {ω | (√Var[X 0; P] * √(N : ℝ))⁻¹ *
            ∑ j ∈ Finset.range N, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine le_csSup ⟨2, ?_⟩ hmem
      rintro _ ⟨x, rfl⟩
      have h1 : 0 ≤ P.real {ω | (√Var[X 0; P] * √(N : ℝ))⁻¹ *
          ∑ j ∈ Finset.range N, (X j ω - P[X 0]) ≤ x} := measureReal_nonneg
      have h2 : P.real {ω | (√Var[X 0; P] * √(N : ℝ))⁻¹ *
          ∑ j ∈ Finset.range N, (X j ω - P[X 0]) ≤ x} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h3 : 0 ≤ (cdf (gaussianReal 0 1) x : ℝ) := cdf_nonneg _ _
      have h4 : (cdf (gaussianReal 0 1) x : ℝ) ≤ 1 := cdf_le_one _ _
      rw [abs_le]
      constructor <;> linarith
    refine hle_sup.trans (hbe.trans ?_)
    rw [hX0_var, Real.sqrt_one, one_pow, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ 189 / √(N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 189
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hlim_rhs)

/-- For `0 < α < 1`, the probability that `renewalTime N (obsCount α N) t` exceeds `1` converges
to `0` as `N → ∞` (Section 2.2, Chebyshev / Law of Large Numbers). -/
theorem tendsto_measureReal_renewalTime_obsCount_gt_one_zero (ht : IsRenewalIncrements P t)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N : ℕ ↦ P.real {ω | 1 < (renewalTime N (obsCount α N) t ω : ℝ)})
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  let c : ℝ := (1 - α) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (sub_pos.mpr hα1)
  have hbnd : ∀ᶠ N : ℕ in atTop,
      P.real {ω | 1 < (renewalTime N (obsCount α N) t ω : ℝ)} ≤
        c⁻¹ * (1 / (N : ℝ) + 1 / (N : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let m := obsCount α N
    let τ : Ω → ℝ := fun ω ↦ (renewalTime N m t ω : ℝ)
    have hτ_aem : AEMeasurable τ P :=
      NNReal.continuous_coe.measurable.comp_aemeasurable (ht.aemeasurable_renewalTime hN)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (mul_nonneg hα0.le hNpos.le)).trans (by nlinarith)
    have hm_diff : |(m : ℝ) / (N : ℝ) - α| ≤ 1 / (N : ℝ) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right hNpos]
        field_simp [hNpos.ne']
        dsimp only [m]; rw [obsCount_def]
        linarith [(Nat.sub_one_lt_floor (α * (N : ℝ))).le]
      · rw [sub_le_iff_le_add, ← mul_le_mul_iff_of_pos_right hNpos]
        field_simp [hNpos.ne']
        dsimp only [m]; rw [obsCount_def]
        linarith [Nat.floor_le (mul_nonneg hα0.le hNpos.le)]
    have hτ_int1 : Integrable τ P := (ht.memLp_renewalTime hN m 1).integrable le_rfl
    have hτ_int2 : Integrable (fun ω ↦ τ ω ^ 2) P :=
      (memLp_two_iff_integrable_sq hτ_aem.aestronglyMeasurable).mp
        (ht.memLp_renewalTime hN m 2)
    have hsq_int : Integrable (fun ω ↦ (τ ω - α) ^ 2) P := by
      have hexp : (fun ω ↦ (τ ω - α) ^ 2) = fun ω ↦ τ ω ^ 2 - 2 * α * τ ω + α ^ 2 := by
        ext ω; ring
      rw [hexp]; exact (hτ_int2.sub (hτ_int1.const_mul (2 * α))).add (integrable_const _)
    have hE1 : ∫ ω, τ ω ∂P = (m : ℝ) / (N : ℝ) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · simp [τ, m, hm0]
      · simpa [τ] using integral_pow_renewalTime_eq ht hN hmpos 1
    have hE2 : ∫ ω, τ ω ^ 2 ∂P = (m : ℝ) * ((m : ℝ) + 1) / (N : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · simp [τ, m, hm0]
      · simpa [τ, Finset.prod_range_succ] using integral_pow_renewalTime_eq ht hN hmpos 2
    have hmse : ∫ ω, (τ ω - α) ^ 2 ∂P ≤ 1 / (N : ℝ) + 1 / (N : ℝ) ^ 2 := by
      have hexp : (fun ω ↦ (τ ω - α) ^ 2) = fun ω ↦ τ ω ^ 2 - 2 * α * τ ω + α ^ 2 := by
        ext ω; ring
      have hsub_int : Integrable (fun ω ↦ τ ω ^ 2 - 2 * α * τ ω) P :=
        hτ_int2.sub (hτ_int1.const_mul (2 * α))
      rw [show (fun ω ↦ (τ ω - α) ^ 2) = fun ω ↦ (τ ω ^ 2 - 2 * α * τ ω) + α ^ 2 from hexp,
        integral_add hsub_int (integrable_const _),
        integral_sub hτ_int2 (hτ_int1.const_mul (2 * α)), integral_const_mul, integral_const,
        probReal_univ, one_smul, hE2, hE1]
      have hid : (m : ℝ) * ((m : ℝ) + 1) / (N : ℝ) ^ 2 - 2 * α * ((m : ℝ) / (N : ℝ)) + α ^ 2 =
          (m : ℝ) / (N : ℝ) ^ 2 + ((m : ℝ) / (N : ℝ) - α) ^ 2 := by
        field_simp [hNpos.ne']; ring
      rw [hid]
      have h1 : (m : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith [pow_pos hNpos 2]
      have h2 : ((m : ℝ) / (N : ℝ) - α) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hm_diff 2).trans_eq (by ring)
      linarith
    have hsub : {ω | 1 < τ ω} ⊆ {ω | c ≤ (τ ω - α) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, c] at hω ⊢
      exact pow_le_pow_left₀ (sub_nonneg.mpr hα1.le) (by linarith) 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int c
    have hle_real : P.real {ω | 1 < τ ω} ≤ c⁻¹ * ∫ ω, (τ ω - α) ^ 2 ∂P := by
      rw [measureReal_def, ← le_div_iff₀' hc_pos, div_eq_inv_mul] at hmarkov
      have hmono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
      exact hmono.trans hmarkov
    exact hle_real.trans (mul_le_mul_of_nonneg_left hmse (inv_nonneg.mpr hc_pos.le))
  have hlim_rhs : Tendsto (fun N : ℕ ↦ c⁻¹ * (1 / (N : ℝ) + 1 / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (hinv.add (hinv.pow 2)).const_mul c⁻¹
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbnd hlim_rhs

/-- Conditioning on the positive-probability observation-window event `{τ_m ≤ 1}` preserves the
standard Brownian motion property `IsBrownianReal W` when the renewal increments are independent
of `W` (Section 2.2). -/
theorem isBrownianReal_cond_renewalTime_le_one (hW : IsBrownianReal W P)
    (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (hpos : 0 < P {ω | (renewalTime N m t ω : ℝ) ≤ 1}) :
    IsBrownianReal W (P[| {ω | (renewalTime N m t ω : ℝ) ≤ 1}]) := by
  let τ : Ω → ℝ≥0 := renewalTime N m t
  have hτ_aem : AEMeasurable τ P := ht.aemeasurable_renewalTime hN
  have hind_τ : IndepFun τ (fun ω s ↦ W s ω) P := by
    have hcomp : τ = (fun g : Fin (m + 1) → ℝ≥0 ↦ g (Fin.last m)) ∘ renewalGrid N m t := by
      ext ω; simp [τ, renewalGrid_apply]
    rw [hcomp]
    exact (indepFun_renewalGrid ht hind hN).comp (measurable_pi_apply (Fin.last m)) measurable_id
  have hA_meas : MeasurableSet[MeasurableSpace.comap τ inferInstance]
      {ω | (renewalTime N m t ω : ℝ) ≤ 1} :=
    MeasurableSpace.measurableSet_comap.mpr
      ⟨{x : ℝ≥0 | (x : ℝ) ≤ 1}, (isClosed_le NNReal.continuous_coe continuous_const).measurableSet,
        rfl⟩
  exact isBrownianReal_cond_of_indepFun hW hτ_aem hind_τ hA_meas hpos.ne'

end ExitProbabilities

/-! ### 2. Proposition 1: almost-sure convergence of the denominator statistic -/

section DenominatorLimit

/-- **Proposition 1 (`\label{pp1}`)**: under renewal sampling (`IsRenewalIncrements`), the
denominator statistic `denomStat N (obsCount α N) (renewalTime N · t)` converges almost surely to
`α³ / 3` for `0 < α ≤ 1`. -/
theorem denomStat_tendsto_ae_renewal (ht : IsRenewalIncrements P t) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ denomStat N (obsCount α N) (renewalTime N · t) ω) atTop
      (𝓝 (α ^ 3 / 3)) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := integral_pow_four_denomStat_sub_le_renewal ht hα0 hα1
  let D : ℕ → Ω → ℝ := fun N ω ↦ denomStat N (obsCount α N) (renewalTime N · t) ω
  let μ : ℕ → ℝ := fun N ↦ ∫ ω', D N ω' ∂P
  have hμ_tendsto : Tendsto μ atTop (𝓝 (α ^ 3 / 3)) := by
    have hlim_det := tendsto_sum_sq_obsCount_div_cube hα0.le
    have hdiff_tendsto : Tendsto
        (fun N : ℕ ↦ μ N - (∑ i ∈ Finset.range (obsCount α N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3)
        atTop (𝓝 0) := by
      have hbnd : ∀ᶠ N : ℕ in atTop,
          ‖μ N - (∑ i ∈ Finset.range (obsCount α N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3‖ ≤
            3 / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        let m := obsCount α N
        have hm_le_N : (m : ℝ) ≤ (N : ℝ) :=
          (Nat.floor_le (mul_nonneg hα0.le hNpos.le)).trans (by nlinarith)
        have hμ_eq : μ N =
            (∑ i ∈ Finset.range m, ((i : ℝ) + 1) * ((i : ℝ) + 2)) / (N : ℝ) ^ 3 := by
          dsimp only [μ, D, m]; simp_rw [denomStat_def]
          rw [integral_const_mul,
            integral_finsetSum (f := fun i ω ↦ (renewalTime N (i + 1) t ω : ℝ) ^ 2)
              (Finset.range (obsCount α N)) fun i _ ↦
              (memLp_two_iff_integrable_sq (NNReal.continuous_coe.measurable.comp_aemeasurable
                (ht.aemeasurable_renewalTime hN)).aestronglyMeasurable).mp
                (ht.memLp_renewalTime hN (i + 1) 2)]
          simp_rw [integral_pow_renewalTime_eq ht hN (Nat.succ_pos _) 2,
            Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_succ, Nat.cast_zero,
            add_zero, one_mul, ← Finset.sum_div]
          field_simp [hNpos.ne']
          ring
        rw [Real.norm_eq_abs, hμ_eq, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
          abs_of_pos (pow_pos hNpos 3), div_le_div_iff₀ (pow_pos hNpos 3) hNpos]
        have hsum_eq : ∑ i ∈ Finset.range m,
            (((i : ℝ) + 1) * ((i : ℝ) + 2) - ((i : ℝ) + 1) ^ 2) =
            ∑ i ∈ Finset.range m, ((i : ℝ) + 1) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        have hsum_le : ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by
          refine (Finset.sum_le_sum (g := fun _ : ℕ ↦ (N : ℝ)) fun i hi ↦ ?_).trans ?_
          · have hi_lt : i + 1 ≤ m := Finset.mem_range.mp hi
            exact (by exact_mod_cast hi_lt : (i : ℝ) + 1 ≤ (m : ℝ)).trans hm_le_N
          · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            nlinarith [hm_le_N]
        nlinarith [pow_pos hNpos 2]
      have hinv3 : Tendsto (fun N : ℕ ↦ 3 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 : ℝ)
      exact squeeze_zero_norm' hbnd hinv3
    simpa using hdiff_tendsto.add hlim_det
  have hae_cent : ∀ᵐ ω ∂P, Tendsto (fun N ↦ D N ω - μ N) atTop (𝓝 0) := by
    let E : ℕ → Set Ω := fun N ↦
      if hN : N ≠ 0 then {ω | (N : ℝ) ^ (-(1 / 8 : ℝ)) < |D N ω - μ N|} else ∅
    have hE_meas : ∀ N : ℕ, P (E N) ≤ ENNReal.ofReal (C * ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      intro N
      rcases eq_or_ne N 0 with rfl | hN
      · simp [E]
      · dsimp only [E]
        split_ifs
        have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hint4 : Integrable (fun ω ↦ |D N ω - μ N| ^ 4) P := by
          have h4 := (hC N hN1).1
          simp_rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul] at h4 ⊢
          exact h4
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) 4) hint4 (((N : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4)
        have hsub : {ω | (N : ℝ) ^ (-(1 / 8 : ℝ)) < |D N ω - μ N|} ⊆
            {ω | ((N : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4 ≤ |D N ω - μ N| ^ 4} := fun ω hω ↦
          pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) (le_of_lt hω) 4
        have hpow4 : ((N : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4 = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le]
          norm_num
        have hint_le : ∫ ω, |D N ω - μ N| ^ 4 ∂P ≤ C / (N : ℝ) ^ 2 := by
          have h4 := (hC N hN1).2
          simp_rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul] at h4 ⊢
          exact h4
        have hreal : P.real {ω | (N : ℝ) ^ (-(1 / 8 : ℝ)) < |D N ω - μ N|} ≤
            C * ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          refine (measureReal_mono hsub).trans ((le_div_iff₀' (by positivity : (0 : ℝ) <
            ((N : ℝ) ^ (-(1 / 8 : ℝ))) ^ 4)).mpr hmarkov |>.trans ?_)
          rw [hpow4, div_inv_eq_mul]
          refine (mul_le_mul_of_nonneg_right hint_le (by positivity)).trans_eq ?_
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast (N : ℝ) 2,
            ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]
          norm_num
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal
    have hsum_ne_top : ∑' N : ℕ, P (E N) ≠ ⊤ := by
      have hs : Summable (fun N : ℕ ↦ C * ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
      have htsum_ne : ∑' N : ℕ, ENNReal.ofReal (C * ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hE_meas)
    have hpow_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    refine squeeze_zero_norm' ?_ hpow_lim
    filter_upwards [hω, eventually_ge_atTop 1] with N hNE hN
    dsimp only [E] at hNE
    split_ifs at hNE with hne
    · rw [Real.norm_eq_abs]
      exact not_lt.mp hNE
    · exact absurd (Nat.ne_of_gt hN) hne
  filter_upwards [hae_cent] with ω hω
  simpa using hω.add hμ_tendsto

end DenominatorLimit

/-! ### 3. Lemma 1 & Proposition 2: `L²` bracket and numerator convergence -/

section BracketAndNumeratorL2

/-- **Proposition 2 (`\label{L2-conv}`)**: `L²` convergence of the conditional quadratic variation
bracket `bracketStat (obsCount α N) (renewalTime N · t)` to `α³ / 3` for `0 < α ≤ 1`. -/
theorem integral_sq_bracketStat_sub_tendsto_zero_renewal (ht : IsRenewalIncrements P t)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, (bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3) ^ 2 ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := integral_sq_bracketStat_sub_le_renewal ht hα0 hα1
  have hinv : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun N hN ↦ hC N hN) hinv

/-- Exact second-moment identity under renewal sampling (`1 ≤ N`):
`E[(N * numStat N m W (renewalTime N · t))²] = E[bracketStat m (renewalTime N · t)]`. -/
theorem integral_sq_mul_numStat_eq_integral_bracketStat_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∫ ω, ((N : ℝ) * numStat N m W (renewalTime N · t) ω) ^ 2 ∂P =
      ∫ ω, bracketStat m (renewalTime N · t) ω ∂P := by
  simp_rw [← stoppedIncSum_renewalGrid hN W t, ← stoppedIncBracket_renewalGrid N m t]
  exact integral_sq_stoppedIncSum_eq hW (aemeasurable_renewalGrid ht hN)
    (ae_monotone_renewalGrid ht hN) (measurable_renewalCoeff m) (indepFun_renewalGrid ht hind hN)
    (by simpa only [stoppedIncBracket_renewalGrid] using integrable_bracketStat_renewal ht hN)

/-- **Lemma 1 (`\label{ll1}`)**: second-moment convergence
`E[(N * numStat N (obsCount α N) W (renewalTime N · t))²] → α³ / 3` as `N → ∞` for `0 < α ≤ 1`. -/
theorem integral_sq_mul_numStat_tendsto_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, ((N : ℝ) * numStat N (obsCount α N) W (renewalTime N · t) ω) ^ 2 ∂P)
      atTop (𝓝 (α ^ 3 / 3)) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hL2 := integral_sq_bracketStat_sub_tendsto_zero_renewal ht hα0 hα1
  have hsqrt_lim : Tendsto
      (fun N : ℕ ↦
        √(∫ ω, (bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3) ^ 2 ∂P))
      atTop (𝓝 0) := by
    convert (Real.continuous_sqrt.tendsto 0).comp hL2
    · exact rfl
    · exact Real.sqrt_zero.symm
  have hL1 : Tendsto
      (fun N : ℕ ↦ ∫ ω, (bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3) ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hsqrt_lim
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [obsCount_def, bracketStat_def, Real.sqrt_sq_eq_abs]
    · let f : Ω → ℝ := fun ω ↦ bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3
      let m : ℝ := ∫ ω, |f ω| ∂P
      have hint_f : Integrable f P :=
        (integrable_bracketStat_renewal ht hN).sub (integrable_const _)
      have hint_f2 : Integrable (fun ω ↦ f ω ^ 2) P := by
        have hexp : (fun ω ↦ f ω ^ 2) = fun ω ↦
            bracketStat (obsCount α N) (renewalTime N · t) ω ^ 2 -
              2 * (α ^ 3 / 3) * bracketStat (obsCount α N) (renewalTime N · t) ω +
              (α ^ 3 / 3) ^ 2 := by ext ω; ring
        rw [hexp]
        exact ((integrable_sq_bracketStat_renewal ht hN).sub
          ((integrable_bracketStat_renewal ht hN).const_mul _)).add (integrable_const _)
      have hv : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have heq_v : ∫ ω, (|f ω| - m) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
        calc ∫ ω, (|f ω| - m) ^ 2 ∂P
            = ∫ ω, (f ω ^ 2 - 2 * m * |f ω| + m ^ 2) ∂P :=
                integral_congr_ae (ae_of_all _ fun ω ↦ by nlinarith [sq_abs (f ω)])
          _ = (∫ ω, (f ω ^ 2 - 2 * m * |f ω|) ∂P) + ∫ _ : Ω, (m ^ 2) ∂P :=
                integral_add (hint_f2.sub (hint_f.abs.const_mul (2 * m))) (integrable_const _)
          _ = ((∫ ω, f ω ^ 2 ∂P) - 2 * m * m) + m ^ 2 := by
                rw [integral_sub hint_f2 (hint_f.abs.const_mul (2 * m)),
                  integral_const_mul, integral_const, probReal_univ, one_smul]
          _ = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by ring
      have hsq_le : m ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
      exact abs_integral_le_integral_abs.trans (Real.le_sqrt_of_sq_le hsq_le)
  have hadd_lim : Tendsto
      (fun N : ℕ ↦
        (∫ ω, (bracketStat (obsCount α N) (renewalTime N · t) ω - α ^ 3 / 3) ∂P) + α ^ 3 / 3)
      atTop (𝓝 (α ^ 3 / 3)) := by
    simpa using hL1.add_const (α ^ 3 / 3)
  have hlim : Tendsto
      (fun N : ℕ ↦ ∫ ω, bracketStat (obsCount α N) (renewalTime N · t) ω ∂P)
      atTop (𝓝 (α ^ 3 / 3)) := by
    refine hadd_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [integral_sub (integrable_bracketStat_renewal ht hN) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_add_cancel]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (integral_sq_mul_numStat_eq_integral_bracketStat_renewal hW ht hind hN _).symm

end BracketAndNumeratorL2

/-! ### 4. Fourth-moment bound and strong consistency of the LSE -/

section Consistency

/-- Quantitative fourth-moment bound `E[numStat N (obsCount α N) W (renewalTime N · t)^4] ≤ C / N^4`
for `0 < α ≤ 1` (Section 4). -/
theorem integral_pow_four_numStat_le_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, numStat N (obsCount α N) W (renewalTime N · t) ω ^ 4 ∂P ≤ C / (N : ℝ) ^ 4 := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  obtain ⟨C₀, hC₀0, hC₀⟩ := integral_sq_bracketStat_sub_le_renewal ht hα0 hα1
  let c : ℝ := α ^ 3 / 3
  refine ⟨6 * (C₀ + c ^ 2), by positivity, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  let m := obsCount α N
  let Q : Ω → ℝ := fun ω ↦ bracketStat m (renewalTime N · t) ω
  have hQ_int := integrable_bracketStat_renewal ht (m := m) hN
  have hQ2_int := integrable_sq_bracketStat_renewal ht (m := m) hN
  have hQ2_le : ∫ ω, Q ω ^ 2 ∂P ≤ 2 * (C₀ + c ^ 2) := by
    have hint_two : Integrable (fun ω ↦ 2 * (Q ω - c) ^ 2) P := by
      have hexp : (fun ω ↦ 2 * (Q ω - c) ^ 2) =
          fun ω ↦ 2 * Q ω ^ 2 - 4 * c * Q ω + 2 * c ^ 2 := by ext ω; ring
      rw [hexp]
      exact ((hQ2_int.const_mul 2).sub (hQ_int.const_mul (4 * c))).add (integrable_const _)
    have hmono : ∫ ω, Q ω ^ 2 ∂P ≤ ∫ ω, (2 * (Q ω - c) ^ 2 + 2 * c ^ 2) ∂P := by
      refine integral_mono hQ2_int (hint_two.add (integrable_const _)) fun ω ↦ ?_
      nlinarith [sq_nonneg (Q ω - 2 * c)]
    rw [integral_add hint_two (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hCN : C₀ / (N : ℝ) ≤ C₀ := div_le_self hC₀0 hNge1
    linarith [hC₀ N hN]
  have h4 := integral_pow_two_mul_stoppedIncSum_eq hW (aemeasurable_renewalGrid ht (m := m) hN)
    (ae_monotone_renewalGrid ht (m := m) hN) (measurable_renewalCoeff m)
    (indepFun_renewalGrid ht (m := m) hind hN) (k := 2)
    (by simpa only [stoppedIncBracket_renewalGrid] using hQ2_int)
  have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  simp_rw [stoppedIncSum_renewalGrid hN W t, stoppedIncBracket_renewalGrid] at h4
  rw [hdf, show (2 * 2 : ℕ) = 4 by norm_num] at h4
  have hmul4 : ∫ ω, ((N : ℝ) * numStat N m W (renewalTime N · t) ω) ^ 4 ∂P ≤
      6 * (C₀ + c ^ 2) := by
    rw [h4]; linarith
  have hexp : (fun ω ↦ numStat N m W (renewalTime N · t) ω ^ 4) =
      fun ω ↦ ((N : ℝ) ^ 4)⁻¹ * ((N : ℝ) * numStat N m W (renewalTime N · t) ω) ^ 4 := by
    ext ω; rw [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 4 hNpos.ne')]
  rw [hexp, integral_const_mul]
  calc ((N : ℝ) ^ 4)⁻¹ * ∫ ω, ((N : ℝ) * numStat N m W (renewalTime N · t) ω) ^ 4 ∂P
      ≤ ((N : ℝ) ^ 4)⁻¹ * (6 * (C₀ + c ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul4 (by positivity)
    _ = (6 * (C₀ + c ^ 2)) / (N : ℝ) ^ 4 := by ring

/-- Almost-sure convergence of the error numerator `numStat N (obsCount α N) W (renewalTime N · t)`
to `0` for `0 < α ≤ 1` (Section 4). -/
theorem ae_tendsto_numStat_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ numStat N (obsCount α N) W (renewalTime N · t) ω) atTop
      (𝓝 0) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := integral_pow_four_numStat_le_renewal hW ht hind hα0 hα1
  let E : ℕ → Set Ω := fun N ↦
    if hN : N ≠ 0 then
      {ω | (N : ℝ) ^ (-(1 / 4 : ℝ)) < |numStat N (obsCount α N) W (renewalTime N · t) ω|}
    else ∅
  have hE_meas : ∀ N : ℕ, P (E N) ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2) := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · simp [E]
    · dsimp only [E]
      split_ifs
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hint4 : Integrable
          (fun ω ↦ |numStat N (obsCount α N) W (renewalTime N · t) ω| ^ 4) P := by
        have hmem := memLp_pow_two_mul_stoppedIncSum hW
          (aemeasurable_renewalGrid ht (m := obsCount α N) hN1)
          (ae_monotone_renewalGrid ht (m := obsCount α N) hN1)
          (measurable_renewalCoeff (obsCount α N))
          (indepFun_renewalGrid ht (m := obsCount α N) hind hN1) (k := 2) (by
            simpa only [stoppedIncBracket_renewalGrid] using
              integrable_sq_bracketStat_renewal ht (m := obsCount α N) hN1)
        have hmem' : MemLp
            (fun ω ↦ (N : ℝ) * numStat N (obsCount α N) W (renewalTime N · t) ω)
            (↑(2 * 2 : ℕ)) P :=
          hmem.ae_eq (Eventually.of_forall fun ω ↦ stoppedIncSum_renewalGrid hN1 W t ω)
        have hmul4 : Integrable
            (fun ω ↦ |((N : ℝ) * numStat N (obsCount α N) W (renewalTime N · t) ω)| ^ 4) P := by
          simpa [Real.norm_eq_abs] using
            hmem'.integrable_norm_rpow (by norm_num) (by norm_num)
        have hscaled := hmul4.const_mul (((N : ℝ) ^ 4)⁻¹)
        exact hscaled.congr (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [abs_mul, abs_of_pos hNpos, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 4 hNpos.ne')])
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) 4) hint4 (((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4)
      have hsub : {ω | (N : ℝ) ^ (-(1 / 4 : ℝ)) <
          |numStat N (obsCount α N) W (renewalTime N · t) ω|} ⊆
          {ω | ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 ≤
            |numStat N (obsCount α N) W (renewalTime N · t) ω| ^ 4} := fun ω hω ↦
        pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) (le_of_lt hω) 4
      have hpow4 : ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = (N : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num [Real.rpow_neg_one]
      have hint_eq : ∫ ω, |numStat N (obsCount α N) W (renewalTime N · t) ω| ^ 4 ∂P ≤
          C / (N : ℝ) ^ 4 := by
        have hsq : (fun ω ↦ |numStat N (obsCount α N) W (renewalTime N · t) ω| ^ 4) =
            fun ω ↦ numStat N (obsCount α N) W (renewalTime N · t) ω ^ 4 := by
          ext ω; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [hsq]; exact hC N hN1
      have hreal : P.real {ω | (N : ℝ) ^ (-(1 / 4 : ℝ)) <
          |numStat N (obsCount α N) W (renewalTime N · t) ω|} ≤ C / (N : ℝ) ^ 2 := by
        refine (measureReal_mono hsub).trans ((le_div_iff₀' (by positivity : (0 : ℝ) <
          ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4)).mpr hmarkov |>.trans ?_)
        rw [hpow4, div_inv_eq_mul]
        calc (∫ ω, |numStat N (obsCount α N) W (renewalTime N · t) ω| ^ 4 ∂P) * (N : ℝ)
            ≤ (C / (N : ℝ) ^ 4) * (N : ℝ) := mul_le_mul_of_nonneg_right hint_eq hNpos.le
          _ ≤ C / (N : ℝ) ^ 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hNpos 4) (pow_pos hNpos 2)]
              have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
              have hN3_le : (N : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
                calc (N : ℝ) * (N : ℝ) ^ 2 = 1 * (N : ℝ) ^ 3 := by ring
                  _ ≤ (N : ℝ) * (N : ℝ) ^ 3 :=
                    mul_le_mul_of_nonneg_right hNge1 (pow_nonneg hNpos.le 3)
                  _ = (N : ℝ) ^ 4 := by ring
              exact (by ring : (C * (N : ℝ)) * (N : ℝ) ^ 2 = C * ((N : ℝ) * (N : ℝ) ^ 2)).trans_le
                (mul_le_mul_of_nonneg_left hN3_le hC0)
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal
  have hsum_ne_top : ∑' N : ℕ, P (E N) ≠ ⊤ := by
    have hs : Summable (fun N : ℕ ↦ C / (N : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.2 one_lt_two).mul_left C
    have htsum_ne : ∑' N : ℕ, ENNReal.ofReal (C / (N : ℝ) ^ 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hE_meas)
  have hpow_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  refine squeeze_zero_norm' ?_ hpow_lim
  filter_upwards [hω, eventually_ge_atTop 1] with N hNE hN
  dsimp only [E] at hNE
  split_ifs at hNE with hne
  · rw [Real.norm_eq_abs]
    exact not_lt.mp hNE
  · exact absurd (Nat.ne_of_gt hN) hne

/-- Strong consistency of the least squares estimator under renewal sampling for `0 < α ≤ 1`
(Section 4). -/
theorem ae_tendsto_lse_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    (a : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ lse (obsCount α N) (renewalTime N · t) (regObs a W (renewalTime N · t)) ω)
      atTop (𝓝 a) := by
  filter_upwards [denomStat_tendsto_ae_renewal ht hα0 hα1,
    ae_tendsto_numStat_renewal hW ht hind hα0 hα1] with ω hden hnum
  have hden_pos : ∀ᶠ N : ℕ in atTop,
      0 < denomStat N (obsCount α N) (renewalTime N · t) ω :=
    hden.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < α ^ 3 / 3))
  have hdiv0 : Tendsto (fun N : ℕ ↦ numStat N (obsCount α N) W (renewalTime N · t) ω /
      denomStat N (obsCount α N) (renewalTime N · t) ω) atTop (𝓝 (0 / (α ^ 3 / 3))) :=
    hnum.div hden (by positivity)
  rw [zero_div] at hdiv0
  have hsub0 : Tendsto
      (fun N : ℕ ↦
        lse (obsCount α N) (renewalTime N · t) (regObs a W (renewalTime N · t)) ω - a)
      atTop (𝓝 0) := by
    refine hdiv0.congr' ?_
    filter_upwards [hden_pos, eventually_ge_atTop 1] with N hdp hN
    have hsum_ne : ∑ i ∈ Finset.range (obsCount α N), (renewalTime N (i + 1) t ω : ℝ) ^ 2 ≠ 0 := by
      intro h0; rw [denomStat_def, h0, mul_zero] at hdp; exact lt_irrefl 0 hdp
    exact (lse_sub_eq_div a W (renewalTime N · t) (Nat.ne_of_gt hN) hsum_ne).symm
  simpa using hsub0.add_const a

end Consistency

/-! ### 5. Proposition 3 & Theorem 1: asymptotic normality of `N A_N` and `N (â_N - a)` -/

section AsymptoticNormality

/-- **Proposition 3 (`\label{normalidad}`)**: asymptotic normality
`N * numStat N (obsCount α N) W (renewalTime N · t) →ᵈ gaussianReal 0 ⟨α³ / 3, _⟩` for `0 < α ≤ 1`.
-/
theorem tendstoInDistribution_mul_numStat_renewal
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {Z : Ω' → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hZ : HasLaw Z (gaussianReal 0 ⟨α ^ 3 / 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * numStat N (obsCount α N) W (renewalTime N · t) ω)
      atTop Z (fun _ ↦ P) P' := by
  let v₀ : ℝ≥0 := ⟨α ^ 3 / 3, by positivity⟩
  have hZ' : HasLaw Z (gaussianReal 0 v₀) P' := hZ
  have hclt := tendstoInDistribution_stoppedIncSum_of_tendsto_L2 hW
    (fun N ↦ aemeasurable_renewalGrid ht (m := obsCount α (N + 1)) (Nat.succ_pos N))
    (fun N ↦ ae_monotone_renewalGrid ht (m := obsCount α (N + 1)) (Nat.succ_pos N))
    (fun N ↦ measurable_renewalCoeff (obsCount α (N + 1)))
    (fun N ↦ indepFun_renewalGrid ht (m := obsCount α (N + 1)) hind (Nat.succ_pos N)) hZ'
    (fun N ↦ by
      simp_rw [stoppedIncBracket_renewalGrid]
      have hexp : (fun ω ↦ (bracketStat (obsCount α (N + 1))
          (renewalTime (N + 1) · t) ω - (v₀ : ℝ)) ^ 2) =
          fun ω ↦ bracketStat (obsCount α (N + 1)) (renewalTime (N + 1) · t) ω ^ 2 -
            2 * (α ^ 3 / 3) * bracketStat (obsCount α (N + 1)) (renewalTime (N + 1) · t) ω +
            (α ^ 3 / 3) ^ 2 := by
        ext ω
        change (bracketStat (obsCount α (N + 1)) (renewalTime (N + 1) · t) ω - α ^ 3 / 3) ^ 2 = _
        ring
      rw [hexp]
      exact ((integrable_sq_bracketStat_renewal ht (Nat.succ_pos N)).sub
        ((integrable_bracketStat_renewal ht (Nat.succ_pos N)).const_mul _)).add
        (integrable_const _))
    (by
      simp_rw [stoppedIncBracket_renewalGrid]
      exact (tendsto_add_atTop_iff_nat 1).mpr
        (integral_sq_bracketStat_sub_tendsto_zero_renewal ht hα0 hα1))
  have hcongr : TendstoInDistribution
      (fun N ω ↦ ((N + 1 : ℕ) : ℝ) * numStat (N + 1) (obsCount α (N + 1)) W
        (renewalTime (N + 1) · t) ω)
      atTop Z (fun _ ↦ P) P' := by
    refine hclt.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    exact stoppedIncSum_renewalGrid (Nat.succ_pos N) W t ω
  refine ⟨fun N ↦ ?_, hZ.aemeasurable, (tendsto_add_atTop_iff_nat 1).mp hcongr.tendsto⟩
  rcases N with _ | N
  · simp [aemeasurable_const]
  · exact hcongr.1 N

/-- **Theorem 1 (`\label{an_dn}`)**: asymptotic normality of the normalized least squares estimator
`N * (lse - a) →ᵈ gaussianReal 0 ⟨3 / α³, _⟩` under renewal sampling for `0 < α ≤ 1`. -/
theorem tendstoInDistribution_mul_lse_sub_renewal
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    (a : ℝ) {Z : Ω' → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hZ : HasLaw Z (gaussianReal 0 ⟨3 / α ^ 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * (lse (obsCount α N) (renewalTime N · t)
        (regObs a W (renewalTime N · t)) ω - a))
      atTop Z (fun _ ↦ P) P' := by
  let v₀ : ℝ≥0 := NNReal.mk (α ^ 3 / 3) (by positivity)
  have hnum_law := tendstoInDistribution_mul_numStat_renewal hW ht hind hα0 hα1
    (HasLaw.id (μ := gaussianReal 0 v₀))
  have hden_aem (N : ℕ) :
      AEMeasurable (fun ω ↦ denomStat N (obsCount α N) (renewalTime N · t) ω) P := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [aemeasurable_const]
    · simp_rw [denomStat_def]
      exact (Finset.aemeasurable_fun_sum _ fun _ _ ↦
        (NNReal.continuous_coe.measurable.comp_aemeasurable
          (ht.aemeasurable_renewalTime hN)).pow_const 2).const_mul _
  have hratio := tendstoInDistribution_div_of_ae_tendsto (by positivity : α ^ 3 / 3 ≠ 0)
    hnum_law hden_aem (denomStat_tendsto_ae_renewal ht hα0 hα1)
  have hlim_law : HasLaw (fun z : ℝ ↦ z / (α ^ 3 / 3))
      (gaussianReal 0 ⟨3 / α ^ 3, by positivity⟩) (gaussianReal 0 v₀) := by
    have h := gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 v₀)) (α ^ 3 / 3)
    have hv0 : v₀ / NNReal.mk ((α ^ 3 / 3) ^ 2) (sq_nonneg _) = ⟨3 / α ^ 3, by positivity⟩ := by
      apply Subtype.ext
      change ((v₀ / NNReal.mk ((α ^ 3 / 3) ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) = 3 / α ^ 3
      rw [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_mk]; field_simp
    rwa [zero_div, hv0] at h
  refine ⟨fun N ↦ ?_, hZ.aemeasurable, ?_⟩
  · rcases N with _ | N
    · simp [aemeasurable_const]
    · exact ((aemeasurable_lse_renewal hW ht (Nat.succ_pos N) a).sub_const a).const_mul _
  have hprob_eq : (⟨(gaussianReal 0 v₀).map (fun z : ℝ ↦ z / (α ^ 3 / 3)), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlim_law.map_eq.trans hZ.map_eq.symm)
  rw [← hprob_eq]
  refine hratio.tendsto.congr' ?_
  have hm_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ obsCount α N := by
    filter_upwards [(tendsto_obsCount_div hα0.le).eventually
        (lt_mem_nhds (by positivity : (0 : ℝ) < α)),
      eventually_ge_atTop 1] with N hdiv _
    by_contra hlt; have hm0 : obsCount α N = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_div] at hdiv; exact lt_irrefl 0 hdiv
  filter_upwards [hm_ge1, eventually_ge_atTop 1] with N hm1 hN
  refine Subtype.ext (Measure.map_congr ?_)
  filter_upwards [ht.ae_pos_increment hN le_rfl, ht.ae_renewalTime_coe hN (i := 1)] with ω hpos1 hτ1
  have hsum_ne : ∑ i ∈ Finset.range (obsCount α N), (renewalTime N (i + 1) t ω : ℝ) ^ 2 ≠ 0 := by
    have hterm : 0 < (renewalTime N (0 + 1) t ω : ℝ) ^ 2 := by
      rw [hτ1, Finset.sum_range_one]; exact sq_pos_of_pos hpos1
    have hle := Finset.single_le_sum (f := fun i ↦ (renewalTime N (i + 1) t ω : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hm1)
    linarith
  exact (mul_lse_sub_eq_div a W (renewalTime N · t) (Nat.ne_of_gt hN) hsum_ne).symm

end AsymptoticNormality

/-! ### 6. Step-integrand `L²` convergence and `O(1/√N)` 1-Wasserstein bound -/

section StepIntegrandAndWasserstein

/-- $L^2([0, 1] \times \Omega)$ convergence of the predictable step integrand `stepIntegrand` to
`s ↦ s` for `m N = obsCount 1 N` (`= N`) under renewal sampling (Section 4, Remark 1). -/
theorem integral_integral_sq_stepIntegrand_sub_tendsto_zero_renewal
    (ht : IsRenewalIncrements P t) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω,
        (∫ s in Set.Icc (0 : ℝ) 1,
          (stepIntegrand (obsCount 1 N) (renewalTime N · t) s ω - s) ^ 2) ∂P)
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have hbnd : ∀ᶠ N : ℕ in atTop,
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) 1,
        (stepIntegrand (obsCount 1 N) (renewalTime N · t) s ω - s) ^ 2) ∂P ≤
        1 / √(N : ℝ) + 12 / (N : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmN : obsCount 1 N = N := by simp [obsCount_def]
    simp_rw [hmN]
    have hstep_ind : ∀ (ω : Ω) (s : ℝ),
        stepIntegrand N (renewalTime N · t) s ω =
          ∑ i ∈ Finset.range N,
            Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
              (fun _ ↦ (renewalTime N (i + 1) t ω : ℝ)) s := by
      intro ω s
      rw [stepIntegrand_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hs : (renewalTime N i t ω : ℝ) < s ∧ s ≤ (renewalTime N (i + 1) t ω : ℝ) <;>
        simp [Set.indicator, Set.mem_Ioc, hs]
    have hpt_ae : ∀ᵐ ω ∂P,
        (∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) ≤
          |(renewalTime N N t ω : ℝ) - 1| +
            2 * ∑ i ∈ Finset.range N, t N (i + 1) ω ^ 3 := by
      filter_upwards [ht.ae_forall_renewalTime_coe hN,
        ht.ae_strictMono_renewalTime hN] with ω hcoe hmono
      have hdiff (i : ℕ) : (renewalTime N (i + 1) t ω : ℝ) - (renewalTime N i t ω : ℝ) =
          t N (i + 1) ω := by
        rw [hcoe (i + 1), hcoe i, Finset.sum_range_succ, add_sub_cancel_left]
      have hpos_inc (i : ℕ) : 0 ≤ t N (i + 1) ω := by
        rw [← hdiff i]; exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmono (Nat.lt_succ_self i)).le)
      have hstep_ae : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2 ≤
            Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1) (fun _ ↦ (1 : ℝ)) s +
              2 * ∑ i ∈ Finset.range N,
                Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                  (fun _ ↦ t N (i + 1) ω ^ 2) s := by
        intro s hs
        by_cases hgt : (renewalTime N N t ω : ℝ) < s
        · have hzero : stepIntegrand N (renewalTime N · t) s ω = 0 := by
            rw [hstep_ind]
            exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hmem ↦
              not_lt.mpr ((Set.mem_Ioc.mp hmem).2.trans (NNReal.coe_le_coe.mpr (hmono.monotone
                (Nat.succ_le_of_lt (Finset.mem_range.mp hi))))) hgt) _
          rw [hzero, zero_sub, neg_sq]
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N,
              Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                (fun _ ↦ t N (i + 1) ω ^ 2) s :=
            Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
          have hind1 : Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1)
              (fun _ ↦ (1 : ℝ)) s = 1 :=
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hgt, hs.2⟩) _
          rw [hind1]
          nlinarith [hs.1, hs.2]
        · push Not at hgt
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · have hzero : stepIntegrand N (renewalTime N · t) 0 ω = 0 := by
              rw [hstep_ind]
              exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hmem ↦
                not_lt.mpr (NNReal.coe_nonneg _) (Set.mem_Ioc.mp hmem).1) _
            rw [hzero]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow]
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N,
                Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                  (fun _ ↦ t N (i + 1) ω ^ 2) 0 :=
              Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            linarith [Set.indicator_nonneg (s := Set.Ioc (renewalTime N N t ω : ℝ) 1)
              (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) 0]
          · have hex_aux : ∀ k ≤ N, s ≤ (renewalTime N k t ω : ℝ) →
                ∃ i ∈ Finset.range k,
                  s ∈ Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ) := by
              intro k
              induction k with
              | zero => intro _ h0; simp [renewalTime_zero] at h0; linarith
              | succ k ih =>
                intro hkN hsk1
                by_cases hk : s ≤ (renewalTime N k t ω : ℝ)
                · obtain ⟨i, hi, hmem⟩ := ih (Nat.le_of_succ_le hkN) hk
                  exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hmem⟩
                · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ⟨not_le.mp hk, hsk1⟩⟩
            obtain ⟨i₀, hi₀, hmem₀⟩ := hex_aux N le_rfl hgt
            have hval : stepIntegrand N (renewalTime N · t) s ω =
                (renewalTime N (i₀ + 1) t ω : ℝ) := by
              rw [hstep_ind, Finset.sum_eq_single i₀]
              · exact Set.indicator_of_mem hmem₀ _
              · intro j _ hj
                refine Set.indicator_of_notMem (fun hmem ↦ hj ?_) _
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt'
                · have hle := NNReal.coe_le_coe.mpr (hmono.monotone (Nat.succ_le_of_lt hlt))
                  linarith [hmem₀.1, hmem.2]
                · have hle := NNReal.coe_le_coe.mpr (hmono.monotone (Nat.succ_le_of_lt hgt'))
                  linarith [hmem.1, hmem₀.2]
              · intro hnot; exact absurd hi₀ hnot
            rw [hval]
            have hdiff_le : |(renewalTime N (i₀ + 1) t ω : ℝ) - s| ≤ t N (i₀ + 1) ω := by
              rw [abs_of_nonneg (sub_nonneg.mpr hmem₀.2), ← hdiff i₀]
              linarith [hmem₀.1]
            have hterm_le : ((renewalTime N (i₀ + 1) t ω : ℝ) - s) ^ 2 ≤
                ∑ i ∈ Finset.range N,
                  Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                    (fun _ ↦ t N (i + 1) ω ^ 2) s := by
              calc ((renewalTime N (i₀ + 1) t ω : ℝ) - s) ^ 2
                  ≤ t N (i₀ + 1) ω ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
                _ = Set.indicator
                      (Set.Ioc (renewalTime N i₀ t ω : ℝ) (renewalTime N (i₀ + 1) t ω : ℝ))
                      (fun _ ↦ t N (i₀ + 1) ω ^ 2) s :=
                    (Set.indicator_of_mem hmem₀ (fun _ ↦ t N (i₀ + 1) ω ^ 2)).symm
                _ ≤ ∑ i ∈ Finset.range N,
                      Set.indicator
                        (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                        (fun _ ↦ t N (i + 1) ω ^ 2) s :=
                    Finset.single_le_sum (f := fun i ↦
                      Set.indicator
                        (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                        (fun _ ↦ t N (i + 1) ω ^ 2) s)
                      (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hi₀
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N,
                Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                  (fun _ ↦ t N (i + 1) ω ^ 2) s :=
              Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
            linarith [Set.indicator_nonneg (s := Set.Ioc (renewalTime N N t ω : ℝ) 1)
              (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) s]
      let R : ℝ → ℝ := fun s ↦
        Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1) (fun _ ↦ (1 : ℝ)) s +
          2 * ∑ i ∈ Finset.range N,
            Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
              (fun _ ↦ t N (i + 1) ω ^ 2) s
      have hR1 : IntegrableOn
          (Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1) (fun _ ↦ (1 : ℝ)))
          (Set.Icc (0 : ℝ) 1) :=
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc).integrableOn
      have hR2 : IntegrableOn (fun s ↦ 2 * ∑ i ∈ Finset.range N,
          Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
            (fun _ ↦ t N (i + 1) ω ^ 2) s) (Set.Icc (0 : ℝ) 1) :=
        (integrable_finsetSum _ fun i _ ↦
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
            measurableSet_Ioc).integrableOn).const_mul 2
      have hR_int : IntegrableOn R (Set.Icc (0 : ℝ) 1) := hR1.add hR2
      have hstep_meas :
          Measurable (fun s : ℝ ↦ (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) := by
        simp_rw [hstep_ind ω]
        refine ((Finset.measurable_sum _ fun i _ ↦
          measurable_const.indicator measurableSet_Ioc).sub measurable_id).pow_const 2
      have hint_step : IntegrableOn
          (fun s ↦ (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) (Set.Icc (0 : ℝ) 1) :=
        hR_int.mono' hstep_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hstep_ae s hs)
      have hmono_int : (∫ s in Set.Icc (0 : ℝ) 1,
          (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) ≤ ∫ s in Set.Icc (0 : ℝ) 1, R s :=
        setIntegral_mono_on hint_step hR_int measurableSet_Icc hstep_ae
      have hR_le : ∫ s in Set.Icc (0 : ℝ) 1, R s ≤
          |(renewalTime N N t ω : ℝ) - 1| +
            2 * ∑ i ∈ Finset.range N, t N (i + 1) ω ^ 3 := by
        dsimp only [R]
        rw [integral_add hR1 hR2]
        refine add_le_add ?_ ?_
        · have hle1 : (∫ s in Set.Icc (0 : ℝ) 1,
              Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1) (fun _ ↦ (1 : ℝ)) s) ≤
              ∫ s : ℝ, Set.indicator (Set.Ioc (renewalTime N N t ω : ℝ) 1) (fun _ ↦ (1 : ℝ)) s :=
            setIntegral_le_integral
              ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
                measurableSet_Ioc)
              (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          refine hle1.trans ?_
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
            Real.volume_Ioc, smul_eq_mul, mul_one]
          by_cases hle : (renewalTime N N t ω : ℝ) ≤ 1
          · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith
          · push Not at hle
            rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle.le), ENNReal.toReal_zero]
            exact abs_nonneg _
        · rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
              ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
                measurableSet_Ioc).integrableOn]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
          have hle_tot : (∫ s in Set.Icc (0 : ℝ) 1,
              Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                (fun _ ↦ t N (i + 1) ω ^ 2) s) ≤
              ∫ s : ℝ, Set.indicator
                (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
                (fun _ ↦ t N (i + 1) ω ^ 2) s :=
            setIntegral_le_integral
              ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
                measurableSet_Ioc)
              (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
          refine hle_tot.trans_eq ?_
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hdiff i, hpos_inc i]),
            smul_eq_mul, hdiff i]
          ring
      exact hmono_int.trans hR_le
    have hτN_int1 : Integrable (fun ω ↦ (renewalTime N N t ω : ℝ)) P :=
      (ht.memLp_renewalTime hN N 1).integrable le_rfl
    have hτN_int2 : Integrable (fun ω ↦ (renewalTime N N t ω : ℝ) ^ 2) P :=
      (memLp_two_iff_integrable_sq (NNReal.continuous_coe.measurable.comp_aemeasurable
        (ht.aemeasurable_renewalTime hN)).aestronglyMeasurable).mp (ht.memLp_renewalTime hN N 2)
    have hdiff_int : Integrable (fun ω ↦ (renewalTime N N t ω : ℝ) - 1) P :=
      hτN_int1.sub (integrable_const 1)
    have hdiff2_int : Integrable (fun ω ↦ ((renewalTime N N t ω : ℝ) - 1) ^ 2) P := by
      have hexp : (fun ω ↦ ((renewalTime N N t ω : ℝ) - 1) ^ 2) =
          fun ω ↦ (renewalTime N N t ω : ℝ) ^ 2 - 2 * (renewalTime N N t ω : ℝ) + 1 := by
        ext ω; ring
      rw [hexp]
      exact (hτN_int2.sub (hτN_int1.const_mul 2)).add (integrable_const 1)
    have hinc3_int (i : ℕ) : Integrable (fun ω ↦ t N (i + 1) ω ^ 3) P := by
      have hlaw := ht.hasLaw hN (Nat.succ_pos i)
      exact (integrable_map_measure (measurable_id.pow_const 3).aestronglyMeasurable
        hlaw.aemeasurable).mp (hlaw.map_eq ▸ integrable_pow_expMeasure hNpos 3)
    have hrhs_int : Integrable (fun ω ↦ |(renewalTime N N t ω : ℝ) - 1| +
        2 * ∑ i ∈ Finset.range N, t N (i + 1) ω ^ 3) P :=
      hdiff_int.abs.add ((integrable_finsetSum _ fun i _ ↦ hinc3_int i).const_mul 2)
    have hlhs_aem : AEMeasurable
        (fun ω ↦
          ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) P := by
      let F : (Fin (N + 1) → ℝ≥0) × ℝ → ℝ := fun p ↦
        ((∑ i ∈ (Finset.range N).attach,
          Set.indicator
            (Set.Ioc (p.1 ⟨i.1, Nat.lt_succ_of_lt (Finset.mem_range.mp i.2)⟩ : ℝ)
              (p.1 ⟨i.1 + 1, Nat.succ_lt_succ (Finset.mem_range.mp i.2)⟩ : ℝ))
            (fun _ ↦
              (p.1 ⟨i.1 + 1, Nat.succ_lt_succ (Finset.mem_range.mp i.2)⟩ : ℝ)) p.2) - p.2) ^ 2
      have hmeas_prod : Measurable F := by
        dsimp only [F]
        refine ((Finset.measurable_sum _ fun i _ ↦ ?_).sub measurable_snd).pow_const 2
        let i0 : Fin (N + 1) := ⟨i.1, Nat.lt_succ_of_lt (Finset.mem_range.mp i.2)⟩
        let i1 : Fin (N + 1) := ⟨i.1 + 1, Nat.succ_lt_succ (Finset.mem_range.mp i.2)⟩
        have hset : {p : (Fin (N + 1) → ℝ≥0) × ℝ |
            p.2 ∈ Set.Ioc (p.1 i0 : ℝ) (p.1 i1 : ℝ)} =
            {p | (p.1 i0 : ℝ) < p.2} ∩ {p | p.2 ≤ (p.1 i1 : ℝ)} := rfl
        have hm_set : MeasurableSet {p : (Fin (N + 1) → ℝ≥0) × ℝ |
            p.2 ∈ Set.Ioc (p.1 i0 : ℝ) (p.1 i1 : ℝ)} := by
          rw [hset]
          exact (measurableSet_lt (NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply i0).comp measurable_fst)) measurable_snd).inter
            (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply i1).comp measurable_fst)))
        have hind_eq : (fun p : (Fin (N + 1) → ℝ≥0) × ℝ ↦
            Set.indicator (Set.Ioc (p.1 i0 : ℝ) (p.1 i1 : ℝ)) (fun _ ↦ (p.1 i1 : ℝ)) p.2) =
            {p : (Fin (N + 1) → ℝ≥0) × ℝ |
              p.2 ∈ Set.Ioc (p.1 i0 : ℝ) (p.1 i1 : ℝ)}.indicator
              (fun p ↦ (p.1 i1 : ℝ)) := by
          ext p
          by_cases hp : p.2 ∈ Set.Ioc (p.1 i0 : ℝ) (p.1 i1 : ℝ)
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ _ from hp)]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ _ from hp)]
        rw [hind_eq]
        exact (NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply i1).comp measurable_fst)).indicator hm_set
      have hcomp :
          (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) =
          (fun g : Fin (N + 1) → ℝ≥0 ↦ ∫ s in Set.Icc (0 : ℝ) 1, F (g, s)) ∘
          renewalGrid N N t := by
        ext ω
        dsimp only [Function.comp_apply, F]
        congr 1 with s
        rw [hstep_ind]
        congr 2
        rw [← Finset.sum_attach (Finset.range N) (fun i ↦
          Set.indicator (Set.Ioc (renewalTime N i t ω : ℝ) (renewalTime N (i + 1) t ω : ℝ))
            (fun _ ↦ (renewalTime N (i + 1) t ω : ℝ)) s)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [renewalGrid_apply]
      rw [hcomp]
      exact (StronglyMeasurable.integral_prod_right'
        hmeas_prod.stronglyMeasurable).measurable.comp_aemeasurable
        (aemeasurable_renewalGrid ht hN)
    have hlhs_int : Integrable
        (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand N (renewalTime N · t) s ω - s) ^ 2) P :=
      hrhs_int.mono' hlhs_aem.aestronglyMeasurable (hpt_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        exact hω)
    refine (integral_mono_ae hlhs_int hrhs_int hpt_ae).trans ?_
    rw [integral_add hdiff_int.abs ((integrable_finsetSum _ fun i _ ↦ hinc3_int i).const_mul 2)]
    refine add_le_add ?_ ?_
    · let f : Ω → ℝ := fun ω ↦ (renewalTime N N t ω : ℝ) - 1
      let mf : ℝ := ∫ ω, |f ω| ∂P
      have hv : 0 ≤ ∫ ω, (|f ω| - mf) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have heq_v : ∫ ω, (|f ω| - mf) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - mf ^ 2 := by
        calc ∫ ω, (|f ω| - mf) ^ 2 ∂P
            = ∫ ω, (f ω ^ 2 - 2 * mf * |f ω| + mf ^ 2) ∂P :=
                integral_congr_ae (ae_of_all _ fun ω ↦ by nlinarith [sq_abs (f ω)])
          _ = (∫ ω, (f ω ^ 2 - 2 * mf * |f ω|) ∂P) + ∫ _ : Ω, (mf ^ 2) ∂P :=
                integral_add (hdiff2_int.sub (hdiff_int.abs.const_mul (2 * mf)))
                  (integrable_const _)
          _ = ((∫ ω, f ω ^ 2 ∂P) - 2 * mf * mf) + mf ^ 2 := by
                rw [integral_sub hdiff2_int (hdiff_int.abs.const_mul (2 * mf)),
                  integral_const_mul, integral_const, probReal_univ, one_smul]
          _ = (∫ ω, f ω ^ 2 ∂P) - mf ^ 2 := by ring
      have hvar_eq : ∫ ω, f ω ^ 2 ∂P = 1 / (N : ℝ) := by
        dsimp only [f]
        have hsub_int : Integrable (fun ω ↦ (renewalTime N N t ω : ℝ) ^ 2 -
            2 * (renewalTime N N t ω : ℝ)) P :=
          hτN_int2.sub (hτN_int1.const_mul 2)
        rw [show (fun ω ↦ ((renewalTime N N t ω : ℝ) - 1) ^ 2) =
              fun ω ↦ ((renewalTime N N t ω : ℝ) ^ 2 - 2 * (renewalTime N N t ω : ℝ)) + 1 from
              by ext ω; ring,
          integral_add hsub_int (integrable_const 1),
          integral_sub hτN_int2 (hτN_int1.const_mul 2), integral_const_mul,
          integral_const, probReal_univ, one_smul,
          show (fun ω ↦ (renewalTime N N t ω : ℝ)) = fun ω ↦ (renewalTime N N t ω : ℝ) ^ 1 from
            by ext ω; rw [pow_one],
          integral_pow_renewalTime_eq ht hN hN 2, integral_pow_renewalTime_eq ht hN hN 1]
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, add_zero, one_mul]
        push_cast
        field_simp [hNpos.ne']
        ring
      have hsq_le : mf ^ 2 ≤ 1 / (N : ℝ) := by linarith
      exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
        (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    · rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hinc3_int i]
      have hinc3_eq : ∑ i ∈ Finset.range N, ∫ ω, t N (i + 1) ω ^ 3 ∂P = 6 / (N : ℝ) ^ 2 := by
        have hterm (i : ℕ) : ∫ ω, t N (i + 1) ω ^ 3 ∂P = 6 / (N : ℝ) ^ 3 := by
          have hlaw := ht.hasLaw hN (Nat.succ_pos i)
          rw [← integral_map (f := fun x : ℝ ↦ x ^ 3) hlaw.aemeasurable
            (measurable_id.pow_const 3).aestronglyMeasurable, hlaw.map_eq,
            integral_pow_expMeasure hNpos 3]
          norm_num [Nat.factorial]
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hNpos.ne']
      rw [hinc3_eq]; exact le_of_eq (by ring)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ) + 12 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsqrt_inv : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hsqrt_inv.add ((hinv.pow 2).const_mul 12)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) hbnd hlim_rhs

/-- Exact Gaussian scale-mixture representation of `N * numStat N m W (renewalTime N · t)` under
renewal sampling for `1 ≤ N`. -/
theorem map_mul_numStat_eq_gaussianScaleMixture_renewal
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    P.map (fun ω ↦ (N : ℝ) * numStat N m W (renewalTime N · t) ω) =
      gaussianScaleMixture (P.map (fun ω ↦ √(bracketStat m (renewalTime N · t) ω))) := by
  simp_rw [← stoppedIncSum_renewalGrid hN W t, ← stoppedIncBracket_renewalGrid N m t]
  exact map_stoppedIncSum_eq_gaussianScaleMixture hW (aemeasurable_renewalGrid ht hN)
    (ae_monotone_renewalGrid ht hN) (measurable_renewalCoeff m)
    (indepFun_renewalGrid ht hind hN)

/-- Quantitative 1-Wasserstein distance bound (`O(1 / √N)`) between `N * numStat N (obsCount 1 N)`
and `N(0, 1 / 3)` under renewal sampling (`IsRenewalIncrements`), proved via the Gaussian
scale-mixture representation and `integral_sq_bracketStat_sub_le_renewal`. -/
theorem exists_const_abs_integral_sub_gaussian_le_renewal
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ}
    (hW : IsBrownianReal W P) (ht : IsRenewalIncrements P t)
    (hind : ∀ N : ℕ, 1 ≤ N → IndepFun (fun ω j ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P)
    (hZ : HasLaw Z (gaussianReal 0 (1 / 3)) P') :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N → ∀ (h : ℝ → ℝ), LipschitzWith 1 h →
      |∫ ω, h ((N : ℝ) * numStat N (obsCount 1 N) W (renewalTime N · t) ω) ∂P -
        ∫ ω', h (Z ω') ∂P'| ≤ C / √(N : ℝ) := by
  have _ : IsProbabilityMeasure P := ht.isProbabilityMeasure
  have _ : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  obtain ⟨C₀, hC₀0, hC₀⟩ := integral_sq_bracketStat_sub_le_renewal ht zero_lt_one le_rfl
  let σ₀ : ℝ := √(1 / 3)
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨σ₀⁻¹ * √C₀ * √(2 / π), by positivity, fun N hN h hh ↦ ?_⟩
  let m := obsCount 1 N
  let S : Ω → ℝ := fun ω ↦ (N : ℝ) * numStat N m W (renewalTime N · t) ω
  let Q : Ω → ℝ := fun ω ↦ bracketStat m (renewalTime N · t) ω
  let σ : Ω → ℝ := fun ω ↦ √(Q ω)
  let μN : Measure ℝ := P.map σ
  have hQ_aem : AEMeasurable Q P := aemeasurable_bracketStat_renewal ht hN
  have hσ_aem : AEMeasurable σ P := Real.continuous_sqrt.measurable.comp_aemeasurable hQ_aem
  have hh_meas : Measurable h := hh.continuous.measurable
  have hh_abs (x : ℝ) : |h x| ≤ |h 0| + |x| := by
    have hlip : |h x - h 0| ≤ |x| := by simpa [Real.dist_eq] using hh.dist_le_mul x 0
    linarith [abs_sub_abs_le_abs_sub (h x) (h 0)]
  have hZ_int : Integrable (fun ω' ↦ h (Z ω')) P' :=
    (integrable_map_measure hh_meas.aestronglyMeasurable hZ.aemeasurable).mp <| hZ.map_eq.symm ▸
      ((integrable_const _).add (TauCeti.Probability.integrable_abs_gaussianReal 0 _)).mono'
        hh_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hh_abs x)
  have hS_mem2 : MemLp S 2 P := by
    have heq : S = stoppedIncSum m (renewalCoeff m) W (renewalGrid N m t) :=
      funext fun ω ↦ (stoppedIncSum_renewalGrid hN W t ω).symm
    rw [heq]
    exact memLp_two_stoppedIncSum hW (aemeasurable_renewalGrid ht hN)
      (ae_monotone_renewalGrid ht hN) (measurable_renewalCoeff m)
      (indepFun_renewalGrid ht hind hN) (by
        simpa only [stoppedIncBracket_renewalGrid] using integrable_bracketStat_renewal ht hN)
  have hS_aem : AEMeasurable S P := hS_mem2.aestronglyMeasurable.aemeasurable
  have hS_int : Integrable (fun ω ↦ h (S ω)) P :=
    ((integrable_const _).add (hS_mem2.integrable one_le_two).norm).mono'
      (hh_meas.comp_aemeasurable hS_aem).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh_abs (S ω))
  have hmap_S : P.map S = (μN.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← gaussianScaleMixture_eq_map_mul]
    exact map_mul_numStat_eq_gaussianScaleMixture_renewal hW ht hind hN m
  have hS_prod : ∫ ω, h (S ω) ∂P =
      ∫ p : ℝ × ℝ, h (p.1 * p.2) ∂(μN.prod (gaussianReal 0 1)) := by
    rw [← integral_map hS_aem hh_meas.aestronglyMeasurable, hmap_S,
      integral_map (by fun_prop) hh_meas.aestronglyMeasurable]
  have hmap_Z : P'.map Z = (gaussianReal 0 1).map (fun z : ℝ ↦ σ₀ * z) := by
    rw [hZ.map_eq, gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [σ₀]
  have hh_prod1 : Integrable (fun p : ℝ × ℝ ↦ h (p.1 * p.2)) (μN.prod (gaussianReal 0 1)) :=
    (integrable_map_measure hh_meas.aestronglyMeasurable (by fun_prop)).mp <|
      hmap_S ▸ (integrable_map_measure hh_meas.aestronglyMeasurable hS_aem).mpr hS_int
  have hh_prod2 : Integrable (fun p : ℝ × ℝ ↦ h (σ₀ * p.2)) (μN.prod (gaussianReal 0 1)) :=
    ((integrable_map_measure hh_meas.aestronglyMeasurable (by fun_prop)).mp <|
      hmap_Z ▸ (integrable_map_measure hh_meas.aestronglyMeasurable hZ.aemeasurable).mpr
        hZ_int).comp_snd μN
  have hZ_prod : ∫ ω', h (Z ω') ∂P' =
      ∫ p : ℝ × ℝ, h (σ₀ * p.2) ∂(μN.prod (gaussianReal 0 1)) := by
    rw [← integral_map hZ.aemeasurable hh_meas.aestronglyMeasurable, hmap_Z,
      integral_map (by fun_prop) hh_meas.aestronglyMeasurable,
      ← one_smul ℝ (∫ z : ℝ, h (σ₀ * z) ∂gaussianReal 0 1), ← probReal_univ (μ := μN),
      ← integral_fun_snd (μ := μN) (ν := gaussianReal 0 1) (fun z ↦ h (σ₀ * z))]
  have hQ_nn : ∀ᵐ ω ∂P, 0 ≤ Q ω := by
    filter_upwards [ht.ae_strictMono_renewalTime hN] with ω hmono
    dsimp only [Q]; rw [bracketStat_def]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmono (Nat.lt_succ_self i)).le))
  have hQ_int := integrable_bracketStat_renewal ht (m := m) hN
  have hQ2_int := integrable_sq_bracketStat_renewal ht (m := m) hN
  have hdiff_int : Integrable (fun ω ↦ Q ω - 1 / 3) P := hQ_int.sub (integrable_const _)
  have hdiff2_int : Integrable (fun ω ↦ (Q ω - 1 / 3) ^ 2) P := by
    have hexp : (fun ω ↦ (Q ω - 1 / 3) ^ 2) =
        fun ω ↦ Q ω ^ 2 - 2 * (1 / 3) * Q ω + (1 / 3) ^ 2 := by
      ext ω; ring
    rw [hexp]; exact ((hQ2_int.sub (hQ_int.const_mul _)).add (integrable_const _))
  have h_sqrt_est : ∀ᵐ ω ∂P, |√(Q ω) - σ₀| ≤ σ₀⁻¹ * |Q ω - 1 / 3| := by
    filter_upwards [hQ_nn] with ω hQnn
    have hsum_ge : σ₀ ≤ √(Q ω) + σ₀ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hprod : |√(Q ω) - σ₀| * (√(Q ω) + σ₀) = |Q ω - 1 / 3| := by
      rw [← abs_of_pos (lt_of_lt_of_le hσ₀_pos hsum_ge), ← abs_mul]
      congr 1
      have hsq : √(Q ω) * √(Q ω) = Q ω := Real.mul_self_sqrt hQnn
      have hsq0 : σ₀ * σ₀ = 1 / 3 := Real.mul_self_sqrt (by norm_num)
      linarith [show (√(Q ω) - σ₀) * (√(Q ω) + σ₀) = √(Q ω) * √(Q ω) - σ₀ * σ₀ by ring]
    exact ((le_div_iff₀ hσ₀_pos).mpr
      ((mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans_eq hprod)).trans_eq
      (div_eq_inv_mul _ _)
  have hdiff_μN : Integrable (fun t : ℝ ↦ |t - σ₀|) μN := by
    rw [integrable_map_measure (by fun_prop) hσ_aem]
    refine (hdiff_int.abs.const_mul σ₀⁻¹).mono'
      ((continuous_abs.comp (continuous_sub_right σ₀)).measurable.comp_aemeasurable
        hσ_aem).aestronglyMeasurable
      (h_sqrt_est.mono fun ω hω ↦ by
        simp only [Function.comp_apply, Real.norm_of_nonneg (abs_nonneg _)]; exact hω)
  have hcs : ∫ ω, |Q ω - 1 / 3| ∂P ≤ √C₀ / √(N : ℝ) := by
    let f : Ω → ℝ := fun ω ↦ Q ω - 1 / 3
    let mf : ℝ := ∫ ω, |f ω| ∂P
    have hv : 0 ≤ ∫ ω, (|f ω| - mf) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq_v : ∫ ω, (|f ω| - mf) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - mf ^ 2 := by
      calc ∫ ω, (|f ω| - mf) ^ 2 ∂P
          = ∫ ω, (f ω ^ 2 - 2 * mf * |f ω| + mf ^ 2) ∂P :=
              integral_congr_ae (ae_of_all _ fun ω ↦ by nlinarith [sq_abs (f ω)])
        _ = (∫ ω, (f ω ^ 2 - 2 * mf * |f ω|) ∂P) + ∫ _ : Ω, (mf ^ 2) ∂P :=
              integral_add (hdiff2_int.sub (hdiff_int.abs.const_mul (2 * mf))) (integrable_const _)
        _ = ((∫ ω, f ω ^ 2 ∂P) - 2 * mf * mf) + mf ^ 2 := by
              rw [integral_sub hdiff2_int (hdiff_int.abs.const_mul (2 * mf)),
                integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = (∫ ω, f ω ^ 2 ∂P) - mf ^ 2 := by ring
    have hsq_le : mf ^ 2 ≤ C₀ / (N : ℝ) := by linarith [hC₀ N hN]
    exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_div hC₀0 _)
  have h_int_Q_le : ∫ t, |t - σ₀| ∂μN ≤ σ₀⁻¹ * (√C₀ / √(N : ℝ)) := by
    rw [integral_map hσ_aem (by fun_prop)]
    refine (integral_mono_ae ((integrable_map_measure (by fun_prop) hσ_aem).mp hdiff_μN)
      (hdiff_int.abs.const_mul σ₀⁻¹) h_sqrt_est).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hσ₀_pos.le)
  calc |∫ ω, h (S ω) ∂P - ∫ ω', h (Z ω') ∂P'|
      = |∫ p : ℝ × ℝ, (h (p.1 * p.2) - h (σ₀ * p.2)) ∂(μN.prod (gaussianReal 0 1))| := by
        rw [hS_prod, hZ_prod, ← integral_sub hh_prod1 hh_prod2]
    _ ≤ ∫ p : ℝ × ℝ, |h (p.1 * p.2) - h (σ₀ * p.2)| ∂(μN.prod (gaussianReal 0 1)) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun p : ℝ × ℝ ↦ h (p.1 * p.2) - h (σ₀ * p.2))
    _ ≤ ∫ p : ℝ × ℝ, |p.1 - σ₀| * |p.2| ∂(μN.prod (gaussianReal 0 1)) := by
        refine integral_mono (hh_prod1.sub hh_prod2).norm
          (hdiff_μN.mul_prod (TauCeti.Probability.integrable_abs_gaussianReal 0 1)) fun p ↦ ?_
        have hlip : |h (p.1 * p.2) - h (σ₀ * p.2)| ≤ |p.1 * p.2 - σ₀ * p.2| := by
          simpa [Real.dist_eq] using hh.dist_le_mul (p.1 * p.2) (σ₀ * p.2)
        rwa [← sub_mul, abs_mul] at hlip
    _ = (∫ t, |t - σ₀| ∂μN) * (∫ z, |z| ∂(gaussianReal 0 1)) :=
        integral_prod_mul (fun t ↦ |t - σ₀|) (fun z ↦ |z|)
    _ ≤ (σ₀⁻¹ * (√C₀ / √(N : ℝ))) * √(2 / π) := by
        rw [show ∫ z, |z| ∂(gaussianReal 0 1) = √(2 / π) from by
          simpa using TauCeti.Probability.integral_abs_gaussianReal 1]
        exact mul_le_mul_of_nonneg_right h_int_Q_le (Real.sqrt_nonneg _)
    _ = (σ₀⁻¹ * √C₀ * √(2 / π)) / √(N : ℝ) := by ring

end StepIntegrandAndWasserstein

end Papers.arxiv_2012_08966

end
