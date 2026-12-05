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
import Papers.arxiv_2012_08966.JitteredBracket
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Jittered Sampling Asymptotics for Brownian Regression LSE (`arXiv:2012.08966`)

Formalizes all jittered sampling results from `arXiv:2012.08966` (`RandomTimes-ARXIV.tex`):
observation-window exit probabilities, almost-sure denominator convergence, exact expectations
and $O(1/N^2)$ $L^2$ convergence of the conditional bracket, second- and fourth-moment bounds on
the numerator statistic, strong consistency and asymptotic normality of the LSE, $L^2([0, 1] \times
\Omega)$ step-integrand convergence, and a repaired 1-Wasserstein bound to the Gaussian limit.

## Main declarations

- Section 2.2 (`\label{sec22}`): `measure_jitteredTime_pred_gt_one_eq_zero`,
  `measureReal_jitteredTime_pred_gt_one_eq_zero`, `measure_jitteredTime_gt_one_eq_half`.
- Denominator limit (`\label{pp1}`): `denomStat_tendsto_ae_jittered_of_tendsto`,
  `denomStat_tendsto_ae_jittered`, `denomStat_tendsto_ae_jittered_pred`.
- Bracket expectation, rate, and $L^2$ limit (`\label{L2-conv}`):
  `integral_bracketStat_eq_jittered`, `exists_const_integral_sq_bracketStat_sub_le_jittered`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered_pred`,
  `exists_const_integral_sq_bracketStat_sub_one_third_le_jittered`,
  `exists_const_integral_sq_bracketStat_sub_one_third_le_jittered_pred`.
- Numerator $L^2$ limit (`\label{ll1}`): `integral_sq_mul_numStat_eq_integral_bracketStat_jittered`,
  `integral_sq_mul_numStat_tendsto_jittered`, `integral_sq_mul_numStat_tendsto_jittered_pred`.
- $L^4$ bound and consistency (Section 4): `integral_pow_four_numStat_le_jittered`,
  `ae_tendsto_numStat_jittered`, `ae_tendsto_lse_jittered`, `ae_tendsto_lse_jittered_pred`.
- Asymptotic normality (`\label{normalidad}`, `\label{an_dn}`):
  `tendstoInDistribution_mul_numStat_jittered`, `tendstoInDistribution_mul_numStat_jittered_pred`,
  `tendstoInDistribution_mul_lse_sub_jittered`, `tendstoInDistribution_mul_lse_sub_jittered_pred`.
- Step integrand & 1-Wasserstein bound (Remark, `\label{6d-1}`):
  `integral_integral_sq_stepIntegrand_sub_tendsto_zero_jittered`,
  `map_mul_numStat_eq_gaussianScaleMixture_jittered`,
  `exists_const_abs_integral_sub_gaussian_le_jittered`.

## Source correspondence

`RandomTimes-ARXIV.tex`:
- `\label{sec22}`: `measure_jitteredTime_pred_gt_one_eq_zero`,
  `measureReal_jitteredTime_pred_gt_one_eq_zero`, `measure_jitteredTime_gt_one_eq_half`.
- `\label{pp1}`: `denomStat_tendsto_ae_jittered_of_tendsto`, `denomStat_tendsto_ae_jittered`,
  `denomStat_tendsto_ae_jittered_pred`.
- `\label{L2-conv}`, `\label{q3}`, `\label{q4}`, `\label{q9}`: `integral_bracketStat_eq_jittered`,
  `exists_const_integral_sq_bracketStat_sub_le_jittered`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered`,
  `integral_sq_bracketStat_sub_tendsto_zero_jittered_pred`,
  `exists_const_integral_sq_bracketStat_sub_one_third_le_jittered`.
- `\label{ll1}`, `\label{JS-E2}`, `\label{JS-E7}`, `\label{JS-E9}`:
  `integral_sq_mul_numStat_eq_integral_bracketStat_jittered`,
  `integral_sq_mul_numStat_tendsto_jittered`, `integral_sq_mul_numStat_tendsto_jittered_pred`.
- Section 4, `\label{normalidad}`, `\label{an_dn}`: `integral_pow_four_numStat_le_jittered`,
  `ae_tendsto_numStat_jittered`, `ae_tendsto_lse_jittered`, `ae_tendsto_lse_jittered_pred`,
  `tendstoInDistribution_mul_numStat_jittered`, `tendstoInDistribution_mul_numStat_jittered_pred`,
  `tendstoInDistribution_mul_lse_sub_jittered`, `tendstoInDistribution_mul_lse_sub_jittered_pred`.
- Remark & `\label{6d-1}`: `integral_integral_sq_stepIntegrand_sub_tendsto_zero_jittered`,
  `map_mul_numStat_eq_gaussianScaleMixture_jittered`,
  `exists_const_abs_integral_sub_gaussian_le_jittered`.

## Formalization notes

Formalization notes regarding statement discrepancies in `RandomTimes-ARXIV.tex`:
- `\label{L2-conv}` states $Q_N \to 1/3$ in $L^2$ without noting $\alpha = 1$; for general
  $0 < \alpha \le 1$, the limit is $\alpha^3 / 3$
  (`integral_sq_bracketStat_sub_tendsto_zero_jittered`).
- `\label{JS-E9}` writes $c_1 / (N - 1)^4$ for the remainder sum instead of $c_1 (N - 1) / N^5$
  (`integral_bracketStat_eq_jittered`, `integral_sq_mul_numStat_eq_integral_bracketStat_jittered`).
- `\label{6d-1}` treats $N A_N$ as Gaussian; in fact $N A_N$ is a Gaussian scale mixture
  (`map_mul_numStat_eq_gaussianScaleMixture_jittered`), and the $O(1/N)$ 1-Wasserstein bound
  (`exists_const_abs_integral_sub_gaussian_le_jittered`) holds via the mixture representation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {ν : ℕ → ℕ → Ω → ℝ} {c₁ : ℝ}

/-! ### 1. Observation-window exit probabilities -/

section ExitProbabilities

/-- For `N ≥ 2`, the penultimate jittered time `jitteredTime N (N - 1) ν` exceeds `1` with
probability `0`. -/
theorem measure_jitteredTime_pred_gt_one_eq_zero (hν : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 2 ≤ N) :
    P {ω | 1 < (jitteredTime N (N - 1) ν ω : ℝ)} = 0 :=
  measure_mono_null (fun _ hω ↦ not_lt.mpr (le_of_lt hω))
    (ae_iff.mp (hν.ae_jitteredTime_lt_one (by omega) (by omega)))

/-- `Measure.real` form of `measure_jitteredTime_pred_gt_one_eq_zero`: for `N ≥ 2`,
`P.real {ω | 1 < (jitteredTime N (N - 1) ν ω : ℝ)} = 0`. -/
theorem measureReal_jitteredTime_pred_gt_one_eq_zero (hν : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 2 ≤ N) :
    P.real {ω | 1 < (jitteredTime N (N - 1) ν ω : ℝ)} = 0 := by
  rw [measureReal_def, measure_jitteredTime_pred_gt_one_eq_zero hν hN, ENNReal.toReal_zero]

/-- For `N ≥ 1`, the final jittered time `jitteredTime N N ν` exceeds `1` with probability `1 / 2`.
-/
theorem measure_jitteredTime_gt_one_eq_half (hν : IsJitteredNoise P ν c₁) {N : ℕ} (hN : 1 ≤ N) :
    P.real {ω | 1 < (jitteredTime N N ν ω : ℝ)} = 1 / 2 := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hset : {ω | 1 < (jitteredTime N N ν ω : ℝ)} = (ν N N) ⁻¹' Set.Ioi 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      jitteredTime_of_ne_zero (Nat.ne_of_gt hN), div_self hNr]
    by_cases hpos : 0 ≤ 1 + ν N N ω
    · rw [Real.coe_toNNReal _ hpos]; constructor <;> intro h <;> linarith
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge hpos), NNReal.coe_zero]
      constructor <;> intro h <;> linarith
  have hX_aem : AEMeasurable (ν N N) P := hν.aemeasurable_noise hN hN le_rfl
  let μ : Measure ℝ := P.map (ν N N)
  have hIio : μ (Set.Iio 0) = μ (Set.Ioi 0) := by
    calc μ (Set.Iio 0) = μ (Neg.neg ⁻¹' Set.Ioi 0) := by congr 1; ext x; simp
      _ = (μ.map Neg.neg) (Set.Ioi 0) := (Measure.map_apply measurable_neg measurableSet_Ioi).symm
      _ = μ (Set.Ioi 0) := by rw [hν.map_neg_eq hN hN le_rfl]
  have hzero : μ {0} = 0 :=
    (hν.hasPDF_noise hN hN le_rfl).absolutelyContinuous (measure_singleton 0)
  have hpart : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi 0 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      Set.mem_univ, iff_true]
    rcases lt_trichotomy x 0 with h | rfl | h <;> [simp [h]; simp; simp [h]]
  have hsum : μ (Set.Iio 0) + μ {0} + μ (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iio.mp h1).ne
        (Set.mem_singleton_iff.mp h2)) (measurableSet_singleton 0),
      ← measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact (Set.mem_Iio.mp h1).asymm (Set.mem_Ioi.mp h2)
        · exact (Set.mem_singleton_iff.mp h1).symm.not_lt (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
      hpart, measure_univ]
  rw [hIio, hzero, add_zero, ← two_mul] at hsum
  have hIoi_enn : μ (Set.Ioi 0) = 2⁻¹ := by
    have hmul := congrArg ((2⁻¹ : ℝ≥0∞) * ·) hsum
    rwa [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul, mul_one] at hmul
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hX_aem measurableSet_Ioi]
  change (μ (Set.Ioi 0)).toReal = 1 / 2
  rw [hIoi_enn, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

end ExitProbabilities

/-! ### 2. Almost-sure convergence of the denominator statistic -/

section DenominatorLimit

/-- Almost-sure convergence of `denomStat N (m N) (jitteredTime N · ν)` to `α³ / 3` whenever
`m N ≤ N` and `m N / N → α`. -/
theorem denomStat_tendsto_ae_jittered_of_tendsto (hν : IsJitteredNoise P ν c₁) {m : ℕ → ℕ} {α : ℝ}
    (hm : ∀ N, m N ≤ N) (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ denomStat N (m N) (jitteredTime N · ν) ω) atTop
      (𝓝 (α ^ 3 / 3)) := by
  have hlim_det := tendsto_sum_sq_div_cube_of_tendsto hm_tendsto
  have hinv2 : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  filter_upwards [ae_forall_jitteredNoise_props hν] with ω hω
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖denomStat N (m N) (jitteredTime N · ν) ω -
        (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3‖ ≤ 2 / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have heq_det : (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 =
        (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (m N), (((i : ℝ) + 1) / N) ^ 2 := by
      simp only [div_pow, ← Finset.sum_div]; ring
    rw [Real.norm_eq_abs, denomStat_def, heq_det, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have hterm : ∀ i ∈ Finset.range (m N),
        |(jitteredTime N (i + 1) ν ω : ℝ) ^ 2 - (((i : ℝ) + 1) / N) ^ 2| ≤ 2 / (N : ℝ) := by
      intro i hi; have hiN : i + 1 ≤ N := (Finset.mem_range.mp hi).trans_le (hm N)
      obtain ⟨hIcc, hcoe⟩ := hω N hN (i + 1) (Nat.succ_pos i) hiN
      push_cast at hcoe
      have hν_abs : |ν N (i + 1) ω| ≤ 1 / (2 * (N : ℝ)) := abs_le.mpr hIcc
      have h2_le : |((i : ℝ) + 1) / N| ≤ 1 :=
        abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ ((i : ℝ) + 1) / N by positivity],
          (div_le_one hNpos).mpr (by exact_mod_cast hiN)⟩
      have h3 : 1 / (2 * (N : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
      have hsum_abs : |(jitteredTime N (i + 1) ν ω : ℝ) + ((i : ℝ) + 1) / N| ≤ 4 := by
        rw [hcoe, show ((i : ℝ) + 1) / N + ν N (i + 1) ω + ((i : ℝ) + 1) / N =
            2 * (((i : ℝ) + 1) / N) + ν N (i + 1) ω by ring]
        have htri := abs_add_le (2 * (((i : ℝ) + 1) / N)) (ν N (i + 1) ω)
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri; linarith
      rw [show (jitteredTime N (i + 1) ν ω : ℝ) ^ 2 - (((i : ℝ) + 1) / N) ^ 2 =
          ν N (i + 1) ω * ((jitteredTime N (i + 1) ν ω : ℝ) + ((i : ℝ) + 1) / N) by
          rw [hcoe]; ring, abs_mul]
      calc |ν N (i + 1) ω| * |(jitteredTime N (i + 1) ν ω : ℝ) + ((i : ℝ) + 1) / N|
          ≤ (1 / (2 * (N : ℝ))) * 4 := mul_le_mul hν_abs hsum_abs (abs_nonneg _) (by positivity)
        _ = 2 / (N : ℝ) := by ring
    calc (N : ℝ)⁻¹ * |∑ i ∈ Finset.range (m N),
            ((jitteredTime N (i + 1) ν ω : ℝ) ^ 2 - (((i : ℝ) + 1) / N) ^ 2)|
        ≤ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range (m N),
            |(jitteredTime N (i + 1) ν ω : ℝ) ^ 2 - (((i : ℝ) + 1) / N) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ Finset.range (m N), (2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hNpos.le)
      _ = ((m N : ℝ) / (N : ℝ)) * (2 / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 2 / (N : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right
            ((div_le_one hNpos).mpr (by exact_mod_cast hm N)) (by positivity : 0 ≤ 2 / (N : ℝ))
  simpa using (squeeze_zero_norm' hbound hinv2).add hlim_det

/-- Almost-sure convergence of `denomStat N (obsCount α N) (jitteredTime N · ν)` to `α³ / 3`
for `0 < α ≤ 1`. -/
theorem denomStat_tendsto_ae_jittered (hν : IsJitteredNoise P ν c₁) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ denomStat N (obsCount α N) (jitteredTime N · ν) ω) atTop
      (𝓝 (α ^ 3 / 3)) :=
  denomStat_tendsto_ae_jittered_of_tendsto hν (obsCount_le_self hα1) (tendsto_obsCount_div hα0.le)

/-- Almost-sure convergence of `denomStat N (N - 1) (jitteredTime N · ν)` to `1 / 3`. -/
theorem denomStat_tendsto_ae_jittered_pred (hν : IsJitteredNoise P ν c₁) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ denomStat N (N - 1) (jitteredTime N · ν) ω) atTop
      (𝓝 (1 / 3 : ℝ)) := by
  simpa using denomStat_tendsto_ae_jittered_of_tendsto hν (fun N ↦ Nat.sub_le N 1)
    tendsto_sub_one_div

end DenominatorLimit

/-! ### 3. Exact bracket expectation, quantitative rate, and `L²` convergence -/

section BracketL2

/-- Exact expectation of the jittered bracket statistic `bracketStat m (jitteredTime N · ν)` for
`1 ≤ N` and `m ≤ N`. -/
theorem integral_bracketStat_eq_jittered (hν : IsJitteredNoise P ν c₁) {N m : ℕ} (hN : 1 ≤ N)
    (hm : m ≤ N) :
    ∫ ω, bracketStat m (jitteredTime N · ν) ω ∂P =
      (∑ i ∈ Finset.range m, (((i : ℝ) + 1) ^ 2 + 2 * ((i : ℝ) + 1) * c₁ + c₁)) /
        (N : ℝ) ^ 3 := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  rw [integral_congr_ae (ae_bracketStat_eq_scaled hν hN hm), integral_div,
    integral_finsetSum _ fun j hj ↦ integrable_scaled_bracket_term hν hN hm hj]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦
    integral_bracketStat_term_eq hν hN ((Finset.mem_range.mp hj).trans_le hm)

/-- Quantitative $O(1 / N^2)$ bound for the mean squared deviation of `bracketStat (m N)` from its
deterministic grid approximation `(∑ i ∈ Finset.range (m N), (i + 1)²) / N³` whenever `m N ≤ N`.
-/
theorem exists_const_integral_sq_bracketStat_sub_le_jittered (hν : IsJitteredNoise P ν c₁)
    {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (bracketStat (m N) (jitteredTime N · ν) ω -
        (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3) ^ 2 ∂P ≤
          C / (N : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine ⟨16, by norm_num, fun N hN ↦ ?_⟩
  have h := (integral_sq_sub_le_of_ae_abs_le
    (aemeasurable_bracketStat_jittered hν (hm N)) (ae_abs_bracketStat_sub_det_le hν hN (hm N))).2
  rwa [show (4 / (N : ℝ)) ^ 2 = 16 / (N : ℝ) ^ 2 by ring] at h

/-- $L^2(P)$ convergence of `bracketStat (m N) (jitteredTime N · ν)` to `α³ / 3` whenever
`m N ≤ N` and `m N / N → α`. -/
theorem integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto (hν : IsJitteredNoise P ν c₁)
    {m : ℕ → ℕ} {α : ℝ} (hm : ∀ N, m N ≤ N)
    (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (bracketStat (m N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := exists_const_integral_sq_bracketStat_sub_le_jittered hν hm
  let D : ℕ → ℝ := fun N ↦ (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3
  have hD_lim : Tendsto (fun N : ℕ ↦ 2 * (D N - α ^ 3 / 3) ^ 2) atTop (𝓝 0) := by
    have h := (((tendsto_sum_sq_div_cube_of_tendsto hm_tendsto).sub_const
      (α ^ 3 / 3)).pow 2).const_mul 2
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at h; exact h
  have hC_lim : Tendsto (fun N : ℕ ↦ 2 * (C / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
    simpa [div_eq_mul_inv] using (hinv2.const_mul C).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_) (by simpa using hC_lim.add hD_lim)
  have h1_int := (integral_sq_sub_le_of_ae_abs_le
    (aemeasurable_bracketStat_jittered hν (hm N)) (ae_abs_bracketStat_sub_det_le hν hN (hm N))).1
  have h2_int := (integral_sq_sub_le_of_ae_abs_le (B := 5 + |α ^ 3 / 3|)
    (aemeasurable_bracketStat_jittered hν (hm N))
    ((ae_bracketStat_nonneg_le hν hN (hm N)).mono fun ω hω ↦
      (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hω.1]; exact hω.2) le_rfl))).1
  have hsq_add : ∀ x y z : ℝ, (x - z) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (y - z) ^ 2 :=
    fun x y z ↦ by nlinarith [sq_nonneg ((x - y) - (y - z))]
  calc ∫ ω, (bracketStat (m N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P
      ≤ ∫ ω, (2 * (bracketStat (m N) (jitteredTime N · ν) ω - D N) ^ 2 +
          2 * (D N - α ^ 3 / 3) ^ 2) ∂P :=
        integral_mono h2_int ((h1_int.const_mul 2).add (integrable_const _)) fun ω ↦ hsq_add _ _ _
    _ = 2 * ∫ ω, (bracketStat (m N) (jitteredTime N · ν) ω - D N) ^ 2 ∂P +
          2 * (D N - α ^ 3 / 3) ^ 2 := by
        rw [integral_add (h1_int.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (C / (N : ℝ) ^ 2) + 2 * (D N - α ^ 3 / 3) ^ 2 := by gcongr; exact hC N hN

/-- $L^2(P)$ convergence of `bracketStat (obsCount α N) (jitteredTime N · ν)` to `α³ / 3` for
`0 < α ≤ 1`. -/
theorem integral_sq_bracketStat_sub_tendsto_zero_jittered (hν : IsJitteredNoise P ν c₁) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P)
      atTop (𝓝 0) :=
  integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto hν (obsCount_le_self hα1)
    (tendsto_obsCount_div hα0.le)

/-- $L^2(P)$ convergence of `bracketStat (N - 1) (jitteredTime N · ν)` to `1 / 3`. -/
theorem integral_sq_bracketStat_sub_tendsto_zero_jittered_pred (hν : IsJitteredNoise P ν c₁) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (bracketStat (N - 1) (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P)
      atTop (𝓝 0) := by
  simpa using integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto hν
    (fun N ↦ Nat.sub_le N 1) tendsto_sub_one_div

private lemma exists_const_integral_sq_bracketStat_sub_one_third_le_of_eq
    (hν : IsJitteredNoise P ν c₁) {m : ℕ → ℕ} (hm : ∀ N, m N = N - 1 ∨ m N = N) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (bracketStat (m N) (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P ≤ C / (N : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine ⟨25, by norm_num, fun N hN ↦ ?_⟩
  have hm_le : m N ≤ N := by rcases hm N with h | h <;> omega
  have h := (integral_sq_sub_le_of_ae_abs_le
    (aemeasurable_bracketStat_jittered hν hm_le) (ae_abs_bracketStat_sub_one_third_le hν hm hN)).2
  rwa [show (5 / (N : ℝ)) ^ 2 = 25 / (N : ℝ) ^ 2 by ring] at h

/-- Quantitative $O(1 / N^2)$ bound for `∫ (bracketStat N (jitteredTime N · ν) - 1 / 3)² ∂P`. -/
theorem exists_const_integral_sq_bracketStat_sub_one_third_le_jittered
    (hν : IsJitteredNoise P ν c₁) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (bracketStat N (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P ≤ C / (N : ℝ) ^ 2 :=
  exists_const_integral_sq_bracketStat_sub_one_third_le_of_eq hν fun _ ↦ Or.inr rfl

/-- Quantitative $O(1 / N^2)$ bound for
`∫ (bracketStat (N - 1) (jitteredTime N · ν) - 1 / 3)² ∂P`. -/
theorem exists_const_integral_sq_bracketStat_sub_one_third_le_jittered_pred
    (hν : IsJitteredNoise P ν c₁) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, (bracketStat (N - 1) (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P ≤ C / (N : ℝ) ^ 2 :=
  exists_const_integral_sq_bracketStat_sub_one_third_le_of_eq hν fun _ ↦ Or.inl rfl

end BracketL2

/-! ### 4. Numerator second-moment limit, `L⁴` rate, and strong consistency -/

section MomentsAndConsistency

/-- Exact second-moment identity for the scaled numerator statistic under jittered sampling:
`∫ (N * numStat N m W (jitteredTime N · ν))² ∂P = ∫ bracketStat m (jitteredTime N · ν) ∂P`
for `1 ≤ N` and `m ≤ N`. -/
theorem integral_sq_mul_numStat_eq_integral_bracketStat_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    ∫ ω, ((N : ℝ) * numStat N m W (jitteredTime N · ν) ω) ^ 2 ∂P =
      ∫ ω, bracketStat m (jitteredTime N · ν) ω ∂P := by
  simp_rw [← stoppedIncSum_jitteredGrid hN W ν, ← stoppedIncBracket_jitteredGrid N m ν]
  refine integral_sq_stoppedIncSum_eq hW (aemeasurable_jitteredGrid hν hm)
    (ae_monotone_jitteredGrid hν hm) (measurable_jitteredCoeff m)
    (indepFun_jitteredGrid hν hind hm) ?_
  simpa only [stoppedIncBracket_jitteredGrid] using integrable_bracketStat_jittered hν hN hm

private lemma integral_sq_mul_numStat_tendsto_of_tendsto
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {m : ℕ → ℕ} {α : ℝ} (hm : ∀ N, m N ≤ N)
    (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ((N : ℝ) * numStat N (m N) W (jitteredTime N · ν) ω) ^ 2 ∂P)
      atTop (𝓝 (α ^ 3 / 3)) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      ∫ ω, ((N : ℝ) * numStat N (m N) W (jitteredTime N · ν) ω) ^ 2 ∂P =
        (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 +
          c₁ * (∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1)) / (N : ℝ) ^ 3 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [integral_sq_mul_numStat_eq_integral_bracketStat_jittered hW hν hind hN (hm N),
      integral_bracketStat_eq_jittered hν hN (hm N)]
    have hsplit : (∑ i ∈ Finset.range (m N), (((i : ℝ) + 1) ^ 2 + 2 * ((i : ℝ) + 1) * c₁ + c₁)) =
        (∑ i ∈ Finset.range (m N), ((i : ℝ) + 1) ^ 2) +
          c₁ * (∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, add_div]
  have hrem0 : Tendsto
      (fun N : ℕ ↦ c₁ * (∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1)) / (N : ℝ) ^ 3)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (3 * c₁) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (3 * c₁)
    refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_) hinv
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_le : ∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1) ≤ 3 * (N : ℝ) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      calc _ ≤ ∑ _ ∈ Finset.range (m N), (3 * (N : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
            have hiN : (i : ℝ) + 1 ≤ (N : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hi).trans_le (hm N)
            linarith
        _ = (m N : ℝ) * (3 * (N : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 3 * (N : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm N)) (by positivity)).trans_eq
              (by ring)
    rw [Real.norm_of_nonneg (by have := hν.pos_const; positivity)]
    calc c₁ * (∑ i ∈ Finset.range (m N), (2 * ((i : ℝ) + 1) + 1)) / (N : ℝ) ^ 3
        ≤ c₁ * (3 * (N : ℝ) ^ 2) / (N : ℝ) ^ 3 := by gcongr; exact hν.pos_const.le
      _ = 3 * c₁ / (N : ℝ) := by field_simp
  simpa using (tendsto_sum_sq_div_cube_of_tendsto hm_tendsto).add hrem0 |>.congr'
    (EventuallyEq.symm heq)

/-- Convergence of the scaled second moment `∫ (N * numStat N (obsCount α N) ...)² ∂P → α³ / 3`
for `0 < α ≤ 1`. -/
theorem integral_sq_mul_numStat_tendsto_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, ((N : ℝ) * numStat N (obsCount α N) W (jitteredTime N · ν) ω) ^ 2 ∂P)
      atTop (𝓝 (α ^ 3 / 3)) :=
  integral_sq_mul_numStat_tendsto_of_tendsto hW hν hind (obsCount_le_self hα1)
    (tendsto_obsCount_div hα0.le)

/-- Convergence of the scaled second moment `∫ (N * numStat N (N - 1) ...)² ∂P → 1 / 3`. -/
theorem integral_sq_mul_numStat_tendsto_jittered_pred
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P) :
    Tendsto (fun N : ℕ ↦ ∫ ω, ((N : ℝ) * numStat N (N - 1) W (jitteredTime N · ν) ω) ^ 2 ∂P)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa using integral_sq_mul_numStat_tendsto_of_tendsto hW hν hind (fun N ↦ Nat.sub_le N 1)
    tendsto_sub_one_div

private lemma memLp_four_numStat_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    MemLp (numStat N m W (jitteredTime N · ν)) 4 P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hmem := memLp_pow_two_mul_stoppedIncSum hW (aemeasurable_jitteredGrid hν hm)
    (ae_monotone_jitteredGrid hν hm) (measurable_jitteredCoeff m)
    (indepFun_jitteredGrid hν hind hm) (by
      simpa only [stoppedIncBracket_jitteredGrid] using integrable_sq_bracketStat_jittered hν hN hm)
  have heq : stoppedIncSum m (jitteredCoeff m) W (jitteredGrid N m ν) =
      fun ω ↦ (N : ℝ) * numStat N m W (jitteredTime N · ν) ω :=
    funext (stoppedIncSum_jitteredGrid hN W ν)
  rw [heq] at hmem
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simpa [inv_mul_cancel_left₀ hNr] using hmem.const_mul (N : ℝ)⁻¹

/-- Fourth-moment $O(1 / N^4)$ rate for the numerator statistic under jittered sampling whenever
`m N ≤ N`. -/
theorem integral_pow_four_numStat_le_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, numStat N (m N) W (jitteredTime N · ν) ω ^ 4 ∂P ≤ C / (N : ℝ) ^ 4 := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  refine ⟨75, by norm_num, fun N hN ↦ ?_⟩
  have hQ2_int := integrable_sq_bracketStat_jittered hν hN (hm N)
  have hpow4 := integral_pow_two_mul_stoppedIncSum_eq hW (aemeasurable_jitteredGrid hν (hm N))
    (ae_monotone_jitteredGrid hν (hm N)) (measurable_jitteredCoeff (m N))
    (indepFun_jitteredGrid hν hind (hm N)) (k := 2) (by
      simpa only [stoppedIncBracket_jitteredGrid] using hQ2_int)
  have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  simp_rw [stoppedIncSum_jitteredGrid hN W ν, stoppedIncBracket_jitteredGrid, mul_pow,
    integral_const_mul] at hpow4
  rw [hdf, show (2 * 2 : ℕ) = 4 by norm_num] at hpow4
  have hQ2_le : ∫ ω, bracketStat (m N) (jitteredTime N · ν) ω ^ 2 ∂P ≤ 25 := by
    calc ∫ ω, bracketStat (m N) (jitteredTime N · ν) ω ^ 2 ∂P
        ≤ ∫ _ : Ω, (25 : ℝ) ∂P := integral_mono_ae hQ2_int (integrable_const _)
          ((ae_bracketStat_nonneg_le hν hN (hm N)).mono fun _ hω ↦ by nlinarith [hω.1, hω.2])
      _ = 25 := by simp
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < (N : ℝ) ^ 4)]
  linarith

/-- Almost-sure convergence of `numStat N (m N) W (jitteredTime N · ν)` to `0` whenever
`m N ≤ N`. -/
theorem ae_tendsto_numStat_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ numStat N (m N) W (jitteredTime N · ν) ω) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  obtain ⟨C, hC_nn, hC⟩ := integral_pow_four_numStat_le_jittered hW hν hind hm
  let E : ℕ → Set Ω := fun N ↦
    if N = 0 then ∅ else {ω | (Real.sqrt (N : ℝ))⁻¹ ≤ |numStat N (m N) W (jitteredTime N · ν) ω|}
  have hE_meas (N : ℕ) : P (E N) ≤ ENNReal.ofReal (C / (N : ℝ) ^ 2) := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [E]
    · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [E, hN0, ↓reduceIte]
      have h4_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hsub : {ω | (Real.sqrt (N : ℝ))⁻¹ ≤ |numStat N (m N) W (jitteredTime N · ν) ω|} ⊆
          {ω | (N : ℝ) ^ (-2 : ℤ) ≤ numStat N (m N) W (jitteredTime N · ν) ω ^ 4} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        have hpow4 : ((Real.sqrt (N : ℝ))⁻¹) ^ 4 ≤
            |numStat N (m N) W (jitteredTime N · ν) ω| ^ 4 :=
          pow_le_pow_left₀ (by positivity) hω 4
        have hlhs : ((Real.sqrt (N : ℝ))⁻¹) ^ 4 = (N : ℝ) ^ (-2 : ℤ) := by
          rw [inv_pow, show (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hNpos.le, zpow_neg, zpow_two]; ring
        rwa [hlhs, h4_eq (numStat N (m N) W (jitteredTime N · ν) ω)] at hpow4
      have hint4 : Integrable (fun ω ↦ numStat N (m N) W (jitteredTime N · ν) ω ^ 4) P := by
        refine ((memLp_four_numStat_jittered hW hν hind hN (hm N)).integrable_norm_rpow
          (by norm_num) (by simp)).congr (ae_of_all _ fun ω ↦ ?_)
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
        rw [Real.rpow_ofNat, h4_eq]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint4
        ((N : ℝ) ^ (-2 : ℤ))
      have hmul : (N : ℝ) ^ (-2 : ℤ) *
          P.real {ω | (N : ℝ) ^ (-2 : ℤ) ≤ numStat N (m N) W (jitteredTime N · ν) ω ^ 4} ≤
          C / (N : ℝ) ^ 4 := hmarkov.trans (hC N hN)
      have hreal : P.real {ω | (Real.sqrt (N : ℝ))⁻¹ ≤
          |numStat N (m N) W (jitteredTime N · ν) ω|} ≤ C / (N : ℝ) ^ 2 :=
        (measureReal_mono hsub).trans ((le_div_iff₀' (by positivity : (0 : ℝ) <
          (N : ℝ) ^ (-2 : ℤ))).mpr hmul |>.trans_eq (by rw [zpow_neg, zpow_two]; field_simp))
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal
  have hsum_ne_top : ∑' N : ℕ, P (E N) ≠ ∞ := by
    have hs : Summable (fun N : ℕ ↦ C / (N : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.2 one_lt_two).mul_left C
    have htsum_ne : ∑' N : ℕ, ENNReal.ofReal (C / (N : ℝ) ^ 2) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hE_meas)
  have hsqrt_inv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  refine squeeze_zero_norm' ?_ hsqrt_inv
  filter_upwards [hω, eventually_ge_atTop 1] with N hNE hN
  simp only [E, Nat.ne_of_gt hN, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hNE
  simpa [Real.norm_eq_abs] using hNE.le

private lemma ae_tendsto_lse_jittered_of_tendsto
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) {m : ℕ → ℕ} {α : ℝ} (hα0 : 0 < α) (hm : ∀ N, m N ≤ N)
    (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ lse (m N) (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω)
      atTop (𝓝 a) := by
  filter_upwards [denomStat_tendsto_ae_jittered_of_tendsto hν hm hm_tendsto,
    ae_tendsto_numStat_jittered hW hν hind hm] with ω hden hnum
  have hden_pos : ∀ᶠ N : ℕ in atTop, 0 < denomStat N (m N) (jitteredTime N · ν) ω :=
    hden.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < α ^ 3 / 3))
  have hdiv0 : Tendsto (fun N : ℕ ↦ numStat N (m N) W (jitteredTime N · ν) ω /
      denomStat N (m N) (jitteredTime N · ν) ω) atTop (𝓝 (0 / (α ^ 3 / 3))) :=
    hnum.div hden (by positivity)
  rw [zero_div] at hdiv0
  have hsub0 : Tendsto
      (fun N : ℕ ↦ lse (m N) (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω - a)
      atTop (𝓝 0) := by
    refine hdiv0.congr' ?_
    filter_upwards [hden_pos, eventually_ge_atTop 1] with N hdp hN
    have hsum_ne : ∑ i ∈ Finset.range (m N), (jitteredTime N (i + 1) ν ω : ℝ) ^ 2 ≠ 0 := by
      intro h0; rw [denomStat_def, h0, mul_zero] at hdp; exact lt_irrefl 0 hdp
    exact (lse_sub_eq_div a W (jitteredTime N · ν) (Nat.ne_of_gt hN) hsum_ne).symm
  simpa using hsub0.add_const a

/-- Strong consistency of the least squares estimator under jittered sampling for `0 < α ≤ 1`. -/
theorem ae_tendsto_lse_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ lse (obsCount α N) (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω)
      atTop (𝓝 a) :=
  ae_tendsto_lse_jittered_of_tendsto hW hν hind a hα0 (obsCount_le_self hα1)
    (tendsto_obsCount_div hα0.le)

/-- Strong consistency of the least squares estimator under jittered sampling at `m N = N - 1`. -/
theorem ae_tendsto_lse_jittered_pred
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ lse (N - 1) (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω)
      atTop (𝓝 a) :=
  ae_tendsto_lse_jittered_of_tendsto hW hν hind a one_pos (fun N ↦ Nat.sub_le N 1)
    tendsto_sub_one_div

end MomentsAndConsistency

/-! ### 5. Asymptotic normality of `N * numStat` and `N * (lse - a)` -/

section AsymptoticNormality

private lemma tendstoInDistribution_mul_numStat_of_tendsto
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {Z : Ω' → ℝ} {m : ℕ → ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hm : ∀ N, m N ≤ N)
    (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (hZ : HasLaw Z (gaussianReal 0 ⟨α ^ 3 / 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * numStat N (m N) W (jitteredTime N · ν) ω)
      atTop Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_stoppedIncSum_of_tendsto_L2 hW
    (fun N ↦ aemeasurable_jitteredGrid hν (hm N))
    (fun N ↦ ae_monotone_jitteredGrid hν (hm N))
    (fun N ↦ measurable_jitteredCoeff (m N))
    (fun N ↦ indepFun_jitteredGrid hν hind (hm N)) hZ
    (fun N ↦ by
      simp_rw [stoppedIncBracket_jitteredGrid]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hm0 : m 0 = 0 := Nat.le_zero.mp (hm 0)
        simp [hm0]
      · exact (integral_sq_sub_le_of_ae_abs_le (B := 5 + α ^ 3 / 3)
          (aemeasurable_bracketStat_jittered hν (hm N))
          ((ae_bracketStat_nonneg_le hν hN (hm N)).mono fun ω hω ↦ by
            change |bracketStat (m N) (jitteredTime N · ν) ω - α ^ 3 / 3| ≤ 5 + α ^ 3 / 3
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg hω.1, abs_of_nonneg (by positivity)]
              linarith [hω.2]))).1)
    (by
      simp_rw [stoppedIncBracket_jitteredGrid]
      exact integral_sq_bracketStat_sub_tendsto_zero_jittered_of_tendsto hν hm hm_tendsto)
  refine hclt.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hm0 : m 0 = 0 := Nat.le_zero.mp (hm 0)
    simp [stoppedIncSum_apply, hm0]
  · exact stoppedIncSum_jitteredGrid hN W ν ω

/-- Asymptotic normality of `N * numStat N (obsCount α N) W (jitteredTime N · ν)` to
`gaussianReal 0 ⟨α³ / 3, _⟩` for `0 < α ≤ 1`. -/
theorem tendstoInDistribution_mul_numStat_jittered
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {Z : Ω' → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hZ : HasLaw Z (gaussianReal 0 ⟨α ^ 3 / 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * numStat N (obsCount α N) W (jitteredTime N · ν) ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_numStat_of_tendsto hW hν hind hα0.le (obsCount_le_self hα1)
    (tendsto_obsCount_div hα0.le) hZ

/-- Asymptotic normality of `N * numStat N (N - 1) W (jitteredTime N · ν)` to
`gaussianReal 0 (1 / 3)`. -/
theorem tendstoInDistribution_mul_numStat_jittered_pred
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (1 / 3)) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * numStat N (N - 1) W (jitteredTime N · ν) ω)
      atTop Z (fun _ ↦ P) P' := by
  have hZ' : HasLaw Z (gaussianReal 0 ⟨(1 : ℝ) ^ 3 / 3, by positivity⟩) P' := by
    have hv : (⟨(1 : ℝ) ^ 3 / 3, by positivity⟩ : ℝ≥0) = 1 / 3 := by
      apply Subtype.ext; change (1 : ℝ) ^ 3 / 3 = ((1 / 3 : ℝ≥0) : ℝ); norm_num
    rwa [hv]
  exact tendstoInDistribution_mul_numStat_of_tendsto hW hν hind zero_le_one (fun N ↦ Nat.sub_le N 1)
    tendsto_sub_one_div hZ'

private lemma tendstoInDistribution_mul_lse_sub_of_tendsto
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) {Z : Ω' → ℝ} {m : ℕ → ℕ} {α : ℝ} (hα0 : 0 < α) (hm : ∀ N, m N ≤ N)
    (hm_tendsto : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (hZ : HasLaw Z (gaussianReal 0 ⟨3 / α ^ 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦
        (N : ℝ) * (lse (m N) (jitteredTime N · ν) (regObs a W (jitteredTime N · ν)) ω - a))
      atTop Z (fun _ ↦ P) P' := by
  let v₀ : ℝ≥0 := NNReal.mk (α ^ 3 / 3) (by positivity)
  have hnum_law := tendstoInDistribution_mul_numStat_of_tendsto hW hν hind hα0.le hm hm_tendsto
    (HasLaw.id (μ := gaussianReal 0 v₀))
  have hden_aem (N : ℕ) : AEMeasurable (fun ω ↦ denomStat N (m N) (jitteredTime N · ν) ω) P := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hm0 : m 0 = 0 := Nat.le_zero.mp (hm 0); simp [hm0, aemeasurable_const]
    · simp_rw [denomStat_def]
      exact (Finset.aemeasurable_fun_sum _ fun i hi ↦
        (NNReal.continuous_coe.measurable.comp_aemeasurable
          (hν.aemeasurable_jitteredTime hN
            ((Finset.mem_range.mp hi).trans_le (hm N)))).pow_const 2).const_mul _
  have hratio := tendstoInDistribution_div_of_ae_tendsto (by positivity : α ^ 3 / 3 ≠ 0)
    hnum_law hden_aem (denomStat_tendsto_ae_jittered_of_tendsto hν hm hm_tendsto)
  have hlim_law : HasLaw (fun z : ℝ ↦ z / (α ^ 3 / 3))
      (gaussianReal 0 ⟨3 / α ^ 3, by positivity⟩) (gaussianReal 0 v₀) := by
    have h := gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 v₀)) (α ^ 3 / 3)
    have hv0 : v₀ / NNReal.mk ((α ^ 3 / 3) ^ 2) (sq_nonneg _) = ⟨3 / α ^ 3, by positivity⟩ := by
      apply Subtype.ext
      change ((v₀ / NNReal.mk ((α ^ 3 / 3) ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) = 3 / α ^ 3
      rw [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_mk]; field_simp
    rwa [zero_div, hv0] at h
  refine ⟨fun N ↦ ((aemeasurable_lse_jittered hW hν (hm N) a).sub_const a).const_mul _,
    hZ.aemeasurable, ?_⟩
  have hprob_eq : (⟨(gaussianReal 0 v₀).map (fun z : ℝ ↦ z / (α ^ 3 / 3)), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlim_law.map_eq.trans hZ.map_eq.symm)
  rw [← hprob_eq]
  refine hratio.tendsto.congr' ?_
  have hm_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ m N := by
    filter_upwards [hm_tendsto.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < α)),
      eventually_ge_atTop 1] with N hdiv _
    by_contra hlt; have hm0 : m N = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_div] at hdiv; exact lt_irrefl 0 hdiv
  filter_upwards [hm_ge1, eventually_ge_atTop 1] with N hm1 hN
  refine Subtype.ext (Measure.map_congr ?_)
  filter_upwards [hν.ae_jitteredTime_pos hN le_rfl (hm1.trans (hm N))] with ω hpos1
  have hsum_ne : ∑ i ∈ Finset.range (m N), (jitteredTime N (i + 1) ν ω : ℝ) ^ 2 ≠ 0 := by
    have hterm : 0 < (jitteredTime N (0 + 1) ν ω : ℝ) ^ 2 := by
      simpa using sq_pos_of_pos (NNReal.coe_pos.mpr hpos1)
    have hle := Finset.single_le_sum (f := fun i ↦ (jitteredTime N (i + 1) ν ω : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hm1)
    linarith
  exact (mul_lse_sub_eq_div a W (jitteredTime N · ν) (Nat.ne_of_gt hN) hsum_ne).symm

/-- Asymptotic normality of the normalized LSE `N * (lse - a)` to `gaussianReal 0 ⟨3 / α³, _⟩`
for `0 < α ≤ 1`. -/
theorem tendstoInDistribution_mul_lse_sub_jittered
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) {Z : Ω' → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hZ : HasLaw Z (gaussianReal 0 ⟨3 / α ^ 3, by positivity⟩) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * (lse (obsCount α N) (jitteredTime N · ν)
        (regObs a W (jitteredTime N · ν)) ω - a))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_mul_lse_sub_of_tendsto hW hν hind a hα0 (obsCount_le_self hα1)
    (tendsto_obsCount_div hα0.le) hZ

/-- Asymptotic normality of the normalized LSE `N * (lse - a)` at `m N = N - 1` to
`gaussianReal 0 3`. -/
theorem tendstoInDistribution_mul_lse_sub_jittered_pred
    {Ω' : Type*} [MeasurableSpace Ω'] [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (a : ℝ) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 3) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (N : ℝ) * (lse (N - 1) (jitteredTime N · ν)
        (regObs a W (jitteredTime N · ν)) ω - a))
      atTop Z (fun _ ↦ P) P' := by
  have hZ' : HasLaw Z (gaussianReal 0 ⟨3 / (1 : ℝ) ^ 3, by positivity⟩) P' := by
    have hv : (⟨3 / (1 : ℝ) ^ 3, by positivity⟩ : ℝ≥0) = 3 := by
      apply Subtype.ext; change (3 / (1 : ℝ) ^ 3 : ℝ) = ((3 : ℝ≥0) : ℝ); norm_num
    rwa [hv]
  exact tendstoInDistribution_mul_lse_sub_of_tendsto hW hν hind a one_pos (fun N ↦ Nat.sub_le N 1)
    tendsto_sub_one_div hZ'

end AsymptoticNormality

/-! ### 6. Step-integrand `L²` convergence and repaired 1-Wasserstein bound -/

section StepIntegrandAndWasserstein

/-- $L^2([0, 1] \times \Omega)$ convergence of the predictable step integrand `stepIntegrand` to
`s ↦ s` for `m N = N - 1` or `m N = N`. -/
theorem integral_integral_sq_stepIntegrand_sub_tendsto_zero_jittered
    (hν : IsJitteredNoise P ν c₁) {m : ℕ → ℕ} (hm : ∀ N, m N = N - 1 ∨ m N = N) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω,
        (∫ s in Set.Icc (0 : ℝ) 1, (stepIntegrand (m N) (jitteredTime N · ν) s ω - s) ^ 2) ∂P)
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hbnd_tendsto : Tendsto (fun N : ℕ ↦ 4 / (N : ℝ) ^ 2 + 2 / (N : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [div_eq_mul_inv] using ((hinv.pow 2).const_mul 4).add (hinv.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun ω ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    (eventually_ge_atTop 2 |>.mono fun N hN2 ↦ ?_) hbnd_tendsto
  have hN : 1 ≤ N := by omega
  have hmN : m N ≤ N := by rcases hm N with h | h <;> omega
  have h_ae := ae_integral_stepIntegrand_sub_sq_le hν hm hN2
  exact (integral_mono_ae
    (Integrable.of_bound (aemeasurable_integral_stepIntegrand_sub_sq hν hN hmN)
      (4 / (N : ℝ) ^ 2 + 2 / (N : ℝ)) (h_ae.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        exact hω))
    (integrable_const _) h_ae).trans_eq (by simp)

/-- Exact Gaussian scale-mixture representation of `N * numStat N m W (jitteredTime N · ν)` under
jittered sampling for `1 ≤ N` and `m ≤ N`. -/
theorem map_mul_numStat_eq_gaussianScaleMixture_jittered
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    P.map (fun ω ↦ (N : ℝ) * numStat N m W (jitteredTime N · ν) ω) =
      gaussianScaleMixture (P.map (fun ω ↦ √(bracketStat m (jitteredTime N · ν) ω))) := by
  simp_rw [← stoppedIncSum_jitteredGrid hN W ν, ← stoppedIncBracket_jitteredGrid N m ν]
  exact map_stoppedIncSum_eq_gaussianScaleMixture hW (aemeasurable_jitteredGrid hν hm)
    (ae_monotone_jitteredGrid hν hm) (measurable_jitteredCoeff m)
    (indepFun_jitteredGrid hν hind hm)

/-- Repaired 1-Wasserstein distance bound (`O(1 / N)`) between `N * numStat N (m N)` and
`N(0, 1 / 3)` for `m N = N - 1` or `m N = N`. -/
theorem exists_const_abs_integral_sub_gaussian_le_jittered
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ}
    (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (hZ : HasLaw Z (gaussianReal 0 (1 / 3)) P')
    {m : ℕ → ℕ} (hm : ∀ N, m N = N - 1 ∨ m N = N) :
    ∃ C ≥ 0, ∀ N : ℕ, 2 ≤ N → ∀ (h : ℝ → ℝ), LipschitzWith 1 h →
      |∫ ω, h ((N : ℝ) * numStat N (m N) W (jitteredTime N · ν) ω) ∂P - ∫ ω', h (Z ω') ∂P'| ≤
        C / (N : ℝ) := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have _ : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  let σ₀ : ℝ := √(1 / 3)
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨5 * (σ₀⁻¹ * √(2 / π)), by positivity, fun N hN2 h hh ↦ ?_⟩
  have hN : 1 ≤ N := by omega
  have hmN : m N ≤ N := by rcases hm N with h_eq | h_eq <;> omega
  let S : Ω → ℝ := fun ω ↦ (N : ℝ) * numStat N (m N) W (jitteredTime N · ν) ω
  let Q : Ω → ℝ := fun ω ↦ bracketStat (m N) (jitteredTime N · ν) ω
  let σ : Ω → ℝ := fun ω ↦ √(Q ω)
  let μN : Measure ℝ := P.map σ
  have hQ_aem : AEMeasurable Q P := aemeasurable_bracketStat_jittered hν hmN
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
    have heq : S = stoppedIncSum (m N) (jitteredCoeff (m N)) W (jitteredGrid N (m N) ν) :=
      funext fun ω ↦ (stoppedIncSum_jitteredGrid hN W ν ω).symm
    rw [heq]
    exact memLp_two_stoppedIncSum hW (aemeasurable_jitteredGrid hν hmN)
      (ae_monotone_jitteredGrid hν hmN) (measurable_jitteredCoeff (m N))
      (indepFun_jitteredGrid hν hind hmN) (by
        simpa only [stoppedIncBracket_jitteredGrid] using integrable_bracketStat_jittered hν hN hmN)
  have hS_aem : AEMeasurable S P := hS_mem2.aestronglyMeasurable.aemeasurable
  have hS_int : Integrable (fun ω ↦ h (S ω)) P :=
    ((integrable_const _).add (hS_mem2.integrable one_le_two).norm).mono'
      (hh_meas.comp_aemeasurable hS_aem).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh_abs (S ω))
  have hmap_S : P.map S = (μN.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← gaussianScaleMixture_eq_map_mul]
    exact map_mul_numStat_eq_gaussianScaleMixture_jittered hW hν hind hN hmN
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
  have hdiff_μN : Integrable (fun t : ℝ ↦ |t - σ₀|) μN := by
    rw [integrable_map_measure (by fun_prop) hσ_aem]
    refine Integrable.of_bound ((by fun_prop :
        Measurable fun x : ℝ ↦ |√x - σ₀|).comp_aemeasurable hQ_aem).aestronglyMeasurable
      (3 + σ₀) ?_
    filter_upwards [ae_bracketStat_nonneg_le hν hN hmN] with ω hω
    have hsqrt5 : √(Q ω) ≤ 3 :=
      (Real.sqrt_le_sqrt hω.2).trans (by rw [Real.sqrt_le_iff]; norm_num)
    simp only [Function.comp_apply, Real.norm_of_nonneg (abs_nonneg _)]
    calc |√(Q ω) - σ₀| ≤ |√(Q ω)| + |σ₀| := abs_sub _ _
      _ = √(Q ω) + σ₀ := by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hσ₀_pos]
      _ ≤ 3 + σ₀ := by linarith
  have h_sqrt_est : ∀ᵐ ω ∂P, |√(Q ω) - σ₀| ≤ σ₀⁻¹ * (5 / (N : ℝ)) := by
    filter_upwards [ae_bracketStat_nonneg_le hν hN hmN,
      ae_abs_bracketStat_sub_one_third_le hν hm hN] with ω hQnn hQ5
    have hsum_ge : σ₀ ≤ √(Q ω) + σ₀ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hprod : |√(Q ω) - σ₀| * (√(Q ω) + σ₀) = |Q ω - 1 / 3| := by
      rw [← abs_of_pos (lt_of_lt_of_le hσ₀_pos hsum_ge), ← abs_mul]
      congr 1
      have hsq : √(Q ω) * √(Q ω) = Q ω := Real.mul_self_sqrt hQnn.1
      have hsq0 : σ₀ * σ₀ = 1 / 3 := Real.mul_self_sqrt (by norm_num)
      linarith [show (√(Q ω) - σ₀) * (√(Q ω) + σ₀) = √(Q ω) * √(Q ω) - σ₀ * σ₀ by ring]
    exact ((le_div_iff₀ hσ₀_pos).mpr
      ((mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans_eq hprod)).trans
      (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hQ5 (inv_nonneg.mpr hσ₀_pos.le))
  have h_int_Q_le : ∫ t, |t - σ₀| ∂μN ≤ σ₀⁻¹ * (5 / (N : ℝ)) := by
    rw [integral_map hσ_aem (by fun_prop)]
    exact (integral_mono_ae ((integrable_map_measure (by fun_prop) hσ_aem).mp hdiff_μN)
      (integrable_const _) h_sqrt_est).trans_eq (by simp)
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
    _ ≤ (σ₀⁻¹ * (5 / (N : ℝ))) * √(2 / π) := by
        rw [show ∫ z, |z| ∂(gaussianReal 0 1) = √(2 / π) from by
          simpa using TauCeti.Probability.integral_abs_gaussianReal 1]
        exact mul_le_mul_of_nonneg_right h_int_Q_le (Real.sqrt_nonneg _)
    _ = 5 * (σ₀⁻¹ * √(2 / π)) / (N : ℝ) := by ring

end StepIntegrandAndWasserstein

end Papers.arxiv_2012_08966

end
