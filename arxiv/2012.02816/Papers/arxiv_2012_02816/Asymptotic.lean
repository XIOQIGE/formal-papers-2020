module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yu Hang Jiang, Tong Liu, Zhiya Lou,
Jeffrey S. Rosenthal, Shanshan Shangguan, Fei Wang, and Zixuan Wu,
"MCMC Confidence Intervals and Biases", arXiv:2012.02816 (v2),
https://arxiv.org/abs/2012.02816. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2012_02816.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Stationary

/-!
# MCMC Confidence Intervals and Biases: Asymptotic and Non-Stationary Confidence Intervals

Asymptotic conservative confidence intervals for ergodic Markov chains from variance bounds,
their extension from stationary starts to almost-everywhere arbitrary initial states on arbitrary
measurable spaces, the 95% numerical specialization, and a continuous-state-space correlated
Markov chain non-vacuity witness on $\mathbb{R}$.

## Main declarations

- **Extension to non-stationary starts**:
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_nonstationary_ci_ge`,
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_nonstationary_Ioo_ge`.
- **Stationary and non-stationary asymptotic confidence intervals**:
  `Papers.arxiv_2012_02816.liminf_measureReal_mcmcEstimator_stationary_asymp_ci_ge`,
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge`,
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge_of_memLp`,
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_ninetyFive_ci_ge`.
- **Continuous-state-space correlated Markov chain witness**:
  `Papers.arxiv_2012_02816.unitIntervalLebesgue`,
  `Papers.arxiv_2012_02816.unitIntervalLebesgue_def`,
  `Papers.arxiv_2012_02816.lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.lazyUnitRefreshKernel_def`,
  `Papers.arxiv_2012_02816.lazyUnitRefreshKernel_apply`,
  `Papers.arxiv_2012_02816.upperHalfIndicator`,
  `Papers.arxiv_2012_02816.upperHalfIndicator_def`,
  `Papers.arxiv_2012_02816.upperHalfIndicator_apply`,
  `Papers.arxiv_2012_02816.instIsProbabilityMeasureUnitIntervalLebesgue`,
  `Papers.arxiv_2012_02816.instNullSingletonClassUnitIntervalLebesgue`,
  `Papers.arxiv_2012_02816.unitIntervalLebesgue_Ioi_half`,
  `Papers.arxiv_2012_02816.instIsMarkovKernelLazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.invariant_lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.isIrreducible_lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.pow_lazyUnitRefreshKernel_apply`,
  `Papers.arxiv_2012_02816.isPolynomiallyErgodic_lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.isErgodicMarkovChain_lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.measurable_upperHalfIndicator`,
  `Papers.arxiv_2012_02816.abs_upperHalfIndicator_le_one`,
  `Papers.arxiv_2012_02816.integrable_upperHalfIndicator_unitIntervalLebesgue`,
  `Papers.arxiv_2012_02816.variance_upperHalfIndicator_unitIntervalLebesgue`,
  `Papers.arxiv_2012_02816.covariance_upperHalfIndicator_lazyUnitRefreshKernel`,
  `Papers.arxiv_2012_02816.limsup_mul_evariance_mcmcEstimator_lazyUnitRefreshKernel_le`,
  `Papers.arxiv_2012_02816.exists_continuous_correlated_mcmc_witness`.

## Source correspondence

In `confbias.tex` (`arXiv:2012.02816v2`):
- Section 2 (lines 188–200):
  `Papers.arxiv_2012_02816.liminf_measureReal_mcmcEstimator_stationary_asymp_ci_ge`,
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge`, and
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge_of_memLp`.
- Section 2 (lines 266–269):
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_ninetyFive_ci_ge`.
- Section 5 (lines 560–661):
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_nonstationary_ci_ge` and
  `Papers.arxiv_2012_02816.ae_liminf_measureReal_mcmcEstimator_nonstationary_Ioo_ge`.

## Formalization Notes

None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_02816

/-! ### 1. Extending Stationary Asymptotic Confidence Intervals to Non-Stationary Starts -/

section NonStationary

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma mcmcEstimator_eq_add_shift (h : X → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → X) :
    mcmcEstimator h n ω =
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.Icc 1 m, h (ω i)) +
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - m), h (((TauCeti.Probability.shift X)^[m] ω) j) := by
  rw [mcmcEstimator_apply, ← mul_add]
  congr 1
  simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
  rw [← Finset.sum_Ico_consecutive (fun i ↦ h (ω i)) (by omega : 1 ≤ m + 1)
    (by omega : m + 1 ≤ n + 1)]
  congr 1
  simp_rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm _ m]
  symm
  rw [Finset.sum_Ico_add (fun j ↦ h (ω j)) 1 (n - m + 1) m,
    show 1 + m = m + 1 by omega, show n - m + 1 + m = n + 1 by omega]

private lemma probReal_boundedUnder (P : Measure (ℕ → X)) [IsProbabilityMeasure P]
    (s : ℕ → Set (ℕ → X)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ P.real (s n)) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ P.real (s n)) :=
  ⟨⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩,
    ⟨1, Filter.eventually_map.mpr
      (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩⟩

private lemma exists_tail_bound_pair {P₁ P₂ : Measure (ℕ → X)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {g : (ℕ → X) → ℝ} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ P₁.real {ω | A < |g ω|} ≤ ε ∧ P₂.real {ω | A < |g ω|} ≤ ε := by
  let E : ℕ → Set (ℕ → X) := fun k ↦ {ω | (k : ℝ) < |g ω|}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have hE_anti : Antitone E := fun k₁ k₂ hk ω hω ↦
    show (k₁ : ℝ) < |g ω| from lt_of_le_of_lt (Nat.cast_le.mpr hk) hω
  have hE_empty : ⋂ k : ℕ, E k = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E]
    obtain ⟨k, hk⟩ := exists_nat_gt |g ω|
    exact ⟨k, not_lt.mpr hk.le⟩
  have hlim (P : Measure (ℕ → X)) [IsProbabilityMeasure P] :
      Filter.Tendsto (fun k ↦ P.real (E k)) Filter.atTop (𝓝 0) := by
    have hm : Filter.Tendsto (fun k ↦ P (E k)) Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def, hE_empty] using
        MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet)
          hE_anti ⟨0, measure_ne_top P _⟩
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  have h1 := (hlim P₁).eventually (eventually_le_nhds hε)
  have h2 := (hlim P₂).eventually (eventually_le_nhds hε)
  obtain ⟨N, hN⟩ := (h1.and h2).exists_forall_of_atTop
  refine ⟨(max N 1 : ℕ), Nat.cast_pos.mpr (by omega), ?_, ?_⟩
  · exact (hN (max N 1) (le_max_left N 1)).1
  · exact (hN (max N 1) (le_max_left N 1)).2

/-- Extending an asymptotic stationary conservative confidence interval to almost-everywhere
non-stationary initial states: if $(e_n + a_n, e_n + b_n)$ has asymptotic coverage at least
$1 - \alpha$ under stationarity for an ergodic Markov kernel $\kappa$ with stationary probability
measure $\pi$ and measurable observable $h$, then for any $c > 0$ and $r \in (0, 1)$, the enlarged
interval $(e_n + a_n - c n^{-r}, e_n + b_n + c n^{-r})$ has asymptotic coverage at least
$1 - \alpha$ from $\pi$-almost every initial state $x$. -/
public theorem ae_liminf_measureReal_mcmcEstimator_nonstationary_ci_ge
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} (herg : IsErgodicMarkovChain κ π)
    {h : X → ℝ} (hh : Measurable h) {a b : ℕ → ℝ} {α c r : ℝ} (hc : 0 < c)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstat : 1 - α ≤ Filter.liminf (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw π κ).real
      {ω | a n < (∫ y, h y ∂π) - mcmcEstimator h n ω ∧
        (∫ y, h y ∂π) - mcmcEstimator h n ω < b n}) Filter.atTop) :
    ∀ᵐ x ∂π, 1 - α ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
        {ω | a n - c * (n : ℝ) ^ (-r) < (∫ y, h y ∂π) - mcmcEstimator h n ω ∧
          (∫ y, h y ∂π) - mcmcEstimator h n ω < b n + c * (n : ℝ) ^ (-r)})
      Filter.atTop := by
  have hprob : IsProbabilityMeasure π := herg.isProbabilityMeasure
  have hinv : κ.Invariant π := herg.invariant
  let Pπ : Measure (ℕ → X) := markovChainLaw π κ
  let S : ℕ → Set (ℕ → X) := fun n ↦
    {ω | a n < (∫ y, h y ∂π) - mcmcEstimator h n ω ∧
      (∫ y, h y ∂π) - mcmcEstimator h n ω < b n}
  let T : ℕ → Set (ℕ → X) := fun n ↦
    {ω | a n - c * (n : ℝ) ^ (-r) < (∫ y, h y ∂π) - mcmcEstimator h n ω ∧
      (∫ y, h y ∂π) - mcmcEstimator h n ω < b n + c * (n : ℝ) ^ (-r)}
  filter_upwards [herg.ae_tendsto_probTvDist] with x hx_tv
  let Px : Measure (ℕ → X) := markovChainLaw (Measure.dirac x) κ
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨m, hm⟩ := (hx_tv.eventually (eventually_le_nhds hε)).exists
  let S_m : (ℕ → X) → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 m, h (ω i)
  have hS_m_meas : Measurable S_m :=
    Finset.measurable_sum _ fun i _ ↦ hh.comp (measurable_pi_apply i)
  obtain ⟨A, hA_pos, hAπ, hAx⟩ := exists_tail_bound_pair (P₁ := Pπ) (P₂ := Px) hS_m_meas hε
  let tildeE : ℕ → (ℕ → X) → ℝ := fun n y ↦
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - m), h (y j)
  have htilde_meas : ∀ n, Measurable (tildeE n) := fun n ↦
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hh.comp (measurable_pi_apply j))
  have hr_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have htend_rpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - r)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := (htend_rpow.eventually_ge_atTop (A / (c / 2))).exists_forall_of_atTop
  let N : ℕ := max (max N₀ m) 1
  let G : ℕ → Set (ℕ → X) := fun n ↦
    {y | a n - (c / 2) * (n : ℝ) ^ (-r) < (∫ z, h z ∂π) - tildeE n y ∧
      (∫ z, h z ∂π) - tildeE n y < b n + (c / 2) * (n : ℝ) ^ (-r)}
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    (measurableSet_lt measurable_const (measurable_const.sub (htilde_meas n))).inter
      (measurableSet_lt (measurable_const.sub (htilde_meas n)) measurable_const)
  have hshift_mp : MeasurePreserving ((TauCeti.Probability.shift X)^[m]) Pπ Pπ :=
    hinv.measurePreserving_shift_markovChainLaw.iterate m
  have hdiff_bound : ∀ n ≥ N, (n : ℝ)⁻¹ * A ≤ (c / 2) * (n : ℝ) ^ (-r) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow := hN₀ n (le_trans (le_max_left N₀ m) (le_trans (le_max_left _ 1) hn))
    have hAc : A ≤ (c / 2) * (n : ℝ) ^ (1 - r) :=
      ((div_le_iff₀ (by positivity : 0 < c / 2)).mp hpow).trans_eq (mul_comm _ _)
    calc (n : ℝ)⁻¹ * A
        ≤ (n : ℝ)⁻¹ * ((c / 2) * (n : ℝ) ^ (1 - r)) :=
          mul_le_mul_of_nonneg_left hAc (inv_nonneg.mpr hn_pos.le)
      _ = (c / 2) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 - r)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (c / 2) * (n : ℝ) ^ (-r) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have h_ev : ∀ᶠ n in Filter.atTop, Pπ.real (S n) - 4 * ε ≤ Px.real (T n) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hmn : m ≤ n := le_trans (le_max_right N₀ m) (le_trans (le_max_left _ 1) hn)
    have hdb := hdiff_bound n hn
    have hS_sub : S n ⊆ ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) ∪ {ω | A < |S_m ω|} := by
      intro ω hω
      by_cases hSm : A < |S_m ω|
      · exact Or.inr hSm
      · left
        rw [not_lt] at hSm
        change a n < (∫ z, h z ∂π) - mcmcEstimator h n ω ∧
          (∫ z, h z ∂π) - mcmcEstimator h n ω < b n at hω
        have hdecomp := mcmcEstimator_eq_add_shift h hmn ω
        change mcmcEstimator h n ω =
          (n : ℝ)⁻¹ * S_m ω + tildeE n ((TauCeti.Probability.shift X)^[m] ω) at hdecomp
        have hstep : |(n : ℝ)⁻¹ * S_m ω| ≤ (c / 2) * (n : ℝ) ^ (-r) := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          exact (mul_le_mul_of_nonneg_left hSm (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hdb
        have hlo : a n - (c / 2) * (n : ℝ) ^ (-r) < (∫ z, h z ∂π) -
            tildeE n ((TauCeti.Probability.shift X)^[m] ω) := by
          have := (abs_le.mp hstep).1
          linarith [hω.1]
        have hhi : (∫ z, h z ∂π) - tildeE n ((TauCeti.Probability.shift X)^[m] ω) <
            b n + (c / 2) * (n : ℝ) ^ (-r) := by
          have := (abs_le.mp hstep).2
          linarith [hω.2]
        exact ⟨hlo, hhi⟩
    have h1 : Pπ.real (S n) ≤ Pπ.real (G n) + ε := by
      have hm1 := measureReal_mono (μ := Pπ) hS_sub
      have hm2 := measureReal_union_le (μ := Pπ)
        ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) {ω | A < |S_m ω|}
      have hpre_eq : Pπ.real ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) = Pπ.real (G n) := by
        rw [measureReal_def, hshift_mp.measure_preimage (hG_meas n).nullMeasurableSet,
          ← measureReal_def]
      linarith [hm1, hm2, hAπ]
    have htv : |Px.real ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) - Pπ.real (G n)| ≤ ε := by
      have hmap : Px.map ((TauCeti.Probability.shift X)^[m]) =
          markovChainLaw ((κ ^ m) x) κ := by
        rw [Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ m,
          Measure.dirac_bind (κ ^ m).measurable]
      have hreal_map : Px.real ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) =
          (markovChainLaw ((κ ^ m) x) κ).real (G n) := by
        rw [measureReal_def,
          ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate m) (hG_meas n),
          hmap, ← measureReal_def]
      rw [hreal_map]
      have hprob_pow : IsProbabilityMeasure ((κ ^ m) x) :=
        IsMarkovKernel.isProbabilityMeasure x
      exact (abs_measureReal_sub_le_probTvDist (markovChainLaw ((κ ^ m) x) κ) Pπ (hG_meas n)).trans
        ((probTvDist_markovChainLaw_le ((κ ^ m) x) π κ).trans hm)
    have hG_sub : (TauCeti.Probability.shift X)^[m] ⁻¹' G n ⊆ T n ∪ {ω | A < |S_m ω|} := by
      intro ω hω
      by_cases hSm : A < |S_m ω|
      · exact Or.inr hSm
      · left
        rw [not_lt] at hSm
        change a n - (c / 2) * (n : ℝ) ^ (-r) <
            (∫ z, h z ∂π) - tildeE n ((TauCeti.Probability.shift X)^[m] ω) ∧
          (∫ z, h z ∂π) - tildeE n ((TauCeti.Probability.shift X)^[m] ω) <
            b n + (c / 2) * (n : ℝ) ^ (-r) at hω
        have hdecomp := mcmcEstimator_eq_add_shift h hmn ω
        change mcmcEstimator h n ω =
          (n : ℝ)⁻¹ * S_m ω + tildeE n ((TauCeti.Probability.shift X)^[m] ω) at hdecomp
        have hstep : |(n : ℝ)⁻¹ * S_m ω| ≤ (c / 2) * (n : ℝ) ^ (-r) := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          exact (mul_le_mul_of_nonneg_left hSm (inv_nonneg.mpr (Nat.cast_nonneg n))).trans hdb
        have hlo : a n - c * (n : ℝ) ^ (-r) < (∫ z, h z ∂π) - mcmcEstimator h n ω := by
          have := (abs_le.mp hstep).2
          linarith [hω.1]
        have hhi : (∫ z, h z ∂π) - mcmcEstimator h n ω < b n + c * (n : ℝ) ^ (-r) := by
          have := (abs_le.mp hstep).1
          linarith [hω.2]
        exact ⟨hlo, hhi⟩
    have h3 : Px.real ((TauCeti.Probability.shift X)^[m] ⁻¹' G n) ≤ Px.real (T n) + ε := by
      have hm1 := measureReal_mono (μ := Px) hG_sub
      have hm2 := measureReal_union_le (μ := Px) (T n) {ω | A < |S_m ω|}
      linarith [hm1, hm2, hAx]
    linarith [(abs_le.mp htv).1]
  have hS_bdd := probReal_boundedUnder Pπ S
  have hT_bdd := probReal_boundedUnder Px T
  have hlim_le : Filter.liminf (fun n : ℕ ↦ Pπ.real (S n) - 4 * ε) Filter.atTop ≤
      Filter.liminf (fun n : ℕ ↦ Px.real (T n)) Filter.atTop := by
    refine Filter.liminf_le_liminf h_ev ?_ hT_bdd.2.isCoboundedUnder_ge
    exact ⟨-4 * ε, Filter.eventually_map.mpr
      (Eventually.of_forall fun n ↦ by linarith [measureReal_nonneg (μ := Pπ) (s := S n)])⟩
  rw [liminf_sub_const Filter.atTop (fun n ↦ Pπ.real (S n)) (4 * ε)
    hS_bdd.2.isCoboundedUnder_ge hS_bdd.1] at hlim_le
  have h4ε : 4 * ε = δ := by dsimp [ε]; ring
  linarith [hstat, hlim_le, h4ε]

/-- Interval-membership phrasing of the non-stationary extension: if
$\mathbb{P}_{\pi}(\pi(h) \in (e_n + a_n, e_n + b_n))$ has $\liminf \ge 1 - \alpha$, then for any
$c > 0$ and $r \in (0, 1)$, $\mathbb{P}_x(\pi(h) \in (e_n + a_n - c n^{-r}, e_n + b_n + c n^{-r}))$
has $\liminf \ge 1 - \alpha$ for $\pi$-almost every $x$. -/
public theorem ae_liminf_measureReal_mcmcEstimator_nonstationary_Ioo_ge
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} (herg : IsErgodicMarkovChain κ π)
    {h : X → ℝ} (hh : Measurable h) {a b : ℕ → ℝ} {α c r : ℝ} (hc : 0 < c)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hstat : 1 - α ≤ Filter.liminf (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw π κ).real
      {ω | (∫ y, h y ∂π) ∈ Set.Ioo (mcmcEstimator h n ω + a n) (mcmcEstimator h n ω + b n)})
      Filter.atTop) :
    ∀ᵐ x ∂π, 1 - α ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
        {ω | (∫ y, h y ∂π) ∈ Set.Ioo (mcmcEstimator h n ω + a n - c * (n : ℝ) ^ (-r))
          (mcmcEstimator h n ω + b n + c * (n : ℝ) ^ (-r))})
      Filter.atTop := by
  have hstat' : 1 - α ≤ Filter.liminf (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw π κ).real
      {ω | a n < (∫ y, h y ∂π) - mcmcEstimator h n ω ∧
        (∫ y, h y ∂π) - mcmcEstimator h n ω < b n}) Filter.atTop := by
    refine hstat.trans_eq ?_
    congr 1; ext n; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  filter_upwards [ae_liminf_measureReal_mcmcEstimator_nonstationary_ci_ge
    herg hh hc hr hstat'] with x hx
  refine hx.trans_eq ?_
  congr 1; ext n; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

end NonStationary

/-! ### 2. Asymptotic Confidence Intervals from Variance Bounds -/

section AsymptoticCI

variable {X : Type*} [MeasurableSpace X]

/-- Stationary ($\varepsilon = 0$) asymptotic $1 - \alpha$ confidence interval from Chebyshev's
inequality: under a stationary probability measure $\pi$ for $\kappa$, a $\pi$-integrable
measurable observable $h$, and asymptotic variance bound
$\limsup_{n \to \infty} n \cdot \mathrm{eVar}[e_n] \le B^2$ with $B > 0$ and $\alpha \in (0, 1)$,
the interval $(e_n - n^{-1/2}\alpha^{-1/2}B,\; e_n + n^{-1/2}\alpha^{-1/2}B)$ covers $\pi(h)$
with asymptotic $\liminf$-probability at least $1 - \alpha$. -/
public theorem liminf_measureReal_mcmcEstimator_stationary_asymp_ci_ge
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {h : X → ℝ} (hh : Measurable h) (hh_int : Integrable h π)
    {B α : ℝ} (hB : 0 < B)
    (hVar : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) *
      eVar[mcmcEstimator h n; TauCeti.Probability.markovChainLaw π κ]) Filter.atTop ≤
        ENNReal.ofReal (B ^ 2))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw π κ).real
        {ω | (∫ y, h y ∂π) ∈
          Set.Ioo (mcmcEstimator h n ω - (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
            (mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)})
      Filter.atTop := by
  let P : Measure (ℕ → X) := markovChainLaw π κ
  let S : ℕ → Set (ℕ → X) := fun n ↦
    {ω | (∫ y, h y ∂π) ∈
      Set.Ioo (mcmcEstimator h n ω - (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
        (mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)}
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hα_pos : 0 < α := hα.1
  let δ : ℝ := ε * B ^ 2 / α
  have hδ : 0 < δ := div_pos (mul_pos hε (sq_pos_of_pos hB)) hα_pos
  have hlt : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P]) Filter.atTop <
      ENNReal.ofReal (B ^ 2 + δ) :=
    hVar.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hδ))
  obtain ⟨N, hN⟩ := (Filter.eventually_lt_of_limsup_lt hlt).exists_forall_of_atTop
  have h_ev : ∀ᶠ n in Filter.atTop, 1 - α - ε ≤ P.real (S n) := by
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hvar_n : (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P] ≤ ENNReal.ofReal (B ^ 2 + δ) :=
      (hN n (le_trans (le_max_left N 1) hn)).le
    let a : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B
    have ha_pos : 0 < a := by
      refine mul_pos (mul_pos ?_ ?_) hB
      · exact Real.rpow_pos_of_pos hnR _
      · exact Real.rpow_pos_of_pos hα_pos _
    let c : ℝ≥0 := ⟨a, ha_pos.le⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ ha_pos.ne' (congrArg NNReal.toReal h0)
    have ha_sq : a ^ 2 = B ^ 2 / ((n : ℝ) * α) := by
      have hn_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
        norm_num [Real.rpow_neg_one]
      have hα_sq : (α ^ (-(1 / 2 : ℝ))) ^ 2 = α⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
        norm_num [Real.rpow_neg_one]
      calc a ^ 2
          = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (α ^ (-(1 / 2 : ℝ))) ^ 2 * B ^ 2 := by ring
        _ = (n : ℝ)⁻¹ * α⁻¹ * B ^ 2 := by rw [hn_sq, hα_sq]
        _ = B ^ 2 / ((n : ℝ) * α) := by ring
    have hc_sq_pos : 0 < (c : ℝ≥0∞) ^ 2 := by
      have hcsq : (c : ℝ≥0∞) ^ 2 = ENNReal.ofReal (a ^ 2) := by
        rw [← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg a)]
        congr 1
      rw [hcsq]
      exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha_pos)
    have hcheb := ProbabilityTheory.meas_ge_le_evariance_div_sq
      (aestronglyMeasurable_mcmcEstimator hh (n := n) (P := P)) hc_ne
    have hmean : P[mcmcEstimator h n] = ∫ y, h y ∂π :=
      integral_mcmcEstimator_stationary hπ hh_int hn_pos
    have hcompl_eq : (S n)ᶜ = {ω | (c : ℝ) ≤ |mcmcEstimator h n ω - P[mcmcEstimator h n]|} := by
      have hc_eq_a : (c : ℝ) = a := rfl
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Ioo, S, hmean, hc_eq_a, a]
      rw [← not_lt, abs_lt]
      constructor <;> intro h h' <;> apply h <;> constructor <;> linarith [h'.1, h'.2]
    have hS_meas : MeasurableSet (S n) :=
      (measurableSet_lt (measurable_mcmcEstimator hh |>.sub measurable_const)
        measurable_const).inter
        (measurableSet_lt measurable_const (measurable_mcmcEstimator hh |>.add measurable_const))
    have h_div_le : eVar[mcmcEstimator h n; P] / (c : ℝ≥0∞) ^ 2 ≤
        ENNReal.ofReal (((B ^ 2 + δ) * α) / B ^ 2) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc_sq_pos.ne')
        (Or.inl (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne)]
      have hc_eq : (c : ℝ≥0∞) ^ 2 = ENNReal.ofReal (B ^ 2 / ((n : ℝ) * α)) := by
        rw [← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        congr 1; ext; rw [NNReal.coe_pow]; exact ha_sq
      rw [hc_eq, ← ENNReal.ofReal_mul (by positivity)]
      have hprod : (((B ^ 2 + δ) * α) / B ^ 2) * (B ^ 2 / ((n : ℝ) * α)) =
          (B ^ 2 + δ) / (n : ℝ) := by
        field_simp [hB.ne', hα_pos.ne', hnR.ne']
      rw [hprod, ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_natCast,
        ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
      exact hvar_n
    have hreal_compl : P.real (S n)ᶜ ≤ α + ε := by
      rw [hcompl_eq, measureReal_def]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcheb.trans h_div_le)
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      have hval : ((B ^ 2 + δ) * α) / B ^ 2 = α + ε := by
        simp only [δ]
        field_simp [hB.ne', hα_pos.ne']
      exact hle.trans_eq hval
    have hcompl_add := measureReal_compl (μ := P) hS_meas
    rw [probReal_univ] at hcompl_add
    linarith
  have hS_bdd := probReal_boundedUnder P S
  have hle_liminf : 1 - α - ε ≤ Filter.liminf (fun n : ℕ ↦ P.real (S n)) Filter.atTop := by
    calc 1 - α - ε
        = Filter.liminf (fun _ : ℕ ↦ 1 - α - ε) Filter.atTop := by simp
      _ ≤ Filter.liminf (fun n : ℕ ↦ P.real (S n)) Filter.atTop :=
          Filter.liminf_le_liminf h_ev
            ⟨1 - α - ε, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ le_rfl)⟩
            hS_bdd.2.isCoboundedUnder_ge
  linarith

/-- Non-stationary asymptotic conservative $1 - \alpha$ confidence interval from a variance bound:
for an ergodic Markov kernel $\kappa$ with stationary probability measure $\pi$, a $\pi$-integrable
measurable observable $h$ satisfying
$\limsup_{n \to \infty} n \cdot \mathrm{eVar}[e_n] \le B^2$ ($B > 0$), $\alpha \in (0, 1)$, and
$\varepsilon > 0$, for $\pi$-almost every initial state $x$ the interval
$(e_n - (1 + \varepsilon)n^{-1/2}\alpha^{-1/2}B,\; e_n + (1 + \varepsilon)n^{-1/2}\alpha^{-1/2}B)$
has asymptotic $\liminf$-coverage at least $1 - \alpha$. -/
public theorem ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} (herg : IsErgodicMarkovChain κ π)
    {h : X → ℝ} (hh : Measurable h) (hh_int : Integrable h π) {B α ε : ℝ} (hB : 0 < B)
    (hVar : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) *
      eVar[mcmcEstimator h n; TauCeti.Probability.markovChainLaw π κ]) Filter.atTop ≤
        ENNReal.ofReal (B ^ 2))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᵐ x ∂π, 1 - α ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
        {ω | (∫ y, h y ∂π) ∈ Set.Ioo
          (mcmcEstimator h n ω - (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
          (mcmcEstimator h n ω + (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)})
      Filter.atTop := by
  have hprob : IsProbabilityMeasure π := herg.isProbabilityMeasure
  have hstat := liminf_measureReal_mcmcEstimator_stationary_asymp_ci_ge
    herg.invariant hh hh_int hB hVar hα
  have hc : 0 < ε * α ^ (-(1 / 2 : ℝ)) * B :=
    mul_pos (mul_pos hε (Real.rpow_pos_of_pos hα.1 _)) hB
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hstat_ab : 1 - α ≤ Filter.liminf (fun n : ℕ ↦ (markovChainLaw π κ).real
      {ω | (∫ y, h y ∂π) ∈
        Set.Ioo (mcmcEstimator h n ω + (-((n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)))
          (mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)})
      Filter.atTop := by
    refine hstat.trans_eq (congrArg (Filter.liminf · Filter.atTop) (funext fun n ↦ ?_))
    refine congrArg (markovChainLaw π κ).real (Set.ext fun ω ↦ ?_)
    simp [sub_eq_add_neg]
  filter_upwards [ae_liminf_measureReal_mcmcEstimator_nonstationary_Ioo_ge
    herg hh hc hr hstat_ab] with x hx
  refine hx.trans_eq (congrArg (Filter.liminf · Filter.atTop) (funext fun n ↦ ?_))
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  have h1 : mcmcEstimator h n ω + (-((n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)) -
      ε * α ^ (-(1 / 2 : ℝ)) * B * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      mcmcEstimator h n ω - (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B := by ring
  have h2 : mcmcEstimator h n ω + (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B +
      ε * α ^ (-(1 / 2 : ℝ)) * B * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
      mcmcEstimator h n ω + (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B := by ring
  rw [h1, h2]

/-- Real-variance $L^2(\pi)$ version of the non-stationary asymptotic $1 - \alpha$ confidence
interval: assuming $h \in L^2(\pi)$, eventual boundedness above of $n \cdot \mathrm{Var}[e_n]$, and
$\limsup_{n \to \infty} n \cdot \mathrm{Var}[e_n] \le B^2$ ($B > 0$), the enlarged interval
$(e_n - (1 + \varepsilon)n^{-1/2}\alpha^{-1/2}B,\; e_n + (1 + \varepsilon)n^{-1/2}\alpha^{-1/2}B)$
has asymptotic $\liminf$-coverage at least $1 - \alpha$ from $\pi$-almost every initial state. -/
public theorem ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge_of_memLp
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} (herg : IsErgodicMarkovChain κ π)
    {h : X → ℝ} (hh : Measurable h) (hh_memLp : MemLp h 2 π) {B α ε : ℝ} (hB : 0 < B)
    (hVar_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (n : ℝ) * Var[mcmcEstimator h n; TauCeti.Probability.markovChainLaw π κ]))
    (hVar : Filter.limsup
      (fun n : ℕ ↦ (n : ℝ) * Var[mcmcEstimator h n; TauCeti.Probability.markovChainLaw π κ])
      Filter.atTop ≤ B ^ 2)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∀ᵐ x ∂π, 1 - α ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
        {ω | (∫ y, h y ∂π) ∈ Set.Ioo
          (mcmcEstimator h n ω - (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)
          (mcmcEstimator h n ω + (1 + ε) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 2 : ℝ)) * B)})
      Filter.atTop := by
  have hprob : IsProbabilityMeasure π := herg.isProbabilityMeasure
  let P : Measure (ℕ → X) := markovChainLaw π κ
  have h_evar_eq : ∀ n : ℕ,
      (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P] =
        ENNReal.ofReal ((n : ℝ) * Var[mcmcEstimator h n; P]) :=
    fun n ↦ by
      have hLp := memLp_mcmcEstimator_stationary herg.invariant hh_memLp (n := n)
      rw [← ofReal_variance hLp, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hVar_enn : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P])
      Filter.atTop ≤ ENNReal.ofReal (B ^ 2) := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hlt := Filter.eventually_lt_add_pos_of_limsup_le hVar_bdd hVar (NNReal.coe_pos.mpr hδ)
    have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P] ≤ ENNReal.ofReal (B ^ 2) + (δ : ℝ≥0∞) := by
      filter_upwards [hlt] with n hn
      rw [h_evar_eq n]
      calc ENNReal.ofReal ((n : ℝ) * Var[mcmcEstimator h n; P])
          ≤ ENNReal.ofReal (B ^ 2 + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hn.le
        _ = ENNReal.ofReal (B ^ 2) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (sq_nonneg B) (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
    exact Filter.limsup_le_of_le (u := fun n : ℕ ↦ (n : ℝ≥0∞) * eVar[mcmcEstimator h n; P])
      (by isBoundedDefault) h_ev
  exact ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge
    herg hh (hh_memLp.integrable one_le_two) hB hVar_enn hα hε

private lemma ninetyFive_ci_coeff_lt :
    (1 + (1 / 1000 : ℝ)) * (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) < (4.48 : ℝ) := by
  have hinv : (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 20 := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv,
      Real.sqrt_eq_rpow]
  rw [hinv]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Numerical 95% asymptotic confidence interval specialization ($\alpha = 1/20$,
$\varepsilon = 1/1000$): under an asymptotic variance bound
$\limsup_{n \to \infty} n \cdot \mathrm{eVar}[e_n] \le B^2$ ($B > 0$), for $\pi$-almost every
initial state $x$ the interval $(e_n - 4.48 B / \sqrt{n},\; e_n + 4.48 B / \sqrt{n})$ has
asymptotic $\liminf$-coverage at least $19 / 20$. -/
public theorem ae_liminf_measureReal_mcmcEstimator_ninetyFive_ci_ge
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} (herg : IsErgodicMarkovChain κ π)
    {h : X → ℝ} (hh : Measurable h) (hh_int : Integrable h π) {B : ℝ} (hB : 0 < B)
    (hVar : Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) *
      eVar[mcmcEstimator h n; TauCeti.Probability.markovChainLaw π κ]) Filter.atTop ≤
        ENNReal.ofReal (B ^ 2)) :
    ∀ᵐ x ∂π, (19 / 20 : ℝ) ≤ Filter.liminf
      (fun n : ℕ ↦ (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).real
        {ω | (∫ y, h y ∂π) ∈
          Set.Ioo (mcmcEstimator h n ω - 4.48 * B / Real.sqrt n)
            (mcmcEstimator h n ω + 4.48 * B / Real.sqrt n)})
      Filter.atTop := by
  have h1 := ae_liminf_measureReal_mcmcEstimator_asymp_ci_ge herg hh hh_int hB hVar
    (α := 1 / 20) (ε := 1 / 1000) (by norm_num) (by norm_num)
  filter_upwards [h1] with x hx
  let Px := markovChainLaw (Measure.dirac x) κ
  have hprob : IsProbabilityMeasure π := herg.isProbabilityMeasure
  let S₁ : ℕ → Set (ℕ → X) := fun n ↦
    {ω | (∫ y, h y ∂π) ∈ Set.Ioo
      (mcmcEstimator h n ω - (1 + (1 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) * B)
      (mcmcEstimator h n ω + (1 + (1 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) * B)}
  let S₂ : ℕ → Set (ℕ → X) := fun n ↦
    {ω | (∫ y, h y ∂π) ∈ Set.Ioo
      (mcmcEstimator h n ω - 4.48 * B / Real.sqrt n)
      (mcmcEstimator h n ω + 4.48 * B / Real.sqrt n)}
  have h_ev : ∀ᶠ n in Filter.atTop, Px.real (S₁ n) ≤ Px.real (S₂ n) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono fun ω hω ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hrad_eq : (1 + (1 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) * B =
        ((1 + (1 / 1000 : ℝ)) * (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ))) * B / Real.sqrt n := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      ring
    have hrad_le : (1 + (1 / 1000 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (1 / 20 : ℝ) ^ (-(1 / 2 : ℝ)) * B ≤ 4.48 * B / Real.sqrt n := by
      rw [hrad_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ninetyFive_ci_coeff_lt.le hB.le) hsqrt_pos.le
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hS₁_bdd := probReal_boundedUnder Px S₁
  have hS₂_bdd := probReal_boundedUnder Px S₂
  have hlim : Filter.liminf (fun n ↦ Px.real (S₁ n)) Filter.atTop ≤
      Filter.liminf (fun n ↦ Px.real (S₂ n)) Filter.atTop :=
    Filter.liminf_le_liminf h_ev hS₁_bdd.1 hS₂_bdd.2.isCoboundedUnder_ge
  dsimp only [Px, S₁, S₂] at hlim
  linarith [hx, hlim]

end AsymptoticCI

/-! ### 3. Uncountable Continuous-State-Space Correlated Markov Chain Witness -/

section Witness

/-- The uniform probability measure on $[0, 1] \subset \mathbb{R}$, obtained by restricting
Lebesgue measure to `Set.Icc (0 : ℝ) 1`. -/
@[expose] public noncomputable def unitIntervalLebesgue : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `Papers.arxiv_2012_02816.unitIntervalLebesgue`. -/
public theorem unitIntervalLebesgue_def :
    unitIntervalLebesgue = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `Papers.arxiv_2012_02816.unitIntervalLebesgue` is a probability measure on $\mathbb{R}$. -/
public instance instIsProbabilityMeasureUnitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue :=
  ⟨by rw [unitIntervalLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- `Papers.arxiv_2012_02816.unitIntervalLebesgue` has no atoms (`NullSingletonClass`). -/
public instance instNullSingletonClassUnitIntervalLebesgue :
    NullSingletonClass unitIntervalLebesgue :=
  ⟨fun x ↦ by rw [unitIntervalLebesgue_def, Measure.restrict_apply (measurableSet_singleton x)]
              exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩

/-- Half-mass identity `unitIntervalLebesgue (Set.Ioi (1 / 2 : ℝ)) = 1 / 2`. -/
public theorem unitIntervalLebesgue_Ioi_half :
    unitIntervalLebesgue (Set.Ioi (1 / 2 : ℝ)) = 1 / 2 := by
  rw [unitIntervalLebesgue_def, Measure.restrict_apply measurableSet_Ioi]
  have hinter : Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
  rw [hinter, Real.volume_Ioc]
  norm_num [ENNReal.ofReal_div_of_pos]

/-- Lazy uniform-refresh Markov kernel on $\mathbb{R}$: from $x \in \mathbb{R}$, stay at $x$ with
probability $1/2$ and draw uniformly from $[0, 1]$ with probability $1/2$. -/
@[expose] public noncomputable def lazyUnitRefreshKernel : Kernel ℝ ℝ where
  toFun x := (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • unitIntervalLebesgue
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hid : Measurable fun x : ℝ ↦ Measure.dirac x B := by
      simpa only [Kernel.id_apply] using (Kernel.id : Kernel ℝ ℝ).measurable_coe hB
    exact (measurable_const.mul hid).add measurable_const

/-- Definitional unfolding of `Papers.arxiv_2012_02816.lazyUnitRefreshKernel`. -/
public theorem lazyUnitRefreshKernel_def :
    (lazyUnitRefreshKernel : ℝ → Measure ℝ) =
      fun x ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • unitIntervalLebesgue := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2012_02816.lazyUnitRefreshKernel`. -/
@[simp, grind =]
public theorem lazyUnitRefreshKernel_apply (x : ℝ) :
    lazyUnitRefreshKernel x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • unitIntervalLebesgue := rfl

/-- `Papers.arxiv_2012_02816.lazyUnitRefreshKernel` is a Markov kernel. -/
public instance instIsMarkovKernelLazyUnitRefreshKernel : IsMarkovKernel lazyUnitRefreshKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp [lazyUnitRefreshKernel_apply, ENNReal.inv_two_add_inv_two]

private lemma lazyUnitRefreshKernel_comp_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    lazyUnitRefreshKernel ∘ₘ μ =
      (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • unitIntervalLebesgue := by
  ext B hB
  have hid : Measurable fun x : ℝ ↦ Measure.dirac x B := by
    simpa only [Kernel.id_apply] using (Kernel.id : Kernel ℝ ℝ).measurable_coe hB
  have hint_id : ∫⁻ x, Measure.dirac x B ∂μ = μ B := by
    have hbind : ((Kernel.id : Kernel ℝ ℝ) ∘ₘ μ) B = ∫⁻ x, Kernel.id x B ∂μ :=
      Measure.bind_apply hB (Kernel.id : Kernel ℝ ℝ).aemeasurable
    simpa only [Measure.id_comp, Kernel.id_apply] using hbind.symm
  rw [Measure.bind_apply hB lazyUnitRefreshKernel.aemeasurable]
  simp only [lazyUnitRefreshKernel_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hid, hint_id, lintegral_const,
    measure_univ, mul_one]

/-- `Papers.arxiv_2012_02816.unitIntervalLebesgue` is invariant under
`Papers.arxiv_2012_02816.lazyUnitRefreshKernel`. -/
public theorem invariant_lazyUnitRefreshKernel :
    lazyUnitRefreshKernel.Invariant unitIntervalLebesgue := by
  rw [Kernel.Invariant, lazyUnitRefreshKernel_comp_eq, ← add_smul, one_div,
    ENNReal.inv_two_add_inv_two, one_smul]

/-- `Papers.arxiv_2012_02816.lazyUnitRefreshKernel` is `unitIntervalLebesgue`-irreducible. -/
public theorem isIrreducible_lazyUnitRefreshKernel :
    Kernel.IsIrreducible unitIntervalLebesgue lazyUnitRefreshKernel := by
  refine ⟨fun A hA hpos a ↦ ⟨1, ?_⟩⟩
  rw [pow_one, lazyUnitRefreshKernel_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by simp) hpos.ne') le_add_self

/-- Exact $n$-step transition law of `Papers.arxiv_2012_02816.lazyUnitRefreshKernel`:
$\kappa^n(x, \cdot) = 2^{-n} \delta_x + (1 - 2^{-n})\pi$ for all $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
public theorem pow_lazyUnitRefreshKernel_apply (n : ℕ) (x : ℝ) :
    (lazyUnitRefreshKernel ^ n) x =
      ((1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac x +
        (1 - (1 / 2 : ℝ≥0∞) ^ n) • unitIntervalLebesgue := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    simp
  | succ n ih =>
    rw [add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih]
    have hprob_pow : IsProbabilityMeasure (((1 / 2 : ℝ≥0∞) ^ n) • Measure.dirac x +
        (1 - (1 / 2 : ℝ≥0∞) ^ n) • unitIntervalLebesgue) := by
      refine ⟨?_⟩
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      have hle : (1 / 2 : ℝ≥0∞) ^ n ≤ 1 := pow_le_one₀ (by simp) (by simp)
      exact add_tsub_cancel_of_le hle
    rw [lazyUnitRefreshKernel_comp_eq]
    ext B hB
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have h12 : (1 / 2 : ℝ≥0∞) ^ (n + 1) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by
      rw [pow_succ']
    have hcoef : (1 / 2 : ℝ≥0∞) * (1 - (1 / 2 : ℝ≥0∞) ^ n) + (1 / 2 : ℝ≥0∞) =
        1 - (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      have hp : (1 / 2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      have hp1 : (1 / 2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hle1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [hp, hp1, hhalf, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg (by norm_num) n),
        ← ENNReal.ofReal_sub _ (pow_nonneg (by norm_num) (n + 1)),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (by norm_num)]
      congr 1; ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← h12, add_assoc, ← add_mul, hcoef, Nat.add_comm 1 n]

private lemma probTvDist_pow_lazyUnitRefreshKernel_le (n : ℕ) (x : ℝ) :
    probTvDist ((lazyUnitRefreshKernel ^ n) x) unitIntervalLebesgue ≤ (1 / 2 : ℝ) ^ n := by
  have hprob : IsProbabilityMeasure ((lazyUnitRefreshKernel ^ n) x) :=
    IsMarkovKernel.isProbabilityMeasure x
  have h_etv : etvDist ((lazyUnitRefreshKernel ^ n) x) unitIntervalLebesgue ≤
      2 * (1 / 2 : ℝ≥0∞) ^ n := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A _ ↦ ?_
    rw [pow_lazyUnitRefreshKernel_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul, add_comm]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_left (by positivity) tsub_le_self
    · exact mul_le_of_le_one_right (by positivity) prob_le_one
  have htv : tvDist ((lazyUnitRefreshKernel ^ n) x) unitIntervalLebesgue ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [tvDist]
    have hr := ENNReal.toReal_mono (by finiteness) h_etv
    refine hr.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
    norm_num
  rw [probTvDist_def]
  linarith

/-- `Papers.arxiv_2012_02816.lazyUnitRefreshKernel` is polynomially ergodic of order $1$ with
respect to `Papers.arxiv_2012_02816.unitIntervalLebesgue`. -/
public theorem isPolynomiallyErgodic_lazyUnitRefreshKernel :
    IsPolynomiallyErgodic lazyUnitRefreshKernel unitIntervalLebesgue 1 := by
  refine isPolynomiallyErgodic_iff.mpr
    ⟨zero_lt_one, instIsProbabilityMeasureUnitIntervalLebesgue, invariant_lazyUnitRefreshKernel,
      fun _ ↦ 1, fun _ ↦ zero_le_one, fun x n hn ↦ ?_⟩
  have hle_pow : (n : ℕ) ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hle_r : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle_pow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (1 / 2 : ℝ) ^ n ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, Real.rpow_one, one_div, inv_pow]
    exact inv_anti₀ hn_pos hle_r
  simpa using (probTvDist_pow_lazyUnitRefreshKernel_le n x).trans hrpow

/-- `Papers.arxiv_2012_02816.lazyUnitRefreshKernel` is an ergodic Markov chain with stationary
distribution `Papers.arxiv_2012_02816.unitIntervalLebesgue`. -/
public theorem isErgodicMarkovChain_lazyUnitRefreshKernel :
    IsErgodicMarkovChain lazyUnitRefreshKernel unitIntervalLebesgue :=
  isPolynomiallyErgodic_lazyUnitRefreshKernel.isErgodicMarkovChain

/-- Test observable $h = \mathbf{1}_{(1/2, \infty)}$ on $\mathbb{R}$. -/
@[expose] public def upperHalfIndicator (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioi (1 / 2 : ℝ)) 1 x

/-- Definitional unfolding of `Papers.arxiv_2012_02816.upperHalfIndicator`. -/
public theorem upperHalfIndicator_def :
    upperHalfIndicator = Set.indicator (Set.Ioi (1 / 2 : ℝ)) 1 := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2012_02816.upperHalfIndicator`. -/
@[simp, grind =]
public theorem upperHalfIndicator_apply (x : ℝ) :
    upperHalfIndicator x = Set.indicator (Set.Ioi (1 / 2 : ℝ)) 1 x := rfl

/-- Measurability of `Papers.arxiv_2012_02816.upperHalfIndicator`. -/
@[fun_prop]
public theorem measurable_upperHalfIndicator : Measurable upperHalfIndicator :=
  measurable_const.indicator measurableSet_Ioi

/-- Uniform bound $|h(x)| \le 1$ for `Papers.arxiv_2012_02816.upperHalfIndicator`. -/
public theorem abs_upperHalfIndicator_le_one (x : ℝ) : |upperHalfIndicator x| ≤ 1 := by
  simp only [upperHalfIndicator_apply, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

/-- Integrability of `Papers.arxiv_2012_02816.upperHalfIndicator` under
`Papers.arxiv_2012_02816.unitIntervalLebesgue`. -/
public theorem integrable_upperHalfIndicator_unitIntervalLebesgue :
    Integrable upperHalfIndicator unitIntervalLebesgue :=
  Integrable.of_bound measurable_upperHalfIndicator.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_upperHalfIndicator_le_one x)

private lemma memLp_upperHalfIndicator_unitIntervalLebesgue :
    MemLp upperHalfIndicator 2 unitIntervalLebesgue :=
  MemLp.of_bound measurable_upperHalfIndicator.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_upperHalfIndicator_le_one x)

private lemma integral_upperHalfIndicator_unitIntervalLebesgue :
    ∫ x, upperHalfIndicator x ∂unitIntervalLebesgue = 1 / 2 := by
  rw [upperHalfIndicator_def, integral_indicator_one measurableSet_Ioi, measureReal_def,
    unitIntervalLebesgue_Ioi_half]
  norm_num

private lemma upperHalfIndicator_sq (x : ℝ) :
    upperHalfIndicator x ^ 2 = upperHalfIndicator x := by
  simp only [upperHalfIndicator_apply, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

/-- Variance $\mathrm{Var}[h; \pi] = 1/4$ of `Papers.arxiv_2012_02816.upperHalfIndicator` under
`Papers.arxiv_2012_02816.unitIntervalLebesgue`. -/
public theorem variance_upperHalfIndicator_unitIntervalLebesgue :
    Var[upperHalfIndicator; unitIntervalLebesgue] = 1 / 4 := by
  rw [variance_eq_sub memLp_upperHalfIndicator_unitIntervalLebesgue]
  have hsq : ∫ x, (upperHalfIndicator ^ 2) x ∂unitIntervalLebesgue = 1 / 2 := by
    simp only [Pi.pow_apply, upperHalfIndicator_sq]
    exact integral_upperHalfIndicator_unitIntervalLebesgue
  rw [hsq, integral_upperHalfIndicator_unitIntervalLebesgue]
  norm_num

private lemma integral_upperHalfIndicator_zero_mul_shift (k : ℕ) :
    ∫ ω, upperHalfIndicator (ω 0) * upperHalfIndicator (ω k)
      ∂(markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel) =
      1 / 4 + (1 / 4) * (1 / 2 : ℝ) ^ k := by
  have hmeas_g : Measurable fun ω : ℕ → ℝ ↦
      upperHalfIndicator (ω 0) * upperHalfIndicator (ω k) :=
    (measurable_upperHalfIndicator.comp (measurable_pi_apply 0)).mul
      (measurable_upperHalfIndicator.comp (measurable_pi_apply k))
  have hint_g : Integrable (fun ω : ℕ → ℝ ↦
      upperHalfIndicator (ω 0) * upperHalfIndicator (ω k))
      (markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (abs_upperHalfIndicator_le_one (ω 0))
        (abs_upperHalfIndicator_le_one (ω k)) (abs_nonneg _) zero_le_one)
  rw [Measure.markovChainLaw_eq_comp, Measure.comp_eq_comp_const_apply] at hint_g ⊢
  rw [Kernel.integral_comp hint_g, Kernel.const_apply]
  have hinner : ∀ x : ℝ,
      ∫ ω, upperHalfIndicator (ω 0) * upperHalfIndicator (ω k)
        ∂(lazyUnitRefreshKernel.markovChainKernel x) =
        upperHalfIndicator x *
          ((1 / 2 : ℝ) ^ k * upperHalfIndicator x + (1 - (1 / 2 : ℝ) ^ k) * (1 / 2)) :=
    fun x ↦ by
      rw [Kernel.markovChainKernel_apply]
      have hae : (fun ω : ℕ → ℝ ↦ upperHalfIndicator (ω 0) * upperHalfIndicator (ω k)) =ᵐ[
          markovChainLaw (Measure.dirac x) lazyUnitRefreshKernel]
          fun ω ↦ upperHalfIndicator x * upperHalfIndicator (ω k) := by
        filter_upwards
          [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero lazyUnitRefreshKernel x]
          with ω hω
        rw [hω]
      rw [integral_congr_ae hae, integral_const_mul]
      have hint_pow : Integrable upperHalfIndicator ((lazyUnitRefreshKernel ^ k) x) :=
        Integrable.of_bound measurable_upperHalfIndicator.aestronglyMeasurable 1
          (Eventually.of_forall fun y ↦ by
            simpa [Real.norm_eq_abs] using abs_upperHalfIndicator_le_one y)
      rw [integral_eval_markovChainLaw_dirac hint_pow, pow_lazyUnitRefreshKernel_apply]
      have hsm1 : Integrable upperHalfIndicator (((1 / 2 : ℝ≥0∞) ^ k) • Measure.dirac x) :=
        (Integrable.of_bound measurable_upperHalfIndicator.aestronglyMeasurable 1
          (Eventually.of_forall fun y ↦ by
            simpa [Real.norm_eq_abs] using abs_upperHalfIndicator_le_one y)).smul_measure
          (ENNReal.pow_lt_top (by simp)).ne
      have hsm2 : Integrable upperHalfIndicator
          ((1 - (1 / 2 : ℝ≥0∞) ^ k) • unitIntervalLebesgue) :=
        integrable_upperHalfIndicator_unitIntervalLebesgue.smul_measure
          (ENNReal.sub_ne_top ENNReal.one_ne_top)
      rw [integral_add_measure hsm1 hsm2, integral_smul_measure, integral_smul_measure,
        integral_dirac upperHalfIndicator x, integral_upperHalfIndicator_unitIntervalLebesgue,
        smul_eq_mul, smul_eq_mul]
      have hp1 : ((1 / 2 : ℝ≥0∞) ^ k).toReal = (1 / 2 : ℝ) ^ k := by
        rw [ENNReal.toReal_pow]; norm_num
      have hp2 : (1 - (1 / 2 : ℝ≥0∞) ^ k).toReal = 1 - (1 / 2 : ℝ) ^ k := by
        rw [ENNReal.toReal_sub_of_le (pow_le_one₀ (by simp) (by simp)) (by simp),
          ENNReal.toReal_one, hp1]
      rw [hp1, hp2]
  simp_rw [hinner]
  have hint_sq : Integrable (fun x ↦ upperHalfIndicator x * upperHalfIndicator x)
      unitIntervalLebesgue :=
    memLp_upperHalfIndicator_unitIntervalLebesgue.integrable_mul
      memLp_upperHalfIndicator_unitIntervalLebesgue
  have hrew : (fun x ↦ upperHalfIndicator x *
      ((1 / 2 : ℝ) ^ k * upperHalfIndicator x + (1 - (1 / 2 : ℝ) ^ k) * (1 / 2))) =
      fun x ↦ (1 / 2 : ℝ) ^ k * (upperHalfIndicator x ^ 2) +
        ((1 - (1 / 2 : ℝ) ^ k) * (1 / 2)) * upperHalfIndicator x := by
    ext x; ring
  rw [hrew, integral_add (by simpa [sq] using hint_sq.const_mul _)
    (integrable_upperHalfIndicator_unitIntervalLebesgue.const_mul _),
    integral_const_mul, integral_const_mul]
  have hfsq : ∫ x, upperHalfIndicator x ^ 2 ∂unitIntervalLebesgue = 1 / 2 := by
    simp_rw [upperHalfIndicator_sq]
    exact integral_upperHalfIndicator_unitIntervalLebesgue
  rw [hfsq, integral_upperHalfIndicator_unitIntervalLebesgue]
  ring

private lemma memLp_eval_upperHalfIndicator (i : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ upperHalfIndicator (ω i)) 2
      (markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel) :=
  MemLp.of_bound (measurable_upperHalfIndicator.comp (measurable_pi_apply i)).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_upperHalfIndicator_le_one (ω i))

/-- Exact lag-$|i - j|$ covariance
$\mathrm{cov}[h(\omega_i), h(\omega_j)] = \frac{1}{4} \cdot 2^{-((i - j) + (j - i))}$ for
`Papers.arxiv_2012_02816.upperHalfIndicator` under the stationary chain of
`Papers.arxiv_2012_02816.lazyUnitRefreshKernel`. -/
public theorem covariance_upperHalfIndicator_lazyUnitRefreshKernel (i j : ℕ) :
    cov[fun ω ↦ upperHalfIndicator (ω i), fun ω ↦ upperHalfIndicator (ω j);
      markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel] =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((i - j) + (j - i)) := by
  let P := markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel
  have h_le : ∀ a b : ℕ, a ≤ b →
      cov[fun ω ↦ upperHalfIndicator (ω a), fun ω ↦ upperHalfIndicator (ω b); P] =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (b - a) := by
    intro a b hab
    have hmp := (invariant_lazyUnitRefreshKernel.measurePreserving_shift_markovChainLaw).iterate a
    have hcov_shift :
        cov[fun ω ↦ upperHalfIndicator (ω a), fun ω ↦ upperHalfIndicator (ω b); P] =
          cov[fun ω ↦ upperHalfIndicator (ω 0), fun ω ↦ upperHalfIndicator (ω (b - a)); P] := by
      have hL : (fun ω : ℕ → ℝ ↦ upperHalfIndicator (ω a)) =
          (fun y : ℕ → ℝ ↦ upperHalfIndicator (y 0)) ∘ (TauCeti.Probability.shift ℝ)^[a] := by
        ext ω; simp [TauCeti.Probability.shift_iterate_apply]
      have hR : (fun ω : ℕ → ℝ ↦ upperHalfIndicator (ω b)) =
          (fun y : ℕ → ℝ ↦ upperHalfIndicator (y (b - a))) ∘
            (TauCeti.Probability.shift ℝ)^[a] := by
        ext ω
        simp only [Function.comp_apply, TauCeti.Probability.shift_iterate_apply]
        congr 2; omega
      have hcm := covariance_map
        (X := fun y : ℕ → ℝ ↦ upperHalfIndicator (y 0))
        (Y := fun y : ℕ → ℝ ↦ upperHalfIndicator (y (b - a)))
        (μ := P) (Z := (TauCeti.Probability.shift ℝ)^[a])
        (by rw [hmp.map_eq]; exact
          (measurable_upperHalfIndicator.comp (measurable_pi_apply 0)).aestronglyMeasurable)
        (by rw [hmp.map_eq]; exact
          (measurable_upperHalfIndicator.comp (measurable_pi_apply (b - a))).aestronglyMeasurable)
        (TauCeti.Probability.measurable_shift_iterate a).aemeasurable
      rw [hL, hR, ← hcm, hmp.map_eq]
    rw [hcov_shift, covariance_eq_sub (memLp_eval_upperHalfIndicator 0)
      (memLp_eval_upperHalfIndicator (b - a))]
    have hm0 : ∫ ω, upperHalfIndicator (ω 0) ∂P = 1 / 2 := by
      rw [integral_eval_markovChainLaw
        (by rw [invariant_lazyUnitRefreshKernel.pow_comp 0]
            exact integrable_upperHalfIndicator_unitIntervalLebesgue),
        invariant_lazyUnitRefreshKernel.pow_comp 0,
        integral_upperHalfIndicator_unitIntervalLebesgue]
    have hmk : ∫ ω, upperHalfIndicator (ω (b - a)) ∂P = 1 / 2 := by
      rw [integral_eval_markovChainLaw
        (by rw [invariant_lazyUnitRefreshKernel.pow_comp (b - a)]
            exact integrable_upperHalfIndicator_unitIntervalLebesgue),
        invariant_lazyUnitRefreshKernel.pow_comp (b - a),
        integral_upperHalfIndicator_unitIntervalLebesgue]
    have hmul : ∫ ω, (upperHalfIndicator (ω 0) * upperHalfIndicator (ω (b - a))) ∂P =
        1 / 4 + (1 / 4) * (1 / 2 : ℝ) ^ (b - a) :=
      integral_upperHalfIndicator_zero_mul_shift (b - a)
    change ∫ ω, (upperHalfIndicator (ω 0) * upperHalfIndicator (ω (b - a))) ∂P -
        (∫ ω, upperHalfIndicator (ω 0) ∂P) * (∫ ω, upperHalfIndicator (ω (b - a)) ∂P) = _
    rw [hmul, hm0, hmk]
    ring
  rcases le_total i j with hij | hji
  · rw [Nat.sub_eq_zero_of_le hij, zero_add]
    exact h_le i j hij
  · rw [covariance_comm, add_comm, Nat.sub_eq_zero_of_le hji, zero_add]
    exact h_le j i hji

private lemma sum_Icc_one_half_pow (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    ring

private lemma sum_Icc_half_pow_dist_le (n : ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤ 3 := by
  have hsplit : Finset.Icc 1 n =
      (Finset.Icc 1 n).filter (· < i) ∪ ({i} ∪ (Finset.Icc 1 n).filter (i < ·)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · intro hj
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inl ⟨hj, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hj, hgt⟩)
    · rintro (⟨hj, _⟩ | rfl | ⟨hj, _⟩)
      · exact hj
      · exact Finset.mem_Icc.mp hi
      · exact hj
  have hd1 : Disjoint ((Finset.Icc 1 n).filter (· < i))
      ({i} ∪ (Finset.Icc 1 n).filter (i < ·)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hj1 hj2
    rcases hj2 with rfl | ⟨_, hj2⟩ <;> omega
  have hd2 : Disjoint ({i} : Finset ℕ) ((Finset.Icc 1 n).filter (i < ·)) := by
    rw [Finset.disjoint_singleton_left]
    simp
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, Nat.sub_self,
    zero_add, pow_zero]
  have hi' := Finset.mem_Icc.mp hi
  have hlt_le : ∑ j ∈ (Finset.Icc 1 n).filter (· < i), (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum_of_injOn (fun j ↦ i - j) ?_ ?_ (fun j hj ↦ ?_)
      (fun _ _ _ ↦ by positivity)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨j, ⟨hj, hjlt⟩, rfl⟩
      omega
    · simp only [Finset.mem_filter] at hj
      rw [Nat.sub_eq_zero_of_le hj.2.le, add_zero]
  have hgt_le : ∑ j ∈ (Finset.Icc 1 n).filter (i < ·), (1 / 2 : ℝ) ^ ((i - j) + (j - i)) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_le_sum_of_injOn (fun j ↦ j - i) ?_ ?_ (fun j hj ↦ ?_)
      (fun _ _ _ ↦ by positivity)
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      rcases hk with ⟨j, ⟨hj, hjgt⟩, rfl⟩
      omega
    · simp only [Finset.mem_filter] at hj
      rw [Nat.sub_eq_zero_of_le hj.2.le, zero_add]
  have hS_le : ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k ≤ 1 := by
    rw [sum_Icc_one_half_pow]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  linarith

/-- Asymptotic variance bound $\limsup_{n \to \infty} n \cdot \mathrm{eVar}[e_n] \le 1^2$ for
`Papers.arxiv_2012_02816.upperHalfIndicator` under the stationary chain of
`Papers.arxiv_2012_02816.lazyUnitRefreshKernel`. -/
public theorem limsup_mul_evariance_mcmcEstimator_lazyUnitRefreshKernel_le :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * eVar[mcmcEstimator upperHalfIndicator n;
      markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel]) Filter.atTop ≤
      ENNReal.ofReal (1 ^ 2) := by
  let P := markovChainLaw unitIntervalLebesgue lazyUnitRefreshKernel
  have h_le_one : ∀ n : ℕ, (n : ℝ≥0∞) * eVar[mcmcEstimator upperHalfIndicator n; P] ≤
      ENNReal.ofReal (1 ^ 2) := by
    intro n
    have hLp : MemLp (mcmcEstimator upperHalfIndicator n) 2 P :=
      memLp_mcmcEstimator_stationary invariant_lazyUnitRefreshKernel
        memLp_upperHalfIndicator_unitIntervalLebesgue
    rw [← ofReal_variance hLp, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hvar : Var[mcmcEstimator upperHalfIndicator n; P] =
          (n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            cov[fun ω ↦ upperHalfIndicator (ω i), fun ω ↦ upperHalfIndicator (ω j); P] := by
        rw [mcmcEstimator_def, variance_const_mul]
        congr 1
        exact variance_fun_sum' fun i _ ↦ memLp_eval_upperHalfIndicator i
      rw [hvar]
      have hsum : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            cov[fun ω ↦ upperHalfIndicator (ω i), fun ω ↦ upperHalfIndicator (ω j); P] ≤
          (n : ℝ) * (3 / 4) := by
        calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
              cov[fun ω ↦ upperHalfIndicator (ω i), fun ω ↦ upperHalfIndicator (ω j); P]
            = ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
                (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((i - j) + (j - i)) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                exact covariance_upperHalfIndicator_lazyUnitRefreshKernel i j
          _ = ∑ i ∈ Finset.Icc 1 n, (1 / 4 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
                (1 / 2 : ℝ) ^ ((i - j) + (j - i)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
          _ ≤ ∑ _i ∈ Finset.Icc 1 n, (1 / 4 : ℝ) * 3 := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                exact mul_le_mul_of_nonneg_left (sum_Icc_half_pow_dist_le n hi) (by norm_num)
          _ = (n : ℝ) * (3 / 4) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                ring
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
              cov[fun ω ↦ upperHalfIndicator (ω i), fun ω ↦ upperHalfIndicator (ω j); P])
          ≤ (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (3 / 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) hn_pos.le
        _ = 3 / 4 := by field_simp [hn_pos.ne']
        _ ≤ 1 ^ 2 := by norm_num
  exact Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall h_le_one)

/-- Joint non-vacuity witness on uncountable $\mathbb{R}$: there exist a Markov kernel $\kappa$,
a continuous (`NullSingletonClass`) stationary probability measure $\pi$, and a bounded measurable
observable $h$ that is genuinely temporally correlated ($\mathrm{cov}[h(X_1), h(X_2)] = 1/8 > 0$,
$\mathrm{Var}_\pi[h] = 1/4 > 0$), $\pi$-irreducible, polynomially ergodic of order $1 > 1/2$,
ergodic, satisfies the asymptotic variance bound $\limsup n\,\mathrm{eVar}[e_n] \le 1^2$, and
satisfies the non-stationary 95% asymptotic confidence interval conclusion for $\pi$-a.e.\ starting
state. -/
public theorem exists_continuous_correlated_mcmc_witness :
    Uncountable ℝ ∧
      ∃ (κ : Kernel ℝ ℝ) (π : Measure ℝ) (h : ℝ → ℝ) (_ : IsMarkovKernel κ),
        IsProbabilityMeasure π ∧ NullSingletonClass π ∧
          π (Set.Ioi (1 / 2 : ℝ)) = 1 / 2 ∧
          κ.Invariant π ∧ Kernel.IsIrreducible π κ ∧
          IsPolynomiallyErgodic κ π 1 ∧ IsErgodicMarkovChain κ π ∧
          Measurable h ∧ (∀ x, |h x| ≤ 1) ∧ Integrable h π ∧
          0 < Var[h; π] ∧ Var[h; π] = 1 / 4 ∧
          0 < cov[fun ω ↦ h (ω 1), fun ω ↦ h (ω 2); markovChainLaw π κ] ∧
          cov[fun ω ↦ h (ω 1), fun ω ↦ h (ω 2); markovChainLaw π κ] = 1 / 8 ∧
          Filter.limsup (fun n : ℕ ↦ (n : ℝ≥0∞) * eVar[mcmcEstimator h n; markovChainLaw π κ])
            Filter.atTop ≤ ENNReal.ofReal (1 ^ 2) ∧
          (∀ᵐ x ∂π, (19 / 20 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦
            (markovChainLaw (Measure.dirac x) κ).real
              {ω | (∫ y, h y ∂π) ∈
                Set.Ioo (mcmcEstimator h n ω - 4.48 * 1 / Real.sqrt n)
                  (mcmcEstimator h n ω + 4.48 * 1 / Real.sqrt n)}) Filter.atTop) := by
  refine ⟨inferInstance, lazyUnitRefreshKernel, unitIntervalLebesgue, upperHalfIndicator,
    instIsMarkovKernelLazyUnitRefreshKernel, instIsProbabilityMeasureUnitIntervalLebesgue,
    instNullSingletonClassUnitIntervalLebesgue, unitIntervalLebesgue_Ioi_half,
    invariant_lazyUnitRefreshKernel, isIrreducible_lazyUnitRefreshKernel,
    isPolynomiallyErgodic_lazyUnitRefreshKernel, isErgodicMarkovChain_lazyUnitRefreshKernel,
    measurable_upperHalfIndicator, abs_upperHalfIndicator_le_one,
    integrable_upperHalfIndicator_unitIntervalLebesgue,
    by rw [variance_upperHalfIndicator_unitIntervalLebesgue]; norm_num,
    variance_upperHalfIndicator_unitIntervalLebesgue, ?_, ?_,
    limsup_mul_evariance_mcmcEstimator_lazyUnitRefreshKernel_le, ?_⟩
  · rw [covariance_upperHalfIndicator_lazyUnitRefreshKernel 1 2]
    norm_num
  · rw [covariance_upperHalfIndicator_lazyUnitRefreshKernel 1 2]
    norm_num
  · exact ae_liminf_measureReal_mcmcEstimator_ninetyFive_ci_ge
      isErgodicMarkovChain_lazyUnitRefreshKernel measurable_upperHalfIndicator
      integrable_upperHalfIndicator_unitIntervalLebesgue zero_lt_one
      limsup_mul_evariance_mcmcEstimator_lazyUnitRefreshKernel_le

end Witness

end Papers.arxiv_2012_02816
