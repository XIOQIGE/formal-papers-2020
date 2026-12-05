module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline,
   "Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation
   Policies: An Analytical Model and Comparison", arXiv:2012.02392,
   https://arxiv.org/abs/2012.02392. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02392.PoissonProcessMartingale
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Squared Customer Delay and AOSD (`arXiv:2012.02392`, Section 3.2.5 & Appendix A.1)

Formalizes the cumulative squared customer waiting time `W'_{HP}`, its three-term decomposition and
evaluation in Appendix A.1 (`sec:Squared-Delay`), the closed-form formula `𝔼[W'_{HP}]`, the Average
Order Squared Delay `AOSD_{HP}`, and the `QP` and `TP` limits (Section 3.2.5) of Wei, Cetinkaya,
and Cline (`arXiv:2012.02392`).

## Main Declarations

* `cumSquaredArrival`, `hybridSquaredDelay_eq_decomp`, `integrable_hybridSquaredDelay`: pathwise
  three-term decomposition and integrability of `W'_{HP}`.
* `integral_firstHittingTime_sq_mul_indicator_le`, `integral_hybridCycleLength_sq_mul_demandCount`,
  `two_mul_integral_hybridCycleLength_mul_sum_arrival`: first and cross terms via exchangeability
  and Gamma–Exponential Fubini integration.
* `martingale_cumSquaredArrival`, `integral_firstHittingTime_cube_mul_indicator_le`,
  `rate_mul_TH_cube_mul_probReal_eq`, `integral_cumSquaredArrival_hybridCycleLength`: third term
  via optional stopping.
* `integral_hybridSquaredDelay`, `AOSD_HP_eq_integral_ratio`,
  `tendsto_integral_hybridSquaredDelay_atTop_TH`, `tendsto_integral_hybridSquaredDelay_atTop_qH`,
  `AOSD_QP_eq_limit_div`, `AOSD_TP_eq_limit_div`, `tendsto_AOSD_HP_atTop_TH`,
  `tendsto_AOSD_HP_atTop_qH`: closed-form `𝔼[W'_{HP}]`, `AOSD_{HP}`, and `QP`/`TP` limits.

## Source correspondence

* Eqs. (23)–(27) (`squareddelay`, `squareddelay-QP`, `squared delay-TP`, `AOSD_HP`,
  `AOSD_QP and TP`, `main.tex:537–566`).
* Appendix A.1 Eqs. (35)–(38) (`eq:quadratic penalty-1`, `first term`, `second term`, `thirdterm`,
  `main.tex:868–911`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

public section

/-! ### Pathwise Decomposition and Integrability (`eq:quadratic penalty-1`) -/

section PathwiseAndIntegrability

/-- Cumulative sum of squared arrival times `∑_{k < N(t)} τ_{k+1}^2` up to time `t`. -/
noncomputable def cumSquaredArrival {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (demandCount T_arr t ω), (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2

theorem cumSquaredArrival_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    cumSquaredArrival T_arr t ω =
      ∑ k ∈ Finset.range (demandCount T_arr t ω), (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2 := by
  rfl

/-- Pathwise three-term decomposition of cumulative squared delay `W'_{HP}`. -/
theorem hybridSquaredDelay_eq_decomp {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) :
    hybridSquaredDelay T_arr qH TH ω =
      (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
          (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) -
        2 * (hybridCycleLength T_arr qH TH ω : ℝ) *
          ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
            (firstHittingTime T_arr (k + 1) ω : ℝ) +
        ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
          (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2 := by
  rw [hybridSquaredDelay_def]
  set L : ℝ := (hybridCycleLength T_arr qH TH ω : ℝ)
  have hexp : ∀ k : ℕ, (L - (firstHittingTime T_arr (k + 1) ω : ℝ)) ^ 2 =
      (L ^ 2 - 2 * L * (firstHittingTime T_arr (k + 1) ω : ℝ)) +
        (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2 := fun k ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring

private lemma measurable_sum_range_arrival_pow {Ω : Type*} [MeasurableSpace Ω]
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) {N : Ω → ℕ} (hN : Measurable N)
    (p : ℕ) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (N ω), (firstHittingTime T_arr (k + 1) ω : ℝ) ^ p) :=
  (measurable_pi_iff.mpr fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦
    (TauCeti.Probability.measurable_arrival hT (k + 1)).coe_nnreal_real.pow_const p).eval_index
    hN

private lemma hybridCycleLength_le_TH {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) : (hybridCycleLength T_arr qH TH ω : ℝ) ≤ (TH : ℝ) := by
  rw [hybridCycleLength_def]; exact NNReal.coe_le_coe.mpr (min_le_right _ _)

private lemma cumSquaredArrival_le_sq_mul_demandCount {Ω : Type*} {T_arr : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop)
    {t s : ℝ≥0} (hts : t ≤ s) :
    cumSquaredArrival T_arr t ω ≤ (s : ℝ) ^ 2 * (demandCount T_arr s ω : ℝ) := by
  rw [cumSquaredArrival_def]
  calc ∑ k ∈ Finset.range (demandCount T_arr t ω), (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2
      ≤ ∑ _ ∈ Finset.range (demandCount T_arr t ω), (s : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_range, demandCount_def] at hk; rw [firstHittingTime_def]
          exact pow_le_pow_left₀ (NNReal.coe_nonneg _)
            ((NNReal.coe_le_coe.mpr ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk)).trans
              (NNReal.coe_le_coe.mpr hts)) 2
    _ = (demandCount T_arr t ω : ℝ) * (s : ℝ) ^ 2 := by simp
    _ ≤ (demandCount T_arr s ω : ℝ) * (s : ℝ) ^ 2 := by
      gcongr; exact TauCeti.Probability.monotone_renewalCountNat T_arr ω hts
    _ = (s : ℝ) ^ 2 * (demandCount T_arr s ω : ℝ) := mul_comm _ _

private lemma sum_range_indicator_demandCount_eq {Ω : Type*} {T_arr : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop)
    (qH : ℕ) (TH : ℝ≥0) (c : ℕ → ℝ) :
    (firstHittingTime T_arr qH ω ≤ TH →
      ∑ n ∈ Finset.range qH, c n * {ω' | demandCount T_arr TH ω' = n}.indicator 1 ω = 0) ∧
    (TH < firstHittingTime T_arr qH ω →
      demandCount T_arr TH ω < qH ∧
      ∑ n ∈ Finset.range qH, c n * {ω' | demandCount T_arr TH ω' = n}.indicator 1 ω =
        c (demandCount T_arr TH ω)) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hqN : qH ≤ demandCount T_arr TH ω := by
      rw [demandCount_def, TauCeti.Probability.le_renewalCountNat_iff hω]; exact hle
    exact Finset.sum_eq_zero fun n hn ↦ by
      have := Finset.mem_range.mp hn
      rw [Set.indicator_of_notMem (fun h ↦ by simp only [Set.mem_ofPred_eq] at h; omega), mul_zero]
  · have hNq : demandCount T_arr TH ω < qH := by
      rw [demandCount_def]; by_contra hge; push Not at hge
      exact hlt.not_ge ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hge)
    refine ⟨hNq, ?_⟩
    rw [Finset.sum_eq_single (demandCount T_arr TH ω)
      (fun n _ hne ↦ by simp [Set.indicator_of_notMem, hne.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hNq) hnot)]
    simp

private lemma truncPoissonThirdFalling_eq_zero_of_le (μ : ℝ≥0) {q : ℕ} (hq : q ≤ 2) :
    truncPoissonThirdFalling μ q = 0 := by
  rw [truncPoissonThirdFalling_def, truncPoissonFallingMoment_def]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt (Nat.min_le_right x q) (by omega)),
      Nat.cast_zero]; rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- Integrability of the first summand `L^2 * N(L)` in the decomposition of `W'_{HP}`. -/
theorem integrable_hybridCycleLength_sq_mul_demandCount (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    Integrable (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
      (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) P := by
  have _ := hindep.isProbabilityMeasure
  have hmeas : Measurable (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
      (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) :=
    ((measurable_hybridCycleLength hT qH TH).coe_nnreal_real.pow_const 2).mul
      (measurable_from_nat.comp (measurable_demandCount_hybridCycleLength hT qH TH))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((TH : ℝ) ^ 2 * (qH : ℝ)) ?_
  filter_upwards [ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hN
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hybridCycleLength_le_TH _ _ _ _) 2)
    (by rw [hN]; exact_mod_cast Nat.min_le_right _ _) (Nat.cast_nonneg _) (sq_nonneg _)

/-- Integrability of `L * ∑_{k < N(L)} τ_{k+1}` in the cross term of `W'_{HP}`. -/
theorem integrable_hybridCycleLength_mul_sum_arrival (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    Integrable (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) *
      ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
        (firstHittingTime T_arr (k + 1) ω : ℝ)) P := by
  have _ := hindep.isProbabilityMeasure
  have hmeas : Measurable (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) *
      ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
        (firstHittingTime T_arr (k + 1) ω : ℝ)) :=
    (measurable_hybridCycleLength hT qH TH).coe_nnreal_real.mul
      (by simpa only [pow_one] using
        measurable_sum_range_arrival_pow hT (measurable_demandCount_hybridCycleLength hT qH TH) 1)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((TH : ℝ) ^ 2 * (qH : ℝ)) ?_
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω hN
  have hL := hybridCycleLength_le_TH T_arr qH TH ω
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
      (firstHittingTime T_arr (k + 1) ω : ℝ) := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hsum_le : ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
      (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ (qH : ℝ) * (TH : ℝ) :=
    calc ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
          (firstHittingTime T_arr (k + 1) ω : ℝ)
        ≤ ∑ _ ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
            (TH : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_range, demandCount_def] at hk; rw [firstHittingTime_def]
          exact (NNReal.coe_le_coe.mpr
            ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk)).trans hL
      _ = (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) * (TH : ℝ) := by simp
      _ ≤ (qH : ℝ) * (TH : ℝ) := by gcongr; rw [hN]; exact_mod_cast Nat.min_le_right _ _
  rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) hsum_nn)]
  exact (mul_le_mul hL hsum_le hsum_nn TH.coe_nonneg).trans_eq (by ring)

/-- Integrability of the third summand `cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω`
in the decomposition of `W'_{HP}`. -/
theorem integrable_cumSquaredArrival_hybridCycleLength (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    Integrable (fun ω ↦ cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω) P := by
  have _ := hindep.isProbabilityMeasure
  have hmeas :
      Measurable (fun ω ↦ cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω) := by
    simp_rw [cumSquaredArrival_def]
    exact measurable_sum_range_arrival_pow hT (measurable_demandCount_hybridCycleLength hT qH TH) 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((TH : ℝ) ^ 2 * (qH : ℝ)) ?_
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω hN
  rw [Real.norm_of_nonneg (by
    rw [cumSquaredArrival_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact (cumSquaredArrival_le_sq_mul_demandCount hω le_rfl).trans
    (mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hybridCycleLength_le_TH _ _ _ _) 2)
      (by rw [hN]; exact_mod_cast Nat.min_le_right _ _) (Nat.cast_nonneg _) (sq_nonneg _))

/-- Integrability of cumulative squared customer delay `W'_{HP}` in one hybrid cycle. -/
theorem integrable_hybridSquaredDelay (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    Integrable (hybridSquaredDelay T_arr qH TH) P := by
  rw [show hybridSquaredDelay T_arr qH TH = fun ω ↦
      ((hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
          (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) -
        2 * ((hybridCycleLength T_arr qH TH ω : ℝ) *
          ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
            (firstHittingTime T_arr (k + 1) ω : ℝ))) +
        cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω from
    funext fun ω ↦ by rw [hybridSquaredDelay_eq_decomp, cumSquaredArrival_def, mul_assoc]]
  exact ((integrable_hybridCycleLength_sq_mul_demandCount hT hindep hlaw qH TH).sub
    ((integrable_hybridCycleLength_mul_sum_arrival hT hindep hlaw qH TH).const_mul 2)).add
    (integrable_cumSquaredArrival_hybridCycleLength hT hindep hlaw qH TH)

end PathwiseAndIntegrability

/-! ### First Term (Eq. 36) -/

section FirstTerm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

private lemma gammaPDFReal_mul_pow_eq (q p : ℕ) (hq : 1 ≤ q) {r x : ℝ} (hr : r ≠ 0) :
    gammaPDFReal q r x * x ^ p =
      ((Nat.descFactorial (q + p - 1) p : ℝ) / r ^ p) * gammaPDFReal (q + p) r x := by
  by_cases hx : 0 ≤ x
  · rw [TauCeti.Probability.gammaPDFReal_nat_eq hq hx, ← Nat.cast_add,
      TauCeti.Probability.gammaPDFReal_nat_eq (by omega) hx]
    have hfac : ((q + p - 1).factorial : ℝ) =
        ((q - 1).factorial : ℝ) * (Nat.descFactorial (q + p - 1) p : ℝ) := by
      have hsub : q + p - 1 - p = q - 1 := by omega
      exact_mod_cast (by rw [← hsub]; exact (Nat.factorial_mul_descFactorial (by omega)).symm)
    have hdesc : (Nat.descFactorial (q + p - 1) p : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    have hpow_x : x ^ (q + p - 1) = x ^ (q - 1) * x ^ p := by
      rw [← pow_add, show q - 1 + p = q + p - 1 by omega]
    rw [hfac, pow_add r q p, hpow_x]; field_simp
  · simp [gammaPDFReal, hx]

private lemma measureReal_Iic_gammaMeasure_nat_eq_prob (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (TH : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    (gammaMeasure (m : ℝ) (rate : ℝ)).real (Set.Iic (TH : ℝ)) =
      P.real {ω | m ≤ demandCount T_arr TH ω} := by
  have _ := hindep.isProbabilityMeasure
  simp only [demandCount_def]
  rw [TauCeti.Probability.measureReal_Iic_gammaMeasure (by exact_mod_cast hm)
      (NNReal.coe_pos.mpr hr),
    measureReal_def, TauCeti.Probability.measure_le_renewalCountNat_of_expMeasure
      hindep hlaw TH (by omega : m ≠ 0),
    ENNReal.toReal_ofReal (TauCeti.regularizedGamma_nonneg _ _)]

private lemma integral_firstHittingTime_pow_mul_indicator_le (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {q : ℕ} (hq : 1 ≤ q) (TH : ℝ≥0) (p : ℕ) :
    ∫ ω, (firstHittingTime T_arr q ω : ℝ) ^ p *
        {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω ∂P =
      ((Nat.descFactorial (q + p - 1) p : ℝ) / (rate : ℝ) ^ p) *
        P.real {ω | q + p ≤ demandCount T_arr TH ω} := by
  have _ := hindep.isProbabilityMeasure
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hr_pos : (0 : ℝ) < (rate : ℝ) := hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqp_pos : (0 : ℝ) < ((q + p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q + p)
  have hlaw_q : HasLaw (fun ω ↦ (firstHittingTime T_arr q ω : ℝ))
      (gammaMeasure (q : ℝ) (rate : ℝ)) P := by
    simpa only [firstHittingTime_def] using
      TauCeti.Probability.hasLaw_arrival_gammaMeasure hindep hlaw (by omega : q ≠ 0)
  let g : ℝ → ℝ := fun x ↦ x ^ p * (Set.Iic (TH : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : Measurable g :=
    (measurable_id.pow_const p).mul (measurable_const.indicator measurableSet_Iic)
  have hind_eq : (fun ω ↦ (firstHittingTime T_arr q ω : ℝ) ^ p *
      {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω) =
      g ∘ fun ω ↦ (firstHittingTime T_arr q ω : ℝ) := funext fun ω ↦ by
    by_cases hle : firstHittingTime T_arr q ω ≤ TH
    · simp [g, hle, NNReal.coe_le_coe.mpr hle]
    · simp [g, hle, mt NNReal.coe_le_coe.mp hle]
  rw [hind_eq, hlaw_q.integral_comp hg_meas.aestronglyMeasurable,
    TauCeti.Probability.integral_gammaMeasure_eq hq_pos hr_pos]
  simp_rw [smul_eq_mul, g]
  have hfac_eq : (fun x : ℝ ↦ gammaPDFReal (q : ℝ) (rate : ℝ) x *
        (x ^ p * (Set.Iic (TH : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) =
      fun x : ℝ ↦ ((Nat.descFactorial (q + p - 1) p : ℝ) / (rate : ℝ) ^ p) *
        (gammaPDFReal ((q + p : ℕ) : ℝ) (rate : ℝ) x *
          (Set.Iic (TH : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x) := funext fun x ↦ by
    rw [← mul_assoc, gammaPDFReal_mul_pow_eq q p hq hr0, mul_assoc]; push_cast; rfl
  have htail : ∫ x : ℝ, gammaPDFReal ((q + p : ℕ) : ℝ) (rate : ℝ) x *
        (Set.Iic (TH : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x =
      (gammaMeasure ((q + p : ℕ) : ℝ) (rate : ℝ)).real (Set.Iic (TH : ℝ)) := by
    have hi : (gammaMeasure ((q + p : ℕ) : ℝ) (rate : ℝ)).real (Set.Iic (TH : ℝ)) =
        ∫ x : ℝ, (Set.Iic (TH : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
          ∂gammaMeasure ((q + p : ℕ) : ℝ) (rate : ℝ) := by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    rw [hi, TauCeti.Probability.integral_gammaMeasure_eq hqp_pos hr_pos]; simp_rw [smul_eq_mul]
  rw [hfac_eq, integral_const_mul, htail,
    measureReal_Iic_gammaMeasure_nat_eq_prob hindep hr hlaw TH (by omega : 1 ≤ q + p)]

private lemma integrable_firstHittingTime_pow_mul_indicator_le [IsProbabilityMeasure P]
    (hT : ∀ n, Measurable (T_arr n)) (q : ℕ) (TH : ℝ≥0) (p : ℕ) :
    Integrable (fun ω ↦ (firstHittingTime T_arr q ω : ℝ) ^ p *
      {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω) P := by
  have hmeas : Measurable (fun ω ↦ (firstHittingTime T_arr q ω : ℝ) ^ p *
      {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω) :=
    ((TauCeti.Probability.measurable_arrival hT q).coe_nnreal_real.pow_const p).mul
      (measurable_const.indicator (TauCeti.Probability.measurable_arrival hT q measurableSet_Iic))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((TH : ℝ) ^ p)
    (Eventually.of_forall fun ω ↦ ?_)
  by_cases hle : firstHittingTime T_arr q ω ≤ TH
  · rw [Set.indicator_of_mem hle, Pi.one_apply, mul_one,
      Real.norm_of_nonneg (pow_nonneg (NNReal.coe_nonneg _) p)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.mpr hle) p
  · rw [Set.indicator_of_notMem hle, mul_zero, norm_zero]; exact pow_nonneg TH.coe_nonneg p

private lemma integrable_indicator_demandCount_eq [IsProbabilityMeasure P]
    (hT : ∀ n, Measurable (T_arr n)) (TH : ℝ≥0) (n : ℕ) :
    Integrable (fun ω ↦ {ω' | demandCount T_arr TH ω' = n}.indicator (1 : Ω → ℝ) ω) P :=
  (integrable_const (1 : ℝ)).indicator
    (TauCeti.Probability.measurable_renewalCountNat hT TH (measurableSet_singleton n))

private lemma integral_indicator_demandCount_eq (hT : ∀ n, Measurable (T_arr n)) (TH : ℝ≥0)
    (n : ℕ) :
    ∫ ω, {ω' | demandCount T_arr TH ω' = n}.indicator (1 : Ω → ℝ) ω ∂P =
      P.real {ω | demandCount T_arr TH ω = n} := by
  simp only [demandCount_def]
  have hm : MeasurableSet {ω' | TauCeti.Probability.renewalCountNat T_arr TH ω' = n} :=
    TauCeti.Probability.measurable_renewalCountNat hT TH (measurableSet_singleton n)
  rw [integral_indicator hm]; simp_rw [Pi.one_apply]; rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Tail-moment identity for Erlang arrival times:
`𝔼[τ_q^2 1_{τ_q ≤ T_H}] = q(q + 1) / λ^2 * ℙ(N(T_H) ≥ q + 2)`. -/
theorem integral_firstHittingTime_sq_mul_indicator_le (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {q : ℕ} (hq : 1 ≤ q) (TH : ℝ≥0) :
    ∫ ω, (firstHittingTime T_arr q ω : ℝ) ^ 2 *
        {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω ∂P =
      (q : ℝ) * ((q : ℝ) + 1) / (rate : ℝ) ^ 2 * P.real {ω | q + 2 ≤ demandCount T_arr TH ω} := by
  have h := integral_firstHittingTime_pow_mul_indicator_le hindep hr hlaw hq TH 2
  have hdesc : (Nat.descFactorial (q + 2 - 1) 2 : ℝ) = (q : ℝ) * ((q : ℝ) + 1) := by
    rw [show q + 2 - 1 = q + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.add_sub_cancel]; push_cast; ring
  rwa [hdesc] at h

/-- Expected stopped product `𝔼[(τ_{q_H} ∧ T_H)^2 N(τ_{q_H} ∧ T_H)]` equal to
`q_H^2 (q_H + 1) / λ^2 * ℙ(N(T_H) ≥ q_H + 2) + T_H^2 ∑_{n < q_H} n ℙ(N(T_H) = n)`. -/
theorem integral_hybridCycleLength_sq_mul_demandCount (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {qH : ℕ} (hqH : 1 ≤ qH) (TH : ℝ≥0) :
    ∫ ω, (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
        (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ∂P =
      (qH : ℝ) ^ 2 * ((qH : ℝ) + 1) / (rate : ℝ) ^ 2 *
          P.real {ω | qH + 2 ≤ demandCount T_arr TH ω} +
        (TH : ℝ) ^ 2 *
          ∑ n ∈ Finset.range qH, (n : ℝ) * P.real {ω | demandCount T_arr TH ω = n} := by
  have _ := hindep.isProbabilityMeasure
  have hae : (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
        (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) =ᵐ[P]
      fun ω ↦ (qH : ℝ) * ((firstHittingTime T_arr qH ω : ℝ) ^ 2 *
          {ω' | firstHittingTime T_arr qH ω' ≤ TH}.indicator (1 : Ω → ℝ) ω) +
        (TH : ℝ) ^ 2 * ∑ n ∈ Finset.range qH,
          (n : ℝ) * {ω' | demandCount T_arr TH ω' = n}.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
      ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω hN
    have hind := sum_range_indicator_demandCount_eq hω qH TH (fun n ↦ (n : ℝ))
    rw [hybridCycleLength_def]
    rcases le_or_gt (firstHittingTime T_arr qH ω) TH with hle | hlt
    · have hqN : qH ≤ demandCount T_arr TH ω := by
        rw [demandCount_def, TauCeti.Probability.le_renewalCountNat_iff hω]; exact hle
      rw [show demandCount T_arr (min (firstHittingTime T_arr qH ω) TH) ω = qH by
          rw [← hybridCycleLength_def, hN, min_eq_right hqN],
        min_eq_left hle, Set.indicator_of_mem hle, Pi.one_apply, hind.1 hle]; ring
    · obtain ⟨hNq, hsum⟩ := hind.2 hlt
      rw [show demandCount T_arr (min (firstHittingTime T_arr qH ω) TH) ω =
          demandCount T_arr TH ω by rw [← hybridCycleLength_def, hN, min_eq_left hNq.le],
        min_eq_right hlt.le, Set.indicator_of_notMem (not_le_of_gt hlt), hsum]; ring
  have h1 := integrable_firstHittingTime_pow_mul_indicator_le (P := P) hT qH TH 2
  have h2 : ∀ n : ℕ, Integrable (fun ω ↦
      (n : ℝ) * {ω' | demandCount T_arr TH ω' = n}.indicator (1 : Ω → ℝ) ω) P := fun n ↦
    (integrable_indicator_demandCount_eq hT TH n).const_mul _
  rw [integral_congr_ae hae, integral_add (h1.const_mul _)
      ((integrable_finsetSum _ fun n _ ↦ h2 n).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun n _ ↦ h2 n,
    integral_firstHittingTime_sq_mul_indicator_le hindep hr hlaw hqH TH]
  simp_rw [integral_const_mul, integral_indicator_demandCount_eq hT TH]; ring

end FirstTerm

/-! ### Second Term via Exchangeability and Fubini (Eq. 37) -/

section SecondTerm

private lemma sum_range_arrival_eq_sum_sub_mul {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (m : ℕ)
    (ω : Ω) :
    ∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ) =
      ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * (T_arr j ω : ℝ) := by
  simp_rw [firstHittingTime_def, TauCeti.Probability.arrival_def, NNReal.coe_sum]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
    have hrew : ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) * (T_arr j ω : ℝ) +
        ∑ j ∈ Finset.range m, (T_arr j ω : ℝ) =
        ∑ j ∈ Finset.range m, ((m + 1 - j : ℕ) : ℝ) * (T_arr j ω : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show m + 1 - j = (m - j) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    linarith

private lemma two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.cast_one, Finset.sum_congr rfl
      (fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show m + 1 - j = (m - j) + 1 by omega, Nat.cast_add, Nat.cast_one]),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

private lemma map_comp_perm_eq (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (σ : Equiv.Perm ℕ) :
    P.map (fun ω i ↦ T_arr (σ i) ω) = P.map (fun ω i ↦ T_arr i ω) := by
  have _ := hindep.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map (T_arr 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hT 0).aemeasurable).mpr inferInstance
  have hpi : P.map (fun ω i ↦ T_arr i ω) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (T_arr 0)) := by
    rw [hindep.map_fun_eq_infinitePi_map hT]; congr 1; ext i : 1
    exact ((hlaw i).identDistrib_nnreal (hlaw 0)).map_eq
  rw [show (fun ω i ↦ T_arr (σ i) ω) = (fun (w : ℕ → ℝ≥0) i ↦ w (σ i)) ∘
      (fun ω i ↦ T_arr i ω) from rfl,
    ← Measure.map_map (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
      (measurable_pi_iff.mpr hT),
    hpi, Measure.map_infinitePi_infinitePi_of_inj σ.injective]

private lemma two_mul_integral_sum_arrival_mul_invariant (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {m : ℕ} {g : ℝ≥0 → ℝ≥0 → ℝ} (hg : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 p.2))
    (hint : ∀ j ∈ Finset.range m,
      Integrable (fun ω ↦ (T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) P) :
    2 * ∫ ω, (∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P =
      ((m : ℝ) + 1) * ∫ ω, (firstHittingTime T_arr m ω : ℝ) *
        g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P := by
  let F : (ℕ → ℝ≥0) → ℝ := fun w ↦ (w 0 : ℝ) * g (∑ i ∈ Finset.range m, w i) (w m)
  have hF_meas : Measurable F := (measurable_pi_apply 0).coe_nnreal_real.mul
    (hg.comp ((Finset.measurable_fun_sum (Finset.range m) fun i _ ↦
      measurable_pi_apply i).prodMk (measurable_pi_apply m)))
  have hswap_eq : ∀ j ∈ Finset.range m,
      ∫ ω, (T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P =
        ∫ ω, (T_arr 0 ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    let σ : Equiv.Perm ℕ := Equiv.swap 0 j
    have hsum_swap : ∀ (w : ℕ → ℝ≥0), ∑ i ∈ Finset.range m, w (σ i) = ∑ i ∈ Finset.range m, w i :=
      fun w ↦ Finset.sum_equiv σ (fun i ↦ by
        simp only [Finset.mem_range, σ]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp only [Equiv.swap_apply_left]; omega
        · rcases eq_or_ne i j with rfl | hij
          · simp only [Equiv.swap_apply_right]; omega
          · simp [Equiv.swap_apply_of_ne_of_ne hi0 hij]) fun _ _ ↦ rfl
    rw [show (fun ω ↦ (T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) =
        fun ω ↦ F (fun i ↦ T_arr (σ i) ω) from funext fun ω ↦ by
          dsimp only [F]
          rw [Equiv.swap_apply_left 0 j, hsum_swap (fun i ↦ T_arr i ω),
            Equiv.swap_apply_of_ne_of_ne (by omega : m ≠ 0) (by omega : m ≠ j)]
          simp [firstHittingTime_def, TauCeti.Probability.arrival_def],
      show (fun ω ↦ (T_arr 0 ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) =
        fun ω ↦ F (fun i ↦ T_arr i ω) from funext fun ω ↦ by
          simp [F, firstHittingTime_def, TauCeti.Probability.arrival_def],
      ← integral_map (measurable_pi_iff.mpr fun i ↦ hT (σ i)).aemeasurable
        hF_meas.aestronglyMeasurable,
      ← integral_map (measurable_pi_iff.mpr hT).aemeasurable hF_meas.aestronglyMeasurable,
      map_comp_perm_eq hT hindep hlaw σ]
  let I0 : ℝ := ∫ ω, (T_arr 0 ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P
  have hL : ∫ ω, (∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P =
      (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ)) * I0 := by
    rw [show (fun ω ↦ (∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g (firstHittingTime T_arr m ω) (T_arr m ω)) = fun ω ↦ ∑ j ∈ Finset.range m,
          ((m - j : ℕ) : ℝ) * ((T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) from
        funext fun ω ↦ by
          rw [sum_range_arrival_eq_sum_sub_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
      integral_finsetSum _ fun j hj ↦ (hint j hj).const_mul _]
    simp_rw [integral_const_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hswap_eq j hj]
  have hR : ∫ ω, (firstHittingTime T_arr m ω : ℝ) *
        g (firstHittingTime T_arr m ω) (T_arr m ω) ∂P = (m : ℝ) * I0 := by
    rw [show (fun ω ↦ (firstHittingTime T_arr m ω : ℝ) *
        g (firstHittingTime T_arr m ω) (T_arr m ω)) = fun ω ↦ ∑ j ∈ Finset.range m,
          (T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω) from funext fun ω ↦ by
        rw [firstHittingTime_def, TauCeti.Probability.arrival_def, NNReal.coe_sum, Finset.sum_mul],
      integral_finsetSum _ hint, Finset.sum_congr rfl fun j hj ↦ hswap_eq j hj,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hL, hR, ← mul_assoc, two_mul_sum_range_sub]; ring

private lemma integral_firstHittingTime_mul_indicator_arrival_interval
    (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {n : ℕ} (hn : 1 ≤ n) (TH : ℝ≥0) :
    ∫ ω, (firstHittingTime T_arr n ω : ℝ) *
        (if (firstHittingTime T_arr n ω : ℝ) ≤ (TH : ℝ) ∧
            (TH : ℝ) < (firstHittingTime T_arr n ω : ℝ) + (T_arr n ω : ℝ)
          then (1 : ℝ) else 0) ∂P =
      (n : ℝ) / ((n : ℝ) + 1) * (TH : ℝ) * P.real {ω | demandCount T_arr TH ω = n} := by
  have _ := hindep.isProbabilityMeasure
  have hr_pos : (0 : ℝ) < (rate : ℝ) := hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hn_pos hr_pos
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr_pos
  have hindep_XY : IndepFun (fun ω ↦ (firstHittingTime T_arr n ω : ℝ))
      (fun ω ↦ (T_arr n ω : ℝ)) P := by
    have hi := (hindep.indepFun_finset (Finset.range n) {n}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) hT).comp
      (Finset.measurable_fun_sum (Finset.range n).attach fun i _ ↦
        (measurable_pi_apply i).coe_nnreal_real)
      ((measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))).coe_nnreal_real)
    refine hi.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_def]
    rw [firstHittingTime_def, TauCeti.Probability.arrival_def, NNReal.coe_sum,
      Finset.sum_attach (Finset.range n) fun i ↦ (T_arr i ω : ℝ)]
  have hlaw_X : HasLaw (fun ω ↦ (firstHittingTime T_arr n ω : ℝ))
      (gammaMeasure (n : ℝ) (rate : ℝ)) P := by
    simpa only [firstHittingTime_def] using
      TauCeti.Probability.hasLaw_arrival_gammaMeasure hindep hlaw (by omega : n ≠ 0)
  have hlaw_XY := hindep_XY.hasLaw_prod hlaw_X (hlaw n)
  let F : ℝ × ℝ → ℝ := fun p ↦
    if 0 ≤ p.1 ∧ p.1 ≤ (TH : ℝ) ∧ (TH : ℝ) < p.1 + p.2 then p.1 else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ measurable_fst measurable_const
    rw [Set.ofPred_and, Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  have hF_int : Integrable F ((gammaMeasure (n : ℝ) (rate : ℝ)).prod (expMeasure (rate : ℝ))) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (TH : ℝ) (Eventually.of_forall fun p ↦ by
      dsimp only [F]; split_ifs with hp
      · rw [Real.norm_of_nonneg hp.1]; exact hp.2.1
      · rw [norm_zero]; exact TH.coe_nonneg)
  have hω_eq : (fun ω ↦ (firstHittingTime T_arr n ω : ℝ) *
        (if (firstHittingTime T_arr n ω : ℝ) ≤ (TH : ℝ) ∧
            (TH : ℝ) < (firstHittingTime T_arr n ω : ℝ) + (T_arr n ω : ℝ)
          then (1 : ℝ) else 0)) =
      F ∘ fun ω ↦ ((firstHittingTime T_arr n ω : ℝ), (T_arr n ω : ℝ)) := funext fun ω ↦ by
    dsimp only [F, Function.comp_def]
    have h0 := NNReal.coe_nonneg (firstHittingTime T_arr n ω)
    split_ifs <;> simp_all
  rw [hω_eq, hlaw_XY.integral_comp hF_meas.aestronglyMeasurable, integral_prod F hF_int]
  have hinner : (fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂expMeasure (rate : ℝ)) =
      (Set.Ioc (0 : ℝ) (TH : ℝ)).indicator
        (fun x : ℝ ↦ x * Real.exp (-((rate : ℝ) * ((TH : ℝ) - x)))) := funext fun x ↦ by
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) (TH : ℝ)
    · rw [Set.indicator_of_mem hx]
      have hset : (fun y : ℝ ↦ F (x, y)) =
          (Set.Ioi ((TH : ℝ) - x)).indicator (fun _ ↦ x) := funext fun y ↦ by
        dsimp only [F, Set.indicator, Set.mem_Ioi]
        by_cases hy : (TH : ℝ) - x < y
        · simp [hy, show 0 ≤ x ∧ x ≤ (TH : ℝ) ∧ (TH : ℝ) < x + y from ⟨hx.1.le, hx.2, by linarith⟩]
        · simp [hy, show ¬ (0 ≤ x ∧ x ≤ (TH : ℝ) ∧ (TH : ℝ) < x + y) from fun hc ↦ hy (by linarith)]
      rw [hset, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        TauCeti.Probability.measureReal_Ioi_expMeasure hr_pos,
        ite_eq_left_iff.mpr fun hc ↦ absurd (sub_nonneg.mpr hx.2) hc, mul_comm]
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ y, F (x, y) = 0 := fun y ↦ by
        dsimp only [F]; split_ifs with hc
        · exact le_antisymm (not_lt.mp fun hlt ↦ hx ⟨hlt, hc.2.1⟩) hc.1
        · rfl
      simp [h0]
  rw [hinner, TauCeti.Probability.integral_gammaMeasure_eq hn_pos hr_pos]; simp_rw [smul_eq_mul]
  have hIoc_eq : (fun x : ℝ ↦ gammaPDFReal (n : ℝ) (rate : ℝ) x *
        (Set.Ioc (0 : ℝ) (TH : ℝ)).indicator
          (fun x ↦ x * Real.exp (-((rate : ℝ) * ((TH : ℝ) - x)))) x) =
      (Set.Ioc (0 : ℝ) (TH : ℝ)).indicator (fun x : ℝ ↦
        ((rate : ℝ) ^ n / ((n - 1).factorial : ℝ) * Real.exp (-((rate : ℝ) * (TH : ℝ)))) *
          x ^ n) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) (TH : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        TauCeti.Probability.gammaPDFReal_nat_eq hn hx.1.le]
      have hexp : Real.exp (-((rate : ℝ) * x)) * Real.exp (-((rate : ℝ) * ((TH : ℝ) - x))) =
          Real.exp (-((rate : ℝ) * (TH : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      have hpow : x ^ (n - 1) * x = x ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [show ((rate : ℝ) ^ n / ((n - 1).factorial : ℝ) * x ^ (n - 1) *
            Real.exp (-((rate : ℝ) * x))) * (x * Real.exp (-((rate : ℝ) * ((TH : ℝ) - x)))) =
          ((rate : ℝ) ^ n / ((n - 1).factorial : ℝ) *
            (Real.exp (-((rate : ℝ) * x)) * Real.exp (-((rate : ℝ) * ((TH : ℝ) - x))))) *
            (x ^ (n - 1) * x) by ring, hexp, hpow]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [hIoc_eq, integral_indicator measurableSet_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le TH.coe_nonneg, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]
  simp only [demandCount_def]
  rw [TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw TH n]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  rw [hfac, mul_pow, pow_succ (TH : ℝ) n]; field_simp

/-- Cross term `2 𝔼[(τ_{q_H} ∧ T_H) ∑_{k < N(τ_{q_H} ∧ T_H)} τ_{k+1}]` equal to
`q_H (q_H + 1)^2 / λ^2 * ℙ(N(T_H) ≥ q_H + 2) + T_H^2 ∑_{n < q_H} n ℙ(N(T_H) = n)`. -/
theorem two_mul_integral_hybridCycleLength_mul_sum_arrival (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {qH : ℕ} (hqH : 1 ≤ qH) (TH : ℝ≥0) :
    2 * ∫ ω, (hybridCycleLength T_arr qH TH ω : ℝ) *
        ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
          (firstHittingTime T_arr (k + 1) ω : ℝ) ∂P =
      (qH : ℝ) * ((qH : ℝ) + 1) ^ 2 / (rate : ℝ) ^ 2 *
          P.real {ω | qH + 2 ≤ demandCount T_arr TH ω} +
        (TH : ℝ) ^ 2 *
          ∑ n ∈ Finset.range qH, (n : ℝ) * P.real {ω | demandCount T_arr TH ω = n} := by
  have _ := hindep.isProbabilityMeasure
  let g1 : ℝ≥0 → ℝ≥0 → ℝ := fun x _ ↦ if x ≤ TH then (x : ℝ) else 0
  have hg1 : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ g1 p.1 p.2) :=
    Measurable.ite (measurableSet_le measurable_fst
      (measurable_const : Measurable fun _ : ℝ≥0 × ℝ≥0 ↦ TH))
      measurable_fst.coe_nnreal_real measurable_const
  let g2 : ℕ → ℝ≥0 → ℝ≥0 → ℝ := fun _ x y ↦ if x ≤ TH ∧ TH < x + y then (1 : ℝ) else 0
  have hg2 : ∀ n, Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ g2 n p.1 p.2) := fun _ ↦
    Measurable.ite ((measurableSet_le measurable_fst
      (measurable_const : Measurable fun _ : ℝ≥0 × ℝ≥0 ↦ TH)).inter
      (measurableSet_lt (measurable_const : Measurable fun _ : ℝ≥0 × ℝ≥0 ↦ TH)
        (measurable_fst.add measurable_snd)))
      measurable_const measurable_const
  have hle_arr : ∀ {m j}, j ∈ Finset.range m → ∀ ω, T_arr j ω ≤ firstHittingTime T_arr m ω := by
    intro m j hj ω; rw [firstHittingTime_def, TauCeti.Probability.arrival_def]
    exact Finset.single_le_sum (fun i _ ↦ (zero_le : 0 ≤ T_arr i ω)) hj
  have hae : (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) *
        ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
          (firstHittingTime T_arr (k + 1) ω : ℝ)) =ᵐ[P]
      fun ω ↦ (∑ k ∈ Finset.range qH, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
          g1 (firstHittingTime T_arr qH ω) (T_arr qH ω) +
        (TH : ℝ) * ∑ n ∈ Finset.range qH,
          (∑ k ∈ Finset.range n, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
            g2 n (firstHittingTime T_arr n ω) (T_arr n ω) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
      ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω hN
    have hiff : ∀ n, (firstHittingTime T_arr n ω ≤ TH ∧
        TH < firstHittingTime T_arr n ω + T_arr n ω) ↔ demandCount T_arr TH ω = n := fun n ↦ by
      rw [demandCount_def, TauCeti.Probability.renewalCountNat_eq_iff hω,
        TauCeti.Probability.arrival_succ, firstHittingTime_def]
    rw [hybridCycleLength_def]
    rcases le_or_gt (firstHittingTime T_arr qH ω) TH with hle | hlt
    · have hqN : qH ≤ demandCount T_arr TH ω := by
        rw [demandCount_def, TauCeti.Probability.le_renewalCountNat_iff hω]; exact hle
      have hsum0 : ∑ n ∈ Finset.range qH,
          (∑ k ∈ Finset.range n, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
            g2 n (firstHittingTime T_arr n ω) (T_arr n ω) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have := Finset.mem_range.mp hn; simp [g2, (hiff n).not.mpr (by omega)]
      rw [show demandCount T_arr (min (firstHittingTime T_arr qH ω) TH) ω = qH by
          rw [← hybridCycleLength_def, hN, min_eq_right hqN],
        min_eq_left hle, hsum0, mul_zero, add_zero]; simp [g1, hle, mul_comm]
    · have hNq : demandCount T_arr TH ω < qH := by
        rw [demandCount_def]; by_contra hge; push Not at hge
        exact hlt.not_ge ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hge)
      have hsum_eq : ∑ n ∈ Finset.range qH,
          (∑ k ∈ Finset.range n, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
            g2 n (firstHittingTime T_arr n ω) (T_arr n ω) =
          ∑ k ∈ Finset.range (demandCount T_arr TH ω), (firstHittingTime T_arr (k + 1) ω : ℝ) := by
        rw [Finset.sum_eq_single (demandCount T_arr TH ω)
          (fun n _ hne ↦ by simp [g2, (hiff n).not.mpr hne.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hNq) hnot)]
        simp [g2, (hiff _).mpr rfl]
      rw [show demandCount T_arr (min (firstHittingTime T_arr qH ω) TH) ω =
          demandCount T_arr TH ω by rw [← hybridCycleLength_def, hN, min_eq_left hNq.le],
        min_eq_right hlt.le, show g1 (firstHittingTime T_arr qH ω) (T_arr qH ω) = 0 from
        by simp [g1, hlt.not_ge], mul_zero, zero_add, hsum_eq]
  have hint1_j : ∀ j ∈ Finset.range qH, Integrable
      (fun ω ↦ (T_arr j ω : ℝ) * g1 (firstHittingTime T_arr qH ω) (T_arr qH ω)) P := fun j hj ↦ by
    refine Integrable.of_bound ((hT j).coe_nnreal_real.mul (hg1.comp
        ((TauCeti.Probability.measurable_arrival hT qH).prodMk (hT qH)))).aestronglyMeasurable
      ((TH : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [g1]; split_ifs with hle
    · rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact (mul_le_mul (NNReal.coe_le_coe.mpr ((hle_arr hj ω).trans hle))
        (NNReal.coe_le_coe.mpr hle) (NNReal.coe_nonneg _) TH.coe_nonneg).trans_eq (sq _).symm
    · simp
  have hint2_j : ∀ n ∈ Finset.range qH, ∀ j ∈ Finset.range n, Integrable
      (fun ω ↦ (T_arr j ω : ℝ) * g2 n (firstHittingTime T_arr n ω) (T_arr n ω)) P :=
    fun n _ j hj ↦ by
      refine Integrable.of_bound ((hT j).coe_nnreal_real.mul ((hg2 n).comp
          ((TauCeti.Probability.measurable_arrival hT n).prodMk (hT n)))).aestronglyMeasurable
        (TH : ℝ) (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [g2]; split_ifs with hcond
      · rw [mul_one, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr ((hle_arr hj ω).trans hcond.1)
      · simp [TH.coe_nonneg]
  have hint_sum : ∀ m (g : ℝ≥0 → ℝ≥0 → ℝ),
      (∀ j ∈ Finset.range m,
        Integrable (fun ω ↦ (T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) P) →
      Integrable (fun ω ↦ (∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g (firstHittingTime T_arr m ω) (T_arr m ω)) P := fun m g hg_int ↦ by
    rw [show (fun ω ↦ (∑ k ∈ Finset.range m, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g (firstHittingTime T_arr m ω) (T_arr m ω)) =
        fun ω ↦ ∑ j ∈ Finset.range m,
          ((m - j : ℕ) : ℝ) * ((T_arr j ω : ℝ) * g (firstHittingTime T_arr m ω) (T_arr m ω)) from
      funext fun ω ↦ by
        rw [sum_range_arrival_eq_sum_sub_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact integrable_finsetSum _ fun j hj ↦ (hg_int j hj).const_mul _
  have hterm1 : 2 * ∫ ω, (∑ k ∈ Finset.range qH, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
        g1 (firstHittingTime T_arr qH ω) (T_arr qH ω) ∂P =
      (qH : ℝ) * ((qH : ℝ) + 1) ^ 2 / (rate : ℝ) ^ 2 *
        P.real {ω | qH + 2 ≤ demandCount T_arr TH ω} := by
    rw [two_mul_integral_sum_arrival_mul_invariant hT hindep hlaw hg1 hint1_j,
      show (fun ω ↦ (firstHittingTime T_arr qH ω : ℝ) *
          g1 (firstHittingTime T_arr qH ω) (T_arr qH ω)) =
        fun ω ↦ (firstHittingTime T_arr qH ω : ℝ) ^ 2 *
          {ω' | firstHittingTime T_arr qH ω' ≤ TH}.indicator (1 : Ω → ℝ) ω from
        funext fun ω ↦ by dsimp only [g1]; split_ifs with hle <;> simp [hle, sq],
      integral_firstHittingTime_sq_mul_indicator_le hindep hr hlaw hqH TH]; ring
  have hterm2 : 2 * ∫ ω, (TH : ℝ) * ∑ n ∈ Finset.range qH,
        (∑ k ∈ Finset.range n, (firstHittingTime T_arr (k + 1) ω : ℝ)) *
          g2 n (firstHittingTime T_arr n ω) (T_arr n ω) ∂P =
      (TH : ℝ) ^ 2 * ∑ n ∈ Finset.range qH, (n : ℝ) * P.real {ω | demandCount T_arr TH ω = n} := by
    rw [integral_const_mul, integral_finsetSum _ (fun n hn ↦ hint_sum n (g2 n) (hint2_j n hn)),
      ← mul_assoc, mul_comm (2 : ℝ) (TH : ℝ), mul_assoc (TH : ℝ) 2 _, Finset.mul_sum, sq,
      mul_assoc (TH : ℝ)]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [two_mul_integral_sum_arrival_mul_invariant hT hindep hlaw (hg2 n) (hint2_j n hn),
        show (fun ω ↦ (firstHittingTime T_arr n ω : ℝ) *
            g2 n (firstHittingTime T_arr n ω) (T_arr n ω)) =
          fun ω ↦ (firstHittingTime T_arr n ω : ℝ) *
            (if (firstHittingTime T_arr n ω : ℝ) ≤ (TH : ℝ) ∧
                (TH : ℝ) < (firstHittingTime T_arr n ω : ℝ) + (T_arr n ω : ℝ)
              then (1 : ℝ) else 0) from funext fun ω ↦ by
          simp [g2, NNReal.coe_le_coe, NNReal.coe_lt_coe, ← NNReal.coe_add],
        integral_firstHittingTime_mul_indicator_arrival_interval hT hindep hr hlaw hn_pos TH]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  rw [integral_congr_ae hae, integral_add (hint_sum qH g1 hint1_j)
      ((integrable_finsetSum _ fun n hn ↦ hint_sum n (g2 n) (hint2_j n hn)).const_mul _),
    mul_add, hterm1, hterm2]

end SecondTerm

/-! ### Third Term via Martingale and Optional Stopping (Eq. 38) -/

section ThirdTerm

private lemma setIntegral_Ioc_two_mul_ite_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in Set.Ioc (0 : ℝ) b, 2 * u * (if a ≤ u then (1 : ℝ) else 0) = b ^ 2 - a ^ 2 := by
  have hae : (fun u : ℝ ↦ 2 * u * (if a ≤ u then (1 : ℝ) else 0)) =ᵐ[volume.restrict (Set.Ioc 0 b)]
      (Set.Ioc a b).indicator (fun u : ℝ ↦ 2 * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ a} = 0))] with u hu hne
    by_cases hau : a < u
    · simp [hau.le, show u ∈ Set.Ioc a b from ⟨hau, hu.2⟩]
    · have hua : u < a := lt_of_le_of_ne (not_lt.mp hau) hne
      simp [hua.not_ge, show u ∉ Set.Ioc a b from fun hm ↦ hua.not_gt hm.1]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left ha), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_id]; ring

private lemma cumSquaredArrival_eq_sub_integral {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (ω : Ω) :
    cumSquaredArrival T_arr t ω =
      (t : ℝ) ^ 2 * (demandCount T_arr t ω : ℝ) -
        ∫ u in (0 : ℝ)..(t : ℝ), 2 * u * (demandCount T_arr u.toNNReal ω : ℝ) := by
  rw [cumSquaredArrival_def]
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop
  · have hsum : ∀ u ∈ Set.Ioc (0 : ℝ) (t : ℝ),
        2 * u * (demandCount T_arr u.toNNReal ω : ℝ) =
          ∑ k ∈ Finset.range (demandCount T_arr t ω),
            2 * u * (if (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ u then (1 : ℝ) else 0) :=
      fun u hu ↦ by
        rw [demandCount_def, demandCount_def,
          TauCeti.Probability.renewalCountNat_eq_sum_range_of_le
            (Real.toNNReal_le_iff_le_coe.mpr hu.2), Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [firstHittingTime_def]; simp [Real.le_toNNReal_iff_coe_le hu.1.le]
    have hint_k : ∀ k : ℕ, IntegrableOn
        (fun u : ℝ ↦ 2 * u * (if (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ u then (1 : ℝ) else 0))
        (Set.Ioc 0 (t : ℝ)) := fun k ↦ by
      rw [show (fun u : ℝ ↦ 2 * u *
            (if (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ u then (1 : ℝ) else 0)) =
          (Set.Ici (firstHittingTime T_arr (k + 1) ω : ℝ)).indicator (fun u : ℝ ↦ 2 * u) from
        funext fun u ↦ by split_ifs <;> simp [*]]
      exact ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      setIntegral_congr_fun measurableSet_Ioc hsum,
      MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_k k]
    have hterm : ∀ k ∈ Finset.range (demandCount T_arr t ω),
        ∫ u in Set.Ioc (0 : ℝ) (t : ℝ),
          2 * u * (if (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ u then (1 : ℝ) else 0) =
        (t : ℝ) ^ 2 - (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2 := fun k hk ↦
      setIntegral_Ioc_two_mul_ite_le (NNReal.coe_nonneg _) (by
        rw [Finset.mem_range, demandCount_def] at hk; rw [firstHittingTime_def]
        exact NNReal.coe_le_coe.mpr ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk))
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_comm (demandCount T_arr t ω : ℝ) ((t : ℝ) ^ 2)]; ring
  · simp [demandCount_def, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω]

private noncomputable def pathSumArrivalPow (p : ℕ) (δ : ℝ≥0) (w : ℕ → ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range (demandCount (fun n x ↦ x n) δ w),
    (firstHittingTime (fun n x ↦ x n) (k + 1) w : ℝ) ^ p

private lemma measurable_pathSumArrivalPow (p : ℕ) (δ : ℝ≥0) :
    Measurable (pathSumArrivalPow p δ) :=
  measurable_sum_range_arrival_pow (fun n ↦ measurable_pi_apply n)
    (TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) δ) p

private lemma pathSumArrivalPow_apply {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (p : ℕ) (δ : ℝ≥0) (ω : Ω) :
    pathSumArrivalPow p δ (fun n ↦ T n ω) =
      ∑ k ∈ Finset.range (demandCount T δ ω), (firstHittingTime T (k + 1) ω : ℝ) ^ p := by
  simp only [pathSumArrivalPow, demandCount_def, firstHittingTime_def, renewalCountNat_pi,
    arrival_pi]

private noncomputable def pathDemandCountAt (δ : ℝ≥0) (w : ℕ → ℝ≥0) : ℝ :=
  (TauCeti.Probability.renewalCountNat (fun n x ↦ x n) δ w : ℝ)

private lemma measurable_pathDemandCountAt (δ : ℝ≥0) : Measurable (pathDemandCountAt δ) :=
  measurable_from_nat.comp
    (TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) δ)

private lemma measurable_finset_sum_wrt' {Ω ι : Type*} (m : MeasurableSpace Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by let _ := m; exact Finset.measurable_fun_sum s hf

private lemma measurable_const_mul_wrt' {Ω : Type*} (m : MeasurableSpace Ω) (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ c * f ω) := by
  let _ := m; exact hf.const_mul c

private lemma stronglyMeasurable_sub_wrt' {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω - g ω) := by let _ := m; exact hf.sub hg

private lemma stronglyMeasurable_of_tendsto_wrt' {Ω : Type*} (m : MeasurableSpace Ω)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable[m] (f n))
    (hlim : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    StronglyMeasurable[m] g := by
  let _ := m
  exact (measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)).stronglyMeasurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

private lemma stronglyMeasurable_cumSquaredArrival (T_arr : ℕ → Ω → ℝ≥0)
    (hT : ∀ n, Measurable (T_arr n)) (t : ℝ≥0) :
    StronglyMeasurable[demandFiltration T_arr hT t] (cumSquaredArrival T_arr t) := by
  have heq : cumSquaredArrival T_arr t = fun ω ↦
      (t : ℝ) ^ 2 * (demandCount T_arr t ω : ℝ) -
        ∫ u in (0 : ℝ)..(t : ℝ), 2 * max 0 u * (demandCount T_arr u.toNNReal ω : ℝ) :=
    funext fun ω ↦ by
      rw [cumSquaredArrival_eq_sub_integral]; congr 1
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [max_eq_right hu.1.le]
  rw [heq]
  have h1 : StronglyMeasurable[demandFiltration T_arr hT t]
      (fun ω ↦ (t : ℝ) ^ 2 * (demandCount T_arr t ω : ℝ)) :=
    (measurable_const_mul_wrt' _ _
      (stronglyMeasurable_demandCount T_arr hT le_rfl).measurable).stronglyMeasurable
  have h2 : StronglyMeasurable[demandFiltration T_arr hT t]
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), 2 * max 0 u * (demandCount T_arr u.toNNReal ω : ℝ)) := by
    let L : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * (2 * (((k : ℝ) / ((n : ℝ) + 1)) * (t : ℝ)) *
        (demandCount T_arr (((k : ℝ≥0) / ((n : ℝ≥0) + 1)) * t) ω : ℝ))
    have hL_meas : ∀ n : ℕ, Measurable[demandFiltration T_arr hT t] (L n) := fun n ↦
      measurable_finset_sum_wrt' _ _ _ fun k hk ↦ measurable_const_mul_wrt' _ _
        (measurable_const_mul_wrt' _ _
          (stronglyMeasurable_demandCount T_arr hT (by
            have hdiv : (k : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_range.mp hk).le) (by positivity)
            simpa using mul_le_mul_of_nonneg_right hdiv t.coe_nonneg)).measurable)
    refine stronglyMeasurable_of_tendsto_wrt' _ hL_meas fun ω ↦ ?_
    let f : ℝ → ℝ := fun u ↦ 2 * max 0 u * (demandCount T_arr u.toNNReal ω : ℝ)
    have hf_mono : Monotone f := fun u v huv ↦ mul_le_mul (by gcongr)
      (monotone_demandCount_real T_arr ω huv) (Nat.cast_nonneg _) (by positivity)
    let a : ℕ → ℕ → ℝ := fun n k ↦ ((k : ℝ) / ((n : ℝ) + 1)) * (t : ℝ)
    have ha0 : ∀ n, a n 0 = 0 := fun n ↦ by simp [a]
    have haN : ∀ n, a n (n + 1) = (t : ℝ) := fun n ↦ by
      dsimp only [a]; push_cast; rw [div_self (by positivity), one_mul]
    have ha_nn : ∀ n k, 0 ≤ a n k := fun n k ↦ by dsimp only [a]; positivity
    have hL_eq : ∀ n, L n ω = ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a n k) :=
      fun n ↦ Finset.sum_congr rfl fun k _ ↦ by
        have htoNN : (a n k).toNNReal = ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) * t := NNReal.coe_injective
          (by rw [Real.coe_toNNReal _ (ha_nn n k)]; simp [a])
        simp [f, a, htoNN, max_eq_right (ha_nn n k)]
    let U : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a n (k + 1))
    have hLU : ∀ n, L n ω ≤ ∫ u in (0 : ℝ)..(t : ℝ), f u ∧
        ∫ u in (0 : ℝ)..(t : ℝ), f u ≤ U n := fun n ↦ by
      have ha_mono : ∀ k, a n k ≤ a n (k + 1) := fun k ↦ by
        dsimp only [a]; gcongr; exact le_add_of_nonneg_right zero_le_one
      have ha_sub : ∀ k, a n (k + 1) - a n k = (t : ℝ) / ((n : ℝ) + 1) := fun k ↦ by
        dsimp only [a]; push_cast; ring
      rw [show ∫ u in (0 : ℝ)..(t : ℝ), f u =
          ∑ k ∈ Finset.range (n + 1), ∫ u in a n k..a n (k + 1), f u from by
        rw [← ha0 n, ← haN n, intervalIntegral.sum_integral_adjacent_intervals
          (fun _ _ ↦ hf_mono.intervalIntegrable (μ := volume))], hL_eq n]
      refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
      · simpa [intervalIntegral.integral_const, smul_eq_mul, ha_sub] using
          intervalIntegral.integral_mono_on (ha_mono k) (intervalIntegrable_const (μ := volume))
            (hf_mono.intervalIntegrable (μ := volume)) fun _ hu ↦ hf_mono hu.1
      · simpa [intervalIntegral.integral_const, smul_eq_mul, ha_sub] using
          intervalIntegral.integral_mono_on (ha_mono k) (hf_mono.intervalIntegrable (μ := volume))
            (intervalIntegrable_const (μ := volume)) fun _ hu ↦ hf_mono hu.2
    have hdiff : Tendsto (fun n : ℕ ↦ U n - L n ω) atTop (𝓝 0) := by
      have hU_sub : ∀ n, U n - L n ω = ((t : ℝ) / ((n : ℝ) + 1)) * (f (t : ℝ) - f 0) := fun n ↦ by
        rw [hL_eq n, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub, ← Finset.mul_sum]
        rw [Finset.sum_range_sub (fun k ↦ f (a n k)) (n + 1), ha0 n, haN n]
      simpa [hU_sub] using (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)).mul_const
        (f (t : ℝ) - f 0)
    simpa using (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..(t : ℝ), f u)).sub
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
        (fun n ↦ sub_nonneg.mpr (hLU n).1) (fun n ↦ sub_le_sub_right (hLU n).2 _))
  exact stronglyMeasurable_sub_wrt' _ h1 h2

/-- Integrability of `cumSquaredArrival T_arr t` at deterministic time `t : ℝ≥0`. -/
theorem integrable_cumSquaredArrival (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) :
    Integrable (cumSquaredArrival T_arr t) P := by
  have heq : cumSquaredArrival T_arr t = fun ω ↦
      ∑ k ∈ Finset.range (demandCount T_arr t ω), (firstHittingTime T_arr (k + 1) ω : ℝ) ^ 2 :=
    funext fun ω ↦ cumSquaredArrival_def T_arr t ω
  rw [heq]
  exact integrable_sum_arrival_le hT hindep hlaw (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) t
    ((continuous_pow 2).intervalIntegrable _ _)

/-- `∑_{k < N(t)} τ_{k+1}^2 - λ t^3 / 3` is a martingale for `demandFiltration`. -/
theorem martingale_cumSquaredArrival (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦
        cumSquaredArrival T_arr t ω - (rate : ℝ) * (t : ℝ) ^ 3 / 3)
      (demandFiltration T_arr hT) P := by
  have _ := hindep.isProbabilityMeasure
  have hM_sm : ∀ t, StronglyMeasurable[demandFiltration T_arr hT t]
      (fun ω ↦ cumSquaredArrival T_arr t ω - (rate : ℝ) * (t : ℝ) ^ 3 / 3) := fun t ↦
    stronglyMeasurable_sub_wrt' _ (stronglyMeasurable_cumSquaredArrival T_arr hT t)
      stronglyMeasurable_const
  refine ⟨hM_sm, fun s t hst ↦ ?_⟩
  obtain ⟨δ, rfl⟩ := exists_add_of_le hst
  let R : Ω → (ℕ → ℝ≥0) := fun ω n ↦ TauCeti.Probability.renewalRestart T_arr s n ω
  have hR_meas : Measurable R :=
    measurable_pi_iff.mpr (TauCeti.Probability.measurable_renewalRestart hT s)
  have hR_ident : IdentDistrib R (fun ω n ↦ T_arr n ω) P P :=
    TauCeti.Probability.identDistrib_renewalRestart_of_expMeasure hT hindep hlaw s
  have hR_indep : IndepFun R (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω) P :=
    indepFun_renewalRestart_history hT hindep hlaw s
  let J0 : Ω → ℝ := fun ω ↦ pathDemandCountAt δ (R ω)
  let J1 : Ω → ℝ := fun ω ↦ pathSumArrivalPow 1 δ (R ω)
  let J2 : Ω → ℝ := fun ω ↦ pathSumArrivalPow 2 δ (R ω)
  have hJ0_ident : IdentDistrib J0 (fun ω ↦ (demandCount T_arr δ ω : ℝ)) P P := by
    rw [show (fun ω ↦ (demandCount T_arr δ ω : ℝ)) = pathDemandCountAt δ ∘ fun ω n ↦ T_arr n ω
      from funext fun ω ↦ by simp [pathDemandCountAt, demandCount_def, renewalCountNat_pi]]
    exact hR_ident.comp (measurable_pathDemandCountAt δ)
  have hJ_ident : ∀ p : ℕ, IdentDistrib (fun ω ↦ pathSumArrivalPow p δ (R ω))
      (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr δ ω),
        (firstHittingTime T_arr (k + 1) ω : ℝ) ^ p) P P := fun p ↦ by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr δ ω),
          (firstHittingTime T_arr (k + 1) ω : ℝ) ^ p) =
        pathSumArrivalPow p δ ∘ fun ω n ↦ T_arr n ω from
      funext fun ω ↦ (pathSumArrivalPow_apply T_arr p δ ω).symm]
    exact hR_ident.comp (measurable_pathSumArrivalPow p δ)
  have hJ0_int : Integrable J0 P :=
    hJ0_ident.symm.integrable_snd (by simpa using integrable_demandCount_pow hT hindep hlaw δ 1)
  have hJ_int : ∀ p : ℕ, Integrable (fun ω ↦ pathSumArrivalPow p δ (R ω)) P := fun p ↦
    (hJ_ident p).symm.integrable_snd (integrable_sum_arrival_le hT hindep hlaw
      (f := fun x : ℝ ↦ x ^ p) (by fun_prop) δ ((continuous_pow p).intervalIntegrable _ _))
  have hJ0_exp : ∫ ω, J0 ω ∂P = (rate : ℝ) * (δ : ℝ) := by
    rw [hJ0_ident.integral_eq, integral_demandCount_eq hT hindep hlaw δ]
  have hJ_exp : ∀ p : ℕ, ∫ ω, pathSumArrivalPow p δ (R ω) ∂P =
      (rate : ℝ) * (δ : ℝ) ^ (p + 1) / ((p : ℝ) + 1) := fun p ↦ by
    rw [(hJ_ident p).integral_eq, integral_sum_arrival_le_eq hT hindep hlaw
      (f := fun x : ℝ ↦ x ^ p) (by fun_prop) δ ((continuous_pow p).intervalIntegrable _ _),
      integral_pow, zero_pow (Nat.succ_ne_zero p), sub_zero]
    ring
  let cΔ : ℝ := (rate : ℝ) * (((s + δ : ℝ≥0) : ℝ) ^ 3 - (s : ℝ) ^ 3) / 3
  let pathΔ : (ℕ → ℝ≥0) → ℝ := fun w ↦
    (s : ℝ) ^ 2 * pathDemandCountAt δ w + 2 * (s : ℝ) * pathSumArrivalPow 1 δ w +
      pathSumArrivalPow 2 δ w - cΔ
  have hpathΔ_meas : Measurable pathΔ :=
    (((measurable_const.mul (measurable_pathDemandCountAt δ)).add
      (measurable_const.mul (measurable_pathSumArrivalPow 1 δ))).add
      (measurable_pathSumArrivalPow 2 δ)).sub measurable_const
  let Δ : Ω → ℝ := pathΔ ∘ R
  have hΔ_int : Integrable Δ P :=
    (((hJ0_int.const_mul _).add ((hJ_int 1).const_mul _)).add (hJ_int 2)).sub (integrable_const _)
  have hΔ_exp : ∫ ω, Δ ω ∂P = 0 := by
    have h1_int : Integrable (fun ω ↦ (s : ℝ) ^ 2 * J0 ω + 2 * (s : ℝ) * J1 ω) P :=
      ((hJ0_int.const_mul _).add ((hJ_int 1).const_mul _)).congr (Eventually.of_forall fun _ ↦ rfl)
    have h2_int : Integrable (fun ω ↦ (s : ℝ) ^ 2 * J0 ω + 2 * (s : ℝ) * J1 ω + J2 ω) P :=
      (h1_int.add (hJ_int 2)).congr (Eventually.of_forall fun _ ↦ rfl)
    change ∫ ω, ((s : ℝ) ^ 2 * J0 ω + 2 * (s : ℝ) * J1 ω + J2 ω - cΔ) ∂P = 0
    rw [integral_sub h2_int (integrable_const _), integral_add h1_int (hJ_int 2),
      integral_add (hJ0_int.const_mul _) ((hJ_int 1).const_mul _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul, hJ0_exp, hJ_exp 1, hJ_exp 2]
    dsimp only [cΔ]; rw [NNReal.coe_add]; norm_num; ring
  have hce_Δ := condExp_eq_const_of_indep_history hT (hpathΔ_meas.comp hR_meas)
    (hR_indep.comp hpathΔ_meas measurable_id) hΔ_exp
  have hae_split : (fun ω ↦ cumSquaredArrival T_arr (s + δ) ω -
        (rate : ℝ) * ((s + δ : ℝ≥0) : ℝ) ^ 3 / 3) =ᵐ[P]
      fun ω ↦ (cumSquaredArrival T_arr s ω - (rate : ℝ) * (s : ℝ) ^ 3 / 3) + Δ ω := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with
      ω hω
    let D : ℕ := demandCount T_arr (s + δ) ω - demandCount T_arr s ω
    have hD_eq : D = demandCount (TauCeti.Probability.renewalRestart T_arr s) δ ω := by
      dsimp only [D, demandCount_def]
      exact (TauCeti.Probability.renewalCountNat_renewalRestart hω s δ).symm
    have hN_add : demandCount T_arr (s + δ) ω = demandCount T_arr s ω + D := by
      have hle : demandCount T_arr s ω ≤ demandCount T_arr (s + δ) ω :=
        TauCeti.Probability.monotone_renewalCountNat T_arr ω (le_self_add (a := s) (b := δ))
      dsimp only [D]; omega
    have hshift_sq : ∀ m : ℕ,
        (firstHittingTime T_arr (demandCount T_arr s ω + m + 1) ω : ℝ) ^ 2 =
          (s : ℝ) ^ 2 + 2 * (s : ℝ) *
            (firstHittingTime (TauCeti.Probability.renewalRestart T_arr s) (m + 1) ω : ℝ) +
            (firstHittingTime (TauCeti.Probability.renewalRestart T_arr s) (m + 1) ω : ℝ) ^ 2 :=
      fun m ↦ by
        have hadd := TauCeti.Probability.add_arrival_renewalRestart hω s m
        rw [← demandCount_def] at hadd
        rw [firstHittingTime_def, firstHittingTime_def, ← hadd, NNReal.coe_add]; ring
    rw [cumSquaredArrival_def, hN_add, Finset.sum_range_add, ← cumSquaredArrival_def]
    simp_rw [hshift_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, mul_comm (D : ℝ) ((s : ℝ) ^ 2)]
    change _ = cumSquaredArrival T_arr s ω - (rate : ℝ) * (s : ℝ) ^ 3 / 3 +
      ((s : ℝ) ^ 2 * J0 ω + 2 * (s : ℝ) * J1 ω + J2 ω - cΔ)
    simp only [J0, J1, J2, R, pathDemandCountAt, pathSumArrivalPow_apply, pow_one, cΔ]
    rw [renewalCountNat_pi, ← demandCount_def, hD_eq]; ring
  have hMs_int :
      Integrable (fun ω ↦ cumSquaredArrival T_arr s ω - (rate : ℝ) * (s : ℝ) ^ 3 / 3) P :=
    ((integrable_cumSquaredArrival hT hindep hlaw s).sub (integrable_const _)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  refine (condExp_congr_ae hae_split).trans ((condExp_add hMs_int hΔ_int _).trans ?_)
  rw [condExp_of_stronglyMeasurable ((demandFiltration T_arr hT).le s) (hM_sm s) hMs_int]
  filter_upwards [hce_Δ] with ω hω
  dsimp only [Pi.add_apply]; rw [hω, add_zero]

/-- Cube tail-moment identity for Erlang arrival times:
`𝔼[τ_q^3 1_{τ_q ≤ T_H}] = q(q + 1)(q + 2) / λ^3 * ℙ(N(T_H) ≥ q + 3)`. -/
theorem integral_firstHittingTime_cube_mul_indicator_le (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {q : ℕ} (hq : 1 ≤ q) (TH : ℝ≥0) :
    ∫ ω, (firstHittingTime T_arr q ω : ℝ) ^ 3 *
        {ω' | firstHittingTime T_arr q ω' ≤ TH}.indicator (1 : Ω → ℝ) ω ∂P =
      (q : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) + 2) / (rate : ℝ) ^ 3 *
        P.real {ω | q + 3 ≤ demandCount T_arr TH ω} := by
  have h := integral_firstHittingTime_pow_mul_indicator_le hindep hr hlaw hq TH 3
  have hdesc : (Nat.descFactorial (q + 3 - 1) 3 : ℝ) =
      (q : ℝ) * ((q : ℝ) + 1) * ((q : ℝ) + 2) := by
    rw [show q + 3 - 1 = q + 2 by omega, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega]
    push_cast; ring
  rwa [hdesc] at h

/-- Poisson probability shift identity:
`λ T_H^3 ℙ(N(T_H) = n) = (n + 3)(n + 2)(n + 1) / λ^2 * ℙ(N(T_H) = n + 3)`. -/
theorem rate_mul_TH_cube_mul_probReal_eq (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (TH : ℝ≥0) (n : ℕ) :
    (rate : ℝ) * (TH : ℝ) ^ 3 * P.real {ω | demandCount T_arr TH ω = n} =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) / (rate : ℝ) ^ 2 *
        P.real {ω | demandCount T_arr TH ω = n + 3} := by
  have _ := hT
  simp only [demandCount_def]
  rw [TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw TH n,
    TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure hindep hlaw TH (n + 3)]
  have hfac : ((n + 3).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  rw [hfac, pow_add, mul_pow]; field_simp

private lemma truncPoissonThirdFalling_eq_sum_add_tail_all (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (q : ℕ) (TH : ℝ≥0) :
    truncPoissonThirdFalling (rate * TH) q =
      (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * P.real {ω | q + 1 ≤ demandCount T_arr TH ω} +
        ∑ m ∈ Finset.range (q + 1),
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * P.real {ω | demandCount T_arr TH ω = m} := by
  have _ := hindep.isProbabilityMeasure
  have hdesc_eq : ∀ m : ℕ, (Nat.descFactorial m 3 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := fun m ↦ by
    rcases lt_or_ge m 3 with hm | hm
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero]; interval_cases m <;> norm_num
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  have hLHS : truncPoissonThirdFalling (rate * TH) q =
      ∫ ω, (Nat.descFactorial (min (demandCount T_arr TH ω) q) 3 : ℝ) ∂P := by
    rw [truncPoissonThirdFalling_def, truncPoissonFallingMoment_def]
    exact ((TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure
        hindep hlaw TH).integral_comp
      (f := fun x : ℕ ↦ (Nat.descFactorial (min x q) 3 : ℝ))
      measurable_from_nat.aestronglyMeasurable).symm
  have hsplit : (fun ω ↦ (Nat.descFactorial (min (demandCount T_arr TH ω) q) 3 : ℝ)) =
      fun ω ↦ (Nat.descFactorial q 3 : ℝ) *
          {ω' | q + 1 ≤ demandCount T_arr TH ω'}.indicator (1 : Ω → ℝ) ω +
        ∑ m ∈ Finset.range (q + 1), (Nat.descFactorial m 3 : ℝ) *
          {ω' | demandCount T_arr TH ω' = m}.indicator (1 : Ω → ℝ) ω := funext fun ω ↦ by
    by_cases hle : q + 1 ≤ demandCount T_arr TH ω
    · rw [Finset.sum_eq_zero fun m hm ↦ by
          have := Finset.mem_range.mp hm
          rw [Set.indicator_of_notMem (fun h ↦ by simp only [Set.mem_ofPred_eq] at h; omega),
            mul_zero],
        min_eq_right (by omega), Set.indicator_of_mem hle, Pi.one_apply, mul_one, add_zero]
    · rw [Finset.sum_eq_single (demandCount T_arr TH ω)
          (fun m _ hne ↦ by simp [Set.indicator_of_notMem, hne.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_of_not_ge hle)) hnot),
        min_eq_left (by omega), Set.indicator_of_notMem hle, mul_zero, zero_add]; simp
  have h1_int : Integrable (fun ω ↦ (Nat.descFactorial q 3 : ℝ) *
      {ω' | q + 1 ≤ demandCount T_arr TH ω'}.indicator (1 : Ω → ℝ) ω) P :=
    ((integrable_const (1 : ℝ)).indicator
      (TauCeti.Probability.measurable_renewalCountNat hT TH measurableSet_Ici)).const_mul _
  have h2_int : ∀ m : ℕ, Integrable (fun ω ↦ (Nat.descFactorial m 3 : ℝ) *
      {ω' | demandCount T_arr TH ω' = m}.indicator (1 : Ω → ℝ) ω) P := fun m ↦
    (integrable_indicator_demandCount_eq hT TH m).const_mul _
  have hm : MeasurableSet {ω' | q + 1 ≤ demandCount T_arr TH ω'} :=
    TauCeti.Probability.measurable_renewalCountNat hT TH measurableSet_Ici
  rw [hLHS, hsplit, integral_add h1_int (integrable_finsetSum _ fun m _ ↦ h2_int m),
    integral_const_mul, integral_finsetSum _ fun m _ ↦ h2_int m, integral_indicator hm]
  simp_rw [integral_const_mul, integral_indicator_demandCount_eq hT TH, hdesc_eq, Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, mul_comm _ (P.real _)]

/-- Expected cumulative squared arrival times up to `τ_{q_H} ∧ T_H`:
`𝔼[∑_{k < N(τ_{q_H} ∧ T_H)} τ_{k+1}^2] = 𝔼[Y_{q_H + 2}^{(3)}] / (3 λ^2)`. -/
theorem integral_cumSquaredArrival_hybridCycleLength (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∫ ω, cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω ∂P =
      truncPoissonThirdFalling (rate * TH) (qH + 2) / (3 * (rate : ℝ) ^ 2) := by
  have _ := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos qH with rfl | hqH
  · have hae0 : (fun ω ↦ cumSquaredArrival T_arr (hybridCycleLength T_arr 0 TH ω) ω) =ᵐ[P] 0 := by
      filter_upwards [ae_demandCount_zero_of_expMeasure hindep hlaw] with ω h0
      rw [hybridCycleLength_def, firstHittingTime_def, TauCeti.Probability.arrival_zero,
        min_eq_left zero_le, cumSquaredArrival_def, h0]; simp
    rw [integral_congr_ae hae0, truncPoissonThirdFalling_eq_zero_of_le _ le_rfl]; simp
  · let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
      cumSquaredArrival T_arr t ω - (rate : ℝ) * (t : ℝ) ^ 3 / 3
    let B : Ω → ℝ := fun ω ↦
      (TH : ℝ) ^ 2 * (demandCount T_arr TH ω : ℝ) + (rate : ℝ) * (TH : ℝ) ^ 3 / 3
    have hN1 : Integrable (fun ω ↦ (demandCount T_arr TH ω : ℝ)) P := by
      simpa using integrable_demandCount_pow hT hindep hlaw TH 1
    have hB_bound : ∀ t : ℝ≥0, t ≤ TH → ∀ᵐ ω ∂P, |M t ω| ≤ B ω := fun t ht ↦
      Eventually.of_forall fun ω ↦ by
        have hC_nn : 0 ≤ cumSquaredArrival T_arr t ω := by
          rw [cumSquaredArrival_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hC_le : cumSquaredArrival T_arr t ω ≤ (TH : ℝ) ^ 2 * (demandCount T_arr TH ω : ℝ) := by
          by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop
          · exact cumSquaredArrival_le_sq_mul_demandCount hω ht
          · simp [cumSquaredArrival_def, demandCount_def,
              TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg hC_nn, abs_of_nonneg (by positivity)]
          exact add_le_add hC_le (by gcongr))
    have hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t : ℝ≥0 ↦ M t ω)
        (Set.Ici (hybridCycleLength T_arr qH TH ω)) (hybridCycleLength T_arr qH TH ω) :=
      Eventually.of_forall fun ω ↦ by
        set L := hybridCycleLength T_arr qH TH ω
        have hc : ContinuousWithinAt (fun t : ℝ≥0 ↦ cumSquaredArrival T_arr t ω) (Set.Ici L) L :=
          ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const (by
            filter_upwards [TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE T_arr L ω] with
              t ht
            simp only [cumSquaredArrival_def, demandCount_def, ht]) rfl
        exact hc.sub
          ((continuous_const.mul (NNReal.continuous_coe.pow 3)).div_const 3).continuousWithinAt
    have hzero := integral_stopped_hybridCycleLength_eq_zero hT hindep hlaw qH TH
      (martingale_cumSquaredArrival hT hindep hlaw)
      ((ae_demandCount_zero_of_expMeasure hindep hlaw).mono fun ω h0 ↦ by
        dsimp only [M]; simp [cumSquaredArrival_def, h0])
      hrc ((hN1.const_mul _).add (integrable_const _)) hB_bound
    have hL3_int : Integrable
        (fun ω ↦ (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ) ^ 3 / 3) P :=
      Integrable.of_bound
        ((((measurable_hybridCycleLength hT qH TH).coe_nnreal_real.pow_const 3).const_mul
          (rate : ℝ)).div_const 3).aestronglyMeasurable
        ((rate : ℝ) * (TH : ℝ) ^ 3 / 3) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          have := hybridCycleLength_le_TH T_arr qH TH ω; gcongr)
    have hsub : ∫ ω, cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω ∂P -
        ∫ ω, (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ) ^ 3 / 3 ∂P = 0 := by
      rwa [← integral_sub (integrable_cumSquaredArrival_hybridCycleLength hT hindep hlaw qH TH)
        hL3_int]
    have hae_L3 : (fun ω ↦ (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ) ^ 3 / 3) =ᵐ[P]
        fun ω ↦ ((rate : ℝ) / 3) * ((firstHittingTime T_arr qH ω : ℝ) ^ 3 *
            {ω' | firstHittingTime T_arr qH ω' ≤ TH}.indicator (1 : Ω → ℝ) ω) +
          ((rate : ℝ) * (TH : ℝ) ^ 3 / 3) *
            ∑ n ∈ Finset.range qH, {ω' | demandCount T_arr TH ω' = n}.indicator (1 : Ω → ℝ) ω := by
      filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with
        ω hω
      have hind := sum_range_indicator_demandCount_eq hω qH TH (fun _ ↦ (1 : ℝ))
      rw [hybridCycleLength_def]
      rcases le_or_gt (firstHittingTime T_arr qH ω) TH with hle | hlt
      · have h0 := hind.1 hle; simp only [one_mul] at h0
        rw [min_eq_left hle, Set.indicator_of_mem hle, Pi.one_apply, h0]; ring
      · obtain ⟨_, h1⟩ := hind.2 hlt; simp only [one_mul] at h1
        rw [min_eq_right hlt.le, Set.indicator_of_notMem hlt.not_ge, h1]; ring
    have h1_int := integrable_firstHittingTime_pow_mul_indicator_le (P := P) hT qH TH 3
    have h2_int := integrable_indicator_demandCount_eq (P := P) hT TH
    have hRHS_eq : ∫ ω, (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ) ^ 3 / 3 ∂P =
        truncPoissonThirdFalling (rate * TH) (qH + 2) / (3 * (rate : ℝ) ^ 2) := by
      rw [integral_congr_ae hae_L3,
        integral_add (h1_int.const_mul _) ((integrable_finsetSum _ fun n _ ↦ h2_int n).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun n _ ↦ h2_int n,
        integral_firstHittingTime_cube_mul_indicator_le hindep hr hlaw hqH TH]
      simp_rw [integral_indicator_demandCount_eq hT TH]
      have hprob_sum : ((rate : ℝ) * (TH : ℝ) ^ 3 / 3) *
            ∑ n ∈ Finset.range qH, P.real {ω | demandCount T_arr TH ω = n} =
          (∑ m ∈ Finset.range (qH + 3),
            (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * P.real {ω | demandCount T_arr TH ω = m}) /
            (3 * (rate : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_div, show qH + 3 = 3 + qH by omega, Finset.sum_range_add,
          show ∑ m ∈ Finset.range 3, (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) *
            P.real {ω | demandCount T_arr TH ω = m} / (3 * (rate : ℝ) ^ 2) = 0 by
              simp [Finset.sum_range_succ], zero_add]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hr_eq := rate_mul_TH_cube_mul_probReal_eq hT hindep hr hlaw TH n
        rw [show 3 + n = n + 3 by omega,
          show ((rate : ℝ) * (TH : ℝ) ^ 3 / 3) * P.real {ω | demandCount T_arr TH ω = n} =
            ((rate : ℝ) * (TH : ℝ) ^ 3 * P.real {ω | demandCount T_arr TH ω = n}) / 3 by ring,
          hr_eq]; push_cast; ring
      rw [hprob_sum, truncPoissonThirdFalling_eq_sum_add_tail_all hT hindep hlaw (qH + 2) TH,
        show qH + 2 + 1 = qH + 3 by omega, add_div]
      have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
      congr 1; set P3 := P.real {ω | qH + 3 ≤ demandCount T_arr TH ω}
      push_cast; field_simp; ring
    linarith

end ThirdTerm

/-! ### Closed-Form `𝔼[W'_{HP}]`, `AOSD_{HP}`, and `QP`/`TP` Limits -/

section SquaredDelayAndLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- Expected cumulative squared customer delay within a hybrid consolidation cycle equals
`𝔼[Y_{q_H + 1} (Y_{q_H + 1} - 1) (Y_{q_H + 1} - 2)] / (3 λ^2)`. -/
theorem integral_hybridSquaredDelay (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∫ ω, hybridSquaredDelay T_arr qH TH ω ∂P =
      truncPoissonThirdFalling (rate * TH) (qH + 1) / (3 * (rate : ℝ) ^ 2) := by
  have _ := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos qH with rfl | hqH
  · have hae0 : hybridSquaredDelay T_arr 0 TH =ᵐ[P] 0 :=
      (ae_demandCount_zero_of_expMeasure hindep hlaw).mono fun ω h0 ↦ by
        rw [Pi.zero_apply, hybridSquaredDelay_def, hybridCycleLength_def, firstHittingTime_def,
          TauCeti.Probability.arrival_zero, min_eq_left zero_le, h0]; simp
    rw [integral_congr_ae hae0, truncPoissonThirdFalling_eq_zero_of_le _ (by decide)]; simp
  · have hdecomp : hybridSquaredDelay T_arr qH TH = fun ω ↦
        ((hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
            (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) -
          2 * ((hybridCycleLength T_arr qH TH ω : ℝ) *
            ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
              (firstHittingTime T_arr (k + 1) ω : ℝ))) +
          cumSquaredArrival T_arr (hybridCycleLength T_arr qH TH ω) ω :=
      funext fun ω ↦ by rw [hybridSquaredDelay_eq_decomp, cumSquaredArrival_def, mul_assoc]
    have h1 := integrable_hybridCycleLength_sq_mul_demandCount hT hindep hlaw qH TH
    have h2 := (integrable_hybridCycleLength_mul_sum_arrival hT hindep hlaw qH TH).const_mul 2
    have h3 := integrable_cumSquaredArrival_hybridCycleLength hT hindep hlaw qH TH
    have h12 : Integrable (fun ω ↦ (hybridCycleLength T_arr qH TH ω : ℝ) ^ 2 *
          (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) -
        2 * ((hybridCycleLength T_arr qH TH ω : ℝ) *
          ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
            (firstHittingTime T_arr (k + 1) ω : ℝ))) P :=
      (h1.sub h2).congr (Eventually.of_forall fun _ ↦ rfl)
    rw [hdecomp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
      integral_hybridCycleLength_sq_mul_demandCount hT hindep hr hlaw hqH TH,
      two_mul_integral_hybridCycleLength_mul_sum_arrival hT hindep hr hlaw hqH TH,
      integral_cumSquaredArrival_hybridCycleLength hT hindep hr hlaw qH TH]
    have hunion : P.real {ω | qH + 2 ≤ demandCount T_arr TH ω} =
        P.real {ω | demandCount T_arr TH ω = qH + 2} +
          P.real {ω | qH + 3 ≤ demandCount T_arr TH ω} := by
      have hdisj : Disjoint {ω : Ω | demandCount T_arr TH ω = qH + 2}
          {ω : Ω | qH + 3 ≤ demandCount T_arr TH ω} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp at h1 h2; omega
      rw [show {ω : Ω | qH + 2 ≤ demandCount T_arr TH ω} =
          {ω : Ω | demandCount T_arr TH ω = qH + 2} ∪
            {ω : Ω | qH + 3 ≤ demandCount T_arr TH ω} by ext ω; simp; omega,
        measureReal_union hdisj
          (TauCeti.Probability.measurable_renewalCountNat hT TH measurableSet_Ici)]
    rw [truncPoissonThirdFalling_eq_sum_add_tail_all hT hindep hlaw (qH + 2) TH,
      truncPoissonThirdFalling_eq_sum_add_tail_all hT hindep hlaw (qH + 1) TH,
      show qH + 2 + 1 = (qH + 1 + 1) + 1 by omega, Finset.sum_range_succ, hunion]
    set S := ∑ m ∈ Finset.range (qH + 1 + 1),
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * P.real {ω | demandCount T_arr TH ω = m}
    set F := ∑ n ∈ Finset.range qH, (n : ℝ) * P.real {ω | demandCount T_arr TH ω = n}
    set P2 := P.real {ω | demandCount T_arr TH ω = qH + 2}
    set P3 := P.real {ω | qH + 3 ≤ demandCount T_arr TH ω}
    have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
    push_cast; field_simp; ring

/-- `AOSD_{HP}` equals the ratio of the expected cumulative squared delay to the expected
consolidated load per cycle. -/
theorem AOSD_HP_eq_integral_ratio (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (p : HybridPolicyParams) :
    AOSD_HP rate p =
      (∫ ω, hybridSquaredDelay T_arr p.qH p.TH ω ∂P) /
        (∫ ω, (demandCount T_arr (hybridCycleLength T_arr p.qH p.TH ω) ω : ℝ) ∂P) := by
  rw [AOSD_HP_def, integral_hybridSquaredDelay hT hindep hr hlaw p.qH p.TH,
    integral_demandCount_hybridCycleLength hT hindep hlaw p.qH p.TH]

private lemma tendsto_truncPoissonFallingMoment_mul_atTop {rate : ℝ≥0} (hr : 0 < rate)
    {q k : ℕ} (hkq : k ≤ q) :
    Tendsto (fun TH : ℝ≥0 ↦ truncPoissonFallingMoment (rate * TH) q k)
      atTop (𝓝 (Nat.descFactorial q k : ℝ)) := by
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b.toNNReal, fun _ hx ↦ Real.toNNReal_le_iff_le_coe.mp hx⟩
  have hlim := (tendsto_truncPoissonFallingMoment_atTop (q := q) (k := k) hkq).comp
    (hcoe.const_mul_atTop (NNReal.coe_pos.mpr hr))
  have hcongr : (fun TH : ℝ≥0 ↦ truncPoissonFallingMoment ((rate : ℝ) * (TH : ℝ)).toNNReal q k) =
      fun TH : ℝ≥0 ↦ truncPoissonFallingMoment (rate * TH) q k := funext fun TH ↦ by
    rw [show ((rate : ℝ) * (TH : ℝ)).toNNReal = rate * TH from
      NNReal.coe_injective (by rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul])]
  rwa [Function.comp_def, hcongr] at hlim

private lemma tendsto_truncPoissonThirdFalling_div_atTop_TH {rate : ℝ≥0} (hr : 0 < rate)
    {qH : ℕ} (hqH : 1 ≤ qH) :
    Tendsto (fun TH : ℝ≥0 ↦ truncPoissonThirdFalling (rate * TH) (qH + 1) / (3 * (rate : ℝ) ^ 2))
      atTop (𝓝 (((qH : ℝ) ^ 3 - (qH : ℝ)) / (3 * (rate : ℝ) ^ 2))) := by
  rcases eq_or_lt_of_le hqH with rfl | hq2
  · simp [truncPoissonThirdFalling_eq_zero_of_le _ (q := 1 + 1) le_rfl]
  · have hlim := tendsto_truncPoissonFallingMoment_mul_atTop hr (q := qH + 1) (k := 3) (by omega)
    have hdesc : (Nat.descFactorial (qH + 1) 3 : ℝ) = (qH : ℝ) ^ 3 - (qH : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one,
        show qH + 1 - 1 = qH by omega, show qH + 1 - 2 = qH - 1 by omega,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hqH]
      push_cast; ring
    rw [hdesc] at hlim
    simpa only [truncPoissonThirdFalling_def] using hlim.div_const (3 * (rate : ℝ) ^ 2)

/-- As `T_H → ∞`, the expected cumulative squared delay under `HP` converges to
`𝔼[W'_{QP}] = (q_H^3 - q_H) / (3 λ^2)`. -/
theorem tendsto_integral_hybridSquaredDelay_atTop_TH (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {qH : ℕ} (hqH : 1 ≤ qH) :
    Tendsto (fun TH : ℝ≥0 ↦ ∫ ω, hybridSquaredDelay T_arr qH TH ω ∂P) atTop
      (𝓝 (((qH : ℝ) ^ 3 - (qH : ℝ)) / (3 * (rate : ℝ) ^ 2))) := by
  simp_rw [integral_hybridSquaredDelay hT hindep hr hlaw qH]
  exact tendsto_truncPoissonThirdFalling_div_atTop_TH hr hqH

private lemma tendsto_truncPoissonFallingMoment_atTop_q (μ : ℝ≥0) (k : ℕ) :
    Tendsto (fun q : ℕ ↦ truncPoissonFallingMoment μ q k) atTop (𝓝 ((μ : ℝ) ^ k)) := by
  simp_rw [truncPoissonFallingMoment_def]
  have hbound : Integrable (fun x : ℕ ↦ (x : ℝ) ^ k) (poissonMeasure μ) := by
    simpa [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μ (Nat.cast_nonneg k)
  have hdct := tendsto_integral_of_dominated_convergence (fun x : ℕ ↦ (x : ℝ) ^ k)
    (fun _ ↦ measurable_from_nat.aestronglyMeasurable) hbound
    (fun q ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.descFactorial_le_pow (min x q) k).trans
        (Nat.pow_le_pow_left (Nat.min_le_left x q) k))
    (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop x] with q hxq; rw [min_eq_left hxq]))
  have htsum : ∫ x : ℕ, (Nat.descFactorial x k : ℝ) ∂poissonMeasure μ = (μ : ℝ) ^ k := by
    rw [integral_poissonMeasure]; simp_rw [smul_eq_mul]
    exact (TauCeti.Probability.hasSum_descFactorial_poissonMeasure μ k).tsum_eq
  rwa [htsum] at hdct

private lemma tendsto_truncPoissonThirdFalling_div_atTop_qH {rate : ℝ≥0} (hr : 0 < rate)
    (TH : ℝ≥0) :
    Tendsto (fun qH : ℕ ↦ truncPoissonThirdFalling (rate * TH) (qH + 1) / (3 * (rate : ℝ) ^ 2))
      atTop (𝓝 ((rate : ℝ) * (TH : ℝ) ^ 3 / 3)) := by
  have hlim := ((tendsto_truncPoissonFallingMoment_atTop_q (rate * TH) 3).comp
    (tendsto_add_atTop_nat 1)).div_const (3 * (rate : ℝ) ^ 2)
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hval : ((rate * TH : ℝ≥0) : ℝ) ^ 3 / (3 * (rate : ℝ) ^ 2) =
      (rate : ℝ) * (TH : ℝ) ^ 3 / 3 := by rw [NNReal.coe_mul, mul_pow]; field_simp
  simpa only [Function.comp_def, truncPoissonThirdFalling_def, hval] using hlim

/-- As `q_H → ∞`, the expected cumulative squared delay under `HP` converges to
`𝔼[W'_{TP}] = λ T_H^3 / 3`. -/
theorem tendsto_integral_hybridSquaredDelay_atTop_qH (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (TH : ℝ≥0) :
    Tendsto (fun qH : ℕ ↦ ∫ ω, hybridSquaredDelay T_arr qH TH ω ∂P) atTop
      (𝓝 ((rate : ℝ) * (TH : ℝ) ^ 3 / 3)) := by
  simp_rw [integral_hybridSquaredDelay hT hindep hr hlaw]
  exact tendsto_truncPoissonThirdFalling_div_atTop_qH hr TH

/-- `AOSD_{QP}` equals the `T_H → ∞` limiting squared delay `(q^3 - q) / (3 λ^2)` divided by
the mean consolidation size `q`. -/
theorem AOSD_QP_eq_limit_div {rate : ℝ≥0} (hr : 0 < rate) {p : QuantityPolicyParams}
    (hq : 1 ≤ p.q) :
    AOSD_QP rate p =
      (((p.q : ℝ) ^ 3 - (p.q : ℝ)) / (3 * (rate : ℝ) ^ 2)) / (p.q : ℝ) := by
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hq0 : (p.q : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.q ≠ 0)
  rw [AOSD_QP_def]; field_simp

/-- `AOSD_{TP}` equals the `q_H → ∞` limiting squared delay `λ T^3 / 3` divided by the mean
consolidation size `λ T`. -/
theorem AOSD_TP_eq_limit_div {rate : ℝ≥0} (hr : 0 < rate) {p : TimePolicyParams} (hT : 0 < p.T) :
    AOSD_TP p = ((rate : ℝ) * (p.T : ℝ) ^ 3 / 3) / ((rate : ℝ) * (p.T : ℝ)) := by
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hT0 : (p.T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  rw [AOSD_TP_def]; field_simp

/-- As `T_H → ∞`, `AOSD_{HP}` converges to `AOSD_{QP}`. -/
theorem tendsto_AOSD_HP_atTop_TH {rate : ℝ≥0} (hr : 0 < rate) {p : QuantityPolicyParams}
    (hq : 1 ≤ p.q) (QH : ℕ) :
    Tendsto (fun TH : ℝ≥0 ↦ AOSD_HP rate ⟨p.q, TH, QH⟩) atTop (𝓝 (AOSD_QP rate p)) := by
  simp_rw [AOSD_HP_def]
  have hden : Tendsto (fun TH : ℝ≥0 ↦ truncPoissonMean (rate * TH) p.q) atTop (𝓝 (p.q : ℝ)) := by
    simpa only [truncPoissonMean_def, Nat.descFactorial_one] using
      tendsto_truncPoissonFallingMoment_mul_atTop hr (q := p.q) (k := 1) hq
  have hq0 : (p.q : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.q ≠ 0)
  rw [AOSD_QP_eq_limit_div hr hq]
  exact (tendsto_truncPoissonThirdFalling_div_atTop_TH hr hq).div hden hq0

/-- As `q_H → ∞`, `AOSD_{HP}` converges to `AOSD_{TP}`. -/
theorem tendsto_AOSD_HP_atTop_qH {rate : ℝ≥0} (hr : 0 < rate) {p : TimePolicyParams}
    (hT : 0 < p.T) (QH : ℕ) :
    Tendsto (fun qH : ℕ ↦ AOSD_HP rate ⟨qH, p.T, QH⟩) atTop (𝓝 (AOSD_TP p)) := by
  simp_rw [AOSD_HP_def]
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hT0 : (p.T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hden : Tendsto (fun qH : ℕ ↦ truncPoissonMean (rate * p.T) qH) atTop
      (𝓝 ((rate : ℝ) * (p.T : ℝ))) := by
    simpa only [truncPoissonMean_def, pow_one, NNReal.coe_mul] using
      tendsto_truncPoissonFallingMoment_atTop_q (rate * p.T) 1
  rw [AOSD_TP_eq_limit_div hr hT]
  exact (tendsto_truncPoissonThirdFalling_div_atTop_qH hr p.T).div hden (mul_ne_zero hr0 hT0)

end SquaredDelayAndLimits

end

end Papers.arxiv_2012_02392
