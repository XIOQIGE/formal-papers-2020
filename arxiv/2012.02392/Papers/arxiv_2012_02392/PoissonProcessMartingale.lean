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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2012_02392.TruncatedPoissonMoments
public import TauCeti.Probability.Renewal.Restart.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.History
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Poisson Process Martingale and Dyadic Optional Stopping (`arXiv:2012.02392`)

Formalizes the stochastic demand process, truncated Poisson load law `N(τ_{q_H} ∧ T_H)` (Eq. 6
`eq:consolidation size`), Campbell identity for Erlang arrivals, Poisson moment formulas, Lemma 2
(`lem:martin` / `martingale_cumLinearDelay`), and dyadic optional stopping
(`integral_stopped_hybridCycleLength_eq_zero`) from Section 3 and Appendix A.2 of Wei,
Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `ae_demandCount_hybridCycleLength_eq`, `hasLaw_demandCount_hybridCycleLength`,
  `integral_demandCount_hybridCycleLength`: truncated Poisson load law
  `N(τ_{q_H} ∧ T_H) = min(N(T_H), q_H)` and Eq. (6).
* `cumLinearDelay_eq_sum_arrival`, `lintegral_sum_arrival_le_eq`, `integrable_sum_arrival_le`,
  `integral_sum_arrival_le_eq`, `integrable_cumLinearDelay`, `integral_cumLinearDelay_eq`,
  `integral_demandCount_eq`, `integral_demandCount_sq_eq`: pathwise arrival-time representation
  of `W(t)`, Campbell identity for Erlang arrivals, and Poisson moment formulas.
* `martingale_demandCount_sub_rate`, `martingale_cumLinearDelay`: martingales `N(t) - λ t` and
  `W(t) - (N(t)^2 - N(t)) / (2 λ)`.
* `integral_stopped_hybridCycleLength_eq_zero`: dyadic optional stopping at `τ_{q_H} ∧ T_H` for
  right-continuous dominated martingales.
* `arrival_pi`, `renewalCountNat_pi`, `hybridCycleLength_comp`,
  `demandCount_hybridCycleLength_comp`: canonical coordinate realization identities for arrival
  times, renewal counts, and hybrid cycles.

## Source correspondence

* Eq. (6) (`eq:consolidation size`, `main.tex:300–313`): `ae_demandCount_hybridCycleLength_eq`,
  `hasLaw_demandCount_hybridCycleLength`, `integral_demandCount_hybridCycleLength`.
* Lemma 2 (`lem:martin`, `main.tex:499–507, 917–936`): `martingale_demandCount_sub_rate`,
  `martingale_cumLinearDelay`, `integral_cumLinearDelay_eq`, `integral_demandCount_eq`,
  `integral_demandCount_sq_eq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

public section

/-! ### Truncated Poisson Law of `N(τ_{q_H} ∧ T_H)` (Eq. 6) -/

section TruncatedDemandCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- Almost surely, every exponential inter-arrival time is strictly positive. -/
theorem ae_pos_all_of_expMeasure {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < T_arr n ω :=
  ae_all_iff.mpr fun n ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw n)).mono fun _ h ↦ NNReal.coe_pos.mp h

/-- Almost surely, `N(τ_{q_H} ∧ T_H) = min(N(T_H), q_H)` for an exponential demand process. -/
theorem ae_demandCount_hybridCycleLength_eq (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∀ᵐ ω ∂P, demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω =
      min (demandCount T_arr TH ω) qH := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_pos_all_of_expMeasure hlaw] with ω hω hTpos
  rw [demandCount_def, demandCount_def, hybridCycleLength_def, firstHittingTime_def]
  rcases le_or_gt (TauCeti.Probability.arrival T_arr qH ω) TH with hle | hlt
  · rw [min_eq_left hle, min_eq_right ((TauCeti.Probability.le_renewalCountNat_iff hω).mpr hle),
      TauCeti.Probability.renewalCountNat_eq_iff hω, TauCeti.Probability.arrival_succ]
    exact ⟨le_rfl, lt_add_of_pos_right _ (hTpos qH)⟩
  · have hnot : ¬ (qH ≤ TauCeti.Probability.renewalCountNat T_arr TH ω) := by
      rw [TauCeti.Probability.le_renewalCountNat_iff hω]; exact not_le_of_gt hlt
    rw [min_eq_right hlt.le, min_eq_left (Nat.lt_of_not_ge hnot).le]

/-- Distribution of the consolidated load `N(τ_{q_H} ∧ T_H)`:
`N(τ_{q_H} ∧ T_H) ~ min(Y, q_H)` for `Y ~ Poisson(λ T_H)`. -/
theorem hasLaw_demandCount_hybridCycleLength (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    HasLaw (fun ω ↦ demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω)
      ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P := by
  have _ := hT
  exact ((hasLaw_map (measurable_of_countable (fun x : ℕ ↦ min x qH)).aemeasurable).comp
    (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindep hlaw TH)).congr
    (ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH)

/-- Expected consolidated load per consolidation cycle `𝔼[N(τ_{q_H} ∧ T_H)] = 𝔼[Y_{q_H}]`. -/
theorem integral_demandCount_hybridCycleLength (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∫ ω, (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ∂P =
      truncPoissonMean (rate * TH) qH := by
  have hcomp := (hasLaw_demandCount_hybridCycleLength hT hindep hlaw qH TH).integral_comp
    (f := fun x : ℕ ↦ (x : ℝ)) measurable_from_nat.aestronglyMeasurable
  change ∫ ω, (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ∂P =
    ∫ x : ℕ, (x : ℝ) ∂((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) at hcomp
  rw [hcomp, integral_map (by fun_prop) measurable_from_nat.aestronglyMeasurable,
    truncPoissonMean_def, truncPoissonFallingMoment_def]; simp

end TruncatedDemandCount

/-! ### Campbell Identity and Exponential-Increment Moments -/

section CampbellAndMoments

/-- All polynomial moments of a Poisson-distributed `ℕ`-valued random variable are finite. -/
theorem integrable_natCast_pow_of_hasLaw_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) (k : ℕ) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ k) P :=
  hX.integrable_comp (f := fun n : ℕ ↦ (n : ℝ) ^ k) (by simpa [Real.rpow_natCast] using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg k))

/-- All polynomial moments of `N(t)` are finite at any deterministic time `t : ℝ≥0`. -/
theorem integrable_demandCount_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) (k : ℕ) :
    Integrable (fun ω ↦ (demandCount T_arr t ω : ℝ) ^ k) P := by
  have _ := hT
  simpa [demandCount_def] using integrable_natCast_pow_of_hasLaw_poisson
    (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindep hlaw t) k

/-- Expectation of a `Poisson(μ)`-distributed `ℕ`-valued random variable equals `μ`. -/
theorem integral_natCast_of_hasLaw_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {μ : ℝ≥0} (hX : HasLaw X (poissonMeasure μ) P) :
    ∫ ω, (X ω : ℝ) ∂P = (μ : ℝ) := by
  have hcomp :=
    hX.integral_comp (f := fun n : ℕ ↦ (n : ℝ)) measurable_from_nat.aestronglyMeasurable
  change ∫ ω, (X ω : ℝ) ∂P = ∫ n : ℕ, (n : ℝ) ∂poissonMeasure μ at hcomp
  rw [hcomp, TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Second moment of a `Poisson(μ)`-distributed `ℕ`-valued random variable equals `μ^2 + μ`. -/
theorem integral_natCast_sq_of_hasLaw_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {μ : ℝ≥0} (hX : HasLaw X (poissonMeasure μ) P) :
    ∫ ω, (X ω : ℝ) ^ 2 ∂P = (μ : ℝ) ^ 2 + (μ : ℝ) := by
  have hcomp := ((hasLaw_map (X := (Nat.cast : ℕ → ℝ)) measurable_from_nat.aemeasurable).comp
    hX).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  change ∫ ω, (X ω : ℝ) ^ 2 ∂P =
    ∫ x : ℝ, x ^ 2 ∂((poissonMeasure μ).map (Nat.cast : ℕ → ℝ)) at hcomp
  rw [hcomp, TauCeti.Probability.integral_sq_map_cast_poissonMeasure μ]

private lemma intervalIntegral_ite_le_eq {a b c : ℝ} (hca : a ≤ c) (hcb : c ≤ b) :
    ∫ u in a..b, (if c ≤ u then (1 : ℝ) else 0) = b - c := by
  have hlt : ∫ u in a..b, (if c ≤ u then (1 : ℝ) else 0) =
      ∫ u in a..b, (if c < u then (1 : ℝ) else 0) :=
    intervalIntegral.integral_congr_ae
      ((ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ c} = 0)).mono
        fun _ hu _ ↦ by simp [le_iff_lt_or_eq, hu.symm])
  have hI1 : ∫ u in a..c, (if c < u then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hca]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ h ↦
      ite_eq_right_iff.mpr fun hc ↦ absurd h.2 hc.not_ge
  have hI2 : ∫ u in c..b, (if c < u then (1 : ℝ) else 0) = b - c := by
    rw [intervalIntegral.integral_of_le hcb, setIntegral_congr_fun measurableSet_Ioc fun _ h ↦
        ite_eq_left_iff.mpr fun hc ↦ absurd h.1 hc,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hcb]
  rw [hlt, ← intervalIntegral.integral_add_adjacent_intervals
    (Monotone.intervalIntegrable (μ := volume) fun _ _ _ ↦ by split_ifs <;> linarith)
    (Monotone.intervalIntegrable (μ := volume) fun _ _ _ ↦ by split_ifs <;> linarith),
    hI1, hI2, zero_add]

/-- Pathwise representation of cumulative linear delay `W(t) = ∑_{k < N(t)} (t - τ_{k+1})`
for `0 ≤ t`. -/
theorem cumLinearDelay_eq_sum_arrival {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (ω : Ω) :
    cumLinearDelay T_arr t ω =
      ∑ k ∈ Finset.range (demandCount T_arr t.toNNReal ω),
        (t - (firstHittingTime T_arr (k + 1) ω : ℝ)) := by
  rw [cumLinearDelay_def]
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop
  · have hsum : ∀ u ∈ Set.Ioc (0 : ℝ) t, (demandCount T_arr u.toNNReal ω : ℝ) =
        ∑ k ∈ Finset.range (demandCount T_arr t.toNNReal ω),
          if (firstHittingTime T_arr (k + 1) ω : ℝ) ≤ u then (1 : ℝ) else 0 := fun u hu ↦ by
      rw [demandCount_def, demandCount_def,
        TauCeti.Probability.renewalCountNat_eq_sum_range_of_le (Real.toNNReal_le_toNNReal hu.2),
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [firstHittingTime_def]; simp [Real.le_toNNReal_iff_coe_le hu.1.le]
    rw [intervalIntegral.integral_of_le ht, setIntegral_congr_fun measurableSet_Ioc hsum,
      ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_finsetSum fun _ _ ↦
        Monotone.intervalIntegrable fun _ _ _ ↦ by split_ifs <;> linarith]
    refine Finset.sum_congr rfl fun k hk ↦ intervalIntegral_ite_le_eq (NNReal.coe_nonneg _) ?_
    rw [firstHittingTime_def, ← Real.coe_toNNReal t ht]
    exact NNReal.coe_le_coe.mpr
      ((TauCeti.Probability.le_renewalCountNat_iff hω).mp (Finset.mem_range.mp hk))
  · simp [demandCount_def, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω]

private lemma tsum_ennreal_gammaPDFReal_succ {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    ∑' k : ℕ, ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) r x) = ENNReal.ofReal r := by
  have hhas : HasSum (fun k : ℕ ↦ gammaPDFReal ((k + 1 : ℕ) : ℝ) r x) r := by
    have hfun : (fun k : ℕ ↦ gammaPDFReal ((k + 1 : ℕ) : ℝ) r x) =
        fun k : ℕ ↦ (r * Real.exp (-(r * x))) * ((r * x) ^ k / (Nat.factorial k : ℝ)) := by
      ext k; rw [TauCeti.Probability.gammaPDFReal_nat_eq (Nat.succ_pos k) hx, Nat.succ_sub_one,
        pow_succ', mul_pow]
      have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp
    have hmul := (by simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, div_eq_inv_mul, mul_comm] using
      NormedSpace.expSeries_div_hasSum_exp (r * x) :
      HasSum (fun k : ℕ ↦ (r * x) ^ k / (Nat.factorial k : ℝ)) (Real.exp (r * x))).mul_left
      (r * Real.exp (-(r * x)))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul; rwa [hfun]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hr x) hhas.summable,
    hhas.tsum_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- `ℝ≥0∞`-valued Campbell identity for the sum of a measurable function over arrival times up
to `a ≥ 0`. -/
theorem lintegral_sum_arrival_le_eq (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (a : ℝ≥0) :
    ∫⁻ ω, ∑ k ∈ Finset.range (demandCount T_arr a ω),
        g (firstHittingTime T_arr (k + 1) ω : ℝ) ∂P =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x in Set.Ioc (0 : ℝ) (a : ℝ), g x := by
  have _ := hindep.isProbabilityMeasure
  have hr_pos : 0 < (rate : ℝ) := TauCeti.Probability.pos_of_hasLaw_expMeasure (hlaw 0)
  have hae : (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
      g (firstHittingTime T_arr (k + 1) ω : ℝ)) =ᵐ[P] fun ω ↦ ∑' k : ℕ,
      (Set.Ioc (0 : ℝ) (a : ℝ)).indicator g
        (TauCeti.Probability.arrival T_arr (k + 1) ω : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
      ae_pos_all_of_expMeasure hlaw] with ω hω hTpos
    rw [tsum_eq_sum (s := Finset.range (demandCount T_arr a ω)) fun k hk ↦
      Set.indicator_of_notMem (fun hm ↦ by
        rw [Finset.mem_range, not_lt, demandCount_def] at hk
        have := (TauCeti.Probability.le_renewalCountNat_iff hω).mpr (NNReal.coe_le_coe.mp hm.2)
        omega) g]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, demandCount_def] at hk
    have hp : 0 < (TauCeti.Probability.arrival T_arr (k + 1) ω : ℝ) := by
      rw [TauCeti.Probability.arrival_succ]
      exact NNReal.coe_pos.mpr (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (hTpos k))
    rw [firstHittingTime_def, Set.indicator_of_mem (Set.mem_Ioc.mpr
      ⟨hp, NNReal.coe_le_coe.mpr ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk)⟩)]
  have hmeas_ind : ∀ k : ℕ, AEMeasurable (fun ω ↦ (Set.Ioc (0 : ℝ) (a : ℝ)).indicator g
      (TauCeti.Probability.arrival T_arr (k + 1) ω : ℝ)) P := fun k ↦
    (hg.indicator measurableSet_Ioc).comp_aemeasurable
      (TauCeti.Probability.hasLaw_arrival_gammaMeasure hindep hlaw
        (Nat.succ_ne_zero k)).aemeasurable
  have hterm : ∀ k : ℕ, ∫⁻ ω, (Set.Ioc (0 : ℝ) (a : ℝ)).indicator g
        (TauCeti.Probability.arrival T_arr (k + 1) ω : ℝ) ∂P =
      ∫⁻ x in Set.Ioc (0 : ℝ) (a : ℝ),
        ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (rate : ℝ) x) * g x := fun k ↦ by
    rw [(TauCeti.Probability.hasLaw_arrival_gammaMeasure hindep hlaw
        (Nat.succ_ne_zero k)).lintegral_comp (hg.indicator measurableSet_Ioc).aemeasurable,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      lintegral_withDensity_eq_lintegral_mul _
        (ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal
        (hg.indicator measurableSet_Ioc), ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext x; by_cases hx : x ∈ Set.Ioc (0 : ℝ) (a : ℝ) <;> simp [hx, mul_comm]
  rw [lintegral_congr_ae hae, lintegral_tsum hmeas_ind]; simp_rw [hterm]
  rw [← lintegral_tsum
    (f := fun k x ↦ ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (rate : ℝ) x) * g x)
    fun k ↦ ((ProbabilityTheory.measurable_gammaPDFReal _ _).ennreal_ofReal.mul hg).aemeasurable,
    lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      rw [ENNReal.tsum_mul_right, tsum_ennreal_gammaPDFReal_succ hr_pos hx.1.le]),
    lintegral_const_mul _ hg]

private lemma integrable_and_integral_sum_arrival_le_of_nonneg (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {f : ℝ → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) (a : ℝ≥0)
    (hf_int : IntervalIntegrable f volume 0 (a : ℝ)) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
        f (firstHittingTime T_arr (k + 1) ω : ℝ)) P ∧
      ∫ ω, ∑ k ∈ Finset.range (demandCount T_arr a ω),
          f (firstHittingTime T_arr (k + 1) ω : ℝ) ∂P =
        (rate : ℝ) * ∫ x in (0 : ℝ)..(a : ℝ), f x := by
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
    f (firstHittingTime T_arr (k + 1) ω : ℝ)
  have hmeas : Measurable S :=
    (measurable_pi_iff.mpr fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦
      hf.comp (TauCeti.Probability.measurable_arrival hT (k + 1)).coe_nnreal_real).eval_index
      (TauCeti.Probability.measurable_renewalCountNat hT a)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ hnn _
  have hlint : ∫⁻ ω, ENNReal.ofReal (S ω) ∂P =
      ENNReal.ofReal ((rate : ℝ) * ∫ x in (0 : ℝ)..(a : ℝ), f x) := by
    rw [show (fun ω ↦ ENNReal.ofReal (S ω)) = fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
          ENNReal.ofReal (f (firstHittingTime T_arr (k + 1) ω : ℝ)) from
        funext fun _ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hnn _,
      lintegral_sum_arrival_le_eq hindep hlaw hf.ennreal_ofReal a,
      ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        a.coe_nonneg).mp hf_int) (Eventually.of_forall hnn),
      ← intervalIntegral.integral_of_le a.coe_nonneg, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm, show (fun ω ↦ ‖S ω‖ₑ) = fun ω ↦ ENNReal.ofReal (S ω) from
      funext fun ω ↦ Real.eNorm_of_nonneg (hS_nn ω), hlint]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hS_nn)
        hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg _)
        (intervalIntegral.integral_nonneg a.coe_nonneg fun x _ ↦ hnn x))]

private lemma integrable_and_integral_sum_arrival_le (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ≥0)
    (hf_int : IntervalIntegrable f volume 0 (a : ℝ)) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
        f (firstHittingTime T_arr (k + 1) ω : ℝ)) P ∧
      ∫ ω, ∑ k ∈ Finset.range (demandCount T_arr a ω),
          f (firstHittingTime T_arr (k + 1) ω : ℝ) ∂P =
        (rate : ℝ) * ∫ x in (0 : ℝ)..(a : ℝ), f x := by
  let S (g : ℝ → ℝ) (ω : Ω) : ℝ :=
    ∑ k ∈ Finset.range (demandCount T_arr a ω), g (firstHittingTime T_arr (k + 1) ω : ℝ)
  have hf_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le a.coe_nonneg).mp hf_int
  have hpos_int : IntervalIntegrable (fun x ↦ max (f x) 0) volume 0 (a : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le a.coe_nonneg).mpr hf_on.pos_part
  have hneg_int : IntervalIntegrable (fun x ↦ max ((-f) x) 0) volume 0 (a : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le a.coe_nonneg).mpr hf_on.neg.pos_part
  have hp := integrable_and_integral_sum_arrival_le_of_nonneg hT hindep hlaw
    (hf.max measurable_const) (fun _ ↦ le_max_right _ _) a hpos_int
  have hn := integrable_and_integral_sum_arrival_le_of_nonneg hT hindep hlaw
    (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) a hneg_int
  have hsum : S f = fun ω ↦ S (fun x ↦ max (f x) 0) ω - S (fun x ↦ max ((-f) x) 0) ω := by
    ext ω; dsimp only [S]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  refine ⟨by change Integrable (S f) P; rw [hsum]; exact hp.1.sub hn.1, ?_⟩
  change ∫ ω, S f ω ∂P = _
  rw [hsum, integral_sub hp.1 hn.1, hp.2, hn.2, ← mul_sub,
    ← intervalIntegral.integral_sub hpos_int hneg_int]
  congr 2; ext x; exact max_zero_sub_max_neg_zero_eq_self (f x)

/-- Integrability in Campbell's identity for any measurable `f : ℝ → ℝ` interval-integrable on
`0..a`. -/
theorem integrable_sum_arrival_le (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ≥0)
    (hf_int : IntervalIntegrable f volume 0 (a : ℝ)) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (demandCount T_arr a ω),
      f (firstHittingTime T_arr (k + 1) ω : ℝ)) P :=
  (integrable_and_integral_sum_arrival_le hT hindep hlaw hf a hf_int).1

/-- **Campbell identity** for the Poisson arrival process: for `a ≥ 0` and measurable
interval-integrable `f : ℝ → ℝ`,
`𝔼[∑_{k < N(a)} f(τ_{k+1})] = λ ∫_0^a f(x) dx`. -/
theorem integral_sum_arrival_le_eq (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ≥0)
    (hf_int : IntervalIntegrable f volume 0 (a : ℝ)) :
    ∫ ω, ∑ k ∈ Finset.range (demandCount T_arr a ω),
        f (firstHittingTime T_arr (k + 1) ω : ℝ) ∂P =
      (rate : ℝ) * ∫ x in (0 : ℝ)..(a : ℝ), f x :=
  (integrable_and_integral_sum_arrival_le hT hindep hlaw hf a hf_int).2

/-- Integrability of `W(t) = ∫_0^t N(u) du` at deterministic time `t : ℝ≥0`. -/
theorem integrable_cumLinearDelay (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ cumLinearDelay T_arr (t : ℝ) ω) P :=
  (integrable_sum_arrival_le hT hindep hlaw (f := fun x : ℝ ↦ (t : ℝ) - x)
    (by fun_prop) t ((continuous_const.sub continuous_id).intervalIntegrable _ _)).congr
    (Eventually.of_forall fun ω ↦ by
      simpa using (cumLinearDelay_eq_sum_arrival T_arr t.coe_nonneg ω).symm)

/-- Expected cumulative linear delay `𝔼[W(t)] = λ t^2 / 2` at deterministic time `t : ℝ≥0`. -/
theorem integral_cumLinearDelay_eq (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) :
    ∫ ω, cumLinearDelay T_arr (t : ℝ) ω ∂P = (rate : ℝ) * (t : ℝ) ^ 2 / 2 := by
  have hcamp := integral_sum_arrival_le_eq hT hindep hlaw (f := fun x : ℝ ↦ (t : ℝ) - x)
    (by fun_prop) t ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  have heq : (fun ω ↦ cumLinearDelay T_arr (t : ℝ) ω) = fun ω ↦
      ∑ k ∈ Finset.range (demandCount T_arr t ω),
        ((t : ℝ) - (firstHittingTime T_arr (k + 1) ω : ℝ)) :=
    funext fun ω ↦ by simpa using cumLinearDelay_eq_sum_arrival T_arr t.coe_nonneg ω
  have hint_sub : ∫ x in (0 : ℝ)..(t : ℝ), ((t : ℝ) - x) = (t : ℝ) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
      smul_eq_mul]; ring
  rw [heq, hcamp, hint_sub]; ring

/-- Expected Poisson count `𝔼[N(t)] = λ t` at deterministic time `t : ℝ≥0`. -/
theorem integral_demandCount_eq (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) :
    ∫ ω, (demandCount T_arr t ω : ℝ) ∂P = (rate : ℝ) * (t : ℝ) := by
  have _ := hT
  simpa [demandCount_def] using
    TauCeti.Probability.integral_renewalCountNat_of_expMeasure hindep hlaw t

/-- Second moment of the Poisson count `𝔼[N(t)^2] = (λ t)^2 + λ t` at time `t : ℝ≥0`. -/
theorem integral_demandCount_sq_eq (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (t : ℝ≥0) :
    ∫ ω, (demandCount T_arr t ω : ℝ) ^ 2 ∂P =
      ((rate : ℝ) * (t : ℝ)) ^ 2 + (rate : ℝ) * (t : ℝ) := by
  have _ := hT
  simpa [demandCount_def] using integral_natCast_sq_of_hasLaw_poisson
    (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindep hlaw t)

end CampbellAndMoments

/-! ### Martingale Identities (Lemma 2 / `lem:martin`) -/

section Martingales

/-- Canonical coordinate realization of the `n`-th arrival time `τ_n`. -/
theorem arrival_pi {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    TauCeti.Probability.arrival (fun m (x : ℕ → ℝ≥0) ↦ x m) n (fun m ↦ T m ω) =
      TauCeti.Probability.arrival T n ω := by simp only [TauCeti.Probability.arrival_def]

/-- Canonical coordinate realization of the renewal count `N(t)`. -/
theorem renewalCountNat_pi {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.renewalCountNat (fun m (x : ℕ → ℝ≥0) ↦ x m) t (fun m ↦ T m ω) =
      TauCeti.Probability.renewalCountNat T t ω := by
  rw [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCountNat_def,
    TauCeti.Probability.renewalCount_def, TauCeti.Probability.renewalCount_def,
    show (fun n ↦ TauCeti.Probability.arrival (fun m (x : ℕ → ℝ≥0) ↦ x m) n fun m ↦ T m ω) =
      fun n ↦ TauCeti.Probability.arrival T n ω from funext fun n ↦ arrival_pi T n ω]
  simp_rw [arrival_pi]

/-- Pathwise monotonicity of `u ↦ (N(u.toNNReal) : ℝ)` on `ℝ`. -/
theorem monotone_demandCount_real {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (ω : Ω) :
    Monotone (fun u : ℝ ↦ (demandCount T_arr u.toNNReal ω : ℝ)) := fun _ _ hu ↦
  Nat.cast_le.mpr
    (TauCeti.Probability.monotone_renewalCountNat T_arr ω (Real.toNNReal_le_toNNReal hu))

/-- `N(s)` is measurable with respect to `𝒢_t = demandFiltration T_arr hT t` for `s ≤ t`. -/
theorem measurable_demandCount_filtration {Ω : Type*} [MeasurableSpace Ω]
    (T_arr : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T_arr n)) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[demandFiltration T_arr hT t] (demandCount T_arr s) := by
  rw [@measurable_iff_comap_le Ω ℕ (demandFiltration T_arr hT t) _ _, demandFiltration_def]
  exact le_iSup₂_of_le s hst le_rfl

/-- `(N(s) : ℝ)` is strongly measurable with respect to `𝒢_t` for `s ≤ t`. -/
theorem stronglyMeasurable_demandCount {Ω : Type*} [MeasurableSpace Ω]
    (T_arr : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T_arr n)) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[demandFiltration T_arr hT t] (fun ω ↦ (demandCount T_arr s ω : ℝ)) :=
  (measurable_from_nat.comp (measurable_demandCount_filtration T_arr hT hst)).stronglyMeasurable

private lemma measurable_pi_wrt {Ω ι : Type*} (m : MeasurableSpace Ω) {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {f : Ω → ∀ i, α i} (hf : ∀ i, Measurable[m] fun ω ↦ f ω i) :
    Measurable[m] f := by let _ := m; exact measurable_pi_iff.mpr hf

private lemma measurable_finset_sum_wrt {Ω ι M : Type*} (m : MeasurableSpace Ω)
    [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] (s : Finset ι) (f : ι → Ω → M)
    (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by let _ := m; exact Finset.measurable_fun_sum s hf

private lemma measurable_const_mul_wrt {Ω : Type*} (m : MeasurableSpace Ω) (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ c * f ω) := by
  let _ := m; exact hf.const_mul c

private lemma stronglyMeasurable_of_tendsto_wrt {Ω : Type*} (m : MeasurableSpace Ω)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable[m] (f n))
    (hlim : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    StronglyMeasurable[m] g := by
  let _ := m
  exact (measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)).stronglyMeasurable

private lemma demandFiltration_eq_comap_history {Ω : Type*} [MeasurableSpace Ω]
    (T_arr : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T_arr n)) (s : ℝ≥0) :
    demandFiltration T_arr hT s =
      MeasurableSpace.comap (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω) inferInstance := by
  apply le_antisymm
  · rw [demandFiltration_def]; refine iSup₂_le fun u hu ↦ ?_
    rw [show demandCount T_arr u = (fun f : Set.Iic s → ℕ ↦ f ⟨u, hu⟩) ∘
        (fun ω (v : Set.Iic s) ↦ demandCount T_arr v ω) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨u, hu⟩ : Set.Iic s)).comap_le
  · exact (measurable_pi_wrt (demandFiltration T_arr hT s) fun (u : Set.Iic s) ↦
      measurable_demandCount_filtration T_arr hT u.property).comap_le

/-- Increment identity `W(t) - W(s) = ∫_s^t N(u) du` for cumulative linear delay. -/
theorem cumLinearDelay_sub_eq {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (s t : ℝ≥0) (ω : Ω) :
    cumLinearDelay T_arr (t : ℝ) ω - cumLinearDelay T_arr (s : ℝ) ω =
      ∫ u in (s : ℝ)..(t : ℝ), (demandCount T_arr u.toNNReal ω : ℝ) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (s : ℝ))
    (c := (t : ℝ)) ((monotone_demandCount_real T_arr ω).intervalIntegrable (μ := volume))
    ((monotone_demandCount_real T_arr ω).intervalIntegrable (μ := volume))
  rw [cumLinearDelay_def, cumLinearDelay_def]; linarith

/-- `W(t) = ∫_0^t N(u) du` is strongly measurable with respect to `𝒢_t`. -/
theorem stronglyMeasurable_cumLinearDelay {Ω : Type*} [MeasurableSpace Ω]
    (T_arr : ℕ → Ω → ℝ≥0) (hT : ∀ n, Measurable (T_arr n)) (t : ℝ≥0) :
    StronglyMeasurable[demandFiltration T_arr hT t] (fun ω ↦ cumLinearDelay T_arr (t : ℝ) ω) := by
  let L : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) * (demandCount T_arr (((k : ℝ≥0) / ((n : ℝ≥0) + 1)) * t) ω : ℝ)
  have hL_meas : ∀ n : ℕ, Measurable[demandFiltration T_arr hT t] (L n) := fun n ↦
    measurable_finset_sum_wrt _ _ _ fun k hk ↦ measurable_const_mul_wrt _ _
      (stronglyMeasurable_demandCount T_arr hT (by
        have hdiv : (k : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_range.mp hk).le) (by positivity)
        simpa using mul_le_mul_of_nonneg_right hdiv t.coe_nonneg)).measurable
  refine stronglyMeasurable_of_tendsto_wrt _ hL_meas fun ω ↦ ?_
  let f : ℝ → ℝ := fun u ↦ (demandCount T_arr u.toNNReal ω : ℝ)
  have hf_mono := monotone_demandCount_real T_arr ω
  let a : ℕ → ℕ → ℝ := fun n k ↦ ((k : ℝ) / ((n : ℝ) + 1)) * (t : ℝ)
  have haN : ∀ n, a n (n + 1) = (t : ℝ) := fun n ↦ by
    dsimp only [a]; push_cast; rw [div_self (by positivity), one_mul]
  have hL_eq : ∀ n, L n ω = ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a n k) :=
    fun n ↦ Finset.sum_congr rfl fun k _ ↦ by
      have htoNN : (a n k).toNNReal = ((k : ℝ≥0) / ((n : ℝ≥0) + 1)) * t := NNReal.coe_injective
        (by rw [Real.coe_toNNReal _ (by dsimp only [a]; positivity)]; simp [a])
      simp [f, htoNN]
  let U : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a n (k + 1))
  have hLU : ∀ n, L n ω ≤ cumLinearDelay T_arr (t : ℝ) ω ∧ cumLinearDelay T_arr (t : ℝ) ω ≤ U n :=
    fun n ↦ by
      have ha_mono : ∀ k, a n k ≤ a n (k + 1) := fun k ↦ by
        dsimp only [a]; gcongr; exact le_add_of_nonneg_right zero_le_one
      have ha_sub : ∀ k, a n (k + 1) - a n k = (t : ℝ) / ((n : ℝ) + 1) := fun k ↦ by
        dsimp only [a]; push_cast; ring
      rw [show cumLinearDelay T_arr (t : ℝ) ω =
          ∑ k ∈ Finset.range (n + 1), ∫ u in a n k..a n (k + 1), f u from by
        rw [cumLinearDelay_def, ← show a n 0 = 0 from by simp [a], ← haN n,
          intervalIntegral.sum_integral_adjacent_intervals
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
      rw [Finset.sum_range_sub (fun k ↦ f (a n k)) (n + 1),
        show a n 0 = 0 from by simp [a], haN n]
    simpa [hU_sub] using (tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)).mul_const
      (f (t : ℝ) - f 0)
  simpa using (tendsto_const_nhds (x := cumLinearDelay T_arr (t : ℝ) ω)).sub
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun n ↦ sub_nonneg.mpr (hLU n).1) (fun n ↦ sub_le_sub_right (hLU n).2 _))

private noncomputable def pathCumLinearDelay (δ : ℝ≥0) (w : ℕ → ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat (fun n x ↦ x n) δ w),
    ((δ : ℝ) - (TauCeti.Probability.arrival (fun n x ↦ x n) (k + 1) w : ℝ))

private lemma measurable_pathCumLinearDelay (δ : ℝ≥0) : Measurable (pathCumLinearDelay δ) := by
  let F : ℕ → (ℕ → ℝ≥0) → ℝ := fun m w ↦ ∑ k ∈ Finset.range m,
    ((δ : ℝ) - (TauCeti.Probability.arrival (fun n x ↦ x n) (k + 1) w : ℝ))
  have hF : ∀ m, Measurable (F m) := fun m ↦ Finset.measurable_fun_sum _ fun k _ ↦ by
    refine measurable_const.sub ?_; simp only [TauCeti.Probability.arrival_def]
    exact (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).coe_nnreal_real
  exact (measurable_pi_iff.mpr hF).eval_index
    (TauCeti.Probability.measurable_renewalCountNat (fun n ↦ measurable_pi_apply n) δ)

private lemma pathCumLinearDelay_apply {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (δ : ℝ≥0) (ω : Ω) :
    pathCumLinearDelay δ (fun n ↦ T n ω) = cumLinearDelay T (δ : ℝ) ω := by
  rw [cumLinearDelay_eq_sum_arrival T δ.coe_nonneg ω, Real.toNNReal_coe]
  simp only [pathCumLinearDelay, demandCount_def, firstHittingTime_def, renewalCountNat_pi,
    arrival_pi]

/-- The restarted inter-arrival sequence at deterministic time `s` is independent of the
demand history `{N(u) : u ≤ s}` for an exponential renewal process. -/
theorem indepFun_renewalRestart_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (s : ℝ≥0) :
    IndepFun (fun ω n ↦ TauCeti.Probability.renewalRestart T_arr s n ω)
      (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω) P := by
  let R : ℝ × (ℕ → ℝ≥0) → ℕ → ℝ≥0 | y, 0 => y.1.toNNReal | y, n + 1 => y.2 n
  have hR : Measurable R :=
    measurable_pi_iff.mpr fun n ↦ by cases n <;> dsimp only [R] <;> fun_prop
  have hi := (TauCeti.Probability.indepFun_renewalExcess_renewalUnusedTail_history_of_expMeasure
    hT hindep hlaw s).comp hR measurable_id
  dsimp only [Function.comp_def, id_eq] at hi
  rwa [show (fun ω ↦ R ((TauCeti.Probability.renewalExcess T_arr s ω : ℝ),
      TauCeti.Probability.renewalUnusedTail T_arr s ω)) =
      fun ω n ↦ TauCeti.Probability.renewalRestart T_arr s n ω from
    funext fun ω ↦ funext fun n ↦ by cases n <;> simp [R, TauCeti.Probability.renewalRestart_zero,
      TauCeti.Probability.renewalRestart_succ, TauCeti.Probability.renewalUnusedTail_apply,
      Nat.add_right_comm]] at hi

/-- Conditional expectation given `𝒢_s` of a measurable random variable independent of the
demand history `{N(u) : u ≤ s}` equals its expectation almost surely. -/
theorem condExp_eq_const_of_indep_history {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) [IsProbabilityMeasure P]
    {s : ℝ≥0} {X : Ω → ℝ} {c : ℝ} (hXm : Measurable X)
    (hX_ind : IndepFun X (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω) P)
    (hce : ∫ ω, X ω ∂P = c) :
    P[X | demandFiltration T_arr hT s] =ᵐ[P] fun _ ↦ c := by
  rw [demandFiltration_eq_comap_history]
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] X :=
    measurable_id.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hle2 : MeasurableSpace.comap (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω)
      inferInstance ≤ ‹MeasurableSpace Ω› := by
    rw [← demandFiltration_eq_comap_history]; exact (demandFiltration T_arr hT).le s
  filter_upwards [condExp_indep_eq hXm.comap_le hle2 hsm
    (IndepFun_iff_Indep _ _ _ |>.mp hX_ind)] with ω hω
  rw [hω, hce]

private lemma cumLinearDelay_add_eq {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T_arr n ω) atTop atTop) (s δ : ℝ≥0) :
    cumLinearDelay T_arr ((s + δ : ℝ≥0) : ℝ) ω =
      cumLinearDelay T_arr (s : ℝ) ω + (δ : ℝ) * (demandCount T_arr s ω : ℝ) +
        cumLinearDelay (TauCeti.Probability.renewalRestart T_arr s) (δ : ℝ) ω := by
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u ↦ (demandCount T_arr u.toNNReal ω : ℝ)) (s : ℝ) (a := 0) (b := (δ : ℝ))
  rw [add_zero] at hshift
  have heq : ∫ u in (s : ℝ)..((s : ℝ) + (δ : ℝ)), (demandCount T_arr u.toNNReal ω : ℝ) =
      ∫ v in (0 : ℝ)..(δ : ℝ), ((demandCount T_arr s ω : ℝ) +
        (demandCount (TauCeti.Probability.renewalRestart T_arr s) v.toNNReal ω : ℝ)) := by
    rw [← hshift, intervalIntegral.integral_of_le δ.coe_nonneg,
      intervalIntegral.integral_of_le δ.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have htoNN : ((s : ℝ) + v).toNNReal = s + v.toNNReal := NNReal.coe_injective (by
      rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hv.1.le), NNReal.coe_add,
        Real.coe_toNNReal _ hv.1.le])
    rw [htoNN, demandCount_def, demandCount_def, demandCount_def,
      TauCeti.Probability.renewalCountNat_renewalRestart hω s v.toNNReal, Nat.cast_sub
        (TauCeti.Probability.monotone_renewalCountNat T_arr ω (le_self_add (a := s)))]; ring
  have hsplit := cumLinearDelay_sub_eq T_arr s (s + δ) ω
  rw [NNReal.coe_add, heq, intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
    ((monotone_demandCount_real (TauCeti.Probability.renewalRestart T_arr s) ω).intervalIntegrable
      (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← cumLinearDelay_def] at hsplit
  rw [NNReal.coe_add]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- Compensated Poisson process `N(t) - λ t` is a martingale with respect to
`demandFiltration`. -/
theorem martingale_demandCount_sub_rate (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦ (demandCount T_arr t ω : ℝ) - (rate : ℝ) * (t : ℝ))
      (demandFiltration T_arr hT) P := by
  have _ := hindep.isProbabilityMeasure
  have hM_sm : ∀ t, StronglyMeasurable[demandFiltration T_arr hT t]
      (fun ω ↦ (demandCount T_arr t ω : ℝ) - (rate : ℝ) * (t : ℝ)) := fun t ↦
    ((stronglyMeasurable_demandCount T_arr hT le_rfl).measurable.sub
      measurable_const).stronglyMeasurable
  refine ⟨hM_sm, fun s t hst ↦ ?_⟩
  obtain ⟨δ, rfl⟩ := exists_add_of_le hst
  let D : Ω → ℕ := fun ω ↦ demandCount T_arr (s + δ) ω - demandCount T_arr s ω
  have hD_law := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s δ
  have hD_int : Integrable (fun ω ↦ (D ω : ℝ)) P := by
    simpa [D, demandCount_def] using integrable_natCast_pow_of_hasLaw_poisson hD_law 1
  have hD_sub_int : Integrable (fun ω ↦ (D ω : ℝ) - (rate : ℝ) * (δ : ℝ)) P :=
    hD_int.sub (integrable_const _)
  have hce_D := condExp_eq_const_of_indep_history hT (c := 0)
    (X := fun ω ↦ (D ω : ℝ) - (rate : ℝ) * (δ : ℝ))
    ((measurable_from_nat.comp ((TauCeti.Probability.measurable_renewalCountNat hT (s + δ)).sub
      (TauCeti.Probability.measurable_renewalCountNat hT s))).sub measurable_const)
    ((TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hT hindep hlaw s).comp
      (by fun_prop : Measurable fun f : ℝ≥0 → ℕ ↦ (f δ : ℝ) - (rate : ℝ) * (δ : ℝ)) measurable_id)
    (by
      have hD_exp : ∫ ω, (D ω : ℝ) ∂P = (rate : ℝ) * (δ : ℝ) := by
        simpa [D, demandCount_def] using integral_natCast_of_hasLaw_poisson hD_law
      rw [integral_sub hD_int (integrable_const _), integral_const, probReal_univ, one_smul,
        hD_exp, sub_self])
  have hNs_int : Integrable (fun ω ↦ (demandCount T_arr s ω : ℝ) - (rate : ℝ) * (s : ℝ)) P :=
    (by simpa using integrable_demandCount_pow hT hindep hlaw s 1 :
      Integrable (fun ω ↦ (demandCount T_arr s ω : ℝ)) P).sub (integrable_const _)
  have hsplit : (fun ω ↦ (demandCount T_arr (s + δ) ω : ℝ) - (rate : ℝ) * ((s + δ : ℝ≥0) : ℝ)) =
      (fun ω ↦ (demandCount T_arr s ω : ℝ) - (rate : ℝ) * (s : ℝ)) +
        fun ω ↦ (D ω : ℝ) - (rate : ℝ) * (δ : ℝ) := funext fun ω ↦ by
    have hle : demandCount T_arr s ω ≤ demandCount T_arr (s + δ) ω :=
      TauCeti.Probability.monotone_renewalCountNat T_arr ω (le_self_add (a := s) (b := δ))
    dsimp only [Pi.add_apply, D]; rw [Nat.cast_sub hle, NNReal.coe_add]; ring
  dsimp only; rw [hsplit]
  refine (condExp_add hNs_int hD_sub_int _).trans ?_
  rw [condExp_of_stronglyMeasurable ((demandFiltration T_arr hT).le s) (hM_sm s) hNs_int]
  filter_upwards [hce_D] with ω hω; simp [hω]

/-- Compensated cumulative linear delay `W(t) - (N(t)^2 - N(t)) / (2 λ)` is a martingale with
respect to `demandFiltration T_arr hT` for `0 < rate`. -/
theorem martingale_cumLinearDelay (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P) :
    Martingale (fun t : ℝ≥0 ↦ fun ω ↦ cumLinearDelay T_arr (t : ℝ) ω -
        ((demandCount T_arr t ω : ℝ) ^ 2 - (demandCount T_arr t ω : ℝ)) / (2 * (rate : ℝ)))
      (demandFiltration T_arr hT) P := by
  have _ := hindep.isProbabilityMeasure
  have hr0 : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hM_sm : ∀ t, StronglyMeasurable[demandFiltration T_arr hT t] (fun ω ↦
      cumLinearDelay T_arr (t : ℝ) ω -
        ((demandCount T_arr t ω : ℝ) ^ 2 - (demandCount T_arr t ω : ℝ)) / (2 * (rate : ℝ))) :=
    fun t ↦ ((stronglyMeasurable_cumLinearDelay T_arr hT t).measurable.sub
      ((((stronglyMeasurable_demandCount T_arr hT le_rfl).measurable.pow_const 2).sub
        (stronglyMeasurable_demandCount T_arr hT le_rfl).measurable).div_const
          _)).stronglyMeasurable
  refine ⟨hM_sm, fun s t hst ↦ ?_⟩
  obtain ⟨δ, rfl⟩ := exists_add_of_le hst
  let D : Ω → ℕ := fun ω ↦ demandCount T_arr (s + δ) ω - demandCount T_arr s ω
  let J : Ω → ℝ := fun ω ↦ cumLinearDelay (TauCeti.Probability.renewalRestart T_arr s) (δ : ℝ) ω
  have hD_law := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s δ
  have hD_meas_nat : Measurable D :=
    (TauCeti.Probability.measurable_renewalCountNat hT (s + δ)).sub
      (TauCeti.Probability.measurable_renewalCountNat hT s)
  have hD_int : Integrable (fun ω ↦ (D ω : ℝ)) P := by
    simpa [D, demandCount_def] using integrable_natCast_pow_of_hasLaw_poisson hD_law 1
  have hD_sq_int : Integrable (fun ω ↦ (D ω : ℝ) ^ 2) P := by
    simpa [D, demandCount_def] using integrable_natCast_pow_of_hasLaw_poisson hD_law 2
  have hD_exp : ∫ ω, (D ω : ℝ) ∂P = (rate : ℝ) * (δ : ℝ) := by
    simpa [D, demandCount_def] using integral_natCast_of_hasLaw_poisson hD_law
  have hD_sq : ∫ ω, (D ω : ℝ) ^ 2 ∂P = ((rate : ℝ) * (δ : ℝ)) ^ 2 + (rate : ℝ) * (δ : ℝ) := by
    simpa [D, demandCount_def] using integral_natCast_sq_of_hasLaw_poisson hD_law
  have hNs_int : Integrable (fun ω ↦ (demandCount T_arr s ω : ℝ)) P := by
    simpa using integrable_demandCount_pow hT hindep hlaw s 1
  have hMs_int : Integrable (fun ω ↦ cumLinearDelay T_arr (s : ℝ) ω -
      ((demandCount T_arr s ω : ℝ) ^ 2 - (demandCount T_arr s ω : ℝ)) / (2 * (rate : ℝ))) P :=
    (integrable_cumLinearDelay hT hindep hlaw s).sub
      (((integrable_demandCount_pow hT hindep hlaw s 2).sub hNs_int).div_const _)
  have hJ_eq : J = pathCumLinearDelay δ ∘
      fun ω n ↦ TauCeti.Probability.renewalRestart T_arr s n ω :=
    funext fun ω ↦ (pathCumLinearDelay_apply _ δ ω).symm
  have hJ_ident : IdentDistrib J (fun ω ↦ cumLinearDelay T_arr (δ : ℝ) ω) P P := by
    rw [hJ_eq, show (fun ω ↦ cumLinearDelay T_arr (δ : ℝ) ω) =
        pathCumLinearDelay δ ∘ fun ω n ↦ T_arr n ω from
      funext fun ω ↦ (pathCumLinearDelay_apply T_arr δ ω).symm]
    exact (TauCeti.Probability.identDistrib_renewalRestart_of_expMeasure hT hindep hlaw s).comp
      (measurable_pathCumLinearDelay δ)
  have hJ_int := hJ_ident.symm.integrable_snd (integrable_cumLinearDelay hT hindep hlaw δ)
  have hD_indep : IndepFun (fun ω ↦ (D ω : ℝ))
      (fun ω (u : Set.Iic s) ↦ demandCount T_arr u ω) P :=
    (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hT hindep hlaw s).comp (by fun_prop : Measurable fun f : ℝ≥0 → ℕ ↦ (f δ : ℝ)) measurable_id
  have hcross_int : Integrable
      (fun ω ↦ ((δ : ℝ) - (D ω : ℝ) / (rate : ℝ)) * (demandCount T_arr s ω : ℝ)) P :=
    ProbabilityTheory.IndepFun.integrable_mul
      ((hD_indep.comp (measurable_const.sub (measurable_id.div_const _)) measurable_id).comp
        measurable_id (measurable_from_nat.comp (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))))
      ((integrable_const _).sub (hD_int.div_const _)) hNs_int
  have hce_J := condExp_eq_const_of_indep_history hT
    (hJ_eq ▸ (measurable_pathCumLinearDelay δ).comp
      (measurable_pi_iff.mpr (TauCeti.Probability.measurable_renewalRestart hT s)))
    (hJ_eq ▸ (indepFun_renewalRestart_history hT hindep hlaw s).comp
      (measurable_pathCumLinearDelay δ) measurable_id)
    (by rw [hJ_ident.integral_eq, integral_cumLinearDelay_eq hT hindep hlaw δ])
  have hce_D1 := condExp_eq_const_of_indep_history hT (c := 0)
    (X := fun ω ↦ (δ : ℝ) - (D ω : ℝ) / (rate : ℝ))
    (measurable_const.sub ((measurable_from_nat.comp hD_meas_nat).div_const _))
    (hD_indep.comp (measurable_const.sub (measurable_id.div_const _)) measurable_id)
    (by rw [integral_sub (integrable_const _) (hD_int.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, hD_exp]; field_simp; ring)
  have hce_D2 := condExp_eq_const_of_indep_history hT (c := (rate : ℝ) * (δ : ℝ) ^ 2 / 2)
    (X := fun ω ↦ ((D ω : ℝ) ^ 2 - (D ω : ℝ)) / (2 * (rate : ℝ)))
    ((((measurable_from_nat.comp hD_meas_nat).pow_const 2).sub
      (measurable_from_nat.comp hD_meas_nat)).div_const _)
    (hD_indep.comp (((measurable_id.pow_const 2).sub measurable_id).div_const _) measurable_id)
    (by rw [integral_div, integral_sub hD_sq_int hD_int, hD_sq, hD_exp]; field_simp; ring)
  have hae_M : (fun ω ↦ cumLinearDelay T_arr ((s + δ : ℝ≥0) : ℝ) ω -
      ((demandCount T_arr (s + δ) ω : ℝ) ^ 2 -
        (demandCount T_arr (s + δ) ω : ℝ)) / (2 * (rate : ℝ))) =ᵐ[P]
      fun ω ↦ (cumLinearDelay T_arr (s : ℝ) ω -
          ((demandCount T_arr s ω : ℝ) ^ 2 - (demandCount T_arr s ω : ℝ)) / (2 * (rate : ℝ))) +
        (((δ : ℝ) - (D ω : ℝ) / (rate : ℝ)) * (demandCount T_arr s ω : ℝ) +
          (J ω - ((D ω : ℝ) ^ 2 - (D ω : ℝ)) / (2 * (rate : ℝ)))) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with
      ω hω
    have hle : demandCount T_arr s ω ≤ demandCount T_arr (s + δ) ω :=
      TauCeti.Probability.monotone_renewalCountNat T_arr ω (le_self_add (a := s) (b := δ))
    have hN_add : (demandCount T_arr (s + δ) ω : ℝ) =
        (demandCount T_arr s ω : ℝ) + (D ω : ℝ) := by
      dsimp only [D]; rw [Nat.cast_sub hle]; ring
    dsimp only [J]; rw [cumLinearDelay_add_eq T_arr hω s δ, hN_add]; field_simp; ring
  have hJ_sub_int : Integrable
      (fun ω ↦ J ω - ((D ω : ℝ) ^ 2 - (D ω : ℝ)) / (2 * (rate : ℝ))) P :=
    hJ_int.sub ((hD_sq_int.sub hD_int).div_const _)
  have hce_J_diff : P[fun ω ↦ J ω - ((D ω : ℝ) ^ 2 - (D ω : ℝ)) / (2 * (rate : ℝ)) |
      demandFiltration T_arr hT s] =ᵐ[P] fun _ ↦ 0 := by
    refine (condExp_sub hJ_int ((hD_sq_int.sub hD_int).div_const _) _).trans ?_
    filter_upwards [hce_J, hce_D2] with ω h1 h2; simp [h1, h2]
  have hce_cross : P[fun ω ↦ ((δ : ℝ) - (D ω : ℝ) / (rate : ℝ)) * (demandCount T_arr s ω : ℝ) |
      demandFiltration T_arr hT s] =ᵐ[P] fun _ ↦ 0 := by
    refine (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_demandCount T_arr hT le_rfl)
      hcross_int ((integrable_const _).sub (hD_int.div_const _))).trans ?_
    filter_upwards [hce_D1] with ω h1; simp [h1]
  dsimp only
  refine (condExp_congr_ae hae_M).trans
    ((condExp_add hMs_int (hcross_int.add hJ_sub_int) _).trans ?_)
  rw [condExp_of_stronglyMeasurable ((demandFiltration T_arr hT).le s) (hM_sm s) hMs_int]
  filter_upwards [condExp_add hcross_int hJ_sub_int (demandFiltration T_arr hT s),
    hce_cross, hce_J_diff] with ω hr1 hc hj
  rw [Pi.add_apply, hr1, Pi.add_apply, hc, hj, add_zero, add_zero]

end Martingales

/-! ### Dyadic Optional Stopping at `τ_{q_H} ∧ T_H` -/

section OptionalStopping

/-- Canonical coordinate realization of the hybrid cycle length `τ_{q_H} ∧ T_H`. -/
theorem hybridCycleLength_comp {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridCycleLength (fun n x ↦ x n) qH TH (fun m ↦ T m ω) = hybridCycleLength T qH TH ω := by
  simp only [hybridCycleLength_def, firstHittingTime_def, arrival_pi]

private noncomputable def pathHybridCycleLength (qH : ℕ) (TH : ℝ≥0) (w : ℕ → ℝ≥0) : ℝ≥0 :=
  hybridCycleLength (fun n x ↦ x n) qH TH w

private lemma measurable_pathHybridCycleLength (qH : ℕ) (TH : ℝ≥0) :
    Measurable (pathHybridCycleLength qH TH) := by
  rw [show pathHybridCycleLength qH TH = fun w : ℕ → ℝ≥0 ↦ min (∑ i ∈ Finset.range qH, w i) TH
    from funext fun w ↦ by simp only [pathHybridCycleLength, hybridCycleLength_def,
      firstHittingTime_def, TauCeti.Probability.arrival_def]]
  exact (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).min measurable_const

private lemma pathHybridCycleLength_apply {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) : pathHybridCycleLength qH TH (fun n ↦ T n ω) = hybridCycleLength T qH TH ω :=
  hybridCycleLength_comp T qH TH ω

/-- Measurability of the hybrid consolidation cycle length `τ_{q_H} ∧ T_H`. -/
theorem measurable_hybridCycleLength {Ω : Type*} [MeasurableSpace Ω]
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) (qH : ℕ) (TH : ℝ≥0) :
    Measurable (hybridCycleLength T_arr qH TH) := by
  rw [show hybridCycleLength T_arr qH TH = pathHybridCycleLength qH TH ∘ fun ω n ↦ T_arr n ω from
    funext fun ω ↦ (pathHybridCycleLength_apply T_arr qH TH ω).symm]
  exact (measurable_pathHybridCycleLength qH TH).comp (measurable_pi_iff.mpr hT)

/-- Canonical coordinate realization of the consolidated load `N(τ_{q_H} ∧ T_H)`. -/
theorem demandCount_hybridCycleLength_comp {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) :
    demandCount (fun n x ↦ x n)
      (hybridCycleLength (fun n x ↦ x n) qH TH (fun m ↦ T m ω)) (fun m ↦ T m ω) =
      demandCount T (hybridCycleLength T qH TH ω) ω := by
  simp only [demandCount_def, hybridCycleLength_comp, renewalCountNat_pi]

private noncomputable def pathDemandCountHybrid (qH : ℕ) (TH : ℝ≥0) (w : ℕ → ℝ≥0) : ℕ :=
  demandCount (fun n x ↦ x n) (pathHybridCycleLength qH TH w) w

private lemma measurable_pathDemandCountHybrid (qH : ℕ) (TH : ℝ≥0) :
    Measurable (pathDemandCountHybrid qH TH) := by
  classical
  rw [show pathDemandCountHybrid qH TH = fun w : ℕ → ℝ≥0 ↦
      if Tendsto (fun n ↦ TauCeti.Probability.arrival (fun m x ↦ x m) n w) atTop atTop then
        ⌊(∑' n : ℕ, if TauCeti.Probability.arrival (fun m x ↦ x m) (n + 1) w ≤
          pathHybridCycleLength qH TH w then (1 : ℝ≥0∞) else 0).toReal⌋₊
      else 0 from funext fun w ↦ by simp only [pathDemandCountHybrid, demandCount_def,
        TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCount_def]]
  have harr : ∀ n : ℕ, Measurable (fun w : ℕ → ℝ≥0 ↦
      TauCeti.Probability.arrival (fun m x ↦ x m) n w) := fun n ↦ by
    simp only [TauCeti.Probability.arrival_def]
    exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
  have hS : MeasurableSet {w : ℕ → ℝ≥0 | Tendsto (fun n ↦
      TauCeti.Probability.arrival (fun m x ↦ x m) n w) atTop atTop} := by
    rw [show {w : ℕ → ℝ≥0 | Tendsto (fun n ↦
        TauCeti.Probability.arrival (fun m x ↦ x m) n w) atTop atTop} =
        ⋂ m : ℕ, ⋃ K : ℕ, ⋂ n : ℕ, ⋂ (_ : K ≤ n),
          {w : ℕ → ℝ≥0 | (m : ℝ≥0) ≤ TauCeti.Probability.arrival (fun m x ↦ x m) n w} from by
      ext w; simp only [Set.mem_ofPred_eq, Filter.tendsto_atTop_atTop, Set.mem_iInter,
        Set.mem_iUnion]
      exact ⟨fun h m ↦ h (m : ℝ≥0), fun h b ↦ let ⟨m, hm⟩ := exists_nat_ge b;
        let ⟨K, hK⟩ := h m; ⟨K, fun n hn ↦ hm.trans (hK n hn)⟩⟩]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (harr n)
  exact Measurable.ite hS (Measurable.tsum fun n ↦ Measurable.ite
    (measurableSet_le (harr (n + 1)) (measurable_pathHybridCycleLength qH TH))
    measurable_const measurable_const).ennreal_toReal.nat_floor measurable_const

private lemma pathDemandCountHybrid_apply {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) : pathDemandCountHybrid qH TH (fun n ↦ T n ω) =
      demandCount T (hybridCycleLength T qH TH ω) ω := by
  simp only [pathDemandCountHybrid, demandCount_def, pathHybridCycleLength_apply,
    renewalCountNat_pi]

/-- Almost surely, the demand count at time `0` vanishes for an exponential arrival process. -/
theorem ae_demandCount_zero_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr : ℕ → Ω → ℝ≥0} (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P) :
    ∀ᵐ ω ∂P, demandCount T_arr 0 ω = 0 := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw 0)] with ω hω h0
  rw [demandCount_def, TauCeti.Probability.renewalCountNat_eq_iff hω,
    TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_def]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]; exact ⟨le_rfl, NNReal.coe_pos.mp h0⟩

/-- Pathwise bounds `0 ≤ W(t) ≤ s * N(s)` for `t ≤ s`. -/
theorem cumLinearDelay_le_mul {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) {t s : ℝ≥0} (hts : t ≤ s)
    (ω : Ω) : 0 ≤ cumLinearDelay T_arr (t : ℝ) ω ∧
      cumLinearDelay T_arr (t : ℝ) ω ≤ (s : ℝ) * (demandCount T_arr s ω : ℝ) := by
  rw [cumLinearDelay_def]
  refine ⟨intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ Nat.cast_nonneg _, ?_⟩
  have hmono := intervalIntegral.integral_mono_on t.coe_nonneg
    ((monotone_demandCount_real T_arr ω).intervalIntegrable (μ := volume))
    (intervalIntegrable_const (μ := volume)) fun _ hu ↦ Nat.cast_le.mpr
      (TauCeti.Probability.monotone_renewalCountNat T_arr ω
        ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hts))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg _))

/-- Right-continuity of `t ↦ (N(t) : ℝ)` at every `L : ℝ≥0`. -/
theorem continuousWithinAt_demandCount_Ici {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (L : ℝ≥0)
    (ω : Ω) : ContinuousWithinAt (fun t : ℝ≥0 ↦ (demandCount T_arr t ω : ℝ)) (Set.Ici L) L := by
  simp_rw [demandCount_def]
  exact (continuous_bot (f := (Nat.cast : ℕ → ℝ))).continuousAt.comp_continuousWithinAt
    (TauCeti.Probability.continuousWithinAt_renewalCountNat_Ici T_arr L ω)

/-- Right-continuity of `t ↦ W(t)` at every `L : ℝ≥0`. -/
theorem continuousWithinAt_cumLinearDelay_Ici {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (L : ℝ≥0)
    (ω : Ω) : ContinuousWithinAt (fun t : ℝ≥0 ↦ cumLinearDelay T_arr (t : ℝ) ω) (Set.Ici L) L := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ((t : ℝ) - (L : ℝ)) * ((demandCount T_arr L ω : ℝ) + 1))
      (𝓝[Set.Ici L] L) (𝓝 0) := by
    simpa using (((NNReal.continuous_coe.continuousWithinAt (s := Set.Ici L) (x := L)).sub
      (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ (L : ℝ)) (Set.Ici L) L)).mul_const
      ((demandCount T_arr L ω : ℝ) + 1)).tendsto
  filter_upwards [TauCeti.Probability.eventually_renewalCountNat_eq_nhdsGE T_arr L ω,
    eventually_nhdsWithin_of_forall fun _ h ↦ h, hlim (gt_mem_nhds hε)] with t htN htL hbd
  have hbd' : ((t : ℝ) - (L : ℝ)) * ((demandCount T_arr L ω : ℝ) + 1) < ε := hbd
  have hsplit := cumLinearDelay_sub_eq T_arr L t ω
  have hnn : 0 ≤ ∫ u in (L : ℝ)..(t : ℝ), (demandCount T_arr u.toNNReal ω : ℝ) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr htL) fun _ _ ↦ Nat.cast_nonneg _
  have hle_int := intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr htL)
    ((monotone_demandCount_real T_arr ω).intervalIntegrable (μ := volume))
    (intervalIntegrable_const (μ := volume) (c := (demandCount T_arr L ω : ℝ))) fun _ hu ↦ by
      have hle' : TauCeti.Probability.renewalCountNat T_arr _ ω ≤
          TauCeti.Probability.renewalCountNat T_arr t ω :=
        TauCeti.Probability.monotone_renewalCountNat T_arr ω
          (Real.toNNReal_le_iff_le_coe.mpr hu.2)
      rw [htN] at hle'; rw [demandCount_def, demandCount_def]; exact Nat.cast_le.mpr hle'
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  rw [Real.dist_eq, abs_of_nonneg (hsplit ▸ hnn), hsplit]
  have hsub_nn : 0 ≤ (t : ℝ) - (L : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr htL)
  nlinarith

private lemma measurableSet_biUnion_or_eq {Ω : Type*} (m : MeasurableSpace Ω) (n k0 : ℕ)
    (S : ℕ → Set Ω) (hS : ∀ k ≤ n, MeasurableSet[m] (S k)) :
    MeasurableSet[m] (⋃ k ∈ Finset.range (n + 1), {ω : Ω | k = k0 ∨ ω ∈ S k}) := by
  let _ := m
  refine Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k hk ↦ ?_
  exact (by by_cases h : k = k0 <;> simp [h] : MeasurableSet {(_ : Ω) | k = k0}).union
    (hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Measurability of the consolidated demand count `N(τ_{q_H} ∧ T_H)`. -/
theorem measurable_demandCount_hybridCycleLength {Ω : Type*} [MeasurableSpace Ω]
    {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n)) (qH : ℕ) (TH : ℝ≥0) :
    Measurable (fun ω ↦ demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω) := by
  rw [show (fun ω ↦ demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω) =
      pathDemandCountHybrid qH TH ∘ fun ω n ↦ T_arr n ω from
    funext fun ω ↦ (pathDemandCountHybrid_apply T_arr qH TH ω).symm]
  exact (measurable_pathDemandCountHybrid qH TH).comp (measurable_pi_iff.mpr hT)

/-- Integrability of all polynomial moments `(N(τ_{q_H} ∧ T_H))^k` of the consolidated load. -/
theorem integrable_demandCount_hybridCycleLength_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) (k : ℕ) :
    Integrable (fun ω ↦ (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ^ k) P := by
  have _ := hindep.isProbabilityMeasure
  refine Integrable.of_bound ((measurable_from_nat.comp
    (measurable_demandCount_hybridCycleLength hT qH TH)).pow_const k).aestronglyMeasurable
    ((qH : ℝ) ^ k) ?_
  filter_upwards [ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), hω]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.min_le_right _ _) k

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

/-- Dyadic optional stopping at `τ_{q_H} ∧ T_H` for any right-continuous martingale `M` with
respect to `demandFiltration` vanishing a.s. at `0` and dominated on `[0, T_H]` by an integrable
random variable `B`. -/
theorem integral_stopped_hybridCycleLength_eq_zero (hT : ∀ n, Measurable (T_arr n))
    (hindep : iIndepFun T_arr P) {rate : ℝ≥0}
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M (demandFiltration T_arr hT) P) (hM0 : M 0 =ᵐ[P] 0)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun t : ℝ≥0 ↦ M t ω)
      (Set.Ici (hybridCycleLength T_arr qH TH ω)) (hybridCycleLength T_arr qH TH ω))
    {B : Ω → ℝ} (hB_int : Integrable B P)
    (hB_bound : ∀ t : ℝ≥0, t ≤ TH → ∀ᵐ ω ∂P, |M t ω| ≤ B ω) :
    ∫ ω, M (hybridCycleLength T_arr qH TH ω) ω ∂P = 0 := by
  classical
  have _ := hindep.isProbabilityMeasure
  let tgrid : ℕ → ℕ → ℝ≥0 := fun n k ↦ ((min k (2 ^ n) : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) * TH
  have htgrid_mono : ∀ n, Monotone (tgrid n) := fun n _ _ _ ↦ by dsimp only [tgrid]; gcongr
  have htgrid_le : ∀ n k, tgrid n k ≤ TH := fun n k ↦ by
    simpa [tgrid] using mul_le_mul_of_nonneg_right (div_le_one_of_le₀
      (by exact_mod_cast min_le_right k (2 ^ n) : ((min k (2 ^ n) : ℕ) : ℝ≥0) ≤ 2 ^ n)
      (by positivity)) TH.coe_nonneg
  have htgrid_end : ∀ n, tgrid n (2 ^ n) = TH := fun n ↦ by dsimp only [tgrid]; simp
  let ℱn : ℕ → Filtration ℕ ‹MeasurableSpace Ω› := fun n ↦
    { seq := fun k ↦ demandFiltration T_arr hT (tgrid n k)
      mono' := fun _ _ hkm ↦ (demandFiltration T_arr hT).mono (htgrid_mono n hkm)
      le' := fun k ↦ (demandFiltration T_arr hT).le (tgrid n k) }
  let Mn : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ M (tgrid n k) ω
  have hMn : ∀ n, Martingale (Mn n) (ℱn n) P := fun n ↦
    ⟨fun k ↦ hM.stronglyAdapted (tgrid n k), fun k m hkm ↦ hM.2 _ _ (htgrid_mono n hkm)⟩
  let σ : ℕ → Ω → ℕ := fun n ω ↦
    Nat.find (⟨2 ^ n, Or.inl rfl⟩ : ∃ k : ℕ, k = 2 ^ n ∨ qH ≤ demandCount T_arr (tgrid n k) ω)
  have hσ_le : ∀ n ω, σ n ω ≤ 2 ^ n := fun n ω ↦ Nat.find_min' _ (Or.inl rfl)
  let τ : ℕ → Ω → WithTop ℕ := fun n ω ↦ WithTop.some (σ n ω)
  have hτ_bdd : ∀ n ω, τ n ω ≤ (2 ^ n : WithTop ℕ) := fun n ω ↦ WithTop.coe_le_coe.mpr (hσ_le n ω)
  have hτ : ∀ n, IsStoppingTime (ℱn n) (τ n) := fun n m ↦ by
    change MeasurableSet[(ℱn n) m] {ω | τ n ω ≤ m}
    by_cases hm : 2 ^ n ≤ m
    · rw [show {ω : Ω | τ n ω ≤ m} = Set.univ from Set.eq_univ_iff_forall.mpr fun ω ↦
        (hτ_bdd n ω).trans (WithTop.coe_le_coe.mpr hm)]
      exact @MeasurableSet.univ Ω ((ℱn n) m)
    · rw [show {ω : Ω | τ n ω ≤ m} = ⋃ k ∈ Finset.range (m + 1),
          {ω : Ω | k = 2 ^ n ∨ ω ∈ {ω | qH ≤ demandCount T_arr (tgrid n k) ω}} from by
        ext ω; simp only [τ, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
          exists_prop]
        change (WithTop.some (σ n ω) ≤ WithTop.some m) ↔ _; rw [WithTop.coe_le_coe]
        exact Nat.find_le_iff _ m]
      exact measurableSet_biUnion_or_eq ((ℱn n) m) m (2 ^ n) _ fun k hk ↦
        (measurable_demandCount_filtration T_arr hT (htgrid_mono n hk)) measurableSet_Ici
  have hstop_int_zero : ∀ n, ∫ ω, stoppedValue (Mn n) (τ n) ω ∂P = 0 := fun n ↦ by
    have hle1 := (Martingale.submartingale (hMn n)).expected_stoppedValue_mono
      (isStoppingTime_const _ 0) (hτ n) (fun _ ↦ zero_le) (hτ_bdd n)
    have hle2 := (Martingale.submartingale (hMn n).neg).expected_stoppedValue_mono
      (isStoppingTime_const _ 0) (hτ n) (fun _ ↦ zero_le) (hτ_bdd n)
    have hMn0 : Mn n 0 =ᵐ[P] 0 := hM0.mono fun ω hω ↦ by simpa [Mn, tgrid] using hω
    have h0 : ∫ ω, stoppedValue (Mn n) (fun _ ↦ (0 : WithTop ℕ)) ω ∂P = 0 := by
      simpa [stoppedValue] using integral_congr_ae hMn0
    have h0' : ∫ ω, stoppedValue (-Mn n) (fun _ ↦ (0 : WithTop ℕ)) ω ∂P = 0 := by
      change ∫ ω, -Mn n 0 ω ∂P = 0; rw [integral_neg]; simpa [stoppedValue] using h0
    have hs' : ∫ ω, stoppedValue (-Mn n) (τ n) ω ∂P = -∫ ω, stoppedValue (Mn n) (τ n) ω ∂P := by
      change ∫ ω, -(Mn n (τ n ω).untopA ω) ∂P = _; exact integral_neg _
    change ∫ ω, stoppedValue (Mn n) (fun _ ↦ (0 : WithTop ℕ)) ω ∂P ≤ _ at hle1
    change ∫ ω, stoppedValue (-Mn n) (fun _ ↦ (0 : WithTop ℕ)) ω ∂P ≤ _ at hle2
    linarith
  have hB_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ‖stoppedValue (Mn n) (τ n) ω‖ ≤ B ω := by
    filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k : Fin (2 ^ n + 1) ↦
      hB_bound (tgrid n k) (htgrid_le n k)] with ω hω n
    change ‖M (tgrid n (σ n ω)) ω‖ ≤ B ω
    simpa [Real.norm_eq_abs] using hω n ⟨σ n ω, Nat.lt_succ_of_le (hσ_le n ω)⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue (Mn n) (τ n) ω) atTop
      (𝓝 (M (hybridCycleLength T_arr qH TH ω) ω)) := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
      hrc] with ω hω hrcω
    have hge : ∀ n : ℕ, hybridCycleLength T_arr qH TH ω ≤ tgrid n (σ n ω) := fun n ↦ by
      rw [hybridCycleLength_def, firstHittingTime_def]
      rcases Nat.find_spec (⟨2 ^ n, Or.inl rfl⟩ :
          ∃ k : ℕ, k = 2 ^ n ∨ qH ≤ demandCount T_arr (tgrid n k) ω) with h2n | hq
      · change σ n ω = 2 ^ n at h2n; rw [h2n, htgrid_end n]; exact min_le_right _ _
      · exact (min_le_left _ _).trans ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hq)
    have hle : ∀ n : ℕ, tgrid n (σ n ω) ≤ hybridCycleLength T_arr qH TH ω + TH / 2 ^ n :=
      fun n ↦ by
      cases hσ : σ n ω with
      | zero => simp [tgrid]
      | succ k =>
        have hk_lt_σ : k < σ n ω := by rw [hσ]; exact Nat.lt_succ_self k
        have hk_lt : k < 2 ^ n := hk_lt_σ.trans_le (hσ_le n ω)
        have hnot := Nat.find_min (⟨2 ^ n, Or.inl rfl⟩ :
          ∃ j : ℕ, j = 2 ^ n ∨ qH ≤ demandCount T_arr (tgrid n j) ω) hk_lt_σ
        have hk_le_L : tgrid n k ≤ hybridCycleLength T_arr qH TH ω := le_min
          (lt_of_not_ge fun hle' ↦ hnot (Or.inr
            ((TauCeti.Probability.le_renewalCountNat_iff hω).mpr hle'))).le (htgrid_le n k)
        have hstep : tgrid n (k + 1) = tgrid n k + TH / 2 ^ n := by
          dsimp only [tgrid]
          rw [min_eq_left hk_lt.le, min_eq_left (Nat.succ_le_of_lt hk_lt)]; push_cast; ring
        rw [hstep]; gcongr
    have htend_right : Tendsto (fun n : ℕ ↦ hybridCycleLength T_arr qH TH ω + TH / 2 ^ n)
        atTop (𝓝 (hybridCycleLength T_arr qH TH ω)) := by
      rw [← NNReal.tendsto_coe]
      simp_rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
      simpa using (tendsto_const_nhds (x := (hybridCycleLength T_arr qH TH ω : ℝ))).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    exact hrcω.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_right hge hle,
        Eventually.of_forall hge⟩)
  exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence B
    (fun n ↦ ((Martingale.submartingale (hMn n)).integrable_stoppedValue (hτ n)
      (hτ_bdd n)).aestronglyMeasurable) hB_int (fun n ↦ hB_all.mono fun _ hω ↦ hω n) hlim)
    (by simp only [hstop_int_zero]; exact tendsto_const_nhds)

end OptionalStopping

end

end Papers.arxiv_2012_02392
