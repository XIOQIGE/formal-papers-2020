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

public import PaperLib.Probability.Renewal.Reward.Basic
public import Papers.arxiv_2012_02392.HybridInventoryModel
public import Papers.arxiv_2012_02392.PoissonProcessMartingale
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Hybrid Cycle Delays, Multi-Cycle Bridges, and Cost Rate (`arXiv:2012.02392`)

Formalizes the continuous-time consolidation cycle length and linear waiting delay formulas
(Eqs. 5, 20, 22), the pathwise replenishment-cycle inventory holding integral and multi-cycle
expectation bridges (Eqs. 8–10, 12, 21), and the long-run renewal-reward theorem for the exact
average cost rate `AC_HP` (Eq. 4 `eq:average cost rate`, `main.tex:282`) of Wei, Cetinkaya, and
Cline (`arXiv:2012.02392`).

## Main Declarations

* `integral_hybridCycleLength`, `integrable_hybridLinearDelay`, `integral_hybridLinearDelay`,
  `AOD_HP_eq_integral_ratio`: single-cycle consolidation length and linear delay (Eqs. 5, 20, 22).
* `inventoryHoldingIntegral`, `cycleInventoryLevel`, `intervalIntegral_cycleInventoryLevel_eq`:
  pathwise cumulative inventory holding integral within a replenishment cycle (`main.tex:381–391`).
* `integral_sum_hybridCycleLength_eq`, `integral_inventoryHoldingIntegral_eq`,
  `integral_sum_hybridLinearDelay_eq`, `integral_replenishDemand_of_arr_eq`,
  `integral_replenishCycleCount_of_arr_eq`: multi-cycle expectation bridges (Eqs. 8–10, 12, 21).
* `replenishCycleLength`, `replenishCycleTotalCost`, `integral_replenishCycleTotalCost_eq`,
  `prob_replenishCycleLength_eq_zero_lt_one`, `identDistrib_cycle_stream`,
  `tendsto_integral_hybridTotalCost_div`,
  `tendsto_integral_completedRenewalReward_hybridCost_div`: pathwise replenishment-cycle cost and
  the Renewal Reward Theorem (Eq. 4 `eq:average cost rate`).

## Source correspondence

* Eq. (4) (`eq:average cost rate`, `main.tex:282`): `tendsto_integral_hybridTotalCost_div`,
  `tendsto_integral_completedRenewalReward_hybridCost_div`.
* Eq. (5) (`eq:consolidation cycle`, `main.tex:308`): `integral_hybridCycleLength`.
* Eqs. (8)–(10) (`eq:replenishment cycle`, `eq:EK`, `eq:expected replenish cycle length`,
  `main.tex:341–360`): `integral_replenishDemand_of_arr_eq`,
  `integral_replenishCycleCount_of_arr_eq`, `integral_sum_hybridCycleLength_eq`.
* Pathwise inventory integral & Eq. (12) (`eq:holding`, `main.tex:381–410`): `cycleInventoryLevel`,
  `intervalIntegral_cycleInventoryLevel_eq`, `integral_inventoryHoldingIntegral_eq`.
* Eqs. (20)–(22) (`linear delay`, `eq:waiting cost`, `AOD_HP`, `main.tex:516–526`):
  `integral_hybridLinearDelay`, `integral_sum_hybridLinearDelay_eq`, `AOD_HP_eq_integral_ratio`.
* Eqs. (11), (13), (19), (21), (28) (`main.tex:373–581`): `integral_replenishCycleTotalCost_eq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

public section

/-! ### Single-Cycle Consolidation Length and Linear Delay Formulas (Eqs. 5, 20, 22) -/

section CycleDelayFormulas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_arr : ℕ → Ω → ℝ≥0}

private noncomputable def pathHybridLinearDelay (qH : ℕ) (TH : ℝ≥0) (w : ℕ → ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range
      (demandCount (fun n x ↦ x n) (hybridCycleLength (fun n x ↦ x n) qH TH w) w),
    ((hybridCycleLength (fun n x ↦ x n) qH TH w : ℝ) -
      (firstHittingTime (fun n x ↦ x n) (k + 1) w : ℝ))

private lemma measurable_pathHybridLinearDelay (qH : ℕ) (TH : ℝ≥0) :
    Measurable (pathHybridLinearDelay qH TH) := by
  let F : ℕ → (ℕ → ℝ≥0) → ℝ := fun m w ↦ ∑ k ∈ Finset.range m,
    ((hybridCycleLength (fun n x ↦ x n) qH TH w : ℝ) -
      (firstHittingTime (fun n x ↦ x n) (k + 1) w : ℝ))
  have hHL : Measurable (hybridCycleLength (fun n (x : ℕ → ℝ≥0) ↦ x n) qH TH) :=
    measurable_hybridCycleLength (fun n ↦ measurable_pi_apply n) qH TH
  have hF : ∀ m, Measurable (F m) := fun m ↦ Finset.measurable_fun_sum _ fun k _ ↦ by
    refine hHL.coe_nnreal_real.sub ?_
    simp only [firstHittingTime_def, TauCeti.Probability.arrival_def]
    exact (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i).coe_nnreal_real
  exact (measurable_pi_iff.mpr hF).eval_index
    (measurable_demandCount_hybridCycleLength (fun n ↦ measurable_pi_apply n) qH TH)

private lemma pathHybridLinearDelay_apply {Ω' : Type*} (T : ℕ → Ω' → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω') : pathHybridLinearDelay qH TH (fun n ↦ T n ω) = hybridLinearDelay T qH TH ω := by
  rw [hybridLinearDelay_def, cumLinearDelay_eq_sum_arrival T (NNReal.coe_nonneg _) ω,
    Real.toNNReal_coe]
  rw [pathHybridLinearDelay, demandCount_hybridCycleLength_comp, hybridCycleLength_comp]
  simp only [firstHittingTime_def, arrival_pi]

/-- Measurability of the cumulative linear customer delay `W(τ_{q_H} ∧ T_H)` in one hybrid
consolidation cycle. -/
theorem measurable_hybridLinearDelay (hT : ∀ n, Measurable (T_arr n)) (qH : ℕ) (TH : ℝ≥0) :
    Measurable (hybridLinearDelay T_arr qH TH) := by
  rw [show hybridLinearDelay T_arr qH TH =
      pathHybridLinearDelay qH TH ∘ fun ω n ↦ T_arr n ω from
    funext fun ω ↦ (pathHybridLinearDelay_apply T_arr qH TH ω).symm]
  exact (measurable_pathHybridLinearDelay qH TH).comp (measurable_pi_iff.mpr hT)

/-- Expected consolidation cycle length `𝔼[τ_{q_H} ∧ T_H] = 𝔼[Y_{q_H}] / λ`. -/
theorem integral_hybridCycleLength (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∫ ω, (hybridCycleLength T_arr qH TH ω : ℝ) ∂P =
      truncPoissonMean (rate * TH) qH / (rate : ℝ) := by
  have _ := hindep.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ (demandCount T_arr t ω : ℝ) - (rate : ℝ) * (t : ℝ)
  have hN1 : Integrable (fun ω ↦ (demandCount T_arr TH ω : ℝ)) P := by
    simpa using integrable_demandCount_pow hT hindep hlaw TH 1
  have hB_bound : ∀ t : ℝ≥0, t ≤ TH → ∀ᵐ ω ∂P,
      |M t ω| ≤ (demandCount T_arr TH ω : ℝ) + (rate : ℝ) * (TH : ℝ) := fun t ht ↦
    Eventually.of_forall fun ω ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact add_le_add (Nat.cast_le.mpr (TauCeti.Probability.monotone_renewalCountNat T_arr ω ht))
        (mul_le_mul_of_nonneg_left ht (NNReal.coe_nonneg _)))
  have hzero := integral_stopped_hybridCycleLength_eq_zero hT hindep hlaw qH TH
    (martingale_demandCount_sub_rate hT hindep hlaw)
    (ae_demandCount_zero_of_expMeasure hindep hlaw |>.mono fun ω h0 ↦ by simp [h0])
    (Eventually.of_forall fun ω ↦ (continuousWithinAt_demandCount_Ici T_arr _ ω).sub
      (continuous_const.mul NNReal.continuous_coe).continuousWithinAt)
    (hN1.add (integrable_const _)) hB_bound
  have hL_int : Integrable (fun ω ↦ (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ)) P :=
    Integrable.of_bound ((measurable_hybridCycleLength hT qH TH).coe_nnreal_real.const_mul
      _).aestronglyMeasurable ((rate : ℝ) * (TH : ℝ)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr (by rw [hybridCycleLength_def]; exact min_le_right _ _))
          (NNReal.coe_nonneg _))
  have hNL_int : Integrable (fun ω ↦
      (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) P := by
    simpa using integrable_demandCount_hybridCycleLength_pow hT hindep hlaw qH TH 1
  have hsub : ∫ ω, (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ∂P -
      ∫ ω, (rate : ℝ) * (hybridCycleLength T_arr qH TH ω : ℝ) ∂P = 0 := by
    simpa [M, ← integral_sub hNL_int hL_int] using hzero
  rw [integral_const_mul, integral_demandCount_hybridCycleLength hT hindep hlaw qH TH] at hsub
  exact (eq_div_iff_mul_eq (NNReal.coe_pos.mpr hr).ne').mpr (by linarith)

/-- Integrability of cumulative linear delay `W(τ_{q_H} ∧ T_H)` in one hybrid consolidation
cycle. -/
theorem integrable_hybridLinearDelay (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    Integrable (hybridLinearDelay T_arr qH TH) P := by
  have _ := hindep.isProbabilityMeasure
  have hmeas : Measurable (hybridLinearDelay T_arr qH TH) :=
    measurable_hybridLinearDelay hT qH TH
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((qH : ℝ) * (TH : ℝ)) ?_
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_demandCount_hybridCycleLength_eq hindep hlaw qH TH] with ω hω hN
  let L := hybridCycleLength T_arr qH TH ω
  rw [hybridLinearDelay_def, cumLinearDelay_eq_sum_arrival T_arr (NNReal.coe_nonneg _) ω,
    Real.toNNReal_coe, Real.norm_of_nonneg (Finset.sum_nonneg fun k hk ↦ by
      rw [Finset.mem_range, demandCount_def] at hk; rw [firstHittingTime_def]
      exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk)))]
  calc ∑ k ∈ Finset.range (demandCount T_arr L ω),
        ((L : ℝ) - (firstHittingTime T_arr (k + 1) ω : ℝ))
      ≤ ∑ _ ∈ Finset.range (demandCount T_arr L ω), (TH : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        have hL : (L : ℝ) ≤ TH := NNReal.coe_le_coe.mpr (by
          dsimp only [L]; rw [hybridCycleLength_def]; exact min_le_right _ _)
        linarith [NNReal.coe_nonneg (firstHittingTime T_arr (k + 1) ω)]
    _ = (demandCount T_arr L ω : ℝ) * (TH : ℝ) := by simp
    _ ≤ (qH : ℝ) * (TH : ℝ) := by gcongr; rw [hN]; exact_mod_cast Nat.min_le_right _ _

/-- Expected cumulative linear delay per consolidation cycle:
`𝔼[W_{HP}] = 𝔼[Y_{q_H} (Y_{q_H} - 1)] / (2 λ)`. -/
theorem integral_hybridLinearDelay (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    ∫ ω, hybridLinearDelay T_arr qH TH ω ∂P =
      truncPoissonSecondFalling (rate * TH) qH / (2 * (rate : ℝ)) := by
  have _ := hindep.isProbabilityMeasure
  have h2r : 0 < 2 * (rate : ℝ) := by have hr' : (0 : ℝ) < rate := hr; positivity
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ cumLinearDelay T_arr (t : ℝ) ω -
    ((demandCount T_arr t ω : ℝ) ^ 2 - (demandCount T_arr t ω : ℝ)) / (2 * (rate : ℝ))
  let B : Ω → ℝ := fun ω ↦ (TH : ℝ) * (demandCount T_arr TH ω : ℝ) +
    ((demandCount T_arr TH ω : ℝ) ^ 2 + (demandCount T_arr TH ω : ℝ)) / (2 * (rate : ℝ))
  have hN1 : Integrable (fun ω ↦ (demandCount T_arr TH ω : ℝ)) P := by
    simpa using integrable_demandCount_pow hT hindep hlaw TH 1
  have hB_bound : ∀ t : ℝ≥0, t ≤ TH → ∀ᵐ ω ∂P, |M t ω| ≤ B ω := fun t ht ↦
    Eventually.of_forall fun ω ↦ by
      have ⟨hW_nn, hW_le⟩ := cumLinearDelay_le_mul T_arr ht ω
      have hN_le : (demandCount T_arr t ω : ℝ) ≤ (demandCount T_arr TH ω : ℝ) :=
        Nat.cast_le.mpr (TauCeti.Probability.monotone_renewalCountNat T_arr ω ht)
      have hfrac : |((demandCount T_arr t ω : ℝ) ^ 2 - (demandCount T_arr t ω : ℝ)) /
          (2 * (rate : ℝ))| ≤ ((demandCount T_arr TH ω : ℝ) ^ 2 +
            (demandCount T_arr TH ω : ℝ)) / (2 * (rate : ℝ)) := by
        rw [abs_div, abs_of_pos h2r]; refine div_le_div_of_nonneg_right ?_ h2r.le
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          nlinarith [Nat.cast_nonneg (α := ℝ) (demandCount T_arr t ω)])
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hW_nn]; exact add_le_add hW_le hfrac)
  have hzero := integral_stopped_hybridCycleLength_eq_zero hT hindep hlaw qH TH
    (martingale_cumLinearDelay hT hindep hr hlaw)
    (ae_demandCount_zero_of_expMeasure hindep hlaw |>.mono fun ω h0 ↦ by
      simp [cumLinearDelay_def, h0])
    (Eventually.of_forall fun ω ↦ by
      set L := hybridCycleLength T_arr qH TH ω
      have hcN := continuousWithinAt_demandCount_Ici T_arr L ω
      exact (continuousWithinAt_cumLinearDelay_Ici T_arr L ω).sub
        (((hcN.pow 2).sub hcN).div_const _))
    ((hN1.const_mul _).add (((integrable_demandCount_pow hT hindep hlaw TH 2).add hN1).div_const
      _)) hB_bound
  have hNL1 : Integrable (fun ω ↦
      (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) P := by
    simpa using integrable_demandCount_hybridCycleLength_pow hT hindep hlaw qH TH 1
  have hNL_int : Integrable (fun ω ↦ ((demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ^
      2 - (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) / (2 * (rate : ℝ))) P :=
    ((integrable_demandCount_hybridCycleLength_pow hT hindep hlaw qH TH 2).sub hNL1).div_const _
  have hsub : ∫ ω, hybridLinearDelay T_arr qH TH ω ∂P -
      ∫ ω, ((demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ^ 2 -
        (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) /
          (2 * (rate : ℝ)) ∂P = 0 := by
    rw [← integral_sub (integrable_hybridLinearDelay hT hindep hlaw qH TH) hNL_int]
    simpa only [M, hybridLinearDelay_def] using hzero
  have hcomp := (hasLaw_demandCount_hybridCycleLength hT hindep hlaw qH TH).integral_comp
    (f := fun n : ℕ ↦ (Nat.descFactorial n 2 : ℝ)) measurable_from_nat.aestronglyMeasurable
  change ∫ ω, (Nat.descFactorial
      (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω) 2 : ℝ) ∂P =
    ∫ n : ℕ, (Nat.descFactorial n 2 : ℝ) ∂((poissonMeasure (rate * TH)).map (fun x ↦ min x qH))
    at hcomp
  rw [integral_map (by fun_prop) measurable_from_nat.aestronglyMeasurable,
    ← truncPoissonFallingMoment_def (rate * TH) qH 2, ← truncPoissonSecondFalling_def] at hcomp
  have hfall : ∫ ω, ((demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ) ^ 2 -
        (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω : ℝ)) ∂P =
      truncPoissonSecondFalling (rate * TH) qH := by
    simp_rw [show ∀ n : ℕ, (n : ℝ) ^ 2 - (n : ℝ) = (Nat.descFactorial n 2 : ℝ) from fun n ↦ by
      cases n with | zero => simp | succ m => simp [Nat.descFactorial_succ]; ring]
    exact hcomp
  rw [integral_div, hfall] at hsub; linarith

/-- `AOD_{HP}` equals the ratio of the expected cumulative linear delay to the expected
consolidated load per cycle. -/
theorem AOD_HP_eq_integral_ratio (hT : ∀ n, Measurable (T_arr n)) (hindep : iIndepFun T_arr P)
    {rate : ℝ≥0} (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T_arr n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (p : HybridPolicyParams) :
    AOD_HP rate p =
      (∫ ω, hybridLinearDelay T_arr p.qH p.TH ω ∂P) /
        (∫ ω, (demandCount T_arr (hybridCycleLength T_arr p.qH p.TH ω) ω : ℝ) ∂P) := by
  rw [AOD_HP_def, integral_hybridLinearDelay hT hindep hr hlaw p.qH p.TH,
    integral_demandCount_hybridCycleLength hT hindep hlaw p.qH p.TH]

end CycleDelayFormulas

/-! ### Pathwise Inventory Holding and Multi-Cycle Expectation Bridges (Eqs. 8–10, 12, 21) -/

section MultiCycleBridges

/-- Pathwise cumulative inventory holding integral within a replenishment cycle:
`∫_0^{∑_{j=1}^{K_H} L_j^C} I(t) dt = ∑_{k=0}^{K_H-1} (Q_H - ∑_{j=0}^{k-1} N_j) L_{k+1}^C`. -/
noncomputable def inventoryHoldingIntegral {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
      QH ω),
    ((QH - ∑ j ∈ Finset.range k,
        demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℕ) : ℝ) *
      (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ)

theorem inventoryHoldingIntegral_def {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) :
    inventoryHoldingIntegral T_arr_seq qH TH QH ω =
      ∑ k ∈ Finset.range (replenishCycleCount
          (fun j ω' ↦
            demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
          QH ω),
        ((QH - ∑ j ∈ Finset.range k,
            demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℕ) : ℝ) *
          (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ) := by
  rfl

/-- Instantaneous warehouse inventory level `I(t)` during a replenishment cycle. -/
noncomputable def cycleInventoryLevel {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  if t = 0 then (QH : ℝ)
  else ∑ k ∈ Finset.range (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
      QH ω),
    (Set.Ioc (∑ j ∈ Finset.range k, (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ))
      (∑ j ∈ Finset.range (k + 1), (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ))).indicator
      (fun _ ↦ ((QH - ∑ j ∈ Finset.range k,
        demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℕ) : ℝ)) t

theorem cycleInventoryLevel_def {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (t : ℝ) (ω : Ω) :
    cycleInventoryLevel T_arr_seq qH TH QH t ω =
      if t = 0 then (QH : ℝ)
      else ∑ k ∈ Finset.range (replenishCycleCount
          (fun j ω' ↦
            demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
          QH ω),
        (Set.Ioc (∑ j ∈ Finset.range k, (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ))
          (∑ j ∈ Finset.range (k + 1),
            (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ))).indicator
          (fun _ ↦ ((QH - ∑ j ∈ Finset.range k,
            demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℕ) : ℝ))
          t := by
  rfl

/-- Pathwise identity equating `∫_0^{∑_{j=1}^{K_H} L_j^C} I(t) dt` with
`inventoryHoldingIntegral`. -/
theorem intervalIntegral_cycleInventoryLevel_eq {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) :
    ∫ t in (0 : ℝ)..(∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ)),
      cycleInventoryLevel T_arr_seq qH TH QH t ω =
      inventoryHoldingIntegral T_arr_seq qH TH QH ω := by
  let L : ℕ → ℝ := fun j ↦ (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ)
  let N_seq : ℕ → Ω → ℕ := fun j ω' ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω'
  let K := replenishCycleCount N_seq QH ω
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, L j
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ NNReal.coe_nonneg _
  rw [intervalIntegral.integral_of_le (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _),
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [cycleInventoryLevel_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.ne'],
    MeasureTheory.integral_finsetSum _ fun k _ ↦ (integrableOn_const
      (C := ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ))
      (hs := (measure_Ioc_lt_top (a := 0) (b := S K)).ne)).indicator measurableSet_Ioc,
    inventoryHoldingIntegral_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : Set.Ioc 0 (S K) ∩ Set.Ioc (S k) (S (k + 1)) = Set.Ioc (S k) (S (k + 1)) :=
    Set.inter_eq_right.mpr
      (Set.Ioc_subset_Ioc (hS_mono (Nat.zero_le k)) (hS_mono (Finset.mem_range.mp hk)))
  rw [setIntegral_indicator measurableSet_Ioc, hsub, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (hS_mono (Nat.le_succ k)),
    show S (k + 1) - S k = L k from by simp [S, Finset.sum_range_succ], mul_comm]

private lemma measurable_finset_sum_wrt {Ω ι M : Type*} (m : MeasurableSpace Ω)
    [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] (s : Finset ι) (f : ι → Ω → M)
    (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ := m
  exact Finset.measurable_fun_sum s hf

private lemma measurable_indicator_wrt {Ω : Type*} (m : MeasurableSpace Ω) {S : Set Ω}
    {f : Ω → ℝ} (hS : MeasurableSet[m] S) (hf : Measurable[m] f) :
    Measurable[m] (S.indicator f) := by
  let _ := m
  exact hf.indicator hS

private lemma measurable_natCast_sub_sum_wrt {Ω : Type*} (m : MeasurableSpace Ω) (QH k : ℕ)
    (f : ℕ → Ω → ℕ) (hf : ∀ j ∈ Finset.range k, Measurable[m] (f j)) :
    Measurable[m] (fun ω ↦ ((QH - ∑ j ∈ Finset.range k, f j ω : ℕ) : ℝ)) := by
  let _ := m
  exact measurable_from_nat.comp (measurable_const.sub (Finset.measurable_fun_sum _ hf))

private lemma replenish_seq_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P) {rate : ℝ≥0}
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (qH : ℕ) (TH : ℝ≥0) :
    let N_seq : ℕ → Ω → ℕ := fun j ω ↦
      demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω
    (∀ j, Measurable (N_seq j)) ∧ iIndepFun N_seq P ∧
      ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P := by
  intro N_seq
  let pathN : (ℕ → ℝ≥0) → ℕ := fun w ↦
    demandCount (fun n x ↦ x n) (hybridCycleLength (fun n x ↦ x n) qH TH w) w
  have hpathN_meas : Measurable pathN :=
    measurable_demandCount_hybridCycleLength (fun n ↦ measurable_pi_apply n) qH TH
  have hN_eq : ∀ j, N_seq j = pathN ∘ fun ω n ↦ T_arr_seq j n ω :=
    fun j ↦ funext fun ω ↦ (demandCount_hybridCycleLength_comp (T_arr_seq j) qH TH ω).symm
  refine ⟨fun j ↦ measurable_demandCount_hybridCycleLength (hT j) qH TH, ?_, fun j ↦
    hasLaw_demandCount_hybridCycleLength (hT j) (hindep_inner j) (hlaw j) qH TH⟩
  have hcomp := hindep_seq.comp (fun _ ↦ pathN) (fun _ ↦ hpathN_meas)
  rwa [show (fun j ↦ pathN ∘ fun ω n ↦ T_arr_seq j n ω) = N_seq from
    funext fun j ↦ (hN_eq j).symm] at hcomp

private lemma measurable_demandCount_hybrid_prefix {Ω : Type*} [MeasurableSpace Ω]
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (qH : ℕ) (TH : ℝ≥0) {j k : ℕ} (hjk : j < k) :
    Measurable[prefixFiltration (fun j ω n ↦ T_arr_seq j n ω)
      (fun j ↦ measurable_pi_iff.mpr (hT j)) k]
      (fun ω ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω) := by
  let pathN : (ℕ → ℝ≥0) → ℕ := fun w ↦
    demandCount (fun n x ↦ x n) (hybridCycleLength (fun n x ↦ x n) qH TH w) w
  have hpathN_meas : Measurable pathN :=
    measurable_demandCount_hybridCycleLength (fun n ↦ measurable_pi_apply n) qH TH
  rw [show (fun ω ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω) =
      pathN ∘ fun ω n ↦ T_arr_seq j n ω from
    funext fun ω ↦ (demandCount_hybridCycleLength_comp (T_arr_seq j) qH TH ω).symm]
  exact hpathN_meas.comp
    (measurable_prefixFiltration_of_lt _ (fun j ↦ measurable_pi_iff.mpr (hT j)) hjk)

private lemma integral_sum_prefix_mul_cycle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) {pathG : (ℕ → ℝ≥0) → ℝ} (hG_meas : Measurable pathG)
    (hG_nn : ∀ w, 0 ≤ pathG w)
    (hG_int : ∀ j, Integrable (fun ω ↦ pathG (fun n ↦ T_arr_seq j n ω)) P)
    {c : ℝ} (hG_exp : ∀ j, ∫ ω, pathG (fun n ↦ T_arr_seq j n ω) ∂P = c)
    (coeff : ℕ → Ω → ℝ)
    (hcoeff_meas : ∀ k, Measurable[prefixFiltration (fun j ω n ↦ T_arr_seq j n ω)
      (fun j ↦ measurable_pi_iff.mpr (hT j)) k] (coeff k))
    {C : ℝ} (hcoeff_bound : ∀ k ω, 0 ≤ coeff k ω ∧ coeff k ω ≤ C) :
    ∫ ω, ∑ k ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), coeff k ω * pathG (fun n ↦ T_arr_seq k n ω) ∂P =
      c * ∫ ω, ∑ k ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), coeff k ω ∂P := by
  have _ := hindep_seq.isProbabilityMeasure
  let stream : ℕ → Ω → (ℕ → ℝ≥0) := fun j ω n ↦ T_arr_seq j n ω
  have hstream : ∀ j, Measurable (stream j) := fun j ↦ measurable_pi_iff.mpr (hT j)
  let ℱ := prefixFiltration stream hstream
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  let A : ℕ → Set Ω := fun k ↦ {ω | ∑ j ∈ Finset.range k, N_seq j ω ≤ QH}
  have hA_meas_ℱ : ∀ k, MeasurableSet[ℱ k] (A k) := fun k ↦
    (measurable_finset_sum_wrt (ℱ k) _ _ fun j hj ↦
      measurable_demandCount_hybrid_prefix hT qH TH (Finset.mem_range.mp hj)) measurableSet_Iic
  let K := replenishCycleCount N_seq QH
  have hk_lt_iff : ∀ᵐ ω ∂P, ∀ k : ℕ, k < K ω ↔ ω ∈ A k := by
    filter_upwards [ae_exists_partialSum_gt hN_meas hN_indep hr hTH hqH hN_law QH,
      ae_le_replenishCycleCount_iff hN_meas hN_indep hr hTH hqH hN_law QH] with ω hω hiff k
    cases k with
    | zero =>
      obtain ⟨hk1, _⟩ := Nat.sInf_mem
        (s := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}) hω
      simp only [K, replenishCycleCount_def, A, Set.mem_ofPred_eq, Finset.range_zero,
        Finset.sum_empty, Nat.zero_le, iff_true]; omega
    | succ m => simpa [K, A, Nat.succ_le_iff] using hiff (k := m + 2) (by omega)
  have hae_tsum : ∀ (f : ℕ → Ω → ℝ),
      (fun ω ↦ ∑ k ∈ Finset.range (K ω), f k ω) =ᵐ[P]
        fun ω ↦ ∑' k : ℕ, (A k).indicator (f k) ω := fun f ↦ by
    filter_upwards [hk_lt_iff] with ω hiff
    rw [tsum_eq_sum (s := Finset.range (K ω))]
    · exact Finset.sum_congr rfl fun k hk ↦
        (Set.indicator_of_mem ((hiff k).mp (Finset.mem_range.mp hk)) _).symm
    · exact fun k hk ↦
        Set.indicator_of_notMem (fun hm ↦ hk (Finset.mem_range.mpr ((hiff k).mpr hm))) _
  let G : ℕ → Ω → ℝ := fun k ω ↦ pathG (stream k ω)
  let termL : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (fun ω' ↦ coeff k ω' * G k ω') ω
  let termR : ℕ → Ω → ℝ := fun k ω ↦ (A k).indicator (coeff k) ω
  have htermR_meas_ℱ : ∀ k, Measurable[ℱ k] (termR k) := fun k ↦
    measurable_indicator_wrt (ℱ k) (hA_meas_ℱ k) (hcoeff_meas k)
  have htermR_meas : ∀ k, Measurable (termR k) := fun k ↦ (htermR_meas_ℱ k).mono (ℱ.le k) le_rfl
  have htermR_indep : ∀ k, IndepFun (termR k) (G k) P := fun k ↦ by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le (hindep_seq.indep_prefixFiltration hstream k)
      (htermR_meas_ℱ k).comap_le ?_
    rw [show G k = pathG ∘ stream k from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hG_meas.comap_le
  have htermR_nn : ∀ k ω, 0 ≤ termR k ω := fun k ω ↦ by
    dsimp only [termR, Set.indicator]; split_ifs; exacts [(hcoeff_bound k ω).1, le_rfl]
  have htermR_int : ∀ k, Integrable (termR k) P := fun k ↦ Integrable.of_bound
    (htermR_meas k).aestronglyMeasurable (max C 0) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (htermR_nn k ω)]; dsimp only [termR, Set.indicator]
      split_ifs; exacts [(hcoeff_bound k ω).2.trans (le_max_left _ _), le_max_right _ _])
  have htermL_eq : ∀ k, termL k = fun ω ↦ termR k ω * G k ω := fun k ↦ funext fun ω ↦ by
    dsimp only [termL, termR, Set.indicator]; split_ifs <;> ring
  have htermL_int : ∀ k, Integrable (termL k) P := fun k ↦
    htermL_eq k ▸ ProbabilityTheory.IndepFun.integrable_mul
      (htermR_indep k) (htermR_int k) (hG_int k)
  have htermL_int_eq : ∀ k, ∫ ω, termL k ω ∂P = (∫ ω, termR k ω ∂P) * c := fun k ↦ by
    rw [htermL_eq k, (htermR_indep k).integral_fun_mul_eq_mul_integral
      (htermR_meas k).aestronglyMeasurable (hG_meas.comp (hstream k)).aestronglyMeasurable,
      hG_exp k]
  have htermR_int_le : ∀ k, ∫ ω, termR k ω ∂P ≤ C * truncPoissonConvCDF (rate * TH) qH k QH := by
    intro k
    have hprob := probReal_le_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law QH
      (k := k + 1) (Nat.succ_pos k)
    rw [Nat.add_sub_cancel] at hprob
    have hPA : P.real (A k) = truncPoissonConvCDF (rate * TH) qH k QH := by
      rw [← hprob]
      exact measureReal_congr (hk_lt_iff.mono fun _ hiff ↦
        by simpa [K, A, Nat.succ_le_iff] using (hiff k).symm)
    have hA_m := (ℱ.le k) _ (hA_meas_ℱ k)
    calc ∫ ω, termR k ω ∂P
        ≤ ∫ ω, (A k).indicator (fun _ ↦ C) ω ∂P :=
          integral_mono (htermR_int k) ((integrable_const C).indicator hA_m) fun ω ↦ by
            dsimp only [termR, Set.indicator]; split_ifs; exacts [(hcoeff_bound k ω).2, le_rfl]
      _ = C * truncPoissonConvCDF (rate * TH) qH k QH := by
          rw [integral_indicator hA_m, setIntegral_const, smul_eq_mul, mul_comm, hPA]
  have hsumm_R : Summable (fun k ↦ ∫ ω, termR k ω ∂P) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (htermR_nn k)) htermR_int_le
      ((summable_truncPoissonConvCDF (mul_pos hr hTH) hqH QH).mul_left C)
  have hsumm_R_int : Summable (fun k ↦ ∫ ω, ‖termR k ω‖ ∂P) := by
    simp_rw [Real.norm_of_nonneg (htermR_nn _ _)]; exact hsumm_R
  have hsumm_L_int : Summable (fun k ↦ ∫ ω, ‖termL k ω‖ ∂P) := by
    have hnn : ∀ k ω, 0 ≤ termL k ω := fun k ω ↦ by
      dsimp only [termL, Set.indicator]; split_ifs
      exacts [mul_nonneg (hcoeff_bound k ω).1 (hG_nn _), le_rfl]
    simp_rw [Real.norm_of_nonneg (hnn _ _), htermL_int_eq]; exact hsumm_R.mul_right c
  rw [integral_congr_ae (hae_tsum fun k ω ↦ coeff k ω * G k ω),
    integral_congr_ae (hae_tsum coeff),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm htermL_int hsumm_L_int,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm htermR_int hsumm_R_int]
  simp_rw [htermL_int_eq, tsum_mul_right, mul_comm _ c]

private lemma integral_sum_prefix_mul_hybridCycleLength {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) (coeff : ℕ → Ω → ℝ)
    (hcoeff_meas : ∀ k, Measurable[prefixFiltration (fun j ω n ↦ T_arr_seq j n ω)
      (fun j ↦ measurable_pi_iff.mpr (hT j)) k] (coeff k))
    {C : ℝ} (hcoeff_bound : ∀ k ω, 0 ≤ coeff k ω ∧ coeff k ω ≤ C) :
    ∫ ω, ∑ k ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), coeff k ω * (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ) ∂P =
      (truncPoissonMean (rate * TH) qH / (rate : ℝ)) *
        ∫ ω, ∑ k ∈ Finset.range (replenishCycleCount
          (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
          QH ω), coeff k ω ∂P := by
  have _ := hindep_seq.isProbabilityMeasure
  let pathG : (ℕ → ℝ≥0) → ℝ := fun w ↦ (hybridCycleLength (fun n x ↦ x n) qH TH w : ℝ)
  have hG_meas : Measurable pathG :=
    (measurable_hybridCycleLength (fun n ↦ measurable_pi_apply n) qH TH).coe_nnreal_real
  have hG_apply : ∀ j ω, pathG (fun n ↦ T_arr_seq j n ω) =
      (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ) := fun j ω ↦ by
    dsimp only [pathG]; rw [hybridCycleLength_comp]
  simpa only [hG_apply] using integral_sum_prefix_mul_cycle hT
    hindep_inner hindep_seq hr hTH hqH hlaw QH hG_meas (fun _ ↦ NNReal.coe_nonneg _)
    (fun j ↦ Integrable.of_bound
      (hG_meas.comp (measurable_pi_iff.mpr (hT j))).aestronglyMeasurable (TH : ℝ)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr (by
          rw [hybridCycleLength_comp, hybridCycleLength_def]; exact min_le_right _ _)))
    (fun j ↦ by simp only [hG_apply]
                exact integral_hybridCycleLength (hT j) (hindep_inner j) hr (hlaw j) qH TH)
    coeff hcoeff_meas hcoeff_bound

/-- Expected total replenishment cycle length:
`𝔼[∑_{j=1}^{K_H} L_j^C] = 𝔼[L_{HP}^R] = M_{G_H}(Q_H) 𝔼[Y_{q_H}] / λ`. -/
theorem integral_sum_hybridCycleLength_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ) ∂P =
      expectedReplenishCycleLength_HP rate ⟨qH, TH, QH⟩ := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hmain := integral_sum_prefix_mul_hybridCycleLength hT hindep_inner hindep_seq hr hTH hqH
    hlaw QH (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ @measurable_const _ _ _ _ _) (C := 1)
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hmain
  rw [hmain, integral_replenishCycleCount_eq hN_meas hN_indep hr hTH hqH hN_law QH,
    expectedReplenishCycleLength_HP_def, mul_comm, mul_div_assoc']

/-- Expected cumulative inventory holding per replenishment cycle:
`𝔼[inventoryHoldingIntegral] = H(Q_H, q_H, T_H)`. -/
theorem integral_inventoryHoldingIntegral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    ∫ ω, inventoryHoldingIntegral T_arr_seq qH TH QH ω ∂P =
      cumInventoryHP rate qH TH QH := by
  have _ := hindep_seq.isProbabilityMeasure
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  let coeff : ℕ → Ω → ℝ := fun k ω ↦ ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ)
  have hmain := integral_sum_prefix_mul_hybridCycleLength hT hindep_inner hindep_seq hr hTH hqH
    hlaw QH coeff (fun k ↦ measurable_natCast_sub_sum_wrt _ QH k _ fun j hj ↦
      measurable_demandCount_hybrid_prefix hT qH TH (Finset.mem_range.mp hj)) (C := (QH : ℝ))
    fun k ω ↦ ⟨Nat.cast_nonneg _, by dsimp only [coeff]; exact_mod_cast Nat.sub_le QH _⟩
  simp only [coeff, N_seq, ← inventoryHoldingIntegral_def] at hmain
  rw [hmain, ← integral_const_mul]
  exact (cumInventoryHP_eq_integral hN_meas hN_indep hr hTH hqH hN_law QH).symm

/-- Expected cumulative linear customer waiting time per replenishment cycle:
`𝔼[∑_{j=1}^{K_H} W_j] = M_{G_H}(Q_H) 𝔼[Y_{q_H} (Y_{q_H} - 1)] / (2 λ)`. -/
theorem integral_sum_hybridLinearDelay_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), hybridLinearDelay (T_arr_seq j) qH TH ω ∂P =
      truncRenewalFunc (rate * TH) qH QH *
        (truncPoissonSecondFalling (rate * TH) qH / (2 * (rate : ℝ))) := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hG_nn : ∀ w, 0 ≤ pathHybridLinearDelay qH TH w := fun w ↦ by
    dsimp only [pathHybridLinearDelay]
    by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival (fun m x ↦ x m) n w) atTop atTop
    · refine Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_range, demandCount_def] at hk
      rw [firstHittingTime_def]
      exact sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr ((TauCeti.Probability.le_renewalCountNat_iff hω).mp hk))
    · simp [demandCount_def, TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _ hω]
  have hmain := integral_sum_prefix_mul_cycle hT hindep_inner hindep_seq hr hTH hqH hlaw QH
    (measurable_pathHybridLinearDelay qH TH) hG_nn
    (fun j ↦ by simp_rw [pathHybridLinearDelay_apply]
                exact integrable_hybridLinearDelay (hT j) (hindep_inner j) (hlaw j) qH TH)
    (fun j ↦ by simp_rw [pathHybridLinearDelay_apply]
                exact integral_hybridLinearDelay (hT j) (hindep_inner j) hr (hlaw j) qH TH)
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ @measurable_const _ _ _ _ _) (C := 1)
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  simp only [one_mul, pathHybridLinearDelay_apply, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hmain
  rw [hmain, integral_replenishCycleCount_eq hN_meas hN_indep hr hTH hqH hN_law QH, mul_comm]

end MultiCycleBridges

/-! ### Replenishment-Cycle Cost and Renewal-Reward Theorem (`eq:average cost rate`) -/

section RenewalRewardCostRate

/-- Total length `L^R = ∑_{j=1}^{K_H} L_j^C` of one replenishment cycle. -/
noncomputable def replenishCycleLength {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ j ∈ Finset.range (replenishCycleCount
      (fun k ω' ↦ demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) qH TH ω') ω')
      QH ω),
    hybridCycleLength (T_arr_seq j) qH TH ω

theorem replenishCycleLength_def {Ω : Type*} (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0)
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) :
    replenishCycleLength T_arr_seq qH TH QH ω =
      ∑ j ∈ Finset.range (replenishCycleCount
          (fun k ω' ↦
            demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) qH TH ω') ω')
          QH ω),
        hybridCycleLength (T_arr_seq j) qH TH ω := by
  rfl

/-- Total warehouse operating cost `TCost_{HP}` incurred during one replenishment cycle: fixed
and unit inbound replenishment cost, inventory holding cost, fixed and unit outbound dispatch
cost, and linear customer waiting cost. -/
noncomputable def replenishCycleTotalCost {Ω : Type*} (c : WarehouseCostParams)
    (p : HybridPolicyParams) (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0) (ω : Ω) : ℝ :=
  c.fixedReplenish +
    c.unitReplenish * ∑ j ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦
          demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
        p.QH ω),
      (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω : ℝ) +
    c.holdingRate * inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH ω +
    c.fixedDispatch * (replenishCycleCount
        (fun k ω' ↦
          demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
        p.QH ω : ℝ) +
    c.unitDispatch * ∑ j ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦
          demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
        p.QH ω),
      (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω : ℝ) +
    c.linearWaitPenalty * ∑ j ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦
          demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
        p.QH ω),
      hybridLinearDelay (T_arr_seq j) p.qH p.TH ω

theorem replenishCycleTotalCost_def {Ω : Type*} (c : WarehouseCostParams)
    (p : HybridPolicyParams) (T_arr_seq : ℕ → ℕ → Ω → ℝ≥0) (ω : Ω) :
    replenishCycleTotalCost c p T_arr_seq ω =
      c.fixedReplenish +
        c.unitReplenish * ∑ j ∈ Finset.range (replenishCycleCount
            (fun k ω' ↦
              demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
            p.QH ω),
          (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω : ℝ) +
        c.holdingRate * inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH ω +
        c.fixedDispatch * (replenishCycleCount
            (fun k ω' ↦
              demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
            p.QH ω : ℝ) +
        c.unitDispatch * ∑ j ∈ Finset.range (replenishCycleCount
            (fun k ω' ↦
              demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
            p.QH ω),
          (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω : ℝ) +
        c.linearWaitPenalty * ∑ j ∈ Finset.range (replenishCycleCount
            (fun k ω' ↦
              demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) p.qH p.TH ω') ω')
            p.QH ω),
          hybridLinearDelay (T_arr_seq j) p.qH p.TH ω := by
  rfl

/-- Measurability of the replenishment cycle count `K_H` for any measurable demand sequence. -/
theorem measurable_replenishCycleCount {Ω : Type*} [MeasurableSpace Ω] {N_seq : ℕ → Ω → ℕ}
    (hN : ∀ j, Measurable (N_seq j)) (QH : ℕ) :
    Measurable (replenishCycleCount N_seq QH) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hsum_meas : ∀ k : ℕ, Measurable (fun ω ↦ ∑ j ∈ Finset.range k, N_seq j ω) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ hN j
  cases m with
  | zero =>
    have hset : (replenishCycleCount N_seq QH) ⁻¹' {0} =
        ⋂ k : ℕ, {ω | ∑ j ∈ Finset.range k, N_seq j ω ≤ QH} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, replenishCycleCount_def,
        Set.mem_iInter, Set.mem_ofPred_eq]
      rw [Nat.sInf_eq_zero]
      constructor
      · rintro (h0 | hempty)
        · exact absurd h0.1 (by omega)
        · intro k
          cases k with
          | zero => simp
          | succ k' =>
            by_contra hgt
            push Not at hgt
            have hmem : k' + 1 ∈ {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω} :=
              ⟨by omega, hgt⟩
            rw [hempty] at hmem
            exact hmem
      · intro hall
        right
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun _ ↦ hall k
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ (hsum_meas k) measurableSet_Iic
  | succ m' =>
    have hset : (replenishCycleCount N_seq QH) ⁻¹' {m' + 1} =
        {ω | ∑ j ∈ Finset.range m', N_seq j ω ≤ QH} ∩
          {ω | QH < ∑ j ∈ Finset.range (m' + 1), N_seq j ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, replenishCycleCount_def,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}
      constructor
      · intro hs
        change sInf S = m' + 1 at hs
        have hne : S.Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          rw [hem, Nat.sInf_empty] at hs
          omega
        obtain ⟨_, hgt⟩ := Nat.sInf_mem (s := S) hne
        have hm'_not : m' ∉ S := fun hm' ↦ absurd (Nat.sInf_le hm') (by omega)
        have hm'_le : ∑ j ∈ Finset.range m', N_seq j ω ≤ QH := by
          cases m' with
          | zero => simp
          | succ m'' =>
            by_contra hgt'
            push Not at hgt'
            exact hm'_not ⟨by omega, hgt'⟩
        exact ⟨hm'_le, hs ▸ hgt⟩
      · rintro ⟨hle, hgt⟩
        refine le_antisymm (Nat.sInf_le ⟨by omega, hgt⟩) (le_csInf ⟨m' + 1, ⟨by omega, hgt⟩⟩ ?_)
        intro k hk
        by_contra hlt
        push Not at hlt
        have hmono : ∑ j ∈ Finset.range k, N_seq j ω ≤ ∑ j ∈ Finset.range m', N_seq j ω :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hgt_k : QH < ∑ j ∈ Finset.range k, N_seq j ω := hk.2
        omega
    rw [hset]
    exact ((hsum_meas m') measurableSet_Iic).inter ((hsum_meas (m' + 1)) measurableSet_Ioi)

/-- Measurability of the replenishment cycle length `replenishCycleLength`. -/
theorem measurable_replenishCycleLength {Ω : Type*} [MeasurableSpace Ω]
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) :
    Measurable (replenishCycleLength T_arr_seq qH TH QH) := by
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω
  have hK : Measurable (replenishCycleCount N_seq QH) :=
    measurable_replenishCycleCount (fun j ↦ measurable_demandCount_hybridCycleLength (hT j) qH TH)
      QH
  have hsum : Measurable fun ω n ↦ ∑ j ∈ Finset.range n, hybridCycleLength (T_arr_seq j) qH TH ω :=
    measurable_pi_iff.mpr fun n ↦
      Finset.measurable_fun_sum _ fun j _ ↦ measurable_hybridCycleLength (hT j) qH TH
  exact hsum.eval_index hK

/-- Measurability of the pathwise inventory holding integral `inventoryHoldingIntegral`. -/
theorem measurable_inventoryHoldingIntegral {Ω : Type*} [MeasurableSpace Ω]
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n))
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) :
    Measurable (inventoryHoldingIntegral T_arr_seq qH TH QH) := by
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω
  have hN : ∀ j, Measurable (N_seq j) :=
    fun j ↦ measurable_demandCount_hybridCycleLength (hT j) qH TH
  have hK : Measurable (replenishCycleCount N_seq QH) := measurable_replenishCycleCount hN QH
  have hterm : ∀ k : ℕ, Measurable fun ω ↦
      ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ) *
        (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ) := fun k ↦
    (measurable_from_nat.comp (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ hN j))).mul
      (measurable_hybridCycleLength (hT k) qH TH).coe_nnreal_real
  have hsum : Measurable fun ω n ↦ ∑ k ∈ Finset.range n,
      ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ) *
        (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ) :=
    measurable_pi_iff.mpr fun n ↦ Finset.measurable_fun_sum _ fun k _ ↦ hterm k
  exact hsum.eval_index hK

/-- Measurability of the replenishment-cycle total cost `replenishCycleTotalCost`. -/
theorem measurable_replenishCycleTotalCost {Ω : Type*} [MeasurableSpace Ω]
    (c : WarehouseCostParams) (p : HybridPolicyParams)
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (hT : ∀ j n, Measurable (T_arr_seq j n)) :
    Measurable (replenishCycleTotalCost c p T_arr_seq) := by
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω
  have hN : ∀ j, Measurable (N_seq j) :=
    fun j ↦ measurable_demandCount_hybridCycleLength (hT j) p.qH p.TH
  have hK : Measurable (replenishCycleCount N_seq p.QH) := measurable_replenishCycleCount hN p.QH
  have hsumN : Measurable fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
      (N_seq j ω : ℝ) :=
    (measurable_pi_iff.mpr fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦
      measurable_from_nat.comp (hN j)).eval_index hK
  have hsumW : Measurable fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
      hybridLinearDelay (T_arr_seq j) p.qH p.TH ω :=
    (measurable_pi_iff.mpr fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦
      measurable_hybridLinearDelay (hT j) p.qH p.TH).eval_index hK
  have hH : Measurable (inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH) :=
    measurable_inventoryHoldingIntegral hT p.qH p.TH p.QH
  rw [show replenishCycleTotalCost c p T_arr_seq = fun ω ↦
      c.fixedReplenish +
        c.unitReplenish * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          (N_seq j ω : ℝ) +
        c.holdingRate * inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH ω +
        c.fixedDispatch * (replenishCycleCount N_seq p.QH ω : ℝ) +
        c.unitDispatch * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          (N_seq j ω : ℝ) +
        c.linearWaitPenalty * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          hybridLinearDelay (T_arr_seq j) p.qH p.TH ω from
    funext fun ω ↦ replenishCycleTotalCost_def c p T_arr_seq ω]
  exact (((((measurable_const.add (measurable_const.mul hsumN)).add
    (measurable_const.mul hH)).add (measurable_const.mul (measurable_from_nat.comp hK))).add
    (measurable_const.mul hsumN)).add (measurable_const.mul hsumW))

section ExpectationsAndIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Integrability of the replenishment cycle count `K_H` for i.i.d. truncated-Poisson loads. -/
theorem integrable_replenishCycleCount [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ}
    (hN : ∀ j, Measurable (N_seq j)) (hindep : iIndepFun N_seq P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    Integrable (fun ω ↦ (replenishCycleCount N_seq QH ω : ℝ)) P := by
  let K := replenishCycleCount N_seq QH
  have hK_meas : Measurable K := measurable_replenishCycleCount hN QH
  refine ⟨(measurable_from_nat.comp hK_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ {ω' | k + 1 ≤ K ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    measurable_const.indicator (hK_meas measurableSet_Ici)
  have heq : ∀ ω, ‖(replenishCycleCount N_seq QH ω : ℝ)‖ₑ = ∑' k : ℕ, g k ω := fun ω ↦ by
    change ‖(K ω : ℝ)‖ₑ = ∑' k : ℕ, g k ω
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      tsum_eq_sum (s := Finset.range (K ω))]
    · calc (K ω : ℝ≥0∞) = ∑ _ ∈ Finset.range (K ω), (1 : ℝ≥0∞) := by simp
        _ = ∑ k ∈ Finset.range (K ω), g k ω := Finset.sum_congr rfl fun k hk ↦ by
            have hk' : ω ∈ {ω' | k + 1 ≤ K ω'} := Set.mem_ofPred.mpr (Finset.mem_range.mp hk)
            exact (Set.indicator_of_mem hk' (fun _ ↦ (1 : ℝ≥0∞))).symm
    · intro k hk
      have hnot : ω ∉ {ω' | k + 1 ≤ K ω'} := by
        simp only [Set.mem_ofPred_eq]
        rw [Finset.mem_range] at hk
        omega
      exact Set.indicator_of_notMem hnot _
  simp_rw [heq]
  rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  have hterm : ∀ k : ℕ, ∫⁻ ω, g k ω ∂P =
      ENNReal.ofReal (truncPoissonConvCDF (rate * TH) qH k QH) := fun k ↦ by
    have hprob := probReal_le_replenishCycleCount hN hindep hr hTH hqH hlaw QH
      (k := k + 1) (Nat.succ_pos k)
    rw [Nat.add_sub_cancel] at hprob
    dsimp only [g]
    rw [lintegral_indicator (show MeasurableSet {ω' | k + 1 ≤ K ω'} from
        hK_meas measurableSet_Ici), setLIntegral_one,
      ← ENNReal.ofReal_toReal (measure_ne_top P {ω | k + 1 ≤ K ω}), ← measureReal_def, hprob]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ truncPoissonConvCDF_nonneg _ _ k QH)
    (summable_truncPoissonConvCDF (mul_pos hr hTH) hqH QH)]
  exact ENNReal.ofReal_lt_top

/-- Expected total replenishment demand directly from independent exponential inter-arrival
sequences: `𝔼[∑_{j=1}^{K_H} N_j] = M_{G_H}(Q_H) 𝔼[Y_{q_H}]`. -/
theorem integral_replenishDemand_of_arr_eq {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω),
      (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℝ) ∂P =
      truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  exact integral_replenishDemand_eq hN_meas hN_indep hr hTH hqH hN_law QH

/-- Expected replenishment cycle count directly from independent exponential inter-arrival
sequences: `𝔼[K_H] = M_{G_H}(Q_H)`. -/
theorem integral_replenishCycleCount_of_arr_eq {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    ∫ ω, (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω : ℝ) ∂P =
      truncRenewalFunc (rate * TH) qH QH := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  exact integral_replenishCycleCount_eq hN_meas hN_indep hr hTH hqH hN_law QH

/-- Integrability of the replenishment cycle length `L_R = ∑_{j=1}^{K_H} L_j^C`. -/
theorem integrable_replenishCycleLength {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    Integrable (fun ω ↦ (replenishCycleLength T_arr_seq qH TH QH ω : ℝ)) P := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hK_int := integrable_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law QH
  refine (hK_int.const_mul (TH : ℝ)).mono'
    (measurable_replenishCycleLength hT qH TH QH).coe_nnreal_real.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), replenishCycleLength_def, NNReal.coe_sum]
  calc ∑ j ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦ demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) qH TH ω') ω')
        QH ω), (hybridCycleLength (T_arr_seq j) qH TH ω : ℝ)
      ≤ ∑ _ ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦ demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) qH TH ω') ω')
        QH ω), (TH : ℝ) := Finset.sum_le_sum fun j _ ↦
        NNReal.coe_le_coe.mpr (by rw [hybridCycleLength_def]; exact min_le_right _ _)
    _ = (TH : ℝ) * (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω : ℝ) := by simp [mul_comm]

/-- Integrability of the pathwise cumulative inventory holding integral
`inventoryHoldingIntegral`. -/
theorem integrable_inventoryHoldingIntegral {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    Integrable (inventoryHoldingIntegral T_arr_seq qH TH QH) P := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hK_int := integrable_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law QH
  refine (hK_int.const_mul ((QH : ℝ) * (TH : ℝ))).mono'
    (measurable_inventoryHoldingIntegral hT qH TH QH).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ inventoryHoldingIntegral T_arr_seq qH TH QH ω := by
    rw [inventoryHoldingIntegral_def]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  rw [Real.norm_of_nonneg hnn, inventoryHoldingIntegral_def]
  calc ∑ k ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω),
        ((QH - ∑ j ∈ Finset.range k,
            demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω : ℕ) : ℝ) *
          (hybridCycleLength (T_arr_seq k) qH TH ω : ℝ)
      ≤ ∑ _ ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), (QH : ℝ) * (TH : ℝ) := Finset.sum_le_sum fun k _ ↦ mul_le_mul
        (by exact_mod_cast Nat.sub_le QH _)
        (NNReal.coe_le_coe.mpr (by rw [hybridCycleLength_def]; exact min_le_right _ _))
        (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    _ = (QH : ℝ) * (TH : ℝ) * (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω : ℝ) := by simp [mul_comm]

/-- Integrability of the cumulative linear customer delay `∑_{j=1}^{K_H} W_j` across one
replenishment cycle. -/
theorem integrable_sum_hybridLinearDelay {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), hybridLinearDelay (T_arr_seq j) qH TH ω) P := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hK_int := integrable_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law QH
  have hK_meas : Measurable (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω') QH) :=
    measurable_replenishCycleCount hN_meas QH
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
      QH ω), hybridLinearDelay (T_arr_seq j) qH TH ω) :=
    (measurable_pi_iff.mpr fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦
      measurable_hybridLinearDelay (hT j) qH TH).eval_index hK_meas
  have hW_ae : ∀ᵐ ω ∂P, ∀ j : ℕ,
      0 ≤ hybridLinearDelay (T_arr_seq j) qH TH ω ∧
        hybridLinearDelay (T_arr_seq j) qH TH ω ≤ (qH : ℝ) * (TH : ℝ) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
        (hindep_inner j) (hlaw j),
      ae_demandCount_hybridCycleLength_eq (hindep_inner j) (hlaw j) qH TH] with ω hω hN
    let L := hybridCycleLength (T_arr_seq j) qH TH ω
    have hnn := (cumLinearDelay_le_mul (T_arr_seq j) (le_rfl (a := L)) ω).1
    rw [← hybridLinearDelay_def] at hnn
    refine ⟨hnn, ?_⟩
    rw [hybridLinearDelay_def, cumLinearDelay_eq_sum_arrival (T_arr_seq j) (NNReal.coe_nonneg _) ω,
      Real.toNNReal_coe]
    calc ∑ k ∈ Finset.range (demandCount (T_arr_seq j) L ω),
          ((L : ℝ) - (firstHittingTime (T_arr_seq j) (k + 1) ω : ℝ))
        ≤ ∑ _ ∈ Finset.range (demandCount (T_arr_seq j) L ω), (TH : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by
            have hL : (L : ℝ) ≤ TH := NNReal.coe_le_coe.mpr (by
              dsimp only [L]; rw [hybridCycleLength_def]; exact min_le_right _ _)
            linarith [NNReal.coe_nonneg (firstHittingTime (T_arr_seq j) (k + 1) ω)]
      _ = (demandCount (T_arr_seq j) L ω : ℝ) * (TH : ℝ) := by simp
      _ ≤ (qH : ℝ) * (TH : ℝ) := by gcongr; rw [hN]; exact_mod_cast Nat.min_le_right _ _
  refine (hK_int.const_mul ((qH : ℝ) * (TH : ℝ))).mono' hsum_meas.aestronglyMeasurable ?_
  filter_upwards [hW_ae] with ω hW
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hW j).1)]
  calc ∑ j ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), hybridLinearDelay (T_arr_seq j) qH TH ω
      ≤ ∑ _ ∈ Finset.range (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω), (qH : ℝ) * (TH : ℝ) := Finset.sum_le_sum fun j _ ↦ (hW j).2
    _ = (qH : ℝ) * (TH : ℝ) * (replenishCycleCount
        (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω') ω')
        QH ω : ℝ) := by simp [mul_comm]

/-- Integrability of the total replenishment-cycle cost `replenishCycleTotalCost`. -/
theorem integrable_replenishCycleTotalCost (c : WarehouseCostParams) (p : HybridPolicyParams)
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    (hr : 0 < c.rate) (hTH : 0 < p.TH) (hqH : 1 ≤ p.qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (c.rate : ℝ)) P) :
    Integrable (replenishCycleTotalCost c p T_arr_seq) P := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ :=
    replenish_seq_props hT hindep_inner hindep_seq hlaw p.qH p.TH
  have hK_int := integrable_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law p.QH
  have hD_int := integrable_replenishDemand_sum hN_meas hN_indep hr hTH hqH hN_law p.QH
  have hH_int := integrable_inventoryHoldingIntegral hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH
  have hW_int := integrable_sum_hybridLinearDelay hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH
  let N_seq : ℕ → Ω → ℕ := fun j ω ↦
    demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω) ω
  rw [show replenishCycleTotalCost c p T_arr_seq = fun ω ↦
      c.fixedReplenish +
        c.unitReplenish * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          (N_seq j ω : ℝ) +
        c.holdingRate * inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH ω +
        c.fixedDispatch * (replenishCycleCount N_seq p.QH ω : ℝ) +
        c.unitDispatch * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          (N_seq j ω : ℝ) +
        c.linearWaitPenalty * ∑ j ∈ Finset.range (replenishCycleCount N_seq p.QH ω),
          hybridLinearDelay (T_arr_seq j) p.qH p.TH ω from
    funext fun ω ↦ replenishCycleTotalCost_def c p T_arr_seq ω]
  exact (((((integrable_const _).add (hD_int.const_mul _)).add (hH_int.const_mul _)).add
    (hK_int.const_mul _)).add (hD_int.const_mul _)).add (hW_int.const_mul _)

/-- Pointwise nonnegativity of `replenishCycleTotalCost` when all 6 linear-policy cost parameters
are nonnegative. -/
theorem replenishCycleTotalCost_nonneg {Ω' : Type*} (c : WarehouseCostParams)
    (p : HybridPolicyParams) (T_arr_seq : ℕ → ℕ → Ω' → ℝ≥0)
    (hAR : 0 ≤ c.fixedReplenish) (hcR : 0 ≤ c.unitReplenish) (hh : 0 ≤ c.holdingRate)
    (hAD : 0 ≤ c.fixedDispatch) (hcD : 0 ≤ c.unitDispatch) (hω : 0 ≤ c.linearWaitPenalty)
    (x : Ω') :
    0 ≤ replenishCycleTotalCost c p T_arr_seq x := by
  rw [replenishCycleTotalCost_def]
  have hD_nn : 0 ≤ ∑ j ∈ Finset.range (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω') ω')
      p.QH x),
      (demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH x) x : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hH_nn : 0 ≤ inventoryHoldingIntegral T_arr_seq p.qH p.TH p.QH x := by
    rw [inventoryHoldingIntegral_def]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  have hW_nn : 0 ≤ ∑ j ∈ Finset.range (replenishCycleCount
      (fun j ω' ↦ demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) p.qH p.TH ω') ω')
      p.QH x), hybridLinearDelay (T_arr_seq j) p.qH p.TH x :=
    Finset.sum_nonneg fun j _ ↦ by
      rw [hybridLinearDelay_def]
      exact (cumLinearDelay_le_mul (T_arr_seq j) le_rfl x).1
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hAR (mul_nonneg hcR hD_nn))
    (mul_nonneg hh hH_nn)) (mul_nonneg hAD (Nat.cast_nonneg _))) (mul_nonneg hcD hD_nn))
    (mul_nonneg hω hW_nn)

/-- Expected total cost per replenishment cycle equals the sum of the four expected cost
components: `𝔼[TCost_{HP}] = 𝔼[RCost_{HP}] + 𝔼[HCost_{HP}] + 𝔼[DCost_{HP}] + 𝔼[WCost_{HP}]`. -/
theorem integral_replenishCycleTotalCost_eq (c : WarehouseCostParams) (p : HybridPolicyParams)
    {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    (hr : 0 < c.rate) (hTH : 0 < p.TH) (hqH : 1 ≤ p.qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (c.rate : ℝ)) P) :
    ∫ ω, replenishCycleTotalCost c p T_arr_seq ω ∂P =
      expectedReplenishCost_HP c p + expectedHoldingCost_HP c p +
        expectedDispatchCost_HP c p + expectedLinearWaitCost_HP c p := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ :=
    replenish_seq_props hT hindep_inner hindep_seq hlaw p.qH p.TH
  have hK_int := integrable_replenishCycleCount hN_meas hN_indep hr hTH hqH hN_law p.QH
  have hD_int := integrable_replenishDemand_sum hN_meas hN_indep hr hTH hqH hN_law p.QH
  have hH_int := integrable_inventoryHoldingIntegral hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH
  have hW_int := integrable_sum_hybridLinearDelay hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH
  simp_rw [replenishCycleTotalCost_def]
  have h_add : ∀ {f g : Ω → ℝ}, Integrable f P → Integrable g P →
      Integrable (fun ω ↦ f ω + g ω) P := fun hf hg ↦ hf.add hg
  rw [integral_add (h_add (h_add (h_add (h_add (integrable_const _) (hD_int.const_mul _))
        (hH_int.const_mul _)) (hK_int.const_mul _)) (hD_int.const_mul _)) (hW_int.const_mul _),
      integral_add (h_add (h_add (h_add (integrable_const _) (hD_int.const_mul _))
        (hH_int.const_mul _)) (hK_int.const_mul _)) (hD_int.const_mul _),
      integral_add (h_add (h_add (integrable_const _) (hD_int.const_mul _))
        (hH_int.const_mul _)) (hK_int.const_mul _),
      integral_add (h_add (integrable_const _) (hD_int.const_mul _)) (hH_int.const_mul _),
      integral_add (integrable_const _) (hD_int.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_replenishDemand_of_arr_eq hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH,
      integral_inventoryHoldingIntegral_eq hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH,
      integral_replenishCycleCount_of_arr_eq hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH,
      integral_sum_hybridLinearDelay_eq hT hindep_inner hindep_seq hr hTH hqH hlaw p.QH,
      expectedReplenishCost_HP_def, expectedHoldingCost_HP_def,
      expectedDispatchCost_HP_def, expectedLinearWaitCost_HP_def]
  ring

end ExpectationsAndIntegrability

section RenewalRewardTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Almost surely the replenishment cycle length `L^R` is strictly positive, so
`P {ω | L^R ω = 0} < 1`. -/
theorem prob_replenishCycleLength_eq_zero_lt_one {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ j n, Measurable (T_arr_seq j n)) (hindep_inner : ∀ j, iIndepFun (T_arr_seq j) P)
    (hindep_seq : iIndepFun (fun j ω n ↦ T_arr_seq j n ω) P)
    {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH)
    (hlaw : ∀ j n, HasLaw (fun ω ↦ (T_arr_seq j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (QH : ℕ) :
    P {ω | replenishCycleLength T_arr_seq qH TH QH ω = 0} < 1 := by
  have _ := hindep_seq.isProbabilityMeasure
  obtain ⟨hN_meas, hN_indep, hN_law⟩ := replenish_seq_props hT hindep_inner hindep_seq hlaw qH TH
  have hae_pos : ∀ᵐ ω ∂P, 0 < replenishCycleLength T_arr_seq qH TH QH ω := by
    filter_upwards [ae_exists_partialSum_gt hN_meas hN_indep hr hTH hqH hN_law QH,
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw 0 0)] with ω hω hT0
    obtain ⟨hK1, _⟩ := Nat.sInf_mem
      (s := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k,
        demandCount (T_arr_seq j) (hybridCycleLength (T_arr_seq j) qH TH ω) ω}) hω
    have hL0_pos : 0 < hybridCycleLength (T_arr_seq 0) qH TH ω := by
      rw [hybridCycleLength_def, firstHittingTime_def, TauCeti.Probability.arrival_def]
      refine lt_min ?_ hTH
      exact lt_of_lt_of_le (NNReal.coe_pos.mp hT0)
        (Finset.single_le_sum (f := fun i ↦ T_arr_seq 0 i ω) (fun _ _ ↦ zero_le)
          (Finset.mem_range.mpr hqH))
    have hmem : 0 ∈ Finset.range (replenishCycleCount
        (fun k ω' ↦ demandCount (T_arr_seq k) (hybridCycleLength (T_arr_seq k) qH TH ω') ω')
        QH ω) := Finset.mem_range.mpr hK1
    rw [replenishCycleLength_def]
    exact lt_of_lt_of_le hL0_pos
      (Finset.single_le_sum (f := fun j ↦ hybridCycleLength (T_arr_seq j) qH TH ω)
        (fun _ _ ↦ zero_le) hmem)
  refine (measure_mono_null (show {ω | replenishCycleLength T_arr_seq qH TH QH ω = 0} ⊆
      {ω | ¬ 0 < replenishCycleLength T_arr_seq qH TH QH ω} from fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; simp [hω]) (ae_iff.mp hae_pos)).trans_lt zero_lt_one

/-- All replenishment-cycle arrival streams `(fun ω j n ↦ T_cycle r j n ω)` have the same joint
distribution across cycles `r : ℕ`. -/
theorem identDistrib_cycle_stream {T_cycle : ℕ → ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ r j n, Measurable (T_cycle r j n))
    (hindep_inner : ∀ r j, iIndepFun (T_cycle r j) P)
    (hindep_within : ∀ r, iIndepFun (fun j ω n ↦ T_cycle r j n ω) P)
    {rate : ℝ≥0}
    (hlaw : ∀ r j n, HasLaw (fun ω ↦ (T_cycle r j n ω : ℝ)) (expMeasure (rate : ℝ)) P)
    (r : ℕ) :
    IdentDistrib (fun ω j n ↦ T_cycle r j n ω) (fun ω j n ↦ T_cycle 0 j n ω) P P := by
  have _ := (hindep_within 0).isProbabilityMeasure
  let stream : ℕ → Ω → (ℕ → ℕ → ℝ≥0) := fun k ω j n ↦ T_cycle k j n ω
  have hstream : ∀ k, Measurable (stream k) := fun k ↦
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr (hT k j)
  have hmap_single : ∀ k j n, P.map (T_cycle k j n) = (expMeasure (rate : ℝ)).map Real.toNNReal :=
    fun k j n ↦ by
    have hcomp : T_cycle k j n = Real.toNNReal ∘ fun ω ↦ (T_cycle k j n ω : ℝ) :=
      funext fun _ ↦ Real.toNNReal_coe.symm
    rw [hcomp, ← Measure.map_map measurable_real_toNNReal (hT k j n).coe_nnreal_real,
      (hlaw k j n).map_eq]
  have hmap_inner : ∀ k j, P.map (fun ω n ↦ T_cycle k j n ω) =
      Measure.infinitePi (fun _ ↦ (expMeasure (rate : ℝ)).map Real.toNNReal) := fun k j ↦ by
    rw [(hindep_inner k j).map_fun_eq_infinitePi_map (hT k j)]
    simp_rw [hmap_single k j]
  have hmap_stream : ∀ k, P.map (stream k) =
      Measure.infinitePi (fun _ ↦
        Measure.infinitePi (fun _ ↦ (expMeasure (rate : ℝ)).map Real.toNNReal)) := fun k ↦ by
    rw [(hindep_within k).map_fun_eq_infinitePi_map
      (fun j ↦ measurable_pi_iff.mpr (hT k j))]
    simp_rw [hmap_inner k]
  exact ⟨(hstream r).aemeasurable, (hstream 0).aemeasurable, (hmap_stream r).trans
    (hmap_stream 0).symm⟩

omit [MeasurableSpace Ω] in
private lemma arrival_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (j n : ℕ) (ω : Ω) :
    TauCeti.Probability.arrival (fun m (x : ℕ → ℕ → ℝ≥0) ↦ x j m) n
        (fun j' m ↦ T_arr_seq j' m ω) =
      TauCeti.Probability.arrival (T_arr_seq j) n ω := by
  simp only [TauCeti.Probability.arrival_def]

omit [MeasurableSpace Ω] in
private lemma renewalCountNat_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (j : ℕ) (t : ℝ≥0) (ω : Ω) :
    TauCeti.Probability.renewalCountNat (fun m (x : ℕ → ℕ → ℝ≥0) ↦ x j m) t
        (fun j' m ↦ T_arr_seq j' m ω) =
      TauCeti.Probability.renewalCountNat (T_arr_seq j) t ω := by
  rw [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCountNat_def,
    TauCeti.Probability.renewalCount_def, TauCeti.Probability.renewalCount_def,
    show (fun n ↦ TauCeti.Probability.arrival (fun m (x : ℕ → ℕ → ℝ≥0) ↦ x j m) n
        (fun j' m ↦ T_arr_seq j' m ω)) =
      fun n ↦ TauCeti.Probability.arrival (T_arr_seq j) n ω from
    funext fun n ↦ arrival_comp_stream j n ω]
  simp_rw [arrival_comp_stream]

omit [MeasurableSpace Ω] in
private lemma hybridCycleLength_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (j qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridCycleLength (fun n (x : ℕ → ℕ → ℝ≥0) ↦ x j n) qH TH (fun j' n ↦ T_arr_seq j' n ω) =
      hybridCycleLength (T_arr_seq j) qH TH ω := by
  simp only [hybridCycleLength_def, firstHittingTime_def, arrival_comp_stream]

omit [MeasurableSpace Ω] in
private lemma demandCount_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (j : ℕ) (t : ℝ≥0) (ω : Ω) :
    demandCount (fun n (x : ℕ → ℕ → ℝ≥0) ↦ x j n) t (fun j' n ↦ T_arr_seq j' n ω) =
      demandCount (T_arr_seq j) t ω := by
  simp only [demandCount_def, renewalCountNat_comp_stream]

omit [MeasurableSpace Ω] in
private lemma hybridLinearDelay_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (j qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridLinearDelay (fun n (x : ℕ → ℕ → ℝ≥0) ↦ x j n) qH TH (fun j' n ↦ T_arr_seq j' n ω) =
      hybridLinearDelay (T_arr_seq j) qH TH ω := by
  simp only [hybridLinearDelay_def, hybridCycleLength_comp_stream, cumLinearDelay_def,
    demandCount_def, renewalCountNat_comp_stream]

omit [MeasurableSpace Ω] in
private lemma replenishCycleLength_comp_stream {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0}
    (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) (ω : Ω) :
    replenishCycleLength (fun j n (x : ℕ → ℕ → ℝ≥0) ↦ x j n) qH TH QH
        (fun j n ↦ T_arr_seq j n ω) =
      replenishCycleLength T_arr_seq qH TH QH ω := by
  simp only [replenishCycleLength_def, replenishCycleCount_def,
    demandCount_comp_stream, hybridCycleLength_comp_stream]

omit [MeasurableSpace Ω] in
private lemma replenishCycleTotalCost_comp_stream (c : WarehouseCostParams)
    (p : HybridPolicyParams) {T_arr_seq : ℕ → ℕ → Ω → ℝ≥0} (ω : Ω) :
    replenishCycleTotalCost c p (fun j n (x : ℕ → ℕ → ℝ≥0) ↦ x j n)
        (fun j n ↦ T_arr_seq j n ω) =
      replenishCycleTotalCost c p T_arr_seq ω := by
  simp only [replenishCycleTotalCost_def, replenishCycleCount_def, inventoryHoldingIntegral_def,
    demandCount_comp_stream, hybridCycleLength_comp_stream, hybridLinearDelay_comp_stream]

/-- Renewal reward theorem for the hybrid policy: for any measurable cumulative cost process `C t ω`
sandwiched almost surely between the completed and inclusive renewal-reward processes of the i.i.d.
replenishment-cycle lengths `L_R` and total cycle costs `R_cost`, the long-run expected average cost
rate `(∫ ω, C t ω ∂P) / t` converges to `exactAC_HP c p` as `t → ∞`. -/
theorem tendsto_integral_hybridTotalCost_div (c : WarehouseCostParams) (p : HybridPolicyParams)
    {T_cycle : ℕ → ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ r j n, Measurable (T_cycle r j n))
    (hindep_inner : ∀ r j, iIndepFun (T_cycle r j) P)
    (hindep_within : ∀ r, iIndepFun (fun j ω n ↦ T_cycle r j n ω) P)
    (hindep_cycles : iIndepFun (fun r ω j n ↦ T_cycle r j n ω) P)
    (hr : 0 < c.rate) (hTH : 0 < p.TH) (hqH : 1 ≤ p.qH)
    (hlaw : ∀ r j n, HasLaw (fun ω ↦ (T_cycle r j n ω : ℝ)) (expMeasure (c.rate : ℝ)) P)
    (hAR : 0 ≤ c.fixedReplenish) (hcR : 0 ≤ c.unitReplenish) (hh : 0 ≤ c.holdingRate)
    (hAD : 0 ≤ c.fixedDispatch) (hcD : 0 ≤ c.unitDispatch) (hω : 0 ≤ c.linearWaitPenalty)
    {C : ℝ≥0 → Ω → ℝ} (hCm : ∀ t, AEStronglyMeasurable (C t) P)
    (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      TauCeti.Probability.completedRenewalReward
          (fun r ↦ replenishCycleLength (T_cycle r) p.qH p.TH p.QH)
          (fun r ↦ replenishCycleTotalCost c p (T_cycle r)) t ω ≤ C t ω ∧
        C t ω ≤
          TauCeti.Probability.inclusiveRenewalReward
            (fun r ↦ replenishCycleLength (T_cycle r) p.qH p.TH p.QH)
            (fun r ↦ replenishCycleTotalCost c p (T_cycle r)) t ω) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, C t ω ∂P) / (t : ℝ)) atTop (𝓝 (exactAC_HP c p)) := by
  let L_R : ℕ → Ω → ℝ≥0 := fun r ω ↦ replenishCycleLength (T_cycle r) p.qH p.TH p.QH ω
  let R_cost : ℕ → Ω → ℝ := fun r ω ↦ replenishCycleTotalCost c p (T_cycle r) ω
  let stream : ℕ → Ω → (ℕ → ℕ → ℝ≥0) := fun r ω j n ↦ T_cycle r j n ω
  let pathL : (ℕ → ℕ → ℝ≥0) → ℝ≥0 :=
    replenishCycleLength (fun j n (x : ℕ → ℕ → ℝ≥0) ↦ x j n) p.qH p.TH p.QH
  let pathR : (ℕ → ℕ → ℝ≥0) → ℝ :=
    replenishCycleTotalCost c p (fun j n (x : ℕ → ℕ → ℝ≥0) ↦ x j n)
  have hcoord : ∀ j n, Measurable (fun x : ℕ → ℕ → ℝ≥0 ↦ x j n) := fun j n ↦
    (measurable_pi_apply n).comp (measurable_pi_apply j)
  have hpathL_meas : Measurable pathL := measurable_replenishCycleLength hcoord p.qH p.TH p.QH
  have hpathR_meas : Measurable pathR := measurable_replenishCycleTotalCost c p hcoord
  have hid_stream : ∀ r, IdentDistrib (stream r) (stream 0) P P := fun r ↦
    identDistrib_cycle_stream hT hindep_inner hindep_within hlaw r
  have hL_eq : ∀ r, L_R r = pathL ∘ stream r := fun r ↦ funext fun ω ↦
    (replenishCycleLength_comp_stream p.qH p.TH p.QH ω).symm
  have hR_eq : ∀ r, R_cost r = pathR ∘ stream r := fun r ↦ funext fun ω ↦
    (replenishCycleTotalCost_comp_stream c p ω).symm
  have hindep_pair : iIndepFun (fun r ω ↦ (L_R r ω, R_cost r ω)) P := by
    have hcomp := hindep_cycles.comp (fun _ w ↦ (pathL w, pathR w))
      (fun _ ↦ hpathL_meas.prodMk hpathR_meas)
    rwa [show (fun r ↦ (fun w ↦ (pathL w, pathR w)) ∘ stream r) =
        fun r ω ↦ (L_R r ω, R_cost r ω) from funext fun r ↦ funext fun ω ↦ by
      simp only [Function.comp_apply, hL_eq r, hR_eq r]] at hcomp
  have hrate_eq : (∫ ω, R_cost 0 ω ∂P) / (∫ ω, (L_R 0 ω : ℝ) ∂P) = exactAC_HP c p := by
    have hnum := integral_replenishCycleTotalCost_eq c p (hT 0) (hindep_inner 0) (hindep_within 0)
      hr hTH hqH (hlaw 0)
    have hden : ∫ ω, (L_R 0 ω : ℝ) ∂P = expectedReplenishCycleLength_HP c.rate p := by
      simpa only [L_R, replenishCycleLength_def, NNReal.coe_sum] using
        integral_sum_hybridCycleLength_eq (hT 0) (hindep_inner 0) (hindep_within 0)
          hr hTH hqH (hlaw 0) p.QH
    rw [hnum, hden, ← exactAC_HP_def]
  rw [← hrate_eq]
  exact TauCeti.Probability.tendsto_integral_sandwiched_renewalReward_div
    (fun r ↦ measurable_replenishCycleLength (hT r) p.qH p.TH p.QH)
    (fun r ↦ measurable_replenishCycleTotalCost c p (hT r))
    hindep_pair
    (fun r ↦ by
      change IdentDistrib (L_R r) (L_R 0) P P
      rw [hL_eq r, hL_eq 0]
      exact (hid_stream r).comp hpathL_meas)
    (fun r ↦ by
      change IdentDistrib (R_cost r) (R_cost 0) P P
      rw [hR_eq r, hR_eq 0]
      exact (hid_stream r).comp hpathR_meas)
    (prob_replenishCycleLength_eq_zero_lt_one (hT 0) (hindep_inner 0) (hindep_within 0)
      hr hTH hqH (hlaw 0) p.QH)
    (integrable_replenishCycleLength (hT 0) (hindep_inner 0) (hindep_within 0)
      hr hTH hqH (hlaw 0) p.QH)
    (integrable_replenishCycleTotalCost c p (hT 0) (hindep_inner 0) (hindep_within 0)
      hr hTH hqH (hlaw 0))
    (fun r ω ↦ replenishCycleTotalCost_nonneg c p (T_cycle r) hAR hcR hh hAD hcD hω ω)
    hCm hC

/-- Direct corollary of `tendsto_integral_hybridTotalCost_div` for the completed cumulative
cost process `completedRenewalReward L_R R_cost`. -/
theorem tendsto_integral_completedRenewalReward_hybridCost_div (c : WarehouseCostParams)
    (p : HybridPolicyParams) {T_cycle : ℕ → ℕ → ℕ → Ω → ℝ≥0}
    (hT : ∀ r j n, Measurable (T_cycle r j n))
    (hindep_inner : ∀ r j, iIndepFun (T_cycle r j) P)
    (hindep_within : ∀ r, iIndepFun (fun j ω n ↦ T_cycle r j n ω) P)
    (hindep_cycles : iIndepFun (fun r ω j n ↦ T_cycle r j n ω) P)
    (hr : 0 < c.rate) (hTH : 0 < p.TH) (hqH : 1 ≤ p.qH)
    (hlaw : ∀ r j n, HasLaw (fun ω ↦ (T_cycle r j n ω : ℝ)) (expMeasure (c.rate : ℝ)) P)
    (hAR : 0 ≤ c.fixedReplenish) (hcR : 0 ≤ c.unitReplenish) (hh : 0 ≤ c.holdingRate)
    (hAD : 0 ≤ c.fixedDispatch) (hcD : 0 ≤ c.unitDispatch) (hω : 0 ≤ c.linearWaitPenalty) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, TauCeti.Probability.completedRenewalReward
          (fun r ↦ replenishCycleLength (T_cycle r) p.qH p.TH p.QH)
          (fun r ↦ replenishCycleTotalCost c p (T_cycle r)) t ω ∂P) / (t : ℝ))
      atTop (𝓝 (exactAC_HP c p)) :=
  tendsto_integral_hybridTotalCost_div c p hT hindep_inner hindep_within hindep_cycles
    hr hTH hqH hlaw hAR hcR hh hAD hcD hω
    (fun t ↦ (TauCeti.Probability.measurable_completedRenewalReward
      (fun r ↦ measurable_replenishCycleLength (hT r) p.qH p.TH p.QH)
      (fun r ↦ measurable_replenishCycleTotalCost c p (hT r)) t).aestronglyMeasurable)
    (Eventually.of_forall fun ω t ↦ ⟨le_rfl,
      TauCeti.Probability.completedRenewalReward_le_inclusiveRenewalReward
        (fun r ↦ replenishCycleTotalCost_nonneg c p (T_cycle r) hAR hcR hh hAD hcD hω ω) t⟩)

end RenewalRewardTheorem

end RenewalRewardCostRate

end

end Papers.arxiv_2012_02392
