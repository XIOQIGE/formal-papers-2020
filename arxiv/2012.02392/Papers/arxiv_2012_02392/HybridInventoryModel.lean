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

public import Papers.arxiv_2012_02392.ReplenishmentCycle
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Hybrid Inventory Model, Renewal Equation, and Cost Equations (`arXiv:2012.02392`)

Formalizes the hybrid policy cycle lengths, inbound replenishment and outbound dispatch costs,
cumulative inventory renewal equation and pathwise expectation identity (Eqs. 5, 10–19, 21, 28),
Section 4.1 summaries for `QP` and `TP` (Eqs. 29–33, Tables 1–2), and squared-delay average cost
functions of Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `expectedConsolidationCycleLength_HP`, `expectedReplenishCycleLength_HP`,
  `expectedReplenishCost_HP`: Eqs. (5), (10), and (11).
* `cumInventoryHP`, `cumInventoryHP_renewal_eq`, `cumInventoryHP_eq_integral`: cumulative inventory
  holding `H(Q_H, q_H, T_H)` (Eq. 12), unnumbered renewal equation (`main.tex:402`), and pathwise
  expectation.
* `expectedHoldingCost_HP`, `exactAIR_HP`, `exactAIR_HP_eq`,
  `natCast_add_one_le_truncRenewalFunc_mul_mean`, `truncRenewalFunc_mul_mean_le_add`,
  `approxAIR_HP_eq_of_renewal_approx`: Eqs. (13)–(18) and renewal overshoot bounds.
* `expectedDispatchCost_HP`, `expectedLinearWaitCost_HP`, `exactAC_HP`, `exactAC_HP_eq`,
  `hybridAverageCostRate`, `exactAC_HP_sub_approxAC_HP`: Eqs. (19), (21), and (28).
* `exactAIR_TP`, `exactAC_TP`, `timeAverageCostRate`, `exactAC_TP_sub_approxAC_TP`,
  `cumInventoryQP`, `AC_QP_eq_totalCost_div_cycleLength`, `approxQuadAC_HP`, `quadAC_QP`,
  `approxQuadAC_TP`: Section 4.1 summaries (Eqs. 29–33, Tables 1–2) and squared-delay cost rates.

## Source correspondence

* Eqs. (5), (10)–(14) (`eq:consolidation cycle`, `eq:expected replenish cycle length`,
  `eq:replenishment cost`, `eq:holding`, `eq:inventory cost`, `AIR_HP`, `main.tex:308–431`) and
  unnumbered renewal equation (`main.tex:402`).
* Eqs. (15)–(18) (`appox of EK`–`apprAIR_HP`, `main.tex:452–473`), Eq. (19) (`eq:dispatch cost`,
  `main.tex:482`), Eq. (21) (`eq:waiting cost`, `main.tex:522`), Eq. (28) (`eq:objectiveofHP`,
  `main.tex:581`).
* Section 4.1 Eqs. (29)–(33) (`Length_TP`–`AODAIR_QP`, `main.tex:608–636`), Tables 1–2 (`t1`, `t2`),
  and Remark 15 (`main.tex:557, 836`).

## Formalization Notes

* Section 3.2.3 (`main.tex:438–444`) writes `𝔼[K_H] 𝔼[Y_{q_H}] - 𝔼[Y_{q_H}] ≤ Q_H` and
  `𝔼[K_H] ≤ Q_H / 𝔼[Y_{q_H}] + 1`, which fail whenever `𝔼[Y_{q_H}] < 1`
  (`overshoot_lower_bound_contradicts_paper_upper`, `overshoot_paper_upper_false_witness`);
  `truncRenewalFunc_mul_mean_le_add` proves `M_{G_H}(Q_H) 𝔼[Y_{q_H}] ≤ Q_H + q_H`.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

@[expose] public section

/-! ### Hybrid Policy Cycle Lengths, Costs, Renewal Equation & `AIR_HP` / `AC_HP` (Eqs. 5, 10–28) -/

/-- Expected consolidation cycle length `𝔼[L_{HP}^C] = 𝔼[Y_{q_H}] / λ`. -/
noncomputable def expectedConsolidationCycleLength_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  truncPoissonMean (rate * p.TH) p.qH / (rate : ℝ)

theorem expectedConsolidationCycleLength_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    expectedConsolidationCycleLength_HP rate p =
      truncPoissonMean (rate * p.TH) p.qH / (rate : ℝ) :=
  rfl

/-- Expected replenishment cycle length `𝔼[L_{HP}^R] = M_{G_H}(Q_H) 𝔼[Y_{q_H}] / λ`. -/
noncomputable def expectedReplenishCycleLength_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  truncRenewalFunc (rate * p.TH) p.qH p.QH * truncPoissonMean (rate * p.TH) p.qH / (rate : ℝ)

theorem expectedReplenishCycleLength_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    expectedReplenishCycleLength_HP rate p =
      truncRenewalFunc (rate * p.TH) p.qH p.QH * truncPoissonMean (rate * p.TH) p.qH / (rate : ℝ) :=
  rfl

/-- Strict positivity of the expected replenishment cycle length `𝔼[L_{HP}^R]` when `0 < rate`,
`1 ≤ q_H`, and `0 < T_H`. -/
theorem expectedReplenishCycleLength_HP_pos {rate : ℝ≥0} (hr : 0 < rate)
    {p : HybridPolicyParams} (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    0 < expectedReplenishCycleLength_HP rate p := by
  rw [expectedReplenishCycleLength_HP_def]
  have hM := truncRenewalFunc_pos (mul_pos hr hTH) hqH p.QH
  have hY := truncPoissonMean_pos (mul_pos hr hTH) hqH
  have hr' : (0 : ℝ) < rate := hr
  positivity

/-- Expected inbound replenishment cost per replenishment cycle `𝔼[RCost_{HP}]`. -/
noncomputable def expectedReplenishCost_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  c.fixedReplenish +
    c.unitReplenish * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
      truncPoissonMean (c.rate * p.TH) p.qH

theorem expectedReplenishCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    expectedReplenishCost_HP c p =
      c.fixedReplenish +
        c.unitReplenish * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
          truncPoissonMean (c.rate * p.TH) p.qH :=
  rfl

/-- Expected cumulative inventory `H(Q_H, q_H, T_H)` carried per replenishment cycle. -/
noncomputable def cumInventoryHP (rate : ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) : ℝ :=
  (truncPoissonMean (rate * TH) qH / (rate : ℝ)) *
    ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) * truncRenewalMass (rate * TH) qH i

theorem cumInventoryHP_def (rate : ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (QH : ℕ) :
    cumInventoryHP rate qH TH QH =
      (truncPoissonMean (rate * TH) qH / (rate : ℝ)) *
        ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) * truncRenewalMass (rate * TH) qH i :=
  rfl

private lemma truncRenewalMass_eq_delta_add_conv {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q)
    (m : ℕ) :
    truncRenewalMass μ q m =
      (if m = 0 then 1 else 0) +
        ∑ i ∈ Finset.range (m + 1), truncRenewalMass μ q (m - i) * truncPoissonPMF μ q i := by
  rw [truncRenewalMass_def, (summable_truncPoissonConvPMF hμ hq m).tsum_eq_zero_add,
    truncPoissonConvPMF_zero]
  congr 1
  simp_rw [truncPoissonConvPMF_succ]
  rw [Summable.tsum_finsetSum]
  · rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.sub_sub_self him, tsum_mul_right, truncRenewalMass_def]
  · intro j _
    exact (summable_truncPoissonConvPMF hμ hq j).mul_right _

/-- Renewal equation for expected cumulative inventory:
`H(Q_H, q_H, T_H) = (𝔼[Y_{q_H}] / λ) Q_H + ∑_{i=0}^{Q_H} H(Q_H - i, q_H, T_H) g_H(i)`. -/
theorem cumInventoryHP_renewal_eq {rate : ℝ≥0} (hr : 0 < rate) {qH : ℕ} (hqH : 1 ≤ qH)
    {TH : ℝ≥0} (hTH : 0 < TH) (QH : ℕ) :
    cumInventoryHP rate qH TH QH =
      (truncPoissonMean (rate * TH) qH / (rate : ℝ)) * (QH : ℝ) +
        ∑ i ∈ Finset.range (QH + 1),
          cumInventoryHP rate qH TH (QH - i) * truncPoissonPMF (rate * TH) qH i := by
  have hμ : 0 < rate * TH := mul_pos hr hTH
  simp_rw [cumInventoryHP_def]
  have hsplit : ∑ m ∈ Finset.range (QH + 1),
      ((QH - m : ℕ) : ℝ) * truncRenewalMass (rate * TH) qH m =
      (QH : ℝ) + ∑ i ∈ Finset.range (QH + 1),
        (∑ r ∈ Finset.range (QH - i + 1),
          ((QH - i - r : ℕ) : ℝ) * truncRenewalMass (rate * TH) qH r) *
          truncPoissonPMF (rate * TH) qH i := by
    conv_lhs =>
      arg 2
      ext m
      rw [truncRenewalMass_eq_delta_add_conv hμ hqH m, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ']
      simp
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        have hfst : p1.2 = p2.2 := congrArg Sigma.fst heq
        have hsnd : p1.1 - p1.2 = p2.1 - p2.2 := by
          have := congrArg Sigma.snd heq
          simpa [hfst] using this
        rcases p1 with ⟨a1, b1⟩
        rcases p2 with ⟨a2, b2⟩
        dsimp only at hfst hsnd hp1 hp2
        subst hfst
        have ha : a1 = a2 := by omega
        subst ha
        rfl
      · intro b hb
        simp only [Finset.mem_sigma, Finset.mem_range] at hb
        refine ⟨⟨b.1 + b.2, b.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · rcases b with ⟨b1, b2⟩
          simp
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hsub : QH - p.1 = QH - p.2 - (p.1 - p.2) := by omega
        rw [hsub]
        ring
  rw [hsplit, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pathwise expectation identity for `cumInventoryHP`: `H(Q_H, q_H, T_H)` equals
`𝔼[(𝔼[Y_{q_H}]/λ) ∑_{k=0}^{K_H - 1} (Q_H - ∑_{j=0}^{k-1} N_j)]`. -/
theorem cumInventoryHP_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N_seq : ℕ → Ω → ℕ} (hN : ∀ j, Measurable (N_seq j))
    (hindep : iIndepFun N_seq P) {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH) {qH : ℕ}
    (hqH : 1 ≤ qH)
    (hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure (rate * TH)).map (fun x ↦ min x qH)) P)
    (QH : ℕ) :
    cumInventoryHP rate qH TH QH =
      ∫ ω, (truncPoissonMean (rate * TH) qH / (rate : ℝ)) *
        ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω),
          ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ) ∂P := by
  have hμ : 0 < rate * TH := mul_pos hr hTH
  rw [cumInventoryHP_def, integral_const_mul]
  congr 1
  let ind : ℕ → ℕ → Ω → ℝ := fun i k ω ↦
    {ω' | ∑ j ∈ Finset.range k, N_seq j ω' = i}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hmeas_ind : ∀ i k, Measurable (ind i k) := fun i k ↦
    measurable_const.indicator
      ((Finset.measurable_sum _ fun j _ ↦ hN j) (measurableSet_singleton i))
  have hae : (fun ω ↦ ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω),
      ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) * ∑' k : ℕ, ind i k ω := by
    filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω
    have hcoe := replenishStoppingTime_eq_coe_of_exists N_seq QH hω
    have hlt_iff : ∀ k : ℕ, k < replenishCycleCount N_seq QH ω ↔
        ∑ j ∈ Finset.range k, N_seq j ω ≤ QH := by
      intro k
      have h := lt_replenishStoppingTime_iff N_seq QH ω k
      rw [hcoe, WithTop.coe_lt_coe] at h
      exact h
    have htsum_eq : ∀ i ∈ Finset.range (QH + 1),
        ∑' k : ℕ, ind i k ω = ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω), ind i k ω := by
      intro i hi
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, hlt_iff] at hk
      have hi_le : i ≤ QH := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : ω ∉ {ω' | ∑ j ∈ Finset.range k, N_seq j ω' = i} := by
        simp only [mem_ofPred_eq]
        omega
      exact Set.indicator_of_notMem hne _
    calc ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω),
          ((QH - ∑ j ∈ Finset.range k, N_seq j ω : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω),
            ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) * ind i k ω := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          set s := ∑ j ∈ Finset.range k, N_seq j ω
          have hle : s ≤ QH := (hlt_iff k).mp (Finset.mem_range.mp hk)
          rw [Finset.sum_eq_single s]
          · simp [ind, s]
          · intro i _ hne
            have hnot : ω ∉ {ω' | ∑ j ∈ Finset.range k, N_seq j ω' = i} := by
              simp only [mem_ofPred_eq]
              exact fun heq ↦ hne heq.symm
            simp [ind, Set.indicator_of_notMem hnot]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      _ = ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) *
            ∑ k ∈ Finset.range (replenishCycleCount N_seq QH ω), ind i k ω := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (QH + 1), ((QH - i : ℕ) : ℝ) * ∑' k : ℕ, ind i k ω := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [htsum_eq i hi]
  have hind_nn : ∀ i k ω, 0 ≤ ind i k ω := fun i k ω ↦ by
    dsimp only [ind, Set.indicator]
    split_ifs <;> norm_num
  have hint_ind : ∀ i k, Integrable (ind i k) P := fun i k ↦
    Integrable.of_bound (hmeas_ind i k).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp only [ind, Set.indicator]
      split_ifs <;> norm_num)
  have hint_eq : ∀ i k, ∫ ω, ind i k ω ∂P = truncPoissonConvPMF (rate * TH) qH k i := by
    intro i k
    dsimp only [ind]
    rw [integral_indicator (show MeasurableSet {ω' | ∑ j ∈ Finset.range k, N_seq j ω' = i} from
        (Finset.measurable_sum _ fun j _ ↦ hN j) (measurableSet_singleton i)),
      setIntegral_const, smul_eq_mul, mul_one,
      measureReal_partialSum_eq_convPMF hN hindep hlaw k i]
  have hint_norm_eq : ∀ i k, ∫ ω, ‖ind i k ω‖ ∂P = truncPoissonConvPMF (rate * TH) qH k i := by
    intro i k
    have hnorm : (fun ω ↦ ‖ind i k ω‖) = ind i k := by
      ext ω
      rw [Real.norm_of_nonneg (hind_nn i k ω)]
    rw [hnorm, hint_eq i k]
  have hint_tsum : ∀ i, Integrable (fun ω ↦ ∑' k : ℕ, ind i k ω) P := by
    intro i
    have hmeas_tsum : Measurable (fun ω ↦ ∑' k : ℕ, ind i k ω) :=
      Measurable.tsum fun k ↦ hmeas_ind i k
    refine ⟨hmeas_tsum.aestronglyMeasurable, ?_⟩
    change (∫⁻ ω, ‖∑' k : ℕ, ind i k ω‖ₑ ∂P) < ⊤
    have hle : ∀ ω, ‖∑' k : ℕ, ind i k ω‖ₑ ≤ ∑' k : ℕ, ‖ind i k ω‖ₑ := fun ω ↦ by
      rw [Real.eNorm_of_nonneg (tsum_nonneg fun k ↦ hind_nn i k ω)]
      by_cases hs : Summable (fun k : ℕ ↦ ind i k ω)
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hind_nn i k ω) hs]
        exact le_of_eq (tsum_congr fun k ↦ (Real.eNorm_of_nonneg (hind_nn i k ω)).symm)
      · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
        exact zero_le
    have hsum_lt : ∫⁻ ω, ∑' k : ℕ, ‖ind i k ω‖ₑ ∂P < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hmeas_ind i k).eNorm.aemeasurable]
      have heq_P : ∀ k, ∫⁻ ω, ‖ind i k ω‖ₑ ∂P =
          ENNReal.ofReal (truncPoissonConvPMF (rate * TH) qH k i) := by
        intro k
        have hcongr : (fun ω ↦ ‖ind i k ω‖ₑ) = fun ω ↦ ENNReal.ofReal (ind i k ω) := by
          ext ω
          exact Real.eNorm_of_nonneg (hind_nn i k ω)
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint_ind i k)
          (Eventually.of_forall (hind_nn i k)), hint_eq i k]
      simp_rw [heq_P, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ truncPoissonConvPMF_nonneg _ _ k i) (summable_truncPoissonConvPMF hμ hqH i)]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (lintegral_mono hle) hsum_lt
  rw [integral_congr_ae hae,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ (hint_tsum i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (hint_ind i)
      ((summable_truncPoissonConvPMF hμ hqH i).congr fun k ↦ (hint_norm_eq i k).symm),
    truncRenewalMass_def]
  exact tsum_congr fun k ↦ (hint_eq i k).symm

/-- Expected inventory holding cost per replenishment cycle `𝔼[HCost_{HP}]`. -/
noncomputable def expectedHoldingCost_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  c.holdingRate * cumInventoryHP c.rate p.qH p.TH p.QH

theorem expectedHoldingCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    expectedHoldingCost_HP c p = c.holdingRate * cumInventoryHP c.rate p.qH p.TH p.QH :=
  rfl

/-- Exact Average Inventory Rate `AIR_{HP}` under a hybrid policy. -/
noncomputable def exactAIR_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  cumInventoryHP rate p.qH p.TH p.QH / expectedReplenishCycleLength_HP rate p

theorem exactAIR_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    exactAIR_HP rate p =
      cumInventoryHP rate p.qH p.TH p.QH / expectedReplenishCycleLength_HP rate p :=
  rfl

/-- Exact Average Inventory Rate `AIR_{HP} = (∑_{i=0}^{Q_H} (Q_H - i) m_{g_H}(i)) / M_{G_H}(Q_H)`
for `0 < rate`, `1 ≤ q_H`, and `0 < T_H`. -/
theorem exactAIR_HP_eq {rate : ℝ≥0} (hr : 0 < rate) {p : HybridPolicyParams}
    (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    exactAIR_HP rate p =
      (∑ i ∈ Finset.range (p.QH + 1),
        ((p.QH - i : ℕ) : ℝ) * truncRenewalMass (rate * p.TH) p.qH i) /
        truncRenewalFunc (rate * p.TH) p.qH p.QH := by
  rw [exactAIR_HP_def, cumInventoryHP_def, expectedReplenishCycleLength_HP_def]
  have hY : truncPoissonMean (rate * p.TH) p.qH ≠ 0 :=
    (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne'
  have hr' : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  field_simp

/-- Lower bound `Q_H + 1 ≤ M_{G_H}(Q_H) 𝔼[Y_{q_H}]` for `0 < rate`, `0 < T_H`, and `1 ≤ q_H`. -/
theorem natCast_add_one_le_truncRenewalFunc_mul_mean {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH)
    {qH : ℕ} (hqH : 1 ≤ qH) (QH : ℕ) :
    ((QH + 1 : ℕ) : ℝ) ≤
      truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH := by
  let μ := rate * TH
  let P := Measure.infinitePi fun _ : ℕ ↦ (poissonMeasure μ).map (fun x ↦ min x qH)
  let N_seq : ℕ → (ℕ → ℕ) → ℕ := fun j ω ↦ ω j
  have hN : ∀ j, Measurable (N_seq j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun N_seq P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure μ).map (fun x ↦ min x qH)) P := fun j ↦
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (poissonMeasure μ).map (fun x ↦ min x qH)) j).hasLaw
  have hwald := integral_replenishDemand_eq hN hindep hr hTH hqH hlaw QH
  have hae_gt : ∀ᵐ ω ∂P, ((QH + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ) := by
    filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH] with ω hω
    obtain ⟨_, hgt⟩ :=
      Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}) hω
    exact_mod_cast Nat.succ_le_of_lt hgt
  have hint_sum := integrable_replenishDemand_sum hN hindep hr hTH hqH hlaw QH
  calc ((QH + 1 : ℕ) : ℝ) = ∫ _ : ℕ → ℕ, ((QH + 1 : ℕ) : ℝ) ∂P := by simp
    _ ≤ ∫ ω, ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ) ∂P :=
        integral_mono_ae (integrable_const _) hint_sum hae_gt
    _ = truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH := hwald

/-- Sharp overshoot upper bound `M_{G_H}(Q_H) 𝔼[Y_{q_H}] ≤ Q_H + q_H` for `0 < rate`, `0 < T_H`,
and `1 ≤ q_H`. -/
theorem truncRenewalFunc_mul_mean_le_add {rate TH : ℝ≥0} (hr : 0 < rate) (hTH : 0 < TH)
    {qH : ℕ} (hqH : 1 ≤ qH) (QH : ℕ) :
    truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH ≤
      (QH : ℝ) + (qH : ℝ) := by
  let μ := rate * TH
  let P := Measure.infinitePi fun _ : ℕ ↦ (poissonMeasure μ).map (fun x ↦ min x qH)
  let N_seq : ℕ → (ℕ → ℕ) → ℕ := fun j ω ↦ ω j
  have hN : ∀ j, Measurable (N_seq j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun N_seq P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ j, HasLaw (N_seq j) ((poissonMeasure μ).map (fun x ↦ min x qH)) P := fun j ↦
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (poissonMeasure μ).map (fun x ↦ min x qH)) j).hasLaw
  have hwald := integral_replenishDemand_eq hN hindep hr hTH hqH hlaw QH
  have hae_le : ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ) ≤
        (QH : ℝ) + (qH : ℝ) := by
    have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, N_seq j ω ≤ qH := by
      rw [ae_all_iff]
      intro j
      rw [(hlaw j).ae_iff (p := fun y : ℕ ↦ y ≤ qH) (measurable_of_countable _),
        ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete]
      exact Eventually.of_forall fun x ↦ Nat.min_le_right x qH
    filter_upwards [ae_exists_partialSum_gt hN hindep hr hTH hqH hlaw QH,
      ae_le_replenishCycleCount_iff hN hindep hr hTH hqH hlaw QH, hall] with ω hω hiff hq
    obtain ⟨hk1, _⟩ :=
      Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ QH < ∑ j ∈ Finset.range k, N_seq j ω}) hω
    change 1 ≤ replenishCycleCount N_seq QH ω at hk1
    have hK_eq : replenishCycleCount N_seq QH ω = (replenishCycleCount N_seq QH ω - 1) + 1 :=
      (Nat.sub_add_cancel hk1).symm
    have hprev : ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω - 1), N_seq j ω ≤ QH :=
      (hiff hk1).mp le_rfl
    have hlast : N_seq (replenishCycleCount N_seq QH ω - 1) ω ≤ qH := hq _
    have htot : ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), N_seq j ω ≤ QH + qH := by
      rw [hK_eq, Finset.sum_range_succ]
      omega
    exact_mod_cast htot
  have hint_sum := integrable_replenishDemand_sum hN hindep hr hTH hqH hlaw QH
  rw [← hwald]
  calc ∫ ω, ∑ j ∈ Finset.range (replenishCycleCount N_seq QH ω), (N_seq j ω : ℝ) ∂P
      ≤ ∫ _ : ℕ → ℕ, ((QH : ℝ) + (qH : ℝ)) ∂P :=
        integral_mono_ae hint_sum (integrable_const _) hae_le
    _ = (QH : ℝ) + (qH : ℝ) := by simp

/-- Upper bound `𝔼[X_q] ≤ μ` for the truncated Poisson mean (`X_q = min(X, q)`). -/
theorem truncPoissonMean_le_coe (μ : ℝ≥0) (q : ℕ) :
    truncPoissonMean μ q ≤ (μ : ℝ) := by
  rw [truncPoissonMean_def, truncPoissonFallingMoment_def,
    ← TauCeti.Probability.integral_natCast_poissonMeasure μ]
  have hint1 : Integrable (fun x : ℕ ↦ (Nat.descFactorial (min x q) 1 : ℝ))
      (poissonMeasure μ) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (q : ℝ)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Nat.descFactorial_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.min_le_right x q
  have hint2 : Integrable (fun x : ℕ ↦ (x : ℝ)) (poissonMeasure μ) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μ zero_le_one
  refine integral_mono hint1 hint2 fun x ↦ ?_
  rw [Nat.descFactorial_one]
  exact_mod_cast Nat.min_le_left x q

/-- Failure of the naïve overshoot upper bound whenever `𝔼[Y_{q_H}] < 1`: for `0 < rate`,
`0 < T_H`, and `1 ≤ q_H`, both `Q_H < M_{G_H}(Q_H) 𝔼[Y_{q_H}] - 𝔼[Y_{q_H}]` and
`Q_H / 𝔼[Y_{q_H}] + 1 < M_{G_H}(Q_H)`. -/
theorem overshoot_lower_bound_contradicts_paper_upper {rate TH : ℝ≥0} (hr : 0 < rate)
    (hTH : 0 < TH) {qH : ℕ} (hqH : 1 ≤ qH) (QH : ℕ)
    (hmean : truncPoissonMean (rate * TH) qH < 1) :
    (QH : ℝ) <
      truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH -
        truncPoissonMean (rate * TH) qH ∧
    (QH : ℝ) / truncPoissonMean (rate * TH) qH + 1 <
      truncRenewalFunc (rate * TH) qH QH := by
  have hlb := natCast_add_one_le_truncRenewalFunc_mul_mean hr hTH hqH QH
  have hpos : 0 < truncPoissonMean (rate * TH) qH :=
    truncPoissonMean_pos (mul_pos hr hTH) hqH
  have h1 : (QH : ℝ) <
      truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH -
        truncPoissonMean (rate * TH) qH := by
    push_cast at hlb
    linarith
  refine ⟨h1, ?_⟩
  rw [div_add_one hpos.ne', div_lt_iff₀ hpos]
  linarith

/-- Explicit witness falsifying `M_{G_H}(Q_H) ≤ Q_H / 𝔼[Y_{q_H}] + 1` at `rate = 1`,
`T_H = 1/2`, `q_H = 2`, `Q_H = 1`. -/
theorem overshoot_paper_upper_false_witness :
    let rate : ℝ≥0 := 1
    let TH : ℝ≥0 := 1 / 2
    let qH : ℕ := 2
    let QH : ℕ := 1
    0 < rate ∧ 0 < TH ∧ 1 ≤ qH ∧
      (QH : ℝ) <
        truncRenewalFunc (rate * TH) qH QH * truncPoissonMean (rate * TH) qH -
          truncPoissonMean (rate * TH) qH ∧
      (QH : ℝ) / truncPoissonMean (rate * TH) qH + 1 <
        truncRenewalFunc (rate * TH) qH QH := by
  intro rate TH qH QH
  have hr : 0 < rate := by norm_num [rate]
  have hTH : 0 < TH := by norm_num [TH]
  have hqH : 1 ≤ qH := by omega
  have hmean : truncPoissonMean (rate * TH) qH < 1 := by
    refine (truncPoissonMean_le_coe (rate * TH) qH).trans_lt ?_
    norm_num [rate, TH]
  exact ⟨hr, hTH, hqH, overshoot_lower_bound_contradicts_paper_upper hr hTH hqH QH hmean⟩

/-- Algebraic simplification of `approxAIR_HP`: substituting the continuous-`K_H` renewal
approximations `(Q_H + 1) / 𝔼[Y_{q_H}]` and `Q_H + Q_H (Q_H + 1) / (2 𝔼[Y_{q_H}])` into the
inventory-rate ratio yields `approxAIR_HP` for `0 < rate`, `1 ≤ q_H`, and `0 < T_H`. -/
theorem approxAIR_HP_eq_of_renewal_approx {rate : ℝ≥0} (hr : 0 < rate) {p : HybridPolicyParams}
    (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    ((p.QH : ℝ) + (p.QH : ℝ) * ((p.QH : ℝ) + 1) /
        (2 * truncPoissonMean (rate * p.TH) p.qH)) /
      (((p.QH : ℝ) + 1) / truncPoissonMean (rate * p.TH) p.qH) =
      approxAIR_HP rate p := by
  rw [approxAIR_HP_def]
  have hY : truncPoissonMean (rate * p.TH) p.qH ≠ 0 :=
    (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne'
  have hQH1 : ((p.QH : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Expected outbound dispatch cost per replenishment cycle `𝔼[DCost_{HP}]`. -/
noncomputable def expectedDispatchCost_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  c.fixedDispatch * truncRenewalFunc (c.rate * p.TH) p.qH p.QH +
    c.unitDispatch * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
      truncPoissonMean (c.rate * p.TH) p.qH

theorem expectedDispatchCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    expectedDispatchCost_HP c p =
      c.fixedDispatch * truncRenewalFunc (c.rate * p.TH) p.qH p.QH +
        c.unitDispatch * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
          truncPoissonMean (c.rate * p.TH) p.qH :=
  rfl

/-- Expected linear customer waiting cost per replenishment cycle `𝔼[WCost_{HP}]`. -/
noncomputable def expectedLinearWaitCost_HP (c : WarehouseCostParams) (p : HybridPolicyParams) :
    ℝ :=
  c.linearWaitPenalty * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
    (truncPoissonSecondFalling (c.rate * p.TH) p.qH / (2 * (c.rate : ℝ)))

theorem expectedLinearWaitCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    expectedLinearWaitCost_HP c p =
      c.linearWaitPenalty * truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
        (truncPoissonSecondFalling (c.rate * p.TH) p.qH / (2 * (c.rate : ℝ))) :=
  rfl

/-- Exact long-run average cost rate `AC_{HP}(Q_H, q_H, T_H)` under the hybrid policy. -/
noncomputable def exactAC_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  (expectedReplenishCost_HP c p + expectedHoldingCost_HP c p +
    expectedDispatchCost_HP c p + expectedLinearWaitCost_HP c p) /
    expectedReplenishCycleLength_HP c.rate p

theorem exactAC_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    exactAC_HP c p =
      (expectedReplenishCost_HP c p + expectedHoldingCost_HP c p +
        expectedDispatchCost_HP c p + expectedLinearWaitCost_HP c p) /
        expectedReplenishCycleLength_HP c.rate p :=
  rfl

/-- Expanded renewal-reward decomposition of `exactAC_HP` for `0 < c.rate`, `1 ≤ p.qH`, and
`0 < p.TH`. -/
theorem exactAC_HP_eq {c : WarehouseCostParams} (hr : 0 < c.rate) {p : HybridPolicyParams}
    (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    exactAC_HP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish /
          (truncRenewalFunc (c.rate * p.TH) p.qH p.QH * truncPoissonMean (c.rate * p.TH) p.qH) +
        (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
        c.holdingRate * exactAIR_HP c.rate p +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p := by
  rw [exactAC_HP_def, expectedReplenishCost_HP_def, expectedHoldingCost_HP_def,
    expectedDispatchCost_HP_def, expectedLinearWaitCost_HP_def, exactAIR_HP_def, AOD_HP_def,
    expectedReplenishCycleLength_HP_def]
  have hM : truncRenewalFunc (c.rate * p.TH) p.qH p.QH ≠ 0 :=
    (truncRenewalFunc_pos (mul_pos hr hTH) hqH p.QH).ne'
  have hY : truncPoissonMean (c.rate * p.TH) p.qH ≠ 0 :=
    (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne'
  have hr' : (c.rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  field_simp
  ring

/-- Parametric long-run average cost rate under `HP` as a function of a candidate renewal-count
value `M` and average inventory rate `air`. -/
noncomputable def hybridAverageCostRate (c : WarehouseCostParams) (p : HybridPolicyParams)
    (M air : ℝ) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / (M * truncPoissonMean (c.rate * p.TH) p.qH) +
    (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
    c.holdingRate * air +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p

theorem hybridAverageCostRate_def (c : WarehouseCostParams) (p : HybridPolicyParams)
    (M air : ℝ) :
    hybridAverageCostRate c p M air =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / (M * truncPoissonMean (c.rate * p.TH) p.qH) +
        (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
        c.holdingRate * air +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p :=
  rfl

/-- Evaluating `hybridAverageCostRate` at the exact renewal function `M_{G_H}(Q_H)` and
`exactAIR_HP` recovers `exactAC_HP` for `0 < c.rate`, `1 ≤ p.qH`, and `0 < p.TH`. -/
theorem hybridAverageCostRate_exact {c : WarehouseCostParams} (hr : 0 < c.rate)
    {p : HybridPolicyParams} (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    hybridAverageCostRate c p (truncRenewalFunc (c.rate * p.TH) p.qH p.QH)
        (exactAIR_HP c.rate p) =
      exactAC_HP c p := by
  rw [hybridAverageCostRate_def, exactAC_HP_eq hr hqH hTH]

/-- Evaluating `hybridAverageCostRate` at the continuous-`K_H` renewal approximation
`(Q_H + 1) / 𝔼[Y_{q_H}]` and `approxAIR_HP` recovers `approxAC_HP` for `0 < c.rate`, `1 ≤ p.qH`,
and `0 < p.TH`. -/
theorem hybridAverageCostRate_approx {c : WarehouseCostParams} (hr : 0 < c.rate)
    {p : HybridPolicyParams} (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    hybridAverageCostRate c p (((p.QH : ℝ) + 1) / truncPoissonMean (c.rate * p.TH) p.qH)
        (approxAIR_HP c.rate p) =
      approxAC_HP c p := by
  rw [hybridAverageCostRate_def, approxAC_HP_def]
  have hY : truncPoissonMean (c.rate * p.TH) p.qH ≠ 0 :=
    (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne'
  have hQH1 : ((p.QH : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Exact algebraic difference `exactAC_HP c p - approxAC_HP c p` between the exact and
continuous-`K_H` approximate hybrid cost rates for `0 < c.rate`, `1 ≤ p.qH`, and `0 < p.TH`. -/
theorem exactAC_HP_sub_approxAC_HP {c : WarehouseCostParams} (hr : 0 < c.rate)
    {p : HybridPolicyParams} (hqH : 1 ≤ p.qH) (hTH : 0 < p.TH) :
    exactAC_HP c p - approxAC_HP c p =
      (c.rate : ℝ) * c.fixedReplenish *
          (1 / (truncRenewalFunc (c.rate * p.TH) p.qH p.QH *
              truncPoissonMean (c.rate * p.TH) p.qH) -
            1 / ((p.QH : ℝ) + 1)) +
        c.holdingRate * (exactAIR_HP c.rate p - approxAIR_HP c.rate p) := by
  rw [exactAC_HP_eq hr hqH hTH, approxAC_HP_def]
  ring

/-! ### Section 4.1 Summaries (`QP` and `TP`) and Squared-Delay Average Costs -/

/-- Exact Average Inventory Rate `AIR_{TP}` under a time-based policy. -/
noncomputable def exactAIR_TP (rate : ℝ≥0) (p : TimePolicyParams) : ℝ :=
  (∑ i ∈ Finset.range (p.QT + 1), ((p.QT - i : ℕ) : ℝ) * poissonRenewalMass (rate * p.T) i) /
    poissonRenewalFunc (rate * p.T) p.QT

theorem exactAIR_TP_def (rate : ℝ≥0) (p : TimePolicyParams) :
    exactAIR_TP rate p =
      (∑ i ∈ Finset.range (p.QT + 1), ((p.QT - i : ℕ) : ℝ) * poissonRenewalMass (rate * p.T) i) /
        poissonRenewalFunc (rate * p.T) p.QT :=
  rfl

/-- Exact long-run average cost rate `AC_{TP}` under a time-based policy. -/
noncomputable def exactAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish /
      (poissonRenewalFunc (c.rate * p.T) p.QT * ((c.rate : ℝ) * (p.T : ℝ))) +
    c.fixedDispatch / (p.T : ℝ) +
    c.holdingRate * exactAIR_TP c.rate p +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p

theorem exactAC_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    exactAC_TP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish /
          (poissonRenewalFunc (c.rate * p.T) p.QT * ((c.rate : ℝ) * (p.T : ℝ))) +
        c.fixedDispatch / (p.T : ℝ) +
        c.holdingRate * exactAIR_TP c.rate p +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p :=
  rfl

/-- Parametric long-run average cost rate under `TP` as a function of a candidate renewal-count
value `M` and average inventory rate `air`. -/
noncomputable def timeAverageCostRate (c : WarehouseCostParams) (p : TimePolicyParams)
    (M air : ℝ) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / (M * ((c.rate : ℝ) * (p.T : ℝ))) +
    c.fixedDispatch / (p.T : ℝ) +
    c.holdingRate * air +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p

theorem timeAverageCostRate_def (c : WarehouseCostParams) (p : TimePolicyParams) (M air : ℝ) :
    timeAverageCostRate c p M air =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / (M * ((c.rate : ℝ) * (p.T : ℝ))) +
        c.fixedDispatch / (p.T : ℝ) +
        c.holdingRate * air +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p :=
  rfl

/-- Evaluating `timeAverageCostRate` at the exact renewal function `M_{G_T}(Q_T)` and `exactAIR_TP`
recovers `exactAC_TP`. -/
theorem timeAverageCostRate_exact (c : WarehouseCostParams) (p : TimePolicyParams) :
    timeAverageCostRate c p (poissonRenewalFunc (c.rate * p.T) p.QT) (exactAIR_TP c.rate p) =
      exactAC_TP c p :=
  rfl

/-- Evaluating `timeAverageCostRate` at the continuous-`K_T` renewal approximation
`(Q_T + 1) / (λ T)` and `approxAIR_TP` recovers `approxAC_TP` for `0 < c.rate` and `0 < p.T`. -/
theorem timeAverageCostRate_approx {c : WarehouseCostParams} (hr : 0 < c.rate)
    {p : TimePolicyParams} (hT : 0 < p.T) :
    timeAverageCostRate c p (((p.QT : ℝ) + 1) / ((c.rate : ℝ) * (p.T : ℝ)))
        (approxAIR_TP c.rate p) =
      approxAC_TP c p := by
  rw [timeAverageCostRate_def, approxAC_TP_def]
  have hr' : (c.rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hT' : (p.T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hQT1 : ((p.QT : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Exact algebraic difference `exactAC_TP c p - approxAC_TP c p` between the exact and
continuous-`K_T` approximate time-based cost rates. -/
theorem exactAC_TP_sub_approxAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) :
    exactAC_TP c p - approxAC_TP c p =
      (c.rate : ℝ) * c.fixedReplenish *
          (1 / (poissonRenewalFunc (c.rate * p.T) p.QT * ((c.rate : ℝ) * (p.T : ℝ))) -
            1 / ((p.QT : ℝ) + 1)) +
        c.holdingRate * (exactAIR_TP c.rate p - approxAIR_TP c.rate p) := by
  rw [exactAC_TP_def, approxAC_TP_def]
  ring

/-- Expected cumulative inventory `𝔼[H_{QP}] = n (n - 1) q^2 / (2 λ)` per replenishment cycle
under `QP`. -/
noncomputable def cumInventoryQP (rate : ℝ≥0) (p : QuantityPolicyParams) : ℝ :=
  (p.n : ℝ) * ((p.n : ℝ) - 1) * (p.q : ℝ) ^ 2 / (2 * (rate : ℝ))

theorem cumInventoryQP_def (rate : ℝ≥0) (p : QuantityPolicyParams) :
    cumInventoryQP rate p = (p.n : ℝ) * ((p.n : ℝ) - 1) * (p.q : ℝ) ^ 2 / (2 * (rate : ℝ)) :=
  rfl

/-- Ratio `𝔼[H_{QP}] / 𝔼[L_{QP}^R] = AIR_{QP}` for `0 < rate`, `1 ≤ p.n`, and `1 ≤ p.q`. -/
theorem cumInventoryQP_div_cycleLength_eq_AIR_QP {rate : ℝ≥0} (hr : 0 < rate)
    {p : QuantityPolicyParams} (hn : 1 ≤ p.n) (hq : 1 ≤ p.q) :
    cumInventoryQP rate p / (((p.n : ℝ) * (p.q : ℝ)) / (rate : ℝ)) = AIR_QP p := by
  rw [cumInventoryQP_def, AIR_QP_def]
  have hr' : (rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hn' : (p.n : ℝ) ≠ 0 := by positivity
  have hq' : (p.q : ℝ) ≠ 0 := by positivity
  field_simp

/-- Renewal-reward decomposition of `AC_{QP}` over expected replenishment cycle length
`(n q) / λ` for `0 < c.rate`, `1 ≤ p.n`, and `1 ≤ p.q`. -/
theorem AC_QP_eq_totalCost_div_cycleLength {c : WarehouseCostParams} (hr : 0 < c.rate)
    {p : QuantityPolicyParams} (hn : 1 ≤ p.n) (hq : 1 ≤ p.q) :
    AC_QP c p =
      ((c.fixedReplenish + c.unitReplenish * ((p.n : ℝ) * (p.q : ℝ))) +
        c.holdingRate * cumInventoryQP c.rate p +
        ((p.n : ℝ) * c.fixedDispatch + c.unitDispatch * ((p.n : ℝ) * (p.q : ℝ))) +
        (p.n : ℝ) * c.linearWaitPenalty * ((p.q : ℝ) * ((p.q : ℝ) - 1) / (2 * (c.rate : ℝ)))) /
        (((p.n : ℝ) * (p.q : ℝ)) / (c.rate : ℝ)) := by
  rw [AC_QP_def, cumInventoryQP_def, AIR_QP_def, AOD_QP_def]
  have hr' : (c.rate : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hn' : (p.n : ℝ) ≠ 0 := by positivity
  have hq' : (p.q : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Approximate long-run average cost rate under `HP` in the squared delay penalty case
(replacing `ω λ AOD_{HP}` with `ω' λ AOSD_{HP}`). -/
noncomputable def approxQuadAC_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.QH : ℝ) + 1) +
    (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
    c.holdingRate * approxAIR_HP c.rate p +
    c.quadWaitPenalty * (c.rate : ℝ) * AOSD_HP c.rate p

theorem approxQuadAC_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    approxQuadAC_HP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.QH : ℝ) + 1) +
        (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
        c.holdingRate * approxAIR_HP c.rate p +
        c.quadWaitPenalty * (c.rate : ℝ) * AOSD_HP c.rate p :=
  rfl

/-- Exact long-run average cost rate under `QP` in the squared delay penalty case
(replacing `ω λ AOD_{QP}` with `ω' λ AOSD_{QP}`). -/
noncomputable def quadAC_QP (c : WarehouseCostParams) (p : QuantityPolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.n : ℝ) * (p.q : ℝ)) +
    (c.rate : ℝ) * c.fixedDispatch / (p.q : ℝ) +
    c.holdingRate * AIR_QP p +
    c.quadWaitPenalty * (c.rate : ℝ) * AOSD_QP c.rate p

theorem quadAC_QP_def (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    quadAC_QP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.n : ℝ) * (p.q : ℝ)) +
        (c.rate : ℝ) * c.fixedDispatch / (p.q : ℝ) +
        c.holdingRate * AIR_QP p +
        c.quadWaitPenalty * (c.rate : ℝ) * AOSD_QP c.rate p :=
  rfl

/-- Approximate long-run average cost rate under `TP` in the squared delay penalty case
(replacing `ω λ AOD_{TP}` with `ω' λ AOSD_{TP}`). -/
noncomputable def approxQuadAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.QT : ℝ) + 1) +
    c.fixedDispatch / (p.T : ℝ) +
    c.holdingRate * approxAIR_TP c.rate p +
    c.quadWaitPenalty * (c.rate : ℝ) * AOSD_TP p

theorem approxQuadAC_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    approxQuadAC_TP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.QT : ℝ) + 1) +
        c.fixedDispatch / (p.T : ℝ) +
        c.holdingRate * approxAIR_TP c.rate p +
        c.quadWaitPenalty * (c.rate : ℝ) * AOSD_TP p :=
  rfl

/-- Difference `approxQuadAC_HP c p - approxAC_HP c p` isolating the waiting-penalty terms. -/
theorem approxQuadAC_HP_sub_approxAC_HP (c : WarehouseCostParams) (p : HybridPolicyParams) :
    approxQuadAC_HP c p - approxAC_HP c p =
      (c.rate : ℝ) *
        (c.quadWaitPenalty * AOSD_HP c.rate p - c.linearWaitPenalty * AOD_HP c.rate p) := by
  rw [approxQuadAC_HP_def, approxAC_HP_def]
  ring

/-- Difference `quadAC_QP c p - AC_QP c p` isolating the waiting-penalty terms. -/
theorem quadAC_QP_sub_AC_QP (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    quadAC_QP c p - AC_QP c p =
      (c.rate : ℝ) *
        (c.quadWaitPenalty * AOSD_QP c.rate p - c.linearWaitPenalty * AOD_QP c.rate p) := by
  rw [quadAC_QP_def, AC_QP_def]
  ring

/-- Difference `approxQuadAC_TP c p - approxAC_TP c p` isolating the waiting-penalty terms. -/
theorem approxQuadAC_TP_sub_approxAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) :
    approxQuadAC_TP c p - approxAC_TP c p =
      (c.rate : ℝ) * (c.quadWaitPenalty * AOSD_TP p - c.linearWaitPenalty * AOD_TP p) := by
  rw [approxQuadAC_TP_def, approxAC_TP_def]
  ring

end

end Papers.arxiv_2012_02392
