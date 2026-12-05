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

public import Papers.arxiv_2012_02392.TruncatedPoissonUnimodality
public import Papers.arxiv_2012_02392.HybridInventoryModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Analytical Comparison of Hybrid, Quantity-Based, and Time-Based Policies (`arXiv:2012.02392`)

Formalizes the comparative theorems and remarks in Section 4.3 and Appendix A.2 of Wei,
Cetinkaya, and Cline (`arXiv:2012.02392`), together with the exact discrepancy analysis for
the literal third falling factorial identity (Eq. 43 `eq:cross3`).

## Main Declarations

* `truncPoissonVar_pos`, `thm_AOD_QP_lt_HP`, `thm_AOD_HP_lt_TP`: average order delay comparison.
* `poissonRenewalFunc_zero_eq`, `poissonRenewalFunc_zero_gt_one_lt_two`, `thm_WCost_HP_lt_TP`,
  `exists_exact_WCost_HP_lt_TP`, `thm_approxWCost_QP_lt_HP_lt_TP`,
  `thm_WCost_rate_QP_lt_HP_lt_TP`, `thm_WCost_QP_lt_HP_lt_TP_of_realCycles`,
  `exists_exact_WCost_QP_lt_HP_lt_TP_of_realCycles`: linear waiting cost ordering and exact,
  approximate, rate, and continuous-parameter compatibility results.
* `thm_AOSD_QP_lt_TP`, `thm_AOSD_HP_lt_TP`, `exists_AOSD_HP_lt_QP`, `exists_AOSD_QP_lt_HP`:
  average order squared delay comparison and non-dominance witnesses.
* `rem_variance_comparison`: dispatch-quantity variance ordering.
* `thm_approxAIR_HP_eq_TP`, `approxAIR_HP_sub_AIR_QP`, `AIR_QP_lt_approxAIR_HP`,
  `thm_HCost_comparison`, `exists_TH_truncPoissonMean_eq`, `rem_exactfixedleng_compatibility`:
  average inventory rate comparison and cycle-length compatibility.
* `thm_AC_comp`, `thm_transshipment_AC_comp`, `rem_quadAC_QP_lt_TP`, `rem_quadAC_HP_lt_TP`,
  `exists_quadAC_HP_lt_QP`, `exists_quadAC_QP_lt_HP`: long-run average cost comparisons under
  linear and squared delay penalties.
* `nonvacuity_thm_AOD`, `nonvacuity_thm_AIR_and_AC_comp`, `nonvacuity_thm_transshipment`:
  joint non-vacuity witnesses for the comparative theorems.
* `eq_cross3_sub_exact`, `eq_cross3_lt_of_ge_two`, `eq_cross3_false_of_ge_two`: exact
  refutation of the literal identity (Eq. 43 `eq:cross3`) missing the factor `q`.

## Source correspondence

* Theorem 7 (`thm:AOD`, `main.tex:749–752, 1050–1083`, Eqs. 46–47): `thm_AOD_*`, `thm_WCost_*`,
  `thm_approxWCost_QP_lt_HP_lt_TP`.
* Theorem 9 (`thm:AOSD`, `main.tex:763–768, 1086–1133`, Eqs. 48–51): `thm_AOSD_*`, `exists_AOSD_*`.
* Theorem 11 (`thm:AIR comparison`, `main.tex:782–791, 1136–1163`, Eqs. 52–54), Remark 12
  (`rem: variance`, `main.tex:793–800`), Remark 13 (`exactfixedleng`, Eq. 34 `main.tex:802–818`):
  `thm_approxAIR_HP_eq_TP`, `AIR_QP_lt_approxAIR_HP`, `thm_HCost_comparison`,
  `rem_variance_comparison`, `rem_exactfixedleng_compatibility`, `poissonRenewalFunc_zero_*`.
* Theorem 14 (`thm:AC_comp`, `main.tex:825–835, 1165–1183`) and Remark 15 (`main.tex:836–841`):
  `thm_AC_comp`, `thm_transshipment_AC_comp`, `rem_quadAC_*`, `exists_quadAC_*`.

## Formalization Notes

* Eq. (43) (`eq:cross3`, `main.tex:1013`) prints `(q^2 - 1)` instead of `q(q^2 - 1)` in the first
  term of `𝔼[X_{q+1}^{(3)}]`; `eq_cross3_sub_exact`, `eq_cross3_lt_of_ge_two`, and
  `eq_cross3_false_of_ge_two` formalize the exact discrepancy and disprove the literal formula.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

public section

/-! ### Private Poisson Helpers -/

private lemma poissonMeasure_real_singleton_eq (μ : ℝ≥0) (x : ℕ) :
    (poissonMeasure μ).real {x} = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ x / (Nat.factorial x : ℝ) := by
  rw [poissonMeasure_real_singleton]

private lemma summable_poissonMeasure_real_singleton (μ : ℝ≥0) :
    Summable (fun x : ℕ ↦ (poissonMeasure μ).real {x}) := by
  simpa only [poissonMeasure_real_singleton_eq] using (hasSum_one_poissonMeasure μ).summable

private lemma poissonMeasure_real_Iic_eq_sum (μ : ℝ≥0) (k : ℕ) :
    (poissonMeasure μ).real {x | x ≤ k} =
      ∑ x ∈ Finset.range (k + 1), (poissonMeasure μ).real {x} := by
  rw [show ({x : ℕ | x ≤ k} : Set ℕ) = Set.Iic k from rfl,
    TauCeti.Probability.poissonMeasure_real_Iic,
    TauCeti.Probability.sum_range_poissonMeasure_real_singleton]

private lemma poissonMeasure_real_Ici_eq_one_sub (μ : ℝ≥0) (k : ℕ) :
    (poissonMeasure μ).real {x | k + 1 ≤ x} =
      1 - ∑ x ∈ Finset.range (k + 1), (poissonMeasure μ).real {x} := by
  rw [show {x : ℕ | k + 1 ≤ x} = (Set.Iic k)ᶜ from by ext x; simp,
    probReal_compl_eq_one_sub .of_discrete, TauCeti.Probability.poissonMeasure_real_Iic,
    TauCeti.Probability.sum_range_poissonMeasure_real_singleton]

private lemma poissonMeasure_real_Iic_pos (μ : ℝ≥0) (k : ℕ) :
    0 < (poissonMeasure μ).real {x | x ≤ k} := by
  rw [show ({x : ℕ | x ≤ k} : Set ℕ) = Set.Iic k from rfl,
    TauCeti.Probability.poissonMeasure_real_Iic]
  exact sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _)

private lemma poissonMeasure_real_Ici_pos {μ : ℝ≥0} (hμ : 0 < μ) (k : ℕ) :
    0 < (poissonMeasure μ).real {x | k + 1 ≤ x} := by
  rw [show ({x : ℕ | k + 1 ≤ x} : Set ℕ) = {x : ℕ | k < x} from by ext x; simp,
    TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_pos (by positivity) hμ

private lemma truncPoissonMean_zero (q : ℕ) : truncPoissonMean 0 q = 0 := by
  simp [truncPoissonMean_def, truncPoissonFallingMoment_def,
    TauCeti.Probability.poissonMeasure_zero]

private lemma continuousOn_truncPoissonMean_Ici (q : ℕ) (hq : 1 ≤ q) :
    ContinuousOn (fun x : ℝ ↦ truncPoissonMean x.toNNReal q) (Set.Ici (0 : ℝ)) := by
  let g : ℝ → ℝ := fun x ↦
    (q : ℝ) * (1 - Real.exp (-x) * ∑ k ∈ Finset.range (q + 1), x ^ k / (Nat.factorial k : ℝ)) +
      x * (Real.exp (-x) * ∑ k ∈ Finset.range q, x ^ k / (Nat.factorial k : ℝ))
  refine (by fun_prop : Continuous g).continuousOn.congr fun x hx ↦ ?_
  rw [truncPoissonMean_eq x.toNNReal hq, poissonMeasure_real_Ici_eq_one_sub,
    poissonMeasure_real_Iic_eq_sum, show q - 1 + 1 = q by omega]
  simp only [poissonMeasure_real_singleton_eq, Real.coe_toNNReal _ hx, mul_div_assoc,
    ← Finset.mul_sum]; rfl

private lemma strictMonoOn_truncPoissonThirdFalling {q : ℕ} (hq : 3 ≤ q) :
    StrictMonoOn (fun x : ℝ ↦ truncPoissonThirdFalling x.toNNReal q) (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_)
  · have hd := lem_key_hasDerivAt hμ (q := q) (k := 3) hq
    simp only [← truncPoissonThirdFalling_def] at hd; exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hμ
    have hd := lem_key_hasDerivAt hμ (q := q) (k := 3) hq
    simp only [← truncPoissonThirdFalling_def] at hd; rw [hd.deriv]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ))
      (poissonMeasure_real_Iic_pos μ.toNNReal (q - 3))

private lemma mul_rate_of_div_eq {a b : ℝ} {rate : ℝ≥0} (hr : 0 < rate)
    (h : a / (rate : ℝ) = b / (rate : ℝ)) : a = b :=
  (div_left_inj₀ (NNReal.coe_pos.mpr hr).ne').mp h

private lemma eq_mul_rate_of_div_eq {a : ℝ} {rate T : ℝ≥0} (hr : 0 < rate)
    (h : a / (rate : ℝ) = (T : ℝ)) : a = (rate : ℝ) * (T : ℝ) := by
  rw [div_eq_iff (NNReal.coe_pos.mpr hr).ne'] at h; linarith

/-! ### Average Order Delay and Linear Waiting Cost Comparison (`thm:AOD`) -/

/-- Expected linear customer waiting cost per replenishment cycle under `QP`. -/
noncomputable def expectedLinearWaitCost_QP (c : WarehouseCostParams)
    (p : QuantityPolicyParams) : ℝ :=
  (p.n : ℝ) * c.linearWaitPenalty * ((p.q : ℝ) * ((p.q : ℝ) - 1) / (2 * (c.rate : ℝ)))

theorem expectedLinearWaitCost_QP_def (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    expectedLinearWaitCost_QP c p = (p.n : ℝ) * c.linearWaitPenalty *
      ((p.q : ℝ) * ((p.q : ℝ) - 1) / (2 * (c.rate : ℝ))) := by rfl

/-- Expected linear customer waiting cost per replenishment cycle under `TP`. -/
noncomputable def expectedLinearWaitCost_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  c.linearWaitPenalty * poissonRenewalFunc (c.rate * p.T) p.QT * ((c.rate : ℝ) * (p.T : ℝ) ^ 2 / 2)

theorem expectedLinearWaitCost_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    expectedLinearWaitCost_TP c p = c.linearWaitPenalty *
      poissonRenewalFunc (c.rate * p.T) p.QT * ((c.rate : ℝ) * (p.T : ℝ) ^ 2 / 2) := by rfl

/-- Approximate linear customer waiting cost per replenishment cycle under `HP` using the
continuous-`K_H` renewal approximation `𝔼[K_H] ≈ (Q_H + 1) / 𝔼[Y_{q_H}]`. -/
noncomputable def approxLinearWaitCost_HP (c : WarehouseCostParams)
    (p : HybridPolicyParams) : ℝ :=
  c.linearWaitPenalty * (((p.QH : ℝ) + 1) / truncPoissonMean (c.rate * p.TH) p.qH) *
    (truncPoissonSecondFalling (c.rate * p.TH) p.qH / (2 * (c.rate : ℝ)))

theorem approxLinearWaitCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    approxLinearWaitCost_HP c p =
      c.linearWaitPenalty * (((p.QH : ℝ) + 1) / truncPoissonMean (c.rate * p.TH) p.qH) *
        (truncPoissonSecondFalling (c.rate * p.TH) p.qH / (2 * (c.rate : ℝ))) := by rfl

/-- Approximate linear customer waiting cost per replenishment cycle under `TP` using the
continuous-`K_T` renewal approximation `𝔼[K_T] ≈ (Q_T + 1) / (λ T)`. -/
noncomputable def approxLinearWaitCost_TP (c : WarehouseCostParams)
    (p : TimePolicyParams) : ℝ :=
  c.linearWaitPenalty * (((p.QT : ℝ) + 1) / ((c.rate : ℝ) * (p.T : ℝ))) *
    ((c.rate : ℝ) * (p.T : ℝ) ^ 2 / 2)

theorem approxLinearWaitCost_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    approxLinearWaitCost_TP c p =
      c.linearWaitPenalty * (((p.QT : ℝ) + 1) / ((c.rate : ℝ) * (p.T : ℝ))) *
        ((c.rate : ℝ) * (p.T : ℝ) ^ 2 / 2) := by rfl

/-- Strict positivity of the truncated Poisson variance `Var(X_q)` for `1 ≤ q` and `μ > 0`. -/
theorem truncPoissonVar_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) :
    0 < truncPoissonVar μ q := by
  let m : ℝ := truncPoissonMean μ q
  let f : ℕ → ℝ := fun x ↦ (poissonMeasure μ).real {x} * ((min x q : ℝ) - m) ^ 2
  have hC : ∀ x : ℕ, ((min x q : ℝ) - m) ^ 2 ≤ ((q : ℝ) + |m|) ^ 2 := fun x ↦ by
    have h0 : 0 ≤ min (x : ℝ) (q : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq' : min (x : ℝ) (q : ℝ) ≤ q := min_le_right _ _
    nlinarith [le_abs_self m, neg_le_abs m]
  have hf_nn : ∀ x : ℕ, 0 ≤ f x := fun x ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn
    (fun x ↦ mul_le_mul_of_nonneg_left (hC x) measureReal_nonneg)
    ((summable_poissonMeasure_real_singleton μ).mul_right _)
  have hvar_eq : truncPoissonVar μ q = ∑' x : ℕ, f x := by
    rw [truncPoissonVar_def, integral_poissonMeasure]
    exact tsum_congr fun x ↦ by dsimp only [f]; rw [poissonMeasure_real_singleton_eq, smul_eq_mul]
  have hs_le : f 0 + f 1 ≤ truncPoissonVar μ q := by
    rw [hvar_eq, ← show ∑ x ∈ ({0, 1} : Finset ℕ), f x = f 0 + f 1 by simp]
    exact hf_sum.sum_le_tsum {0, 1} fun x _ ↦ hf_nn x
  have hP0 : 0 < (poissonMeasure μ).real {0} := by rw [poissonMeasure_real_singleton_eq]; positivity
  have hP1 : 0 < (poissonMeasure μ).real {1} := by
    rw [poissonMeasure_real_singleton_eq]; have hμr : (0 : ℝ) < μ := hμ; positivity
  have hpos_01 : 0 < f 0 + f 1 := by
    dsimp only [f]; rw [Nat.cast_zero, min_eq_left (Nat.cast_nonneg q), Nat.cast_one,
      min_eq_left (by exact_mod_cast hq), zero_sub, neg_sq]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; norm_num; exact hP1
    · exact add_pos_of_pos_of_nonneg (mul_pos hP0 (sq_pos_of_ne_zero hm0))
        (mul_nonneg hP1.le (sq_nonneg _))
  linarith

/-- Average Order Delay ordering `AOD_{QP} < AOD_{HP}` under equal expected consolidation cycle
lengths for `0 < rate`, `1 ≤ pQ.q`, `1 ≤ pH.qH`, and `0 < pH.TH`. -/
theorem thm_AOD_QP_lt_HP {rate : ℝ≥0} (hr : 0 < rate) {pQ : QuantityPolicyParams}
    (hq : 1 ≤ pQ.q) {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH)
    (hLC : (pQ.q : ℝ) / (rate : ℝ) = truncPoissonMean (rate * pH.TH) pH.qH / (rate : ℝ)) :
    AOD_QP rate pQ < AOD_HP rate pH := by
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  have hμ : 0 < rate * pH.TH := mul_pos hr hTH
  have hmean_eq := (mul_rate_of_div_eq hr hLC).symm
  have hq_pos : (0 : ℝ) < (pQ.q : ℝ) := by exact_mod_cast hq
  have hvar_pos := truncPoissonVar_pos hμ hqH
  have hsec_gt : (pQ.q : ℝ) * ((pQ.q : ℝ) - 1) <
      truncPoissonSecondFalling (rate * pH.TH) pH.qH := by
    have hv := truncPoissonVar_eq_secondFalling (rate * pH.TH) pH.qH; rw [hmean_eq] at hv; nlinarith
  rw [AOD_QP_def, AOD_HP_def, hmean_eq, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Average Order Delay ordering `AOD_{HP} < AOD_{TP}` under equal expected consolidation cycle
lengths for `0 < rate`, `1 ≤ pH.qH`, and `0 < pH.TH`. -/
theorem thm_AOD_HP_lt_TP {rate : ℝ≥0} (hr : 0 < rate) {pH : HybridPolicyParams}
    (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH / (rate : ℝ) = (pT.T : ℝ)) :
    AOD_HP rate pH < AOD_TP pT := by
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  have hμ : 0 < rate * pH.TH := mul_pos hr hTH
  have hmean_eq := eq_mul_rate_of_div_eq hr hLC
  have hmean_pos := truncPoissonMean_pos hμ hqH
  have hlt := lem_useful1_lt hqH hμ
  rw [AOD_HP_def, AOD_TP_def, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [hmean_eq] at hlt ⊢; nlinarith

private lemma expectedLinearWaitCost_QP_eq (c : WarehouseCostParams) (hr : 0 < c.rate)
    (pQ : QuantityPolicyParams) : expectedLinearWaitCost_QP c pQ = c.linearWaitPenalty *
      (c.rate : ℝ) * (((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ)) * AOD_QP c.rate pQ := by
  rw [expectedLinearWaitCost_QP_def, AOD_QP_def]; field_simp [(NNReal.coe_pos.mpr hr).ne']

private lemma expectedLinearWaitCost_HP_eq (c : WarehouseCostParams) (hr : 0 < c.rate)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) :
    expectedLinearWaitCost_HP c pH = c.linearWaitPenalty * (c.rate : ℝ) *
      expectedReplenishCycleLength_HP c.rate pH * AOD_HP c.rate pH := by
  rw [expectedLinearWaitCost_HP_def, expectedReplenishCycleLength_HP_def, AOD_HP_def]
  field_simp [(NNReal.coe_pos.mpr hr).ne', (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne']

private lemma expectedLinearWaitCost_TP_eq (c : WarehouseCostParams) (pT : TimePolicyParams) :
    expectedLinearWaitCost_TP c pT = c.linearWaitPenalty * (c.rate : ℝ) *
      (poissonRenewalFunc (c.rate * pT.T) pT.QT * (pT.T : ℝ)) * AOD_TP pT := by
  rw [expectedLinearWaitCost_TP_def, AOD_TP_def]; ring

private lemma approxLinearWaitCost_HP_eq (c : WarehouseCostParams) (hr : 0 < c.rate)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) :
    approxLinearWaitCost_HP c pH = c.linearWaitPenalty * (c.rate : ℝ) *
      (((pH.QH : ℝ) + 1) / (c.rate : ℝ)) * AOD_HP c.rate pH := by
  rw [approxLinearWaitCost_HP_def, AOD_HP_def]
  field_simp [(NNReal.coe_pos.mpr hr).ne', (truncPoissonMean_pos (mul_pos hr hTH) hqH).ne']

private lemma approxLinearWaitCost_TP_eq (c : WarehouseCostParams) (hr : 0 < c.rate)
    {pT : TimePolicyParams} (hT : 0 < pT.T) :
    approxLinearWaitCost_TP c pT = c.linearWaitPenalty * (c.rate : ℝ) *
      (((pT.QT : ℝ) + 1) / (c.rate : ℝ)) * AOD_TP pT := by
  rw [approxLinearWaitCost_TP_def, AOD_TP_def]
  field_simp [(NNReal.coe_pos.mpr hr).ne', (NNReal.coe_pos.mpr hT).ne']

/-- Closed form for the untruncated Poisson renewal function at `i = 0`:
`M_{G_T}(0) = 1 / (1 - exp(-μ))` for `μ > 0`. -/
theorem poissonRenewalFunc_zero_eq {μ : ℝ≥0} (hμ : 0 < μ) :
    poissonRenewalFunc μ 0 = 1 / (1 - Real.exp (-(μ : ℝ))) := by
  have hgeom : ∀ k : ℕ, poissonConvCDF μ k 0 = (Real.exp (-(μ : ℝ))) ^ k := by
    intro k
    rw [poissonConvCDF_def, Finset.sum_range_one, poissonConvPMF_def,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul]
  have hexp_lt : Real.exp (-(μ : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  rw [poissonRenewalFunc_def]
  simp_rw [hgeom]
  rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hexp_lt, one_div]

/-- For `μ ≥ 1`, `1 < M_{G_T}(0) < 2`, so `M_{G_T}(0)` is never a natural number. -/
theorem poissonRenewalFunc_zero_gt_one_lt_two {μ : ℝ≥0} (hμ : 1 ≤ μ) :
    1 < poissonRenewalFunc μ 0 ∧ poissonRenewalFunc μ 0 < 2 ∧
      ∀ n : ℕ, poissonRenewalFunc μ 0 ≠ (n : ℝ) := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  rw [poissonRenewalFunc_zero_eq hμ_pos]
  have hμ_coe : (1 : ℝ) ≤ (μ : ℝ) := hμ
  have hexp_le : Real.exp (-(μ : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hexp_one : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hexp_one
  have hr_pos : 0 < Real.exp (-(μ : ℝ)) := Real.exp_pos _
  have hr_lt : Real.exp (-(μ : ℝ)) < 1 / 2 := lt_of_le_of_lt hexp_le hexp_lt
  have h1 : 1 < 1 / (1 - Real.exp (-(μ : ℝ))) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h2 : 1 / (1 - Real.exp (-(μ : ℝ))) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨h1, h2, fun n hn ↦ ?_⟩
  rw [hn] at h1 h2
  have hn1 : 1 < n := by exact_mod_cast h1
  have hn2 : n < 2 := by exact_mod_cast h2
  omega

/-- Exact expected linear waiting cost ordering between `HP` and `TP` under equal expected
consolidation and exact replenishment cycle lengths. -/
theorem thm_WCost_HP_lt_TP {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hw : 0 < c.linearWaitPenalty) {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH)
    {pT : TimePolicyParams}
    (hLC : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ))
    (hLR : expectedReplenishCycleLength_HP c.rate pH =
      poissonRenewalFunc (c.rate * pT.T) pT.QT * (pT.T : ℝ)) :
    expectedLinearWaitCost_HP c pH < expectedLinearWaitCost_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hLR_pos := expectedReplenishCycleLength_HP_pos hr hqH hTH
  have hfac_pos := mul_pos (mul_pos hw hr') hLR_pos
  rw [expectedLinearWaitCost_HP_eq c hr hqH hTH, expectedLinearWaitCost_TP_eq c pT, ← hLR]
  exact mul_lt_mul_of_pos_left (thm_AOD_HP_lt_TP hr hqH hTH hLC) hfac_pos

private lemma truncPoissonPMF_two_one (μ : ℝ≥0) :
    truncPoissonPMF μ 2 1 = (μ : ℝ) * Real.exp (-(μ : ℝ)) := by
  rw [truncPoissonPMF_def, show ({x : ℕ | min x 2 = 1} : Set ℕ) = {1} from by
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]; omega,
    poissonMeasure_real_singleton_eq]
  simp [Nat.factorial]; ring

private lemma truncPoissonConvPMF_two_zero (μ : ℝ≥0) (k : ℕ) :
    truncPoissonConvPMF μ 2 k 0 = (Real.exp (-(μ : ℝ))) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [truncPoissonConvPMF_succ, Finset.sum_range_one, Nat.sub_zero, ih,
      truncPoissonPMF_zero μ (by norm_num : 1 ≤ 2), pow_succ]

private lemma truncPoissonConvPMF_two_one (μ : ℝ≥0) (k : ℕ) :
    truncPoissonConvPMF μ 2 k 1 = (k : ℝ) * (μ : ℝ) * (Real.exp (-(μ : ℝ))) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [truncPoissonConvPMF_succ, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
      Nat.sub_self, truncPoissonConvPMF_two_zero, ih, truncPoissonPMF_two_one,
      truncPoissonPMF_zero μ (by norm_num : 1 ≤ 2), pow_succ]
    push_cast; ring

private lemma truncRenewalFunc_two_one_eq {μ : ℝ≥0} (hμ : 0 < μ) :
    truncRenewalFunc μ 2 1 =
      1 / (1 - Real.exp (-(μ : ℝ))) +
        (μ : ℝ) * Real.exp (-(μ : ℝ)) / (1 - Real.exp (-(μ : ℝ))) ^ 2 := by
  have hr_nn : 0 ≤ Real.exp (-(μ : ℝ)) := Real.exp_nonneg _
  have hr_lt : Real.exp (-(μ : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  have hr_norm : ‖Real.exp (-(μ : ℝ))‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hm0 : truncRenewalMass μ 2 0 = 1 / (1 - Real.exp (-(μ : ℝ))) := by
    rw [truncRenewalMass_def]
    simp_rw [truncPoissonConvPMF_two_zero]
    rw [tsum_geometric_of_lt_one hr_nn hr_lt, one_div]
  have hm1 : truncRenewalMass μ 2 1 =
      (μ : ℝ) * Real.exp (-(μ : ℝ)) / (1 - Real.exp (-(μ : ℝ))) ^ 2 := by
    rw [truncRenewalMass_def]
    simp_rw [truncPoissonConvPMF_two_one]
    rw [show (fun k : ℕ ↦ (k : ℝ) * (μ : ℝ) * (Real.exp (-(μ : ℝ))) ^ k) =
      fun k : ℕ ↦ (μ : ℝ) * ((k : ℝ) * (Real.exp (-(μ : ℝ))) ^ k) from funext fun k ↦ by ring,
      tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr_norm]
    ring
  rw [truncRenewalFunc_eq_sum_mass hμ (by norm_num : 1 ≤ 2), Finset.sum_range_succ,
    Finset.sum_range_one, hm0, hm1]

private lemma truncPoissonMean_two_eq (μ : ℝ≥0) :
    truncPoissonMean μ 2 = 2 - (2 + (μ : ℝ)) * Real.exp (-(μ : ℝ)) := by
  rw [truncPoissonMean_eq μ (by norm_num : 1 ≤ 2), poissonMeasure_real_Ici_eq_one_sub,
    poissonMeasure_real_Iic_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    poissonMeasure_real_singleton_eq]
  norm_num [Nat.factorial]; ring

private lemma exists_exact_renewal_match_two :
    ∃ μ : ℝ≥0, 2 ≤ μ ∧ 1 < truncPoissonMean μ 2 ∧
      truncRenewalFunc μ 2 1 = poissonRenewalFunc (truncPoissonMean μ 2).toNNReal 0 := by
  have hexp1_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp2_gt : (7.29 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ (by linarith : (2.71 : ℝ) < Real.exp 1) (by norm_num)
      (by norm_num : 2 ≠ 0), show (7.29 : ℝ) < (2.71 : ℝ) ^ 2 by norm_num]
  have hexp2_lt : Real.exp 2 < (7.4 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num : 2 ≠ 0),
      show (2.72 : ℝ) ^ 2 < (7.4 : ℝ) by norm_num]
  have hm_gt1 : ∀ x ∈ Set.Icc (2 : ℝ) 4, 1 < 2 - (2 + x) * Real.exp (-x) := by
    intro x hx
    have hexp_le : Real.exp (-x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith [hx.1])
    have hexp_neg2 : Real.exp (-2) < 1 / 7.29 := by
      rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2_gt
    nlinarith [hx.2, Real.exp_pos (-x)]
  let g0 : ℝ → ℝ := fun x ↦
    1 / (1 - Real.exp (-x)) + x * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 -
      1 / (1 - Real.exp (-(2 - (2 + x) * Real.exp (-x))))
  let g : ℝ → ℝ := fun x ↦
    truncRenewalFunc x.toNNReal 2 1 - poissonRenewalFunc (truncPoissonMean x.toNNReal 2).toNNReal 0
  have hg_eq : ∀ x ∈ Set.Icc (2 : ℝ) 4, g x = g0 x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_nn : 0 < x.toNNReal := Real.toNNReal_pos.mpr hx_pos
    have hm_val : truncPoissonMean x.toNNReal 2 = 2 - (2 + x) * Real.exp (-x) := by
      rw [truncPoissonMean_two_eq, Real.coe_toNNReal _ hx_pos.le]
    have hm_pos : 0 < (truncPoissonMean x.toNNReal 2).toNNReal :=
      Real.toNNReal_pos.mpr (by rw [hm_val]; linarith [hm_gt1 x hx])
    dsimp only [g, g0]
    rw [truncRenewalFunc_two_one_eq hx_nn, poissonRenewalFunc_zero_eq hm_pos,
      Real.coe_toNNReal _ hx_pos.le,
      Real.coe_toNNReal _ (by rw [hm_val]; linarith [hm_gt1 x hx]), hm_val]
  have hg_cont : ContinuousOn g (Set.Icc (2 : ℝ) 4) := by
    refine ContinuousOn.congr ?_ hg_eq
    have h1 : ContinuousOn (fun x : ℝ ↦ 1 - Real.exp (-x)) (Set.Icc (2 : ℝ) 4) :=
      by fun_prop
    have h2 : ContinuousOn (fun x : ℝ ↦ 1 - Real.exp (-(2 - (2 + x) * Real.exp (-x))))
        (Set.Icc (2 : ℝ) 4) := by fun_prop
    refine ((continuousOn_const.div h1 fun x hx ↦ ?_).add
      ((by fun_prop : Continuous (fun x : ℝ ↦ x * Real.exp (-x))).continuousOn.div
        (h1.pow 2) fun x hx ↦ ?_)).sub (continuousOn_const.div h2 fun x hx ↦ ?_)
    · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith [hx.1])).ne'
    · exact pow_ne_zero 2 (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith [hx.1])).ne')
    · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith [hm_gt1 x hx])).ne'
  have hg2_pos : 0 < g 2 := by
    rw [hg_eq 2 (by norm_num)]
    dsimp only [g0]
    have hm2_gt : (7 / 5 : ℝ) < 2 - (2 + 2) * Real.exp (-2) := by
      have hexp_neg2 : Real.exp (-2) < 1 / 7.29 := by
        rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2_gt
      linarith
    have hexp75 : Real.exp (-(7 / 5 : ℝ)) < 1 / 4 := by
      have hpow5 : (4 : ℝ) ^ 5 < (Real.exp (7 / 5 : ℝ)) ^ 5 := by
        rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (7 / 5 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]
        linarith [pow_lt_pow_left₀ hexp1_gt (by norm_num) (by norm_num : 7 ≠ 0),
          show (4 : ℝ) ^ 5 < (2.718 : ℝ) ^ 7 by norm_num]
      have h4_lt := (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le
        (by norm_num : 5 ≠ 0)).mp hpow5
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h4_lt
    have hr2_gt : 1 / 7.4 < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2_lt
    have hr2_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hden2_pos : 0 < 1 - Real.exp (-2) := sub_pos.mpr hr2_lt1
    have hden2_lt : 1 - Real.exp (-2) < 6.4 / 7.4 := by linarith
    have hlhs_gt : (1.5 : ℝ) <
        1 / (1 - Real.exp (-2)) + 2 * Real.exp (-2) / (1 - Real.exp (-2)) ^ 2 := by
      have hsq : (1 - Real.exp (-2)) ^ 2 < (6.4 / 7.4) ^ 2 :=
        pow_lt_pow_left₀ hden2_lt hden2_pos.le (by norm_num : 2 ≠ 0)
      have heq_comb : 1 / (1 - Real.exp (-2)) + 2 * Real.exp (-2) / (1 - Real.exp (-2)) ^ 2 =
          (1 + Real.exp (-2)) / (1 - Real.exp (-2)) ^ 2 := by
        field_simp [hden2_pos.ne']; ring
      rw [heq_comb, lt_div_iff₀ (sq_pos_of_pos hden2_pos)]
      nlinarith
    have hrhs_lt : 1 / (1 - Real.exp (-(2 - (2 + 2) * Real.exp (-2)))) < 4 / 3 := by
      have hexp_mt : Real.exp (-(2 - (2 + 2) * Real.exp (-2))) < 1 / 4 :=
        lt_trans (Real.exp_lt_exp.mpr (by linarith)) hexp75
      have hden_mt : 0 < 1 - Real.exp (-(2 - (2 + 2) * Real.exp (-2))) :=
        sub_pos.mpr (lt_trans hexp_mt (by norm_num))
      rw [div_lt_iff₀ hden_mt]
      linarith
    linarith
  have hg4_neg : g 4 < 0 := by
    rw [hg_eq 4 (by norm_num)]
    dsimp only [g0]
    have hexp4_gt : (53 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [pow_lt_pow_left₀ (by linarith : (2.7 : ℝ) < Real.exp 1) (by norm_num)
        (by norm_num : 4 ≠ 0), show (53 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    have hr4_lt : Real.exp (-4) < 1 / 53 := by
      rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr hexp4_gt
    have hr4_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
    have hden4_gt : 52 / 53 < 1 - Real.exp (-4) := by linarith
    have hlhs_lt : 1 / (1 - Real.exp (-4)) + 4 * Real.exp (-4) / (1 - Real.exp (-4)) ^ 2 <
        (1.11 : ℝ) := by
      have hsq : (52 / 53 : ℝ) ^ 2 < (1 - Real.exp (-4)) ^ 2 :=
        pow_lt_pow_left₀ hden4_gt (by norm_num) (by norm_num : 2 ≠ 0)
      have heq_comb : 1 / (1 - Real.exp (-4)) + 4 * Real.exp (-4) / (1 - Real.exp (-4)) ^ 2 =
          (1 + 3 * Real.exp (-4)) / (1 - Real.exp (-4)) ^ 2 := by
        field_simp [(by linarith : 0 < 1 - Real.exp (-4)).ne']; ring
      rw [heq_comb, div_lt_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith
    have hm4_lt2 : 2 - (2 + 4) * Real.exp (-4) < 2 := by linarith
    have hexp_mt_gt : (0.135 : ℝ) < Real.exp (-(2 - (2 + 4) * Real.exp (-4))) := by
      have hexp_neg2 : (0.135 : ℝ) < Real.exp (-2) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact (lt_div_iff₀ (Real.exp_pos 2)).mpr (by linarith)
      exact lt_trans hexp_neg2 (Real.exp_lt_exp.mpr (by linarith))
    have hden_mt_pos : 0 < 1 - Real.exp (-(2 - (2 + 4) * Real.exp (-4))) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hm_gt1 4 (by norm_num)]))
    have hrhs_gt : (1.15 : ℝ) < 1 / (1 - Real.exp (-(2 - (2 + 4) * Real.exp (-4)))) := by
      rw [lt_div_iff₀ hden_mt_pos]; linarith
    linarith
  rcases intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 4) hg_cont
      ⟨hg4_neg.le, hg2_pos.le⟩ with ⟨x, hx_mem, hx_eq⟩
  have hx_pos : 0 < x := by linarith [hx_mem.1]
  have hx_eq0 : g x = 0 := hx_eq
  dsimp only [g] at hx_eq0
  refine ⟨x.toNNReal, (Real.le_toNNReal_iff_coe_le hx_pos.le).mpr hx_mem.1, ?_,
    sub_eq_zero.mp hx_eq0⟩
  rw [truncPoissonMean_two_eq, Real.coe_toNNReal _ hx_pos.le]
  exact hm_gt1 x hx_mem

/-- Explicit non-vacuity witness for `thm_WCost_HP_lt_TP`: there exist positive cost and policy
parameters with `q_H = 2`, `Q_H = 1`, `Q_T = 0`, equal consolidation cycle lengths, and equal
exact replenishment cycle lengths such that `𝔼[WCost_{HP}] < 𝔼[WCost_{TP}]`. -/
theorem exists_exact_WCost_HP_lt_TP :
    ∃ (c : WarehouseCostParams) (pH : HybridPolicyParams) (pT : TimePolicyParams),
      0 < c.rate ∧ 0 < c.linearWaitPenalty ∧ 1 ≤ pH.qH ∧ 0 < pH.TH ∧ 0 < pT.T ∧
      pH.qH = 2 ∧ pH.QH = 1 ∧ pT.QT = 0 ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) ∧
      expectedReplenishCycleLength_HP c.rate pH =
        poissonRenewalFunc (c.rate * pT.T) pT.QT * (pT.T : ℝ) ∧
      expectedLinearWaitCost_HP c pH < expectedLinearWaitCost_TP c pT := by
  rcases exists_exact_renewal_match_two with ⟨μ, hμ2, hmean_gt1, hM_eq⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ2
  have hmean_pos : 0 < truncPoissonMean μ 2 := lt_trans zero_lt_one hmean_gt1
  let c : WarehouseCostParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pH : HybridPolicyParams := ⟨2, μ, 1⟩
  let pT : TimePolicyParams := ⟨(truncPoissonMean μ 2).toNNReal, 0⟩
  have hT_pos : 0 < pT.T := Real.toNNReal_pos.mpr hmean_pos
  have hLC : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) := by
    dsimp only [c, pH, pT]
    rw [one_mul, NNReal.coe_one, div_one, Real.coe_toNNReal _ hmean_pos.le]
  have hLR : expectedReplenishCycleLength_HP c.rate pH =
      poissonRenewalFunc (c.rate * pT.T) pT.QT * (pT.T : ℝ) := by
    rw [expectedReplenishCycleLength_HP_def, mul_div_assoc, hLC]
    dsimp only [c, pH, pT]
    rw [one_mul, one_mul, hM_eq]
  exact ⟨c, pH, pT, zero_lt_one, zero_lt_one, by norm_num, hμ_pos, hT_pos, rfl, rfl, rfl, hLC,
    hLR, thm_WCost_HP_lt_TP zero_lt_one zero_lt_one (by norm_num) hμ_pos hLC hLR⟩

/-- Continuous-`K` approximate expected linear waiting cost ordering:
`𝔼[WCost_{QP}] < approxWCost_{HP} < approxWCost_{TP}` under equal expected consolidation and
continuous-`K` approximate replenishment cycle lengths. -/
theorem thm_approxWCost_QP_lt_HP_lt_TP {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hw : 0 < c.linearWaitPenalty) {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ))
    (hLR_H : ((pH.QH : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ))
    (hLR_T : ((pT.QT : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ)) :
    expectedLinearWaitCost_QP c pQ < approxLinearWaitCost_HP c pH ∧
      approxLinearWaitCost_HP c pH < approxLinearWaitCost_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hn_pos : (0 : ℝ) < (pQ.n : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (pQ.q : ℝ) := by positivity
  have hT_pos : 0 < pT.T := by
    rw [← NNReal.coe_pos, ← hLC_HT]
    exact div_pos (truncPoissonMean_pos (mul_pos hr hTH) hqH) hr'
  have hLR_pos : 0 < ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ) := by positivity
  have hfac_pos := mul_pos (mul_pos hw hr') hLR_pos
  refine ⟨?_, ?_⟩
  · rw [expectedLinearWaitCost_QP_eq c hr pQ, approxLinearWaitCost_HP_eq c hr hqH hTH, hLR_H]
    exact mul_lt_mul_of_pos_left (thm_AOD_QP_lt_HP hr hq hqH hTH hLC_QH) hfac_pos
  · rw [approxLinearWaitCost_HP_eq c hr hqH hTH, approxLinearWaitCost_TP_eq c hr hT_pos,
      hLR_H, hLR_T]
    exact mul_lt_mul_of_pos_left (thm_AOD_HP_lt_TP hr hqH hTH hLC_HT) hfac_pos

/-- Long-run waiting cost rate ordering:
`ω λ AOD_{QP} < ω λ AOD_{HP} < ω λ AOD_{TP}` under equal expected consolidation cycle
lengths. -/
theorem thm_WCost_rate_QP_lt_HP_lt_TP {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hw : 0 < c.linearWaitPenalty) {pQ : QuantityPolicyParams} (hq : 1 ≤ pQ.q)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ)) :
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_QP c.rate pQ <
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate pH ∧
      c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate pH <
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP pT := by
  have hfac : 0 < c.linearWaitPenalty * (c.rate : ℝ) := mul_pos hw hr
  exact ⟨mul_lt_mul_of_pos_left (thm_AOD_QP_lt_HP hr hq hqH hTH hLC_QH) hfac,
    mul_lt_mul_of_pos_left (thm_AOD_HP_lt_TP hr hqH hTH hLC_HT) hfac⟩

/-- Real-valued cycle-count and batch-size waiting cost comparison: allowing continuous
`n_R, q_R ∈ ℝ` (`0 < n_R`) to solve the exact equal-cycle-length equations yields
`n_R ω q_R (q_R - 1) / (2 λ) < 𝔼[WCost_{HP}] < 𝔼[WCost_{TP}]`. -/
theorem thm_WCost_QP_lt_HP_lt_TP_of_realCycles {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hw : 0 < c.linearWaitPenalty) {nR qR : ℝ} (hnR : 0 < nR)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hLC_QH : qR / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ))
    (hnR_H : nR = truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH)
    (hnR_T : truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH =
      poissonRenewalFunc (c.rate * pT.T) pT.QT) :
    nR * c.linearWaitPenalty * (qR * (qR - 1) / (2 * (c.rate : ℝ))) <
        expectedLinearWaitCost_HP c pH ∧
      expectedLinearWaitCost_HP c pH < expectedLinearWaitCost_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hμ : 0 < c.rate * pH.TH := mul_pos hr hTH
  have hmean_eq : qR = truncPoissonMean (c.rate * pH.TH) pH.qH := mul_rate_of_div_eq hr hLC_QH
  have hvar_pos := truncPoissonVar_pos hμ hqH
  have hsec_gt : qR * (qR - 1) < truncPoissonSecondFalling (c.rate * pH.TH) pH.qH := by
    have hv := truncPoissonVar_eq_secondFalling (c.rate * pH.TH) pH.qH
    rw [← hmean_eq] at hv
    nlinarith
  have hLR : expectedReplenishCycleLength_HP c.rate pH =
      poissonRenewalFunc (c.rate * pT.T) pT.QT * (pT.T : ℝ) := by
    rw [expectedReplenishCycleLength_HP_def, mul_div_assoc, hLC_HT, hnR_T]
  refine ⟨?_, thm_WCost_HP_lt_TP hr hw hqH hTH hLC_HT hLR⟩
  rw [expectedLinearWaitCost_HP_def, ← hnR_H]
  have hdiv_lt : qR * (qR - 1) / (2 * (c.rate : ℝ)) <
      truncPoissonSecondFalling (c.rate * pH.TH) pH.qH / (2 * (c.rate : ℝ)) :=
    div_lt_div_of_pos_right hsec_gt (by positivity)
  rw [mul_comm c.linearWaitPenalty nR]
  exact mul_lt_mul_of_pos_left hdiv_lt (mul_pos hnR hw)

/-- Explicit non-vacuity witness for `thm_WCost_QP_lt_HP_lt_TP_of_realCycles` with `1 < q_R`
and `1 < n_R`. -/
theorem exists_exact_WCost_QP_lt_HP_lt_TP_of_realCycles :
    ∃ (c : WarehouseCostParams) (nR qR : ℝ) (pH : HybridPolicyParams) (pT : TimePolicyParams),
      0 < c.rate ∧ 0 < c.linearWaitPenalty ∧ 0 < nR ∧ 1 < qR ∧
      1 ≤ pH.qH ∧ 0 < pH.TH ∧ 0 < pT.T ∧
      qR / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) ∧
      nR = truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH ∧
      truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH =
        poissonRenewalFunc (c.rate * pT.T) pT.QT ∧
      nR * c.linearWaitPenalty * (qR * (qR - 1) / (2 * (c.rate : ℝ))) <
        expectedLinearWaitCost_HP c pH ∧
      expectedLinearWaitCost_HP c pH < expectedLinearWaitCost_TP c pT := by
  rcases exists_exact_renewal_match_two with ⟨μ, hμ2, hmean_gt1, hM_eq⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ2
  have hmean_pos : 0 < truncPoissonMean μ 2 := lt_trans zero_lt_one hmean_gt1
  let c : WarehouseCostParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pH : HybridPolicyParams := ⟨2, μ, 1⟩
  let pT : TimePolicyParams := ⟨(truncPoissonMean μ 2).toNNReal, 0⟩
  let qR : ℝ := truncPoissonMean μ 2
  let nR : ℝ := truncRenewalFunc μ 2 1
  have hT_pos : 0 < pT.T := Real.toNNReal_pos.mpr hmean_pos
  have hnR_pos : 0 < nR := truncRenewalFunc_pos hμ_pos (by norm_num : 1 ≤ 2) 1
  have hLC_QH : qR / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) := by
    dsimp only [c, pH, qR]; rw [one_mul]
  have hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) := by
    dsimp only [c, pH, pT]; rw [one_mul, NNReal.coe_one, div_one, Real.coe_toNNReal _ hmean_pos.le]
  have hnR_H : nR = truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH := by
    dsimp only [c, pH, nR]; rw [one_mul]
  have hnR_T : truncRenewalFunc (c.rate * pH.TH) pH.qH pH.QH =
      poissonRenewalFunc (c.rate * pT.T) pT.QT := by
    dsimp only [c, pH, pT]; rw [one_mul, one_mul, hM_eq]
  have hmain := thm_WCost_QP_lt_HP_lt_TP_of_realCycles zero_lt_one zero_lt_one hnR_pos
    (by norm_num : 1 ≤ pH.qH) hμ_pos hLC_QH hLC_HT hnR_H hnR_T
  exact ⟨c, nR, qR, pH, pT, zero_lt_one, zero_lt_one, hnR_pos, hmean_gt1, by norm_num, hμ_pos,
    hT_pos, hLC_QH, hLC_HT, hnR_H, hnR_T, hmain.1, hmain.2⟩

/-! ### Average Order Squared Delay Comparison and Non-Dominance (`thm:AOSD`) -/

/-- Average Order Squared Delay ordering `AOSD_{QP} < AOSD_{TP}` under equal expected
consolidation cycle lengths for `0 < rate`. -/
theorem thm_AOSD_QP_lt_TP {rate : ℝ≥0} (hr : 0 < rate) {pQ : QuantityPolicyParams}
    {pT : TimePolicyParams} (hLC : (pQ.q : ℝ) / (rate : ℝ) = (pT.T : ℝ)) :
    AOSD_QP rate pQ < AOSD_TP pT := by
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  rw [AOSD_QP_def, AOSD_TP_def, eq_mul_rate_of_div_eq hr hLC,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hr']

/-- Average Order Squared Delay ordering `AOSD_{HP} < AOSD_{TP}` under equal expected
consolidation cycle lengths for `0 < rate`, `1 ≤ pH.qH`, and `0 < pH.TH`. -/
theorem thm_AOSD_HP_lt_TP {rate : ℝ≥0} (hr : 0 < rate) {pH : HybridPolicyParams}
    (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH / (rate : ℝ) = (pT.T : ℝ)) :
    AOSD_HP rate pH < AOSD_TP pT := by
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  have hμ : 0 < rate * pH.TH := mul_pos hr hTH
  have hmean_eq := eq_mul_rate_of_div_eq hr hLC
  have hmean_pos := truncPoissonMean_pos hμ hqH
  have hlt := lem_useful2_lt hqH hμ
  rw [AOSD_HP_def, AOSD_TP_def, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [hmean_eq] at hlt ⊢; nlinarith

/-- Non-dominance witness: there exist parameters with equal expected consolidation cycle lengths
where `AOSD_{HP} < AOSD_{QP}`. -/
theorem exists_AOSD_HP_lt_QP :
    ∃ (pH : HybridPolicyParams) (pQ : QuantityPolicyParams) (rate : ℝ≥0),
      0 < rate ∧ 1 ≤ pH.qH ∧ 0 < pH.TH ∧ 1 ≤ pQ.q ∧
      (pQ.q : ℝ) / (rate : ℝ) = truncPoissonMean (rate * pH.TH) pH.qH / (rate : ℝ) ∧
      AOSD_HP rate pH < AOSD_QP rate pQ := by
  have h0 : truncPoissonMean (0 : ℝ).toNNReal 6 < 5 := by
    rw [Real.toNNReal_zero, truncPoissonMean_zero]; norm_num
  have h6e : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have h6_gt : 5 < truncPoissonMean (6 : ℝ).toNNReal 6 := by
    have h6_eq : truncPoissonMean (6 : ℝ).toNNReal 6 = 6 - (1944 / 5 : ℝ) * Real.exp (-6) := by
      rw [show (6 : ℝ).toNNReal = 6 by norm_num, truncPoissonMean_eq 6 (by norm_num),
        poissonMeasure_real_Ici_eq_one_sub, poissonMeasure_real_Iic_eq_sum, Finset.sum_range_succ,
        show (poissonMeasure (6 : ℝ≥0)).real {6} = (324 / 5 : ℝ) * Real.exp (-6) by
          rw [poissonMeasure_real_singleton_eq]; norm_num [Nat.factorial]; ring]
      push_cast; ring
    have hexp6 : (1944 / 5 : ℝ) < Real.exp 6 := by
      rw [h6e]; linarith [pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) <
        Real.exp 1) (by norm_num) (by norm_num : 6 ≠ 0),
        show (1944 / 5 : ℝ) < (2.718 : ℝ) ^ 6 by norm_num]
    rw [h6_eq]; linarith [show (1944 / 5 : ℝ) * Real.exp (-6) < 1 by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 6)]; exact hexp6]
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 6)
      ((continuousOn_truncPoissonMean_Ici 6 (by norm_num)).mono (fun _ hx ↦ hx.1))
      ⟨h0.le, h6_gt.le⟩ with ⟨t, ht_mem, ht_eq⟩
  dsimp only at ht_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have h3_lt := strictMonoOn_truncPoissonThirdFalling (q := 7) (by norm_num)
    ht_pos (by norm_num) (lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith))
  have h6_3_lt : truncPoissonThirdFalling (6 : ℝ).toNNReal 7 < 120 := by
    have h6_3_eq : truncPoissonThirdFalling (6 : ℝ).toNNReal 7 =
        210 - 38190 * Real.exp (-6) := by
      rw [show (6 : ℝ).toNNReal = 6 by norm_num, show (7 : ℕ) = 6 + 1 by rfl,
        truncPoissonThirdFalling_eq 6 (by norm_num), poissonMeasure_real_Ici_eq_one_sub,
        poissonMeasure_real_Iic_eq_sum]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        poissonMeasure_real_singleton_eq]; norm_num [Nat.factorial]; ring
    have hexp6 : Real.exp 6 < (424 : ℝ) := by
      rw [h6e]; linarith [pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 <
        (2.72 : ℝ)) (Real.exp_pos 1).le (by norm_num : 6 ≠ 0),
        show (2.72 : ℝ) ^ 6 < (424 : ℝ) by norm_num]
    rw [h6_3_eq]; linarith [show 90 < 38190 * Real.exp (-6) by
      rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos 6)]; linarith]
  refine ⟨⟨6, t.toNNReal, 0⟩, ⟨5, 1⟩, 1, zero_lt_one, by norm_num, Real.toNNReal_pos.mpr ht_pos,
    by norm_num, ?_, ?_⟩
  · simp only [NNReal.coe_one, one_mul, div_one]; exact ht_eq.symm
  · rw [AOSD_HP_def, AOSD_QP_def]; simp only [NNReal.coe_one, one_mul]; rw [ht_eq]
    linarith [lt_trans h3_lt h6_3_lt]

/-- Non-dominance witness: there exist parameters with equal expected consolidation cycle lengths
where `AOSD_{QP} < AOSD_{HP}`. -/
theorem exists_AOSD_QP_lt_HP :
    ∃ (pH : HybridPolicyParams) (pQ : QuantityPolicyParams) (rate : ℝ≥0),
      0 < rate ∧ 1 ≤ pH.qH ∧ 0 < pH.TH ∧ 1 ≤ pQ.q ∧
      (pQ.q : ℝ) / (rate : ℝ) = truncPoissonMean (rate * pH.TH) pH.qH / (rate : ℝ) ∧
      AOSD_QP rate pQ < AOSD_HP rate pH := by
  have h2e : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2_lt : truncPoissonMean (2 : ℝ).toNNReal 5 < 2 := by
    have h2_eq : truncPoissonMean (2 : ℝ).toNNReal 5 = 5 - (67 / 3 : ℝ) * Real.exp (-2) := by
      rw [show (2 : ℝ).toNNReal = 2 by norm_num, truncPoissonMean_eq 2 (by norm_num),
        poissonMeasure_real_Ici_eq_one_sub, poissonMeasure_real_Iic_eq_sum]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        poissonMeasure_real_singleton_eq]; norm_num [Nat.factorial]; ring
    have hexp2 : Real.exp 2 < (67 / 9 : ℝ) := by
      rw [h2e]; linarith [pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le
        (by norm_num : 2 ≠ 0), show (2.7182818286 : ℝ) ^ 2 < (67 / 9 : ℝ) by norm_num]
    rw [h2_eq]; linarith [show 3 < (67 / 3 : ℝ) * Real.exp (-2) by
      rw [Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos 2)]; linarith]
  have hlim := tendsto_truncPoissonFallingMoment_atTop (q := 5) (k := 1) (by norm_num)
  simp only [← truncPoissonMean_def, Nat.descFactorial_one, Nat.cast_ofNat] at hlim
  obtain ⟨M, hM_gt, hM_2⟩ := ((hlim.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 5))).and
    (eventually_gt_atTop (2 : ℝ))).exists
  rcases intermediate_value_Icc hM_2.le
      ((continuousOn_truncPoissonMean_Ici 5 (by norm_num)).mono
        (fun _ hx ↦ le_trans (by norm_num) hx.1)) ⟨h2_lt.le, hM_gt.le⟩ with ⟨t, ht_mem, ht_eq⟩
  dsimp only at ht_eq
  have ht_gt2 : 2 < t := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have h3_gt := strictMonoOn_truncPoissonThirdFalling (q := 6) (by norm_num)
    (by norm_num) (show (0 : ℝ) < t by linarith) ht_gt2
  have h2_3_gt : 6 < truncPoissonThirdFalling (2 : ℝ).toNNReal 6 := by
    have h2_3_eq : truncPoissonThirdFalling (2 : ℝ).toNNReal 6 =
        120 - 832 * Real.exp (-2) := by
      rw [show (2 : ℝ).toNNReal = 2 by norm_num, show (6 : ℕ) = 5 + 1 by rfl,
        truncPoissonThirdFalling_eq 2 (by norm_num), poissonMeasure_real_Ici_eq_one_sub,
        poissonMeasure_real_Iic_eq_sum]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        poissonMeasure_real_singleton_eq]; norm_num [Nat.factorial]; ring
    have hexp2 : (416 / 57 : ℝ) < Real.exp 2 := by
      rw [h2e]; linarith [pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) <
        Real.exp 1) (by norm_num) (by norm_num : 2 ≠ 0),
        show (416 / 57 : ℝ) < (2.71 : ℝ) ^ 2 by norm_num]
    rw [h2_3_eq]; linarith [show 832 * Real.exp (-2) < 114 by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 2)]; linarith]
  refine ⟨⟨5, t.toNNReal, 0⟩, ⟨2, 1⟩, 1, zero_lt_one, by norm_num,
    Real.toNNReal_pos.mpr (by linarith), by norm_num, ?_, ?_⟩
  · simp only [NNReal.coe_one, one_mul, div_one]; exact ht_eq.symm
  · rw [AOSD_QP_def, AOSD_HP_def]; simp only [NNReal.coe_one, one_mul]; rw [ht_eq]
    linarith [lt_trans h2_3_gt h3_gt]

/-! ### Variance Comparison (`rem: variance`) -/

/-- Under fixed expected consolidation cycle length `q = 𝔼[Y_{q_H}] = λ T` with `0 < rate`,
`1 ≤ pH.qH`, and `0 < pH.TH`, the truncated Poisson dispatch load variance lies strictly between
`0` and `q = λ T`. -/
theorem rem_variance_comparison {rate : ℝ≥0} (hr : 0 < rate) {pH : HybridPolicyParams}
    (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pQ : QuantityPolicyParams} {pT : TimePolicyParams}
    (hQH : (pQ.q : ℝ) = truncPoissonMean (rate * pH.TH) pH.qH)
    (hHT : truncPoissonMean (rate * pH.TH) pH.qH = (rate : ℝ) * (pT.T : ℝ)) :
    0 < truncPoissonVar (rate * pH.TH) pH.qH ∧
      truncPoissonVar (rate * pH.TH) pH.qH < (pQ.q : ℝ) ∧
      truncPoissonVar (rate * pH.TH) pH.qH < (rate : ℝ) * (pT.T : ℝ) := by
  have hμ : 0 < rate * pH.TH := mul_pos hr hTH
  exact ⟨truncPoissonVar_pos hμ hqH, hQH ▸ truncPoissonVar_lt_mean hqH hμ,
    hHT ▸ truncPoissonVar_lt_mean hqH hμ⟩

/-! ### Average Inventory Rate (`thm:AIR comparison`) and Compatibility (`exactfixedleng`) -/

/-- Exact inventory holding cost per replenishment cycle under `QP`. -/
noncomputable def expectedHoldingCost_QP (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    ℝ :=
  c.holdingRate * cumInventoryQP c.rate p

theorem expectedHoldingCost_QP_def (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    expectedHoldingCost_QP c p = c.holdingRate * cumInventoryQP c.rate p := by rfl

/-- Approximate inventory holding cost per replenishment cycle under `HP`. -/
noncomputable def approxHoldingCost_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  c.holdingRate * ((p.QH : ℝ) *
    (2 * truncPoissonMean (c.rate * p.TH) p.qH + (p.QH : ℝ) + 1) / (2 * (c.rate : ℝ)))

theorem approxHoldingCost_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    approxHoldingCost_HP c p = c.holdingRate * ((p.QH : ℝ) *
      (2 * truncPoissonMean (c.rate * p.TH) p.qH + (p.QH : ℝ) + 1) / (2 * (c.rate : ℝ))) := by rfl

/-- Approximate inventory holding cost per replenishment cycle under `TP`. -/
noncomputable def approxHoldingCost_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  c.holdingRate *
    ((p.QT : ℝ) * (2 * (c.rate : ℝ) * (p.T : ℝ) + (p.QT : ℝ) + 1) / (2 * (c.rate : ℝ)))

theorem approxHoldingCost_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    approxHoldingCost_TP c p = c.holdingRate *
      ((p.QT : ℝ) * (2 * (c.rate : ℝ) * (p.T : ℝ) + (p.QT : ℝ) + 1) / (2 * (c.rate : ℝ))) := by
  rfl

/-- Equality `approxAIR_HP = approxAIR_TP` under fixed expected consolidation and replenishment
cycle lengths (`λ T = 𝔼[Y_{q_H}]`, `Q_H + 1 = Q_T + 1`). -/
theorem thm_approxAIR_HP_eq_TP {rate : ℝ≥0} {pH : HybridPolicyParams} {pT : TimePolicyParams}
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH = (rate : ℝ) * (pT.T : ℝ))
    (hQH_eq : (pH.QH : ℝ) + 1 = (pT.QT : ℝ) + 1) :
    approxAIR_HP rate pH = approxAIR_TP rate pT := by
  rw [approxAIR_HP_def, approxAIR_TP_def, hLC, show (pH.QH : ℝ) = (pT.QT : ℝ) by linarith]; ring

/-- Exact algebraic difference `approxAIR_HP - AIR_QP` under `𝔼[Y_{q_H}] = q` and
`Q_H + 1 = n q`. -/
theorem approxAIR_HP_sub_AIR_QP {rate : ℝ≥0} {pH : HybridPolicyParams}
    {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q)
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH = (pQ.q : ℝ))
    (hLR : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    approxAIR_HP rate pH - AIR_QP pQ =
      (2 * ((pQ.n : ℝ) * (pQ.q : ℝ) - 1) + (pQ.n : ℝ) * ((pQ.q : ℝ) - 1)) /
        (2 * (pQ.n : ℝ)) := by
  have hn_ne : (pQ.n : ℝ) ≠ 0 := by positivity
  have hq_ne : (pQ.q : ℝ) ≠ 0 := by positivity
  rw [approxAIR_HP_def, AIR_QP_def, hLC, hLR, show (pH.QH : ℝ) = (pQ.n : ℝ) * (pQ.q : ℝ) - 1 by
    linarith]
  field_simp [hn_ne, hq_ne]; ring

/-- Non-strict inventory rate comparison `AIR_{QP} ≤ approxAIR_{HP}` for all `1 ≤ n, 1 ≤ q`. -/
theorem AIR_QP_le_approxAIR_HP {rate : ℝ≥0} {pH : HybridPolicyParams}
    {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q)
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH = (pQ.q : ℝ))
    (hLR : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    AIR_QP pQ ≤ approxAIR_HP rate pH := by
  have hn1 : (1 : ℝ) ≤ (pQ.n : ℝ) := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ (pQ.q : ℝ) := by exact_mod_cast hq
  rw [← sub_nonneg, approxAIR_HP_sub_AIR_QP hn hq hLC hLR]
  exact div_nonneg (by nlinarith) (by positivity)

/-- Strict inventory rate comparison `AIR_{QP} < approxAIR_{HP}` whenever `1 < n ∨ 1 < q`. -/
theorem AIR_QP_lt_approxAIR_HP {rate : ℝ≥0} {pH : HybridPolicyParams}
    {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q) (hnt : 1 < pQ.n ∨ 1 < pQ.q)
    (hLC : truncPoissonMean (rate * pH.TH) pH.qH = (pQ.q : ℝ))
    (hLR : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    AIR_QP pQ < approxAIR_HP rate pH := by
  have hn1 : (1 : ℝ) ≤ (pQ.n : ℝ) := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ (pQ.q : ℝ) := by exact_mod_cast hq
  rw [← sub_pos, approxAIR_HP_sub_AIR_QP hn hq hLC hLR]
  refine div_pos ?_ (by positivity)
  rcases hnt with hn2 | hq2
  · have : (2 : ℝ) ≤ (pQ.n : ℝ) := by exact_mod_cast hn2
    nlinarith
  · have : (2 : ℝ) ≤ (pQ.q : ℝ) := by exact_mod_cast hq2
    nlinarith

/-- Boundary equality `AIR_{QP} = approxAIR_{HP} = approxAIR_{TP} = 0` when `n = 1` and `q = 1`. -/
theorem AIR_QP_eq_approxAIR_HP_eq_zero {rate : ℝ≥0} {pH : HybridPolicyParams}
    {pQ : QuantityPolicyParams} {pT : TimePolicyParams} (hn : pQ.n = 1) (hq : pQ.q = 1)
    (hLR_H : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ))
    (hLR_T : (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    AIR_QP pQ = 0 ∧ approxAIR_HP rate pH = 0 ∧ approxAIR_TP rate pT = 0 := by
  simp only [hn, hq, Nat.cast_one, mul_one] at hLR_H hLR_T
  rw [AIR_QP_def, approxAIR_HP_def, approxAIR_TP_def, hn, hq,
    show (pH.QH : ℝ) = 0 by linarith, show (pT.QT : ℝ) = 0 by linarith]; norm_num

/-- Approximate inventory holding cost comparison:
`𝔼[HCost_{QP}] < 𝔼[HCost_{HP}] = 𝔼[HCost_{TP}]` when `0 < h` and `1 < n ∨ 1 < q`. -/
theorem thm_HCost_comparison {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hh : 0 < c.holdingRate) {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q)
    (hnt : 1 < pQ.n ∨ 1 < pQ.q) {pH : HybridPolicyParams} {pT : TimePolicyParams}
    (hLC_QH : truncPoissonMean (c.rate * pH.TH) pH.qH = (pQ.q : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH = (c.rate : ℝ) * (pT.T : ℝ))
    (hLR_H : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ))
    (hLR_T : (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    expectedHoldingCost_QP c pQ < approxHoldingCost_HP c pH ∧
      approxHoldingCost_HP c pH = approxHoldingCost_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hn_pos : (0 : ℝ) < (pQ.n : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (pQ.q : ℝ) := by positivity
  have hQP_eq : expectedHoldingCost_QP c pQ = c.holdingRate *
      (((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ)) * AIR_QP pQ := by
    rw [expectedHoldingCost_QP_def, cumInventoryQP_def, AIR_QP_def]; field_simp [hr'.ne']
  have hHP_eq : approxHoldingCost_HP c pH = c.holdingRate *
      (((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ)) * approxAIR_HP c.rate pH := by
    rw [approxHoldingCost_HP_def, approxAIR_HP_def, ← hLR_H]; field_simp [hr'.ne']
  have hTP_eq : approxHoldingCost_TP c pT = c.holdingRate *
      (((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ)) * approxAIR_TP c.rate pT := by
    rw [approxHoldingCost_TP_def, approxAIR_TP_def, ← hLR_T]; field_simp [hr'.ne']
  refine ⟨?_, ?_⟩
  · rw [hQP_eq, hHP_eq]
    exact mul_lt_mul_of_pos_left (AIR_QP_lt_approxAIR_HP hn hq hnt hLC_QH hLR_H) (by positivity)
  · rw [hHP_eq, hTP_eq, thm_approxAIR_HP_eq_TP hLC_HT (by linarith)]

/-- Existence of a positive time threshold `T_H > 0` solving `𝔼[Y_{q_H}] = c` for any target
`0 < c < q_H`. -/
theorem exists_TH_truncPoissonMean_eq {rate : ℝ≥0} (hr : 0 < rate) {qH : ℕ} (hqH : 1 ≤ qH)
    {c : ℝ} (hc0 : 0 < c) (hcq : c < (qH : ℝ)) :
    ∃ TH : ℝ≥0, 0 < TH ∧ truncPoissonMean (rate * TH) qH = c := by
  have h0 : truncPoissonMean (0 : ℝ).toNNReal qH = 0 := by
    rw [Real.toNNReal_zero, truncPoissonMean_zero]
  have hlim := tendsto_truncPoissonFallingMoment_atTop (q := qH) (k := 1) hqH
  simp only [← truncPoissonMean_def, Nat.descFactorial_one] at hlim
  obtain ⟨M, hM_gt, hM_pos⟩ :=
    ((hlim.eventually (Ioi_mem_nhds hcq)).and (eventually_gt_atTop (0 : ℝ))).exists
  rcases intermediate_value_Icc hM_pos.le
      ((continuousOn_truncPoissonMean_Ici qH hqH).mono (fun _ hx ↦ hx.1))
      ⟨by linarith, hM_gt.le⟩ with ⟨μ, hμ_mem, hμ_eq⟩
  dsimp only at hμ_eq
  have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_mem.1 (by rintro rfl; linarith)
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  let TH : ℝ≥0 := (μ / (rate : ℝ)).toNNReal
  refine ⟨TH, Real.toNNReal_pos.mpr (div_pos hμ_pos hr'), ?_⟩
  rw [show rate * TH = μ.toNNReal by
    ext; simp only [TH, NNReal.coe_mul, Real.coe_toNNReal _ (div_pos hμ_pos hr').le,
      Real.coe_toNNReal _ hμ_pos.le]; field_simp [hr'.ne']]
  exact hμ_eq

/-- Continuous-time cycle-length compatibility: for `rate > 0`, `1 ≤ n`, `1 ≤ q < q_H`, there
exist `HP` and `TP` policies matching `λ T = 𝔼[Y_{q_H}] = q` and
`(Q_H + 1) / λ = (Q_T + 1) / λ = n q / λ`. -/
theorem rem_exactfixedleng_compatibility {rate : ℝ≥0} (hr : 0 < rate) {n q qH : ℕ}
    (hn : 1 ≤ n) (hq : 1 ≤ q) (hqqH : q < qH) :
    ∃ (pH : HybridPolicyParams) (pT : TimePolicyParams),
      0 < pH.TH ∧ 0 < pT.T ∧ pH.qH = qH ∧
      truncPoissonMean (rate * pH.TH) pH.qH = (q : ℝ) ∧
      (rate : ℝ) * (pT.T : ℝ) = (q : ℝ) ∧
      ((pH.QH : ℝ) + 1) / (rate : ℝ) = ((n : ℝ) * (q : ℝ)) / (rate : ℝ) ∧
      ((pT.QT : ℝ) + 1) / (rate : ℝ) = ((n : ℝ) * (q : ℝ)) / (rate : ℝ) := by
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rcases exists_TH_truncPoissonMean_eq hr (by omega : 1 ≤ qH) hq_pos
      (by exact_mod_cast hqqH) with ⟨TH, hTH_pos, hTH_eq⟩
  let T : ℝ≥0 := ((q : ℝ) / (rate : ℝ)).toNNReal
  have hQ_cast : (((n * q - 1 : ℕ) : ℝ) + 1) = (n : ℝ) * (q : ℝ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (Nat.mul_pos hn hq)), Nat.cast_mul]; ring
  refine ⟨⟨qH, TH, n * q - 1⟩, ⟨T, n * q - 1⟩, hTH_pos,
    Real.toNNReal_pos.mpr (div_pos hq_pos hr'), rfl, hTH_eq, ?_, ?_, ?_⟩
  · rw [show (T : ℝ) = (q : ℝ) / (rate : ℝ) from Real.coe_toNNReal _ (div_pos hq_pos hr').le]
    field_simp [hr'.ne']
  · dsimp only; rw [hQ_cast]
  · dsimp only; rw [hQ_cast]

/-! ### Long-Run Average Cost Comparisons (`thm:AC_comp`, Transshipment, and Squared Delay) -/

/-- Approximate long-run average cost comparison in the linear delay penalty case:
`AC_{QP} < approxAC_{HP} < approxAC_{TP}` under fixed expected consolidation and replenishment
cycle lengths. -/
theorem thm_AC_comp {c : WarehouseCostParams} (hr : 0 < c.rate) (hh : 0 ≤ c.holdingRate)
    (hw : 0 < c.linearWaitPenalty) {pQ : QuantityPolicyParams} (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) {pT : TimePolicyParams}
    (hT : 0 < pT.T)
    (hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ))
    (hLR_H : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ))
    (hLR_T : (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    AC_QP c pQ < approxAC_HP c pH ∧ approxAC_HP c pH < approxAC_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hmean_Q := (mul_rate_of_div_eq hr hLC_QH).symm
  have hmean_T := eq_mul_rate_of_div_eq hr hLC_HT
  have hAIR_le := AIR_QP_le_approxAIR_HP hn hq hmean_Q hLR_H
  have hAIR_eq := thm_approxAIR_HP_eq_TP hmean_T (by linarith)
  have hw_pos := mul_pos hw hr'
  have hdisp_eq : (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * pH.TH) pH.qH =
      c.fixedDispatch / (pT.T : ℝ) := by
    rw [hmean_T]; field_simp [hr'.ne', (NNReal.coe_pos.mpr hT).ne']
  refine ⟨?_, ?_⟩
  · rw [AC_QP_def, approxAC_HP_def, hmean_Q, hLR_H]
    linarith [mul_le_mul_of_nonneg_left hAIR_le hh,
      mul_lt_mul_of_pos_left (thm_AOD_QP_lt_HP hr hq hqH hTH hLC_QH) hw_pos]
  · rw [approxAC_HP_def, approxAC_TP_def, hLR_H, ← hLR_T, hdisp_eq, hAIR_eq]
    linarith [mul_lt_mul_of_pos_left (thm_AOD_HP_lt_TP hr hqH hTH hLC_HT) hw_pos]

/-- Exact zero holding when `Q_H = 0` under `HP`. -/
theorem exactAIR_HP_eq_zero_of_QH_zero {rate : ℝ≥0} (hr : 0 < rate) {pH : HybridPolicyParams}
    (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) (hQH : pH.QH = 0) :
    exactAIR_HP rate pH = 0 := by rw [exactAIR_HP_eq hr hqH hTH, hQH]; simp

/-- Exact zero holding cost when `Q_H = 0` under `HP`. -/
theorem expectedHoldingCost_HP_eq_zero_of_QH_zero (c : WarehouseCostParams)
    {pH : HybridPolicyParams} (hQH : pH.QH = 0) : expectedHoldingCost_HP c pH = 0 := by
  rw [expectedHoldingCost_HP_def, cumInventoryHP_def, hQH]; simp

/-- Exact zero holding when `Q_T = 0` under `TP`. -/
theorem exactAIR_TP_eq_zero_of_QT_zero (rate : ℝ≥0) {pT : TimePolicyParams} (hQT : pT.QT = 0) :
    exactAIR_TP rate pT = 0 := by rw [exactAIR_TP_def, hQT]; simp

/-- Exact zero holding when `n = 1` under `QP`. -/
theorem AIR_QP_eq_zero_of_n_eq_one {pQ : QuantityPolicyParams} (hn : pQ.n = 1) :
    AIR_QP pQ = 0 := by rw [AIR_QP_def, hn]; norm_num

/-- Transshipment average cost rate under `HP` (one consolidation cycle per replenishment cycle,
zero inventory held). -/
noncomputable def transshipmentAC_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) + (c.rate : ℝ) *
    (c.fixedReplenish + c.fixedDispatch) / truncPoissonMean (c.rate * p.TH) p.qH +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p

theorem transshipmentAC_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    transshipmentAC_HP c p = (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) + (c.rate : ℝ) *
      (c.fixedReplenish + c.fixedDispatch) / truncPoissonMean (c.rate * p.TH) p.qH +
      c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p := by rfl

/-- Transshipment average cost rate under `TP` (one consolidation cycle per replenishment cycle,
zero inventory held). -/
noncomputable def transshipmentAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.fixedReplenish + c.fixedDispatch) / (p.T : ℝ) +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p

theorem transshipmentAC_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    transshipmentAC_TP c p = (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
      (c.fixedReplenish + c.fixedDispatch) / (p.T : ℝ) +
      c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p := by rfl

/-- Exact average cost comparison in the transshipment (`n = 1`, zero inventory) regime: when
`Q_H = Q_T = 0` and `n = 1`, holding costs vanish (`AIR = 0`) and waiting cost ordering gives
`AC_{QP} < transshipmentAC_{HP} < transshipmentAC_{TP}`. -/
theorem thm_transshipment_AC_comp {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hw : 0 < c.linearWaitPenalty) {pQ : QuantityPolicyParams} (hn : pQ.n = 1) (hq : 1 ≤ pQ.q)
    {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH) (hQH : pH.QH = 0)
    {pT : TimePolicyParams} (hT : 0 < pT.T) (hQT : pT.QT = 0)
    (hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ))
    (hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ)) :
    exactAIR_HP c.rate pH = 0 ∧ expectedHoldingCost_HP c pH = 0 ∧
      exactAIR_TP c.rate pT = 0 ∧ AIR_QP pQ = 0 ∧
      AC_QP c pQ < transshipmentAC_HP c pH ∧
      transshipmentAC_HP c pH < transshipmentAC_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hmean_Q := (mul_rate_of_div_eq hr hLC_QH).symm
  have hmean_T := eq_mul_rate_of_div_eq hr hLC_HT
  have hw_pos := mul_pos hw hr'
  have hfixed_eq1 : (c.rate : ℝ) * c.fixedReplenish / ((1 : ℝ) * (pQ.q : ℝ)) +
      (c.rate : ℝ) * c.fixedDispatch / (pQ.q : ℝ) =
      (c.rate : ℝ) * (c.fixedReplenish + c.fixedDispatch) / (pQ.q : ℝ) := by ring
  have hfixed_eq2 : (c.rate : ℝ) * (c.fixedReplenish + c.fixedDispatch) /
      ((c.rate : ℝ) * (pT.T : ℝ)) = (c.fixedReplenish + c.fixedDispatch) / (pT.T : ℝ) := by
    field_simp [hr'.ne', (NNReal.coe_pos.mpr hT).ne']
  refine ⟨exactAIR_HP_eq_zero_of_QH_zero hr hqH hTH hQH,
    expectedHoldingCost_HP_eq_zero_of_QH_zero c hQH,
    exactAIR_TP_eq_zero_of_QT_zero c.rate hQT, AIR_QP_eq_zero_of_n_eq_one hn, ?_, ?_⟩
  · rw [AC_QP_def, transshipmentAC_HP_def, AIR_QP_eq_zero_of_n_eq_one hn, hn, Nat.cast_one,
      mul_zero, add_zero, hmean_Q]
    linarith [mul_lt_mul_of_pos_left (thm_AOD_QP_lt_HP hr hq hqH hTH hLC_QH) hw_pos, hfixed_eq1]
  · rw [transshipmentAC_HP_def, transshipmentAC_TP_def, hmean_T, hfixed_eq2]
    linarith [mul_lt_mul_of_pos_left (thm_AOD_HP_lt_TP hr hqH hTH hLC_HT) hw_pos]

/-- Squared-delay average cost comparison between `QP` and `TP`:
`quadAC_{QP} < approxQuadAC_{TP}` under fixed expected consolidation and replenishment cycle
lengths. -/
theorem rem_quadAC_QP_lt_TP {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hh : 0 ≤ c.holdingRate) (hqw : 0 < c.quadWaitPenalty) {pQ : QuantityPolicyParams}
    (hn : 1 ≤ pQ.n) (hq : 1 ≤ pQ.q) {pT : TimePolicyParams} (hT : 0 < pT.T)
    (hLC : (pQ.q : ℝ) / (c.rate : ℝ) = (pT.T : ℝ))
    (hLR : (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ)) :
    quadAC_QP c pQ < approxQuadAC_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hq_eq := eq_mul_rate_of_div_eq hr hLC
  have hAIR_le : AIR_QP pQ ≤ approxAIR_TP c.rate pT := by
    have hn1 : (1 : ℝ) ≤ (pQ.n : ℝ) := by exact_mod_cast hn
    have hq1 : (1 : ℝ) ≤ (pQ.q : ℝ) := by exact_mod_cast hq
    rw [AIR_QP_def, approxAIR_TP_def, hLR,
      show 2 * (c.rate : ℝ) * (pT.T : ℝ) = 2 * (pQ.q : ℝ) by linarith,
      show (pT.QT : ℝ) = (pQ.n : ℝ) * (pQ.q : ℝ) - 1 by linarith,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hdisp_eq : (c.rate : ℝ) * c.fixedDispatch / (pQ.q : ℝ) = c.fixedDispatch / (pT.T : ℝ) := by
    rw [hq_eq]; field_simp [hr'.ne', (NNReal.coe_pos.mpr hT).ne']
  rw [quadAC_QP_def, approxQuadAC_TP_def, ← hLR, hdisp_eq]
  linarith [mul_le_mul_of_nonneg_left hAIR_le hh,
    mul_lt_mul_of_pos_left (thm_AOSD_QP_lt_TP hr hLC) (mul_pos hqw hr')]

/-- Squared-delay average cost comparison between `HP` and `TP`:
`approxQuadAC_{HP} < approxQuadAC_{TP}` under fixed expected consolidation and replenishment
cycle lengths. -/
theorem rem_quadAC_HP_lt_TP {c : WarehouseCostParams} (hr : 0 < c.rate)
    (hqw : 0 < c.quadWaitPenalty) {pH : HybridPolicyParams} (hqH : 1 ≤ pH.qH) (hTH : 0 < pH.TH)
    {pT : TimePolicyParams} (hT : 0 < pT.T)
    (hLC : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ))
    (hLR : (pH.QH : ℝ) + 1 = (pT.QT : ℝ) + 1) :
    approxQuadAC_HP c pH < approxQuadAC_TP c pT := by
  have hr' : (0 : ℝ) < (c.rate : ℝ) := hr
  have hmean_T := eq_mul_rate_of_div_eq hr hLC
  have hAIR_eq := thm_approxAIR_HP_eq_TP hmean_T hLR
  have hdisp_eq : (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * pH.TH) pH.qH =
      c.fixedDispatch / (pT.T : ℝ) := by
    rw [hmean_T]; field_simp [hr'.ne', (NNReal.coe_pos.mpr hT).ne']
  rw [approxQuadAC_HP_def, approxQuadAC_TP_def, hLR, hdisp_eq, hAIR_eq]
  linarith [mul_lt_mul_of_pos_left (thm_AOSD_HP_lt_TP hr hqH hTH hLC) (mul_pos hqw hr')]

/-- Non-dominance witness for squared-delay average cost: there exist positive cost and policy
parameters with equal expected consolidation and replenishment cycle lengths where
`approxQuadAC_{HP} < quadAC_{QP}`. -/
theorem exists_quadAC_HP_lt_QP :
    ∃ (c : WarehouseCostParams) (pH : HybridPolicyParams) (pQ : QuantityPolicyParams),
      0 < c.rate ∧ 0 < c.holdingRate ∧ 0 < c.quadWaitPenalty ∧
      1 ≤ pH.qH ∧ 0 < pH.TH ∧ 1 ≤ pQ.n ∧ 1 ≤ pQ.q ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) ∧
      approxQuadAC_HP c pH < quadAC_QP c pQ := by
  rcases exists_AOSD_HP_lt_QP with ⟨pH0, pQ0, rate, hr, hqH, hTH, hq, hLC, hAOSD⟩
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  let pQ : QuantityPolicyParams := ⟨pQ0.q, 1⟩
  let pH : HybridPolicyParams := ⟨pH0.qH, pH0.TH, pQ0.q - 1⟩
  have hmean_eq : truncPoissonMean (rate * pH.TH) pH.qH = (pQ.q : ℝ) :=
    (mul_rate_of_div_eq hr hLC).symm
  have hQH_eq : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) := by
    dsimp only [pH, pQ]; rw [Nat.cast_sub hq, Nat.cast_one]; ring
  have hAIR_le := AIR_QP_le_approxAIR_HP (pH := pH) (pQ := pQ) le_rfl hq hmean_eq hQH_eq
  have hAOSD' : AOSD_HP rate pH < AOSD_QP rate pQ := by
    simpa only [AOSD_HP_def, AOSD_QP_def, pH, pQ] using hAOSD
  have hdiff_pos := mul_pos hr' (sub_pos.mpr hAOSD')
  let qw : ℝ :=
    (approxAIR_HP rate pH - AIR_QP pQ + 1) / ((rate : ℝ) * (AOSD_QP rate pQ - AOSD_HP rate pH))
  let c : WarehouseCostParams := ⟨rate, 1, 1, 1, 1, 1, 1, qw⟩
  refine ⟨c, pH, pQ, hr, zero_lt_one, div_pos (by linarith) hdiff_pos, hqH, hTH, le_rfl, hq,
    hLC, hQH_eq, ?_⟩
  have hdiff_ac : approxQuadAC_HP c pH - quadAC_QP c pQ = (approxAIR_HP rate pH - AIR_QP pQ) +
      qw * ((rate : ℝ) * (AOSD_HP rate pH - AOSD_QP rate pQ)) := by
    rw [approxQuadAC_HP_def, quadAC_QP_def]; dsimp only [c]; rw [hmean_eq, hQH_eq]; ring
  have hqw_mul : qw * ((rate : ℝ) * (AOSD_HP rate pH - AOSD_QP rate pQ)) =
      -(approxAIR_HP rate pH - AIR_QP pQ + 1) := by
    dsimp only [qw]; field_simp [hdiff_pos.ne']; ring
  linarith

/-- Non-dominance witness for squared-delay average cost: there exist positive cost and policy
parameters with equal expected consolidation and replenishment cycle lengths where
`quadAC_{QP} < approxQuadAC_{HP}`. -/
theorem exists_quadAC_QP_lt_HP :
    ∃ (c : WarehouseCostParams) (pH : HybridPolicyParams) (pQ : QuantityPolicyParams),
      0 < c.rate ∧ 0 < c.holdingRate ∧ 0 < c.quadWaitPenalty ∧
      1 ≤ pH.qH ∧ 0 < pH.TH ∧ 1 ≤ pQ.n ∧ 1 ≤ pQ.q ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) ∧
      quadAC_QP c pQ < approxQuadAC_HP c pH := by
  rcases exists_AOSD_QP_lt_HP with ⟨pH0, pQ0, rate, hr, hqH, hTH, hq, hLC, hAOSD⟩
  have hr' : (0 : ℝ) < (rate : ℝ) := hr
  let pQ : QuantityPolicyParams := ⟨pQ0.q, 1⟩
  let pH : HybridPolicyParams := ⟨pH0.qH, pH0.TH, pQ0.q - 1⟩
  have hmean_eq : truncPoissonMean (rate * pH.TH) pH.qH = (pQ.q : ℝ) :=
    (mul_rate_of_div_eq hr hLC).symm
  have hQH_eq : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) := by
    dsimp only [pH, pQ]; rw [Nat.cast_sub hq, Nat.cast_one]; ring
  have hAIR_le := AIR_QP_le_approxAIR_HP (pH := pH) (pQ := pQ) le_rfl hq hmean_eq hQH_eq
  have hAOSD' : AOSD_QP rate pQ < AOSD_HP rate pH := by
    simpa only [AOSD_HP_def, AOSD_QP_def, pH, pQ] using hAOSD
  have hwait := mul_lt_mul_of_pos_left hAOSD' hr'
  let c : WarehouseCostParams := ⟨rate, 1, 1, 1, 1, 1, 1, 1⟩
  refine ⟨c, pH, pQ, hr, zero_lt_one, zero_lt_one, hqH, hTH, le_rfl, hq, hLC, hQH_eq, ?_⟩
  rw [quadAC_QP_def, approxQuadAC_HP_def]; dsimp only [c]; rw [hmean_eq, hQH_eq]; linarith

/-! ### Joint Non-Vacuity Witnesses for Comparative Theorems -/

/-- Joint non-vacuity witness for `thm_AOD_QP_lt_HP`, `thm_AOD_HP_lt_TP`,
`thm_WCost_rate_QP_lt_HP_lt_TP`, `rem_variance_comparison`, `thm_AOSD_QP_lt_TP`, and
`thm_AOSD_HP_lt_TP`. -/
theorem nonvacuity_thm_AOD :
    ∃ (c : WarehouseCostParams) (pQ : QuantityPolicyParams) (pH : HybridPolicyParams)
      (pT : TimePolicyParams),
      0 < c.rate ∧ 0 < c.linearWaitPenalty ∧ 1 ≤ pQ.q ∧ 1 ≤ pH.qH ∧ 0 < pH.TH ∧ 0 < pT.T ∧
      (pQ.q : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH = (c.rate : ℝ) * (pT.T : ℝ) ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = (pT.T : ℝ) ∧
      AOD_QP c.rate pQ < AOD_HP c.rate pH ∧ AOD_HP c.rate pH < AOD_TP pT ∧
      c.linearWaitPenalty * (c.rate : ℝ) * AOD_QP c.rate pQ <
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate pH ∧
      c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate pH <
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP pT ∧
      0 < truncPoissonVar (c.rate * pH.TH) pH.qH ∧
      truncPoissonVar (c.rate * pH.TH) pH.qH < (pQ.q : ℝ) ∧
      truncPoissonVar (c.rate * pH.TH) pH.qH < (c.rate : ℝ) * (pT.T : ℝ) ∧
      AOSD_QP c.rate pQ < AOSD_TP pT ∧ AOSD_HP c.rate pH < AOSD_TP pT := by
  let c : WarehouseCostParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pQ : QuantityPolicyParams := ⟨1, 1⟩
  rcases rem_exactfixedleng_compatibility (rate := 1) zero_lt_one (n := 1) (q := 1) (qH := 2)
      le_rfl le_rfl (by norm_num) with
    ⟨pH, pT, hTH_pos, hT_pos, hqH_eq, hmean_eq, hT_eq, _, _⟩
  have hqH : 1 ≤ pH.qH := by omega
  have hQH_eq : (pQ.q : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH := by
    dsimp only [c, pQ]; simpa [one_mul] using hmean_eq.symm
  have hHT_eq : truncPoissonMean (c.rate * pH.TH) pH.qH = (c.rate : ℝ) * (pT.T : ℝ) := by
    dsimp only [c]; simpa [one_mul, ← hT_eq] using hmean_eq
  have hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) := by rw [hQH_eq]
  have hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) := by
    rw [hHT_eq]; dsimp only [c]; simp
  have hLC_QT : (pQ.q : ℝ) / (c.rate : ℝ) = (pT.T : ℝ) := hLC_QH.trans hLC_HT
  have hr : 0 < c.rate := zero_lt_one
  have hw : 0 < c.linearWaitPenalty := zero_lt_one
  have hrate := thm_WCost_rate_QP_lt_HP_lt_TP hr hw le_rfl hqH hTH_pos hLC_QH hLC_HT
  have hvar := rem_variance_comparison hr hqH hTH_pos hQH_eq hHT_eq
  exact ⟨c, pQ, pH, pT, hr, hw, le_rfl, hqH, hTH_pos, hT_pos, hQH_eq, hHT_eq, hLC_QH, hLC_HT,
    hLC_QT, thm_AOD_QP_lt_HP hr le_rfl hqH hTH_pos hLC_QH, thm_AOD_HP_lt_TP hr hqH hTH_pos hLC_HT,
    hrate.1, hrate.2, hvar.1, hvar.2.1, hvar.2.2, thm_AOSD_QP_lt_TP hr hLC_QT,
    thm_AOSD_HP_lt_TP hr hqH hTH_pos hLC_HT⟩

/-- Joint non-vacuity witness for `thm_HCost_comparison`, `thm_AC_comp`,
`thm_approxWCost_QP_lt_HP_lt_TP`, `rem_quadAC_QP_lt_TP`, and `rem_quadAC_HP_lt_TP`. -/
theorem nonvacuity_thm_AIR_and_AC_comp :
    ∃ (c : WarehouseCostParams) (pQ : QuantityPolicyParams) (pH : HybridPolicyParams)
      (pT : TimePolicyParams),
      0 < c.rate ∧ 0 < c.holdingRate ∧ 0 < c.linearWaitPenalty ∧ 0 < c.quadWaitPenalty ∧
      1 ≤ pQ.n ∧ 1 ≤ pQ.q ∧ (1 < pQ.n ∨ 1 < pQ.q) ∧ 1 ≤ pH.qH ∧ 0 < pH.TH ∧ 0 < pT.T ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH = (pQ.q : ℝ) ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH = (c.rate : ℝ) * (pT.T : ℝ) ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = (pT.T : ℝ) ∧
      (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) ∧
      (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) ∧
      (pH.QH : ℝ) + 1 = (pT.QT : ℝ) + 1 ∧
      ((pH.QH : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ) ∧
      ((pT.QT : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ) ∧
      expectedHoldingCost_QP c pQ < approxHoldingCost_HP c pH ∧
      approxHoldingCost_HP c pH = approxHoldingCost_TP c pT ∧
      AC_QP c pQ < approxAC_HP c pH ∧ approxAC_HP c pH < approxAC_TP c pT ∧
      expectedLinearWaitCost_QP c pQ < approxLinearWaitCost_HP c pH ∧
      approxLinearWaitCost_HP c pH < approxLinearWaitCost_TP c pT ∧
      quadAC_QP c pQ < approxQuadAC_TP c pT ∧
      approxQuadAC_HP c pH < approxQuadAC_TP c pT := by
  let c : WarehouseCostParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pQ : QuantityPolicyParams := ⟨1, 2⟩
  rcases rem_exactfixedleng_compatibility (rate := 1) zero_lt_one (n := 2) (q := 1) (qH := 2)
      (by norm_num) le_rfl (by norm_num) with
    ⟨pH, pT, hTH_pos, hT_pos, hqH_eq, hmean_eq, hT_eq, hLR_H0, hLR_T0⟩
  have hqH : 1 ≤ pH.qH := by omega
  have hnt : 1 < pQ.n ∨ 1 < pQ.q := Or.inl (by norm_num)
  have hmean_Q : truncPoissonMean (c.rate * pH.TH) pH.qH = (pQ.q : ℝ) := by
    dsimp only [c, pQ]; simpa [one_mul] using hmean_eq
  have hmean_T : truncPoissonMean (c.rate * pH.TH) pH.qH = (c.rate : ℝ) * (pT.T : ℝ) := by
    dsimp only [c]; simpa [one_mul, ← hT_eq] using hmean_eq
  have hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) := by rw [hmean_Q]
  have hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) := by
    rw [hmean_T]; dsimp only [c]; simp
  have hLC_QT : (pQ.q : ℝ) / (c.rate : ℝ) = (pT.T : ℝ) := hLC_QH.trans hLC_HT
  have hLR_H : (pH.QH : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) := by
    dsimp only [pQ]; push_cast; simpa using hLR_H0
  have hLR_T : (pT.QT : ℝ) + 1 = (pQ.n : ℝ) * (pQ.q : ℝ) := by
    dsimp only [pQ]; push_cast; simpa using hLR_T0
  have hLR_HT : (pH.QH : ℝ) + 1 = (pT.QT : ℝ) + 1 := hLR_H.trans hLR_T.symm
  have hLR_H_div : ((pH.QH : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ) :=
    by rw [hLR_H]
  have hLR_T_div : ((pT.QT : ℝ) + 1) / (c.rate : ℝ) = ((pQ.n : ℝ) * (pQ.q : ℝ)) / (c.rate : ℝ) :=
    by rw [hLR_T]
  have hr : 0 < c.rate := zero_lt_one
  have hh : 0 < c.holdingRate := zero_lt_one
  have hw : 0 < c.linearWaitPenalty := zero_lt_one
  have hqw : 0 < c.quadWaitPenalty := zero_lt_one
  have hn : 1 ≤ pQ.n := by norm_num
  have hq : 1 ≤ pQ.q := le_rfl
  have hH := thm_HCost_comparison hr hh hn hq hnt hmean_Q hmean_T hLR_H hLR_T
  have hAC := thm_AC_comp hr hh.le hw hn hq hqH hTH_pos hT_pos hLC_QH hLC_HT hLR_H hLR_T
  have hW := thm_approxWCost_QP_lt_HP_lt_TP hr hw hn hq hqH hTH_pos hLC_QH hLC_HT
    hLR_H_div hLR_T_div
  exact ⟨c, pQ, pH, pT, hr, hh, hw, hqw, hn, hq, hnt, hqH, hTH_pos, hT_pos, hmean_Q, hmean_T,
    hLC_QH, hLC_HT, hLC_QT, hLR_H, hLR_T, hLR_HT, hLR_H_div, hLR_T_div, hH.1, hH.2, hAC.1, hAC.2,
    hW.1, hW.2, rem_quadAC_QP_lt_TP hr hh.le hqw hn hq hT_pos hLC_QT hLR_T,
    rem_quadAC_HP_lt_TP hr hqw hqH hTH_pos hT_pos hLC_HT hLR_HT⟩

/-- Joint non-vacuity witness for `thm_transshipment_AC_comp` (`n = 1, q = 1, q_H = 2, Q_H = 0,
Q_T = 0`). -/
theorem nonvacuity_thm_transshipment :
    ∃ (c : WarehouseCostParams) (pQ : QuantityPolicyParams) (pH : HybridPolicyParams)
      (pT : TimePolicyParams),
      0 < c.rate ∧ 0 < c.linearWaitPenalty ∧ pQ.n = 1 ∧ 1 ≤ pQ.q ∧
      1 ≤ pH.qH ∧ pH.qH = 2 ∧ 0 < pH.TH ∧ pH.QH = 0 ∧ 0 < pT.T ∧ pT.QT = 0 ∧
      (pQ.q : ℝ) / (c.rate : ℝ) = truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) ∧
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) ∧
      exactAIR_HP c.rate pH = 0 ∧ expectedHoldingCost_HP c pH = 0 ∧
      exactAIR_TP c.rate pT = 0 ∧ AIR_QP pQ = 0 ∧
      AC_QP c pQ < transshipmentAC_HP c pH ∧
      transshipmentAC_HP c pH < transshipmentAC_TP c pT := by
  let c : WarehouseCostParams := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
  let pQ : QuantityPolicyParams := ⟨1, 1⟩
  rcases rem_exactfixedleng_compatibility (rate := 1) zero_lt_one (n := 1) (q := 1) (qH := 2)
      le_rfl le_rfl (by norm_num) with
    ⟨pH, pT, hTH_pos, hT_pos, hqH_eq, hmean_eq, hT_eq, hLR_H0, hLR_T0⟩
  have hqH : 1 ≤ pH.qH := by omega
  have hQH : pH.QH = 0 := by
    have h1 : (pH.QH : ℝ) + 1 = 1 := by simpa using hLR_H0
    have h0 : (pH.QH : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp h0
  have hQT : pT.QT = 0 := by
    have h1 : (pT.QT : ℝ) + 1 = 1 := by simpa using hLR_T0
    have h0 : (pT.QT : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp h0
  have hLC_QH : (pQ.q : ℝ) / (c.rate : ℝ) =
      truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) := by
    dsimp only [c, pQ]; simpa [one_mul] using hmean_eq.symm
  have hLC_HT : truncPoissonMean (c.rate * pH.TH) pH.qH / (c.rate : ℝ) = (pT.T : ℝ) := by
    dsimp only [c]; simpa [one_mul, ← hT_eq] using hmean_eq
  have hres := thm_transshipment_AC_comp (c := c) zero_lt_one zero_lt_one rfl le_rfl hqH hTH_pos
    hQH hT_pos hQT hLC_QH hLC_HT
  exact ⟨c, pQ, pH, pT, zero_lt_one, zero_lt_one, rfl, le_rfl, hqH, hqH_eq, hTH_pos, hQH,
    hT_pos, hQT, hLC_QH, hLC_HT, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
    hres.2.2.2.2.2⟩

/-! ### Refutation of Literal Eq. (43) (`eq:cross3`) -/

/-- Exact discrepancy between the true truncated Poisson third falling factorial moment
`𝔼[X_{q+1}^{(3)}]` and the unscaled `(q^2 - 1)` tail formula missing the factor `q`. -/
theorem eq_cross3_sub_exact (μ : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    truncPoissonThirdFalling μ (q + 1) -
      (((q : ℝ) ^ 2 - 1) * (poissonMeasure μ).real {x | q + 2 ≤ x} +
        (μ : ℝ) ^ 3 * (poissonMeasure μ).real {x | x ≤ q - 2}) =
      ((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 1) * (poissonMeasure μ).real {x | q + 2 ≤ x} := by
  rw [truncPoissonThirdFalling_eq μ hq]; ring

/-- Strict inequality showing the unscaled `(q^2 - 1)` tail formula is strictly smaller than
`𝔼[X_{q+1}^{(3)}]` for all `μ > 0` and `q ≥ 2`. -/
theorem eq_cross3_lt_of_ge_two {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) ^ 2 - 1) * (poissonMeasure μ).real {x | q + 2 ≤ x} +
      (μ : ℝ) ^ 3 * (poissonMeasure μ).real {x | x ≤ q - 2} <
      truncPoissonThirdFalling μ (q + 1) := by
  have hdiff := eq_cross3_sub_exact μ hq
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos := mul_pos (mul_pos (by linarith : (0 : ℝ) < (q : ℝ) - 1)
    (by nlinarith : (0 : ℝ) < (q : ℝ) ^ 2 - 1)) (poissonMeasure_real_Ici_pos hμ (q + 1))
  linarith

/-- Refutation of the unscaled `(q^2 - 1)` third falling factorial moment identity for all `μ > 0`
and `q ≥ 2`. -/
theorem eq_cross3_false_of_ge_two {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) ^ 2 - 1) * (poissonMeasure μ).real {x | q + 2 ≤ x} +
      (μ : ℝ) ^ 3 * (poissonMeasure μ).real {x | x ≤ q - 2} ≠
      truncPoissonThirdFalling μ (q + 1) :=
  (eq_cross3_lt_of_ge_two hμ hq).ne

end

end Papers.arxiv_2012_02392
