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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Renewal.Count

/-!
# Shared Definitions for Hybrid Shipment Consolidation (`arXiv:2012.02392`)

Core data structures and canonical definitions for the integrated inventory replenishment and
outbound shipment consolidation models under hybrid (`HP`), quantity-based (`QP`), and time-based
(`TP`) policies from Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `HybridPolicyParams`, `QuantityPolicyParams`, `TimePolicyParams`, `WarehouseCostParams`:
  policy parameters `(q_H, T_H, Q_H)`, `(q, n)`, `(T, Q_T)` and cost parameters
  `(λ, A_R, c_R, h, A_D, c_D, ω, ω')`.
* `truncPoissonFallingMoment`, `truncPoissonMean`, `truncPoissonSecondFalling`,
  `truncPoissonThirdFalling`, `truncPoissonVar`: falling factorial moments and variance of
  truncated Poisson random variables `X_q = min(X, q)` for `X ~ Poisson(μ)`.
* `condPoissonMean`, `condPoissonVar`: conditional expectation and variance of `X ~ Poisson(μ)`
  given `X ∈ A` for `A ⊆ ℕ`.
* `demandCount`, `firstHittingTime`, `hybridCycleLength`, `cumLinearDelay`, `hybridLinearDelay`,
  `hybridSquaredDelay`, `demandFiltration`: Poisson demand process, stopping times, cumulative
  linear and squared delay, and natural filtration.
* `AOD_HP`, `AOD_QP`, `AOD_TP`, `AOSD_HP`, `AOSD_QP`, `AOSD_TP`, `approxAIR_HP`, `AIR_QP`,
  `approxAIR_TP`, `approxAC_HP`, `AC_QP`, `approxAC_TP`: performance and average cost metrics.

## Source correspondence

* Policy and cost definitions (`main.tex:236–285`, `main.tex:591–690`, Tables 1–2 `t1`, `t2`).
* `condPoissonMean`, `condPoissonVar`: Lemma 5 (`lem:var`, `main.tex:717–724`, `992–1001`).
* `cumLinearDelay`, `demandFiltration`: Lemma 2 (`lem:martin`, `main.tex:499–507`, `917–936`).
* `hybridSquaredDelay`: `squareddelay` (`main.tex:537`), Appendix A.1 (`main.tex:862–869`).
* `AOD_HP`, `AOD_TP`, `AOD_QP`: Eqs. (1) `aod-1`, (22) `AOD_HP`, (31) `AODAIR_TP`, (33)
  `AODAIR_QP`, Table 2 `t2`.
* `AOSD_HP`, `AOSD_QP`, `AOSD_TP`: Eqs. (2) `aosd-1`, (26) `AOSD_HP`, (27) `AOSD_QP and TP`,
  Table 2 `t2`.
* `approxAIR_HP`, `AIR_QP`, `approxAIR_TP`, `approxAC_HP`, `AC_QP`, `approxAC_TP`: Eqs. (3)
  `air-1`, (18) `apprAIR_HP`, (28) `eq:objectiveofHP`, (29)–(33), Tables 1–2 `t1`, `t2`.

## Formalization Notes

None in these shared definitions; discrepancies proved in companion modules are documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2012_02392

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

@[expose] public section

/-- Decision variables for the hybrid shipment consolidation policy (`HP`): dispatch target
quantity `qH`, maximum consolidation time `TH`, and order-up-to inventory level `QH`. -/
structure HybridPolicyParams where
  /-- Target dispatch quantity threshold `q_H`. -/
  qH : ℕ
  /-- Maximum consolidation cycle time threshold `T_H`. -/
  TH : ℝ≥0
  /-- Base-stock order-up-to level `Q_H`. -/
  QH : ℕ

/-- Decision variables for the quantity-based consolidation policy (`QP`): target dispatch
quantity `q` and number of consolidation cycles `n` per replenishment cycle. -/
structure QuantityPolicyParams where
  /-- Target dispatch quantity `q`. -/
  q : ℕ
  /-- Number of consolidation cycles `n` per replenishment cycle (`Q_Q = (n - 1) q`). -/
  n : ℕ

/-- Decision variables for the time-based consolidation policy (`TP`): periodic dispatch interval
`T` and order-up-to inventory level `QT`. -/
structure TimePolicyParams where
  /-- Fixed consolidation cycle length `T`. -/
  T : ℝ≥0
  /-- Base-stock order-up-to level `Q_T`. -/
  QT : ℕ

/-- Cost and demand parameters of the distribution warehouse: Poisson demand rate `rate` (`λ`),
fixed and per-unit inbound replenishment costs `fixedReplenish` (`A_R`) and `unitReplenish`
(`c_R`), inventory holding cost `holdingRate` (`h`), fixed and per-unit outbound dispatch costs
`fixedDispatch` (`A_D`) and `unitDispatch` (`c_D`), linear waiting penalty `linearWaitPenalty`
(`ω`), and quadratic waiting penalty `quadWaitPenalty` (`ω'`). -/
structure WarehouseCostParams where
  /-- Aggregate Poisson customer arrival rate `λ`. -/
  rate : ℝ≥0
  /-- Fixed inbound replenishment cost `A_R`. -/
  fixedReplenish : ℝ
  /-- Per-unit inbound replenishment cost `c_R`. -/
  unitReplenish : ℝ
  /-- Per-unit per-time-unit inventory holding cost `h`. -/
  holdingRate : ℝ
  /-- Fixed outbound dispatch cost `A_D`. -/
  fixedDispatch : ℝ
  /-- Per-unit outbound dispatch cost `c_D`. -/
  unitDispatch : ℝ
  /-- Linear customer waiting penalty `ω` per unit per time unit. -/
  linearWaitPenalty : ℝ
  /-- Quadratic customer waiting penalty `ω'` per unit per squared time unit. -/
  quadWaitPenalty : ℝ

/-- Expected `k`-th falling factorial moment `𝔼[X_q^{(k)}] = 𝔼[X_q (X_q - 1) ⋯ (X_q - k + 1)]`
of the truncated Poisson variable `X_q = min(X, q)` where `X ~ Poisson(μ)`. -/
noncomputable def truncPoissonFallingMoment (μ : ℝ≥0) (q k : ℕ) : ℝ :=
  ∫ x : ℕ, (Nat.descFactorial (min x q) k : ℝ) ∂poissonMeasure μ

theorem truncPoissonFallingMoment_def (μ : ℝ≥0) (q k : ℕ) :
    truncPoissonFallingMoment μ q k =
      ∫ x : ℕ, (Nat.descFactorial (min x q) k : ℝ) ∂poissonMeasure μ :=
  rfl

/-- Mean `𝔼[X_q]` of a truncated Poisson random variable `X_q = min(X, q)` with `X ~ Poisson(μ)`. -/
noncomputable def truncPoissonMean (μ : ℝ≥0) (q : ℕ) : ℝ :=
  truncPoissonFallingMoment μ q 1

theorem truncPoissonMean_def (μ : ℝ≥0) (q : ℕ) :
    truncPoissonMean μ q = truncPoissonFallingMoment μ q 1 :=
  rfl

/-- Second falling factorial moment `𝔼[X_q (X_q - 1)]` of `X_q = min(X, q)` with
`X ~ Poisson(μ)`. -/
noncomputable def truncPoissonSecondFalling (μ : ℝ≥0) (q : ℕ) : ℝ :=
  truncPoissonFallingMoment μ q 2

theorem truncPoissonSecondFalling_def (μ : ℝ≥0) (q : ℕ) :
    truncPoissonSecondFalling μ q = truncPoissonFallingMoment μ q 2 :=
  rfl

/-- Third falling factorial moment `𝔼[X_q (X_q - 1) (X_q - 2)]` of `X_q = min(X, q)` with
`X ~ Poisson(μ)`. -/
noncomputable def truncPoissonThirdFalling (μ : ℝ≥0) (q : ℕ) : ℝ :=
  truncPoissonFallingMoment μ q 3

theorem truncPoissonThirdFalling_def (μ : ℝ≥0) (q : ℕ) :
    truncPoissonThirdFalling μ q = truncPoissonFallingMoment μ q 3 :=
  rfl

/-- Variance `Var(X_q)` of a truncated Poisson random variable `X_q = min(X, q)` with
`X ~ Poisson(μ)`. -/
noncomputable def truncPoissonVar (μ : ℝ≥0) (q : ℕ) : ℝ :=
  ∫ x : ℕ, ((min x q : ℝ) - truncPoissonMean μ q) ^ 2 ∂poissonMeasure μ

theorem truncPoissonVar_def (μ : ℝ≥0) (q : ℕ) :
    truncPoissonVar μ q =
      ∫ x : ℕ, ((min x q : ℝ) - truncPoissonMean μ q) ^ 2 ∂poissonMeasure μ :=
  rfl

/-- Conditional expectation `𝔼[X | X ∈ A]` for `X ~ Poisson(μ)` and `A ⊆ ℕ`, expressed via
normalized Poisson weights `μ^x / x!`. -/
noncomputable def condPoissonMean (A : Set ℕ) (μ : ℝ≥0) : ℝ :=
  (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (n : ℝ) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x) /
    (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x)

theorem condPoissonMean_def (A : Set ℕ) (μ : ℝ≥0) :
    condPoissonMean A μ =
      (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (n : ℝ) * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x) /
        (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x) :=
  rfl

/-- Conditional variance `Var(X | X ∈ A)` for `X ~ Poisson(μ)` and `A ⊆ ℕ`. -/
noncomputable def condPoissonVar (A : Set ℕ) (μ : ℝ≥0) : ℝ :=
  ((∑' x : ℕ,
      A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 2 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x) /
    (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x)) -
    (condPoissonMean A μ) ^ 2

theorem condPoissonVar_def (A : Set ℕ) (μ : ℝ≥0) :
    condPoissonVar A μ =
      ((∑' x : ℕ,
          A.indicator (fun n : ℕ ↦ (n : ℝ) ^ 2 * (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x) /
        (∑' x : ℕ, A.indicator (fun n : ℕ ↦ (μ : ℝ) ^ n / (Nat.factorial n : ℝ)) x)) -
        (condPoissonMean A μ) ^ 2 :=
  rfl

/-- Aggregate customer demand counting process `N(t)` built from inter-arrival times `T_arr`. -/
noncomputable def demandCount {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  TauCeti.Probability.renewalCountNat T_arr t ω

theorem demandCount_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    demandCount T_arr t ω = TauCeti.Probability.renewalCountNat T_arr t ω :=
  rfl

/-- First hitting time `τ_q` of demand level `q` with respect to `N(t)`. -/
def firstHittingTime {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (q : ℕ) (ω : Ω) : ℝ≥0 :=
  TauCeti.Probability.arrival T_arr q ω

theorem firstHittingTime_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (q : ℕ) (ω : Ω) :
    firstHittingTime T_arr q ω = TauCeti.Probability.arrival T_arr q ω :=
  rfl

/-- Hybrid shipment consolidation cycle length `τ_{q_H} ∧ T_H`. -/
def hybridCycleLength {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (firstHittingTime T_arr qH ω) TH

theorem hybridCycleLength_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridCycleLength T_arr qH TH ω = min (firstHittingTime T_arr qH ω) TH :=
  rfl

/-- Cumulative linear customer waiting time `W(t) = ∫_0^t N(u) du`. -/
noncomputable def cumLinearDelay {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, (demandCount T_arr u.toNNReal ω : ℝ)

theorem cumLinearDelay_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    cumLinearDelay T_arr t ω = ∫ u in (0 : ℝ)..t, (demandCount T_arr u.toNNReal ω : ℝ) :=
  rfl

/-- Cumulative linear customer delay `W_{HP} = W(τ_{q_H} ∧ T_H)` in a hybrid consolidation
cycle. -/
noncomputable def hybridLinearDelay {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) : ℝ :=
  cumLinearDelay T_arr (hybridCycleLength T_arr qH TH ω : ℝ) ω

theorem hybridLinearDelay_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridLinearDelay T_arr qH TH ω =
      cumLinearDelay T_arr (hybridCycleLength T_arr qH TH ω : ℝ) ω :=
  rfl

/-- Cumulative squared customer delay
`W'_{HP} = ∑_{k < N(τ_{q_H} ∧ T_H)} (τ_{q_H} ∧ T_H - τ_{k+1})^2` in a hybrid consolidation cycle. -/
noncomputable def hybridSquaredDelay {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
    ((hybridCycleLength T_arr qH TH ω : ℝ) - (firstHittingTime T_arr (k + 1) ω : ℝ)) ^ 2

theorem hybridSquaredDelay_def {Ω : Type*} (T_arr : ℕ → Ω → ℝ≥0) (qH : ℕ) (TH : ℝ≥0) (ω : Ω) :
    hybridSquaredDelay T_arr qH TH ω =
      ∑ k ∈ Finset.range (demandCount T_arr (hybridCycleLength T_arr qH TH ω) ω),
        ((hybridCycleLength T_arr qH TH ω : ℝ) - (firstHittingTime T_arr (k + 1) ω : ℝ)) ^ 2 :=
  rfl

/-- Natural filtration `{𝒢_t}_{t ≥ 0}` generated by `{N(s) : 0 ≤ s ≤ t}`. -/
noncomputable def demandFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] (T_arr : ℕ → Ω → ℝ≥0)
    (hT : ∀ n, Measurable (T_arr n)) : Filtration ℝ≥0 mΩ where
  seq t := ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (demandCount T_arr s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs ↦ hs.trans hst
  le' _ := iSup₂_le fun s _ ↦
    (TauCeti.Probability.measurable_renewalCountNat hT s).comap_le

theorem demandFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (T_arr : ℕ → Ω → ℝ≥0)
    (hT : ∀ n, Measurable (T_arr n)) (t : ℝ≥0) :
    demandFiltration T_arr hT t =
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (demandCount T_arr s) inferInstance :=
  rfl

/-- Average Order Delay `AOD_{HP} = (𝔼[X_{q_H}^{(2)}] / (2 λ)) / 𝔼[X_{q_H}]` where
`X ~ Poisson(λ T_H)` under a hybrid policy. -/
noncomputable def AOD_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  (truncPoissonSecondFalling (rate * p.TH) p.qH / (2 * (rate : ℝ))) /
    truncPoissonMean (rate * p.TH) p.qH

theorem AOD_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    AOD_HP rate p =
      (truncPoissonSecondFalling (rate * p.TH) p.qH / (2 * (rate : ℝ))) /
        truncPoissonMean (rate * p.TH) p.qH :=
  rfl

/-- Average Order Delay `AOD_{QP} = (q - 1) / (2 λ)` under a quantity-based policy. -/
noncomputable def AOD_QP (rate : ℝ≥0) (p : QuantityPolicyParams) : ℝ :=
  ((p.q : ℝ) - 1) / (2 * (rate : ℝ))

theorem AOD_QP_def (rate : ℝ≥0) (p : QuantityPolicyParams) :
    AOD_QP rate p = ((p.q : ℝ) - 1) / (2 * (rate : ℝ)) :=
  rfl

/-- Average Order Delay `AOD_{TP} = T / 2` under a time-based policy. -/
noncomputable def AOD_TP (p : TimePolicyParams) : ℝ :=
  (p.T : ℝ) / 2

theorem AOD_TP_def (p : TimePolicyParams) :
    AOD_TP p = (p.T : ℝ) / 2 :=
  rfl

/-- Average Order Squared Delay `AOSD_{HP} = (𝔼[X_{q_H + 1}^{(3)}] / (3 λ^2)) / 𝔼[X_{q_H}]` where
`X ~ Poisson(λ T_H)` under a hybrid policy. -/
noncomputable def AOSD_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  (truncPoissonThirdFalling (rate * p.TH) (p.qH + 1) / (3 * (rate : ℝ) ^ 2)) /
    truncPoissonMean (rate * p.TH) p.qH

theorem AOSD_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    AOSD_HP rate p =
      (truncPoissonThirdFalling (rate * p.TH) (p.qH + 1) / (3 * (rate : ℝ) ^ 2)) /
        truncPoissonMean (rate * p.TH) p.qH :=
  rfl

/-- Average Order Squared Delay `AOSD_{QP} = (q^2 - 1) / (3 λ^2)` under a quantity-based
policy. -/
noncomputable def AOSD_QP (rate : ℝ≥0) (p : QuantityPolicyParams) : ℝ :=
  ((p.q : ℝ) ^ 2 - 1) / (3 * (rate : ℝ) ^ 2)

theorem AOSD_QP_def (rate : ℝ≥0) (p : QuantityPolicyParams) :
    AOSD_QP rate p = ((p.q : ℝ) ^ 2 - 1) / (3 * (rate : ℝ) ^ 2) :=
  rfl

/-- Average Order Squared Delay `AOSD_{TP} = T^2 / 3` under a time-based policy. -/
noncomputable def AOSD_TP (p : TimePolicyParams) : ℝ :=
  (p.T : ℝ) ^ 2 / 3

theorem AOSD_TP_def (p : TimePolicyParams) :
    AOSD_TP p = (p.T : ℝ) ^ 2 / 3 :=
  rfl

/-- Continuous-`K_H` approximate Average Inventory Rate
`AIR_{HP} = Q_H (2 𝔼[X_{q_H}] + Q_H + 1) / (2 (Q_H + 1))` where `X ~ Poisson(λ T_H)`. -/
noncomputable def approxAIR_HP (rate : ℝ≥0) (p : HybridPolicyParams) : ℝ :=
  (p.QH : ℝ) * (2 * truncPoissonMean (rate * p.TH) p.qH + (p.QH : ℝ) + 1) /
    (2 * ((p.QH : ℝ) + 1))

theorem approxAIR_HP_def (rate : ℝ≥0) (p : HybridPolicyParams) :
    approxAIR_HP rate p =
      (p.QH : ℝ) * (2 * truncPoissonMean (rate * p.TH) p.qH + (p.QH : ℝ) + 1) /
        (2 * ((p.QH : ℝ) + 1)) :=
  rfl

/-- Exact Average Inventory Rate `AIR_{QP} = (n - 1) q / 2` under a quantity-based policy. -/
noncomputable def AIR_QP (p : QuantityPolicyParams) : ℝ :=
  ((p.n : ℝ) - 1) * (p.q : ℝ) / 2

theorem AIR_QP_def (p : QuantityPolicyParams) :
    AIR_QP p = ((p.n : ℝ) - 1) * (p.q : ℝ) / 2 :=
  rfl

/-- Continuous-`K_T` approximate Average Inventory Rate
`AIR_{TP} = Q_T (2 λ T + Q_T + 1) / (2 (Q_T + 1))` under a time-based policy. -/
noncomputable def approxAIR_TP (rate : ℝ≥0) (p : TimePolicyParams) : ℝ :=
  (p.QT : ℝ) * (2 * (rate : ℝ) * (p.T : ℝ) + (p.QT : ℝ) + 1) / (2 * ((p.QT : ℝ) + 1))

theorem approxAIR_TP_def (rate : ℝ≥0) (p : TimePolicyParams) :
    approxAIR_TP rate p =
      (p.QT : ℝ) * (2 * (rate : ℝ) * (p.T : ℝ) + (p.QT : ℝ) + 1) / (2 * ((p.QT : ℝ) + 1)) :=
  rfl

/-- Continuous-`K_H` approximate long-run average cost rate `AC_{HP}` in the linear delay penalty
case. -/
noncomputable def approxAC_HP (c : WarehouseCostParams) (p : HybridPolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.QH : ℝ) + 1) +
    (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
    c.holdingRate * approxAIR_HP c.rate p +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p

theorem approxAC_HP_def (c : WarehouseCostParams) (p : HybridPolicyParams) :
    approxAC_HP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.QH : ℝ) + 1) +
        (c.rate : ℝ) * c.fixedDispatch / truncPoissonMean (c.rate * p.TH) p.qH +
        c.holdingRate * approxAIR_HP c.rate p +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_HP c.rate p :=
  rfl

/-- Exact long-run average cost rate `AC_{QP}` in the linear delay penalty case. -/
noncomputable def AC_QP (c : WarehouseCostParams) (p : QuantityPolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.n : ℝ) * (p.q : ℝ)) +
    (c.rate : ℝ) * c.fixedDispatch / (p.q : ℝ) +
    c.holdingRate * AIR_QP p +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_QP c.rate p

theorem AC_QP_def (c : WarehouseCostParams) (p : QuantityPolicyParams) :
    AC_QP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.n : ℝ) * (p.q : ℝ)) +
        (c.rate : ℝ) * c.fixedDispatch / (p.q : ℝ) +
        c.holdingRate * AIR_QP p +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_QP c.rate p :=
  rfl

/-- Continuous-`K_T` approximate long-run average cost rate `AC_{TP}` in the linear delay penalty
case. -/
noncomputable def approxAC_TP (c : WarehouseCostParams) (p : TimePolicyParams) : ℝ :=
  (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
    (c.rate : ℝ) * c.fixedReplenish / ((p.QT : ℝ) + 1) +
    c.fixedDispatch / (p.T : ℝ) +
    c.holdingRate * approxAIR_TP c.rate p +
    c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p

theorem approxAC_TP_def (c : WarehouseCostParams) (p : TimePolicyParams) :
    approxAC_TP c p =
      (c.rate : ℝ) * (c.unitReplenish + c.unitDispatch) +
        (c.rate : ℝ) * c.fixedReplenish / ((p.QT : ℝ) + 1) +
        c.fixedDispatch / (p.T : ℝ) +
        c.holdingRate * approxAIR_TP c.rate p +
        c.linearWaitPenalty * (c.rate : ℝ) * AOD_TP p :=
  rfl

end

end Papers.arxiv_2012_02392
