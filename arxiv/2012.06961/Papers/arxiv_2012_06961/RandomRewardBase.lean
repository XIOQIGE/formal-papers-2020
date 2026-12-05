module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.KnownDistribution

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Reward and Consumption Setup and Measurability (Section 6.4)

Defines the conditional expected reward and consumption functions `expectedF` and `expectedG`,
the standing assumption structure `RandomRewardAssumption`, and the random-outcome `IGD(γ)`
transition, state, price, remaining capacity, virtual/executed actions, causality, and
measurability lemmas.

## Main declarations

* Expected functions and assumptions: `expectedF`, `expectedG`, `RandomRewardAssumption`.
* Random-outcome `IGD(γ)` state and actions: `randIgdStep`, `randIgdState`, `randIgdPrice`,
  `randIgdRemCap`, `randIgdVirtualAction`, `randIgdAction`, `randPolicyReward`.
* Causality and measurability: `randIgdPrice_nonneg`, `randIgdRemCap_nonneg`,
  `randIgdRemCap_eq_sub_sum`, `randIgdState_depends_only_on_past`,
  `randIgdPrice_depends_only_on_past`, `randIgdPrice_update_self`, `measurable_randIgdState`,
  `measurable_randIgdPrice`, `measurable_randIgdRemCap`, `measurable_randIgdVirtualAction`,
  `measurable_randIgdAction`.

## Source correspondence

Supports Section 6.4 of `arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Expected Reward/Consumption Functions and Assumptions -/

/-- Conditional expected reward `f̂(x; θ) = E_ξ[fRand(x; θ, ξ)]` under exogenous noise `ν`. -/
noncomputable def expectedF {k : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ) (x : Fin k → ℝ) (θ : Θ) : ℝ :=
  ∫ ξ, fRand x θ ξ ∂ν

lemma expectedF_def {k : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ) :
    expectedF ν fRand = fun x θ ↦ ∫ ξ, fRand x θ ξ ∂ν := by rfl

@[simp]
lemma expectedF_apply {k : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ) (x : Fin k → ℝ) (θ : Θ) :
    expectedF ν fRand x θ = ∫ ξ, fRand x θ ξ ∂ν := by rfl

/-- Conditional expected consumption `ĝ_i(x; θ) = E_ξ[gRand_i(x; θ, ξ)]` under exogenous noise
`ν`. -/
noncomputable def expectedG {k m : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (x : Fin k → ℝ) (θ : Θ) (i : Fin m) : ℝ :=
  ∫ ξ, gRand x θ ξ i ∂ν

lemma expectedG_def {k m : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) :
    expectedG ν gRand = fun x θ i ↦ ∫ ξ, gRand x θ ξ i ∂ν := by rfl

@[simp]
lemma expectedG_apply {k m : ℕ} {Θ Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (x : Fin k → ℝ) (θ : Θ) (i : Fin m) :
    expectedG ν gRand x θ i = ∫ ξ, gRand x θ ξ i ∂ν := by rfl

/-- Standing assumptions for Section 6.4 (random reward and consumption): the expected functions
`(f̂, ĝ)` satisfy `AssumptionOne` (with the metric `ρ` of `\eqref{eqn:distancerandom}`) and
`ZeroActionNonneg`, and the realized functions `(fRand, gRand)` are jointly measurable, bounded,
nonnegative in consumption, vanish in consumption at `x = 0`, nonnegative in reward at `x = 0`,
and satisfy the reward-to-consumption ratio bound `q`. -/
structure RandomRewardAssumption {k m : ℕ} {Θ Ξ : Type*}
    [MetricSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (ν : Measure Ξ) (X : Set (Fin k → ℝ))
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ)
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (q : ℝ) : Prop where
  /-- The expected functions `(f̂, ĝ)` satisfy `AssumptionOne` on `(Θ, ρ)`. -/
  assumptionOne_hat : AssumptionOne X (expectedF ν fRand) (expectedG ν gRand) q
  /-- The expected zero-action reward is nonnegative. -/
  zeroActionNonneg_hat : ZeroActionNonneg (expectedF ν fRand)
  /-- Joint measurability of realized reward `fRand`. -/
  meas_fRand : Measurable (fun p : ((Fin k → ℝ) × Θ) × Ξ ↦ fRand p.1.1 p.1.2 p.2)
  /-- Joint measurability of each coordinate of realized consumption `gRand`. -/
  meas_gRand : ∀ i : Fin m,
    Measurable (fun p : ((Fin k → ℝ) × Θ) × Ξ ↦ gRand p.1.1 p.1.2 p.2 i)
  /-- Realized reward is uniformly bounded in absolute value by `1` on `X`. -/
  abs_fRand_le_one : ∀ x ∈ X, ∀ θ ξ, |fRand x θ ξ| ≤ 1
  /-- Realized resource consumption is nonnegative on `X`. -/
  gRand_nonneg : ∀ x ∈ X, ∀ θ ξ i, 0 ≤ gRand x θ ξ i
  /-- Realized resource consumption is bounded above by `1` on `X`. -/
  gRand_le_one : ∀ x ∈ X, ∀ θ ξ i, gRand x θ ξ i ≤ 1
  /-- The zero action consumes zero of every resource pointwise. -/
  gRand_zero : ∀ θ ξ i, gRand 0 θ ξ i = 0
  /-- The zero action collects nonnegative realized reward. -/
  fRand_zero_nonneg : ∀ θ ξ, 0 ≤ fRand 0 θ ξ
  /-- Realized reward is bounded by `q` times any positive realized consumption. -/
  fRand_le_q_mul_gRand : ∀ x ∈ X, ∀ θ ξ i, 0 < gRand x θ ξ i → fRand x θ ξ ≤ q * gRand x θ ξ i

/-! ### 2. Random-Outcome `IGD(γ)` Execution, Causality, and Measurability -/

/-- One transition step of `IGD(γ)` under stochastic reward and consumption: virtual action
`x̃ = xSel p θ` depends only on `(p, θ)`, while capacity checks and dual updates use the realized
consumption `gRand x̃ θ ξ`. -/
noncomputable def randIgdStep {k m : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (η : ℝ) (γt : Fin m → ℝ)
    (st : (Fin m → ℝ) × (Fin m → ℝ)) (z : Θ × Ξ) : (Fin m → ℝ) × (Fin m → ℝ) := by
  classical
  let xTilde := xSel st.1 z.1
  let xAct := if ∀ i : Fin m, gRand xTilde z.1 z.2 i ≤ st.2 i then xTilde else 0
  let pNext := fun i : Fin m ↦ max (st.1 i + η * (gRand xTilde z.1 z.2 i - γt i)) 0
  let cNext := fun i : Fin m ↦ st.2 i - gRand xAct z.1 z.2 i
  exact (pNext, cNext)

/-- State `(p_n, c_n)` of random-outcome `IGD(γ)` before 0-indexed period `n`. -/
noncomputable def randIgdState {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) :
    ℕ → (Fin T → Θ × Ξ) → (Fin m → ℝ) × (Fin m → ℝ)
  | 0, _ => (0, c)
  | n + 1, H =>
    if hn : n < T then
      randIgdStep gRand xSel (1 / Real.sqrt (T : ℝ)) (γ ⟨n, hn⟩)
        (randIgdState gRand c γ xSel n H) (H ⟨n, hn⟩)
    else
      randIgdState gRand c γ xSel n H

/-- Dual price `p_n` maintained by random-outcome `IGD(γ)` before period `n`. -/
noncomputable def randIgdPrice {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ × Ξ) : Fin m → ℝ :=
  (randIgdState gRand c γ xSel n H).1

lemma randIgdPrice_def {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ × Ξ) :
    randIgdPrice gRand c γ xSel n H = (randIgdState gRand c γ xSel n H).1 := by rfl

/-- Remaining resource capacity `c_n` maintained by random-outcome `IGD(γ)` before period `n`. -/
noncomputable def randIgdRemCap {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ × Ξ) : Fin m → ℝ :=
  (randIgdState gRand c γ xSel n H).2

lemma randIgdRemCap_def {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (n : ℕ) (H : Fin T → Θ × Ξ) :
    randIgdRemCap gRand c γ xSel n H = (randIgdState gRand c γ xSel n H).2 := by rfl

/-- Virtual action `x̃_t = xSel p_t θ_t` chosen at period `t` before observing `ξ_t`. -/
noncomputable def randIgdVirtualAction {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ × Ξ) (t : Fin T) : Fin k → ℝ :=
  xSel (randIgdPrice gRand c γ xSel t.1 H) (H t).1

lemma randIgdVirtualAction_def {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ × Ξ) (t : Fin T) :
    randIgdVirtualAction gRand c γ xSel H t =
      xSel (randIgdPrice gRand c γ xSel t.1 H) (H t).1 := by rfl

/-- Executed action `x_t` of random-outcome `IGD(γ)`: equals `x̃_t` if remaining capacity permits
the realized consumption `gRand x̃_t θ_t ξ_t`, and `0` otherwise. -/
noncomputable def randIgdAction {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ × Ξ) (t : Fin T) : Fin k → ℝ := by
  classical
  exact if ∀ i : Fin m,
      gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ≤
        randIgdRemCap gRand c γ xSel t.1 H i then
    randIgdVirtualAction gRand c γ xSel H t
  else 0

lemma randIgdAction_def {k m T : ℕ} {Θ Ξ : Type*}
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ × Ξ) (t : Fin T) :
    randIgdAction gRand c γ xSel H t =
      if ∀ i : Fin m,
          gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ≤
            randIgdRemCap gRand c γ xSel t.1 H i then
        randIgdVirtualAction gRand c γ xSel H t
      else 0 := by rfl

/-- Total realized reward collected by an action profile `xs` on trajectory `H : Fin T → Θ × Ξ`. -/
def randPolicyReward {k T : ℕ} {Θ Ξ : Type*}
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ) (H : Fin T → Θ × Ξ) (xs : Fin T → Fin k → ℝ) : ℝ :=
  ∑ t : Fin T, fRand (xs t) (H t).1 (H t).2

lemma randPolicyReward_def {k T : ℕ} {Θ Ξ : Type*}
    (fRand : (Fin k → ℝ) → Θ → Ξ → ℝ) (H : Fin T → Θ × Ξ) (xs : Fin T → Fin k → ℝ) :
    randPolicyReward fRand H xs = ∑ t : Fin T, fRand (xs t) (H t).1 (H t).2 := by rfl

section RandIGDBasic

variable {k m T : ℕ} {Θ Ξ : Type*}
  {gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ} {c : Fin m → ℝ}
  {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}

@[simp]
lemma randIgdPrice_zero (H : Fin T → Θ × Ξ) : randIgdPrice gRand c γ xSel 0 H = 0 := by rfl

@[simp]
lemma randIgdRemCap_zero (H : Fin T → Θ × Ξ) : randIgdRemCap gRand c γ xSel 0 H = c := by rfl

lemma randIgdPrice_succ_lt {n : ℕ} (hn : n < T) (H : Fin T → Θ × Ξ) (i : Fin m) :
    randIgdPrice gRand c γ xSel (n + 1) H i =
      max (randIgdPrice gRand c γ xSel n H i + (1 / Real.sqrt (T : ℝ)) *
        (gRand (randIgdVirtualAction gRand c γ xSel H ⟨n, hn⟩)
          (H ⟨n, hn⟩).1 (H ⟨n, hn⟩).2 i - γ ⟨n, hn⟩ i)) 0 := by
  simp only [randIgdPrice, randIgdState, hn, ↓reduceDIte, randIgdStep, randIgdVirtualAction]

lemma randIgdPrice_succ_fin (t : Fin T) (H : Fin T → Θ × Ξ) (i : Fin m) :
    randIgdPrice gRand c γ xSel (t.1 + 1) H i =
      max (randIgdPrice gRand c γ xSel t.1 H i + (1 / Real.sqrt (T : ℝ)) *
        (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i)) 0 :=
  randIgdPrice_succ_lt t.2 H i

lemma randIgdPrice_succ_ge {n : ℕ} (hn : ¬ n < T) (H : Fin T → Θ × Ξ) :
    randIgdPrice gRand c γ xSel (n + 1) H = randIgdPrice gRand c γ xSel n H := by
  simp only [randIgdPrice, randIgdState, hn, ↓reduceDIte]

lemma randIgdRemCap_succ_lt {n : ℕ} (hn : n < T) (H : Fin T → Θ × Ξ) (i : Fin m) :
    randIgdRemCap gRand c γ xSel (n + 1) H i =
      randIgdRemCap gRand c γ xSel n H i -
        gRand (randIgdAction gRand c γ xSel H ⟨n, hn⟩) (H ⟨n, hn⟩).1 (H ⟨n, hn⟩).2 i := by
  classical
  simp only [randIgdRemCap, randIgdState, hn, ↓reduceDIte, randIgdStep, randIgdAction,
    randIgdVirtualAction, randIgdPrice]
  by_cases hcond : ∀ j : Fin m,
      gRand (xSel (randIgdState gRand c γ xSel n H).1 (H ⟨n, hn⟩).1)
        (H ⟨n, hn⟩).1 (H ⟨n, hn⟩).2 j ≤ (randIgdState gRand c γ xSel n H).2 j <;>
    simp only [hcond]

lemma randIgdRemCap_succ_ge {n : ℕ} (hn : ¬ n < T) (H : Fin T → Θ × Ξ) :
    randIgdRemCap gRand c γ xSel (n + 1) H = randIgdRemCap gRand c γ xSel n H := by
  simp only [randIgdRemCap, randIgdState, hn, ↓reduceDIte]

lemma randIgdVirtualAction_mem_X {X : Set (Fin k → ℝ)} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ × Ξ) (t : Fin T) :
    randIgdVirtualAction gRand c γ xSel H t ∈ X :=
  hxSel_mem (randIgdPrice gRand c γ xSel t.1 H) (H t).1

lemma randIgdAction_mem_X {X : Set (Fin k → ℝ)} (h0 : (0 : Fin k → ℝ) ∈ X)
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (H : Fin T → Θ × Ξ) (t : Fin T) :
    randIgdAction gRand c γ xSel H t ∈ X := by
  classical
  dsimp only [randIgdAction]
  split_ifs
  · exact randIgdVirtualAction_mem_X hxSel_mem H t
  · exact h0

/-- Every coordinate of `randIgdPrice` is nonnegative. -/
theorem randIgdPrice_nonneg (n : ℕ) (H : Fin T → Θ × Ξ) (i : Fin m) :
    0 ≤ randIgdPrice gRand c γ xSel n H i := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < T
    · rw [randIgdPrice_succ_lt hn]; exact le_max_right _ _
    · rw [randIgdPrice_succ_ge hn]; exact ih

/-- Remaining capacity stays nonnegative when `c ≥ 0` and `gRand 0 = 0`. -/
theorem randIgdRemCap_nonneg (hc : ∀ i, 0 ≤ c i) (hg0 : ∀ θ ξ i, gRand 0 θ ξ i = 0)
    (n : ℕ) (H : Fin T → Θ × Ξ) (i : Fin m) :
    0 ≤ randIgdRemCap gRand c γ xSel n H i := by
  classical
  induction n with
  | zero => exact hc i
  | succ n ih =>
    by_cases hn : n < T
    · rw [randIgdRemCap_succ_lt hn]
      dsimp only [randIgdAction]
      split_ifs with hcap
      · linarith [hcap i]
      · rw [hg0]; linarith
    · rw [randIgdRemCap_succ_ge hn]; exact ih

/-- Remaining capacity before period `n ≤ T` equals `c` minus cumulative realized consumption. -/
theorem randIgdRemCap_eq_sub_sum {n : ℕ} (hn : n ≤ T) (H : Fin T → Θ × Ξ) (i : Fin m) :
    randIgdRemCap gRand c γ xSel n H i =
      c i - ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        gRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2 i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_lt : n < T := Nat.lt_of_succ_le hn
    rw [randIgdRemCap_succ_lt hn_lt, ih hn_lt.le]
    have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
        insert ⟨n, hn_lt⟩ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hn_lt⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by simp
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

/-- State `(p_n, c_n)` depends only on strictly past observations `H s` (`s.1 < n`). -/
theorem randIgdState_depends_only_on_past (n : ℕ) {H₁ H₂ : Fin T → Θ × Ξ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    randIgdState gRand c γ xSel n H₁ = randIgdState gRand c γ xSel n H₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : randIgdState gRand c γ xSel n H₁ = randIgdState gRand c γ xSel n H₂ :=
      ih fun s hs ↦ hH s (Nat.lt_succ_of_lt hs)
    by_cases hn : n < T
    · have htn : H₁ ⟨n, hn⟩ = H₂ ⟨n, hn⟩ := hH ⟨n, hn⟩ (Nat.lt_succ_self n)
      simp only [randIgdState, hn, ↓reduceDIte, ih', htn]
    · simp only [randIgdState, hn, ↓reduceDIte, ih']

/-- Dual price `p_n` depends only on strictly past observations `H s` (`s.1 < n`). -/
theorem randIgdPrice_depends_only_on_past (n : ℕ) {H₁ H₂ : Fin T → Θ × Ξ}
    (hH : ∀ s : Fin T, s.1 < n → H₁ s = H₂ s) :
    randIgdPrice gRand c γ xSel n H₁ = randIgdPrice gRand c γ xSel n H₂ := by
  simp only [randIgdPrice, randIgdState_depends_only_on_past n hH]

/-- Updating coordinate `t` of `H` leaves `randIgdPrice ... t.1 H` unchanged. -/
theorem randIgdPrice_update_self (t : Fin T) (H : Fin T → Θ × Ξ) (z : Θ × Ξ) :
    randIgdPrice gRand c γ xSel t.1 (Function.update H t z) =
      randIgdPrice gRand c γ xSel t.1 H := by
  classical
  exact randIgdPrice_depends_only_on_past t.1 fun s hs ↦
    Function.update_of_ne (Fin.ne_of_lt hs) z H

end RandIGDBasic

section RandIGDMeasurability

variable {k m T : ℕ} {Θ Ξ : Type*}
  [MetricSpace Θ] [MeasurableSpace Θ] [MeasurableSpace Ξ]
  {ν : Measure Ξ} {X : Set (Fin k → ℝ)}
  {fRand : (Fin k → ℝ) → Θ → Ξ → ℝ}
  {gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ} {q : ℝ}

private lemma measurable_randIgdStep
    (h : RandomRewardAssumption ν X fRand gRand q)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (η : ℝ) (γt : Fin m → ℝ) :
    Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
      randIgdStep gRand xSel η γt qst.1 qst.2) := by
  classical
  have hp_m : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦ qst.1.1) :=
    measurable_fst.comp measurable_fst
  have hc_m : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦ qst.1.2) :=
    measurable_snd.comp measurable_fst
  have hθ_m : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦ qst.2.1) :=
    measurable_fst.comp measurable_snd
  have hξ_m : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦ qst.2.2) :=
    measurable_snd.comp measurable_snd
  have hxT_m : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
      xSel qst.1.1 qst.2.1) :=
    hxSel_meas.comp (hp_m.prodMk hθ_m)
  have hg_m : ∀ i : Fin m, Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
      gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 i) := fun i ↦
    (h.meas_gRand i).comp ((hxT_m.prodMk hθ_m).prodMk hξ_m)
  have hset : MeasurableSet {qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) |
      ∀ i : Fin m, gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 i ≤ qst.1.2 i} := by
    have heq : {qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) |
        ∀ i : Fin m, gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 i ≤ qst.1.2 i} =
        ⋂ i : Fin m, {qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) |
          gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 i ≤ qst.1.2 i} := by ext qst; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hg_m i) ((measurable_pi_apply i).comp hc_m)
  have hpNext : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
      fun i : Fin m ↦ max (qst.1.1 i + η * (gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 i - γt i))
        0) :=
    Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).comp hp_m).add
        (measurable_const.mul ((hg_m i).sub measurable_const))).max measurable_const
  have hcNext : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
      fun i : Fin m ↦
        qst.1.2 i - gRand (if ∀ j : Fin m, gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 j ≤
          qst.1.2 j then xSel qst.1.1 qst.2.1 else 0) qst.2.1 qst.2.2 i) := by
    have hxA : Measurable (fun qst : ((Fin m → ℝ) × (Fin m → ℝ)) × (Θ × Ξ) ↦
        if ∀ j : Fin m, gRand (xSel qst.1.1 qst.2.1) qst.2.1 qst.2.2 j ≤ qst.1.2 j then
          xSel qst.1.1 qst.2.1 else 0) :=
      Measurable.ite hset hxT_m measurable_const
    exact Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp hc_m).sub
        ((h.meas_gRand i).comp ((hxA.prodMk hθ_m).prodMk hξ_m))
  exact hpNext.prodMk hcNext

/-- Measurability of `randIgdState gRand c γ xSel n`. -/
theorem measurable_randIgdState
    (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (n : ℕ) :
    Measurable (randIgdState gRand c γ xSel n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hn : n < T
    · have hfun : randIgdState gRand c γ xSel (n + 1) = fun H ↦
          randIgdStep gRand xSel (1 / Real.sqrt (T : ℝ)) (γ ⟨n, hn⟩)
            (randIgdState gRand c γ xSel n H) (H ⟨n, hn⟩) := by
        ext H <;> simp [randIgdState, hn]
      rw [hfun]
      exact (measurable_randIgdStep h hxSel_meas (1 / Real.sqrt (T : ℝ)) (γ ⟨n, hn⟩)).comp
        (ih.prodMk (measurable_pi_apply ⟨n, hn⟩))
    · have hfun : randIgdState gRand c γ xSel (n + 1) = randIgdState gRand c γ xSel n := by
        ext H <;> simp [randIgdState, hn]
      rw [hfun]
      exact ih

/-- Measurability of `randIgdPrice gRand c γ xSel n`. -/
theorem measurable_randIgdPrice
    (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (n : ℕ) :
    Measurable (randIgdPrice gRand c γ xSel n) :=
  measurable_fst.comp (measurable_randIgdState h c γ hxSel_meas n)

/-- Measurability of `randIgdRemCap gRand c γ xSel n`. -/
theorem measurable_randIgdRemCap
    (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (n : ℕ) :
    Measurable (randIgdRemCap gRand c γ xSel n) :=
  measurable_snd.comp (measurable_randIgdState h c γ hxSel_meas n)

/-- Measurability of `H ↦ randIgdVirtualAction gRand c γ xSel H t`. -/
theorem measurable_randIgdVirtualAction
    (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (t : Fin T) :
    Measurable (fun H ↦ randIgdVirtualAction gRand c γ xSel H t) :=
  hxSel_meas.comp
    ((measurable_randIgdPrice h c γ hxSel_meas t.1).prodMk
      (measurable_fst.comp (measurable_pi_apply t)))

/-- Measurability of `H ↦ randIgdAction gRand c γ xSel H t`. -/
theorem measurable_randIgdAction
    (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel)) (t : Fin T) :
    Measurable (fun H ↦ randIgdAction gRand c γ xSel H t) := by
  classical
  have hxT := measurable_randIgdVirtualAction h c γ hxSel_meas t
  have hcr := measurable_randIgdRemCap h c γ hxSel_meas t.1
  have hθ : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hξ : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).2) :=
    measurable_snd.comp (measurable_pi_apply t)
  have hgT : ∀ i : Fin m,
      Measurable (fun H : Fin T → Θ × Ξ ↦
        gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) := fun i ↦
    (h.meas_gRand i).comp ((hxT.prodMk hθ).prodMk hξ)
  have hset : MeasurableSet {H : Fin T → Θ × Ξ | ∀ i : Fin m,
      gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ≤
        randIgdRemCap gRand c γ xSel t.1 H i} := by
    have heq : {H : Fin T → Θ × Ξ | ∀ i : Fin m,
        gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ≤
          randIgdRemCap gRand c γ xSel t.1 H i} =
        ⋂ i : Fin m, {H : Fin T → Θ × Ξ |
          gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i ≤
            randIgdRemCap gRand c γ xSel t.1 H i} := by ext H; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (hgT i) ((measurable_pi_apply i).comp hcr)
  exact Measurable.ite hset hxT measurable_const

end RandIGDMeasurability

end Papers.arxiv_2012_06961
