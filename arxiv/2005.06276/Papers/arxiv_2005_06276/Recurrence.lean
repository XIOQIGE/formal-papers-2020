/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Peng, Weiyu Li, Qing Ling,
   "Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying
   Networks", arXiv:2005.06276, https://arxiv.org/abs/2005.06276. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_06276.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Step-Size Recurrence, Stochastic Disintegration, and Edge-Frequency Limits

Reusable analytic and probabilistic machinery for the convergence theorems of Peng, Li, and Ling
(`arXiv:2005.06276`), proved under standard Lean axioms.

## Main declarations

* Step-size parameters and switching threshold: `stepAlphaUnder_pos`, `stepAlphaUnder_le`,
  `stepEta_le`, `stepEta_mul_stepAlphaUnder_lt_one`, `exists_min_thresholdK0`, `stepSize_pos`,
  `stepSize_le_alphaUnder`, `stepSize_le_div`, `stepSize_eq_alphaUnder_of_lt`,
  `stepSize_eq_div_of_ge`, `eta_mul_stepSize_lt_one`.
* Scalar recurrence bounds (geometric and sublinear phases): `recurrence_geometric_phase_tight`,
  `recurrence_geometric_phase`, `recurrence_sublinear_phase`.
* Stochastic independence, Fubini disintegration, and $L^2$ propagation:
  `stronglyMeasurable_meanGrad`, `integrable_noise_norm_sq_and_le`,
  `integrable_inner_noise_and_eq_zero`, `memLp_two_of_norm_sq_integrable`,
  `integrable_norm_sq_of_memLp_two`, `integrable_norm_sq_add_le`, `integrable_norm_sq_sub_le`,
  `integrable_norm_sq_smul`, `integrable_norm_sq_finset_sum`, `integrable_norm_sq_of_le_const`.
* Time-varying edge-frequency scenarios and empirical graph limits: `remark1_random_edges`,
  `remark1_periodic_network`, `remark1_quasi_periodic_network`,
  `remark1_quasi_periodic_network_of_all_spans`, `tendsto_empEdgeFreq_of_isEmpiricalGraphLimit`.

## Source correspondence

From `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17):

* Section 2.2 (Remark 1 (i)–(iii) and Assumption 2): edge appearance frequency limits for random,
  periodic, quasi-periodic, and empirically convergent graph sequences.
* Appendix B Step 3 (Eqs. (B.17)–(B.23)): step-size threshold `k₀`, geometric phase bound
  (Eq. (10), Eq. (14)), and sublinear phase induction (Eq. (11), Eq. (15)).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2005_06276

/-! ### Part 1: Step-size parameters and threshold `k₀` -/

section StepSizeParameters

/-- The step-size cap `stepAlphaUnder u L` is strictly positive when `u` and `L` are positive. -/
theorem stepAlphaUnder_pos {α : Type*} [Fintype α] [Nonempty α] {u L : α → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i) : 0 < stepAlphaUnder u L := by
  rw [stepAlphaUnder_def, Finset.lt_inf'_iff]
  intro i _
  have hui := hu i
  have hLi := hL i
  positivity

/-- For every agent `i`, `stepAlphaUnder u L ≤ 1 / (4 * (u i + L i))`. -/
theorem stepAlphaUnder_le {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) (i : α) :
    stepAlphaUnder u L ≤ 1 / (4 * (u i + L i)) := by
  rw [stepAlphaUnder_def]
  exact Finset.inf'_le (f := fun j ↦ 1 / (4 * (u j + L j))) (Finset.mem_univ i)

/-- For every agent `i`, `stepEta u L eps ≤ 2 * u i * L i / (u i + L i) - eps`. -/
theorem stepEta_le {α : Type*} [Fintype α] [Nonempty α] (u L : α → ℝ) (eps : ℝ) (i : α) :
    stepEta u L eps ≤ 2 * u i * L i / (u i + L i) - eps := by
  rw [stepEta_def]
  exact sub_le_sub_right
    (Finset.inf'_le (f := fun j ↦ 2 * u j * L j / (u j + L j)) (Finset.mem_univ i)) eps

/-- Whenever `0 < stepEta u L eps` and `0 ≤ eps`, `stepEta u L eps * stepAlphaUnder u L` is
strictly positive and bounded above by `1 / 8` (hence `< 1`). -/
theorem stepEta_mul_stepAlphaUnder_lt_one {α : Type*} [Fintype α] [Nonempty α]
    {u L : α → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i) {eps : ℝ} (heps : 0 ≤ eps)
    (heta : 0 < stepEta u L eps) :
    0 < stepEta u L eps * stepAlphaUnder u L ∧
      stepEta u L eps * stepAlphaUnder u L ≤ 1 / 8 ∧
      stepEta u L eps * stepAlphaUnder u L < 1 := by
  have hαpos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  obtain ⟨i⟩ := ‹Nonempty α›
  have hui : 0 < u i := hu i
  have hLi : 0 < L i := hL i
  have hsum : 0 < u i + L i := add_pos hui hLi
  have hηle : stepEta u L eps ≤ 2 * u i * L i / (u i + L i) := by linarith [stepEta_le u L eps i]
  have hfrac : (2 * u i * L i / (u i + L i)) * (1 / (4 * (u i + L i))) ≤ 1 / 8 := by
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    nlinarith [sq_nonneg (u i - L i)]
  have hle : stepEta u L eps * stepAlphaUnder u L ≤ 1 / 8 :=
    (mul_le_mul hηle (stepAlphaUnder_le u L i) hαpos.le (by positivity)).trans hfrac
  exact ⟨mul_pos heta hαpos, hle, by linarith⟩

/-- There exists a unique smallest natural number `k₀` where `alphaOver / (k₀ + 1) ≤ alphaUnder`.
-/
theorem exists_min_thresholdK0 {alphaUnder : ℝ} (hαU : 0 < alphaUnder) (alphaOver : ℝ) :
    ∃! k₀ : ℕ, alphaOver / ((k₀ : ℝ) + 1) ≤ alphaUnder ∧
      ∀ k < k₀, alphaUnder < alphaOver / ((k : ℝ) + 1) := by
  classical
  have hex : ∃ k : ℕ, alphaOver / ((k : ℝ) + 1) ≤ alphaUnder := by
    obtain ⟨N, hN⟩ := exists_nat_gt (alphaOver / alphaUnder)
    refine ⟨N, ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have hlt : alphaOver < (N : ℝ) * alphaUnder := (div_lt_iff₀ hαU).mp hN
    linarith
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun k hk ↦ ?_⟩, fun k₁ ⟨h1_le, h1_min⟩ ↦ ?_⟩
  · exact lt_of_not_ge (Nat.find_min hex hk)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt_of_ge h1_le (lt_of_not_ge (Nat.find_min hex hlt))
    · exact not_lt_of_ge (Nat.find_spec hex) (h1_min (Nat.find hex) hgt)

/-- Every step size `stepSize alphaUnder alphaOver k` is strictly positive when both bounds are. -/
theorem stepSize_pos {alphaUnder alphaOver : ℝ} (hαU : 0 < alphaUnder) (hαO : 0 < alphaOver)
    (k : ℕ) : 0 < stepSize alphaUnder alphaOver k := by
  rw [stepSize_def]
  exact lt_min hαU (div_pos hαO (by positivity))

/-- Every step size is bounded above by `alphaUnder`. -/
theorem stepSize_le_alphaUnder (alphaUnder alphaOver : ℝ) (k : ℕ) :
    stepSize alphaUnder alphaOver k ≤ alphaUnder := by
  rw [stepSize_def]
  exact min_le_left _ _

/-- Every step size is bounded above by `alphaOver / (k + 1)`. -/
theorem stepSize_le_div (alphaUnder alphaOver : ℝ) (k : ℕ) :
    stepSize alphaUnder alphaOver k ≤ alphaOver / ((k : ℝ) + 1) := by
  rw [stepSize_def]
  exact min_le_right _ _

/-- Before the threshold `k₀`, the step size equals `alphaUnder`. -/
theorem stepSize_eq_alphaUnder_of_lt {alphaUnder alphaOver : ℝ} {k₀ k : ℕ}
    (hk₀_min : ∀ j < k₀, alphaUnder < alphaOver / ((j : ℝ) + 1)) (hk : k < k₀) :
    stepSize alphaUnder alphaOver k = alphaUnder := by
  rw [stepSize_def]
  exact min_eq_left (hk₀_min k hk).le

/-- From the threshold `k₀` onwards, the step size equals `alphaOver / (k + 1)`. -/
theorem stepSize_eq_div_of_ge {alphaUnder alphaOver : ℝ} (hαO : 0 ≤ alphaOver) {k₀ k : ℕ}
    (hk₀_le : alphaOver / ((k₀ : ℝ) + 1) ≤ alphaUnder) (hk : k₀ ≤ k) :
    stepSize alphaUnder alphaOver k = alphaOver / ((k : ℝ) + 1) := by
  rw [stepSize_def]
  refine min_eq_right (le_trans ?_ hk₀_le)
  have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact div_le_div_of_nonneg_left hαO (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1) hle

/-- For every `k`, `eta * stepSize alphaUnder alphaOver k` lies in `(0, 1)`. -/
theorem eta_mul_stepSize_lt_one {eta alphaUnder alphaOver : ℝ}
    (heta : 0 < eta) (hαU : 0 < alphaUnder) (hprod : eta * alphaUnder < 1)
    (hαO : 0 < alphaOver) (k : ℕ) :
    0 < eta * stepSize alphaUnder alphaOver k ∧ eta * stepSize alphaUnder alphaOver k < 1 := by
  refine ⟨mul_pos heta (stepSize_pos hαU hαO k), ?_⟩
  calc eta * stepSize alphaUnder alphaOver k
      ≤ eta * alphaUnder := mul_le_mul_of_nonneg_left (stepSize_le_alphaUnder _ _ k) heta.le
    _ < 1 := hprod

end StepSizeParameters

/-! ### Part 2: Scalar recurrence bounds -/

section ScalarRecurrence

/-- Tight geometric-phase bound on a scalar error sequence `e` for all `k < k₀`. -/
theorem recurrence_geometric_phase_tight {e : ℕ → ℝ}
    {eta alphaUnder alphaOver delta0 delta2 : ℝ} {k₀ : ℕ}
    (heta : 0 < eta) (halphaU : 0 < alphaUnder) (hprod : eta * alphaUnder < 1)
    (hD0 : 0 ≤ delta0) (hD2 : 0 ≤ delta2)
    (hk₀_min : ∀ j < k₀, alphaUnder < alphaOver / ((j : ℝ) + 1))
    (hrec : ∀ k : ℕ,
      e (k + 1) ≤ (1 - eta * stepSize alphaUnder alphaOver k) * e k +
        (stepSize alphaUnder alphaOver k) ^ 2 * delta0 +
        stepSize alphaUnder alphaOver k * delta2)
    {k : ℕ} (hk : k < k₀) :
    e (k + 1) ≤ (1 - eta * alphaUnder) ^ (k + 1) * e 0 +
      (1 / eta) * (alphaUnder * delta0 + delta2) := by
  set r : ℝ := 1 - eta * alphaUnder
  set S : ℝ := (1 / eta) * (alphaUnder * delta0 + delta2)
  have hr_nonneg : 0 ≤ r := by linarith
  have hS_nonneg : 0 ≤ S := by positivity
  have hC : alphaUnder ^ 2 * delta0 + alphaUnder * delta2 = (1 - r) * S := by
    dsimp only [r, S]
    field_simp [heta.ne']
    ring
  have hind : ∀ n ≤ k₀, e n ≤ r ^ n * e 0 + (1 - r ^ n) * S := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn_lt : n < k₀ := Nat.lt_of_succ_le hn
      have hstep := hrec n
      rw [stepSize_eq_alphaUnder_of_lt hk₀_min hn_lt] at hstep
      have hihn := ih hn_lt.le
      calc e (n + 1)
          ≤ r * e n + (alphaUnder ^ 2 * delta0 + alphaUnder * delta2) := by
            dsimp only [r]; linarith
        _ ≤ r * (r ^ n * e 0 + (1 - r ^ n) * S) + (1 - r) * S := by
            rw [hC]; linarith [mul_le_mul_of_nonneg_left hihn hr_nonneg]
        _ = r ^ (n + 1) * e 0 + (1 - r ^ (n + 1)) * S := by ring
  have hbound := hind (k + 1) (Nat.succ_le_of_lt hk)
  have hpow_nonneg : 0 ≤ r ^ (k + 1) := pow_nonneg hr_nonneg _
  nlinarith

/-- Geometric-phase bound on a scalar error sequence `e` for all `k < k₀`. -/
theorem recurrence_geometric_phase {e : ℕ → ℝ}
    {eta alphaUnder alphaOver delta0 delta2 : ℝ} {k₀ : ℕ}
    (he0 : 0 ≤ e 0) (heta : 0 < eta) (halphaU : 0 < alphaUnder) (hprod : eta * alphaUnder < 1)
    (hD0 : 0 ≤ delta0) (hD2 : 0 ≤ delta2)
    (hk₀_min : ∀ j < k₀, alphaUnder < alphaOver / ((j : ℝ) + 1))
    (hrec : ∀ k : ℕ,
      e (k + 1) ≤ (1 - eta * stepSize alphaUnder alphaOver k) * e k +
        (stepSize alphaUnder alphaOver k) ^ 2 * delta0 +
        stepSize alphaUnder alphaOver k * delta2)
    {k : ℕ} (hk : k < k₀) :
    e (k + 1) ≤ (1 - eta * alphaUnder) ^ k * e 0 +
      (1 / eta) * (alphaUnder * delta0 + delta2) := by
  have htight := recurrence_geometric_phase_tight heta halphaU hprod hD0 hD2 hk₀_min hrec hk
  have hr_nonneg : 0 ≤ 1 - eta * alphaUnder := by linarith
  have hr_le_one : 1 - eta * alphaUnder ≤ 1 := by linarith [mul_pos heta halphaU]
  have hpow : (1 - eta * alphaUnder) ^ (k + 1) ≤ (1 - eta * alphaUnder) ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr_nonneg k) hr_le_one
  linarith [mul_le_mul_of_nonneg_right hpow he0]

/-- Sublinear `O(1 / (k + 1))` phase bound on a scalar error sequence `e` for all `k ≥ k₀`. -/
theorem recurrence_sublinear_phase {e : ℕ → ℝ}
    {eta alphaUnder alphaOver delta0 delta2 : ℝ} {k₀ : ℕ}
    (hek₀ : 0 ≤ e k₀) (heta : 0 < eta) (hprod : eta * alphaUnder < 1)
    (halphaO : 1 / eta < alphaOver) (hD0 : 0 ≤ delta0) (hD2 : 0 ≤ delta2)
    (hk₀_le : alphaOver / ((k₀ : ℝ) + 1) ≤ alphaUnder)
    (hrec : ∀ k : ℕ,
      e (k + 1) ≤ (1 - eta * stepSize alphaUnder alphaOver k) * e k +
        (stepSize alphaUnder alphaOver k) ^ 2 * delta0 +
        stepSize alphaUnder alphaOver k * delta2)
    {k : ℕ} (hk : k₀ ≤ k) :
    e (k + 1) ≤ convergenceDelta1 alphaOver eta delta0 k₀ (e k₀) / ((k : ℝ) + 1) +
      alphaOver * delta2 := by
  set D1 : ℝ := convergenceDelta1 alphaOver eta delta0 k₀ (e k₀)
  have hαO_pos : 0 < alphaOver := lt_trans (one_div_pos.mpr heta) halphaO
  have hηαO_gt_one : 1 < eta * alphaOver := by linarith [(div_lt_iff₀ heta).mp halphaO]
  have hηαO_sub_pos : 0 < eta * alphaOver - 1 := sub_pos.mpr hηαO_gt_one
  have hD1_left : alphaOver ^ 2 * delta0 / (eta * alphaOver - 1) ≤ D1 := by
    dsimp only [D1]; rw [convergenceDelta1_def]; exact le_max_left _ _
  have hD1_right :
      ((k₀ : ℝ) + 1) * e k₀ + alphaOver ^ 2 * delta0 / ((k₀ : ℝ) + 1) ≤ D1 := by
    dsimp only [D1]; rw [convergenceDelta1_def]; exact le_max_right _ _
  have hD1_nonneg : 0 ≤ D1 := le_trans (by positivity) hD1_left
  induction k, hk using Nat.le_induction with
  | base =>
    have hstep := hrec k₀
    rw [stepSize_eq_div_of_ge hαO_pos.le hk₀_le le_rfl] at hstep
    have hk0_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
    have hk0_ge_one : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    have hterm1 : (1 - eta * (alphaOver / ((k₀ : ℝ) + 1))) * e k₀ ≤ e k₀ := by
      have : 0 ≤ eta * (alphaOver / ((k₀ : ℝ) + 1)) := by positivity
      nlinarith
    have hterm2 : alphaOver / ((k₀ : ℝ) + 1) * delta2 ≤ alphaOver * delta2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_self (mul_nonneg hαO_pos.le hD2) hk0_ge_one
    have hterm3 : e k₀ + (alphaOver / ((k₀ : ℝ) + 1)) ^ 2 * delta0 ≤ D1 / ((k₀ : ℝ) + 1) := by
      rw [le_div_iff₀ hk0_pos]
      have heq :
          (e k₀ + (alphaOver / ((k₀ : ℝ) + 1)) ^ 2 * delta0) * ((k₀ : ℝ) + 1) =
            ((k₀ : ℝ) + 1) * e k₀ + alphaOver ^ 2 * delta0 / ((k₀ : ℝ) + 1) := by
        field_simp [hk0_pos.ne']
      linarith
    linarith
  | succ m hm ih =>
    have hstep := hrec (m + 1)
    rw [stepSize_eq_div_of_ge hαO_pos.le hk₀_le (Nat.le_succ_of_le hm)] at hstep
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hstep ⊢
    have hcoeff_nonneg : 0 ≤ 1 - eta * (alphaOver / ((m : ℝ) + 2)) := by
      have hdiv : alphaOver / ((m : ℝ) + 2) ≤ alphaUnder := by
        have hle : (k₀ : ℝ) + 1 ≤ (m : ℝ) + 2 := by
          have : (k₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        exact le_trans
          (div_le_div_of_nonneg_left hαO_pos.le (by positivity : (0 : ℝ) < (k₀ : ℝ) + 1) hle)
          hk₀_le
      linarith [mul_le_mul_of_nonneg_left hdiv heta.le]
    have hmul_ih := mul_le_mul_of_nonneg_left ih hcoeff_nonneg
    have hD2_term :
        (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (alphaOver * delta2) +
          alphaOver / ((m : ℝ) + 2) * delta2 ≤ alphaOver * delta2 := by
      have hneg : (1 - eta * alphaOver) * (alphaOver * delta2 / ((m : ℝ) + 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hid :
          (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (alphaOver * delta2) +
            alphaOver / ((m : ℝ) + 2) * delta2 =
            alphaOver * delta2 + (1 - eta * alphaOver) * (alphaOver * delta2 / ((m : ℝ) + 2)) := by
        field_simp [hm2_pos.ne']; ring
      linarith
    have hD0_le : alphaOver ^ 2 * delta0 ≤ (eta * alphaOver - 1) * D1 := by
      linarith [(div_le_iff₀ hηαO_sub_pos).mp hD1_left]
    have hD0_bound :
        (alphaOver / ((m : ℝ) + 2)) ^ 2 * delta0 ≤
          (eta * alphaOver - 1) * D1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      calc (alphaOver / ((m : ℝ) + 2)) ^ 2 * delta0
          ≤ (eta * alphaOver - 1) * D1 / ((m : ℝ) + 2) ^ 2 := by
            rw [div_pow, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right hD0_le (by positivity)
        _ ≤ (eta * alphaOver - 1) * D1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
            refine div_le_div_of_nonneg_left (mul_nonneg hηαO_sub_pos.le hD1_nonneg)
              (by positivity) ?_
            nlinarith
    have hmain_id :
        (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (D1 / ((m : ℝ) + 1)) +
          (eta * alphaOver - 1) * D1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
          D1 / ((m : ℝ) + 2) := by
      field_simp [hm1_pos.ne', hm2_pos.ne']; ring
    calc e (m + 2)
        ≤ (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (D1 / ((m : ℝ) + 1) + alphaOver * delta2) +
            (alphaOver / ((m : ℝ) + 2)) ^ 2 * delta0 +
            alphaOver / ((m : ℝ) + 2) * delta2 := by linarith
      _ = (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (D1 / ((m : ℝ) + 1)) +
            (alphaOver / ((m : ℝ) + 2)) ^ 2 * delta0 +
            ((1 - eta * (alphaOver / ((m : ℝ) + 2))) * (alphaOver * delta2) +
              alphaOver / ((m : ℝ) + 2) * delta2) := by ring
      _ ≤ (1 - eta * (alphaOver / ((m : ℝ) + 2))) * (D1 / ((m : ℝ) + 1)) +
            (eta * alphaOver - 1) * D1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) +
            alphaOver * delta2 := by linarith [hD0_bound, hD2_term]
      _ = D1 / ((m : ℝ) + 2) + alphaOver * delta2 := by rw [hmain_id]

end ScalarRecurrence

/-! ### Part 3: Stochastic independence, Fubini disintegration, and `L²` propagation -/

section StochasticDisintegration

/-- The expected gradient `meanGrad` is strongly measurable whenever `gradF` is jointly strongly
measurable. -/
theorem stronglyMeasurable_meanGrad {Ξ : Type*} [MeasurableSpace Ξ]
    {D : Measure Ξ} [IsProbabilityMeasure D] {p : ℕ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {meanGrad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ x, meanGrad x = ∫ ξ, gradF x ξ ∂D) :
    StronglyMeasurable meanGrad := by
  have hfun : meanGrad = fun x ↦ ∫ ξ, gradF x ξ ∂D := funext hmean
  rw [hfun]
  exact hmeas_gradF.integral_prod_right

private theorem integrable_noise_norm_sq_prod {Ξ : Type*} [MeasurableSpace Ξ]
    {D : Measure Ξ} [IsProbabilityMeasure D] {p : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν]
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {meanGrad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {delta : ℝ}
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ x, meanGrad x = ∫ ξ, gradF x ξ ∂D)
    (hInt_var : ∀ x, Integrable (fun ξ ↦ ‖gradF x ξ - meanGrad x‖ ^ 2) D)
    (hvar : ∀ x, ∫ ξ, ‖gradF x ξ - meanGrad x‖ ^ 2 ∂D ≤ delta ^ 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) × Ξ ↦
      ‖gradF z.1 z.2 - meanGrad z.1‖ ^ 2) (ν.prod D) := by
  have hmean_meas : StronglyMeasurable meanGrad := stronglyMeasurable_meanGrad hmeas_gradF hmean
  have hg_meas : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin p) × Ξ ↦
      ‖gradF z.1 z.2 - meanGrad z.1‖ ^ 2) :=
    (hmeas_gradF.sub (hmean_meas.comp_measurable measurable_fst)).norm.pow 2
  rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hInt_var, ?_⟩
  have hnorm_meas : StronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin p) ↦ ∫ y, ‖‖gradF x y - meanGrad x‖ ^ 2‖ ∂D) :=
    hg_meas.norm.integral_prod_right'
  refine (integrable_const (delta ^ 2)).mono' hnorm_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hinner :
      (∫ y, ‖‖gradF x y - meanGrad x‖ ^ 2‖ ∂D) = ∫ y, ‖gradF x y - meanGrad x‖ ^ 2 ∂D :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
  rw [hinner, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hvar x

/-- Under independence of `X` and `ξ` (with `ξ ~ D`), the squared stochastic gradient noise is
integrable with expectation at most `delta ^ 2`. -/
theorem integrable_noise_norm_sq_and_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure Ξ} [IsProbabilityMeasure D] {p : ℕ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {meanGrad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {delta : ℝ}
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ x, meanGrad x = ∫ ξ, gradF x ξ ∂D)
    (hInt_var : ∀ x, Integrable (fun ξ ↦ ‖gradF x ξ - meanGrad x‖ ^ 2) D)
    (hvar : ∀ x, ∫ ξ, ‖gradF x ξ - meanGrad x‖ ^ 2 ∂D ≤ delta ^ 2)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {ξ : Ω → Ξ}
    (hX_meas : AEMeasurable X μ) (hξ_meas : AEMeasurable ξ μ)
    (hmap : μ.map ξ = D) (hindep : X ⟂ᵢ[μ] ξ) :
    Integrable (fun ω ↦ ‖gradF (X ω) (ξ ω) - meanGrad (X ω)‖ ^ 2) μ ∧
      ∫ ω, ‖gradF (X ω) (ξ ω) - meanGrad (X ω)‖ ^ 2 ∂μ ≤ delta ^ 2 := by
  let ν : Measure (EuclideanSpace ℝ (Fin p)) := μ.map X
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  let φ : Ω → EuclideanSpace ℝ (Fin p) × Ξ := fun ω ↦ (X ω, ξ ω)
  have hφ_meas : AEMeasurable φ μ := hX_meas.prodMk hξ_meas
  have hmap_prod : μ.map φ = ν.prod D := by
    rw [hindep.map_prod_eq_prod_map_map hX_meas hξ_meas, hmap]
  have hmean_meas : StronglyMeasurable meanGrad := stronglyMeasurable_meanGrad hmeas_gradF hmean
  let g : EuclideanSpace ℝ (Fin p) × Ξ → ℝ := fun z ↦ ‖gradF z.1 z.2 - meanGrad z.1‖ ^ 2
  have hg_meas : StronglyMeasurable g :=
    (hmeas_gradF.sub (hmean_meas.comp_measurable measurable_fst)).norm.pow 2
  have hg_int_prod : Integrable g (ν.prod D) :=
    integrable_noise_norm_sq_prod hmeas_gradF hmean hInt_var hvar
  have hg_int_map : Integrable g (μ.map φ) := by rwa [hmap_prod]
  have hg_int_μ : Integrable (fun ω ↦ ‖gradF (X ω) (ξ ω) - meanGrad (X ω)‖ ^ 2) μ :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hφ_meas).mp hg_int_map
  refine ⟨hg_int_μ, ?_⟩
  calc ∫ ω, ‖gradF (X ω) (ξ ω) - meanGrad (X ω)‖ ^ 2 ∂μ
      = ∫ z, g z ∂(μ.map φ) := (integral_map hφ_meas hg_meas.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂(ν.prod D) := by rw [hmap_prod]
    _ = ∫ x, ∫ y, g (x, y) ∂D ∂ν := integral_prod g hg_int_prod
    _ ≤ ∫ _x, delta ^ 2 ∂ν :=
        integral_mono hg_int_prod.integral_prod_left (integrable_const (delta ^ 2)) hvar
    _ = delta ^ 2 := by simp

/-- Under independence of `X` and `ξ` (with `ξ ~ D`) and square-integrability of `X - xStar`,
the inner product of the centered stochastic gradient noise with `X - xStar` is integrable and
has zero expectation. -/
theorem integrable_inner_noise_and_eq_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure Ξ} [IsProbabilityMeasure D] {p : ℕ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {meanGrad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {delta : ℝ}
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ x, meanGrad x = ∫ ξ, gradF x ξ ∂D)
    (hInt_gradF : ∀ x, Integrable (fun ξ ↦ gradF x ξ) D)
    (hInt_var : ∀ x, Integrable (fun ξ ↦ ‖gradF x ξ - meanGrad x‖ ^ 2) D)
    (hvar : ∀ x, ∫ ξ, ‖gradF x ξ - meanGrad x‖ ^ 2 ∂D ≤ delta ^ 2)
    {X : Ω → EuclideanSpace ℝ (Fin p)} {ξ : Ω → Ξ} (xStar : EuclideanSpace ℝ (Fin p))
    (hX_meas : AEMeasurable X μ) (hξ_meas : AEMeasurable ξ μ)
    (hmap : μ.map ξ = D) (hindep : X ⟂ᵢ[μ] ξ)
    (hX_L2 : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪gradF (X ω) (ξ ω) - meanGrad (X ω), X ω - xStar⟫) μ ∧
      ∫ ω, ⟪gradF (X ω) (ξ ω) - meanGrad (X ω), X ω - xStar⟫ ∂μ = 0 := by
  let ν : Measure (EuclideanSpace ℝ (Fin p)) := μ.map X
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  let φ : Ω → EuclideanSpace ℝ (Fin p) × Ξ := fun ω ↦ (X ω, ξ ω)
  have hφ_meas : AEMeasurable φ μ := hX_meas.prodMk hξ_meas
  have hmap_prod : μ.map φ = ν.prod D := by
    rw [hindep.map_prod_eq_prod_map_map hX_meas hξ_meas, hmap]
  have hmean_meas : StronglyMeasurable meanGrad := stronglyMeasurable_meanGrad hmeas_gradF hmean
  have hg_int_prod : Integrable (fun z : EuclideanSpace ℝ (Fin p) × Ξ ↦
      ‖gradF z.1 z.2 - meanGrad z.1‖ ^ 2) (ν.prod D) :=
    integrable_noise_norm_sq_prod hmeas_gradF hmean hInt_var hvar
  have hX_L2_ν : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x - xStar‖ ^ 2) ν := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x - xStar‖ ^ 2) :=
      ((continuous_id.sub continuous_const).norm).pow 2
    exact (integrable_map_measure hcont.aestronglyMeasurable hX_meas).mpr hX_L2
  have hX_L2_prod : Integrable (fun z : EuclideanSpace ℝ (Fin p) × Ξ ↦ ‖z.1 - xStar‖ ^ 2)
      (ν.prod D) := hX_L2_ν.comp_fst D
  let h : EuclideanSpace ℝ (Fin p) × Ξ → ℝ :=
    fun z ↦ ⟪gradF z.1 z.2 - meanGrad z.1, z.1 - xStar⟫
  have hh_meas : StronglyMeasurable h :=
    (hmeas_gradF.sub (hmean_meas.comp_measurable measurable_fst)).inner
      ((continuous_id.sub continuous_const).stronglyMeasurable.comp_measurable measurable_fst)
  have hh_int_prod : Integrable h (ν.prod D) := by
    refine (hg_int_prod.add hX_L2_prod).mono' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hcs : ‖h z‖ ≤ ‖gradF z.1 z.2 - meanGrad z.1‖ * ‖z.1 - xStar‖ := by
      simpa [h, Real.norm_eq_abs] using abs_real_inner_le_norm (gradF z.1 z.2 - meanGrad z.1)
        (z.1 - xStar)
    have hsq :
        ‖gradF z.1 z.2 - meanGrad z.1‖ * ‖z.1 - xStar‖ ≤
          ‖gradF z.1 z.2 - meanGrad z.1‖ ^ 2 + ‖z.1 - xStar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradF z.1 z.2 - meanGrad z.1‖ - ‖z.1 - xStar‖),
        norm_nonneg (gradF z.1 z.2 - meanGrad z.1), norm_nonneg (z.1 - xStar)]
    exact hcs.trans hsq
  have hh_int_map : Integrable h (μ.map φ) := by rwa [hmap_prod]
  have hh_int_μ : Integrable (fun ω ↦ ⟪gradF (X ω) (ξ ω) - meanGrad (X ω), X ω - xStar⟫) μ :=
    (integrable_map_measure hh_meas.aestronglyMeasurable hφ_meas).mp hh_int_map
  refine ⟨hh_int_μ, ?_⟩
  calc ∫ ω, ⟪gradF (X ω) (ξ ω) - meanGrad (X ω), X ω - xStar⟫ ∂μ
      = ∫ z, h z ∂(μ.map φ) := (integral_map hφ_meas hh_meas.aestronglyMeasurable).symm
    _ = ∫ z, h z ∂(ν.prod D) := by rw [hmap_prod]
    _ = ∫ x, ∫ y, ⟪gradF x y - meanGrad x, x - xStar⟫ ∂D ∂ν := integral_prod h hh_int_prod
    _ = ∫ _x, (0 : ℝ) ∂ν := by
        congr 1
        ext x
        have hint_sub : Integrable (fun y ↦ gradF x y - meanGrad x) D :=
          (hInt_gradF x).sub (integrable_const (meanGrad x))
        have hrew :
            (fun y ↦ ⟪gradF x y - meanGrad x, x - xStar⟫) =
              fun y ↦ (innerSL ℝ (x - xStar)) (gradF x y - meanGrad x) := by
          ext y
          rw [innerSL_apply_apply, real_inner_comm]
        rw [hrew, ContinuousLinearMap.integral_comp_comm (innerSL ℝ (x - xStar)) hint_sub]
        have hzero : ∫ y, (gradF x y - meanGrad x) ∂D = 0 := by
          rw [integral_sub (hInt_gradF x) (integrable_const (meanGrad x)), integral_const,
            probReal_univ, one_smul, ← hmean x, sub_self]
        rw [hzero, map_zero]
    _ = 0 := by simp

/-- An `AEStronglyMeasurable` function whose squared norm is integrable belongs to `L²`. -/
theorem memLp_two_of_norm_sq_integrable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf_meas).mpr hf_sq

/-- Every function in `L²` has integrable squared norm. -/
theorem integrable_norm_sq_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Sum of two square-integrable vector-valued functions has integrable squared norm bounded by
twice the sum of their squared-norm integrals. -/
theorem integrable_norm_sq_add_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ ∧
      ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ :=
    ((hf_meas.add hg_meas).norm).pow 2
  have hpw : ∀ ω, ‖f ω + g ω‖ ^ 2 ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2 := fun ω ↦ by
    nlinarith [norm_add_le (f ω) (g ω), norm_nonneg (f ω + g ω), norm_nonneg (f ω),
      norm_nonneg (g ω), sq_nonneg (‖f ω‖ - ‖g ω‖)]
  have hdom : Integrable (fun ω ↦ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) μ :=
    (hf.const_mul 2).add (hg.const_mul 2)
  have hint : Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpw ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2) ∂μ := integral_mono hint hdom hpw
    _ = 2 * ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
        rw [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul]

/-- Difference of two square-integrable vector-valued functions has integrable squared norm
bounded by twice the sum of their squared-norm integrals. -/
theorem integrable_norm_sq_sub_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ ∧
      ∫ ω, ‖f ω - g ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hneg : Integrable (fun ω ↦ ‖(-g) ω‖ ^ 2) μ := by simpa using hg
  simpa [sub_eq_add_neg] using integrable_norm_sq_add_le hf_meas hg_meas.neg hf hneg

/-- Scalar multiplication preserves squared-norm integrability. -/
theorem integrable_norm_sq_smul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} (c : ℝ)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖c • f ω‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖c • f ω‖ ^ 2) = fun ω ↦ (‖c‖ ^ 2) * ‖f ω‖ ^ 2 := by
    ext ω; rw [norm_smul, mul_pow]
  rw [heq]
  exact hf.const_mul (‖c‖ ^ 2)

/-- Finite sum of square-integrable vector-valued functions has integrable squared norm. -/
theorem integrable_norm_sq_finset_sum {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hf : ∀ i ∈ s, Integrable (fun ω ↦ ‖f i ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ 2) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf_meas a (Finset.mem_insert_self a s)
    have h2 : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi)
    have h3 := hf a (Finset.mem_insert_self a s)
    have h4 := ih (fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hadd := (integrable_norm_sq_add_le h1 h2 h3 h4).1
    simpa [Finset.sum_insert ha] using hadd

/-- On a finite measure space, a uniformly norm-bounded `AEStronglyMeasurable` function has
integrable squared norm. -/
theorem integrable_norm_sq_of_le_const {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : Ω → E} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hbdd : ∀ ω, ‖f ω‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (integrable_const C).mono' (hf_meas.norm.pow 2)
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hbdd ω))

end StochasticDisintegration

/-! ### Part 4: Time-varying edge-frequency scenarios and empirical graph limits -/

section EdgeFrequencyLimits

/-- Randomly activated edges with pairwise independent, identically distributed indicators have
almost-sure empirical edge frequency and `liminf` equal to the activation probability `p_e`. -/
theorem remark1_random_edges {V ΩG : Type*} [MeasurableSpace ΩG]
    {μG : Measure ΩG} [IsProbabilityMeasure μG]
    {Gseq : ℕ → ΩG → SimpleGraph V} [∀ k ω, DecidableRel (Gseq k ω).Adj]
    {i j : V} {p_e : ℝ}
    (hmeas : Measurable (fun ω ↦ if (Gseq 0 ω).Adj i j then (1 : ℝ) else 0))
    (hindep : Pairwise ((· ⟂ᵢ[μG] ·) on
      fun k ω ↦ if (Gseq k ω).Adj i j then (1 : ℝ) else 0))
    (hident : ∀ k, IdentDistrib
      (fun ω ↦ if (Gseq k ω).Adj i j then (1 : ℝ) else 0)
      (fun ω ↦ if (Gseq 0 ω).Adj i j then (1 : ℝ) else 0) μG μG)
    (hprob : ∫ ω, (if (Gseq 0 ω).Adj i j then (1 : ℝ) else 0) ∂μG = p_e) :
    ∀ᵐ ω ∂μG,
      Filter.Tendsto (empEdgeFreq (fun k ↦ Gseq k ω) i j) Filter.atTop (nhds p_e) ∧
        liminfEdgeFreq (fun k ↦ Gseq k ω) i j = p_e := by
  let Z : ℕ → ΩG → ℝ := fun k ω ↦ if (Gseq k ω).Adj i j then (1 : ℝ) else 0
  have hint : Integrable (Z 0) μG :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z]; split_ifs <;> norm_num)
  have hslln := ProbabilityTheory.strong_law_ae_real Z hint hindep hident
  filter_upwards [hslln] with ω hω
  rw [hprob] at hω
  have htend : Filter.Tendsto (empEdgeFreq (fun k ↦ Gseq k ω) i j) Filter.atTop (nhds p_e) := by
    have hcomp := hω.comp (Filter.tendsto_add_atTop_nat 1)
    have heq :
        (fun K : ℕ ↦ (∑ k ∈ Finset.range (K + 1), Z k ω) / ((K + 1 : ℕ) : ℝ)) =
          empEdgeFreq (fun k ↦ Gseq k ω) i j := by
      ext K; rw [empEdgeFreq_def]; push_cast; rfl
    rw [← heq]
    exact hcomp
  exact ⟨htend, by rw [liminfEdgeFreq_def]; exact htend.liminf_eq⟩

/-- For a `T`-periodic graph sequence where edge `(i, j)` appears `t_e` times per period, both the
empirical edge frequency and its `liminf` equal `t_e / T`. -/
theorem remark1_periodic_network {V : Type*}
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    {i j : V} {T t_e : ℕ} (hT : 0 < T) (hper : ∀ k, Gseq (k + T) = Gseq k)
    (hcount : ((Finset.range T).filter fun k ↦ (Gseq k).Adj i j).card = t_e) :
    Filter.Tendsto (empEdgeFreq Gseq i j) Filter.atTop (nhds ((t_e : ℝ) / (T : ℝ))) ∧
      liminfEdgeFreq Gseq i j = (t_e : ℝ) / (T : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ if (Gseq k).Adj i j then (1 : ℝ) else 0
  have hf_per : ∀ m k, f (m * T + k) = f k := by
    intro m
    induction m with
    | zero => intro k; simp [f]
    | succ m ih =>
      intro k
      have heq : (m + 1) * T + k = (m * T + k) + T := by ring
      rw [heq]
      have hstep : f (m * T + k + T) = f (m * T + k) := by
        dsimp only [f]
        have hadj : (Gseq (m * T + k + T)).Adj i j ↔ (Gseq (m * T + k)).Adj i j := by
          rw [hper (m * T + k)]
        by_cases h1 : (Gseq (m * T + k)).Adj i j
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hadj.mpr h1)).elim,
              ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 (hadj.mp h)).elim,
              ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      rw [hstep]
      exact ih k
  have hf_block : ∑ k ∈ Finset.range T, f k = (t_e : ℝ) := by
    dsimp only [f]; rw [Finset.sum_boole, hcount]
  have hf_mul : ∀ q : ℕ, ∑ k ∈ Finset.range (q * T), f k = (q : ℝ) * (t_e : ℝ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_mul, one_mul, Finset.sum_range_add, ih]
      have hshift : ∑ k ∈ Finset.range T, f (q * T + k) = (t_e : ℝ) := by
        simpa [hf_per q] using hf_block
      rw [hshift]; push_cast; ring
  have hte_le_T : (t_e : ℝ) ≤ (T : ℝ) := by
    have : t_e ≤ T := by rw [← hcount]; exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hbound : ∀ K : ℕ, ‖empEdgeFreq Gseq i j K - (t_e : ℝ) / (T : ℝ)‖ ≤
      (T : ℝ) / ((K : ℝ) + 1) := by
    intro K
    set N : ℕ := K + 1
    set q : ℕ := N / T
    set r : ℕ := N % T
    have hdivmod : q * T + r = N := by rw [mul_comm]; exact Nat.div_add_mod N T
    have hr_lt : r < T := Nat.mod_lt N hT
    have hsum :
        ∑ k ∈ Finset.range N, f k = (q : ℝ) * (t_e : ℝ) + ∑ k ∈ Finset.range r, f k := by
      rw [← hdivmod, Finset.sum_range_add, hf_mul q]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hf_per q k
    set R : ℝ := ∑ k ∈ Finset.range r, f k
    have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ by dsimp only [f]; split_ifs <;> norm_num
    have hR_le : R ≤ (T : ℝ) := by
      calc R ≤ ∑ _k ∈ Finset.range r, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by dsimp only [f]; split_ifs <;> norm_num
        _ = (r : ℝ) := by simp
        _ ≤ (T : ℝ) := by exact_mod_cast hr_lt.le
    have hr_le : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr_lt.le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_cast : (N : ℝ) = (K : ℝ) + 1 := by dsimp only [N]; push_cast; ring
    have hqT : (q : ℝ) * (T : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hdivmod
    have hdiff :
        empEdgeFreq Gseq i j K - (t_e : ℝ) / (T : ℝ) =
          (R * (T : ℝ) - (r : ℝ) * (t_e : ℝ)) / ((N : ℝ) * (T : ℝ)) := by
      rw [empEdgeFreq_def, ← hN_cast]
      change (∑ k ∈ Finset.range N, f k) / (N : ℝ) - (t_e : ℝ) / (T : ℝ) = _
      rw [hsum]
      field_simp [hN_pos.ne', hT_pos.ne']
      nlinarith [hqT]
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hN_pos hT_pos)]
    have hnum_le : |R * (T : ℝ) - (r : ℝ) * (t_e : ℝ)| ≤ (T : ℝ) * (T : ℝ) := by
      rw [abs_le]
      have h1 : 0 ≤ R * (T : ℝ) := mul_nonneg hR_nonneg hT_pos.le
      have h2 : R * (T : ℝ) ≤ (T : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_right hR_le hT_pos.le
      have h3 : 0 ≤ (r : ℝ) * (t_e : ℝ) := by positivity
      have h4 : (r : ℝ) * (t_e : ℝ) ≤ (T : ℝ) * (T : ℝ) :=
        mul_le_mul hr_le hte_le_T (Nat.cast_nonneg _) hT_pos.le
      constructor <;> linarith
    calc |R * (T : ℝ) - (r : ℝ) * (t_e : ℝ)| / ((N : ℝ) * (T : ℝ))
        ≤ ((T : ℝ) * (T : ℝ)) / ((N : ℝ) * (T : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hN_pos hT_pos).le
      _ = (T : ℝ) / ((K : ℝ) + 1) := by rw [hN_cast]; field_simp [hT_pos.ne']
  have hzero : Filter.Tendsto (fun K : ℕ ↦ (T : ℝ) / ((K : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have htend :
      Filter.Tendsto (empEdgeFreq Gseq i j) Filter.atTop (nhds ((t_e : ℝ) / (T : ℝ))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)
  exact ⟨htend, by rw [liminfEdgeFreq_def]; exact htend.liminf_eq⟩

/-- For a quasi-periodic graph sequence where edge `(i, j)` appears at least `t_e` times in every
block `[m * T, (m + 1) * T)`, the limiting inferior edge frequency is at least `t_e / T`. -/
theorem remark1_quasi_periodic_network {V : Type*}
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    {i j : V} {T t_e : ℕ} (hT : 0 < T)
    (hquasi : ∀ m : ℕ, t_e ≤ ((Finset.Ico (m * T) ((m + 1) * T)).filter
      fun k ↦ (Gseq k).Adj i j).card) :
    (t_e : ℝ) / (T : ℝ) ≤ liminfEdgeFreq Gseq i j := by
  let f : ℕ → ℝ := fun k ↦ if (Gseq k).Adj i j then (1 : ℝ) else 0
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hblock : ∀ m : ℕ, (t_e : ℝ) ≤ ∑ k ∈ Finset.range T, f (m * T + k) := by
    intro m
    have hsum_ico :
        ∑ k ∈ Finset.range T, f (m * T + k) = ∑ k ∈ Finset.Ico (m * T) ((m + 1) * T), f k := by
      rw [Nat.add_mul, one_mul, Finset.sum_Ico_eq_sum_range]; simp [add_tsub_cancel_left]
    rw [hsum_ico]; dsimp only [f]; rw [Finset.sum_boole]; exact_mod_cast hquasi m
  have hmul : ∀ q : ℕ, (q : ℝ) * (t_e : ℝ) ≤ ∑ k ∈ Finset.range (q * T), f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.add_mul, one_mul, Finset.sum_range_add]
      have hb := hblock q
      push_cast; linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlower : ∀ K : ℕ,
      (t_e : ℝ) / (T : ℝ) - (t_e : ℝ) / ((K : ℝ) + 1) ≤ empEdgeFreq Gseq i j K := by
    intro K
    set N : ℕ := K + 1
    set q : ℕ := N / T
    set r : ℕ := N % T
    have hdivmod : q * T + r = N := by rw [mul_comm]; exact Nat.div_add_mod N T
    have hr_lt : r < T := Nat.mod_lt N hT
    have hN_cast : (N : ℝ) = (K : ℝ) + 1 := by dsimp only [N]; push_cast; ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsum_ge : (q : ℝ) * (t_e : ℝ) ≤ ∑ k ∈ Finset.range N, f k := by
      rw [← hdivmod, Finset.sum_range_add]
      linarith [hmul q, Finset.sum_nonneg fun k (_ : k ∈ Finset.range r) ↦ hf_nonneg (q * T + k)]
    have hqT_ge : (N : ℝ) - (T : ℝ) ≤ (q : ℝ) * (T : ℝ) := by
      have hqT : (q : ℝ) * (T : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hdivmod
      have hr_le : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr_lt.le
      linarith
    have hquot : (t_e : ℝ) / (T : ℝ) - (t_e : ℝ) / (N : ℝ) ≤ (q : ℝ) * (t_e : ℝ) / (N : ℝ) := by
      have hmul_te : ((N : ℝ) - (T : ℝ)) * (t_e : ℝ) ≤ (q : ℝ) * (T : ℝ) * (t_e : ℝ) :=
        mul_le_mul_of_nonneg_right hqT_ge (Nat.cast_nonneg _)
      rw [div_sub_div _ _ hT_pos.ne' hN_pos.ne', div_le_div_iff₀ (mul_pos hT_pos hN_pos) hN_pos]
      nlinarith
    rw [empEdgeFreq_def, ← hN_cast]
    change (t_e : ℝ) / (T : ℝ) - (t_e : ℝ) / (N : ℝ) ≤ (∑ k ∈ Finset.range N, f k) / (N : ℝ)
    exact hquot.trans (div_le_div_of_nonneg_right hsum_ge hN_pos.le)
  have htend_low :
      Filter.Tendsto (fun K : ℕ ↦ (t_e : ℝ) / (T : ℝ) - (t_e : ℝ) / ((K : ℝ) + 1))
        Filter.atTop (nhds ((t_e : ℝ) / (T : ℝ))) := by
    have hzero : Filter.Tendsto (fun K : ℕ ↦ (t_e : ℝ) / ((K : ℝ) + 1)) Filter.atTop (nhds 0) := by
      have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (t_e : ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
    simpa using tendsto_const_nhds.sub hzero
  rw [liminfEdgeFreq_def]
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (empEdgeFreq Gseq i j) :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop (empEdgeFreq_le_one Gseq i j)
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (empEdgeFreq Gseq i j) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (empEdgeFreq_nonneg Gseq i j))⟩
  rw [Filter.le_liminf_iff' hcobdd hbdd]
  intro y hy
  filter_upwards [htend_low.eventually (Ioi_mem_nhds hy)] with K hK
  exact (le_of_lt hK).trans (hlower K)

/-- Quasi-periodic edge-frequency lower bound when every length-`T` window `[s, s + T)` contains
at least `t_e` activations of edge `(i, j)`. -/
theorem remark1_quasi_periodic_network_of_all_spans {V : Type*}
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    {i j : V} {T t_e : ℕ} (hT : 0 < T)
    (hspans : ∀ s : ℕ, t_e ≤ ((Finset.Ico s (s + T)).filter
      fun k ↦ (Gseq k).Adj i j).card) :
    (t_e : ℝ) / (T : ℝ) ≤ liminfEdgeFreq Gseq i j := by
  refine remark1_quasi_periodic_network Gseq hT fun m ↦ ?_
  have heq : (m + 1) * T = m * T + T := by ring
  rw [heq]
  exact hspans (m * T)

/-- Empirical graph distribution convergence on a finite vertex set implies almost-sure
convergence of every edge's empirical appearance frequency (and its `liminf`) to the limiting
activation probability. -/
theorem tendsto_empEdgeFreq_of_isEmpiricalGraphLimit {V ΩG ΩG' : Type*}
    [Finite V] [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    {μG : Measure ΩG} {μG' : Measure ΩG'} [IsFiniteMeasure μG']
    {Gseq : ℕ → ΩG → SimpleGraph V} [∀ k ω, DecidableRel (Gseq k ω).Adj]
    {Gbar : ΩG' → SimpleGraph V} [∀ ω', DecidableRel (Gbar ω').Adj]
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H}) :
    ∀ᵐ ω ∂μG, ∀ i j : V,
      Filter.Tendsto (empEdgeFreq (fun k ↦ Gseq k ω) i j) Filter.atTop
        (nhds (∫ ω', (if (Gbar ω').Adj i j then (1 : ℝ) else 0) ∂μG')) ∧
      liminfEdgeFreq (fun k ↦ Gseq k ω) i j =
        ∫ ω', (if (Gbar ω').Adj i j then (1 : ℝ) else 0) ∂μG' := by
  rw [isEmpiricalGraphLimit_def] at hlim
  filter_upwards [hlim] with ω hω
  intro i j
  classical
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H.Adj i j
  have hind : ∀ k : ℕ,
      (if (Gseq k ω).Adj i j then (1 : ℝ) else 0) =
        ∑ H ∈ S, @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0 := fun k ↦ by
    by_cases hadj : (Gseq k ω).Adj i j
    · have hmem : Gseq k ω ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hadj).elim]
      symm
      refine Finset.sum_eq_single (Gseq k ω)
        (fun H _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ (hne heq.symm).elim)
        (fun hnot ↦ (hnot hmem).elim) |>.trans ?_
      exact ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim
    · rw [ite_eq_right_iff.mpr fun hpos ↦ (hadj hpos).elim]
      symm
      refine Finset.sum_eq_zero fun H hH ↦ ?_
      exact ite_eq_right_iff.mpr fun (heq : Gseq k ω = H) ↦
        (hadj (heq ▸ (Finset.mem_filter.mp hH).2)).elim
  have hfreq_eq :
      empEdgeFreq (fun k ↦ Gseq k ω) i j = fun K : ℕ ↦
        ∑ H ∈ S, (∑ k ∈ Finset.range (K + 1),
          @ite ℝ (Gseq k ω = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1) := by
    ext K; rw [empEdgeFreq_def]; simp_rw [hind]; rw [Finset.sum_comm, Finset.sum_div]
  have htend_sum :
      Filter.Tendsto (empEdgeFreq (fun k ↦ Gseq k ω) i j) Filter.atTop
        (nhds (∑ H ∈ S, μG'.real {ω' | Gbar ω' = H})) := by
    rw [hfreq_eq]; exact tendsto_finsetSum S fun H _ ↦ hω H
  have hunion : (⋃ H ∈ S, {ω' : ΩG' | Gbar ω' = H}) = {ω' : ΩG' | (Gbar ω').Adj i j} := by
    ext ω'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨H, hH, hEq⟩ ↦ hEq ▸ (Finset.mem_filter.mp hH).2,
      fun hadj ↦ ⟨Gbar ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (SimpleGraph V)) (fun H ↦ {ω' | Gbar ω' = H}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_adj : MeasurableSet {ω' : ΩG' | (Gbar ω').Adj i j} := by
    rw [← hunion]; exact Finset.measurableSet_biUnion S fun H _ ↦ hmeas H
  have hsum_eq_int :
      ∑ H ∈ S, μG'.real {ω' | Gbar ω' = H} =
        ∫ ω', (if (Gbar ω').Adj i j then (1 : ℝ) else 0) ∂μG' := by
    rw [← measureReal_biUnion_finset hdisj (fun H _ ↦ hmeas H), hunion]
    have hfun : (fun ω' ↦ if (Gbar ω').Adj i j then (1 : ℝ) else 0) =
        Set.indicator {ω' : ΩG' | (Gbar ω').Adj i j} (1 : ΩG' → ℝ) := by
      ext ω'; simp [Set.indicator]
    rw [hfun, integral_indicator_one hmeas_adj]
  rw [hsum_eq_int] at htend_sum
  exact ⟨htend_sum, by rw [liminfEdgeFreq_def]; exact htend_sum.liminf_eq⟩

end EdgeFrequencyLimits

end Papers.arxiv_2005_06276

end
