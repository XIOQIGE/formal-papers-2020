module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Richard Yim, Rohith
   Kodukula, Joshua Vendrow, Cherlin Zhu, Hanbaek Lyu, "Learning to predict synchronization of
   coupled oscillators on randomly generated graphs", arXiv:2012.14048 (arXiv:2012.14048v1),
   https://arxiv.org/abs/2012.14048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseline Synchronization Predictor, Ensemble Rule, and NWS Random Graph Edge Count

Quantitative formalization of the Methods and Results sections of Bassi, Yim, Kodukula, Vendrow,
Zhu, and Lyu (`arXiv:2012.14048v1`), proved under standard Lean axioms:

1. **Baseline predictor**: exact accuracy (`baselineExpectedAccuracy_eq`,
   `baselineExpectedAccuracy_eq_paper_form`, `baselineExpectedAccuracy_balanced`), recall
   (`baselineExpectedRecall_eq`), precision (`baselineExpectedPrecision_eq`,
   `baselineExpectedPrecision_ge_syncProportion`), and horizon monotonicity on
   `Dynamics.IsEventuallySynchronized` (`baselineExpectedAccuracy_mono_horizon`).
2. **Ensemble rule (Algorithm 1)**: `ensembleScore`, `ensemblePredict`, $[0, 1]$ bounds, unanimous
   agreement, threshold antitonicity, and majority vote (`ensemblePredict_half_eq_one_iff`).
3. **$\mathrm{NWS}(n, k, p, M)$ edge count**: $2m$-regular `circulantRingGraph` degree and edge /
   non-edge counts, `binomial_expectation`, `nwsExpectedEdges_eq`, `nwsExpectedEdges_bounds`,
   `nws_linear_vs_quadratic_diff`, and counterexamples (`nws_printed_prob_eq_pow`,
   `nws_printed_prob_ne_true_prob`, `nws_erratum_witness_n15`, `nws_nonNeighbor_denom_ne`).
-/

public section

namespace Papers.arxiv_2012_14048

open PaperLib

/-! ### Part 1: Baseline Synchronization Predictor -/

section BaselinePredictor

variable {ι : Type*}

private theorem sum_ite_half (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ S, (if p i then (1 : ℝ) / 2 else 0) = ((S.filter p).card : ℝ) * (1 / 2) := by
  simp [Finset.sum_ite]

/-- Per-sample synchronization prediction probability ($1$ if concentrated, $1/2$ otherwise). -/
noncomputable def baselinePredictProb (isConc : ι → Prop) (i : ι) : ℝ := by
  classical exact if isConc i then 1 else (1 : ℝ) / 2

/-- A concentrated sample is predicted to synchronize with probability $1$. -/
@[simp] theorem baselinePredictProb_of_conc {isConc : ι → Prop} {i : ι} (h : isConc i) :
    baselinePredictProb isConc i = 1 := by classical simp [baselinePredictProb, h]

/-- A non-concentrated sample is predicted to synchronize with probability $1/2$. -/
@[simp] theorem baselinePredictProb_of_not_conc {isConc : ι → Prop} {i : ι} (h : ¬ isConc i) :
    baselinePredictProb isConc i = 1 / 2 := by classical simp [baselinePredictProb, h]

/-- Per-sample probability that the baseline classifies sample `i` correctly. -/
noncomputable def baselineCorrectProb (isSync isConc : ι → Prop) (i : ι) : ℝ := by
  classical
  exact if isSync i then baselinePredictProb isConc i else 1 - baselinePredictProb isConc i

/-- Under a sound concentration rule, concentrated samples are classified with probability $1$. -/
theorem baselineCorrectProb_eq_one_of_conc {S : Finset ι} {isSync isConc : ι → Prop}
    (hsound : ∀ i ∈ S, isConc i → isSync i) {i : ι} (hi : i ∈ S) (hc : isConc i) :
    baselineCorrectProb isSync isConc i = 1 := by
  classical simp [baselineCorrectProb, hsound i hi hc, hc]

/-- Proportion $\alpha$ of synchronizing samples in `S`. -/
noncomputable def syncProportion (S : Finset ι) (isSync : ι → Prop) : ℝ := by
  classical exact ((S.filter isSync).card : ℝ) / (S.card : ℝ)

/-- Definitional unfolding of `syncProportion` under a `DecidablePred` instance. -/
theorem syncProportion_def (S : Finset ι) (isSync : ι → Prop) [DecidablePred isSync] :
    syncProportion S isSync = ((S.filter isSync).card : ℝ) / (S.card : ℝ) := by
  rw [syncProportion]; congr

/-- Proportion $x$ of early-concentrating samples among all synchronizing samples in `S`. -/
noncomputable def concAmongSyncProportion (S : Finset ι) (isSync isConc : ι → Prop) : ℝ := by
  classical exact ((S.filter fun i ↦ isSync i ∧ isConc i).card : ℝ) / ((S.filter isSync).card : ℝ)

/-- Definitional unfolding of `concAmongSyncProportion` under `DecidablePred` instances. -/
theorem concAmongSyncProportion_def (S : Finset ι) (isSync isConc : ι → Prop)
    [DecidablePred isSync] [DecidablePred fun i ↦ isSync i ∧ isConc i] :
    concAmongSyncProportion S isSync isConc =
      ((S.filter fun i ↦ isSync i ∧ isConc i).card : ℝ) / ((S.filter isSync).card : ℝ) := by
  rw [concAmongSyncProportion]; congr

/-- The synchronizing proportion $\alpha$ lies in $[0, 1]$. -/
theorem syncProportion_mem_Icc (S : Finset ι) (isSync : ι → Prop) :
    syncProportion S isSync ∈ Set.Icc (0 : ℝ) 1 := by
  unfold syncProportion; classical
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le S isSync)
    (Nat.cast_nonneg _)⟩

/-- The concentrated-among-synchronizing proportion $x$ lies in $[0, 1]$. -/
theorem concAmongSyncProportion_mem_Icc (S : Finset ι) (isSync isConc : ι → Prop) :
    concAmongSyncProportion S isSync isConc ∈ Set.Icc (0 : ℝ) 1 := by
  unfold concAmongSyncProportion; classical
  have hle : (S.filter fun i ↦ isSync i ∧ isConc i).card ≤ (S.filter isSync).card :=
    Finset.card_le_card fun i hi ↦ by simp_all
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)⟩

/-- Unconditionally, $x\alpha$ equals the dataset fraction of concentrated synchronizing samples. -/
theorem concAmongSyncProportion_mul_syncProportion (S : Finset ι) (isSync isConc : ι → Prop)
    [DecidablePred fun i ↦ isSync i ∧ isConc i] :
    concAmongSyncProportion S isSync isConc * syncProportion S isSync =
      ((S.filter fun i ↦ isSync i ∧ isConc i).card : ℝ) / (S.card : ℝ) := by
  unfold concAmongSyncProportion syncProportion; classical
  by_cases hA : (S.filter isSync).card = 0
  · have hC : (S.filter fun i ↦ isSync i ∧ isConc i).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.card_le_card fun i hi ↦ by simp_all).trans hA.le)
    simp [hA, hC]
  · rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hA)]; congr 3; ext i; simp

/-- Expected classification accuracy of the baseline predictor over uniform `i ∈ S`. -/
noncomputable def baselineExpectedAccuracy (S : Finset ι) (isSync isConc : ι → Prop) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ i ∈ S, baselineCorrectProb isSync isConc i

/-- Expected true-positive rate of the baseline predictor over uniform `i ∈ S`. -/
noncomputable def baselineExpectedTP (S : Finset ι) (isSync isConc : ι → Prop) : ℝ := by
  classical exact (S.card : ℝ)⁻¹ * ∑ i ∈ S, if isSync i then baselinePredictProb isConc i else 0

/-- Expected false-positive rate of the baseline predictor over uniform `i ∈ S`. -/
noncomputable def baselineExpectedFP (S : Finset ι) (isSync isConc : ι → Prop) : ℝ := by
  classical exact (S.card : ℝ)⁻¹ * ∑ i ∈ S, if ¬ isSync i then baselinePredictProb isConc i else 0

/-- Expected false-negative rate of the baseline predictor over uniform `i ∈ S`. -/
noncomputable def baselineExpectedFN (S : Finset ι) (isSync isConc : ι → Prop) : ℝ := by
  classical exact (S.card : ℝ)⁻¹ * ∑ i ∈ S, if isSync i then 1 - baselinePredictProb isConc i else 0

/-- Expected recall $\mathrm{TP} / (\mathrm{TP} + \mathrm{FN})$ of the baseline predictor. -/
noncomputable def baselineExpectedRecall (S : Finset ι) (isSync isConc : ι → Prop) : ℝ :=
  let tp := baselineExpectedTP S isSync isConc; tp / (tp + baselineExpectedFN S isSync isConc)

/-- Expected precision $\mathrm{TP} / (\mathrm{TP} + \mathrm{FP})$ of the baseline predictor. -/
noncomputable def baselineExpectedPrecision (S : Finset ι) (isSync isConc : ι → Prop) : ℝ :=
  let tp := baselineExpectedTP S isSync isConc; tp / (tp + baselineExpectedFP S isSync isConc)

/-- Exact expected accuracy $\frac{1}{2} + \frac{x\alpha}{2}$ under a sound concentration rule. -/
theorem baselineExpectedAccuracy_eq {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    baselineExpectedAccuracy S isSync isConc =
      1 / 2 + concAmongSyncProportion S isSync isConc * syncProportion S isSync / 2 := by
  classical
  have hpt : ∀ i ∈ S, baselineCorrectProb isSync isConc i =
      (1 : ℝ) / 2 + if isSync i ∧ isConc i then (1 : ℝ) / 2 else 0 := fun i hi ↦ by
    by_cases hs : isSync i <;> by_cases hc : isConc i
    · simp [baselineCorrectProb, hs, hc]; norm_num
    · simp [baselineCorrectProb, hs, hc]
    · exact absurd (hsound i hi hc) hs
    · simp [baselineCorrectProb, hs, hc]; norm_num
  rw [baselineExpectedAccuracy, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, sum_ite_half, concAmongSyncProportion_mul_syncProportion]
  field_simp [Nat.cast_ne_zero.mpr hS.card_pos.ne']

/-- Decomposition $x\alpha + (1 - \alpha + (1 - x)\alpha)/2$ of baseline expected accuracy. -/
theorem baselineExpectedAccuracy_eq_paper_form {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    let α := syncProportion S isSync; let x := concAmongSyncProportion S isSync isConc
    baselineExpectedAccuracy S isSync isConc = x * α + (1 - α + (1 - x) * α) / 2 := by
  rw [baselineExpectedAccuracy_eq hS hsound]; ring

/-- Bounds $\frac{1}{2} \le \mathrm{Acc} \le \frac{1}{2} + \frac{\alpha}{2} \le 1$. -/
theorem baselineExpectedAccuracy_bounds {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    1 / 2 ≤ baselineExpectedAccuracy S isSync isConc ∧
      baselineExpectedAccuracy S isSync isConc ≤ 1 / 2 + syncProportion S isSync / 2 ∧
      1 / 2 + syncProportion S isSync / 2 ≤ 1 := by
  rw [baselineExpectedAccuracy_eq hS hsound]
  have ⟨hα0, hα1⟩ := syncProportion_mem_Icc S isSync
  have ⟨hx0, hx1⟩ := concAmongSyncProportion_mem_Icc S isSync isConc
  exact ⟨by linarith [mul_nonneg hx0 hα0], by linarith [mul_le_mul_of_nonneg_right hx1 hα0],
    by linarith⟩

/-- Balanced ($\alpha = 1/2$) accuracy equals $\frac{1}{2} + \frac{x}{4} \in [1/2, 3/4]$. -/
theorem baselineExpectedAccuracy_balanced {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i)
    (hbal : syncProportion S isSync = 1 / 2) :
    baselineExpectedAccuracy S isSync isConc = 1 / 2 + concAmongSyncProportion S isSync isConc / 4 ∧
      1 / 2 ≤ baselineExpectedAccuracy S isSync isConc ∧
      baselineExpectedAccuracy S isSync isConc ≤ 3 / 4 := by
  have ⟨h1, h2, _⟩ := baselineExpectedAccuracy_bounds hS hsound
  exact ⟨by rw [baselineExpectedAccuracy_eq hS hsound, hbal]; ring,
    h1, by rw [hbal] at h2; linarith⟩

/-- Exact expected true-positive rate $\alpha(1 + x)/2$. -/
theorem baselineExpectedTP_eq (S : Finset ι) (isSync isConc : ι → Prop) :
    baselineExpectedTP S isSync isConc =
      syncProportion S isSync * (1 + concAmongSyncProportion S isSync isConc) / 2 := by
  classical
  have hpt : ∀ i ∈ S, (if isSync i then baselinePredictProb isConc i else 0) =
      (if isSync i then (1 : ℝ) / 2 else 0) + (if isSync i ∧ isConc i then (1 : ℝ) / 2 else 0) :=
    fun i _ ↦ by by_cases hs : isSync i <;> by_cases hc : isConc i <;> simp [hs, hc]; norm_num
  rw [baselineExpectedTP, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_ite_half,
    sum_ite_half, show syncProportion S isSync * (1 + concAmongSyncProportion S isSync isConc) =
      syncProportion S isSync + concAmongSyncProportion S isSync isConc * syncProportion S isSync
      by ring, concAmongSyncProportion_mul_syncProportion, syncProportion]; ring

private theorem baselineExpectedTP_add_FN (S : Finset ι) (isSync isConc : ι → Prop) :
    baselineExpectedTP S isSync isConc + baselineExpectedFN S isSync isConc =
      syncProportion S isSync := by
  classical
  rw [baselineExpectedTP, baselineExpectedFN, ← mul_add, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ show (if isSync i then baselinePredictProb isConc i else 0) +
      (if isSync i then 1 - baselinePredictProb isConc i else 0) = if isSync i then (1 : ℝ) else 0
      by by_cases hs : isSync i <;> simp [hs]]
  simp [syncProportion]; ring

/-- Exact expected false-negative rate $\alpha(1 - x)/2$. -/
theorem baselineExpectedFN_eq (S : Finset ι) (isSync isConc : ι → Prop) :
    baselineExpectedFN S isSync isConc =
      syncProportion S isSync * (1 - concAmongSyncProportion S isSync isConc) / 2 := by
  linarith [baselineExpectedTP_add_FN S isSync isConc, baselineExpectedTP_eq S isSync isConc]

/-- Exact expected false-positive rate $(1 - \alpha)/2$ under a sound concentration rule. -/
theorem baselineExpectedFP_eq {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    baselineExpectedFP S isSync isConc = (1 - syncProportion S isSync) / 2 := by
  classical
  have hpt : ∀ i ∈ S, (if ¬ isSync i then baselinePredictProb isConc i else 0) =
      (1 : ℝ) / 2 - if isSync i then (1 : ℝ) / 2 else 0 := fun i hi ↦ by
    by_cases hs : isSync i
    · simp [hs]
    · have hc : ¬ isConc i := fun hc ↦ hs (hsound i hi hc); simp [hs, hc]
  rw [baselineExpectedFP, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, sum_ite_half, syncProportion]; field_simp [Nat.cast_ne_zero.mpr hS.card_pos.ne']

/-- Exact expected recall $(1 + x)/2$ whenever `S` contains a synchronizing sample. -/
theorem baselineExpectedRecall_eq {S : Finset ι} {isSync isConc : ι → Prop}
    (hsync : ∃ i ∈ S, isSync i) :
    baselineExpectedRecall S isSync isConc = (1 + concAmongSyncProportion S isSync isConc) / 2 := by
  classical
  obtain ⟨i₀, hi₀, hsync₀⟩ := hsync
  have hα : syncProportion S isSync ≠ 0 := div_ne_zero
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hsync₀⟩⟩)).ne'
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)).ne'
  simp only [baselineExpectedRecall]
  rw [baselineExpectedTP_add_FN, baselineExpectedTP_eq]; field_simp [hα]

/-- Exact expected precision $\alpha(1 + x)/(1 + \alpha x)$ under a sound concentration rule. -/
theorem baselineExpectedPrecision_eq {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    baselineExpectedPrecision S isSync isConc =
      syncProportion S isSync * (1 + concAmongSyncProportion S isSync isConc) /
        (1 + syncProportion S isSync * concAmongSyncProportion S isSync isConc) := by
  simp only [baselineExpectedPrecision, baselineExpectedTP_eq, baselineExpectedFP_eq hS hsound]
  set α := syncProportion S isSync; set x := concAmongSyncProportion S isSync isConc
  have hmul : 0 ≤ α * x := mul_nonneg (syncProportion_mem_Icc S isSync).1
    (concAmongSyncProportion_mem_Icc S isSync isConc).1
  rw [show α * (1 + x) / 2 + (1 - α) / 2 = (1 + α * x) / 2 by ring]
  field_simp [show 1 + α * x ≠ 0 by linarith]

/-- Expected baseline precision is always at least $\alpha$. -/
theorem baselineExpectedPrecision_ge_syncProportion {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i) :
    syncProportion S isSync ≤ baselineExpectedPrecision S isSync isConc := by
  rw [baselineExpectedPrecision_eq hS hsound]
  have ⟨hα0, hα1⟩ := syncProportion_mem_Icc S isSync
  have hx0 := (concAmongSyncProportion_mem_Icc S isSync isConc).1
  rw [le_div_iff₀ (by linarith [mul_nonneg hα0 hx0])]
  linarith [mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) hx0]

/-- When $0 < \alpha < 1$, baseline expected precision equals $\alpha$ iff $x = 0$. -/
theorem baselineExpectedPrecision_eq_syncProportion_iff {S : Finset ι} {isSync isConc : ι → Prop}
    (hS : S.Nonempty) (hsound : ∀ i ∈ S, isConc i → isSync i)
    (hα0 : 0 < syncProportion S isSync) (hα1 : syncProportion S isSync < 1) :
    baselineExpectedPrecision S isSync isConc = syncProportion S isSync ↔
      concAmongSyncProportion S isSync isConc = 0 := by
  rw [baselineExpectedPrecision_eq hS hsound]
  set α := syncProportion S isSync; set x := concAmongSyncProportion S isSync isConc
  have hx0 := (concAmongSyncProportion_mem_Icc S isSync isConc).1
  rw [div_eq_iff (by linarith [mul_nonneg hα0.le hx0] : 1 + α * x ≠ 0)]
  exact ⟨fun heq ↦ (mul_eq_zero.mp (by linarith : α * (1 - α) * x = 0)).resolve_left
    (mul_pos hα0 (sub_pos.mpr hα1)).ne', fun hx ↦ by rw [hx]; ring⟩

/-- Monotonicity of baseline expected accuracy under a stronger sound concentration detector. -/
theorem baselineExpectedAccuracy_mono {S : Finset ι} {isSync isConc₁ isConc₂ : ι → Prop}
    (hS : S.Nonempty) (hsound₂ : ∀ i ∈ S, isConc₂ i → isSync i)
    (hmono : ∀ i ∈ S, isConc₁ i → isConc₂ i) :
    baselineExpectedAccuracy S isSync isConc₁ ≤ baselineExpectedAccuracy S isSync isConc₂ := by
  classical
  rw [baselineExpectedAccuracy_eq hS (fun i hi hc ↦ hsound₂ i hi (hmono i hi hc)),
    baselineExpectedAccuracy_eq hS hsound₂, concAmongSyncProportion_mul_syncProportion,
    concAmongSyncProportion_mul_syncProportion]
  linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    (show (S.filter fun i ↦ isSync i ∧ isConc₁ i) ⊆ (S.filter fun i ↦ isSync i ∧ isConc₂ i) from
      fun i hi ↦ by rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, hmono i hi.1 hi.2.2⟩)) :
    ((S.filter fun i ↦ isSync i ∧ isConc₁ i).card : ℝ) ≤ _) (Nat.cast_nonneg S.card)]

/-- Trajectory concentration predicate at some time $t \in \{1, \dots, r\}$. -/
def concentratedBy {V Ω : Type*} (isConc : (V → Ω) → Prop) (r : ℕ) (traj : ℕ → V → Ω) : Prop :=
  ∃ t ∈ Finset.Icc 1 r, isConc (traj t)

/-- Definitional unfolding of `concentratedBy`. -/
theorem concentratedBy_def {V Ω : Type*} (isConc : (V → Ω) → Prop) (r : ℕ) (traj : ℕ → V → Ω) :
    concentratedBy isConc r traj ↔ ∃ t ∈ Finset.Icc 1 r, isConc (traj t) := by rfl

/-- Characterization of `concentratedBy` via bounded existential quantification. -/
@[simp] theorem concentratedBy_iff {V Ω : Type*} (isConc : (V → Ω) → Prop) (r : ℕ)
    (traj : ℕ → V → Ω) :
    concentratedBy isConc r traj ↔ ∃ t ∈ Finset.Icc 1 r, isConc (traj t) := by rfl

/-- Increasing the observation horizon $r_1 \le r_2$ preserves early concentration. -/
theorem concentratedBy_mono {V Ω : Type*} {isConc : (V → Ω) → Prop} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {traj : ℕ → V → Ω} (h : concentratedBy isConc r₁ traj) : concentratedBy isConc r₂ traj :=
  let ⟨t, ht, hc⟩ := h; ⟨t, Finset.Icc_subset_Icc_right hr ht, hc⟩

/-- Baseline expected accuracy on `Dynamics.IsEventuallySynchronized` is nondecreasing in $r$. -/
theorem baselineExpectedAccuracy_mono_horizon {V Ω : Type*} {S : Finset ι}
    {traj : ι → ℕ → V → Ω} {isConc : (V → Ω) → Prop} {r₁ r₂ : ℕ} (hS : S.Nonempty) (hr : r₁ ≤ r₂)
    (hsound : ∀ i ∈ S, ∀ t ∈ Finset.Icc 1 r₂,
      isConc (traj i t) → Dynamics.IsEventuallySynchronized (traj i)) :
    let isSync := fun i ↦ Dynamics.IsEventuallySynchronized (traj i)
    baselineExpectedAccuracy S isSync (fun i ↦ concentratedBy isConc r₁ (traj i)) ≤
      baselineExpectedAccuracy S isSync (fun i ↦ concentratedBy isConc r₂ (traj i)) :=
  baselineExpectedAccuracy_mono hS (fun i hi ⟨t, ht, hc⟩ ↦ hsound i hi t ht hc)
    fun _ _ h ↦ concentratedBy_mono hr h

end BaselinePredictor

/-! ### Part 2: Ensemble Prediction Rule -/

section EnsemblePredictor

/-- Mean ensemble score $\hat{f} = k_{\mathrm{test}}^{-1} \sum_i f_i$ of local predictions. -/
noncomputable def ensembleScore {k_test : ℕ} (preds : Fin k_test → ℝ) : ℝ :=
  (k_test : ℝ)⁻¹ * ∑ i : Fin k_test, preds i

/-- Definitional unfolding of `ensembleScore`. -/
theorem ensembleScore_def {k_test : ℕ} (preds : Fin k_test → ℝ) :
    ensembleScore preds = (k_test : ℝ)⁻¹ * ∑ i : Fin k_test, preds i := by rfl

/-- Thresholded ensemble prediction $\mathbf{1}(\hat{f} > \theta) \in \{0, 1\}$. -/
noncomputable def ensemblePredict {k_test : ℕ} (θ : ℝ) (preds : Fin k_test → ℝ) : ℝ := by
  classical exact if θ < ensembleScore preds then 1 else 0

/-- `ensemblePredict` outputs $1$ iff the ensemble score strictly exceeds $\theta$. -/
@[simp] theorem ensemblePredict_eq_one_iff {k_test : ℕ} (θ : ℝ) (preds : Fin k_test → ℝ) :
    ensemblePredict θ preds = 1 ↔ θ < ensembleScore preds := by
  classical unfold ensemblePredict; split_ifs with h <;> simp [h]

/-- `ensemblePredict` outputs $0$ iff the ensemble score is at most $\theta$. -/
@[simp] theorem ensemblePredict_eq_zero_iff {k_test : ℕ} (θ : ℝ) (preds : Fin k_test → ℝ) :
    ensemblePredict θ preds = 0 ↔ ensembleScore preds ≤ θ := by
  classical unfold ensemblePredict
  split_ifs with h <;> simp [h, le_of_not_gt, not_le.mpr]

/-- When all local predictions lie in $[0, 1]$, the ensemble score lies in $[0, 1]$. -/
theorem ensembleScore_mem_Icc {k_test : ℕ} {preds : Fin k_test → ℝ}
    (h : ∀ i, preds i ∈ Set.Icc (0 : ℝ) 1) : ensembleScore preds ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ (h i).1), ?_⟩
  rw [ensembleScore, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (h i).2)
    (Nat.cast_nonneg _)

/-- On a nonempty ensemble, unanimous local predictions equal to `c` give score `c`. -/
theorem ensembleScore_const {k_test : ℕ} (hk : 0 < k_test) {preds : Fin k_test → ℝ} {c : ℝ}
    (hc : ∀ i, preds i = c) : ensembleScore preds = c := by
  simp [ensembleScore, hc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hk.ne' : (k_test : ℝ) ≠ 0)]

/-- Unanimous positive predictions yield output $1$ for every threshold $\theta < 1$. -/
theorem ensemblePredict_eq_one_of_all_one {k_test : ℕ} (hk : 0 < k_test) {preds : Fin k_test → ℝ}
    (h1 : ∀ i, preds i = 1) {θ : ℝ} (hθ : θ < 1) : ensemblePredict θ preds = 1 :=
  (ensemblePredict_eq_one_iff θ preds).mpr ((ensembleScore_const hk h1).symm ▸ hθ)

/-- Unanimous zero predictions yield output $0$ for every threshold $\theta \ge 0$. -/
theorem ensemblePredict_eq_zero_of_all_zero {k_test : ℕ} {preds : Fin k_test → ℝ}
    (h0 : ∀ i, preds i = 0) {θ : ℝ} (hθ : 0 ≤ θ) : ensemblePredict θ preds = 0 := by
  rw [ensemblePredict_eq_zero_iff]; simp [ensembleScore, h0, hθ]

/-- Ensemble prediction is antitone in the threshold $\theta$. -/
theorem ensemblePredict_anti {k_test : ℕ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (preds : Fin k_test → ℝ) :
    ensemblePredict θ₂ preds ≤ ensemblePredict θ₁ preds := by
  classical unfold ensemblePredict
  split_ifs with h₂ h₁ <;> first | exact le_rfl | exact absurd (lt_of_le_of_lt hθ h₂) h₁ | norm_num

/-- At $\theta = 1/2$, binary $\{0, 1\}$ ensemble prediction equals strict majority voting. -/
theorem ensemblePredict_half_eq_one_iff {k_test : ℕ} {preds : Fin k_test → ℝ}
    [DecidablePred fun i ↦ preds i = 1] (hbin : ∀ i, preds i = 0 ∨ preds i = 1) :
    ensemblePredict (1 / 2) preds = 1 ↔
      k_test < 2 * (Finset.univ.filter fun i ↦ preds i = 1).card := by
  rw [ensemblePredict_eq_one_iff, ensembleScore,
    show ∑ i : Fin k_test, preds i = ((Finset.univ.filter fun i ↦ preds i = 1).card : ℝ) by
      simp [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
        show preds i = if preds i = 1 then (1 : ℝ) else 0 by rcases hbin i with h | h <;> simp [h]]]
  by_cases hk : k_test = 0
  · subst hk; simp
  · rw [← div_eq_inv_mul, lt_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))]
    set c := (Finset.univ.filter fun i ↦ preds i = 1).card
    refine ⟨fun h ↦ by exact_mod_cast (by linarith : (k_test : ℝ) < 2 * (c : ℝ)), fun h ↦ ?_⟩
    have : (k_test : ℝ) < 2 * (c : ℝ) := by exact_mod_cast h
    linarith

end EnsemblePredictor

/-! ### Part 3: Newman--Watts--Strogatz Expected Edge Count -/

section NWSRandomGraph

/-- Initial $2m$-regular circulant ring graph on `Fin n` ($m$ nearest neighbors per side). -/
def circulantRingGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) ≤ m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `circulantRingGraph`. -/
instance instDecidableRelCirculantRingGraphAdj (n m : ℕ) :
    DecidableRel (circulantRingGraph n m).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) ≤ m))

/-- Adjacency characterization for `circulantRingGraph`. -/
theorem circulantRingGraph_adj (n m : ℕ) (u v : Fin n) :
    (circulantRingGraph n m).Adj u v ↔
      u ≠ v ∧ min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) ≤ m := by rfl

private theorem mod_sub_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with h
  · rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem mod_sub_add_mod_sub {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (u.val + n - v.val) % n + (v.val + n - u.val) % n = n := by
  have : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  rw [mod_sub_eq u.isLt v.isLt, mod_sub_eq v.isLt u.isLt]; split_ifs <;> omega

private theorem mod_add_sub_cancel {n : ℕ} (v : Fin n) {d : ℕ} (hd : d < n) :
    ((v.val + d) % n + n - v.val) % n = d := by
  have hv := v.isLt; rw [mod_sub_eq (Nat.mod_lt _ (by omega)) hv]
  by_cases h : v.val + d < n
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

private theorem mod_sub_sub_cancel {n : ℕ} (v : Fin n) {d : ℕ} (hd : d < n) :
    (v.val + n - (v.val + n - d) % n) % n = d := by
  rw [mod_sub_eq v.isLt (Nat.mod_lt _ (by omega)), mod_sub_eq v.isLt hd]; split_ifs <;> omega

/-- Exact identity identifying `circulantRingGraph n m` (`[NeZero n]`) with Mathlib's canonical
`SimpleGraph.circulantGraph` on `Fin n` with jump set $\{1, \dots, m\}$. -/
theorem circulantRingGraph_eq_circulantGraph (n : ℕ) [NeZero n] (m : ℕ) :
    circulantRingGraph n m =
      SimpleGraph.circulantGraph ((fun d : ℕ ↦ Fin.ofNat n d) '' Set.Icc 1 m) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  ext u v
  simp only [circulantRingGraph_adj, SimpleGraph.circulantGraph_adj, Set.mem_image, Set.mem_Icc]
  refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    intro hmin
    rcases min_le_iff.mp hmin with h1 | h2
    · left
      refine ⟨(u.val + n - v.val) % n, ⟨?_, h1⟩, ?_⟩
      · rw [mod_sub_eq u.isLt v.isLt]; split_ifs <;> omega
      · ext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), mod_sub_eq u.isLt v.isLt]
        split_ifs with hvu
        · exact (Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hvu)).symm
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · right
      refine ⟨(v.val + n - u.val) % n, ⟨?_, h2⟩, ?_⟩
      · rw [mod_sub_eq v.isLt u.isLt]; split_ifs <;> omega
      · ext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), mod_sub_eq v.isLt u.isLt]
        split_ifs with huv'
        · exact (Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr huv')).symm
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
  · rintro (⟨d, ⟨hd1, hdm⟩, hd⟩ | ⟨d, ⟨hd1, hdm⟩, hd⟩)
    · apply min_le_of_left_le
      by_cases hdn : d < n
      · have hval : d = (u - v).val := by
          have := congrArg Fin.val hd
          rwa [Fin.val_ofNat, Nat.mod_eq_of_lt hdn] at this
        have hsub : (u.val + n - v.val) % n = (u - v).val := by
          rw [mod_sub_eq u.isLt v.isLt]; split_ifs with hvu
          · exact (Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hvu)).symm
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
        omega
      · exact le_trans (le_of_lt (Nat.mod_lt _ (by omega))) (by omega)
    · apply min_le_of_right_le
      by_cases hdn : d < n
      · have hval : d = (v - u).val := by
          have := congrArg Fin.val hd
          rwa [Fin.val_ofNat, Nat.mod_eq_of_lt hdn] at this
        have hsub : (v.val + n - u.val) % n = (v - u).val := by
          rw [mod_sub_eq v.isLt u.isLt]; split_ifs with huv'
          · exact (Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr huv')).symm
          · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
        omega
      · exact le_trans (le_of_lt (Nat.mod_lt _ (by omega))) (by omega)

/-- Every vertex in `circulantRingGraph n m` has exact degree $2m$ whenever $2m < n$. -/
theorem circulantRingGraph_degree {n m : ℕ} (hm : 2 * m < n) (v : Fin n) :
    (circulantRingGraph n m).degree v = 2 * m := by
  have hn : 0 < n := by omega
  have hzero : (v.val + n - v.val) % n = 0 := by rw [show v.val + n - v.val = n by omega]; simp
  let fwd : ℕ → Fin n := fun d ↦ ⟨(v.val + d) % n, Nat.mod_lt _ hn⟩
  let bwd : ℕ → Fin n := fun d ↦ ⟨(v.val + n - d) % n, Nat.mod_lt _ hn⟩
  have hnb : (circulantRingGraph n m).neighborFinset v =
      (Finset.Icc 1 m).image fwd ∪ (Finset.Icc 1 m).image bwd := by
    ext u; simp only [SimpleGraph.mem_neighborFinset, circulantRingGraph_adj, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨hvu, hmin⟩
      have hv := v.isLt; have hu := u.isLt; have hne : u.val ≠ v.val := fun h ↦ hvu (Fin.ext h.symm)
      rcases min_le_iff.mp hmin with h1 | h2
      · right; refine ⟨(v.val + n - u.val) % n, ⟨by rw [mod_sub_eq hv hu]; split_ifs <;> omega, h1⟩,
          Fin.ext ?_⟩
        dsimp [bwd]; rw [mod_sub_eq hv (Nat.mod_lt _ hn), mod_sub_eq hv hu]; split_ifs <;> omega
      · left; refine ⟨(u.val + n - v.val) % n, ⟨by rw [mod_sub_eq hu hv]; split_ifs <;> omega, h2⟩,
          Fin.ext ?_⟩
        dsimp [fwd]; rw [mod_sub_eq hu hv]; split_ifs with h
        · rw [show v.val + (u.val - v.val) = u.val by omega, Nat.mod_eq_of_lt hu]
        · rw [show v.val + (u.val + n - v.val) = u.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · rintro (⟨d, ⟨hd1, hdm⟩, rfl⟩ | ⟨d, ⟨hd1, hdm⟩, rfl⟩)
      · have hc := mod_add_sub_cancel v (d := d) (by omega)
        refine ⟨fun heq ↦ ?_, min_le_of_right_le (hc.le.trans hdm)⟩
        rw [show (v.val + d) % n = v.val from congrArg Fin.val heq.symm, hzero] at hc; omega
      · have hc := mod_sub_sub_cancel v (d := d) (by omega)
        refine ⟨fun heq ↦ ?_, min_le_of_left_le (hc.le.trans hdm)⟩
        rw [show (v.val + n - d) % n = v.val from congrArg Fin.val heq.symm, hzero] at hc; omega
  have hdisj : Disjoint ((Finset.Icc 1 m).image fwd) ((Finset.Icc 1 m).image bwd) := by
    rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨d₁, ⟨_, _⟩, rfl⟩ := h1; obtain ⟨d₂, ⟨_, _⟩, heq⟩ := h2
    have hc1 := mod_add_sub_cancel v (d := d₁) (by omega)
    have hc2 : (v.val + n - (v.val + d₁) % n) % n = d₂ := by
      rw [show (v.val + d₁) % n = (v.val + n - d₂) % n from congrArg Fin.val heq.symm]
      exact mod_sub_sub_cancel v (by omega)
    have hsum := mod_sub_add_mod_sub (show fwd d₁ ≠ v from fun h ↦ by
      rw [show (v.val + d₁) % n = v.val from congrArg Fin.val h, hzero] at hc1; omega)
    dsimp [fwd] at hsum; omega
  have hinj_fwd : Set.InjOn fwd (Finset.Icc 1 m : Set ℕ) := fun d₁ hd₁ d₂ hd₂ h ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd₁ hd₂
    rw [← mod_add_sub_cancel v (d := d₁) (by omega), ← mod_add_sub_cancel v (d := d₂) (by omega),
      show (v.val + d₁) % n = (v.val + d₂) % n from congrArg Fin.val h]
  have hinj_bwd : Set.InjOn bwd (Finset.Icc 1 m : Set ℕ) := fun d₁ hd₁ d₂ hd₂ h ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd₁ hd₂
    rw [← mod_sub_sub_cancel v (d := d₁) (by omega), ← mod_sub_sub_cancel v (d := d₂) (by omega),
      show (v.val + n - d₁) % n = (v.val + n - d₂) % n from congrArg Fin.val h]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj_fwd, Finset.card_image_of_injOn hinj_bwd, Nat.card_Icc]; omega

/-- Exact edge count $nm$ of `circulantRingGraph n m` for $2m < n$. -/
theorem circulantRingGraph_card_edgeFinset {n m : ℕ} (hm : 2 * m < n) :
    (circulantRingGraph n m).edgeFinset.card = n * m := by
  have hhs := (circulantRingGraph n m).sum_degrees_eq_twice_card_edges
  simp only [circulantRingGraph_degree hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hhs
  linarith

/-- Every vertex in `circulantRingGraph n m` ($2m < n$) has $n - 2m - 1$ non-neighbors. -/
theorem circulantRingGraph_card_nonNeighbors {n m : ℕ} (hm : 2 * m < n) (v : Fin n) :
    ((Finset.univ.erase v) \ (circulantRingGraph n m).neighborFinset v).card = n - 2 * m - 1 := by
  have hsub : (circulantRingGraph n m).neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hu; exact Finset.mem_erase.mpr ⟨hu.ne.symm, by simp⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree, circulantRingGraph_degree hm]; omega

/-- Exact initial non-edge count $\binom{n}{2} - nm$ of `circulantRingGraph n m` ($2m < n$). -/
theorem circulantRingGraph_card_nonEdges {n m : ℕ} (hm : 2 * m < n) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset \ (circulantRingGraph n m).edgeFinset).card =
      n.choose 2 - n * m := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (SimpleGraph.edgeFinset_mono le_top),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    circulantRingGraph_card_edgeFinset hm]

/-- Twice the initial non-edge count equals $n(n - 2m - 1)$ for $2m + 1 \le n$. -/
theorem two_mul_card_nonEdges {n m : ℕ} (hm : 2 * m + 1 ≤ n) :
    2 * (n.choose 2 - n * m) = n * (n - 2 * m - 1) := by
  have hch : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rw [Nat.mul_sub, hch, show 2 * (n * m) = n * (2 * m) by ring, ← Nat.mul_sub]; congr 1; omega

/-- Probability $1 - (1 - r)^M$ of adding a non-edge in $M$ independent Bernoulli($r$) trials. -/
def nwsEdgeAddProb (r : ℝ) (M : ℕ) : ℝ := 1 - (1 - r) ^ M

/-- For $r \in [0, 1]$, `nwsEdgeAddProb r M` lies in $[0, 1]$. -/
theorem nwsEdgeAddProb_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    nwsEdgeAddProb r M ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold nwsEdgeAddProb; linarith [pow_le_one₀ (sub_nonneg.mpr hr1) (n := M) (by linarith)],
   by unfold nwsEdgeAddProb; linarith [pow_nonneg (sub_nonneg.mpr hr1) M]⟩

/-- First-order union-bound upper estimate $1 - (1 - r)^M \le Mr$ for $r \in [0, 1]$. -/
theorem nwsEdgeAddProb_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    nwsEdgeAddProb r M ≤ (M : ℝ) * r := by
  induction M with
  | zero => simp [nwsEdgeAddProb]
  | succ M ih =>
    have : (1 - r) ^ M ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith)
    rw [show nwsEdgeAddProb r (M + 1) = nwsEdgeAddProb r M + r * (1 - r) ^ M by
      simp only [nwsEdgeAddProb, pow_succ]; ring]; push_cast; nlinarith

/-- Second-order Bonferroni lower estimate $Mr - \binom{M}{2} r^2 \le 1 - (1 - r)^M$. -/
theorem mul_sub_choose_two_le_nwsEdgeAddProb {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ) :
    (M : ℝ) * r - (M.choose 2 : ℝ) * r ^ 2 ≤ nwsEdgeAddProb r M := by
  induction M with
  | zero => simp [nwsEdgeAddProb]
  | succ M ih =>
    have hpow : 1 - (M : ℝ) * r ≤ (1 - r) ^ M := by
      have h := nwsEdgeAddProb_le_mul hr0 hr1 M; unfold nwsEdgeAddProb at h; linarith
    have hch : ((M + 1).choose 2 : ℝ) = (M.choose 2 : ℝ) + (M : ℝ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
        (M + 1).choose 2 = M.choose 2 + M)
    rw [show nwsEdgeAddProb r (M + 1) = nwsEdgeAddProb r M + r * (1 - r) ^ M by
      simp only [nwsEdgeAddProb, pow_succ]; ring, hch]
    push_cast; nlinarith [mul_le_mul_of_nonneg_left hpow hr0]

/-- Exact Binomial expectation $\sum_{j=0}^{N} j \binom{N}{j} q^j (1 - q)^{N - j} = N q$. -/
theorem binomial_expectation (N : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (N + 1),
      (j : ℝ) * (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j) = (N : ℝ) * q := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        ((j + 1 : ℕ) : ℝ) * ((N + 1).choose (j + 1) : ℝ) * q ^ (j + 1) *
            (1 - q) ^ (N + 1 - (j + 1)) =
          ((N + 1 : ℕ) : ℝ) * q * (q ^ j * (1 - q) ^ (N - j) * (N.choose j : ℝ)) := fun j _ ↦ by
      have hch : ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) =
          ((N + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N j
      rw [Nat.succ_sub_succ N j, pow_succ]
      calc _ = (((N + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (q * (q ^ j * (1 - q) ^ (N - j))) := by ring
        _ = _ := by rw [← hch]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow q (1 - q) N]; simp

/-- Expected edge count of $\mathrm{NWS}(n, 2m, p, M)$: ring edges plus Binomial non-edge sum. -/
noncomputable def nwsExpectedEdges (n m : ℕ) (p : ℝ) (M : ℕ) : ℝ :=
  let G₀ := circulantRingGraph n m
  let N := ((⊤ : SimpleGraph (Fin n)).edgeFinset \ G₀.edgeFinset).card
  let q := nwsEdgeAddProb (p / ((n : ℝ) - 2 * (m : ℝ) - 1)) M
  (G₀.edgeFinset.card : ℝ) +
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) * (N.choose j : ℝ) * q ^ j * (1 - q) ^ (N - j)

/-- Exact closed-form expected edge count of $\mathrm{NWS}(n, 2m, p, M)$ for $2m + 1 < n$. -/
theorem nwsExpectedEdges_eq {n m : ℕ} (hm : 2 * m + 1 < n) (p : ℝ) (M : ℕ) :
    nwsExpectedEdges n m p M = (n : ℝ) * (2 * (m : ℝ)) / 2 +
      (n : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 1) / 2 *
        (1 - (1 - p / ((n : ℝ) - 2 * (m : ℝ) - 1)) ^ M) := by
  rw [nwsExpectedEdges, binomial_expectation, circulantRingGraph_card_edgeFinset (by omega),
    circulantRingGraph_card_nonEdges (by omega), nwsEdgeAddProb]
  have hcast : ((2 * (n.choose 2 - n * m) : ℕ) : ℝ) = ((n * (n - 2 * m - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast (two_mul_card_nonEdges (by omega))
  have hsub : ((n - 2 * m - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hsub] at hcast
  rw [show ((n.choose 2 - n * m : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 2 * (m : ℝ) - 1) / 2 by linarith,
    Nat.cast_mul]; ring

/-- Non-asymptotic bounds comparing `nwsExpectedEdges` to the linear approximation $nm + npM/2$. -/
theorem nwsExpectedEdges_bounds {n m : ℕ} (hm : 2 * m + 1 < n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ (n : ℝ) - 2 * (m : ℝ) - 1) (M : ℕ) :
    let d := (n : ℝ) - 2 * (m : ℝ) - 1
    (n : ℝ) * (2 * (m : ℝ)) / 2 + (n : ℝ) * p * (M : ℝ) / 2 -
        (M.choose 2 : ℝ) * (n : ℝ) * p ^ 2 / (2 * d) ≤ nwsExpectedEdges n m p M ∧
      nwsExpectedEdges n m p M ≤ (n : ℝ) * (2 * (m : ℝ)) / 2 + (n : ℝ) * p * (M : ℝ) / 2 := by
  intro d; have hlt : (2 * m + 1 : ℝ) < (n : ℝ) := by exact_mod_cast hm
  have hd : 0 < d := by linarith
  have hc : 0 ≤ (n : ℝ) * d / 2 := by positivity
  rw [nwsExpectedEdges_eq hm]
  have hlo := mul_le_mul_of_nonneg_left
    (mul_sub_choose_two_le_nwsEdgeAddProb (div_nonneg hp0 hd.le) ((div_le_one hd).mpr hp1) M) hc
  have hup := mul_le_mul_of_nonneg_left
    (nwsEdgeAddProb_le_mul (div_nonneg hp0 hd.le) ((div_le_one hd).mpr hp1) M) hc
  rw [nwsEdgeAddProb, show (n : ℝ) * d / 2 * ((M : ℝ) * (p / d) - (M.choose 2 : ℝ) * (p / d) ^ 2) =
      (n : ℝ) * p * (M : ℝ) / 2 - (M.choose 2 : ℝ) * (n : ℝ) * p ^ 2 / (2 * d) by
    field_simp [hd.ne']] at hlo
  rw [nwsEdgeAddProb, show (n : ℝ) * d / 2 * ((M : ℝ) * (p / d)) =
      (n : ℝ) * p * (M : ℝ) / 2 by field_simp [hd.ne']] at hup
  exact ⟨by linarith, by linarith⟩

/-- Exact discrepancy between $n^2 p M / (2(n - 2m - 1))$ and $n p M / 2$. -/
theorem nws_linear_vs_quadratic_diff {n m : ℕ} (hm : 2 * m + 1 < n) (p : ℝ) (M : ℕ) :
    (n : ℝ) ^ 2 * p * (M : ℝ) / (2 * ((n : ℝ) - 2 * (m : ℝ) - 1)) - (n : ℝ) * p * (M : ℝ) / 2 =
      (n : ℝ) * (2 * (m : ℝ) + 1) * p * (M : ℝ) / (2 * ((n : ℝ) - 2 * (m : ℝ) - 1)) := by
  have hlt : (2 * m + 1 : ℝ) < (n : ℝ) := by exact_mod_cast hm
  field_simp [show (n : ℝ) - 2 * (m : ℝ) - 1 ≠ 0 by linarith]; ring

/-- The expression $(1 - (1 - r))^M$ simplifies identically to $r^M$. -/
theorem nws_printed_prob_eq_pow (r : ℝ) (M : ℕ) : (1 - (1 - r)) ^ M = r ^ M := by ring

/-- For $r \in (0, 1)$ and $M \ge 2$, $(1 - (1 - r))^M < 1 - (1 - r)^M$. -/
theorem nws_printed_prob_ne_true_prob {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {M : ℕ} (hM : 2 ≤ M) :
    (1 - (1 - r)) ^ M < nwsEdgeAddProb r M := by
  rw [nws_printed_prob_eq_pow, nwsEdgeAddProb]
  have h1 := pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega : 1 < M)
  have h2 := pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hr1) (by linarith) (by omega : 1 < M)
  simp only [pow_one] at h1 h2; linarith

/-- Concrete witness at $n = 15$, $k = 2$ ($m = 1$), $p = 0.65$, $M = 2$. -/
theorem nws_erratum_witness_n15 :
    let r : ℝ := (65 / 100 : ℝ) / ((15 : ℝ) - 2 * (1 : ℕ) - 1)
    (1 - (1 - r)) ^ 2 < nwsEdgeAddProb r 2 :=
  nws_printed_prob_ne_true_prob (by norm_num) (by norm_num) le_rfl

/-- For nonzero $p$ and $2m + 3 < n$, $p / (n - 2m - 3) \ne p / (n - 2m - 1)$. -/
theorem nws_nonNeighbor_denom_ne {n m : ℕ} (hm : 2 * m + 3 < n) {p : ℝ} (hp : p ≠ 0) :
    p / ((n : ℝ) - 2 * (m : ℝ) - 3) ≠ p / ((n : ℝ) - 2 * (m : ℝ) - 1) := by
  have hlt : (2 * m + 3 : ℝ) < (n : ℝ) := by exact_mod_cast hm
  intro heq; rw [div_eq_div_iff (by linarith) (by linarith)] at heq
  exact hp ((mul_eq_zero.mp (by linarith : p * 2 = 0)).resolve_right (by norm_num))

end NWSRandomGraph

end Papers.arxiv_2012_14048
