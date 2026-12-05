module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07933.FiniteSupportATP1
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.Thresholds

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf

/-!
# Backward Bellman Decomposition and Running-Max Truncation Estimates for `ATP₁`

This module develops the typewise reward decomposition and backward Bellman value function
`atp1SubVal` for the adaptive threshold policy `ATP₁` (`FiniteSupportATP1`), proves that
`atp1SubVal` equals the expected type-`i` reward along `arrivalMeasure`, defines the horizon
cutoff index `atp1SubCutIndex`, and proves the running-max CDF and first-moment estimates used
in the inductive regret step of Lemma 7.

## Main declarations

* `subMaxReward`: maximum reward `r_{max}^i` over resources for request type `i`.
* `atp1SubReward`, `policyReward_atp1Policy_eq_sum`, `expectedPolicyReward_atp1Policy_eq_sum`:
  pathwise and expected decomposition of `ATP₁` reward across request types.
* `atp1SubVal`, `measurable_atp1SubVal`, `atp1SubVal_bounds`, `atp1SubVal_eq_integral`:
  backward Bellman recursion for sub-problem `i` and identity with `∫ atp1SubReward`.
* `atp1SubCutIndex`, `atp1SubCutIndex_mono`, `subLPThreshold_le_ofReal_ωbar`: horizon cutoff
  index `K_i` from equation (18) guaranteeing thresholds remain at most `\bar{\omega}`.
* `runningMax`, `subCut`, `subNextRow`, `cdf_mu_sub_cdf_runningMax_le`,
  `integral_Ioc_id_runningMax_le`: monotone subsequence truncation bounds for Lemma 7.

## Source correspondence

* Section 3.3, equations (16)–(17) and equation (18) (`arXiv:2012.07933v2`).
* Appendix F, Claims 1–4 and first-moment truncation estimates.

## Formalization Notes

See `Papers/arxiv-2012.07933/Errata.lean` regarding the required boundary condition
`0 < F_i(\bar{\omega})` in equation (18).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_07933

/-! ### Reward decomposition and backward Bellman recursion -/

/-- Maximum single-request reward `r_{max}^i = \max_j r_{ij}` for type `i` (`0` when `m = 0`). -/
noncomputable def subMaxReward {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) : ℝ :=
  sortedReward M i 0

/-- Unfolding lemma for `subMaxReward`. -/
theorem subMaxReward_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    subMaxReward M i = sortedReward M i 0 := (rfl)

/-- Nonnegativity of `subMaxReward M i`. -/
theorem subMaxReward_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    0 ≤ subMaxReward M i :=
  sortedReward_nonneg M i 0

/-- Every resource reward `M.r i j` is bounded above by `subMaxReward M i`. -/
theorem reward_le_subMaxReward {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (j : Fin m) : M.r i j ≤ subMaxReward M i := by
  rw [subMaxReward_def]; let k := (subLPOrder M i).symm j
  rw [show M.r i j = sortedReward M i k.1 by
    rw [sortedReward_lt M i k.isLt, Fin.eta, Equiv.apply_symm_apply]]
  exact sortedReward_antitone M i (Nat.zero_le k.1)

/-- Type-`i` sub-problem reward collected by `atp1Policy M cStart T` along sample path `I`. -/
noncomputable def atp1SubReward {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) (i : Fin n) (I : SamplePath m T) : ℝ :=
  ∑ t : Fin T, if (I t).1 = M.r i then
    ∑ j : Fin m, M.r i j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0

/-- Unfolding lemma for `atp1SubReward`. -/
theorem atp1SubReward_def {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) (i : Fin n) (I : SamplePath m T) :
    atp1SubReward M cStart T i I =
      ∑ t : Fin T, if (I t).1 = M.r i then
        ∑ j : Fin m, M.r i j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0 :=
  (rfl)

/-- Measurability of `atp1SubReward M cStart T i` on `SamplePath m T`. -/
theorem measurable_atp1SubReward {m n T : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (i : Fin n) : Measurable (atp1SubReward M cStart T i) := by
  rw [show atp1SubReward M cStart T i = fun I ↦ ∑ t : Fin T, if (I t).1 = M.r i then
      ∑ j : Fin m, M.r i j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0 from
    funext (atp1SubReward_def M cStart T i)]
  refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_
    (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply j).comp ((atp1Policy M cStart T).measurable_assign t)).comp
        (measurable_prefixPath t))) measurable_const
  rw [show {I : SamplePath m T | (I t).1 = M.r i} = ⋂ j : Fin m, {I | (I t).1 j = M.r i j} by
    ext I; simp [funext_iff]]
  exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
    ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_pi_apply t))) measurable_const

/-- Integrability of `atp1SubReward M cStart T i` under `arrivalMeasure M.arrivalMeasure T`. -/
theorem integrable_atp1SubReward {m n T : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (i : Fin n) :
    Integrable (atp1SubReward M cStart T i) (arrivalMeasure M.arrivalMeasure T) := by
  refine Integrable.of_bound (measurable_atp1SubReward M cStart i).aestronglyMeasurable
    ((T : ℝ) * subMaxReward M i) (ae_of_all _ fun I ↦ ?_)
  have h0 : 0 ≤ atp1SubReward M cStart T i I := by
    rw [atp1SubReward_def]; refine Finset.sum_nonneg fun t _ ↦ ?_; split_ifs
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (M.r_nonneg i j) (by
        rcases (atp1Policy M cStart T).zero_or_one t (prefixPath I t) j with h | h <;> linarith)
    · exact le_rfl
  have hle : atp1SubReward M cStart T i I ≤ (T : ℝ) * subMaxReward M i := by
    rw [atp1SubReward_def]
    calc ∑ t : Fin T, _ ≤ ∑ _t : Fin T, subMaxReward M i := by
          refine Finset.sum_le_sum fun t _ ↦ ?_; split_ifs
          · calc ∑ j : Fin m, M.r i j * (atp1Policy M cStart T).assign t (prefixPath I t) j
                ≤ ∑ j : Fin m, subMaxReward M i *
                    (atp1Policy M cStart T).assign t (prefixPath I t) j :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                    (reward_le_subMaxReward M i j) (by
                      rcases (atp1Policy M cStart T).zero_or_one t (prefixPath I t) j with
                        h | h <;> linarith)
              _ = subMaxReward M i *
                    ∑ j, (atp1Policy M cStart T).assign t (prefixPath I t) j := by
                  rw [Finset.mul_sum]
              _ ≤ subMaxReward M i * 1 := mul_le_mul_of_nonneg_left
                  ((atp1Policy M cStart T).sum_le_one t (prefixPath I t)) (subMaxReward_nonneg M i)
              _ = subMaxReward M i := mul_one _
          · exact subMaxReward_nonneg M i
      _ = (T : ℝ) * subMaxReward M i := by simp
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle

/-- Exact pathwise decomposition of `policyReward (atp1Policy M cStart T) I` into the sum of
typewise rewards `∑ i, atp1SubReward M cStart T i I`. -/
theorem policyReward_atp1Policy_eq_sum {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) (I : SamplePath m T) :
    policyReward (atp1Policy M cStart T) I = ∑ i : Fin n, atp1SubReward M cStart T i I := by
  rw [policyReward_def]; simp_rw [atp1SubReward_def]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hex : ∃ i : Fin n, (I t).1 = M.r i
  · obtain ⟨i₀, hi₀⟩ := hex; rw [Finset.sum_eq_single i₀]
    · simp only [eq_true hi₀, ↓reduceIte]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hi₀]
    · intro i _ hii₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd (M.r_inj (h.symm.trans hi₀)) hii₀
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ hex]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnone : atp1Choice M cStart T t (prefixPath I t) = none := by
      classical
      rw [atp1Choice_def, atp1Step_def]; by_cases hm : 0 < m
      · have hno : ¬ ∃ i : Fin n, (prefixPath I t (Fin.last t.1)).1 = M.r i := by
          rw [show (prefixPath I t (Fin.last t.1)).1 = (I t).1 by rw [prefixPath_apply]; congr 2]
          exact hex
        simp only [eq_true hm, ↓reduceDIte, eq_false hno]
      · simp [hm]
    simp [atp1Policy_assign_eq, binaryAssignMatrix_apply, hnone]

private lemma atp1SubReward_succ {m n T : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (i : Fin n) (I : SamplePath m (T + 1)) :
    atp1SubReward M cStart (T + 1) i I =
      (if (I 0).1 = M.r i then
        match (atp1Step M (T + 1) cStart (I 0)).1 with | none => 0 | some j => M.r i j
      else 0) +
        atp1SubReward M (atp1Step M (T + 1) cStart (I 0)).2 T i (Fin.tail I) := by
  rw [atp1SubReward_def, Fin.sum_univ_succ, atp1SubReward_def]; congr 1
  · split_ifs with h0
    · have hch : atp1Choice M cStart (T + 1) 0 (prefixPath I 0) =
          (atp1Step M (T + 1) cStart (I 0)).1 := by
        rw [atp1Choice_def, show prefixPath I 0 (Fin.last (0 : Fin (T + 1)).1) = I 0 by
          rw [prefixPath_apply]; congr 1]
        simp only [Fin.val_zero]; rw [atp1State_zero, Nat.sub_zero]
      cases hopt : (atp1Step M (T + 1) cStart (I 0)).1 with
      | none => simp [atp1Policy_assign_eq, binaryAssignMatrix_apply, hch, hopt]
      | some j₀ =>
        simp only [atp1Policy_assign_eq, binaryAssignMatrix_apply, hch, hopt, Option.some.injEq]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
    · rfl
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (if (I t.succ).1 = M.r i then ∑ j, M.r i j *
        (atp1Policy M cStart (T + 1)).assign t.succ (prefixPath I t.succ) j else 0) =
      if (I t.succ).1 = M.r i then ∑ j, M.r i j *
        (atp1Policy M (atp1Step M (T + 1) cStart (I 0)).2 T).assign t
          (prefixPath (Fin.tail I) t) j else 0
    split_ifs
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      simp only [atp1Policy_assign_eq, binaryAssignMatrix_apply, atp1Choice_def]
      let f : Fin (t.1 + 1) → Request m := fun a ↦ prefixPath I t.succ a.castSucc
      have hf0 : f 0 = I 0 := by dsimp [f]; rw [prefixPath_apply]; congr 1
      have hft : (fun a : Fin t.1 ↦ f a.succ) =
          fun a : Fin t.1 ↦ prefixPath (Fin.tail I) t a.castSucc := by
        funext a; dsimp [f]; rw [prefixPath_apply, prefixPath_apply, Fin.tail]; congr 1
      have hst : atp1State M (T + 1) cStart t.succ.1
            (fun a ↦ prefixPath I t.succ a.castSucc) =
          atp1State M T (atp1Step M (T + 1) cStart (I 0)).2 t.1
            (fun a ↦ prefixPath (Fin.tail I) t a.castSucc) := by
        change atp1State M (T + 1) cStart (t.1 + 1) f = _
        rw [atp1State_succ_tail, hf0, hft]
      have hlast : prefixPath I t.succ (Fin.last t.succ.1) =
          prefixPath (Fin.tail I) t (Fin.last t.1) := by
        rw [prefixPath_apply, prefixPath_apply, Fin.tail]; congr 1
      rw [show T + 1 - t.succ.1 = T - t.1 by simp, hst, hlast]
    · rfl

/-- Exact backward Bellman value function `atp1SubVal M rem i cRow` equal to the expected reward
earned by `atp1Policy` on type `i` over `rem` remaining periods starting from row `cRow`. -/
noncomputable def atp1SubVal {m n : ℕ} (M : FiniteRewardModel m n) :
    ℕ → Fin n → (Fin m → ℝ) → ℝ
  | 0, _, _ => 0
  | rem + 1, i, cRow =>
    (1 - M.p i) * atp1SubVal M rem i cRow +
      M.p i * ∫ u, ((match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j) +
        atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2) ∂(M.sizeLaw i)

/-- Unfolding lemma for `atp1SubVal` at `0`. -/
@[simp]
theorem atp1SubVal_zero {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (cRow : Fin m → ℝ) :
    atp1SubVal M 0 i cRow = 0 := (rfl)

/-- Unfolding lemma for `atp1SubVal` at `rem + 1`. -/
theorem atp1SubVal_succ {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ) (i : Fin n)
    (cRow : Fin m → ℝ) :
    atp1SubVal M (rem + 1) i cRow =
      (1 - M.p i) * atp1SubVal M rem i cRow +
        M.p i * ∫ u, ((match (atp1SubStep M i (rem + 1) cRow u).1 with
          | none => 0 | some j => M.r i j) +
          atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2) ∂(M.sizeLaw i) := (rfl)

/-- Upper bound `M.p i ≤ 1` for each request type `i`. -/
theorem p_le_one {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) : M.p i ≤ 1 :=
  (Finset.single_le_sum (fun i' _ ↦ M.p_nonneg i') (Finset.mem_univ i)).trans_eq M.p_sum_eq_one

/-- Measurability of the single-step type-`i` reward as a function of `(cRow, u)`. -/
theorem measurable_stepReward {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × ℝ ↦
      match (atp1SubStep M i rem p.1 p.2).1 with | none => 0 | some j => M.r i j) := by
  suffices h : Measurable (fun p : (Fin m → ℝ) × ℝ ↦ ∑ j : Fin m,
      if p ∈ {q : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem q.1 q.2).1 = some j} then
        M.r i j else 0) by
    convert h using 1
    ext p
    simp only [Set.mem_ofPred_eq]
    by_cases hn : (atp1SubStep M i rem p.1 p.2).1 = none
    · simp [hn]
    · obtain ⟨j₀, hj₀⟩ := Option.ne_none_iff_exists'.mp hn
      simp only [hj₀]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
  exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
    (measurableSet_atp1SubStep_fst M i rem (some j)) measurable_const measurable_const

private lemma measurable_and_bounds_atp1SubVal {m n : ℕ} (M : FiniteRewardModel m n)
    (rem : ℕ) (i : Fin n) :
    Measurable (atp1SubVal M rem i) ∧
      ∀ cRow, 0 ≤ atp1SubVal M rem i cRow ∧
        atp1SubVal M rem i cRow ≤ (rem : ℝ) * subMaxReward M i := by
  induction rem with
  | zero => exact ⟨measurable_const, fun _ ↦ ⟨le_rfl, by simp⟩⟩
  | succ rem ih =>
    rcases ih with ⟨ih_meas, ih_bd⟩
    have hcomb : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
        (match (atp1SubStep M i (rem + 1) p.1 p.2).1 with
          | none => 0 | some j => M.r i j) +
          atp1SubVal M rem i (atp1SubStep M i (rem + 1) p.1 p.2).2) :=
      (measurable_stepReward M i (rem + 1)).add
        (ih_meas.comp (measurable_atp1SubStep_snd M i (rem + 1)))
    have hstep_bd : ∀ cRow u, 0 ≤ (match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j) ∧
        (match (atp1SubStep M i (rem + 1) cRow u).1 with
          | none => 0 | some j => M.r i j) ≤ subMaxReward M i := fun cRow u ↦ by
      cases (atp1SubStep M i (rem + 1) cRow u).1 with
      | none => exact ⟨le_rfl, subMaxReward_nonneg M i⟩
      | some j => exact ⟨M.r_nonneg i j, reward_le_subMaxReward M i j⟩
    have hint : ∀ cRow, Integrable (fun u : ℝ ↦
        (match (atp1SubStep M i (rem + 1) cRow u).1 with
          | none => 0 | some j => M.r i j) +
          atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2) (M.sizeLaw i) := fun cRow ↦
      Integrable.of_bound
        (hcomb.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (((rem + 1 : ℕ) : ℝ) * subMaxReward M i) (ae_of_all _ fun u ↦ by
          have hR := hstep_bd cRow u; have hV := ih_bd (atp1SubStep M i (rem + 1) cRow u).2
          rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hR.1 hV.1)]; push_cast; linarith)
    refine ⟨(measurable_const.mul ih_meas).add
        (measurable_const.mul hcomb.stronglyMeasurable.integral_prod_right'.measurable),
      fun cRow ↦ ?_⟩
    have hp0 := M.p_nonneg i; have h1p := sub_nonneg.mpr (p_le_one M i)
    have hint_nn : 0 ≤ ∫ u, ((match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j) +
        atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2) ∂(M.sizeLaw i) :=
      integral_nonneg fun u ↦ add_nonneg (hstep_bd cRow u).1 (ih_bd _).1
    have hint_le : ∫ u, ((match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j) +
        atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2) ∂(M.sizeLaw i) ≤
        ((rem + 1 : ℕ) : ℝ) * subMaxReward M i :=
      (integral_mono (hint cRow) (integrable_const (((rem + 1 : ℕ) : ℝ) * subMaxReward M i))
        fun u ↦ by
          have hR := (hstep_bd cRow u).2
          have hV := (ih_bd (atp1SubStep M i (rem + 1) cRow u).2).2
          push_cast; linarith).trans_eq (by simp)
    rw [atp1SubVal_succ]
    refine ⟨add_nonneg (mul_nonneg h1p (ih_bd cRow).1) (mul_nonneg hp0 hint_nn), ?_⟩
    calc (1 - M.p i) * atp1SubVal M rem i cRow + M.p i * _
        ≤ (1 - M.p i) * ((rem : ℝ) * subMaxReward M i) +
            M.p i * (((rem + 1 : ℕ) : ℝ) * subMaxReward M i) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih_bd cRow).2 h1p)
            (mul_le_mul_of_nonneg_left hint_le hp0)
      _ ≤ (1 - M.p i) * (((rem + 1 : ℕ) : ℝ) * subMaxReward M i) +
            M.p i * (((rem + 1 : ℕ) : ℝ) * subMaxReward M i) := by
          gcongr; exacts [subMaxReward_nonneg M i, Nat.le_succ rem]
      _ = ((rem + 1 : ℕ) : ℝ) * subMaxReward M i := by ring

/-- Measurability of `atp1SubVal M rem i`. -/
theorem measurable_atp1SubVal {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ) (i : Fin n) :
    Measurable (atp1SubVal M rem i) :=
  (measurable_and_bounds_atp1SubVal M rem i).1

/-- Nonnegativity and trivial upper bound `atp1SubVal M rem i cRow ≤ rem * subMaxReward M i`. -/
theorem atp1SubVal_bounds {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ) (i : Fin n)
    (cRow : Fin m → ℝ) :
    0 ≤ atp1SubVal M rem i cRow ∧ atp1SubVal M rem i cRow ≤ (rem : ℝ) * subMaxReward M i :=
  (measurable_and_bounds_atp1SubVal M rem i).2 cRow

private lemma integral_arrivalMeasure_succ {m n T : ℕ} (M : FiniteRewardModel m n)
    {F : SamplePath m (T + 1) → ℝ}
    (hF : Integrable F (arrivalMeasure M.arrivalMeasure (T + 1))) :
    ∫ I, F I ∂(arrivalMeasure M.arrivalMeasure (T + 1)) =
      ∑ i : Fin n, M.p i * ∫ u, ∫ I_rest,
        F (Fin.cons (M.r i, fun k ↦ M.b i k * u) I_rest)
          ∂(arrivalMeasure M.arrivalMeasure T) ∂(M.sizeLaw i) := by
  let ν := M.arrivalMeasure
  let μRest := Measure.pi (fun _ : Fin T ↦ ν)
  let μAll := Measure.pi (fun _ : Fin (T + 1) ↦ ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ Request m) 0
  have hmp : MeasurePreserving e.symm (ν.prod μRest) μAll :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ ν) 0).symm
  have hG : Integrable (F ∘ e.symm) (ν.prod μRest) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (by dsimp only [μAll]; rw [arrivalMeasure_def] at hF; exact hF)
  have he_cons : ∀ req I_rest, e.symm (req, I_rest) = Fin.cons req I_rest := fun req I_rest ↦ by
    funext k; exact Fin.cases (by simp [e]) (fun j ↦ by simp [e]) k
  have h1 : ∫ I, F I ∂(arrivalMeasure ν (T + 1)) =
      ∫ req, (∫ I_rest, F (Fin.cons req I_rest) ∂(arrivalMeasure ν T)) ∂ν := by
    rw [arrivalMeasure_def, arrivalMeasure_def]; refine (hmp.integral_comp' F).symm.trans ?_
    rw [integral_prod (fun x ↦ F (e.symm x)) hG]
    exact integral_congr_ae (ae_of_all _ fun req ↦ by simp_rw [he_cons]; rfl)
  have hreq : Integrable (fun req : Request m ↦
      ∫ I_rest, F (Fin.cons req I_rest) ∂(arrivalMeasure ν T)) ν := by
    rw [arrivalMeasure_def]; simpa only [Function.comp_apply, he_cons] using hG.integral_prod_left
  rw [h1, M.integral_arrivalMeasure_of_integrable hreq]

/-- Exact equality between `atp1SubVal M T i (cStart i)` and the expected type-`i` reward
`∫ I, atp1SubReward M cStart T i I ∂(arrivalMeasure M.arrivalMeasure T)`. -/
theorem atp1SubVal_eq_integral {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) (i : Fin n) :
    atp1SubVal M T i (cStart i) =
      ∫ I, atp1SubReward M cStart T i I ∂(arrivalMeasure M.arrivalMeasure T) := by
  induction T generalizing cStart with
  | zero => simp [atp1SubReward_def]
  | succ T ih =>
    rw [integral_arrivalMeasure_succ M (integrable_atp1SubReward M cStart i), atp1SubVal_succ]
    have hsplit_sum : ∑ i' : Fin n, M.p i' * ∫ u, ∫ I_rest,
          atp1SubReward M cStart (T + 1) i (Fin.cons (M.r i', fun k ↦ M.b i' k * u) I_rest)
            ∂(arrivalMeasure M.arrivalMeasure T) ∂(M.sizeLaw i') =
        (∑ i' ∈ Finset.univ.erase i, M.p i' * atp1SubVal M T i (cStart i)) +
          M.p i * ∫ u, ((match (atp1SubStep M i (T + 1) (cStart i) u).1 with
              | none => 0 | some j => M.r i j) +
              atp1SubVal M T i (atp1SubStep M i (T + 1) (cStart i) u).2) ∂(M.sizeLaw i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_comm]; congr 1
      · refine Finset.sum_congr rfl fun i' hi' ↦ ?_; congr 1
        have hrne : M.r i' ≠ M.r i := fun h ↦ Finset.ne_of_mem_erase hi' (M.r_inj h)
        have hconst : ∀ u : ℝ, ∫ I_rest,
            atp1SubReward M cStart (T + 1) i (Fin.cons (M.r i', fun k ↦ M.b i' k * u) I_rest)
              ∂(arrivalMeasure M.arrivalMeasure T) = atp1SubVal M T i (cStart i) := fun u ↦ by
          let req : Request m := (M.r i', fun k ↦ M.b i' k * u)
          have hfn : ∀ I_rest, atp1SubReward M cStart (T + 1) i
              (Fin.cons (M.r i', fun k ↦ M.b i' k * u) I_rest) =
              atp1SubReward M (atp1Step M (T + 1) cStart req).2 T i I_rest :=
            fun I_rest ↦ by
              change atp1SubReward M cStart (T + 1) i (Fin.cons req I_rest) = _
              rw [atp1SubReward_succ, Fin.tail_cons, Fin.cons_zero]
              split_ifs with hc
              · exact absurd hc hrne
              · rw [zero_add]
          simp_rw [hfn]; rw [← ih, atp1Step_row_of_ne M (T + 1) cStart req hrne]
        simp_rw [hconst, integral_const, probReal_univ, one_smul]
      · congr 1; refine integral_congr_ae ?_; filter_upwards [M.ae_size_pos i] with u hu
        let req : Request m := (M.r i, fun k ↦ M.b i k * u)
        have hfn : ∀ I_rest, atp1SubReward M cStart (T + 1) i
            (Fin.cons (M.r i, fun k ↦ M.b i k * u) I_rest) =
            (match (atp1Step M (T + 1) cStart req).1 with | none => 0 | some j => M.r i j) +
              atp1SubReward M (atp1Step M (T + 1) cStart req).2 T i I_rest := fun I_rest ↦ by
          change atp1SubReward M cStart (T + 1) i (Fin.cons req I_rest) = _
          rw [atp1SubReward_succ, Fin.tail_cons, Fin.cons_zero]
          split_ifs with hc
          · rfl
          · exact absurd rfl hc
        simp_rw [hfn]; rw [integral_add (integrable_const _) (integrable_atp1SubReward M _ i),
          integral_const, probReal_univ, one_smul, ← ih]
        by_cases hm : 0 < m
        · have hrow := atp1Step_row_of_eq M (T + 1) cStart i hu.le hm
          dsimp only at hrow; rw [hrow.1, hrow.2]
        · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
          rw [show (atp1SubStep M i (T + 1) (cStart i) u).1 = none by
              rw [atp1SubStep_fst_eq_none_iff]; right; intro k; exact k.elim0,
            show (atp1Step M (T + 1) cStart req).1 = none by rw [atp1Step_def]; simp,
            show (atp1Step M (T + 1) cStart req).2 i = cStart i by ext j; exact j.elim0,
            show (atp1SubStep M i (T + 1) (cStart i) u).2 = cStart i by ext j; exact j.elim0]
    have h1p : ∑ i' ∈ Finset.univ.erase i, M.p i' * atp1SubVal M T i (cStart i) =
        (1 - M.p i) * atp1SubVal M T i (cStart i) := by
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i), M.p_sum_eq_one]
    rw [hsplit_sum, h1p]; rfl

/-- Exact decomposition of `expectedPolicyReward` for `atp1Policy M cStart T` as
`∑ i, atp1SubVal M T i (cStart i)`. -/
theorem expectedPolicyReward_atp1Policy_eq_sum {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) :
    expectedPolicyReward M.arrivalMeasure (atp1Policy M cStart T) =
      ∑ i : Fin n, atp1SubVal M T i (cStart i) := by
  rw [expectedPolicyReward_def]
  simp_rw [policyReward_atp1Policy_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_atp1SubReward M cStart i]
  exact Finset.sum_congr rfl fun i _ ↦ (atp1SubVal_eq_integral M cStart T i).symm

/-! ### Cutoff index and running-max truncation estimates -/

/-- Horizon cutoff index `K_i`: above `K_i` remaining periods, every sub-LP threshold stays at
or below `ωbar`. -/
noncomputable def atp1SubCutIndex {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cStartRow : Fin m → ℝ) (ωbar : ℝ) : ℕ :=
  Nat.ceil ((∑ j : Fin m, cStartRow j / M.b i j) / (M.p i * intSize (M.sizeLaw i) ωbar))

/-- Unfolding lemma for `atp1SubCutIndex`. -/
theorem atp1SubCutIndex_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cStartRow : Fin m → ℝ) (ωbar : ℝ) :
    atp1SubCutIndex M i cStartRow ωbar =
      Nat.ceil ((∑ j : Fin m, cStartRow j / M.b i j) / (M.p i * intSize (M.sizeLaw i) ωbar)) :=
  (rfl)

/-- Monotonicity of `atp1SubCutIndex M i cStartRow ωbar` in the initial capacity row `cStartRow`.
-/
theorem atp1SubCutIndex_mono {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {c₁ c₂ : Fin m → ℝ} (hcc : ∀ j, c₁ j ≤ c₂ j) (ωbar : ℝ) :
    atp1SubCutIndex M i c₁ ωbar ≤ atp1SubCutIndex M i c₂ ωbar := by
  rw [atp1SubCutIndex_def, atp1SubCutIndex_def]
  refine Nat.ceil_mono (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (hcc j) (M.b_pos i j).le)
    (mul_nonneg (M.p_nonneg i) (intSize_nonneg (M.sizeLaw i) ωbar)))

/-- Abel summation identity relating `∑ k, r_k (F_{k+1} - F_k)` and `∑ k, (r_k - r_{k+1}) F_{k+1}`
when `r_m = 0` and `F_0 = 0`. -/
theorem abelSumDiff {m : ℕ} (r F : ℕ → ℝ) (hm : r m = 0) (h0 : F 0 = 0) :
    ∑ k : Fin m, r k.1 * (F (k.1 + 1) - F k.1) =
      ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * F (k.1 + 1) := by
  have hgen : ∀ d : ℕ, ∑ k : Fin d, r k.1 * (F (k.1 + 1) - F k.1) -
      ∑ k : Fin d, (r k.1 - r (k.1 + 1)) * F (k.1 + 1) = r d * F d - r 0 * F 0 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; linarith
  have hval := hgen m; rw [hm, h0, zero_mul, mul_zero, sub_zero] at hval; linarith

/-- Telescoping identity `∑_{k=0}^{m-1} (r_k - r_{k+1})(k + 1) = ∑_{k=0}^{m-1} r_k - m r_m`. -/
theorem abelSumKAddOne (m : ℕ) (r : ℕ → ℝ) :
    ∑ k : Fin m, (r k.1 - r (k.1 + 1)) * ((k.1 : ℝ) + 1) =
      (∑ k : Fin m, r k.1) - (m : ℝ) * r m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]; linarith

/-- Suffix telescoping identity `∑_{s ∈ [k, m)} (r_s - r_{s+1}) = r_k - r_m`. -/
theorem sum_Ici_sub_succ {m : ℕ} (r : ℕ → ℝ) (k : Fin m) :
    ∑ s ∈ Finset.Ici k, (r s.1 - r (s.1 + 1)) = r k.1 - r m := by
  have hgen : ∀ (d : ℕ) (hk : k.1 ≤ d),
      ∑ s : Fin d, (if k.1 ≤ s.1 then r s.1 - r (s.1 + 1) else 0) = r k.1 - r d := by
    intro d hk; induction d, hk using Nat.le_induction with
    | base =>
      rw [Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hs ↦ absurd hs s.isLt.not_ge]
      ring
    | succ d hkd ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih, hkd, ↓reduceIte]
      ring
  rw [← hgen m k.isLt.le, ← Finset.sum_filter]
  exact Finset.sum_congr (by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    exact Fin.le_def) fun _ _ ↦ rfl

/-- Full telescoping identity `∑_{k=0}^{m-1} (r_k - r_{k+1}) = r_0 - r_m`. -/
theorem sum_sub_succ_eq_sub (r : ℕ → ℝ) (m : ℕ) :
    ∑ k : Fin m, (r k.1 - r (k.1 + 1)) = r 0 - r m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

/-- Trivial upper bound `subLPVal M i cRow rem ≤ rem * subMaxReward M i`. -/
theorem subLPVal_le_mul_subMaxReward {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j) (rem : ℕ) :
    subLPVal M i cRow rem ≤ (rem : ℝ) * subMaxReward M i := by
  rw [subLPVal_eq_closedForm M i rem hc]
  have hsum : ∑ j : Fin m, (sortedReward M i j.1 - sortedReward M i (j.1 + 1)) *
      cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (j.1 + 1)) ≤ subMaxReward M i :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (cdfExt_le_one _ _)
      (sortedReward_sub_succ_nonneg M i j.1)).trans_eq (by
        simp_rw [mul_one, sum_sub_succ_eq_sub, sortedReward_m, sub_zero, subMaxReward_def])
  calc (rem : ℝ) * M.p i * _ ≤ (rem : ℝ) * 1 * subMaxReward M i :=
        mul_le_mul (mul_le_mul_of_nonneg_left (p_le_one M i) (Nat.cast_nonneg rem)) hsum
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sortedReward_sub_succ_nonneg M i j.1)
            (cdfExt_nonneg _ _)) (by positivity)
    _ = (rem : ℝ) * subMaxReward M i := by ring

/-- When `atp1SubCutIndex M i cStartRow ωbar ≤ rem` and `cRow ≤ cStartRow`, every sub-LP capacity
target and threshold remains bounded by `intSize (M.sizeLaw i) ωbar` and `ENNReal.ofReal ωbar`. -/
theorem subLPThreshold_le_ofReal_ωbar {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {cStartRow cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hle : ∀ j, cRow j ≤ cStartRow j) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    {rem : ℕ} (hrem_pos : 0 < rem) (hK : atp1SubCutIndex M i cStartRow ωbar ≤ rem) (k : ℕ) :
    subLPCapTarget M i rem cRow k ≤ intSize (M.sizeLaw i) ωbar ∧
      subLPThreshold M i rem cRow k ≤ ENNReal.ofReal ωbar := by
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hint_pos : 0 < intSize (M.sizeLaw i) ωbar :=
    hTyp.integral_Ioc_id_pos_of_cdf_ωbar_pos hω ⟨hTyp.ωbar_pos, le_rfl⟩
  have hnum_le : ∑ s : Fin m, (if s.1 < k then
        cRow (subLPOrder M i s) / M.b i (subLPOrder M i s) else 0) ≤
      ∑ j : Fin m, cStartRow j / M.b i j :=
    (Finset.sum_le_sum fun s _ ↦ by
      split_ifs
      · exact div_le_div_of_nonneg_right (hle _) (M.b_pos i _).le
      · exact div_nonneg ((hc _).trans (hle _)) (M.b_pos i _).le).trans_eq
        (Equiv.sum_comp (subLPOrder M i) fun j ↦ cStartRow j / M.b i j)
  have hceil : ∑ j : Fin m, cStartRow j / M.b i j ≤
      (rem : ℝ) * (M.p i * intSize (M.sizeLaw i) ωbar) :=
    (div_le_iff₀ (mul_pos hp_pos hint_pos)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hK))
  have hcap : subLPCapTarget M i rem cRow k ≤ intSize (M.sizeLaw i) ωbar := by
    rw [subLPCapTarget_def, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hrem_pos) hp_pos)]
    exact hnum_le.trans (hceil.trans_eq (by ring))
  refine ⟨hcap, ?_⟩
  by_cases hk : k = 0
  · subst hk; simp
  · rw [subLPThreshold_eq_thresholdFun M hp hrem_pos.ne' cRow hk]
    exact thresholdFun_le_of_le_intSize (M.sizeLaw i) hTyp.ωbar_pos.le hcap

/-- Set-integral of `u ↦ u` over `(a, b]` expressed via `intSize`. -/
theorem setIntegral_Ioc_id_eq_intSize_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, u ∂μ = intSize μ b - intSize μ a := by
  have h1 := setIntegral_thresholdFun_diff μ (ENNReal.ofReal_le_ofReal hab) ENNReal.ofReal_lt_top
  rw [ENNReal.toReal_ofReal (ha.trans hab), ENNReal.toReal_ofReal ha] at h1
  refine Eq.trans ?_ h1
  congr 2; ext u
  simp only [Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · intro ⟨h1', h2'⟩
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h1', ENNReal.ofReal_le_ofReal h2'⟩
  · intro ⟨h1', h2'⟩
    have hu_pos : 0 < u := ENNReal.ofReal_pos.mp (bot_le.trans_lt h1')
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff hu_pos).mp h1',
      (ENNReal.ofReal_le_ofReal_iff (ha.trans hab)).mp h2'⟩

/-- Tail survival probability `μ.real (Set.Ioi a) = 1 - cdf μ a`. -/
theorem measureReal_Ioi_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    μ.real (Set.Ioi a) = 1 - ProbabilityTheory.cdf μ a := by
  rw [show Set.Ioi a = (Set.Iic a)ᶜ from by ext x; simp, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real]

/-- Cumulative running maximum `H_k = \max_{s < k} a_s` (with `H_0 = 0`). -/
noncomputable def runningMax {m : ℕ} (a : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < m then max (runningMax a k) (a ⟨k, h⟩) else runningMax a k

/-- Unfolding lemma for `runningMax` at `0`. -/
@[simp]
theorem runningMax_zero {m : ℕ} (a : Fin m → ℝ) : runningMax a 0 = 0 := (rfl)

/-- Unfolding lemma for `runningMax` at `k + 1` when `k < m`. -/
theorem runningMax_succ_of_lt {m : ℕ} (a : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    runningMax a (k + 1) = max (runningMax a k) (a ⟨k, hk⟩) := by
  simp [runningMax, hk]

/-- Monotonicity of `runningMax a` on `ℕ`. -/
theorem runningMax_mono {m : ℕ} (a : Fin m → ℝ) : Monotone (runningMax a) := fun _ _ h ↦ by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_; by_cases hk : k < m
    · rw [runningMax_succ_of_lt a hk]; exact le_max_left _ _
    · simp [runningMax, hk]

/-- Nonnegativity of `runningMax a k`. -/
theorem runningMax_nonneg {m : ℕ} (a : Fin m → ℝ) (k : ℕ) : 0 ≤ runningMax a k :=
  runningMax_mono a (Nat.zero_le k)

/-- Every coordinate `a k` is bounded above by `runningMax a (k.1 + 1)`. -/
theorem le_runningMax_succ {m : ℕ} (a : Fin m → ℝ) (k : Fin m) :
    a k ≤ runningMax a (k.1 + 1) := by
  rw [runningMax_succ_of_lt a k.isLt, Fin.eta]; exact le_max_right _ _

/-- Equivalence between `runningMax a d < u` (for `u > 0`, `d ≤ m`) and `∀ s < d, a s < u`. -/
theorem runningMax_lt_iff {m : ℕ} (a : Fin m → ℝ) {d : ℕ} (hd : d ≤ m) {u : ℝ}
    (hu : 0 < u) : runningMax a d < u ↔ ∀ s : Fin m, s.1 < d → a s < u := by
  induction d with
  | zero => simp [runningMax, hu]
  | succ d ih =>
    have hd' : d < m := Nat.lt_of_succ_le hd
    rw [runningMax_succ_of_lt a hd', max_lt_iff, ih hd'.le]
    refine ⟨fun ⟨hl, hr⟩ s hs ↦ ?_, fun hall ↦ ⟨fun s hs ↦ hall s (Nat.lt_succ_of_lt hs),
      hall ⟨d, hd'⟩ (Nat.lt_succ_self d)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | hs'
    · exact hl s hs'
    · have : s = ⟨d, hd'⟩ := Fin.ext hs'
      rw [this]; exact hr

/-- Upper bound on `runningMax a` by any monotone sequence `b` dominating `a`. -/
theorem runningMax_le_of_mono {m : ℕ} (a : Fin m → ℝ) {b : ℕ → ℝ} (hb0 : 0 ≤ b 0)
    (hb_mono : Monotone b) (hab : ∀ k : Fin m, a k ≤ b (k.1 + 1)) :
    ∀ k ≤ m, runningMax a k ≤ b k := by
  intro k hk; induction k with
  | zero => simpa [runningMax] using hb0
  | succ k ih =>
    rw [runningMax_succ_of_lt a hk]
    exact max_le ((ih (Nat.le_of_succ_le hk)).trans (hb_mono (Nat.le_succ k))) (hab ⟨k, hk⟩)

private lemma exists_max_attaining_runningMax {m : ℕ} (a : Fin m → ℝ) (ha : ∀ s, 0 ≤ a s)
    (k : Fin m) :
    ∃ w : Fin m, w ≤ k ∧ a w = runningMax a (k.1 + 1) ∧
      ∀ s : Fin m, w < s → s ≤ k → a s < a w := by
  classical
  have hex : ∀ (d : ℕ) (hd : d < m), ∃ s : Fin m, s.1 ≤ d ∧ a s = runningMax a (d + 1) := by
    intro d; induction d with
    | zero =>
      intro hd; refine ⟨⟨0, hd⟩, le_rfl, ?_⟩
      rw [runningMax_succ_of_lt a hd, runningMax, max_eq_right (ha _)]
    | succ d ih =>
      intro hd; rw [runningMax_succ_of_lt a hd]
      rcases le_total (runningMax a (d + 1)) (a ⟨d + 1, hd⟩) with hle | hle
      · exact ⟨⟨d + 1, hd⟩, le_rfl, (max_eq_right hle).symm⟩
      · obtain ⟨s, hsd, hs⟩ := ih (Nat.lt_of_succ_lt hd)
        exact ⟨s, Nat.le_succ_of_le hsd, hs.trans (max_eq_left hle).symm⟩
  let S : Finset (Fin m) := Finset.univ.filter fun s ↦ s ≤ k ∧ a s = runningMax a (k.1 + 1)
  have hS : S.Nonempty := let ⟨s, hs1, hs2⟩ := hex k.1 k.isLt; ⟨s, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hs1, hs2⟩⟩
  let w := S.max' hS; have hw := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨w, hw.2.1, hw.2.2, fun s hws hsk ↦ ?_⟩
  have hle : a s ≤ runningMax a (k.1 + 1) :=
    (le_runningMax_succ a s).trans (runningMax_mono a (Nat.succ_le_succ hsk))
  refine lt_of_le_of_ne (hle.trans_eq hw.2.2.symm) fun heq ↦ hws.not_ge
    (Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, heq.trans hw.2.2⟩))

/-- Splitting an integral over `ℝ` along a nondecreasing sequence `(H_k)_{k ≤ m}` with
`H_0 = 0` when `μ (Set.Iic 0) = 0`. -/
theorem integral_split_runningMax {m : ℕ} (H : ℕ → ℝ) (hH0 : H 0 = 0)
    (hH_mono : Monotone H) {μ : Measure ℝ}
    (hμ0 : μ (Set.Iic 0) = 0) {g : ℝ → ℝ} (hg : Integrable g μ) :
    ∫ u, g u ∂μ =
      (∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), g u ∂μ) +
        ∫ u in Set.Ioi (H m), g u ∂μ := by
  have hsum : ∀ d : ℕ, ∑ k : Fin d, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), g u ∂μ =
      ∫ u in Set.Ioc 0 (H d), g u ∂μ := fun d ↦ by
    induction d with
    | zero => simp [hH0]
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]
      have hdisj : Disjoint (Set.Ioc 0 (H d)) (Set.Ioc (H d) (H (d + 1))) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      rw [← setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn,
        Set.Ioc_union_Ioc_eq_Ioc (hH0 ▸ hH_mono (Nat.zero_le d)) (hH_mono (Nat.le_succ d))]
  have hIic0 : ∫ u in Set.Iic 0, g u ∂μ = 0 := by
    rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
  have huniv := setIntegral_union (Set.Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi
    hg.integrableOn hg.integrableOn
  rw [Set.Iic_union_Ioi, setIntegral_univ, hIic0, zero_add] at huniv
  rw [hsum m, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Ioc_union_Ioi_eq_Ioi (hH0 ▸ hH_mono (Nat.zero_le m)),
    huniv]

/-- Truncated acceptance threshold `h^{ii_k}_t(cRow) = min (cRow_{i_k} / b_{ii_k}) μ^{ii_k}_t`.
-/
noncomputable def subCut {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (k : Fin m) : ℝ :=
  min (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k))
    (subLPThreshold M i rem cRow (k.1 + 1)).toReal

/-- Unfolding lemma for `subCut`. -/
theorem subCut_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (k : Fin m) :
    subCut M i rem cRow k =
      min (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k))
        (subLPThreshold M i rem cRow (k.1 + 1)).toReal := (rfl)

/-- Post-acceptance capacity row for type `i` after assigning resource `subLPOrder M i k` to a
request of size `u`. -/
noncomputable def subNextRow {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cRow : Fin m → ℝ) (k : Fin m) (u : ℝ) : Fin m → ℝ :=
  Function.update cRow (subLPOrder M i k)
    (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u)

/-- Unfolding lemma for `subNextRow`. -/
theorem subNextRow_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cRow : Fin m → ℝ) (k : Fin m) (u : ℝ) :
    subNextRow M i cRow k u =
      Function.update cRow (subLPOrder M i k)
        (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u) := (rfl)

private lemma card_filter_le_succ {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (k : ℕ)
    (hP : ∀ s : Fin m, P s → s.1 ≤ k) :
    ((Finset.univ.filter P).card : ℝ) ≤ (k : ℝ) + 1 := by
  have hle : (Finset.univ.filter P).card ≤ k + 1 := by
    calc (Finset.univ.filter P).card
        ≤ (Finset.range (k + 1)).card := Finset.card_le_card_of_injOn Fin.val
            (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hP s (Finset.mem_filter.mp hs).2)))
            (fun a _ b _ h ↦ Fin.ext h)
      _ = k + 1 := Finset.card_range _
  exact_mod_cast hle

/-- Under `IsTypicalClass`, `M.p i ≠ 0`, `rem ≠ 0`, `0 ≤ cRow`, and
`subLPThreshold M i rem cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar`, the difference between
`cdf (M.sizeLaw i) (subLPThreshold M i rem cRow (k.1 + 1)).toReal` and
`cdf (M.sizeLaw i) (runningMax (subCut M i rem cRow) (k.1 + 1))` is at most
`typicalM lam gam1 gam2 * (k + 1) / (rem * M.p i)`. -/
theorem cdf_mu_sub_cdf_runningMax_le {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {rem : ℕ} (hrem : rem ≠ 0) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hω_bd : ∀ k : Fin m, subLPThreshold M i rem cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar)
    (k : Fin m) :
    ProbabilityTheory.cdf (M.sizeLaw i) (subLPThreshold M i rem cRow (k.1 + 1)).toReal -
        ProbabilityTheory.cdf (M.sizeLaw i) (runningMax (subCut M i rem cRow) (k.1 + 1)) ≤
      typicalM lam gam1 gam2 * ((k.1 : ℝ) + 1) / ((rem : ℝ) * M.p i) := by
  classical
  have hprob := hTyp.prob
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hden_pos : 0 < (rem : ℝ) * M.p i :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem)) hp_pos
  let cSc : Fin m → ℝ := fun s ↦ cRow (subLPOrder M i s) / M.b i (subLPOrder M i s)
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
  let hCut := subCut M i rem cRow
  let H := runningMax hCut
  have htyp_nn : 0 ≤ typicalM lam gam1 gam2 :=
    (zero_lt_one.trans (one_lt_typicalM hTyp.lam_pos hTyp.lam_lt_one hTyp.one_lt_gam1)).le
  have hhCut_nn : ∀ s, 0 ≤ hCut s := fun s ↦ by
    dsimp [hCut]; rw [subCut_def]
    exact le_min (div_nonneg (hc _) (M.b_pos i _).le) ENNReal.toReal_nonneg
  have htop : ∀ s : Fin m, subLPThreshold M i rem cRow (s.1 + 1) < ⊤ := fun s ↦
    (hω_bd s).trans_lt ENNReal.ofReal_lt_top
  have hμ_ω : ∀ s : Fin m, μ (s.1 + 1) ≤ ωbar := fun s ↦
    ENNReal.toReal_le_of_le_ofReal hTyp.ωbar_pos.le (hω_bd s)
  have hμ_mono_fin : ∀ a b : Fin m, a ≤ b → μ (a.1 + 1) ≤ μ (b.1 + 1) := fun a b hab ↦
    ENNReal.toReal_mono (htop b).ne (subLPThreshold_mono_k M i rem hc (Nat.succ_le_succ hab))
  obtain ⟨w, hw_le, hw_eq, hw_strict⟩ := exists_max_attaining_runningMax hCut hhCut_nn k
  have h1 : ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
      ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1)) ≤
      typicalM lam gam1 gam2 * ((k.1 - w.1 : ℕ) : ℝ) / ((rem : ℝ) * M.p i) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ μ (k.1 + 1)) with h0 | hk_pos
    · have hk0 : μ (k.1 + 1) = 0 := h0.symm
      have hw0 : μ (w.1 + 1) = 0 :=
        le_antisymm ((hμ_mono_fin w k hw_le).trans_eq hk0) ENNReal.toReal_nonneg
      rw [hk0, hw0, sub_self]; positivity
    · have hratio := hTyp.typical_ratio_bound (ENNReal.toReal_nonneg : 0 ≤ μ (w.1 + 1))
        (hμ_mono_fin w k hw_le) (hμ_ω k)
      rw [setIntegral_Ioc_id_eq_intSize_sub (M.sizeLaw i) ENNReal.toReal_nonneg
          (hμ_mono_fin w k hw_le),
        intSize_subLPThreshold_eq M hp hrem hc (htop k),
        intSize_subLPThreshold_eq M hp hrem hc (htop w),
        subLPCapTarget_def, subLPCapTarget_def, ← sub_div, ← Finset.sum_sub_distrib] at hratio
      have hsum_le : ∑ s : Fin m, ((if s.1 < k.1 + 1 then cSc s else 0) -
            (if s.1 < w.1 + 1 then cSc s else 0)) ≤
          ((k.1 - w.1 : ℕ) : ℝ) * μ (k.1 + 1) := by
        have hpt : ∀ s : Fin m, ((if s.1 < k.1 + 1 then cSc s else 0) -
            (if s.1 < w.1 + 1 then cSc s else 0)) =
            if w < s ∧ s ≤ k then cSc s else 0 := fun s ↦ by
          have hw_le' : w.1 ≤ k.1 := hw_le
          simp only [Fin.lt_def, Fin.le_def]
          by_cases h1 : s.1 < k.1 + 1 <;> by_cases h2 : s.1 < w.1 + 1 <;>
            by_cases h3 : w.1 < s.1 ∧ s.1 ≤ k.1 <;> simp [h1, h2, h3] <;> omega
        have hbd_s : ∀ s : Fin m, (if w < s ∧ s ≤ k then cSc s else 0) ≤
            if w < s ∧ s ≤ k then μ (k.1 + 1) else 0 := fun s ↦ by
          split_ifs with hs
          · have hw_le_μ : hCut w ≤ μ (w.1 + 1) := by
              dsimp [hCut]; rw [subCut_def]; exact min_le_right _ _
            have hlt : hCut s < μ (s.1 + 1) :=
              (hw_strict s hs.1 hs.2).trans_le (hw_le_μ.trans (hμ_mono_fin w s hs.1.le))
            have hcs_lt : cSc s < μ (s.1 + 1) := by
              dsimp [hCut] at hlt; rw [subCut_def] at hlt
              exact (min_lt_iff.mp hlt).elim id fun h ↦ absurd h (lt_irrefl _)
            have hcSc : hCut s = cSc s := by
              dsimp [hCut]; rw [subCut_def]; exact min_eq_left hcs_lt.le
            exact (hcSc ▸ (hw_strict s hs.1 hs.2).le).trans
              (hw_le_μ.trans (hμ_mono_fin w k hw_le))
          · exact le_rfl
        have hcard : ((Finset.univ.filter fun s : Fin m ↦ w < s ∧ s ≤ k).card : ℝ) ≤
            ((k.1 - w.1 : ℕ) : ℝ) := by
          have hc' : (Finset.univ.filter fun s : Fin m ↦ w < s ∧ s ≤ k).card ≤ k.1 - w.1 := by
            calc _ ≤ (Finset.Ioc w.1 k.1).card := Finset.card_le_card_of_injOn Fin.val
                  (fun s hs ↦ Finset.mem_Ioc.mpr ((Finset.mem_filter.mp hs).2))
                  (fun a _ b _ h ↦ Fin.ext h)
              _ = k.1 - w.1 := Nat.card_Ioc _ _
          exact_mod_cast hc'
        calc _ = ∑ s : Fin m, (if w < s ∧ s ≤ k then cSc s else 0) :=
              Finset.sum_congr rfl fun s _ ↦ hpt s
          _ ≤ ∑ s : Fin m, (if w < s ∧ s ≤ k then μ (k.1 + 1) else 0) :=
              Finset.sum_le_sum fun s _ ↦ hbd_s s
          _ = ((Finset.univ.filter fun s : Fin m ↦ w < s ∧ s ≤ k).card : ℝ) * μ (k.1 + 1) := by
              rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard hk_pos.le
      have hmul := hratio.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsum_le hden_pos.le) htyp_nn)
      have hmul' : μ (k.1 + 1) * (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1))) ≤
          μ (k.1 + 1) * (typicalM lam gam1 gam2 * ((k.1 - w.1 : ℕ) : ℝ) / ((rem : ℝ) * M.p i)) :=
        hmul.trans_eq (by ring)
      exact le_of_mul_le_mul_left hmul' hk_pos
  have h2 : ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1)) -
      ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) ≤
      typicalM lam gam1 gam2 * ((w.1 : ℝ) + 1) / ((rem : ℝ) * M.p i) := by
    dsimp only [H]; rw [← hw_eq]
    by_cases hle : μ (w.1 + 1) ≤ cSc w
    · rw [show hCut w = μ (w.1 + 1) from by dsimp [hCut]; rw [subCut_def]; exact min_eq_right hle,
        sub_self]
      positivity
    · push Not at hle
      have hcut_w : hCut w = cSc w := by dsimp [hCut]; rw [subCut_def]; exact min_eq_left hle.le
      have hw_pos : 0 < μ (w.1 + 1) := (div_nonneg (hc _) (M.b_pos i _).le).trans_lt hle
      let T : Finset (Fin m) := Finset.univ.filter fun t ↦ t < w ∧ μ (t.1 + 1) ≤ cSc t
      let low : ℝ := if hT : T.Nonempty then μ ((T.max' hT).1 + 1) else 0
      let lowIdx : ℕ := if hT : T.Nonempty then (T.max' hT).1 + 1 else 0
      have hlow_nn : 0 ≤ low := by
        dsimp [low]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hlow_le : low ≤ hCut w := by
        dsimp [low]; split_ifs with hT
        · have ht := Finset.mem_filter.mp (Finset.max'_mem T hT)
          have hcut_t : μ ((T.max' hT).1 + 1) = hCut (T.max' hT) := by
            dsimp [hCut]; rw [subCut_def]; exact (min_eq_right ht.2.2).symm
          calc μ ((T.max' hT).1 + 1) = hCut (T.max' hT) := hcut_t
            _ ≤ H ((T.max' hT).1 + 1) := le_runningMax_succ hCut (T.max' hT)
            _ ≤ H (k.1 + 1) := runningMax_mono hCut (Nat.succ_le_succ (ht.2.1.le.trans hw_le))
            _ = hCut w := hw_eq.symm
        · exact hhCut_nn w
      have hratio := hTyp.typical_ratio_bound hlow_nn (hlow_le.trans (hcut_w ▸ hle.le)) (hμ_ω w)
      have hint_low : intSize (M.sizeLaw i) low = subLPCapTarget M i rem cRow lowIdx := by
        dsimp [low, lowIdx]; split_ifs with hT
        · exact intSize_subLPThreshold_eq M hp hrem hc (htop (T.max' hT))
        · simp
      rw [setIntegral_Ioc_id_eq_intSize_sub (M.sizeLaw i) hlow_nn
          (hlow_le.trans (hcut_w ▸ hle.le)),
        intSize_subLPThreshold_eq M hp hrem hc (htop w), hint_low,
        subLPCapTarget_def, subLPCapTarget_def, ← sub_div, ← Finset.sum_sub_distrib] at hratio
      have hsum_le : ∑ s : Fin m, ((if s.1 < w.1 + 1 then cSc s else 0) -
            (if s.1 < lowIdx then cSc s else 0)) ≤ ((w.1 : ℝ) + 1) * μ (w.1 + 1) := by
        have hlow_le_w : lowIdx ≤ w.1 + 1 := by
          dsimp [lowIdx]; split_ifs with hT
          · exact Nat.succ_le_succ (Finset.mem_filter.mp (Finset.max'_mem T hT)).2.1.le
          · exact Nat.zero_le _
        have hpt : ∀ s : Fin m, ((if s.1 < w.1 + 1 then cSc s else 0) -
            (if s.1 < lowIdx then cSc s else 0)) =
            if lowIdx ≤ s.1 ∧ s.1 ≤ w.1 then cSc s else 0 := fun s ↦ by
          by_cases h1 : s.1 < w.1 + 1 <;> by_cases h2 : s.1 < lowIdx <;>
            by_cases h3 : lowIdx ≤ s.1 ∧ s.1 ≤ w.1 <;> simp [h1, h2, h3] <;> omega
        have hbd_s : ∀ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ w.1 then cSc s else 0) ≤
            if lowIdx ≤ s.1 ∧ s.1 ≤ w.1 then μ (w.1 + 1) else 0 := fun s ↦ by
          split_ifs with hs
          · rcases lt_or_eq_of_le hs.2 with hsw | hsw
            · have hs_not : s ∉ T := fun hm ↦ by
                have hne : T.Nonempty := ⟨s, hm⟩
                have hlt : s.1 < lowIdx := by
                  dsimp [lowIdx]; simp only [hne, ↓reduceDIte]
                  exact Nat.lt_succ_of_le (Finset.le_max' T s hm)
                exact hs.1.not_gt hlt
              have hsc : cSc s < μ (s.1 + 1) := by
                by_contra hge; push Not at hge
                exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw, hge⟩)
              have hcut_s : cSc s = hCut s := by
                dsimp [hCut]; rw [subCut_def]; exact (min_eq_left hsc.le).symm
              calc cSc s = hCut s := hcut_s
                _ ≤ H (s.1 + 1) := le_runningMax_succ hCut s
                _ ≤ H (k.1 + 1) := runningMax_mono hCut (Nat.succ_le_succ (hsw.le.trans hw_le))
                _ = cSc w := hw_eq.symm.trans hcut_w
                _ ≤ μ (w.1 + 1) := hle.le
            · rw [Fin.ext hsw]; exact hle.le
          · exact le_rfl
        calc _ = ∑ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ w.1 then cSc s else 0) :=
              Finset.sum_congr rfl fun s _ ↦ hpt s
          _ ≤ ∑ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ w.1 then μ (w.1 + 1) else 0) :=
              Finset.sum_le_sum fun s _ ↦ hbd_s s
          _ = ((Finset.univ.filter fun s : Fin m ↦ lowIdx ≤ s.1 ∧ s.1 ≤ w.1).card : ℝ) *
                μ (w.1 + 1) := by rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; simp
          _ ≤ ((w.1 : ℝ) + 1) * μ (w.1 + 1) :=
              mul_le_mul_of_nonneg_right (card_filter_le_succ _ w.1 fun _ h ↦ h.2) hw_pos.le
      have hcdf_low : ProbabilityTheory.cdf (M.sizeLaw i) low ≤
          ProbabilityTheory.cdf (M.sizeLaw i) (hCut w) :=
        ProbabilityTheory.monotone_cdf _ hlow_le
      have hmul := hratio.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hsum_le hden_pos.le) htyp_nn)
      have hmul' : μ (w.1 + 1) * (ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) low) ≤
          μ (w.1 + 1) * (typicalM lam gam1 gam2 * ((w.1 : ℝ) + 1) / ((rem : ℝ) * M.p i)) :=
        hmul.trans_eq (by ring)
      have hmul'' := le_of_mul_le_mul_left hmul' hw_pos
      linarith
  have hkw : ((k.1 - w.1 : ℕ) : ℝ) + ((w.1 : ℝ) + 1) = (k.1 : ℝ) + 1 := by
    have : w.1 ≤ k.1 := hw_le
    rw [Nat.cast_sub this]; ring
  calc ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
        ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1))
      = (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1))) +
          (ProbabilityTheory.cdf (M.sizeLaw i) (μ (w.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1))) := by ring
    _ ≤ typicalM lam gam1 gam2 * ((k.1 - w.1 : ℕ) : ℝ) / ((rem : ℝ) * M.p i) +
          typicalM lam gam1 gam2 * ((w.1 : ℝ) + 1) / ((rem : ℝ) * M.p i) := add_le_add h1 h2
    _ = typicalM lam gam1 gam2 * ((k.1 : ℝ) + 1) / ((rem : ℝ) * M.p i) := by
        rw [← add_div, ← mul_add, hkw]

/-- Truncated first-moment bound over each running-max step `(H_k, H_{k+1}]`:
`∫_{(H_k, H_{k+1}]} u dF_i(u) ≤ (k + 1) (cRow_{i_k} / b_{ii_k}) / (rem * p_i)`. -/
theorem integral_Ioc_id_runningMax_le {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : rem ≠ 0) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (htop : ∀ k : Fin m, subLPThreshold M i rem cRow (k.1 + 1) < ⊤) (k : Fin m) :
    ∫ u in Set.Ioc (runningMax (subCut M i rem cRow) k.1)
        (runningMax (subCut M i rem cRow) (k.1 + 1)), u ∂(M.sizeLaw i) ≤
      ((k.1 : ℝ) + 1) * (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)) /
        ((rem : ℝ) * M.p i) := by
  classical
  have hprob := M.sizeLaw_prob i
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hden_pos : 0 < (rem : ℝ) * M.p i :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrem)) hp_pos
  let cSc : Fin m → ℝ := fun s ↦ cRow (subLPOrder M i s) / M.b i (subLPOrder M i s)
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
  let hCut := subCut M i rem cRow
  let H := runningMax hCut
  by_cases hlt : H k.1 < H (k.1 + 1)
  · have hH_eq : H (k.1 + 1) = hCut k := by
      have hH' : H (k.1 + 1) = max (H k.1) (hCut k) := by
        dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
      rcases max_choice (H k.1) (hCut k) with h | h
      · exact absurd (hH'.trans h) hlt.ne'
      · exact hH'.trans h
    have hhCut_le_cSc : hCut k ≤ cSc k := by dsimp [hCut]; rw [subCut_def]; exact min_le_left _ _
    have hhCut_le_μ : hCut k ≤ μ (k.1 + 1) := by
      dsimp [hCut]; rw [subCut_def]; exact min_le_right _ _
    let T : Finset (Fin m) := Finset.univ.filter fun t ↦ t < k ∧ μ (t.1 + 1) ≤ cSc t
    let low : ℝ := if hT : T.Nonempty then μ ((T.max' hT).1 + 1) else 0
    let lowIdx : ℕ := if hT : T.Nonempty then (T.max' hT).1 + 1 else 0
    have hlow_nn : 0 ≤ low := by
      dsimp [low]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hlow_le_H : low ≤ H k.1 := by
      dsimp [low]; split_ifs with hT
      · have ht := Finset.mem_filter.mp (Finset.max'_mem T hT)
        have hcut_t : μ ((T.max' hT).1 + 1) = hCut (T.max' hT) := by
          dsimp [hCut]; rw [subCut_def]; exact (min_eq_right ht.2.2).symm
        calc μ ((T.max' hT).1 + 1) = hCut (T.max' hT) := hcut_t
          _ ≤ H ((T.max' hT).1 + 1) := le_runningMax_succ hCut (T.max' hT)
          _ ≤ H k.1 := runningMax_mono hCut ht.2.1
      · exact runningMax_nonneg hCut k.1
    have hsub : Set.Ioc (H k.1) (H (k.1 + 1)) ⊆ Set.Ioc low (μ (k.1 + 1)) :=
      Set.Ioc_subset_Ioc hlow_le_H (hH_eq.symm ▸ hhCut_le_μ)
    have hint_le : ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) ≤
        intSize (M.sizeLaw i) (μ (k.1 + 1)) - intSize (M.sizeLaw i) low := by
      rw [← setIntegral_Ioc_id_eq_intSize_sub (M.sizeLaw i) hlow_nn
        ((hlow_le_H.trans hlt.le).trans (hH_eq.symm ▸ hhCut_le_μ))]
      have hid : IntegrableOn id (Set.Ioc low (μ (k.1 + 1))) (M.sizeLaw i) :=
        continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      exact setIntegral_mono_set hid
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ hlow_nn.trans hu.1.le)
        (Eventually.of_forall hsub)
    have hint_low : intSize (M.sizeLaw i) low = subLPCapTarget M i rem cRow lowIdx := by
      dsimp [low, lowIdx]; split_ifs with hT
      · exact intSize_subLPThreshold_eq M hp hrem hc (htop (T.max' hT))
      · simp
    rw [intSize_subLPThreshold_eq M hp hrem hc (htop k), hint_low,
      subLPCapTarget_def, subLPCapTarget_def, ← sub_div, ← Finset.sum_sub_distrib] at hint_le
    refine hint_le.trans (div_le_div_of_nonneg_right ?_ hden_pos.le)
    have hpt : ∀ s : Fin m, ((if s.1 < k.1 + 1 then cSc s else 0) -
        (if s.1 < lowIdx then cSc s else 0)) =
        if lowIdx ≤ s.1 ∧ s.1 ≤ k.1 then cSc s else 0 := fun s ↦ by
      have hlow_le_k : lowIdx ≤ k.1 + 1 := by
        dsimp [lowIdx]; split_ifs with hT
        · exact Nat.succ_le_succ (Finset.mem_filter.mp (Finset.max'_mem T hT)).2.1.le
        · exact Nat.zero_le _
      by_cases h1 : s.1 < k.1 + 1 <;> by_cases h2 : s.1 < lowIdx <;>
        by_cases h3 : lowIdx ≤ s.1 ∧ s.1 ≤ k.1 <;> simp [h1, h2, h3] <;> omega
    have hbd_s : ∀ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ k.1 then cSc s else 0) ≤
        if lowIdx ≤ s.1 ∧ s.1 ≤ k.1 then cSc k else 0 := fun s ↦ by
      split_ifs with hs
      · rcases lt_or_eq_of_le hs.2 with hsk | hsk
        · have hs_not : s ∉ T := fun hm ↦ by
            have hne : T.Nonempty := ⟨s, hm⟩
            have hlt' : s.1 < lowIdx := by
              dsimp [lowIdx]; simp only [hne, ↓reduceDIte]
              exact Nat.lt_succ_of_le (Finset.le_max' T s hm)
            exact hs.1.not_gt hlt'
          have hsc : cSc s < μ (s.1 + 1) := by
            by_contra hge; push Not at hge
            exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hge⟩)
          have hcut_s : cSc s = hCut s := by
            dsimp [hCut]; rw [subCut_def]; exact (min_eq_left hsc.le).symm
          calc cSc s = hCut s := hcut_s
            _ ≤ H (s.1 + 1) := le_runningMax_succ hCut s
            _ ≤ H k.1 := runningMax_mono hCut hsk
            _ ≤ hCut k := hlt.le.trans_eq hH_eq
            _ ≤ cSc k := hhCut_le_cSc
        · rw [Fin.ext hsk]
      · exact le_rfl
    calc _ = ∑ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ k.1 then cSc s else 0) :=
          Finset.sum_congr rfl fun s _ ↦ hpt s
      _ ≤ ∑ s : Fin m, (if lowIdx ≤ s.1 ∧ s.1 ≤ k.1 then cSc k else 0) :=
          Finset.sum_le_sum fun s _ ↦ hbd_s s
      _ = ((Finset.univ.filter fun s : Fin m ↦ lowIdx ≤ s.1 ∧ s.1 ≤ k.1).card : ℝ) * cSc k := by
          rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ ((k.1 : ℝ) + 1) * cSc k :=
          mul_le_mul_of_nonneg_right (card_filter_le_succ _ k.1 fun _ h ↦ h.2)
            (div_nonneg (hc _) (M.b_pos i _).le)
  · have heq : H k.1 = H (k.1 + 1) :=
      le_antisymm (runningMax_mono hCut (Nat.le_succ k.1)) (not_lt.mp hlt)
    change ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) ≤ _
    rw [heq, Set.Ioc_self, setIntegral_empty]
    exact div_nonneg (mul_nonneg (by positivity) (div_nonneg (hc _) (M.b_pos i _).le)) hden_pos.le

end Papers.arxiv_2012_07933

end
