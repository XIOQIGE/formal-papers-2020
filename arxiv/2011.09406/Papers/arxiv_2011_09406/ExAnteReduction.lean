module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchi Chawla, Kira Goldner, Anna R.
   Karlin, J. Benjamin Miller, "Non-Adaptive Matroid Prophet Inequalities", arXiv:2011.09406,
   https://arxiv.org/abs/2011.09406. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09406.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ex-Ante Relaxation to the Matroid Polytope (Section 4)

This module formalizes Section 4 (`sec:tipi`, `main.tex:588-654`) of Chawla–Goldner–Karlin–Miller,
*Non-Adaptive Matroid Prophet Inequalities* (`arXiv:2011.09406`), establishing:

## Main definitions

* `QuantileThreshold`: a randomized non-adaptive single-item threshold rule mixing an upper rule
  (`≥ q`) with probability `prob ∈ [0, 1]` and a lower rule (`> q`) with probability `1 - prob`
  (or `never` when the target probability is `0`), handling arbitrary distributions including atoms.
* `QuantileThreshold.acceptProb`, `QuantileThreshold.expectedVal`, `realizedRule`,
  `bernoulliAlgExpectedVal`: acceptance probability, expected accepted value, realized deterministic
  threshold vector, and expected value of the greedy algorithm on a Bernoulli instance.

## Main results

* `greedy_weight_ge_of_pairwise_le` (`main.tex:609-615`): the non-decreasing weight ordering
  minimizes the greedy matroid basis weight across all arrival orders.
* `exists_topQuantile_threshold`: single-variable Neyman–Pearson top-quantile threshold theorem
  with monotonicity in the target probability `p`.
* `exists_measurable_optIndep`: measurable selection of a maximum-weight independent set `I*`,
  whose ex-ante marginal probabilities `p_i = Pr[i ∈ I*]` belong to `matroidPolytope M`.
* `exists_deterministic_thresholdRule_ge_bernoulli`: finite multilinearity averaging and
  derandomization showing that a single deterministic `ThresholdRule` vector supported on `S`
  achieves the order-independent Bernoulli lower bound under every arrival order.
* `exAnte_bernoulli_reduction` (Lemma 1, `main.tex:618-653`): given any
  finite matroid `M` and independent nonnegative integrable weights `X`, constructs `p ∈ 𝒫_M`,
  `t ≥ 0` with `OPT(X, M) ≤ ∑_i p_i t_i`, together with exact Bernoulli coupling via quantile
  thresholds (and scaled quantile thresholds at any `α ∈ (0, 1]`).
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Pointwise Topology

section WorstCaseOrdering

variable {E : Type*}

/-- Abel summation identity on `Fin n`: for `c : Fin (n + 1) → ℝ` with `c 0 = 0`,
`∑ i : Fin n, (c i.succ - c i.castSucc) * w i` telescopes into the endpoint term minus the
difference sum. -/
private lemma sum_diff_mul_eq_abel : ∀ (n : ℕ) (w : Fin (n + 1) → ℝ) (c : Fin (n + 2) → ℝ),
    c 0 = 0 →
    ∑ i : Fin (n + 1), (c i.succ - c i.castSucc) * w i =
      c (Fin.last (n + 1)) * w (Fin.last n) -
        ∑ i : Fin n, c i.succ.castSucc * (w i.succ - w i.castSucc)
  | 0, w, c, hc0 => by
    simp [hc0]
  | n + 1, w, c, hc0 => by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have ih := sum_diff_mul_eq_abel n (fun i ↦ w i.castSucc) (fun i ↦ c i.castSucc) hc0
    simp only [Fin.succ_castSucc] at ih ⊢
    rw [ih]
    have hlast1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have hlast2 : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
    have hlast3 : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := rfl
    rw [hlast1, hlast2, hlast3]
    ring

/-- The greedy selection on a list `l` is a matroid basis of the active elements in `l`. -/
private lemma greedyThresholdSelect_isBasis' (M : Matroid E) (τ : E → ThresholdRule)
    (l : List E) (x : E → ℝ) :
    M.IsBasis' (greedyThresholdSelect M τ l x : Set E)
      {e : E | e ∈ l ∧ (τ e).accepts (x e)} := by
  refine ⟨⟨greedyThresholdSelect_indep M τ l x, fun e he ↦
    ⟨greedyThresholdSelect_subset_order M τ l x he,
      greedyThresholdSelect_accepts M τ l x he⟩⟩, fun J hJ hsub e heJ ↦ ?_⟩
  have hins : M.Indep (insert e (greedyThresholdSelect M τ l x : Set E)) :=
    hJ.1.subset (Set.insert_subset heJ hsub)
  exact mem_greedyThresholdSelect_of_indep_insert M τ (hJ.2 heJ).1 (hJ.2 heJ).2 hins

/-- Worst-case greedy ordering (`main.tex:609-615`): if `order₁` lists all elements of `E` in
non-decreasing weight order (`x i ≤ x j`), then for any other ordering `order₂` of `E`, the greedy
algorithm under `order₁` achieves at most the weight achieved under `order₂`. -/
theorem greedy_weight_ge_of_pairwise_le [Finite E] (M : Matroid E) (τ : E → ThresholdRule)
    {x : E → ℝ} {order₁ order₂ : List E}
    (hnodup₁ : order₁.Nodup) (hmem₁ : ∀ e : E, e ∈ order₁)
    (hmem₂ : ∀ e : E, e ∈ order₂)
    (hmono : order₁.Pairwise (fun i j ↦ x i ≤ x j)) :
    algVal M τ order₁ x ≤ algVal M τ order₂ x := by
  classical
  have := Fintype.ofFinite E
  rw [algVal_eq_sum, algVal_eq_sum]
  set I₁ := greedyThresholdSelect M τ order₁ x
  set I₂ := greedyThresholdSelect M τ order₂ x
  cases hlen : order₁.length with
  | zero =>
    have hnil : order₁ = [] := List.eq_nil_of_length_eq_zero hlen
    have hempty : IsEmpty E := ⟨fun e ↦ by simpa [hnil] using hmem₁ e⟩
    have hI₁ : I₁ = ∅ := Finset.eq_empty_of_isEmpty I₁
    have hI₂ : I₂ = ∅ := Finset.eq_empty_of_isEmpty I₂
    simp [hI₁, hI₂]
  | succ m =>
    let eOf : Fin (m + 1) → E := fun i ↦ order₁[i.1]'(by omega)
    have heOf_bij : Function.Bijective eOf := by
      refine ⟨fun i j hij ↦ ?_, fun e ↦ ?_⟩
      · have hidx := (List.Nodup.getElem_inj_iff hnodup₁).mp hij
        exact Fin.ext hidx
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem₁ e)
        exact ⟨⟨k, by omega⟩, rfl⟩
    let w : Fin (m + 1) → ℝ := fun i ↦ x (eOf i)
    have hw_mono : ∀ i : Fin m, w i.castSucc ≤ w i.succ := by
      intro i
      exact List.pairwise_iff_getElem.mp hmono i.1 (i.1 + 1) (by omega) (by omega)
        (Nat.lt_succ_self _)
    let pref : Fin (m + 2) → Finset E := fun k ↦ (order₁.take k.1).toFinset
    let c₁ : Fin (m + 2) → ℝ := fun k ↦ ((I₁ ∩ pref k).card : ℝ)
    let c₂ : Fin (m + 2) → ℝ := fun k ↦ ((I₂ ∩ pref k).card : ℝ)
    have hsum_eq : ∀ I : Finset E,
        ∑ e ∈ I, x e =
          ∑ i : Fin (m + 1),
            (((I ∩ pref i.succ).card : ℝ) - ((I ∩ pref i.castSucc).card : ℝ)) * w i := by
      intro I
      have hterm : ∀ i : Fin (m + 1),
          (((I ∩ pref i.succ).card : ℝ) - ((I ∩ pref i.castSucc).card : ℝ)) * w i =
            if eOf i ∈ I then x (eOf i) else 0 := by
        intro i
        have htake : order₁.take (i.1 + 1) = order₁.take i.1 ++ [eOf i] := by
          simp [eOf]
        have hpref_succ : pref i.succ = insert (eOf i) (pref i.castSucc) := by
          simp only [pref, Fin.val_succ, Fin.val_castSucc, htake, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          ext y
          simp [or_comm]
        have hnot_pref : eOf i ∉ pref i.castSucc := by
          simp only [pref, Fin.val_castSucc, List.mem_toFinset]
          intro hmem
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
          have hlt_take : j < i.1 := by
            have := List.length_take_le i.1 order₁
            omega
          have hget : order₁[j]'(by omega) = order₁[i.1]'(by omega) := by
            simpa [eOf, List.getElem_take] using hjeq
          have := (List.Nodup.getElem_inj_iff hnodup₁).mp hget
          omega
        by_cases heI : eOf i ∈ I
        · have hins : I ∩ pref i.succ = insert (eOf i) (I ∩ pref i.castSucc) := by
            rw [hpref_succ]
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hyI, rfl | hyP⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hyI, hyP⟩
            · rintro (rfl | ⟨hyI, hyP⟩)
              · exact ⟨heI, Or.inl rfl⟩
              · exact ⟨hyI, Or.inr hyP⟩
          have hnotI : eOf i ∉ I ∩ pref i.castSucc := fun h ↦ hnot_pref (Finset.mem_inter.mp h).2
          rw [hins, Finset.card_insert_of_notMem hnotI, Nat.cast_add, Nat.cast_one]
          simp [heI, w]
        · have heq : I ∩ pref i.succ = I ∩ pref i.castSucc := by
            rw [hpref_succ]
            ext y
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hyI, rfl | hyP⟩
              · exact absurd hyI heI
              · exact ⟨hyI, hyP⟩
            · rintro ⟨hyI, hyP⟩
              exact ⟨hyI, Or.inr hyP⟩
          rw [heq]
          simp [heI]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      have hreidx : ∑ i : Fin (m + 1), (if eOf i ∈ I then x (eOf i) else 0) =
          ∑ e : E, (if e ∈ I then x e else 0) :=
        Fintype.sum_bijective eOf heOf_bij _ _ (fun _ ↦ rfl)
      rw [hreidx, Finset.sum_ite_mem, Finset.univ_inter]
    have hc₁0 : c₁ 0 = 0 := by simp [c₁, pref]
    have hc₂0 : c₂ 0 = 0 := by simp [c₂, pref]
    have hbasis₁ : M.IsBasis' (I₁ : Set E) {e : E | (τ e).accepts (x e)} := by
      have h := greedyThresholdSelect_isBasis' M τ order₁ x
      have hset : {e : E | e ∈ order₁ ∧ (τ e).accepts (x e)} = {e : E | (τ e).accepts (x e)} := by
        ext e; simp [hmem₁ e]
      rwa [hset] at h
    have hbasis₂ : M.IsBasis' (I₂ : Set E) {e : E | (τ e).accepts (x e)} := by
      have h := greedyThresholdSelect_isBasis' M τ order₂ x
      have hset : {e : E | e ∈ order₂ ∧ (τ e).accepts (x e)} = {e : E | (τ e).accepts (x e)} := by
        ext e; simp [hmem₂ e]
      rwa [hset] at h
    have hlast_eq : c₁ (Fin.last (m + 1)) = c₂ (Fin.last (m + 1)) := by
      have hpref_all : pref (Fin.last (m + 1)) = Finset.univ := by
        ext e
        simp only [pref, Fin.val_last, ← hlen, List.take_length, List.mem_toFinset,
          Finset.mem_univ, iff_true]
        exact hmem₁ e
      simp only [c₁, c₂, hpref_all, Finset.inter_univ]
      have hcard₁ : I₁.card = M.rk {e : E | (τ e).accepts (x e)} := by
        rw [← Set.ncard_coe_finset, hbasis₁.rk_eq_ncard]
      have hcard₂ : I₂.card = M.rk {e : E | (τ e).accepts (x e)} := by
        rw [← Set.ncard_coe_finset, hbasis₂.rk_eq_ncard]
      rw [hcard₁, hcard₂]
    have hpref_le : ∀ k : Fin (m + 2), c₂ k ≤ c₁ k := by
      intro k
      simp only [c₁, c₂]
      have hsplit : order₁ = order₁.take k.1 ++ order₁.drop k.1 :=
        (List.take_append_drop k.1 order₁).symm
      have hdisj : ∀ e ∈ order₁.take k.1, e ∉ order₁.drop k.1 := by
        have hnd := hnodup₁
        rw [hsplit] at hnd
        intro e he1 he2
        exact (List.nodup_append.mp hnd).2.2 e he1 e he2 rfl
      have hI₁_pref : I₁ ∩ pref k = greedyThresholdSelect M τ (order₁.take k.1) x := by
        ext e
        simp only [Finset.mem_inter, pref, List.mem_toFinset]
        constructor
        · rintro ⟨heI₁, heTake⟩
          have heI₁' : e ∈ greedyThresholdSelect M τ (order₁.take k.1 ++ order₁.drop k.1) x := by
            rwa [← hsplit]
          exact (mem_greedyThresholdSelect_append_iff_of_mem_left M τ hdisj x heTake).mp heI₁'
        · intro heG
          have heTake : e ∈ order₁.take k.1 := greedyThresholdSelect_subset_order M τ _ x heG
          have heI₁' : e ∈ greedyThresholdSelect M τ (order₁.take k.1 ++ order₁.drop k.1) x :=
            (mem_greedyThresholdSelect_append_iff_of_mem_left M τ hdisj x heTake).mpr heG
          refine ⟨?_, heTake⟩
          change e ∈ greedyThresholdSelect M τ order₁ x
          rwa [hsplit]
      have hbasis_k := greedyThresholdSelect_isBasis' M τ (order₁.take k.1) x
      have hcard₁ : (I₁ ∩ pref k).card =
          M.rk {e : E | e ∈ order₁.take k.1 ∧ (τ e).accepts (x e)} := by
        rw [hI₁_pref, ← Set.ncard_coe_finset, hbasis_k.rk_eq_ncard]
      have hI₂_indep : M.Indep ((I₂ ∩ pref k : Finset E) : Set E) :=
        (greedyThresholdSelect_indep M τ order₂ x).subset
          (Finset.coe_subset.mpr Finset.inter_subset_left)
      have hI₂_sub : ((I₂ ∩ pref k : Finset E) : Set E) ⊆
          {e : E | e ∈ order₁.take k.1 ∧ (τ e).accepts (x e)} := by
        intro e he
        rcases Finset.mem_inter.mp (Finset.mem_coe.mp he) with ⟨he2, heP⟩
        exact ⟨List.mem_toFinset.mp heP, greedyThresholdSelect_accepts M τ order₂ x he2⟩
      have hcard₂ : (I₂ ∩ pref k).card ≤
          M.rk {e : E | e ∈ order₁.take k.1 ∧ (τ e).accepts (x e)} := by
        rw [← Set.ncard_coe_finset, ← hI₂_indep.rk_eq_ncard]
        exact M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite (Set.toFinite _)) hI₂_sub
      exact_mod_cast (hcard₁ ▸ hcard₂)
    rw [hsum_eq I₁, hsum_eq I₂, sum_diff_mul_eq_abel m w c₁ hc₁0,
      sum_diff_mul_eq_abel m w c₂ hc₂0, hlast_eq]
    have hdiff : ∑ i : Fin m, c₂ i.succ.castSucc * (w i.succ - w i.castSucc) ≤
        ∑ i : Fin m, c₁ i.succ.castSucc * (w i.succ - w i.castSucc) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hpref_le i.succ.castSucc) (sub_nonneg.mpr (hw_mono i))
    linarith

end WorstCaseOrdering

section QuantileThreshold

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A randomized non-adaptive single-item threshold rule mixing an upper rule `upper` with
probability `prob ∈ [0, 1]` and a lower rule `lower` with probability `1 - prob`.
For continuous distributions, `upper` and `lower` agree almost everywhere. -/
structure QuantileThreshold where
  /-- Upper threshold rule (selected with probability `prob`). -/
  upper : ThresholdRule
  /-- Lower threshold rule (selected with probability `1 - prob`). -/
  lower : ThresholdRule
  /-- Mixing probability for `upper`. -/
  prob : ℝ
  /-- Nonnegativity of `prob`. -/
  prob_nonneg : 0 ≤ prob
  /-- Upper bound `prob ≤ 1`. -/
  prob_le_one : prob ≤ 1

/-- Acceptance probability of a `QuantileThreshold` on random variable `Y`. -/
noncomputable def QuantileThreshold.acceptProb (qt : QuantileThreshold) (μ : Measure Ω)
    (Y : Ω → ℝ) : ℝ :=
  qt.prob * μ.real {ω | qt.upper.accepts (Y ω)} +
    (1 - qt.prob) * μ.real {ω | qt.lower.accepts (Y ω)}

/-- Expected accepted value of a `QuantileThreshold` on random variable `Y`. -/
noncomputable def QuantileThreshold.expectedVal (qt : QuantileThreshold) (μ : Measure Ω)
    (Y : Ω → ℝ) : ℝ :=
  qt.prob * (∫ ω, Set.indicator {ω' | qt.upper.accepts (Y ω')} Y ω ∂μ) +
    (1 - qt.prob) * (∫ ω, Set.indicator {ω' | qt.lower.accepts (Y ω')} Y ω ∂μ)

/-- Evaluation formula for `QuantileThreshold.acceptProb`. -/
lemma QuantileThreshold.acceptProb_eq (qt : QuantileThreshold) (μ : Measure Ω) (Y : Ω → ℝ) :
    qt.acceptProb μ Y =
      qt.prob * μ.real {ω | qt.upper.accepts (Y ω)} +
        (1 - qt.prob) * μ.real {ω | qt.lower.accepts (Y ω)} := by
  rfl

/-- Evaluation formula for `QuantileThreshold.expectedVal`. -/
lemma QuantileThreshold.expectedVal_eq (qt : QuantileThreshold) (μ : Measure Ω) (Y : Ω → ℝ) :
    qt.expectedVal μ Y =
      qt.prob * (∫ ω, Set.indicator {ω' | qt.upper.accepts (Y ω')} Y ω ∂μ) +
        (1 - qt.prob) * (∫ ω, Set.indicator {ω' | qt.lower.accepts (Y ω')} Y ω ∂μ) := by
  rfl

/-- `QuantileThreshold.acceptProb` is always nonnegative. -/
lemma QuantileThreshold.acceptProb_nonneg (qt : QuantileThreshold) (μ : Measure Ω) (Y : Ω → ℝ) :
    0 ≤ qt.acceptProb μ Y := by
  unfold QuantileThreshold.acceptProb
  have h1 : 0 ≤ qt.prob := qt.prob_nonneg
  have h2 : 0 ≤ 1 - qt.prob := sub_nonneg.mpr qt.prob_le_one
  have h3 : 0 ≤ μ.real {ω | qt.upper.accepts (Y ω)} := measureReal_nonneg
  have h4 : 0 ≤ μ.real {ω | qt.lower.accepts (Y ω)} := measureReal_nonneg
  nlinarith

/-- `QuantileThreshold.acceptProb` is at most `1` under a probability measure. -/
lemma QuantileThreshold.acceptProb_le_one (qt : QuantileThreshold) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) :
    qt.acceptProb μ Y ≤ 1 := by
  unfold QuantileThreshold.acceptProb
  have h1 : 0 ≤ qt.prob := qt.prob_nonneg
  have h2 : 0 ≤ 1 - qt.prob := sub_nonneg.mpr qt.prob_le_one
  have h3 : μ.real {ω | qt.upper.accepts (Y ω)} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h4 : μ.real {ω | qt.lower.accepts (Y ω)} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  nlinarith

/-- `QuantileThreshold.expectedVal` is nonnegative for nonnegative `Y`. -/
lemma QuantileThreshold.expectedVal_nonneg (qt : QuantileThreshold) (μ : Measure Ω) {Y : Ω → ℝ}
    (hY_nonneg : ∀ ω, 0 ≤ Y ω) : 0 ≤ qt.expectedVal μ Y := by
  unfold QuantileThreshold.expectedVal
  have h1 : 0 ≤ qt.prob := qt.prob_nonneg
  have h2 : 0 ≤ 1 - qt.prob := sub_nonneg.mpr qt.prob_le_one
  have h3 : 0 ≤ ∫ ω, Set.indicator {ω' | qt.upper.accepts (Y ω')} Y ω ∂μ :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hY_nonneg ω) _
  have h4 : 0 ≤ ∫ ω, Set.indicator {ω' | qt.lower.accepts (Y ω')} Y ω ∂μ :=
    integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ hY_nonneg ω) _
  nlinarith

/-- The degenerate `never` quantile threshold (target probability `0`). -/
def QuantileThreshold.never : QuantileThreshold where
  upper := .never
  lower := .never
  prob := 0
  prob_nonneg := le_rfl
  prob_le_one := zero_le_one

lemma QuantileThreshold.never_acceptProb (μ : Measure Ω) (Y : Ω → ℝ) :
    QuantileThreshold.never.acceptProb μ Y = 0 := by
  simp [QuantileThreshold.acceptProb, QuantileThreshold.never]

lemma QuantileThreshold.never_expectedVal (μ : Measure Ω) (Y : Ω → ℝ) :
    QuantileThreshold.never.expectedVal μ Y = 0 := by
  simp [QuantileThreshold.expectedVal, QuantileThreshold.never]

/-- Helper: tail probability `μ.real {Y > n}` converges to `0` as `n → ∞`. -/
private lemma tendsto_tail_measure_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : Measurable Y) :
    Tendsto (fun n : ℕ ↦ μ {ω | (n : ℝ) < Y ω}) atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ {ω | (n : ℝ) < Y ω}) := by
    intro m n hmn ω hω
    exact lt_of_le_of_lt (by exact_mod_cast hmn) (show (n : ℝ) < Y ω from hω)
  have hmeas : ∀ n : ℕ, NullMeasurableSet {ω | (n : ℝ) < Y ω} μ := fun n ↦
    (measurableSet_Ioi.preimage hY_meas).nullMeasurableSet
  have hfin : ∃ n : ℕ, μ {ω | (n : ℝ) < Y ω} ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < Y ω}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge (Y ω)
  have htend := tendsto_measure_iInter_atTop hmeas hanti hfin
  rwa [hinter, measure_empty] at htend

/-- Single-variable Neyman–Pearson top-quantile threshold theorem: for any measurable nonnegative
integrable `Y : Ω → ℝ` and any `p ∈ [0, 1]`, there exists a `QuantileThreshold` `qt` such that:
1. `qt.acceptProb μ Y = p`;
2. for every measurable function `z : Ω → ℝ` with `0 ≤ z ≤ 1` and `∫ z ∂μ = p`,
   `∫ ω, Y ω * z ω ∂μ ≤ qt.expectedVal μ Y`;
3. in particular, for every measurable event `H` with `μ.real H = p`,
   `∫ ω, H.indicator Y ω ∂μ ≤ qt.expectedVal μ Y`;
4. if `Y` is atomless (`∀ c, μ {ω | Y ω = c} = 0`), then `qt.upper` and `qt.lower` agree `μ`-a.e.
   and `qt.upper = ThresholdRule.ofWithTop T` for some `T : WithTop ℝ`. -/
theorem exists_topQuantile_threshold {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_int : Integrable Y μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ qt : QuantileThreshold,
      qt.acceptProb μ Y = p ∧
      (∀ (z : Ω → ℝ), Measurable z → (∀ ω, 0 ≤ z ω) → (∀ ω, z ω ≤ 1) →
        (∫ ω, z ω ∂μ) = p → ∫ ω, Y ω * z ω ∂μ ≤ qt.expectedVal μ Y) ∧
      (∀ H : Set Ω, MeasurableSet H → μ.real H = p →
        ∫ ω, H.indicator Y ω ∂μ ≤ qt.expectedVal μ Y) ∧
      (∃ T : WithTop ℝ, qt.upper = ThresholdRule.ofWithTop T ∧
        ((∀ c : ℝ, μ {ω | Y ω = c} = 0) →
          μ.real {ω | qt.upper.accepts (Y ω)} = p ∧
          ∫ ω, Set.indicator {ω' | qt.upper.accepts (Y ω')} Y ω ∂μ = qt.expectedVal μ Y)) := by
  by_cases hpzero : p = 0
  · subst hpzero
    refine ⟨QuantileThreshold.never, QuantileThreshold.never_acceptProb μ Y, ?_, ?_,
      ⟨⊤, rfl, fun _ ↦ by
        simp [QuantileThreshold.never, QuantileThreshold.expectedVal]⟩⟩
    · intro z hz_meas hz0 _ hz_int
      have hzae : z =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
        (integral_eq_zero_iff_of_nonneg hz0 (Integrable.of_bound hz_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hz0 ω)]
            exact ‹∀ ω, z ω ≤ 1› ω))).mp hz_int
      have hmul : (fun ω ↦ Y ω * z ω) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hzae] with ω hω
        simp [hω]
      rw [integral_congr_ae hmul, integral_zero, QuantileThreshold.never_expectedVal]
    · intro H _ hH0
      have hμH : μ H = 0 := by
        rw [Measure.real] at hH0
        exact (ENNReal.toReal_eq_zero_iff _).mp hH0 |>.resolve_right (measure_ne_top μ H)
      have hind : H.indicator Y =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
        have hae : ∀ᵐ ω ∂μ, ω ∉ H := by
          rw [ae_iff]
          simpa using hμH
        filter_upwards [hae] with ω hω
        simp [Set.indicator, hω]
      rw [integral_congr_ae hind, integral_zero, QuantileThreshold.never_expectedVal]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero)
    let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ μ.real {ω | x < Y ω} ≤ p}
    have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1⟩
    have hS_ne : S.Nonempty := by
      have htend := tendsto_tail_measure_zero (μ := μ) hY_meas
      have hpos_enn : (0 : ENNReal) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp_pos
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) (ENNReal.ofReal p) hpos_enn
      refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
      have hle := hN N le_rfl
      rw [Measure.real]
      exact (ENNReal.toReal_le_of_le_ofReal hp0 hle)
    let q : ℝ := sInf S
    have hq_nonneg : 0 ≤ q := le_csInf hS_ne fun x hx ↦ hx.1
    -- Show `μ.real {Y > q} ≤ p`.
    have hgt_le : μ.real {ω | q < Y ω} ≤ p := by
      have hseq : ∀ n : ℕ, ∃ x ∈ S, x < q + 1 / ((n : ℝ) + 1) := by
        intro n
        have hlt : q < q + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right q (by positivity)
        exact exists_lt_of_csInf_lt hS_ne hlt
      choose xs hxsS hxs_lt using hseq
      have hmono_y : Monotone (fun n : ℕ ↦ {ω | q + 1 / ((n : ℝ) + 1) < Y ω}) := by
        intro m n hmn ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      have hunion_y : (⋃ n : ℕ, {ω | q + 1 / ((n : ℝ) + 1) < Y ω}) = {ω | q < Y ω} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, hn⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · intro hω
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω)
          exact ⟨n, by linarith⟩
      have htend_y := tendsto_measure_iUnion_atTop (μ := μ) hmono_y
      rw [hunion_y] at htend_y
      have hle_enn : ∀ n : ℕ, μ {ω | q + 1 / ((n : ℝ) + 1) < Y ω} ≤ ENNReal.ofReal p := by
        intro n
        have hsub : {ω | q + 1 / ((n : ℝ) + 1) < Y ω} ⊆ {ω | xs n < Y ω} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          linarith [hxs_lt n]
        refine (measure_mono hsub).trans ?_
        have hxs_p : μ.real {ω | xs n < Y ω} ≤ p := (hxsS n).2
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | xs n < Y ω})]
        exact ENNReal.ofReal_le_ofReal hxs_p
      have hlim_le : μ {ω | q < Y ω} ≤ ENNReal.ofReal p :=
        le_of_tendsto htend_y (Filter.Eventually.of_forall hle_enn)
      exact ENNReal.toReal_le_of_le_ofReal hp0 hlim_le
    -- Show `p ≤ μ.real {Y ≥ q}`.
    have hge_ge : p ≤ μ.real {ω | q ≤ Y ω} := by
      by_cases hq0 : q = 0
      · rw [hq0]
        have huniv : {ω | (0 : ℝ) ≤ Y ω} = Set.univ := by
          ext ω; simp [hY_nonneg ω]
        rw [huniv, probReal_univ]
        exact hp1
      · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
        let seq : ℕ → ℝ := fun n ↦ max 0 (q - 1 / ((n : ℝ) + 1))
        have hanti_s : Antitone (fun n : ℕ ↦ {ω | seq n < Y ω}) := by
          intro m n hmn ω hω
          have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          have hseq_le : seq m ≤ seq n := max_le_max_left 0 (by linarith)
          exact lt_of_le_of_lt hseq_le hω
        have hinter_s : (⋂ n : ℕ, {ω | seq n < Y ω}) = {ω | q ≤ Y ω} := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · intro hall
            by_contra hlt
            push Not at hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have h1 := hall n
            have h2 : q - 1 / ((n : ℝ) + 1) ≤ seq n := le_max_right _ _
            linarith
          · intro hge n
            have hpos1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact max_lt (lt_of_lt_of_le hq_pos hge) (by linarith)
        have hmeas_s : ∀ n : ℕ, NullMeasurableSet {ω | seq n < Y ω} μ := fun n ↦
          (measurableSet_Ioi.preimage hY_meas).nullMeasurableSet
        have htend_s := tendsto_measure_iInter_atTop hmeas_s hanti_s ⟨0, measure_ne_top μ _⟩
        rw [hinter_s] at htend_s
        have hge_enn : ∀ n : ℕ, ENNReal.ofReal p ≤ μ {ω | seq n < Y ω} := by
          intro n
          have hlt_q : seq n < q := max_lt hq_pos (by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)
          have hnotS : seq n ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hS_bdd hmem) hlt_q
          have hgt_p : p < μ.real {ω | seq n < Y ω} := by
            by_contra hle
            push Not at hle
            exact hnotS ⟨le_max_left _ _, hle⟩
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | seq n < Y ω})]
          exact ENNReal.ofReal_le_ofReal (le_of_lt hgt_p)
        have hlim_ge : ENNReal.ofReal p ≤ μ {ω | q ≤ Y ω} :=
          ge_of_tendsto htend_s (Filter.Eventually.of_forall hge_enn)
        rw [Measure.real]
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp hlim_ge
    -- Decompose `{Y ≥ q} = {Y > q} ⊔ {Y = q}` and choose mixing weight `γ ∈ [0, 1]`.
    have hgt_meas : MeasurableSet {ω | q < Y ω} := measurableSet_Ioi.preimage hY_meas
    have heq_meas : MeasurableSet {ω | Y ω = q} := (measurableSet_singleton q).preimage hY_meas
    have hge_meas : MeasurableSet {ω | q ≤ Y ω} := measurableSet_Ici.preimage hY_meas
    have hge_union : {ω | q ≤ Y ω} = {ω | q < Y ω} ∪ {ω | Y ω = q} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact le_iff_lt_or_eq.trans (by tauto)
    have hdisj : Disjoint {ω | q < Y ω} {ω | Y ω = q} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact ne_of_gt h1 h2
    have hge_prob : μ.real {ω | q ≤ Y ω} = μ.real {ω | q < Y ω} + μ.real {ω | Y ω = q} := by
      rw [hge_union, measureReal_union hdisj heq_meas]
    let γ : ℝ := if μ.real {ω | Y ω = q} = 0 then 0
      else (p - μ.real {ω | q < Y ω}) / μ.real {ω | Y ω = q}
    have hγ0 : 0 ≤ γ := by
      unfold γ
      split_ifs with h0
      · exact le_rfl
      · exact div_nonneg (sub_nonneg.mpr hgt_le) measureReal_nonneg
    have hγ1 : γ ≤ 1 := by
      unfold γ
      split_ifs with h0
      · exact zero_le_one
      · have hpos_eq : 0 < μ.real {ω | Y ω = q} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        rw [div_le_one hpos_eq]
        linarith [hge_ge, hge_prob]
    let qt : QuantileThreshold :=
      { upper := .ge q, lower := .gt q, prob := γ, prob_nonneg := hγ0, prob_le_one := hγ1 }
    have hqt_prob : qt.acceptProb μ Y = p := by
      unfold QuantileThreshold.acceptProb
      simp only [qt, ThresholdRule.accepts_ge, ThresholdRule.accepts_gt, hge_prob]
      have hmul : γ * μ.real {ω | Y ω = q} = p - μ.real {ω | q < Y ω} := by
        unfold γ
        split_ifs with h0
        · rw [h0, mul_zero]
          linarith [hgt_le, hge_ge, hge_prob]
        · exact div_mul_cancel₀ _ h0
      linarith
    have hge_int_split :
        ∫ ω, Set.indicator {ω' | q ≤ Y ω'} Y ω ∂μ =
          (∫ ω, Set.indicator {ω' | q < Y ω'} Y ω ∂μ) +
            ∫ ω, Set.indicator {ω' | Y ω' = q} Y ω ∂μ := by
      rw [hge_union, ← integral_add (hY_int.indicator hgt_meas) (hY_int.indicator heq_meas)]
      congr 1
      exact Set.indicator_union_of_disjoint hdisj Y
    have hqt_val : qt.expectedVal μ Y =
        ∫ ω, Y ω * (Set.indicator {ω' | q < Y ω'} (1 : Ω → ℝ) ω +
          γ * Set.indicator {ω' | Y ω' = q} (1 : Ω → ℝ) ω) ∂μ := by
      have hw_eq : (fun ω ↦ Y ω * (Set.indicator {ω' | q < Y ω'} (1 : Ω → ℝ) ω +
            γ * Set.indicator {ω' | Y ω' = q} (1 : Ω → ℝ) ω)) =
          fun ω ↦ Set.indicator {ω' | q < Y ω'} Y ω +
            γ * Set.indicator {ω' | Y ω' = q} Y ω := by
        funext ω
        by_cases h1 : q < Y ω <;> by_cases h2 : Y ω = q <;> simp [Set.indicator, h1, h2] <;> ring
      rw [hw_eq, integral_add (hY_int.indicator hgt_meas)
        ((hY_int.indicator heq_meas).const_mul γ), integral_const_mul]
      unfold QuantileThreshold.expectedVal
      simp only [qt, ThresholdRule.accepts_ge, ThresholdRule.accepts_gt, hge_int_split]
      ring
    -- Neyman–Pearson optimality for any `0 ≤ z ≤ 1` with `∫ z = p`.
    have hopt_z : ∀ (z : Ω → ℝ), Measurable z → (∀ ω, 0 ≤ z ω) → (∀ ω, z ω ≤ 1) →
        (∫ ω, z ω ∂μ) = p → ∫ ω, Y ω * z ω ∂μ ≤ qt.expectedVal μ Y := by
      intro z hz_meas hz0 hz1 hz_int
      let w : Ω → ℝ := fun ω ↦
        Set.indicator {ω' | q < Y ω'} (1 : Ω → ℝ) ω +
          γ * Set.indicator {ω' | Y ω' = q} (1 : Ω → ℝ) ω
      have h1gt_int : Integrable (Set.indicator {ω' | q < Y ω'} (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hgt_meas
      have h1eq_int : Integrable (Set.indicator {ω' | Y ω' = q} (1 : Ω → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator heq_meas
      have hw_meas : Measurable w :=
        (measurable_const.indicator hgt_meas).add
          (measurable_const.mul (measurable_const.indicator heq_meas))
      have hw_int : Integrable w μ := h1gt_int.add (h1eq_int.const_mul γ)
      have hw_integral : ∫ ω, w ω ∂μ = p := by
        unfold w
        rw [integral_add h1gt_int (h1eq_int.const_mul γ),
          integral_const_mul, integral_indicator_one hgt_meas, integral_indicator_one heq_meas]
        have hmul : γ * μ.real {ω | Y ω = q} = p - μ.real {ω | q < Y ω} := by
          unfold γ
          split_ifs with h0
          · rw [h0, mul_zero]; linarith [hgt_le, hge_ge, hge_prob]
          · exact div_mul_cancel₀ _ h0
        linarith
      have hYw_int : Integrable (fun ω ↦ Y ω * w ω) μ := by
        refine Integrable.mono' hY_int ((hY_meas.mul hw_meas).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hw0 : 0 ≤ w ω := by
          unfold w
          by_cases h1 : q < Y ω <;> by_cases h2 : Y ω = q <;> simp [Set.indicator, h1, h2, hγ0]
        have hw1 : w ω ≤ 1 := by
          unfold w
          by_cases h1 : q < Y ω
          · have h2 : Y ω ≠ q := ne_of_gt h1
            simp [Set.indicator, h1, h2]
          · by_cases h2 : Y ω = q <;> simp [Set.indicator, h1, h2, hγ1]
        rw [Real.norm_of_nonneg (mul_nonneg (hY_nonneg ω) hw0)]
        nlinarith [hY_nonneg ω]
      have hYz_int : Integrable (fun ω ↦ Y ω * z ω) μ := by
        refine Integrable.mono' hY_int ((hY_meas.mul hz_meas).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hY_nonneg ω) (hz0 ω))]
        nlinarith [hY_nonneg ω, hz1 ω]
      have hz_int' : Integrable z μ :=
        Integrable.of_bound hz_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hz0 ω)]; exact hz1 ω)
      have hdiff_nonneg : ∀ ω, 0 ≤ (Y ω - q) * (w ω - z ω) := by
        intro ω
        rcases lt_trichotomy (Y ω) q with hlt | heq | hgt
        · have hw0 : w ω = 0 := by
            unfold w
            simp [Set.indicator, not_lt.mpr (le_of_lt hlt), ne_of_lt hlt]
          rw [hw0]
          nlinarith [hz0 ω]
        · rw [heq]; ring_nf; exact le_rfl
        · have hw1 : w ω = 1 := by
            unfold w
            simp [Set.indicator, hgt, ne_of_gt hgt]
          rw [hw1]
          nlinarith [hz1 ω]
      have hdiff_eq : (fun ω ↦ (Y ω - q) * (w ω - z ω)) =
          fun ω ↦ (Y ω * w ω - Y ω * z ω) - q * (w ω - z ω) := by
        funext ω; ring
      have hdiff_int : 0 ≤ ∫ ω, (Y ω - q) * (w ω - z ω) ∂μ := integral_nonneg hdiff_nonneg
      have hlin1 : ∫ ω, ((Y ω * w ω - Y ω * z ω) - q * (w ω - z ω)) ∂μ =
          (∫ ω, (Y ω * w ω - Y ω * z ω) ∂μ) - ∫ ω, q * (w ω - z ω) ∂μ :=
        integral_sub (hYw_int.sub hYz_int) ((hw_int.sub hz_int').const_mul q)
      have hlin2 : ∫ ω, (Y ω * w ω - Y ω * z ω) ∂μ =
          (∫ ω, Y ω * w ω ∂μ) - ∫ ω, Y ω * z ω ∂μ :=
        integral_sub hYw_int hYz_int
      have hlin3 : ∫ ω, q * (w ω - z ω) ∂μ = q * ((∫ ω, w ω ∂μ) - ∫ ω, z ω ∂μ) := by
        rw [integral_const_mul, integral_sub hw_int hz_int']
      rw [hdiff_eq, hlin1, hlin2, hlin3, hw_integral, hz_int, sub_self, mul_zero,
        sub_zero] at hdiff_int
      rw [hqt_val]
      linarith
    refine ⟨qt, hqt_prob, hopt_z, ?_, ⟨(q : WithTop ℝ), rfl, ?_⟩⟩
    · intro H hH hHp
      have hz := hopt_z (H.indicator (1 : Ω → ℝ)) (measurable_const.indicator hH)
        (fun ω ↦ by by_cases h : ω ∈ H <;> simp [Set.indicator, h])
        (fun ω ↦ by by_cases h : ω ∈ H <;> simp [Set.indicator, h])
        (by rw [integral_indicator_one hH, hHp])
      have heq : (fun ω ↦ Y ω * H.indicator (1 : Ω → ℝ) ω) = H.indicator Y := by
        funext ω
        by_cases h : ω ∈ H <;> simp [Set.indicator, h]
      rwa [heq] at hz
    · intro hatom
      have heq_zero : μ.real {ω | Y ω = q} = 0 := by
        rw [Measure.real, hatom q, ENNReal.toReal_zero]
      have hint_zero : ∫ ω, Set.indicator {ω' | Y ω' = q} Y ω ∂μ = 0 := by
        have hae : ∀ᵐ ω ∂μ, Y ω ≠ q := by
          rw [ae_iff]
          simpa using hatom q
        have hzero : Set.indicator {ω' | Y ω' = q} Y =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [hae] with ω hω
          simp [Set.indicator, hω]
        rw [integral_congr_ae hzero, integral_zero]
      constructor
      · have h1 := hqt_prob
        unfold QuantileThreshold.acceptProb at h1
        simp only [qt, ThresholdRule.accepts_ge, ThresholdRule.accepts_gt, hge_prob, heq_zero,
          add_zero] at h1 ⊢
        linarith
      · unfold QuantileThreshold.expectedVal
        simp only [qt, ThresholdRule.accepts_ge, ThresholdRule.accepts_gt, hge_int_split, hint_zero,
          add_zero]
        ring

/-- Monotonicity of top-quantile conditional expectation in the target probability: if `qt'` is a
top-quantile threshold at `p' ≤ p` and `qt` is any `QuantileThreshold` at `p`, then
`p · qt'.expectedVal μ Y ≥ p' · qt.expectedVal μ Y` (equivalently `t' ≥ t`). -/
lemma topQuantile_expectedVal_scale_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_int : Integrable Y μ)
    {p p' : ℝ} (hp0 : 0 < p) (hp'0 : 0 ≤ p') (hp'p : p' ≤ p)
    {qt qt' : QuantileThreshold} (hqt_prob : qt.acceptProb μ Y = p)
    (hqt'_opt : ∀ (z : Ω → ℝ), Measurable z → (∀ ω, 0 ≤ z ω) → (∀ ω, z ω ≤ 1) →
      (∫ ω, z ω ∂μ) = p' → ∫ ω, Y ω * z ω ∂μ ≤ qt'.expectedVal μ Y) :
    p' * qt.expectedVal μ Y ≤ p * qt'.expectedVal μ Y := by
  let α : ℝ := p' / p
  have hα0 : 0 ≤ α := div_nonneg hp'0 (le_of_lt hp0)
  have hα1 : α ≤ 1 := (div_le_one hp0).mpr hp'p
  let z : Ω → ℝ := fun ω ↦
    α * (qt.prob * Set.indicator {ω' | qt.upper.accepts (Y ω')} (1 : Ω → ℝ) ω +
      (1 - qt.prob) * Set.indicator {ω' | qt.lower.accepts (Y ω')} (1 : Ω → ℝ) ω)
  have hu_meas : MeasurableSet {ω | qt.upper.accepts (Y ω)} :=
    qt.upper.measurableSet_preimage hY_meas
  have hl_meas : MeasurableSet {ω | qt.lower.accepts (Y ω)} :=
    qt.lower.measurableSet_preimage hY_meas
  have hz_meas : Measurable z :=
    measurable_const.mul
      ((measurable_const.mul (measurable_const.indicator hu_meas)).add
        (measurable_const.mul (measurable_const.indicator hl_meas)))
  have hz0 : ∀ ω, 0 ≤ z ω := by
    intro ω
    unfold z
    have h1 : 0 ≤ qt.prob := qt.prob_nonneg
    have h2 : 0 ≤ 1 - qt.prob := sub_nonneg.mpr qt.prob_le_one
    by_cases hu : qt.upper.accepts (Y ω) <;> by_cases hl : qt.lower.accepts (Y ω) <;>
      simp [Set.indicator, hu, hl] <;> nlinarith
  have hz1 : ∀ ω, z ω ≤ 1 := by
    intro ω
    unfold z
    have h1 : 0 ≤ qt.prob := qt.prob_nonneg
    have h2 : 0 ≤ 1 - qt.prob := sub_nonneg.mpr qt.prob_le_one
    have hinner : qt.prob * Set.indicator {ω' | qt.upper.accepts (Y ω')} (1 : Ω → ℝ) ω +
        (1 - qt.prob) * Set.indicator {ω' | qt.lower.accepts (Y ω')} (1 : Ω → ℝ) ω ≤ 1 := by
      by_cases hu : qt.upper.accepts (Y ω) <;> by_cases hl : qt.lower.accepts (Y ω) <;>
        simp [Set.indicator, hu, hl] <;> linarith
    nlinarith
  have hz_int : ∫ ω, z ω ∂μ = p' := by
    unfold z
    have h1u : Integrable (Set.indicator {ω' | qt.upper.accepts (Y ω')} (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hu_meas
    have h1l : Integrable (Set.indicator {ω' | qt.lower.accepts (Y ω')} (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hl_meas
    rw [integral_const_mul, integral_add (h1u.const_mul qt.prob) (h1l.const_mul (1 - qt.prob)),
      integral_const_mul, integral_const_mul, integral_indicator_one hu_meas,
      integral_indicator_one hl_meas]
    have hacc : qt.prob * μ.real {ω | qt.upper.accepts (Y ω)} +
        (1 - qt.prob) * μ.real {ω | qt.lower.accepts (Y ω)} = p := hqt_prob
    rw [hacc]
    exact div_mul_cancel₀ p' (ne_of_gt hp0)
  have hle := hqt'_opt z hz_meas hz0 hz1 hz_int
  have hYz_eq : ∫ ω, Y ω * z ω ∂μ = α * qt.expectedVal μ Y := by
    have hfun : (fun ω ↦ Y ω * z ω) = fun ω ↦
        α * (qt.prob * Set.indicator {ω' | qt.upper.accepts (Y ω')} Y ω +
          (1 - qt.prob) * Set.indicator {ω' | qt.lower.accepts (Y ω')} Y ω) := by
      funext ω
      unfold z
      by_cases hu : qt.upper.accepts (Y ω) <;> by_cases hl : qt.lower.accepts (Y ω) <;>
        simp [Set.indicator, hu, hl] <;> ring
    rw [hfun, integral_const_mul,
      integral_add ((hY_int.indicator hu_meas).const_mul qt.prob)
        ((hY_int.indicator hl_meas).const_mul (1 - qt.prob)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hYz_eq] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hp0)
  have hcancel : p * (α * qt.expectedVal μ Y) = p' * qt.expectedVal μ Y := by
    simp only [α]
    field_simp [ne_of_gt hp0]
  linarith

end QuantileThreshold

section ExAnteReduction

variable {E : Type*} [Fintype E] {Ω : Type*} [MeasurableSpace Ω]

/-- Pick the first independent finset in a list `L` attaining the maximum weight `optVal M x`. -/
private noncomputable def pickOptFinset (M : Matroid E) (x : E → ℝ) : List (Finset E) → Finset E
  | [] => ∅
  | I :: rest =>
    let _ := Classical.decEq ℝ
    if ∑ e ∈ I, x e = optVal M x then I else pickOptFinset M x rest

/-- `pickOptFinset` outputs an element of `L` attaining `optVal M x` whenever one exists in `L`. -/
private lemma pickOptFinset_spec (M : Matroid E) (x : E → ℝ) :
    ∀ L : List (Finset E), (∀ I ∈ L, M.Indep (I : Set E)) →
      (∃ I ∈ L, ∑ e ∈ I, x e = optVal M x) →
      M.Indep (pickOptFinset M x L : Set E) ∧ ∑ e ∈ pickOptFinset M x L, x e = optVal M x
  | [], _, ⟨_, hmem, _⟩ => absurd hmem (List.not_mem_nil)
  | I :: rest, hL, hex => by
    unfold pickOptFinset
    split_ifs with h
    · exact ⟨hL I (List.mem_cons_self ..), h⟩
    · refine pickOptFinset_spec M x rest (fun J hJ ↦ hL J (List.mem_cons_of_mem I hJ)) ?_
      rcases hex with ⟨J, hJmem, hJeq⟩
      rcases List.mem_cons.mp hJmem with rfl | hJrest
      · exact absurd hJeq h
      · exact ⟨J, hJrest, hJeq⟩

/-- For any `J : Finset E`, `{ω | pickOptFinset M (fun e ↦ X e ω) L = J}` is measurable. -/
private lemma measurableSet_pickOptFinset_eq (M : Matroid E) {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (J : Finset E) :
    ∀ L : List (Finset E), MeasurableSet {ω | pickOptFinset M (fun e ↦ X e ω) L = J}
  | [] => by
    by_cases hJ : (∅ : Finset E) = J
    · subst hJ
      simp [pickOptFinset]
    · have : {ω : Ω | pickOptFinset M (fun e ↦ X e ω) [] = J} = ∅ := by
        ext ω; simp [pickOptFinset, hJ]
      rw [this]
      exact MeasurableSet.empty
  | I :: rest => by
    have hcond : MeasurableSet {ω | ∑ e ∈ I, X e ω = optVal M (fun e ↦ X e ω)} :=
      measurableSet_eq_fun (Finset.measurable_sum I fun e _ ↦ hX_meas e)
        (measurable_optVal M hX_meas)
    have hrest := measurableSet_pickOptFinset_eq M hX_meas J rest
    have heq : {ω | pickOptFinset M (fun e ↦ X e ω) (I :: rest) = J} =
        ({ω | ∑ e ∈ I, X e ω = optVal M (fun e ↦ X e ω)} ∩ {ω | I = J}) ∪
          ({ω | ∑ e ∈ I, X e ω = optVal M (fun e ↦ X e ω)}ᶜ ∩
            {ω | pickOptFinset M (fun e ↦ X e ω) rest = J}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        pickOptFinset]
      split_ifs with h <;> simp [h]
    rw [heq]
    refine (hcond.inter ?_).union (hcond.compl.inter hrest)
    by_cases hIJ : I = J
    · subst hIJ; simp
    · have : {ω : Ω | I = J} = ∅ := by ext ω; simp [hIJ]
      rw [this]; exact MeasurableSet.empty

/-- Measurable selection of a maximum-weight independent set `I*` (`main.tex:636-640`): there
exists `Istar : Ω → Finset E` attaining `optVal M` everywhere, with measurable membership events
`{ω | e ∈ Istar ω}` whose probabilities `p e = μ.real {ω | e ∈ Istar ω}` lie in
`matroidPolytope M` and decompose `opt M μ X = ∑ e, ∫_{e ∈ Istar} X e ∂μ`. -/
theorem exists_measurable_optIndep (M : Matroid E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : E → Ω → ℝ} (hX_meas : ∀ e, Measurable (X e))
    (hX_int : ∀ e, Integrable (X e) μ) :
    ∃ Istar : Ω → Finset E,
      (∀ ω, M.Indep (Istar ω : Set E)) ∧
      (∀ ω, ∑ e ∈ Istar ω, X e ω = optVal M (fun e ↦ X e ω)) ∧
      (∀ e : E, MeasurableSet {ω | e ∈ Istar ω}) ∧
      (fun e : E ↦ μ.real {ω | e ∈ Istar ω}) ∈ matroidPolytope M ∧
      opt M μ X = ∑ e : E, ∫ ω, Set.indicator {ω' | e ∈ Istar ω'} (X e) ω ∂μ := by
  classical
  let L : List (Finset E) := (indepFinsets M).toList
  let Istar : Ω → Finset E := fun ω ↦ pickOptFinset M (fun e ↦ X e ω) L
  have hL_indep : ∀ I ∈ L, M.Indep (I : Set E) := fun I hI ↦
    mem_indepFinsets_iff.mp (Finset.mem_toList.mp hI)
  have hspec : ∀ ω, M.Indep (Istar ω : Set E) ∧
      ∑ e ∈ Istar ω, X e ω = optVal M (fun e ↦ X e ω) := by
    intro ω
    obtain ⟨I, hIind, hIeq⟩ := exists_indep_sum_eq_optVal M (fun e ↦ X e ω)
    exact pickOptFinset_spec M (fun e ↦ X e ω) L hL_indep
      ⟨I, Finset.mem_toList.mpr (mem_indepFinsets_iff.mpr hIind), hIeq⟩
  have hmeas_e : ∀ e : E, MeasurableSet {ω | e ∈ Istar ω} := by
    intro e
    have heq : {ω | e ∈ Istar ω} =
        ⋃ I ∈ Finset.univ.filter (fun I : Finset E ↦ e ∈ I), {ω | Istar ω = I} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      exact ⟨fun h ↦ ⟨Istar ω, h, rfl⟩, fun ⟨I, heI, hEq⟩ ↦ hEq ▸ heI⟩
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) fun I _ ↦
      measurableSet_pickOptFinset_eq M hX_meas I L
  have hp_mem : (fun e : E ↦ μ.real {ω | e ∈ Istar ω}) ∈ matroidPolytope M := by
    rw [mem_matroidPolytope_iff]
    refine ⟨fun _ ↦ measureReal_nonneg, fun S ↦ ?_⟩
    have h1ind : ∀ e ∈ S, Integrable (Set.indicator {ω' | e ∈ Istar ω'} (1 : Ω → ℝ)) μ :=
      fun e _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas_e e)
    have hsum_int : ∑ e ∈ S, μ.real {ω | e ∈ Istar ω} =
        ∫ ω, ∑ e ∈ S, Set.indicator {ω' | e ∈ Istar ω'} (1 : Ω → ℝ) ω ∂μ := by
      rw [integral_finsetSum S h1ind]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [integral_indicator_one (hmeas_e e)]
    rw [hsum_int]
    have hpw : ∀ ω, ∑ e ∈ S, Set.indicator {ω' | e ∈ Istar ω'} (1 : Ω → ℝ) ω ≤
        (M.rk (S : Set E) : ℝ) := by
      intro ω
      have hcard_eq : ∑ e ∈ S, Set.indicator {ω' | e ∈ Istar ω'} (1 : Ω → ℝ) ω =
          ((Istar ω ∩ S).card : ℝ) := by
        have hfeq : S ∩ Istar ω = S.filter (fun e ↦ e ∈ Istar ω) := by
          ext e; simp
        rw [Finset.inter_comm, hfeq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases h : e ∈ Istar ω <;> simp [Set.indicator, h]
      rw [hcard_eq]
      have hIS : M.Indep ((Istar ω ∩ S : Finset E) : Set E) :=
        (hspec ω).1.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
      have hle : (Istar ω ∩ S).card ≤ M.rk (S : Set E) := by
        rw [← Set.ncard_coe_finset, ← hIS.rk_eq_ncard]
        exact M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite S.finite_toSet)
          (Finset.coe_subset.mpr Finset.inter_subset_right)
      exact_mod_cast hle
    calc ∫ ω, ∑ e ∈ S, Set.indicator {ω' | e ∈ Istar ω'} (1 : Ω → ℝ) ω ∂μ
        ≤ ∫ _ω, (M.rk (S : Set E) : ℝ) ∂μ :=
          integral_mono (integrable_finsetSum S h1ind) (integrable_const _) hpw
      _ = (M.rk (S : Set E) : ℝ) := by
          rw [integral_const, probReal_univ, one_smul]
  have hopt_eq : opt M μ X = ∑ e : E, ∫ ω, Set.indicator {ω' | e ∈ Istar ω'} (X e) ω ∂μ := by
    rw [opt_eq_integral,
      ← integral_finsetSum Finset.univ fun e _ ↦ (hX_int e).indicator (hmeas_e e)]
    congr 1
    funext ω
    rw [← (hspec ω).2]
    have hsum : ∑ e : E, Set.indicator {ω' | e ∈ Istar ω'} (X e) ω =
        ∑ e : E, if e ∈ Istar ω then X e ω else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h : e ∈ Istar ω <;> simp [Set.indicator, h]
    rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]
  exact ⟨Istar, fun ω ↦ (hspec ω).1, fun ω ↦ (hspec ω).2, hmeas_e, hp_mem, hopt_eq⟩

/-- Realized deterministic threshold vector corresponding to a subset `C ⊆ S` choosing `upper` on
`C` and `lower` on `S \ C`, and `never` outside `S`. -/
def realizedRule [DecidableEq E] (qt : E → QuantileThreshold) (S C : Finset E) (e : E) :
    ThresholdRule :=
  if e ∈ S then (if e ∈ C then (qt e).upper else (qt e).lower) else .never

omit [Fintype E] in
/-- Outside `S`, `realizedRule` is `.never`. -/
lemma realizedRule_of_notMem [DecidableEq E] (qt : E → QuantileThreshold) {S C : Finset E}
    {e : E} (he : e ∉ S) : realizedRule qt S C e = .never := by
  simp [realizedRule, he]

omit [Fintype E] in
/-- For `e ∈ S` and `e ∈ C`, `realizedRule` selects `(qt e).upper`. -/
lemma realizedRule_of_mem_mem [DecidableEq E] (qt : E → QuantileThreshold) {S C : Finset E}
    {e : E} (heS : e ∈ S) (heC : e ∈ C) : realizedRule qt S C e = (qt e).upper := by
  simp [realizedRule, heS, heC]

omit [Fintype E] in
/-- For `e ∈ S` and `e ∉ C`, `realizedRule` selects `(qt e).lower`. -/
lemma realizedRule_of_mem_notMem [DecidableEq E] (qt : E → QuantileThreshold) {S C : Finset E}
    {e : E} (heS : e ∈ S) (heC : e ∉ C) : realizedRule qt S C e = (qt e).lower := by
  simp [realizedRule, heS, heC]

omit [Fintype E] in
/-- Finite multilinearity averaging lemma: averaging `bernoulliSubsetWeight` with independently
chosen per-coordinate probabilities `r⁺ j` (w.p. `γ j`) and `r⁻ j` (w.p. `1 - γ j`) recovers
`bernoulliSubsetWeight` at the expected probabilities `γ j * r⁺ j + (1 - γ j) * r⁻ j`. -/
lemma sum_bernoulliSubsetWeight_mul_bernoulliSubsetWeight [DecidableEq E]
    (γ rPos rNeg : E → ℝ) (T A : Finset E) (hAT : A ⊆ T) :
    ∑ B ∈ T.powerset,
        bernoulliSubsetWeight γ T B *
          bernoulliSubsetWeight (fun j ↦ if j ∈ B then rPos j else rNeg j) T A =
      bernoulliSubsetWeight (fun j ↦ γ j * rPos j + (1 - γ j) * rNeg j) T A := by
  classical
  let u : E → ℝ := fun j ↦ if j ∈ A then rPos j else 1 - rPos j
  let v : E → ℝ := fun j ↦ if j ∈ A then rNeg j else 1 - rNeg j
  have hterm : ∀ B ∈ T.powerset,
      bernoulliSubsetWeight γ T B *
        bernoulliSubsetWeight (fun j ↦ if j ∈ B then rPos j else rNeg j) T A =
      (∏ j ∈ B, (γ j * u j)) * (∏ j ∈ T \ B, ((1 - γ j) * v j)) := by
    intro B hB
    have hBT : B ⊆ T := Finset.mem_powerset.mp hB
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hsecond : (∏ j ∈ A, (if j ∈ B then rPos j else rNeg j)) *
        (∏ j ∈ T \ A, (1 - if j ∈ B then rPos j else rNeg j)) =
        (∏ j ∈ B, u j) * (∏ j ∈ T \ B, v j) := by
      have hLHS : (∏ j ∈ A, (if j ∈ B then rPos j else rNeg j)) *
          (∏ j ∈ T \ A, (1 - if j ∈ B then rPos j else rNeg j)) =
          ∏ j ∈ T, if j ∈ A then (if j ∈ B then rPos j else rNeg j)
            else (1 - if j ∈ B then rPos j else rNeg j) := by
        have hT : T = A ∪ (T \ A) := (Finset.union_sdiff_of_subset hAT).symm
        conv_rhs => rw [hT, Finset.prod_union Finset.disjoint_sdiff]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        · refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      have hRHS : (∏ j ∈ B, u j) * (∏ j ∈ T \ B, v j) =
          ∏ j ∈ T, if j ∈ B then u j else v j := by
        have hT : T = B ∪ (T \ B) := (Finset.union_sdiff_of_subset hBT).symm
        conv_rhs => rw [hT, Finset.prod_union Finset.disjoint_sdiff]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        · refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      rw [hLHS, hRHS]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp [u, v, hjA, hjB]
    calc ((∏ j ∈ B, γ j) * ∏ j ∈ T \ B, (1 - γ j)) *
          ((∏ j ∈ A, if j ∈ B then rPos j else rNeg j) *
            ∏ j ∈ T \ A, (1 - if j ∈ B then rPos j else rNeg j))
        = ((∏ j ∈ B, γ j) * ∏ j ∈ T \ B, (1 - γ j)) * ((∏ j ∈ B, u j) * ∏ j ∈ T \ B, v j) := by
          rw [hsecond]
      _ = (∏ j ∈ B, γ j) * (∏ j ∈ B, u j) *
            ((∏ j ∈ T \ B, (1 - γ j)) * ∏ j ∈ T \ B, v j) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_add]
  have hT : T = A ∪ (T \ A) := (Finset.union_sdiff_of_subset hAT).symm
  conv_lhs => rw [hT, Finset.prod_union Finset.disjoint_sdiff]
  rw [bernoulliSubsetWeight_eq_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ by simp [u, v, hj]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
    simp only [u, v, hjA, ↓reduceIte]
    ring

omit [Fintype E] in
/-- Finite averaging identity: averaging the order-independent lower bound over independent
quantile tie-breaking choices `C ⊆ S` equals the exact Bernoulli lower bound
`∑ e ∈ S, (qt e).expectedVal μ (X e) * (1 - blockingProb M p S e)`. -/
theorem avg_realizedRule_lowerBound_eq [DecidableEq E] (M : Matroid E) {μ : Measure Ω}
    {X : E → Ω → ℝ} (qt : E → QuantileThreshold) (S : Finset E) :
    ∑ C ∈ S.powerset,
        bernoulliSubsetWeight (fun j ↦ (qt j).prob) S C *
          (∑ e ∈ S,
            (∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
              (1 - blockingProb M
                (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) S e)) =
      ∑ e ∈ S,
        (qt e).expectedVal μ (X e) *
          (1 - blockingProb M (fun j ↦ (qt j).acceptProb μ (X j)) S e) := by
  classical
  let γ : E → ℝ := fun j ↦ (qt j).prob
  let rPos : E → ℝ := fun j ↦ μ.real {ω | (qt j).upper.accepts (X j ω)}
  let rNeg : E → ℝ := fun j ↦ μ.real {ω | (qt j).lower.accepts (X j ω)}
  let vPos : E → ℝ := fun j ↦ ∫ ω, Set.indicator {ω' | (qt j).upper.accepts (X j ω')} (X j) ω ∂μ
  let vNeg : E → ℝ := fun j ↦ ∫ ω, Set.indicator {ω' | (qt j).lower.accepts (X j ω')} (X j) ω ∂μ
  rw [Finset.sum_congr rfl fun C _ ↦ Finset.mul_sum .., Finset.sum_comm]
  refine Finset.sum_congr rfl fun e heS ↦ ?_
  let T : Finset E := S.erase e
  -- Partition `S.powerset` into `e ∈ C` (`C = insert e B`) and `e ∉ C` (`C = B`) for `B ⊆ T`.
  have hpart : ∑ C ∈ S.powerset,
        bernoulliSubsetWeight γ S C *
          ((∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
            (1 - blockingProb M
              (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) S e)) =
      (∑ B ∈ T.powerset,
        bernoulliSubsetWeight γ S (insert e B) *
          (vPos e * (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e))) +
      (∑ B ∈ T.powerset,
        bernoulliSubsetWeight γ S B *
          (vNeg e * (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e))) := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun C ↦ e ∈ C)]
    congr 1
    · refine Finset.sum_bij (fun C _ ↦ C.erase e) ?_ ?_ ?_ ?_
      · intro C hC
        exact Finset.mem_powerset.mpr
          (Finset.erase_subset_erase e (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1))
      · intro C₁ hC₁ C₂ hC₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hC₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hC₂).2, heq]
      · intro B hB
        have hBT : B ⊆ T := Finset.mem_powerset.mp hB
        have heB : e ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
        refine ⟨insert e B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset heS (hBT.trans (Finset.erase_subset e S))),
          Finset.mem_insert_self e B⟩, Finset.erase_insert heB⟩
      · intro C hC
        have heC : e ∈ C := (Finset.mem_filter.mp hC).2
        have hCeq : insert e (C.erase e) = C := Finset.insert_erase heC
        rw [hCeq]
        congr 1
        congr 1
        · simp [realizedRule, heS, heC, vPos]
        · congr 1
          refine blockingProb_congr M fun j hjS hjne ↦ ?_
          by_cases hjC : j ∈ C <;> simp [realizedRule, hjS, hjC, hjne, rPos, rNeg]
    · refine Finset.sum_bij (fun C _ ↦ C) ?_ ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCS, heC⟩
        exact Finset.mem_powerset.mpr fun j hj ↦
          Finset.mem_erase.mpr ⟨fun hje ↦ heC (hje ▸ hj), Finset.mem_powerset.mp hCS hj⟩
      · intro _ _ _ _ h; exact h
      · intro B hB
        have hBT : B ⊆ T := Finset.mem_powerset.mp hB
        have heB : e ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
        exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hBT.trans (Finset.erase_subset e S)), heB⟩, rfl⟩
      · intro C hC
        have heC : e ∉ C := (Finset.mem_filter.mp hC).2
        congr 1
        congr 1
        · simp [realizedRule, heS, heC, vNeg]
        · congr 1
          refine blockingProb_congr M fun j hjS _ ↦ ?_
          by_cases hjC : j ∈ C <;> simp [realizedRule, hjS, hjC, rPos, rNeg]
  rw [hpart]
  -- Factor `bernoulliSubsetWeight γ S (insert e B)` and `bernoulliSubsetWeight γ S B`.
  have hw_ins : ∀ B ∈ T.powerset,
      bernoulliSubsetWeight γ S (insert e B) = γ e * bernoulliSubsetWeight γ T B := by
    intro B hB
    have hBT : B ⊆ T := Finset.mem_powerset.mp hB
    have heB : e ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod, Finset.prod_insert heB,
      mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  have hw_not : ∀ B ∈ T.powerset,
      bernoulliSubsetWeight γ S B = (1 - γ e) * bernoulliSubsetWeight γ T B := by
    intro B hB
    have hBT : B ⊆ T := Finset.mem_powerset.mp hB
    have heB : e ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
    have hsdiff : S \ B = insert e (T \ B) := by
      ext x
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro ⟨hxS, hxB⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨⟨hxe, hxS⟩, hxB⟩
      · rintro (rfl | ⟨⟨_, hxS⟩, hxB⟩)
        · exact ⟨heS, heB⟩
        · exact ⟨hxS, hxB⟩
    have he_not_sdiff : e ∉ T \ B := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    rw [bernoulliSubsetWeight_eq_prod, bernoulliSubsetWeight_eq_prod]
    have hprod_eq : ∏ j ∈ S \ B, (1 - γ j) = (1 - γ e) * ∏ j ∈ T \ B, (1 - γ j) := by
      have h1 : ∏ j ∈ S \ B, (1 - γ j) = ∏ j ∈ insert e (T \ B), (1 - γ j) :=
        Finset.prod_congr hsdiff (fun _ _ ↦ rfl)
      rw [h1, Finset.prod_insert he_not_sdiff]
    rw [hprod_eq]
    ring
  have hsum_ins : ∑ B ∈ T.powerset,
        bernoulliSubsetWeight γ S (insert e B) *
          (vPos e * (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e)) =
      (γ e * vPos e) *
        ∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B *
          (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [hw_ins B hB]
    ring
  have hsum_not : ∑ B ∈ T.powerset,
        bernoulliSubsetWeight γ S B *
          (vNeg e * (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e)) =
      ((1 - γ e) * vNeg e) *
        ∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B *
          (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [hw_not B hB]
    ring
  rw [hsum_ins, hsum_not, ← add_mul]
  have havg_block :
      ∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B *
          (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e) =
        1 - blockingProb M (fun j ↦ (qt j).acceptProb μ (X j)) S e := by
    have hsub : ∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B *
          (1 - blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e) =
        (∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B) -
          ∑ B ∈ T.powerset, bernoulliSubsetWeight γ T B *
            blockingProb M (fun j ↦ if j ∈ B then rPos j else rNeg j) S e := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ by ring
    rw [hsub, sum_bernoulliSubsetWeight_eq_one]
    congr 1
    simp only [blockingProb_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    split_ifs with hcl
    · exact sum_bernoulliSubsetWeight_mul_bernoulliSubsetWeight γ rPos rNeg T A
        (Finset.mem_powerset.mp hA)
    · simp
  rw [havg_block]
  rfl

omit [Fintype E] in
/-- Derandomization of quantile tie-breaking: for any family of `QuantileThreshold`s `qt` and any
ground subset `S ⊆ M.E`, there exists a single deterministic non-adaptive threshold vector `τ`
(supported on `S`) such that for EVERY arrival order `order` containing `S`,
`alg M μ X τ order ≥ ∑ e ∈ S, (qt e).expectedVal μ (X e) * (1 - blockingProb M p S e)`. -/
theorem exists_deterministic_thresholdRule_ge_bernoulli [Finite E] (M : Matroid E) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    (qt : E → QuantileThreshold) {S : Finset E} (hSE : (S : Set E) ⊆ M.E) :
    ∃ τ : E → ThresholdRule,
      (∀ e ∉ S, τ e = .never) ∧
      ∀ {order : List E}, order.Nodup → (∀ e ∈ S, e ∈ order) →
        ∑ e ∈ S, (qt e).expectedVal μ (X e) *
            (1 - blockingProb M (fun j ↦ (qt j).acceptProb μ (X j)) S e) ≤
          alg M μ X τ order := by
  classical
  have := Fintype.ofFinite E
  let γ : E → ℝ := fun j ↦ (qt j).prob
  let Φ : Finset E → ℝ := fun C ↦
    ∑ e ∈ S,
      (∫ ω, Set.indicator {ω' | (realizedRule qt S C e).accepts (X e ω')} (X e) ω ∂μ) *
        (1 - blockingProb M
          (fun j ↦ μ.real {ω | (realizedRule qt S C j).accepts (X j ω)}) S e)
  have havg := avg_realizedRule_lowerBound_eq M (μ := μ) (X := X) qt S
  have hw_nonneg : ∀ C ∈ S.powerset, 0 ≤ bernoulliSubsetWeight γ S C := fun C hC ↦
    bernoulliSubsetWeight_nonneg (Finset.mem_powerset.mp hC)
      (fun j _ ↦ (qt j).prob_nonneg) (fun j _ ↦ (qt j).prob_le_one)
  have hne : S.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset S)⟩
  obtain ⟨Cstar, hCstar_mem, hCstar_max⟩ := Finset.exists_max_image S.powerset Φ hne
  have hle_max :
      ∑ e ∈ S, (qt e).expectedVal μ (X e) *
          (1 - blockingProb M (fun j ↦ (qt j).acceptProb μ (X j)) S e) ≤ Φ Cstar := by
    rw [← havg]
    calc ∑ C ∈ S.powerset, bernoulliSubsetWeight γ S C * Φ C
        ≤ ∑ C ∈ S.powerset, bernoulliSubsetWeight γ S C * Φ Cstar :=
          Finset.sum_le_sum fun C hC ↦
            mul_le_mul_of_nonneg_left (hCstar_max C hC) (hw_nonneg C hC)
      _ = (∑ C ∈ S.powerset, bernoulliSubsetWeight γ S C) * Φ Cstar := (Finset.sum_mul ..).symm
      _ = Φ Cstar := by rw [sum_bernoulliSubsetWeight_eq_one, one_mul]
  refine ⟨realizedRule qt S Cstar, fun e heS ↦ by simp [realizedRule, heS], ?_⟩
  intro order hnodup hmem
  have hblock_eq : ∀ e ∈ S,
      blockingProb M
        (fun j ↦ μ.real {ω | (realizedRule qt S Cstar j).accepts (X j ω)}) Finset.univ e =
      blockingProb M
        (fun j ↦ μ.real {ω | (realizedRule qt S Cstar j).accepts (X j ω)}) S e := by
    intro e _
    refine blockingProb_eq_of_zero_outside M (Finset.subset_univ S) fun j _ hjS ↦ ?_
    simp [realizedRule, hjS]
  have halg := alg_ge_sum_expected_unblocked M hX_meas hX_nonneg hX_int hX_indep
    (realizedRule qt S Cstar) hSE hnodup hmem
  have hΦ_eq : Φ Cstar = ∑ e ∈ S,
      (∫ ω, Set.indicator {ω' | (realizedRule qt S Cstar e).accepts (X e ω')} (X e) ω ∂μ) *
        (1 - blockingProb M
          (fun j ↦ μ.real {ω | (realizedRule qt S Cstar j).accepts (X j ω)}) Finset.univ e) := by
    refine Finset.sum_congr rfl fun e heS ↦ ?_
    rw [hblock_eq e heS]
  exact hle_max.trans (hΦ_eq ▸ halg)

/-- Expected value of the greedy algorithm on a Bernoulli instance where each `e ∈ S` independently
takes value `t e` with probability `p e` (and `0` otherwise) under arrival order `order`. -/
noncomputable def bernoulliAlgExpectedVal (M : Matroid E) (p t : E → ℝ) (S : Finset E)
    (order : List E) : ℝ := by
  classical
  exact ∑ A ∈ S.powerset,
    bernoulliSubsetWeight p S A *
      algVal M (fun e ↦ if e ∈ A then .ge 0 else .never) order (fun e ↦ if e ∈ A then t e else 0)

omit [Fintype E] in
/-- Sum formula for `bernoulliAlgExpectedVal`. -/
lemma bernoulliAlgExpectedVal_eq_sum [DecidableEq E] (M : Matroid E) (p t : E → ℝ) (S : Finset E)
    (order : List E) :
    bernoulliAlgExpectedVal M p t S order =
      ∑ A ∈ S.powerset,
        bernoulliSubsetWeight p S A *
          algVal M (fun e ↦ if e ∈ A then .ge 0 else .never) order
            (fun e ↦ if e ∈ A then t e else 0) := by
  unfold bernoulliAlgExpectedVal
  convert rfl

/-- Lemma 1 (`\label{lem:reduction}`, `main.tex:618-653`): Ex-ante relaxation to the matroid
polytope. Given any finite matroid `M` and independent nonnegative integrable random weights `X`,
there exist `p ∈ matroidPolytope M` and `t : E → ℝ` (`0 ≤ t e`) such that:
1. `opt M μ X ≤ ∑ e, p e * t e`;
2. for every scaling factor `α ∈ (0, 1]`, there exists a family `qt : E → QuantileThreshold`
   realizing active probabilities `α * p e` with expected accepted value `≥ α * p e * t e`;
3. for every subset `S ⊆ M.E` and scaling `α ∈ (0, 1]`, there exists a deterministic non-adaptive
   threshold vector `τ` supported on `S` achieving at least
   `∑ e ∈ S, (α * p e) * t e * (1 - blockingProb M (α • p) S e)` for every arrival order;
4. for atomless distributions (`∀ e c, μ {X e = c} = 0`), the threshold vector has the pure
   `WithTop ℝ` form `ThresholdRule.ofWithTop (T e)` (with `T e = ⊤` outside `S`). -/
theorem exAnte_bernoulli_reduction (M : Matroid E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : E → Ω → ℝ} (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ) :
    ∃ (p t : E → ℝ),
      p ∈ matroidPolytope M ∧
      (∀ e, 0 ≤ t e) ∧
      opt M μ X ≤ ∑ e : E, p e * t e ∧
      (∀ (α : ℝ), 0 < α → α ≤ 1 →
        ∃ (qt : E → QuantileThreshold) (T : E → WithTop ℝ),
          (∀ e, (qt e).acceptProb μ (X e) = α * p e) ∧
          (∀ e, α * p e * t e ≤ (qt e).expectedVal μ (X e)) ∧
          (∀ e, (qt e).upper = ThresholdRule.ofWithTop (T e)) ∧
          ((∀ e c, μ {ω | X e ω = c} = 0) →
            ∀ {S : Finset E}, (S : Set E) ⊆ M.E →
              ∃ T_S : E → WithTop ℝ,
                (∀ e ∈ S, T_S e = T e) ∧ (∀ e ∉ S, T_S e = ⊤) ∧
                ∀ {order : List E}, order.Nodup → (∀ e ∈ S, e ∈ order) →
                  ∑ e ∈ S, (α * p e) * t e * (1 - blockingProb M (α • p) S e) ≤
                    alg M μ X (fun e ↦ ThresholdRule.ofWithTop (T_S e)) order) ∧
          (∀ {S : Finset E}, (S : Set E) ⊆ M.E →
            ∃ τ : E → ThresholdRule,
              (∀ e ∉ S, τ e = .never) ∧
              ∀ {order : List E}, order.Nodup → (∀ e ∈ S, e ∈ order) →
                ∑ e ∈ S, (α * p e) * t e * (1 - blockingProb M (α • p) S e) ≤
                  alg M μ X τ order)) := by
  classical
  obtain ⟨Istar, _, _, hIstar_meas, hp_poly, hopt_eq⟩ :=
    exists_measurable_optIndep M hX_meas hX_int
  let p : E → ℝ := fun e ↦ μ.real {ω | e ∈ Istar ω}
  have hp0 : ∀ e, 0 ≤ p e := fun e ↦ mem_matroidPolytope_nonneg hp_poly e
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ mem_matroidPolytope_le_one hp_poly e
  have hq_all : ∀ e : E, ∃ qt : QuantileThreshold,
      qt.acceptProb μ (X e) = p e ∧
      (∀ H : Set Ω, MeasurableSet H → μ.real H = p e →
        ∫ ω, H.indicator (X e) ω ∂μ ≤ qt.expectedVal μ (X e)) := by
    intro e
    obtain ⟨qt, hacc, _, hH, _⟩ :=
      exists_topQuantile_threshold (hX_meas e) (hX_nonneg e) (hX_int e) (hp0 e) (hp1 e)
    exact ⟨qt, hacc, hH⟩
  choose qt₀ hqt₀_acc hqt₀_H using hq_all
  let t : E → ℝ := fun e ↦ if p e = 0 then 0 else (qt₀ e).expectedVal μ (X e) / p e
  have ht0 : ∀ e, 0 ≤ t e := by
    intro e
    unfold t
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg ((qt₀ e).expectedVal_nonneg μ (hX_nonneg e)) (hp0 e)
  have hpt_eq : ∀ e, p e * t e = (qt₀ e).expectedVal μ (X e) := by
    intro e
    unfold t
    split_ifs with h0
    · rw [h0, zero_mul]
      have hle_zero : (qt₀ e).expectedVal μ (X e) ≤ 0 := by
        -- Since `acceptProb = 0`, both upper (when `prob > 0`) and lower (when `prob < 1`) have
        -- measure `0`, so the indicator integrals are `0`.
        have hacc0 : (qt₀ e).acceptProb μ (X e) = 0 := by rw [hqt₀_acc e, h0]
        unfold QuantileThreshold.acceptProb at hacc0
        have hp_u : 0 ≤ (qt₀ e).prob := (qt₀ e).prob_nonneg
        have hp_l : 0 ≤ 1 - (qt₀ e).prob := sub_nonneg.mpr (qt₀ e).prob_le_one
        have hm_u : 0 ≤ μ.real {ω | (qt₀ e).upper.accepts (X e ω)} := measureReal_nonneg
        have hm_l : 0 ≤ μ.real {ω | (qt₀ e).lower.accepts (X e ω)} := measureReal_nonneg
        have hu0 : (qt₀ e).prob * μ.real {ω | (qt₀ e).upper.accepts (X e ω)} = 0 := by nlinarith
        have hl0 : (1 - (qt₀ e).prob) * μ.real {ω | (qt₀ e).lower.accepts (X e ω)} = 0 := by
          nlinarith
        unfold QuantileThreshold.expectedVal
        have hterm_u : (qt₀ e).prob *
            ∫ ω, Set.indicator {ω' | (qt₀ e).upper.accepts (X e ω')} (X e) ω ∂μ = 0 := by
          rcases mul_eq_zero.mp hu0 with hpr | hmr
          · rw [hpr, zero_mul]
          · have hμ0 : μ {ω | (qt₀ e).upper.accepts (X e ω)} = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp hmr |>.resolve_right (measure_ne_top μ _)
            have hae : Set.indicator {ω' | (qt₀ e).upper.accepts (X e ω')} (X e) =ᵐ[μ]
                (fun _ ↦ (0 : ℝ)) := by
              have hnot : ∀ᵐ ω ∂μ, ω ∉ {ω' | (qt₀ e).upper.accepts (X e ω')} := by
                rw [ae_iff]; simpa using hμ0
              filter_upwards [hnot] with ω hω
              simp [Set.indicator, hω]
            rw [integral_congr_ae hae, integral_zero, mul_zero]
        have hterm_l : (1 - (qt₀ e).prob) *
            ∫ ω, Set.indicator {ω' | (qt₀ e).lower.accepts (X e ω')} (X e) ω ∂μ = 0 := by
          rcases mul_eq_zero.mp hl0 with hpr | hmr
          · rw [hpr, zero_mul]
          · have hμ0 : μ {ω | (qt₀ e).lower.accepts (X e ω)} = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp hmr |>.resolve_right (measure_ne_top μ _)
            have hae : Set.indicator {ω' | (qt₀ e).lower.accepts (X e ω')} (X e) =ᵐ[μ]
                (fun _ ↦ (0 : ℝ)) := by
              have hnot : ∀ᵐ ω ∂μ, ω ∉ {ω' | (qt₀ e).lower.accepts (X e ω')} := by
                rw [ae_iff]; simpa using hμ0
              filter_upwards [hnot] with ω hω
              simp [Set.indicator, hω]
            rw [integral_congr_ae hae, integral_zero, mul_zero]
        linarith
      linarith [(qt₀ e).expectedVal_nonneg μ (hX_nonneg e)]
    · exact mul_div_cancel₀ _ h0
  have hopt_le : opt M μ X ≤ ∑ e : E, p e * t e := by
    rw [hopt_eq]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [hpt_eq e]
    exact hqt₀_H e {ω | e ∈ Istar ω} (hIstar_meas e) rfl
  refine ⟨p, t, hp_poly, ht0, hopt_le, ?_⟩
  intro α hα0 hα1
  have hq_scaled : ∀ e : E, ∃ (qt : QuantileThreshold) (T : WithTop ℝ),
      qt.acceptProb μ (X e) = α * p e ∧
      α * p e * t e ≤ qt.expectedVal μ (X e) ∧
      qt.upper = ThresholdRule.ofWithTop T ∧
      ((∀ c : ℝ, μ {ω | X e ω = c} = 0) →
        μ.real {ω | qt.upper.accepts (X e ω)} = α * p e ∧
        ∫ ω, Set.indicator {ω' | qt.upper.accepts (X e ω')} (X e) ω ∂μ =
          qt.expectedVal μ (X e)) := by
    intro e
    have hαp0 : 0 ≤ α * p e := mul_nonneg (le_of_lt hα0) (hp0 e)
    have hαp1 : α * p e ≤ 1 := by nlinarith [hp0 e, hp1 e]
    obtain ⟨qt, hacc, hopt_z, _, T, hT_eq, hatom⟩ :=
      exists_topQuantile_threshold (hX_meas e) (hX_nonneg e) (hX_int e) hαp0 hαp1
    have hval_ge : α * p e * t e ≤ qt.expectedVal μ (X e) := by
      by_cases hpe0 : p e = 0
      · rw [hpe0, mul_zero, zero_mul]
        exact qt.expectedVal_nonneg μ (hX_nonneg e)
      · have hpe_pos : 0 < p e := lt_of_le_of_ne (hp0 e) (Ne.symm hpe0)
        have hαpp : α * p e ≤ p e := by nlinarith [hp0 e]
        have hscale := topQuantile_expectedVal_scale_ge (hX_meas e) (hX_int e) hpe_pos hαp0 hαpp
          (hqt₀_acc e) hopt_z
        rw [← hpt_eq e] at hscale
        have hmul_le : p e * (α * p e * t e) ≤ p e * qt.expectedVal μ (X e) := by linarith
        exact le_of_mul_le_mul_left hmul_le hpe_pos
    exact ⟨qt, T, hacc, hval_ge, hT_eq, hatom⟩
  choose qt T hqt_acc hqt_val hqt_T hqt_atom using hq_scaled
  refine ⟨qt, T, hqt_acc, hqt_val, hqt_T, ?_, ?_⟩
  · -- Atomless / continuous case: pure deterministic `WithTop ℝ` thresholds.
    intro hatom S hSE
    let T_S : E → WithTop ℝ := fun e ↦ if e ∈ S then T e else ⊤
    refine ⟨T_S, fun e heS ↦ by simp [T_S, heS], fun e heS ↦ by simp [T_S, heS],
      fun {order} hnodup hmem ↦ ?_⟩
    let τ : E → ThresholdRule := fun e ↦ ThresholdRule.ofWithTop (T_S e)
    have hτ_in : ∀ e ∈ S, τ e = ThresholdRule.ofWithTop (T e) := fun e heS ↦ by simp [τ, T_S, heS]
    have hτ_out : ∀ e ∉ S, τ e = .never := fun e heS ↦ by
      simp [τ, T_S, heS]
    have halg := alg_ge_sum_expected_unblocked M hX_meas hX_nonneg hX_int hX_indep τ hSE hnodup hmem
    refine le_trans ?_ halg
    refine Finset.sum_le_sum fun e heS ↦ ?_
    have hat := hqt_atom e (hatom e)
    have hacc_eq : (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) =
        fun j ↦ if j ∈ S then α * p j else 0 := by
      funext j
      by_cases hjS : j ∈ S
      · simp only [hjS, ↓reduceIte, hτ_in j hjS, ← hqt_T j]
        exact (hqt_atom j (hatom j)).1
      · simp [hjS, hτ_out j hjS]
    have hblock_eq :
        blockingProb M (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) Finset.univ e =
          blockingProb M (α • p) S e := by
      rw [hacc_eq, blockingProb_eq_of_zero_outside M (Finset.subset_univ S)
        (fun j _ hjS ↦ by simp [hjS])]
      refine blockingProb_congr M fun j hjS _ ↦ ?_
      simp [hjS, Pi.smul_apply, smul_eq_mul]
    rw [hblock_eq]
    have hint_eq : ∫ ω, Set.indicator {ω' | (τ e).accepts (X e ω')} (X e) ω ∂μ =
        (qt e).expectedVal μ (X e) := by
      rw [hτ_in e heS, ← hqt_T e]
      exact hat.2
    rw [hint_eq]
    have h1sub : 0 ≤ 1 - blockingProb M (α • p) S e := by
      refine sub_nonneg.mpr (blockingProb_le_one M (fun j _ _ ↦ ?_) (fun j _ _ ↦ ?_))
      · exact mul_nonneg (le_of_lt hα0) (hp0 j)
      · exact by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp0 j, hp1 j]
    exact mul_le_mul_of_nonneg_right (hqt_val e) h1sub
  · -- General case (discrete, mixed, or continuous): deterministic `ThresholdRule`.
    intro S hSE
    obtain ⟨τ, hτ_supp, hτ_bound⟩ :=
      exists_deterministic_thresholdRule_ge_bernoulli M hX_meas hX_nonneg hX_int hX_indep qt hSE
    refine ⟨τ, hτ_supp, fun {order} hnodup hmem ↦ ?_⟩
    refine le_trans ?_ (hτ_bound hnodup hmem)
    have hacc_fn : (fun j ↦ (qt j).acceptProb μ (X j)) = α • p := by
      funext j
      exact hqt_acc j
    rw [hacc_fn]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1sub : 0 ≤ 1 - blockingProb M (α • p) S e := by
      refine sub_nonneg.mpr (blockingProb_le_one M (fun j _ _ ↦ ?_) (fun j _ _ ↦ ?_))
      · exact mul_nonneg (le_of_lt hα0) (hp0 j)
      · exact by simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hp0 j, hp1 j]
    exact mul_le_mul_of_nonneg_right (hqt_val e) h1sub

end ExAnteReduction

end Papers.arxiv_2011_09406
