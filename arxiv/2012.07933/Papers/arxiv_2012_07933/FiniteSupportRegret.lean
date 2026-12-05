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
public import Papers.arxiv_2012_07933.FiniteSupportBellman
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Regularity

import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2012_07933.Sensitivity
import Papers.arxiv_2012_07933.Thresholds
import TauCeti.Probability.Cdf

/-!
# Regret Bound for `ATP₁` in the Finite-Support Reward Setting

This module proves the `O(m^2 log T)` sub-problem regret bound (Lemma 7,
equation (19)) and the `O(n m^2 log T)` overall regret bound for the adaptive threshold policy
`ATP₁` (Theorem 1, equation (20)) from Section 3.3 and Appendix F of Jiang and Zhang
(`arXiv:2012.07933v2`).

## Main declarations

* `atp1_sub_regret_le`: sub-problem regret bound
  `subLPVal M i cStartRow T - atp1SubVal M T i cStartRow ≤ O(m^2 (log T + 1)) + r_{\max}^i K_i`.
* `regret_atp1Policy_le_of_capSplit`: regret bound (20) for any optimal capacity split
  attaining `lpUBVal M c T`.
* `regret_atp1Policy_le`: existence of an optimal capacity split `cStar` achieving the
  `O(n m^2 (log T + 1)) + ∑ i, r_{\max}^i K_i(c)` regret bound (20) with
  `T`-independent additive constant.
* `regret_atp1Policy_le_nm2`: explicit `n * m^2 * (log T + 1)` form of (20).

## Source correspondence

* Section 3.3 and Appendix F, Lemma 7 (equation (19)): `atp1_sub_regret_le`.
* Section 3.3, Theorem 1 (equation (20)): `regret_atp1Policy_le_of_capSplit`,
  `regret_atp1Policy_le`, `regret_atp1Policy_le_nm2`.

## Formalization Notes

See `Papers/arxiv-2012.07933/Errata.lean` regarding the boundary condition `0 < F_i(\bar{\omega})`
required for finiteness of `K_i` in equation (18).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_07933

/-! ### Backward Bellman regret induction step -/

private lemma integrableOn_id_Ioc_interval {μ : Measure ℝ} [IsFiniteMeasure μ] (a b : ℝ) :
    IntegrableOn id (Set.Ioc a b) μ :=
  continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma atp1_sub_bellman_lower {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (htop : ∀ k : Fin m, subLPThreshold M i (rem + 1) cRow (k.1 + 1) < ⊤)
    {B : ℝ} (hB_same : subLPVal M i cRow rem - atp1SubVal M rem i cRow ≤ B)
    (hB_next : ∀ (k : Fin m) (u : ℝ),
      0 < u → u ≤ cRow (subLPOrder M i k) / M.b i (subLPOrder M i k) →
      subLPVal M i (subNextRow M i cRow k u) rem -
        atp1SubVal M rem i (subNextRow M i cRow k u) ≤ B) :
    let hCut := subCut M i (rem + 1) cRow
    let H := runningMax hCut
    let cNext := subNextRow M i cRow
    subLPVal M i cRow rem - B + M.p i * ∑ k : Fin m,
        (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
          ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
      M.p i * ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
        (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) ≤
      atp1SubVal M (rem + 1) i cRow := by
  intro hCut H cNext
  have hprob := M.sizeLaw_prob i
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  let cSc : Fin m → ℝ := fun k ↦ cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i (rem + 1) cRow d).toReal
  have hcSc_nn : ∀ k, 0 ≤ cSc k := fun k ↦ div_nonneg (hc _) (M.b_pos i _).le
  have hhCut_le_cSc : ∀ k : Fin m, hCut k ≤ cSc k := fun k ↦ by
    dsimp [hCut]; rw [subCut_def]; exact min_le_left _ _
  have hcand_iff : ∀ {u : ℝ} (_hu : 0 < u) (k : Fin m),
      subStepCandPred M i (rem + 1) cRow u k ↔ u ≤ hCut k := fun _hu k ↦ by
    rw [subStepCandPred_iff]
    dsimp only [hCut]
    rw [subCut_def, le_min_iff, le_min_iff]
    have hcSc_nn' : 0 ≤ cRow (subLPOrder M i k) / M.b i (subLPOrder M i k) := hcSc_nn k
    simp only [hc, true_and, ENNReal.ofReal_le_ofReal_iff hcSc_nn',
      ENNReal.ofReal_le_iff_le_toReal (htop k).ne]
  have hstep_some : ∀ (k : Fin m) {u : ℝ}, H k.1 < u → u ≤ H (k.1 + 1) →
      (atp1SubStep M i (rem + 1) cRow u).1 = some (subLPOrder M i k) ∧
        (atp1SubStep M i (rem + 1) cRow u).2 = cNext k u := fun k u hlo hhi ↦ by
    have hu : 0 < u := (runningMax_nonneg hCut k.1).trans_lt hlo
    have hlt_prev : ∀ s : Fin m, s < k → hCut s < u := fun s hs ↦
      (runningMax_lt_iff hCut k.isLt.le hu).mp hlo s hs
    have hle_k : u ≤ hCut k := by
      have hH : H (k.1 + 1) = max (H k.1) (hCut k) := by
        dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
      rcases max_choice (H k.1) (hCut k) with heq | heq
      · exact absurd (hhi.trans_eq (hH.trans heq)) hlo.not_ge
      · exact hhi.trans_eq (hH.trans heq)
    have hopt : (atp1SubStep M i (rem + 1) cRow u).1 = some (subLPOrder M i k) := by
      rw [atp1SubStep_fst_eq_some_iff, Equiv.symm_apply_apply]
      exact ⟨hu.le, (hcand_iff hu k).mpr hle_k,
        fun s hs ↦ mt (hcand_iff hu s).mp (hlt_prev s hs).not_ge⟩
    refine ⟨hopt, ?_⟩
    ext j; rw [atp1SubStep_snd_apply, hopt]; dsimp only [cNext]; rw [subNextRow_def]
    by_cases hj : subLPOrder M i k = j
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hstep_none : ∀ {u : ℝ}, H m < u → (atp1SubStep M i (rem + 1) cRow u).1 = none ∧
      (atp1SubStep M i (rem + 1) cRow u).2 = cRow := fun {u} hu_gt ↦ by
    have hu : 0 < u := (runningMax_nonneg hCut m).trans_lt hu_gt
    have hopt : (atp1SubStep M i (rem + 1) cRow u).1 = none := by
      rw [atp1SubStep_fst_eq_none_iff]; right
      intro k
      exact mt (hcand_iff hu k).mp ((runningMax_lt_iff hCut le_rfl hu).mp hu_gt k k.isLt).not_ge
    refine ⟨hopt, ?_⟩; ext j; rw [atp1SubStep_snd_apply, hopt]; simp
  let G : ℝ → ℝ := fun u ↦ (match (atp1SubStep M i (rem + 1) cRow u).1 with
    | none => 0 | some j => M.r i j) + atp1SubVal M rem i (atp1SubStep M i (rem + 1) cRow u).2
  have hG_int : Integrable G (M.sizeLaw i) := by
    have hmeas : Measurable G :=
      ((measurable_stepReward M i (rem + 1)).comp (measurable_const.prodMk measurable_id)).add
        ((measurable_atp1SubVal M rem i).comp
          ((measurable_atp1SubStep_snd M i (rem + 1)).comp (measurable_const.prodMk measurable_id)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (subMaxReward M i + (rem : ℝ) * subMaxReward M i) (ae_of_all _ fun u ↦ ?_)
    have hr0 : 0 ≤ match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j := by
      cases (atp1SubStep M i (rem + 1) cRow u).1 <;> [exact le_rfl; exact M.r_nonneg i _]
    have hr1 : (match (atp1SubStep M i (rem + 1) cRow u).1 with
        | none => 0 | some j => M.r i j) ≤ subMaxReward M i := by
      cases (atp1SubStep M i (rem + 1) cRow u).1 <;>
        [exact subMaxReward_nonneg M i; exact reward_le_subMaxReward M i _]
    have hv := atp1SubVal_bounds M rem i (atp1SubStep M i (rem + 1) cRow u).2
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr0 hv.1)]; exact add_le_add hr1 hv.2
  have hsplit_int := integral_split_runningMax (m := m) H (runningMax_zero hCut)
    (fun _ _ h ↦ runningMax_mono hCut h) (M.sizeLaw_pos i) hG_int
  have hIoi_eq : ∫ u in Set.Ioi (H m), G u ∂(M.sizeLaw i) =
      (1 - ProbabilityTheory.cdf (M.sizeLaw i) (H m)) * atp1SubVal M rem i cRow := by
    have hcongr : ∫ u in Set.Ioi (H m), G u ∂(M.sizeLaw i) =
        ∫ _u in Set.Ioi (H m), atp1SubVal M rem i cRow ∂(M.sizeLaw i) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hn := hstep_none hu; dsimp [G]; rw [hn.1, hn.2, zero_add]
    rw [hcongr, setIntegral_const, smul_eq_mul, measureReal_Ioi_cdf]
  have hIoc_eq : ∀ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), G u ∂(M.sizeLaw i) =
      sortedReward M i k.1 * (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) +
        ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), atp1SubVal M rem i (cNext k u) ∂(M.sizeLaw i) := by
    intro k
    have hV_int : IntegrableOn (fun u ↦ atp1SubVal M rem i (cNext k u))
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) := by
      have hm_next : Measurable (cNext k) := by
        rw [show cNext k = fun u ↦ Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u) from
          funext (subNextRow_def M i cRow k)]
        rw [measurable_pi_iff]
        intro j
        by_cases hj : j = subLPOrder M i k
        · subst hj
          simp only [Function.update_self]
          exact measurable_const.sub (measurable_const.mul measurable_id)
        · simp only [Function.update_of_ne hj]
          exact measurable_const
      refine Integrable.of_bound ((measurable_atp1SubVal M rem i).comp hm_next).aestronglyMeasurable
        ((rem : ℝ) * subMaxReward M i) (ae_of_all _ fun u ↦ ?_)
      have hv := atp1SubVal_bounds M rem i (cNext k u)
      rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2
    have hcongr : ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), G u ∂(M.sizeLaw i) =
        ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
          (sortedReward M i k.1 + atp1SubVal M rem i (cNext k u)) ∂(M.sizeLaw i) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hs := hstep_some k hu.1 hu.2
      dsimp [G]
      rw [hs.1, hs.2, sortedReward_lt M i k.isLt, Fin.eta]
    rw [hcongr, integral_add (integrableOn_const (measure_ne_top _ _)) hV_int,
      setIntegral_const, smul_eq_mul,
      Measure.measureReal_Ioc_eq_cdf_sub (M.sizeLaw i) (runningMax_mono hCut (Nat.le_succ k.1)),
      mul_comm]
  have hcdf_H0 : ProbabilityTheory.cdf (M.sizeLaw i) (H 0) = 0 := by
    rw [show H 0 = 0 from runningMax_zero hCut, ProbabilityTheory.cdf_eq_real,
      measureReal_def, M.sizeLaw_pos i, ENNReal.toReal_zero]
  have hcNext_nn : ∀ (k : Fin m) {u : ℝ}, u ∈ Set.Ioc (H k.1) (H (k.1 + 1)) →
      ∀ j, 0 ≤ cNext k u j := fun k u hu j ↦ by
    have hle_k : u ≤ cSc k := by
      have hH' : H (k.1 + 1) = max (H k.1) (hCut k) := by
        dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
      rcases max_choice (H k.1) (hCut k) with heq | heq
      · exact absurd (hu.1.trans_le (hu.2.trans_eq (hH'.trans heq))) (lt_irrefl _)
      · exact hu.2.trans ((hH'.trans heq).symm ▸ hhCut_le_cSc k)
    dsimp [cNext]; rw [subNextRow_def, Function.update_apply]; split_ifs with hj
    · have hmul_le : M.b i (subLPOrder M i k) * u ≤ cRow (subLPOrder M i k) := by
        rw [mul_comm]; exact (le_div_iff₀ (M.b_pos i _)).mp hle_k
      linarith
    · exact hc j
  have hLP_int : ∀ k : Fin m, IntegrableOn (fun u ↦ subLPVal M i (cNext k u) rem)
      (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) := fun k ↦ by
    by_cases hlt : H k.1 < H (k.1 + 1)
    · have hcont_c : Continuous (cNext k) := by
        rw [show cNext k = fun u ↦ Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u) from
          funext (subNextRow_def M i cRow k)]
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = subLPOrder M i k
        · subst hj
          simp only [Function.update_self]
          exact continuous_const.sub (continuous_const.mul continuous_id)
        · simp only [Function.update_of_ne hj]
          exact continuous_const
      have hmap : Set.MapsTo (cNext k) (Set.Ioc (H k.1) (H (k.1 + 1)))
          {c | ∀ j, 0 ≤ c j} := fun u hu ↦ hcNext_nn k hu
      have haesm : AEStronglyMeasurable (fun u ↦ subLPVal M i (cNext k u) rem)
          ((M.sizeLaw i).restrict (Set.Ioc (H k.1) (H (k.1 + 1)))) :=
        ((continuousOn_subLPVal M i rem).comp hcont_c.continuousOn hmap).aestronglyMeasurable
          measurableSet_Ioc
      refine Integrable.of_bound haesm ((rem : ℝ) * subMaxReward M i)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
      have hc_nn := hcNext_nn k hu
      have h0 : 0 ≤ subLPVal M i (cNext k u) rem := by
        rw [subLPVal_eq_closedForm M i rem hc_nn]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (sortedReward_sub_succ_nonneg M i j.1) (cdfExt_nonneg _ _))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact subLPVal_le_mul_subMaxReward M i hc_nn rem
    · have heq : H k.1 = H (k.1 + 1) :=
        le_antisymm (runningMax_mono hCut (Nat.le_succ k.1)) (not_lt.mp hlt)
      rw [heq, Set.Ioc_self]; exact integrableOn_empty
  have hV_lb : ∀ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
        atp1SubVal M rem i (cNext k u) ∂(M.sizeLaw i) ≥
      (∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), subLPVal M i (cNext k u) rem ∂(M.sizeLaw i)) -
        B * (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) := fun k ↦ by
    have hV_int : IntegrableOn (fun u ↦ atp1SubVal M rem i (cNext k u))
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) := by
      have hm_next : Measurable (cNext k) := by
        rw [show cNext k = fun u ↦ Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u) from
          funext (subNextRow_def M i cRow k)]
        rw [measurable_pi_iff]
        intro j
        by_cases hj : j = subLPOrder M i k
        · subst hj
          simp only [Function.update_self]
          exact measurable_const.sub (measurable_const.mul measurable_id)
        · simp only [Function.update_of_ne hj]
          exact measurable_const
      refine Integrable.of_bound ((measurable_atp1SubVal M rem i).comp hm_next).aestronglyMeasurable
        ((rem : ℝ) * subMaxReward M i) (ae_of_all _ fun u ↦ ?_)
      have hv := atp1SubVal_bounds M rem i (cNext k u)
      rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2
    have hsub_int : IntegrableOn (fun u ↦ subLPVal M i (cNext k u) rem - B)
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) :=
      (hLP_int k).sub (integrableOn_const (measure_ne_top _ _))
    have hmono := setIntegral_mono_on hsub_int hV_int measurableSet_Ioc fun u hu ↦ by
      have hpos_u : 0 < u := (runningMax_nonneg hCut k.1).trans_lt hu.1
      have hle_k : u ≤ cSc k := by
        have hH' : H (k.1 + 1) = max (H k.1) (hCut k) := by
          dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
        rcases max_choice (H k.1) (hCut k) with heq | heq
        · exact absurd (hu.1.trans_le (hu.2.trans_eq (hH'.trans heq))) (lt_irrefl _)
        · exact hu.2.trans ((hH'.trans heq).symm ▸ hhCut_le_cSc k)
      linarith [hB_next k u hpos_u hle_k]
    rw [integral_sub (hLP_int k) (integrableOn_const (measure_ne_top _ _)),
      setIntegral_const, smul_eq_mul,
      Measure.measureReal_Ioc_eq_cdf_sub (M.sizeLaw i) (runningMax_mono hCut (Nat.le_succ k.1))]
      at hmono
    linarith
  have hdiff_int : ∀ k : Fin m,
      ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), subLPVal M i (cNext k u) rem ∂(M.sizeLaw i) =
        subLPVal M i cRow rem * (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) -
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
            (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) := fun k ↦ by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ subLPVal M i cRow rem)
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) :=
      integrableOn_const (measure_ne_top _ _)
    have hsub := integral_sub hc_int (hLP_int k)
    rw [setIntegral_const, smul_eq_mul,
      Measure.measureReal_Ioc_eq_cdf_sub (M.sizeLaw i) (runningMax_mono hCut (Nat.le_succ k.1)),
      mul_comm] at hsub
    linarith
  have htele : ∑ k : Fin m, (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
      ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) =
      ProbabilityTheory.cdf (M.sizeLaw i) (H m) := by
    have hg : ∀ d : ℕ, ∑ k : Fin d, (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
        ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) =
        ProbabilityTheory.cdf (M.sizeLaw i) (H d) - ProbabilityTheory.cdf (M.sizeLaw i) (H 0) :=
      fun d ↦ by induction d with
      | zero => simp
      | succ d ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring
    rw [hg m, hcdf_H0, sub_zero]
  have hrsum := abelSumDiff (sortedReward M i) (fun d ↦ ProbabilityTheory.cdf (M.sizeLaw i) (H d))
    (sortedReward_m M i) hcdf_H0
  have hsum_V := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    add_le_add (le_refl (sortedReward M i k.1 *
      (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
        ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)))) (hV_lb k)
  simp_rw [hdiff_int] at hsum_V
  have hsum_eq : ∑ k : Fin m, (sortedReward M i k.1 *
        (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) +
        (subLPVal M i cRow rem * (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)) -
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
            (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) -
          B * (ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H k.1)))) =
      (∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
          ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1))) +
        (subLPVal M i cRow rem - B) * ProbabilityTheory.cdf (M.sizeLaw i) (H m) -
        ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
          (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htele]
    rw [hrsum]; ring
  rw [atp1SubVal_succ]
  change _ ≤ (1 - M.p i) * atp1SubVal M rem i cRow + M.p i * ∫ u, G u ∂(M.sizeLaw i)
  rw [hsplit_int, hIoi_eq]
  simp_rw [hIoc_eq]
  have h1p : 0 ≤ 1 - M.p i := sub_nonneg.mpr (p_le_one M i)
  have h1F : 0 ≤ 1 - ProbabilityTheory.cdf (M.sizeLaw i) (H m) :=
    sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith : subLPVal M i cRow rem - B ≤ atp1SubVal M rem i cRow) h1p
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith : subLPVal M i cRow rem - B ≤ atp1SubVal M rem i cRow) h1F) hp_pos.le
  have h3 := mul_le_mul_of_nonneg_left hsum_V hp_pos.le
  rw [hsum_eq] at h3; linarith

private lemma atp1_sub_termI_le {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {rem : ℕ} {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hμ_ω : ∀ s : Fin m, subLPThreshold M i (rem + 1) cRow (s.1 + 1) ≤ ENNReal.ofReal ωbar) :
    M.p i * ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
        (ProbabilityTheory.cdf (M.sizeLaw i) (subLPThreshold M i (rem + 1) cRow (k.1 + 1)).toReal -
          ProbabilityTheory.cdf (M.sizeLaw i) (runningMax (subCut M i (rem + 1) cRow) (k.1 + 1))) ≤
      typicalM lam gam1 gam2 * (∑ k : Fin m, sortedReward M i k.1) / ((rem + 1 : ℕ) : ℝ) := by
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem1_pos : (0 : ℝ) < ((rem + 1 : ℕ) : ℝ) := by positivity
  have hpt := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (cdf_mu_sub_cdf_runningMax_le M hp hTyp
      (Nat.succ_ne_zero rem) hc hμ_ω k) (sortedReward_sub_succ_nonneg M i k.1)
  refine (mul_le_mul_of_nonneg_left hpt hp_pos.le).trans_eq ?_
  have hk := abelSumKAddOne m (sortedReward M i)
  rw [sortedReward_m, mul_zero, sub_zero] at hk
  calc M.p i * ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
        (typicalM lam gam1 gam2 * ((k.1 : ℝ) + 1) / (((rem + 1 : ℕ) : ℝ) * M.p i))
      = (typicalM lam gam1 gam2 / ((rem + 1 : ℕ) : ℝ)) *
          ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) * ((k.1 : ℝ) + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hp_pos.ne', hrem1_pos.ne']
    _ = typicalM lam gam1 gam2 * (∑ k : Fin m, sortedReward M i k.1) / ((rem + 1 : ℕ) : ℝ) := by
        rw [hk]; ring

private lemma atp1_sub_termII_le {m n : ℕ} (M : FiniteRewardModel m n) {i : Fin n}
    (hp : M.p i ≠ 0) {rem : ℕ} (hrem : 1 ≤ rem) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hμ_top : ∀ s : Fin m, subLPThreshold M i (rem + 1) cRow (s.1 + 1) < ⊤)
    (hμ'_top : ∀ s : Fin m, subLPThreshold M i rem cRow (s.1 + 1) < ⊤) :
    let cSc : Fin m → ℝ := fun s ↦ cRow (subLPOrder M i s) / M.b i (subLPOrder M i s)
    let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i (rem + 1) cRow d).toReal
    let μ' : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
    let invTerm : Fin m → ℝ := fun s ↦
      (∑ t : Fin m, if t ≤ s then cSc t else 0) / (((rem + 1 : ℕ) : ℝ) * μ' (s.1 + 1))
    (rem : ℝ) * M.p i * ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
        (ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1))) ≤
      - ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s := by
  intro cSc μ μ' invTerm
  have hprob := M.sizeLaw_prob i
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem_ne : rem ≠ 0 := Nat.ne_of_gt hrem
  have hrem_pos : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr hrem
  have hrem1_pos : (0 : ℝ) < ((rem + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : 0 < (rem : ℝ) * M.p i := mul_pos hrem_pos hp_pos
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [show -((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s) =
      (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * (-invTerm s) from by ring,
    show (rem : ℝ) * M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
        (ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1)))) =
      (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
        ((rem : ℝ) * M.p i * (ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1)))) from by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sortedReward_sub_succ_nonneg M i s.1)
  have hμ_le : μ (s.1 + 1) ≤ μ' (s.1 + 1) :=
    ENNReal.toReal_mono (hμ'_top s).ne (subLPThreshold_anti_rem M i hc (Nat.le_succ rem) _)
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ μ' (s.1 + 1)) with h0 | hpos
  · have hμ'0 : μ' (s.1 + 1) = 0 := h0.symm
    have h0' : μ (s.1 + 1) = 0 := le_antisymm (hμ_le.trans_eq hμ'0) ENNReal.toReal_nonneg
    simp [invTerm, hμ'0, h0']
  · have hint_sub : intSize (M.sizeLaw i) (μ' (s.1 + 1)) - intSize (M.sizeLaw i) (μ (s.1 + 1)) ≤
        μ' (s.1 + 1) * (ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1)) -
          ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1))) := by
      rw [← setIntegral_Ioc_id_eq_intSize_sub (M.sizeLaw i) ENNReal.toReal_nonneg hμ_le,
        ← Measure.measureReal_Ioc_eq_cdf_sub (M.sizeLaw i) hμ_le]
      exact (setIntegral_mono_on (integrableOn_id_Ioc_interval _ _)
        (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioc fun _ hu ↦ hu.2).trans_eq
        (by dsimp only [μ']; rw [setIntegral_const, smul_eq_mul, mul_comm])
    have hcap_diff : intSize (M.sizeLaw i) (μ' (s.1 + 1)) - intSize (M.sizeLaw i) (μ (s.1 + 1)) =
        (∑ t : Fin m, if t ≤ s then cSc t else 0) /
          ((rem : ℝ) * ((rem + 1 : ℕ) : ℝ) * M.p i) := by
      rw [intSize_subLPThreshold_eq M hp hrem_ne hc (hμ'_top s),
        intSize_subLPThreshold_eq M hp (Nat.succ_ne_zero rem) hc (hμ_top s),
        subLPCapTarget_def, subLPCapTarget_def]
      have hsum_eq : ∑ t : Fin m, (if t.1 < s.1 + 1 then cSc t else 0) =
          ∑ t : Fin m, (if t ≤ s then cSc t else 0) :=
        Finset.sum_congr rfl fun t _ ↦ by simp only [Fin.le_def, Nat.lt_succ_iff]
      change (∑ t : Fin m, if t.1 < s.1 + 1 then cSc t else 0) / ((rem : ℝ) * M.p i) -
          (∑ t : Fin m, if t.1 < s.1 + 1 then cSc t else 0) / (((rem + 1 : ℕ) : ℝ) * M.p i) = _
      rw [hsum_eq]; push_cast; field_simp [hrem_pos.ne', hrem1_pos.ne', hp_pos.ne']; ring
    rw [hcap_diff] at hint_sub
    have hdiv := div_le_div_of_nonneg_right hint_sub hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hden_pos.le
    have hrhs : (rem : ℝ) * M.p i * ((∑ t : Fin m, if t ≤ s then cSc t else 0) /
        ((rem : ℝ) * ((rem + 1 : ℕ) : ℝ) * M.p i) / μ' (s.1 + 1)) = invTerm s := by
      dsimp [invTerm]; field_simp [hrem_pos.ne', hrem1_pos.ne', hp_pos.ne', hpos.ne']
    linarith

private lemma atp1_sub_termIII_per_k {m n : ℕ} (M : FiniteRewardModel m n)
    {i : Fin n} (hp : M.p i ≠ 0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {rem : ℕ} (hrem : 1 ≤ rem) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hω_bd : ∀ k : Fin m, subLPThreshold M i rem cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar)
    (hμ_top_all : ∀ d : ℕ, subLPThreshold M i (rem + 1) cRow d < ⊤)
    (k : Fin m) :
    let cSc : Fin m → ℝ := fun s ↦ cRow (subLPOrder M i s) / M.b i (subLPOrder M i s)
    let μ' : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
    let hCut := subCut M i (rem + 1) cRow
    let H := runningMax hCut
    let cNext := subNextRow M i cRow
    ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
        (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) ≤
      ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 / cSc k +
        ∑ s ∈ Finset.Ici k, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) := by
  intro cSc μ' hCut H cNext
  have hprob := M.sizeLaw_prob i
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem_pos : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr hrem
  have hrem_ne : rem ≠ 0 := Nat.ne_of_gt hrem
  have hden_pos : 0 < (rem : ℝ) * M.p i := mul_pos hrem_pos hp_pos
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i (rem + 1) cRow d).toReal
  have hcSc_nn : ∀ s, 0 ≤ cSc s := fun s ↦ div_nonneg (hc _) (M.b_pos i _).le
  have hμ'_top : ∀ s : Fin m, subLPThreshold M i rem cRow (s.1 + 1) < ⊤ := fun s ↦
    (hω_bd s).trans_lt ENNReal.ofReal_lt_top
  have hμ_mono : Monotone μ := fun a b hab ↦
    ENNReal.toReal_mono (hμ_top_all b).ne (subLPThreshold_mono_k M i _ hc hab)
  have hH_le_μ : ∀ d ≤ m, H d ≤ μ d :=
    runningMax_le_of_mono hCut ENNReal.toReal_nonneg hμ_mono fun s ↦ by
      dsimp [hCut]; rw [subCut_def]; exact min_le_right _ _
  have htyp_m1 : 0 ≤ typicalM lam gam1 gam2 - 1 := sub_nonneg.mpr
    (one_lt_typicalM hTyp.lam_pos hTyp.lam_lt_one hTyp.one_lt_gam1).le
  by_cases hlt : H k.1 < H (k.1 + 1)
  · have hH_eq : H (k.1 + 1) = hCut k := by
      have hH' : H (k.1 + 1) = max (H k.1) (hCut k) := by
        dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
      rcases max_choice (H k.1) (hCut k) with h | h
      · exact absurd (hlt.trans_eq (hH'.trans h)) (lt_irrefl _)
      · exact hH'.trans h
    have hhCut_le_cSc : hCut k ≤ cSc k := by dsimp [hCut]; rw [subCut_def]; exact min_le_left _ _
    have hcSc_k_pos : 0 < cSc k :=
      (runningMax_nonneg hCut k.1).trans_lt (hlt.trans_le (hH_eq.symm ▸ hhCut_le_cSc))
    have hc_next : ∀ u ∈ Set.Ioc (H k.1) (H (k.1 + 1)), ∀ j, 0 ≤ cNext k u j := by
      intro u hu j; have hle_k : u ≤ cSc k := hu.2.trans (hH_eq.symm ▸ hhCut_le_cSc)
      dsimp [cNext]; rw [subNextRow_def, Function.update_apply]; split_ifs with hj
      · have hmul_le : M.b i (subLPOrder M i k) * u ≤ cRow (subLPOrder M i k) := by
          rw [mul_comm]; exact (le_div_iff₀ (M.b_pos i _)).mp hle_k
        linarith
      · exact hc j
    have hLP_int : IntegrableOn (fun u ↦ subLPVal M i (cNext k u) rem)
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) := by
      have hcont : Continuous (cNext k) := by
        rw [show cNext k = fun u ↦ Function.update cRow (subLPOrder M i k)
            (cRow (subLPOrder M i k) - M.b i (subLPOrder M i k) * u) from
          funext (subNextRow_def M i cRow k)]
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = subLPOrder M i k
        · subst hj
          simp only [Function.update_self]
          exact continuous_const.sub (continuous_const.mul continuous_id)
        · simp only [Function.update_of_ne hj]
          exact continuous_const
      refine Integrable.of_bound (((continuousOn_subLPVal M i rem).comp hcont.continuousOn
            fun u hu ↦ hc_next u hu).aestronglyMeasurable measurableSet_Ioc)
          ((rem : ℝ) * subMaxReward M i)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_))
      have hc_nn := hc_next u hu
      have h0 : 0 ≤ subLPVal M i (cNext k u) rem := by
        rw [subLPVal_eq_closedForm M i rem hc_nn]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (sortedReward_sub_succ_nonneg M i j.1) (cdfExt_nonneg _ _))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact subLPVal_le_mul_subMaxReward M i hc_nn rem
    have hlin_int : IntegrableOn (fun u ↦ ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 /
        cSc k + ∑ s ∈ Finset.Ici k,
          (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) * u)
        (Set.Ioc (H k.1) (H (k.1 + 1))) (M.sizeLaw i) :=
      (integrableOn_id_Ioc_interval _ _).const_mul _
    have hpt_u : ∀ u ∈ Set.Ioc (H k.1) (H (k.1 + 1)),
        subLPVal M i cRow rem - subLPVal M i (cNext k u) rem ≤
          ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 / cSc k +
            ∑ s ∈ Finset.Ici k, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) /
              μ' (s.1 + 1)) * u := by
      intro u hu
      have hu_pos : 0 < u := (runningMax_nonneg hCut k.1).trans_lt hu.1
      have hu_le_cSc : u ≤ cSc k := hu.2.trans (hH_eq.symm ▸ hhCut_le_cSc)
      have hcdf_sub : ∀ s : Fin m, (rem : ℝ) * M.p i *
          (cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (s.1 + 1)) -
            cdfExt (M.sizeLaw i) (subLPThreshold M i rem (cNext k u) (s.1 + 1))) ≤
          if k ≤ s then ((typicalM lam gam1 gam2 - 1) / cSc k + 1 / μ' (s.1 + 1)) * u else 0 := by
        intro s; by_cases hks : k ≤ s
        · simp only [eq_true hks, ↓reduceIte]
          have hμ_s : u ≤ μ' (s.1 + 1) := by
            calc u ≤ H (k.1 + 1) := hu.2
              _ ≤ μ (k.1 + 1) := hH_le_μ (k.1 + 1) k.isLt
              _ ≤ μ' (k.1 + 1) := ENNReal.toReal_mono (hμ'_top k).ne
                  (subLPThreshold_anti_rem M i hc (Nat.le_succ rem) _)
              _ ≤ μ' (s.1 + 1) := ENNReal.toReal_mono (hμ'_top s).ne
                  (subLPThreshold_mono_k M i rem hc (Nat.succ_le_succ hks))
          have hμ_s_pos : 0 < μ' (s.1 + 1) := hu_pos.trans_le hμ_s
          let scale : ℝ := 1 / ((rem : ℝ) * M.p i)
          let s_rem : ℝ := ∑ t : Fin m, if t.1 < s.1 + 1 ∧ t ≠ k then cSc t else 0
          have hs_rem_nn : 0 ≤ s_rem := Finset.sum_nonneg fun t _ ↦ by
            split_ifs; exacts [hcSc_nn t, le_rfl]
          have hcap1 : subLPCapTarget M i rem cRow (s.1 + 1) = scale * (s_rem + cSc k) := by
            rw [subLPCapTarget_def]; dsimp [scale, s_rem]
            have hk_mem : k.1 < s.1 + 1 := Nat.lt_succ_of_le hks
            have hsplit_k : ∑ t : Fin m, (if t.1 < s.1 + 1 then cSc t else 0) =
                (∑ t : Fin m, if t.1 < s.1 + 1 ∧ t ≠ k then cSc t else 0) + cSc k := by
              rw [← Finset.add_sum_erase Finset.univ
                  (fun t ↦ if t.1 < s.1 + 1 then cSc t else 0) (Finset.mem_univ k),
                ite_eq_left hk_mem, add_comm]
              congr 1
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext t; simp [Finset.mem_erase, and_comm]
            change _ / ((rem : ℝ) * M.p i) = _
            rw [hsplit_k]; ring
          have hcap2 : subLPCapTarget M i rem (cNext k u) (s.1 + 1) =
              scale * (s_rem + cSc k - u) := by
            rw [subLPCapTarget_def]; dsimp [scale, s_rem]
            have hk_mem : k.1 < s.1 + 1 := Nat.lt_succ_of_le hks
            have hupd : ∀ t : Fin m,
                cNext k u (subLPOrder M i t) / M.b i (subLPOrder M i t) =
                  if t = k then cSc k - u else cSc t := fun t ↦ by
              dsimp [cNext, cSc]; rw [subNextRow_def]
              by_cases ht : t = k
              · subst ht
                simp [Function.update_self, sub_div, mul_div_cancel_left₀ _ (M.b_pos i _).ne']
              · rw [Function.update_of_ne (fun h ↦ ht ((subLPOrder M i).injective h)),
                  ite_eq_right ht]
            have hsplit_k : ∑ t : Fin m, (if t.1 < s.1 + 1 then
                  cNext k u (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) =
                (∑ t : Fin m, if t.1 < s.1 + 1 ∧ t ≠ k then cSc t else 0) + (cSc k - u) := by
              have hpt_t : ∀ t : Fin m, (if t.1 < s.1 + 1 then
                    cNext k u (subLPOrder M i t) / M.b i (subLPOrder M i t) else 0) =
                  (if t.1 < s.1 + 1 ∧ t ≠ k then cSc t else 0) +
                    (if t = k then cSc k - u else 0) := fun t ↦ by
                rw [hupd t]; by_cases ht : t = k
                · subst ht; simp [hk_mem]
                · simp [ht]
              simp_rw [hpt_t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
              simp
            change _ / ((rem : ℝ) * M.p i) = _
            rw [hsplit_k]; ring
          have hth1 : subLPThreshold M i rem cRow (s.1 + 1) =
              thresholdFun (M.sizeLaw i) (scale * (s_rem + cSc k)) := by
            rw [subLPThreshold_eq_thresholdFun M hp hrem_ne cRow (Nat.succ_ne_zero s.1), hcap1]
          have hth2 : subLPThreshold M i rem (cNext k u) (s.1 + 1) =
              thresholdFun (M.sizeLaw i) (scale * (s_rem + cSc k - u)) := by
            rw [subLPThreshold_eq_thresholdFun M hp hrem_ne _ (Nat.succ_ne_zero s.1), hcap2]
          have hsens := cdfExt_thresholdFun_sub_le hTyp hs_rem_nn hcSc_k_pos
            (one_div_pos.mpr hden_pos) (hth1 ▸ hω_bd s) ⟨hu_pos.le, hu_le_cSc⟩
          rw [← hth1, ← hth2] at hsens
          have hmul := mul_le_mul_of_nonneg_left hsens hden_pos.le
          have hsimp1 : (rem : ℝ) * M.p i * (((typicalM lam gam1 gam2 - 1) * scale * u ^ 2) /
              (cSc k * μ' (s.1 + 1)) + scale * u / μ' (s.1 + 1)) =
              (typicalM lam gam1 gam2 - 1) * (u ^ 2 / (cSc k * μ' (s.1 + 1))) +
                u / μ' (s.1 + 1) := by
            dsimp [scale, μ']; field_simp [hden_pos.ne', hcSc_k_pos.ne', hμ_s_pos.ne']
          have hsq : u ^ 2 / (cSc k * μ' (s.1 + 1)) ≤ u / cSc k := by
            rw [div_le_div_iff₀ (mul_pos hcSc_k_pos hμ_s_pos) hcSc_k_pos]
            nlinarith [mul_pos hu_pos hcSc_k_pos, hμ_s]
          calc (rem : ℝ) * M.p i * _ ≤ (typicalM lam gam1 gam2 - 1) *
                (u ^ 2 / (cSc k * μ' (s.1 + 1))) + u / μ' (s.1 + 1) := hmul.trans_eq hsimp1
            _ ≤ (typicalM lam gam1 gam2 - 1) * (u / cSc k) + u / μ' (s.1 + 1) :=
                add_le_add (mul_le_mul_of_nonneg_left hsq htyp_m1) le_rfl
            _ = ((typicalM lam gam1 gam2 - 1) / cSc k + 1 / μ' (s.1 + 1)) * u := by ring
        · simp only [eq_false hks, ↓reduceIte]
          have hlt_s : s < k := lt_of_not_ge hks
          have hcap_eq : subLPCapTarget M i rem (cNext k u) (s.1 + 1) =
              subLPCapTarget M i rem cRow (s.1 + 1) := by
            rw [subLPCapTarget_def, subLPCapTarget_def]; congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hts : t.1 < s.1 + 1
            · have htk : t ≠ k := fun h ↦ by subst h; exact hlt_s.not_ge (Nat.lt_succ_iff.mp hts)
              dsimp [cNext]; rw [subNextRow_def]
              rw [Function.update_of_ne (fun h ↦ htk ((subLPOrder M i).injective h))]
            · simp [hts]
          have hth_eq : subLPThreshold M i rem (cNext k u) (s.1 + 1) =
              subLPThreshold M i rem cRow (s.1 + 1) := by
            rw [subLPThreshold_eq_thresholdFun M hp hrem_ne _ (Nat.succ_ne_zero s.1),
              subLPThreshold_eq_thresholdFun M hp hrem_ne _ (Nat.succ_ne_zero s.1), hcap_eq]
          rw [hth_eq, sub_self, mul_zero]
      rw [subLPVal_eq_closedForm M i rem hc, subLPVal_eq_closedForm M i rem (hc_next u hu),
        ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [← mul_sub]
      calc ∑ s : Fin m, (rem : ℝ) * M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            (cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (s.1 + 1)) -
              cdfExt (M.sizeLaw i) (subLPThreshold M i rem (cNext k u) (s.1 + 1))))
          = ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
              ((rem : ℝ) * M.p i * (cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (s.1 + 1)) -
                cdfExt (M.sizeLaw i) (subLPThreshold M i rem (cNext k u) (s.1 + 1)))) :=
            Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
              (if k ≤ s then ((typicalM lam gam1 gam2 - 1) / cSc k + 1 / μ' (s.1 + 1)) * u
                else 0) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hcdf_sub s)
              (sortedReward_sub_succ_nonneg M i s.1)
        _ = ∑ s ∈ Finset.Ici k, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
              (((typicalM lam gam1 gam2 - 1) / cSc k + 1 / μ' (s.1 + 1)) * u) := by
            simp_rw [mul_ite, mul_zero]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext s; simp [Finset.mem_Ici]
        _ = ((typicalM lam gam1 gam2 - 1) / cSc k * u) * ∑ s ∈ Finset.Ici k,
              (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) +
            (∑ s ∈ Finset.Ici k, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) /
              μ' (s.1 + 1)) * u := by
            simp_rw [show ∀ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
                (((typicalM lam gam1 gam2 - 1) / cSc k + 1 / μ' (s.1 + 1)) * u) =
              ((typicalM lam gam1 gam2 - 1) / cSc k * u) *
                (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) +
              ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) * u
                from fun s ↦ by ring,
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := by rw [sum_Ici_sub_succ, sortedReward_m, sub_zero]; ring
    refine (setIntegral_mono_on ((integrableOn_const (measure_ne_top _ _)).sub hLP_int)
      hlin_int measurableSet_Ioc hpt_u).trans_eq ?_
    rw [integral_const_mul]
  · have heq : H k.1 = H (k.1 + 1) :=
      le_antisymm (runningMax_mono hCut (Nat.le_succ k.1)) (not_lt.mp hlt)
    rw [heq, Set.Ioc_self, setIntegral_empty, setIntegral_empty, mul_zero]

private lemma atp1_sub_termIII_le {m n : ℕ} (M : FiniteRewardModel m n)
    {i : Fin n} (hp : M.p i ≠ 0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {rem : ℕ} (hrem : 1 ≤ rem) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hω_bd : ∀ k : Fin m, subLPThreshold M i rem cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar)
    (hμ_top_all : ∀ d : ℕ, subLPThreshold M i (rem + 1) cRow d < ⊤) :
    let cSc : Fin m → ℝ := fun s ↦ cRow (subLPOrder M i s) / M.b i (subLPOrder M i s)
    let μ' : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
    let hCut := subCut M i (rem + 1) cRow
    let H := runningMax hCut
    let cNext := subNextRow M i cRow
    let invTerm : Fin m → ℝ := fun s ↦
      (∑ t : Fin m, if t ≤ s then cSc t else 0) / (((rem + 1 : ℕ) : ℝ) * μ' (s.1 + 1))
    M.p i * ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
        (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) ≤
      (typicalM lam gam1 gam2 - 1) * (∑ k : Fin m, ((k.1 : ℝ) + 1) * sortedReward M i k.1) /
          ((rem + 1 : ℕ) : ℝ) +
        ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s := by
  intro cSc μ' hCut H cNext invTerm
  have hprob := M.sizeLaw_prob i
  have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp)
  have hrem1_pos : (0 : ℝ) < ((rem + 1 : ℕ) : ℝ) := by positivity
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i (rem + 1) cRow d).toReal
  have hcSc_nn : ∀ s, 0 ≤ cSc s := fun s ↦ div_nonneg (hc _) (M.b_pos i _).le
  have hμ'_top : ∀ s : Fin m, subLPThreshold M i rem cRow (s.1 + 1) < ⊤ := fun s ↦
    (hω_bd s).trans_lt ENNReal.ofReal_lt_top
  have hμ_mono : Monotone μ := fun a b hab ↦
    ENNReal.toReal_mono (hμ_top_all b).ne (subLPThreshold_mono_k M i _ hc hab)
  have hH_le_μ : ∀ d ≤ m, H d ≤ μ d :=
    runningMax_le_of_mono hCut ENNReal.toReal_nonneg hμ_mono fun s ↦ by
      dsimp [hCut]; rw [subCut_def]; exact min_le_right _ _
  have htyp_m1 : 0 ≤ typicalM lam gam1 gam2 - 1 := sub_nonneg.mpr
    (one_lt_typicalM hTyp.lam_pos hTyp.lam_lt_one hTyp.one_lt_gam1).le
  have hsum_k := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    atp1_sub_termIII_per_k M hp hTyp hrem hc hω_bd hμ_top_all k) hp_pos.le
  have hsplit_RHS : M.p i * ∑ k : Fin m, ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 /
          cSc k + ∑ s ∈ Finset.Ici k,
            (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) =
      (M.p i * ∑ k : Fin m, ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 / cSc k) *
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i)) +
        (M.p i * ∑ k : Fin m, ∑ s ∈ Finset.Ici k,
          ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
            ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i)) := by
    simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add]
  have hTermIV : M.p i * ∑ k : Fin m, ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 /
          cSc k) * ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) ≤
      (typicalM lam gam1 gam2 - 1) * (∑ k : Fin m, ((k.1 : ℝ) + 1) * sortedReward M i k.1) /
        ((rem + 1 : ℕ) : ℝ) := by
    have hterm_k : ∀ k : Fin m, M.p i * (((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 /
          cSc k) * ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i)) ≤
        (typicalM lam gam1 gam2 - 1) * (((k.1 : ℝ) + 1) * sortedReward M i k.1) /
          ((rem + 1 : ℕ) : ℝ) := by
      intro k
      by_cases hcSc0 : cSc k = 0
      · have hH_eq : H k.1 = H (k.1 + 1) := by
          have hhC0 : hCut k = 0 := by
            dsimp [hCut]; rw [subCut_def]; dsimp only [cSc] at hcSc0
            rw [hcSc0, min_eq_left ENNReal.toReal_nonneg]
          have hH' : H (k.1 + 1) = max (H k.1) (hCut k) := by
            dsimp [H]; rw [runningMax_succ_of_lt _ k.isLt, Fin.eta]
          rw [hH', hhC0, max_eq_left (runningMax_nonneg hCut k.1)]
        rw [hH_eq, Set.Ioc_self, setIntegral_empty, mul_zero, mul_zero]
        exact div_nonneg (mul_nonneg htyp_m1 (mul_nonneg (by positivity)
          (sortedReward_nonneg M i k.1))) hrem1_pos.le
      · have hcSc_pos : 0 < cSc k := lt_of_le_of_ne (hcSc_nn k) (Ne.symm hcSc0)
        have hcoeff_nn : 0 ≤ (typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 / cSc k :=
          div_nonneg (mul_nonneg htyp_m1 (sortedReward_nonneg M i k.1)) hcSc_pos.le
        have hint_bd := integral_Ioc_id_runningMax_le M hp (Nat.succ_ne_zero rem) hc
          (fun s ↦ hμ_top_all (s.1 + 1)) k
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hint_bd hcoeff_nn) hp_pos.le
        refine hmul.trans_eq ?_
        field_simp [hp_pos.ne', hrem1_pos.ne', hcSc_pos.ne']; ring
    calc M.p i * ∑ k : Fin m, ((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 /
            cSc k) * ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i)
        = ∑ k : Fin m, M.p i * (((typicalM lam gam1 gam2 - 1) * sortedReward M i k.1 / cSc k) *
            ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i)) := by rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin m, (typicalM lam gam1 gam2 - 1) * (((k.1 : ℝ) + 1) * sortedReward M i k.1) /
            ((rem + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm_k k
      _ = (typicalM lam gam1 gam2 - 1) * (∑ k : Fin m, ((k.1 : ℝ) + 1) * sortedReward M i k.1) /
            ((rem + 1 : ℕ) : ℝ) := by rw [← Finset.sum_div, ← Finset.mul_sum]
  have hTermV : M.p i * ∑ k : Fin m, ∑ s ∈ Finset.Ici k,
        ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) ≤
      ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s := by
    have hswap : ∑ k : Fin m, ∑ s ∈ Finset.Ici k,
          ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
            ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) =
        ∑ s : Fin m, ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
          ∑ k ∈ Finset.Iic s, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) := by
      calc _ = ∑ k : Fin m, ∑ s : Fin m, if k ≤ s then
              ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
                ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext s; simp [Finset.mem_Ici])
                fun _ _ ↦ rfl
        _ = ∑ s : Fin m, ∑ k : Fin m, if k ≤ s then
              ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) / μ' (s.1 + 1)) *
                ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ ↦ by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext k; simp [Finset.mem_Iic]) fun _ _ ↦ rfl
    have hsum_Iic : ∀ s : Fin m, ∑ k ∈ Finset.Iic s,
          ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) =
        intSize (M.sizeLaw i) (H (s.1 + 1)) := fun s ↦ by
      have hg : ∀ d : ℕ, ∑ k : Fin d,
            ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) =
          intSize (M.sizeLaw i) (H d) := fun d ↦ by
        induction d with
        | zero => simp [H, runningMax_zero]
        | succ d ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih, intSize_def]
          have hdisj : Disjoint (Set.Ioc 0 (H d)) (Set.Ioc (H d) (H (d + 1))) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
          change (∫ u in Set.Ioc 0 (H d), id u ∂(M.sizeLaw i)) +
              ∫ u in Set.Ioc (H d) (H (d + 1)), id u ∂(M.sizeLaw i) =
            ∫ u in Set.Ioc 0 (H (d + 1)), id u ∂(M.sizeLaw i)
          rw [← setIntegral_union hdisj measurableSet_Ioc
              (integrableOn_id_Ioc_interval _ _) (integrableOn_id_Ioc_interval _ _),
            Set.Ioc_union_Ioc_eq_Ioc (runningMax_nonneg hCut d)
              (runningMax_mono hCut (Nat.le_succ d))]
      have hconv : ∑ k ∈ Finset.Iic s, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) =
          ∑ k : Fin (s.1 + 1), ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)), u ∂(M.sizeLaw i) := by
        refine Finset.sum_bij
          (fun k hk ↦ ⟨k.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hk))⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.isLt s.isLt⟩,
            Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp b.isLt), rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hconv, hg (s.1 + 1)]
    rw [hswap, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [hsum_Iic s]
    have hH_s_le : intSize (M.sizeLaw i) (H (s.1 + 1)) ≤
        (∑ t : Fin m, if t ≤ s then cSc t else 0) / (((rem + 1 : ℕ) : ℝ) * M.p i) := by
      calc intSize (M.sizeLaw i) (H (s.1 + 1))
          ≤ intSize (M.sizeLaw i) (μ (s.1 + 1)) :=
            intSize_mono (M.sizeLaw i) (hH_le_μ (s.1 + 1) s.isLt)
        _ = subLPCapTarget M i (rem + 1) cRow (s.1 + 1) :=
            intSize_subLPThreshold_eq M hp (Nat.succ_ne_zero rem) hc (hμ_top_all (s.1 + 1))
        _ = _ := by
            rw [subLPCapTarget_def]
            dsimp only [cSc]
            exact congrArg (· / (((rem + 1 : ℕ) : ℝ) * M.p i))
              (Finset.sum_congr rfl fun t _ ↦ by simp only [Fin.le_def, Nat.lt_succ_iff])
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ μ' (s.1 + 1)) with h0 | hpos
    · have hμ'0 : μ' (s.1 + 1) = 0 := h0.symm
      have hμ0 : μ (s.1 + 1) = 0 := le_antisymm
        ((ENNReal.toReal_mono (hμ'_top s).ne (subLPThreshold_anti_rem M i hc
          (Nat.le_succ rem) _)).trans_eq hμ'0) ENNReal.toReal_nonneg
      have hH0 : H (s.1 + 1) = 0 :=
        le_antisymm ((hH_le_μ (s.1 + 1) s.isLt).trans_eq hμ0) (runningMax_nonneg hCut _)
      simp [invTerm, hμ'0, hH0]
    · have hcoeff_nn : 0 ≤ M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) /
          μ' (s.1 + 1)) :=
        mul_nonneg hp_pos.le (div_nonneg (sortedReward_sub_succ_nonneg M i s.1) hpos.le)
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hH_s_le hcoeff_nn).trans_eq (by
        dsimp [invTerm]; field_simp [hp_pos.ne', hrem1_pos.ne', hpos.ne'])
  exact (hsum_k.trans_eq hsplit_RHS).trans (add_le_add hTermIV hTermV)

private lemma atp1_sub_regret_step {m n : ℕ} (M : FiniteRewardModel m n) (hm : 0 < m)
    {i : Fin n} (hp : M.p i ≠ 0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    {rem : ℕ} (hrem : 1 ≤ rem) {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j)
    (hω_bd : ∀ k : Fin m, subLPThreshold M i rem cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar)
    {B : ℝ} (hB_same : subLPVal M i cRow rem - atp1SubVal M rem i cRow ≤ B)
    (hB_next : ∀ (k : Fin m) (u : ℝ),
      0 < u → u ≤ cRow (subLPOrder M i k) / M.b i (subLPOrder M i k) →
      subLPVal M i (subNextRow M i cRow k u) rem -
        atp1SubVal M rem i (subNextRow M i cRow k u) ≤ B) :
    subLPVal M i cRow (rem + 1) - atp1SubVal M (rem + 1) i cRow ≤
      B + (∑ k : Fin m, sortedReward M i k.1 *
        (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) / ((rem + 1 : ℕ) : ℝ) := by
  have hrem_ne : rem ≠ 0 := Nat.ne_of_gt hrem
  let cSc : Fin m → ℝ := fun k ↦ cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)
  let μ : ℕ → ℝ := fun d ↦ (subLPThreshold M i (rem + 1) cRow d).toReal
  let μ' : ℕ → ℝ := fun d ↦ (subLPThreshold M i rem cRow d).toReal
  let hCut := subCut M i (rem + 1) cRow
  let H := runningMax hCut
  let cNext := subNextRow M i cRow
  have hμ_top_all : ∀ d : ℕ, subLPThreshold M i (rem + 1) cRow d < ⊤ := fun d ↦ by
    cases d with
    | zero => simp
    | succ d' =>
      refine (subLPThreshold_anti_rem M i hc (Nat.le_succ rem) _).trans_lt ?_
      have hm_bd : subLPThreshold M i rem cRow m ≤ ENNReal.ofReal ωbar := by
        have hlast := hω_bd ⟨m - 1, Nat.sub_lt hm one_pos⟩
        have hmeq : (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m).1 + 1 = m := by
          dsimp only; omega
        rwa [hmeq] at hlast
      have hcap_le : subLPThreshold M i rem cRow (d' + 1) ≤ subLPThreshold M i rem cRow m := by
        by_cases hdm : d' + 1 ≤ m
        · exact subLPThreshold_mono_k M i rem hc hdm
        · have heq : subLPCapTarget M i rem cRow (d' + 1) = subLPCapTarget M i rem cRow m := by
            rw [subLPCapTarget_def, subLPCapTarget_def]; congr 1
            exact Finset.sum_congr rfl fun s _ ↦ by
              have h1 : s.1 < d' + 1 := lt_of_lt_of_le s.isLt (by omega)
              simp [s.isLt, h1]
          rw [subLPThreshold_eq_thresholdFun M hp hrem_ne cRow (Nat.succ_ne_zero d'),
            subLPThreshold_eq_thresholdFun M hp hrem_ne cRow hm.ne', heq]
      exact (hcap_le.trans hm_bd).trans_lt ENNReal.ofReal_lt_top
  have hμ'_top : ∀ s : Fin m, subLPThreshold M i rem cRow (s.1 + 1) < ⊤ := fun s ↦
    (hω_bd s).trans_lt ENNReal.ofReal_lt_top
  have hμ_ω : ∀ s : Fin m, subLPThreshold M i (rem + 1) cRow (s.1 + 1) ≤ ENNReal.ofReal ωbar :=
    fun s ↦ (subLPThreshold_anti_rem M i hc (Nat.le_succ rem) _).trans (hω_bd s)
  have hbellman_low := atp1_sub_bellman_lower M hp hc (fun k ↦ hμ_top_all (k.1 + 1))
    hB_same hB_next
  have hcdf_eq : ∀ s : Fin m, cdfExt (M.sizeLaw i) (subLPThreshold M i (rem + 1) cRow (s.1 + 1)) =
      ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) := fun s ↦ by
    simp [cdfExt_def, (hμ_top_all (s.1 + 1)).ne, μ]
  have hcdf'_eq : ∀ s : Fin m, cdfExt (M.sizeLaw i) (subLPThreshold M i rem cRow (s.1 + 1)) =
      ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1)) := fun s ↦ by
    simp [cdfExt_def, (hμ'_top s).ne, μ']
  have hLP_diff : subLPVal M i cRow (rem + 1) - subLPVal M i cRow rem =
      M.p i * ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
          ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) +
        (rem : ℝ) * M.p i * ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
          (ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1))) := by
    rw [subLPVal_eq_closedForm M i (rem + 1) hc, subLPVal_eq_closedForm M i rem hc]
    simp_rw [hcdf_eq, hcdf'_eq]
    have hdiff_s : ∀ s : Fin m,
        ((rem + 1 : ℕ) : ℝ) * M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1))) -
          (rem : ℝ) * M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1))) =
        M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1))) +
          (rem : ℝ) * M.p i * ((sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            (ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
              ProbabilityTheory.cdf (M.sizeLaw i) (μ' (s.1 + 1)))) := fun s ↦ by
      push_cast; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hdiff_s, Finset.sum_add_distrib, ← Finset.mul_sum]
  let invTerm : Fin m → ℝ := fun s ↦
    (∑ t : Fin m, if t ≤ s then cSc t else 0) / (((rem + 1 : ℕ) : ℝ) * μ' (s.1 + 1))
  have hTermI := atp1_sub_termI_le M hp hTyp hc hμ_ω
  have hTermII := atp1_sub_termII_le M hp hrem hc (fun s ↦ hμ_top_all (s.1 + 1)) hμ'_top
  have hTermIII := atp1_sub_termIII_le M hp hTyp hrem hc hω_bd hμ_top_all
  have hcombine :
      M.p i * (∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
          (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)))) +
        (rem : ℝ) * M.p i * (∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
          (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (μ' (k.1 + 1)))) +
        M.p i * ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
          (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i) ≤
      (∑ k : Fin m, sortedReward M i k.1 *
          (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) /
        ((rem + 1 : ℕ) : ℝ) := by
    have h1 := add_le_add (add_le_add hTermI hTermII) hTermIII
    refine h1.trans_eq ?_
    calc typicalM lam gam1 gam2 * (∑ k : Fin m, sortedReward M i k.1) / ((rem + 1 : ℕ) : ℝ) +
          -∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s +
          ((typicalM lam gam1 gam2 - 1) * (∑ k : Fin m, ((k.1 : ℝ) + 1) * sortedReward M i k.1) /
              ((rem + 1 : ℕ) : ℝ) +
            ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) * invTerm s)
        = (typicalM lam gam1 gam2 * ∑ k : Fin m, sortedReward M i k.1 +
            (typicalM lam gam1 gam2 - 1) * ∑ k : Fin m, ((k.1 : ℝ) + 1) * sortedReward M i k.1) /
            ((rem + 1 : ℕ) : ℝ) := by ring
      _ = (∑ k : Fin m, sortedReward M i k.1 *
            (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) /
            ((rem + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_eq :
      subLPVal M i cRow (rem + 1) - atp1SubVal M (rem + 1) i cRow ≤
        B + (M.p i * (∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
            (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
              ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)))) +
          (rem : ℝ) * M.p i * (∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
            (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
              ProbabilityTheory.cdf (M.sizeLaw i) (μ' (k.1 + 1)))) +
          M.p i * ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
            (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i)) := by
    have hA : subLPVal M i cRow (rem + 1) - atp1SubVal M (rem + 1) i cRow ≤
        B + ((subLPVal M i cRow (rem + 1) - subLPVal M i cRow rem) -
          M.p i * ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) +
          M.p i * ∑ k : Fin m, ∫ u in Set.Ioc (H k.1) (H (k.1 + 1)),
            (subLPVal M i cRow rem - subLPVal M i (cNext k u) rem) ∂(M.sizeLaw i)) := by
      dsimp only [hCut, H, cNext] at hbellman_low
      linarith
    have hsub_I :
        M.p i * ∑ s : Fin m, (sortedReward M i s.1 - sortedReward M i (s.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (μ (s.1 + 1)) -
          M.p i * ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
            ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1)) =
        M.p i * ∑ k : Fin m, (sortedReward M i k.1 - sortedReward M i (k.1 + 1)) *
          (ProbabilityTheory.cdf (M.sizeLaw i) (μ (k.1 + 1)) -
            ProbabilityTheory.cdf (M.sizeLaw i) (H (k.1 + 1))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    refine hA.trans_eq ?_
    rw [hLP_diff]
    linarith [hsub_I]
  exact hdiff_eq.trans (add_le_add le_rfl hcombine)

/-! ### Sub-problem and full regret bounds for `ATP₁` -/

/-- Per-type sub-problem regret bound: under `0 ≤ cStartRow`, `IsTypicalClass`, and
`0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`, the gap between `subLPVal M i cStartRow T` and
`atp1SubVal M T i cStartRow` is bounded by the `O(m^2 (log T + 1))` threshold sensitivity sum
plus `subMaxReward M i * atp1SubCutIndex M i cStartRow ωbar`. -/
theorem atp1_sub_regret_le {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (cStartRow : Fin m → ℝ) (hc : ∀ j, 0 ≤ cStartRow j)
    {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i) f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) (T : ℕ) :
    subLPVal M i cStartRow T - atp1SubVal M T i cStartRow ≤
      (∑ k : Fin m, sortedReward M i k.1 *
        (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) *
          (Real.log (T : ℝ) + 1) +
        subMaxReward M i * (atp1SubCutIndex M i cStartRow ωbar : ℝ) := by
  let stepConst : ℝ := ∑ k : Fin m, sortedReward M i k.1 *
    (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))
  have htyp_gt : 1 < typicalM lam gam1 gam2 :=
    one_lt_typicalM hTyp.lam_pos hTyp.lam_lt_one hTyp.one_lt_gam1
  have hstep_nn : 0 ≤ stepConst := Finset.sum_nonneg fun k _ ↦ by
    refine mul_nonneg (sortedReward_nonneg M i k.1) ?_
    nlinarith [htyp_gt, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
  have hlog_nn : 0 ≤ Real.log (T : ℝ) + 1 := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · have : (1 : ℝ) ≤ T := by exact_mod_cast Nat.pos_of_ne_zero hT0
      linarith [Real.log_nonneg this]
  have hrhs_nn : 0 ≤ stepConst * (Real.log (T : ℝ) + 1) +
      subMaxReward M i * (atp1SubCutIndex M i cStartRow ωbar : ℝ) :=
    add_nonneg (mul_nonneg hstep_nn hlog_nn)
      (mul_nonneg (subMaxReward_nonneg M i) (Nat.cast_nonneg _))
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : subLPVal M i cStartRow T = 0 := by rw [subLPVal_eq_closedForm M i T hc]; simp
    have h2 : atp1SubVal M T i cStartRow = 0 := by
      have hb := atp1SubVal_bounds M T i cStartRow
      have hr : subMaxReward M i = 0 := by rw [subMaxReward_def, sortedReward_m]
      rw [hr, mul_zero] at hb; linarith
    rw [h1, h2, sub_zero]; exact hrhs_nn
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hp0 : M.p i = 0
  · rw [subLPVal_of_p_eq_zero M hp0 T hc, zero_sub]
    have hb := (atp1SubVal_bounds M T i cStartRow).1
    linarith
  let K := atp1SubCutIndex M i cStartRow ωbar
  by_cases hK0 : K = 0
  · have hc_zero : ∀ j : Fin m, cStartRow j = 0 := fun j ↦ by
      have hp_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hp0)
      have hint_pos : 0 < intSize (M.sizeLaw i) ωbar :=
        hTyp.integral_Ioc_id_pos_of_cdf_ωbar_pos hω ⟨hTyp.ωbar_pos, le_rfl⟩
      have hceil0 : (∑ j' : Fin m, cStartRow j' / M.b i j') /
          (M.p i * intSize (M.sizeLaw i) ωbar) ≤ 0 := by
        dsimp only [K] at hK0
        rw [atp1SubCutIndex_def] at hK0
        exact_mod_cast Nat.ceil_eq_zero.mp hK0
      have hsum0 : ∑ j' : Fin m, cStartRow j' / M.b i j' ≤ 0 :=
        (div_nonpos_iff.mp hceil0).elim
          (fun h ↦ absurd (mul_pos hp_pos hint_pos) (not_lt.mpr h.2))
          (fun h ↦ h.1)
      have hle0 : cStartRow j / M.b i j ≤ 0 :=
        (Finset.single_le_sum (fun j' _ ↦ div_nonneg (hc j') (M.b_pos i j').le)
          (Finset.mem_univ j)).trans hsum0
      exact le_antisymm ((div_nonpos_iff.mp hle0).elim
        (fun h ↦ absurd (M.b_pos i j) (not_lt.mpr h.2)) (fun h ↦ h.1)) (hc j)
    have hLP0 : subLPVal M i cStartRow T = 0 := by
      rw [subLPVal_eq_closedForm M i T hc]
      rcases eq_or_ne T 0 with rfl | hT0
      · simp
      · have hcap0 : ∀ k : Fin m, subLPCapTarget M i T cStartRow (k.1 + 1) = 0 := fun k ↦ by
          simp [subLPCapTarget_def, hc_zero]
        have hth0 : ∀ k : Fin m, subLPThreshold M i T cStartRow (k.1 + 1) = 0 := fun k ↦ by
          rw [subLPThreshold_eq_thresholdFun M hp0 hT0 _ (Nat.succ_ne_zero k.1), hcap0 k]
          exact thresholdFun_of_nonpos _ le_rfl
        simp [hth0, cdfExt_zero (M.sizeLaw i) (M.sizeLaw_pos i)]
    rw [hLP0, zero_sub]; linarith [(atp1SubVal_bounds M T i cStartRow).1]
  have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK0
  by_cases hTK : T ≤ K
  · have h1 := subLPVal_le_mul_subMaxReward M i hc T
    have h2 := (atp1SubVal_bounds M T i cStartRow).1
    have h3 : (T : ℝ) * subMaxReward M i ≤ subMaxReward M i * (K : ℝ) := by
      rw [mul_comm (T : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hTK) (subMaxReward_nonneg M i)
    linarith [mul_nonneg hstep_nn hlog_nn]
  push Not at hTK
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, T = K + d := ⟨T - K, by omega⟩
  have hind : ∀ (d' : ℕ) (cRow : Fin m → ℝ), (∀ j, 0 ≤ cRow j ∧ cRow j ≤ cStartRow j) →
      subLPVal M i cRow (K + d') - atp1SubVal M (K + d') i cRow ≤
        stepConst * (∑ s ∈ Finset.range d', (1 : ℝ) / ((K + s + 1 : ℕ) : ℝ)) +
          subMaxReward M i * (K : ℝ) := by
    intro d'; induction d' with
    | zero =>
      intro cRow hcRow
      have h1 := subLPVal_le_mul_subMaxReward M i (fun j ↦ (hcRow j).1) K
      have h2 := (atp1SubVal_bounds M K i cRow).1
      simp only [add_zero, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
      linarith [mul_comm (K : ℝ) (subMaxReward M i)]
    | succ d' ih =>
      intro cRow hcRow
      have hω_bd : ∀ k : Fin m, subLPThreshold M i (K + d') cRow (k.1 + 1) ≤ ENNReal.ofReal ωbar :=
        fun k ↦ (subLPThreshold_le_ofReal_ωbar M hp0 (fun j ↦ (hcRow j).1) (fun j ↦ (hcRow j).2)
          hTyp hω (by omega) (by omega) (k.1 + 1)).2
      have hstep := atp1_sub_regret_step M hm hp0 hTyp (rem := K + d') (by omega)
        (fun j ↦ (hcRow j).1) hω_bd (ih cRow hcRow) (fun k u hu_pos hu_le ↦ by
          refine ih (subNextRow M i cRow k u) fun j ↦ ?_
          rw [subNextRow_def, Function.update_apply]; split_ifs with hj
          · refine ⟨?_, ?_⟩
            · have hmul_le : M.b i (subLPOrder M i k) * u ≤ cRow (subLPOrder M i k) := by
                rw [mul_comm]; exact (le_div_iff₀ (M.b_pos i _)).mp hu_le
              linarith
            · subst hj; have := mul_nonneg (M.b_pos i (subLPOrder M i k)).le hu_pos.le
              linarith [(hcRow (subLPOrder M i k)).2]
          · exact hcRow j)
      rw [show K + (d' + 1) = (K + d') + 1 from by ring]
      rw [Finset.sum_range_succ, mul_add]
      calc subLPVal M i cRow (K + d' + 1) - atp1SubVal M (K + d' + 1) i cRow
          ≤ stepConst * (∑ s ∈ Finset.range d', (1 : ℝ) / ((K + s + 1 : ℕ) : ℝ)) +
              subMaxReward M i * (K : ℝ) + stepConst / ((K + d' + 1 : ℕ) : ℝ) := hstep
        _ = _ := by ring
  have hharm_gen : ∀ d' : ℕ, ∑ s ∈ Finset.range d', (1 : ℝ) / ((K + s + 1 : ℕ) : ℝ) ≤
      (harmonic (K + d') : ℝ) := fun d' ↦ by
    induction d' with
    | zero =>
      rw [add_zero, Finset.range_zero, Finset.sum_empty]
      exact Rat.cast_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ by positivity)
    | succ d' ih =>
      rw [Finset.sum_range_succ, show K + (d' + 1) = (K + d') + 1 from by ring, harmonic_succ,
        Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
      exact add_le_add ih le_rfl
  have hharm := hharm_gen d
  have hlog : (harmonic (K + d) : ℝ) ≤ Real.log (T : ℝ) + 1 := by
    rw [hd_eq]; linarith [harmonic_le_one_add_log (K + d)]
  have hmain := hind d cStartRow (fun j ↦ ⟨hc j, le_rfl⟩)
  rw [← hd_eq] at hmain
  have hmul_log : stepConst * (∑ s ∈ Finset.range d, (1 : ℝ) / ((K + s + 1 : ℕ) : ℝ)) ≤
      stepConst * (Real.log (T : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (hharm.trans hlog) hstep_nn
  linarith

/-- Regret bound for `ATP₁` under any optimal capacity split `cStar` attaining `lpUBVal M c T`,
assuming `0 ≤ c`, `IsTypicalClass` regularity, and `0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`
for all `i`. -/
theorem regret_atp1Policy_le_of_capSplit {m n T : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {cStar : Fin n → Fin m → ℝ} (hsplit : IsCapSplit c cStar)
    (hopt : ∑ i, subLPVal M i (cStar i) T = lpUBVal M c T)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) :
    regret M.arrivalMeasure c (atp1Policy M cStar T) ≤
      (∑ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
        (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) *
          (Real.log (T : ℝ) + 1) +
        ∑ i : Fin n, subMaxReward M i * (atp1SubCutIndex M i (cStar i) ωbar : ℝ) := by
  have hcStar := (isCapSplit_iff c cStar).mp hsplit
  have h_le : regret M.arrivalMeasure c (atp1Policy M cStar T) ≤
      ∑ i : Fin n, (subLPVal M i (cStar i) T - atp1SubVal M T i (cStar i)) := by
    rw [regret_def, expectedPolicyReward_atp1Policy_eq_sum, Finset.sum_sub_distrib, hopt]
    exact sub_le_sub_right (expectedOfflineVal_le_lpUBVal M c hc T) _
  have h_sum : ∑ i : Fin n, (subLPVal M i (cStar i) T - atp1SubVal M T i (cStar i)) ≤
      ∑ i : Fin n, ((∑ k : Fin m, sortedReward M i k.1 *
        (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) *
          (Real.log (T : ℝ) + 1) +
        subMaxReward M i * (atp1SubCutIndex M i (cStar i) ωbar : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦
      atp1_sub_regret_le M i (cStar i) (hcStar.1 i) (hTyp i) (hω i) T
  refine h_le.trans (h_sum.trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Regret bound for `ATP₁`: for every nonnegative initial capacity vector `c`, horizon `T`,
typical-class regularity `(hTyp : ∀ i, IsTypicalClass ...)`, and positive cutoff-point CDF
`(hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)`, there exists an optimal capacity split
`cStar` attaining `lpUBVal M c T` whose adaptive threshold policy `atp1Policy M cStar T` achieves
regret at most
`∑ i, ∑ k, sortedReward M i k * ((k + 2) * typicalM - (k + 1)) * (log T + 1)` plus
`∑ i, subMaxReward M i * K_i(c)`, with additive constant `K_i(c)` independent of `T`. -/
theorem regret_atp1Policy_le {m n : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) (T : ℕ) :
    ∃ cStar : Fin n → Fin m → ℝ,
      IsCapSplit c cStar ∧
      (∑ i, subLPVal M i (cStar i) T = lpUBVal M c T) ∧
      regret M.arrivalMeasure c (atp1Policy M cStar T) ≤
        (∑ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
          (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) *
            (Real.log (T : ℝ) + 1) +
          ∑ i : Fin n, subMaxReward M i * (atp1SubCutIndex M i c ωbar : ℝ) := by
  obtain ⟨cStar, hsplit, hopt⟩ := exists_isCapSplit_optimal M c hc T
  have hcStar := (isCapSplit_iff c cStar).mp hsplit
  refine ⟨cStar, hsplit, hopt,
    (regret_atp1Policy_le_of_capSplit M hc hsplit hopt hTyp hω).trans ?_⟩
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (atp1SubCutIndex_mono M i ?_ ωbar))
    (subMaxReward_nonneg M i)
  intro j
  exact (Finset.single_le_sum (fun i' _ ↦ hcStar.1 i' j) (Finset.mem_univ i)).trans (hcStar.2 j)

/-- Explicit `O(n m^2 (log T + 1))` upper bound under `0 ≤ c`, `IsTypicalClass`, and
`0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`: writing `r_{\max} = \max_{i, j} r_{ij}`, the
logarithmic leading coefficient in `regret_atp1Policy_le` is at most
`2 * n * m^2 * r_{\max} * typicalM`. -/
theorem regret_atp1Policy_le_nm2 {m n : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) (T : ℕ) :
    let rMaxAll : ℝ :=
      if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (subMaxReward M) else 0
    ∃ cStar : Fin n → Fin m → ℝ,
      IsCapSplit c cStar ∧
      regret M.arrivalMeasure c (atp1Policy M cStar T) ≤
        2 * (n : ℝ) * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 *
            (Real.log (T : ℝ) + 1) +
          ∑ i : Fin n, subMaxReward M i * (atp1SubCutIndex M i c ωbar : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨cStar, hsplit, _, hreg⟩ := regret_atp1Policy_le M hc hTyp hω T
    refine ⟨cStar, hsplit, ?_⟩
    simpa using hreg
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let rMaxAll : ℝ := Finset.univ.sup' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (subMaxReward M)
  obtain ⟨cStar, hsplit, _, hreg⟩ := regret_atp1Policy_le M hc hTyp hω T
  have hlog_nn : 0 ≤ Real.log (T : ℝ) + 1 := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · have : (1 : ℝ) ≤ T := by exact_mod_cast Nat.pos_of_ne_zero hT0
      linarith [Real.log_nonneg this]
  by_cases hm : m = 0
  · subst hm
    refine ⟨cStar, hsplit, ?_⟩
    simpa using hreg
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hrMax_nn : 0 ≤ rMaxAll :=
    (subMaxReward_nonneg M ⟨0, hn_pos⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))
  refine ⟨cStar, hsplit, hreg.trans ?_⟩
  have hsup_eq :
      (if hn' : 0 < n then Finset.univ.sup' ⟨⟨0, hn'⟩, Finset.mem_univ _⟩ (subMaxReward M)
        else 0) = rMaxAll := by
    simp only [hn_pos, ↓reduceDIte, rMaxAll]
  change _ ≤ 2 * (n : ℝ) * (m : ℝ) ^ 2 *
      (if hn' : 0 < n then Finset.univ.sup' ⟨⟨0, hn'⟩, Finset.mem_univ _⟩ (subMaxReward M)
        else 0) *
      typicalM lam gam1 gam2 * (Real.log (T : ℝ) + 1) + _
  rw [hsup_eq]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hlog_nn) le_rfl
  have htyp_gt : 1 < typicalM lam gam1 gam2 :=
    one_lt_typicalM (hTyp ⟨0, hn_pos⟩).lam_pos (hTyp ⟨0, hn_pos⟩).lam_lt_one
      (hTyp ⟨0, hn_pos⟩).one_lt_gam1
  have hcoeff : ∑ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
        (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1)) ≤
      2 * (n : ℝ) * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 := by
    have hinner : ∀ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
          (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1)) ≤
        2 * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 := fun i ↦ by
      have hterm : ∀ k : Fin m, sortedReward M i k.1 *
            (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1)) ≤
          2 * (m : ℝ) * rMaxAll * typicalM lam gam1 gam2 := fun k ↦ by
        have hk_le : (k.1 : ℝ) + 2 ≤ 2 * (m : ℝ) := by
          have hk1 : k.1 + 1 ≤ m := k.isLt
          have : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast hk1
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          linarith
        have hsr : sortedReward M i k.1 ≤ rMaxAll := by
          calc sortedReward M i k.1 ≤ sortedReward M i 0 :=
                sortedReward_antitone M i (Nat.zero_le _)
            _ = subMaxReward M i := (subMaxReward_def M i).symm
            _ ≤ rMaxAll := Finset.le_sup' (subMaxReward M) (Finset.mem_univ i)
        have hf1 : 0 ≤ ((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1) := by
          nlinarith [htyp_gt, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
        have hf2 : ((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1) ≤
            2 * (m : ℝ) * typicalM lam gam1 gam2 := by
          have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) + 1 := by positivity
          nlinarith [htyp_gt]
        calc sortedReward M i k.1 *
              (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))
            ≤ rMaxAll * (2 * (m : ℝ) * typicalM lam gam1 gam2) :=
              mul_le_mul hsr hf2 hf1 hrMax_nn
          _ = 2 * (m : ℝ) * rMaxAll * typicalM lam gam1 gam2 := by ring
      calc ∑ k : Fin m, _ ≤ ∑ _k : Fin m, 2 * (m : ℝ) * rMaxAll * typicalM lam gam1 gam2 :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (m : ℝ) * (2 * (m : ℝ) * rMaxAll * typicalM lam gam1 gam2) := by simp
        _ = 2 * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 := by ring
    calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, 2 * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 :=
          Finset.sum_le_sum fun i _ ↦ hinner i
      _ = (n : ℝ) * (2 * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2) := by simp
      _ = 2 * (n : ℝ) * (m : ℝ) ^ 2 * rMaxAll * typicalM lam gam1 gam2 := by ring
  exact hcoeff

end Papers.arxiv_2012_07933

end
