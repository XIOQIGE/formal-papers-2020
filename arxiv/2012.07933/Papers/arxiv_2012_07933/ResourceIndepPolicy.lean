module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_07933.ResourceIndepATP2

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Cdf

/-!
# `ATP₂` Regret Bound and `n`-Independent Prophet Lower Bound

This module proves the `O(m log T)` regret bound independent of the number of reward types `n`
for the adaptive threshold policy `ATP₂` (`ResourceIndepATP2`), and establishes the matching
`n`-independent `Ω(T^{1 / (1 + α)})` lower bound on the expected offline value in the
resource-independent setting of Jiang and Zhang (`arXiv:2012.07933`).

## Main declarations

* `regret_atp2Policy_le`: `n`-independent regret bound
  `(\log T + 1)(2 m M - m) r_{\max} + r_{\max} \hat{K}` for `ATP₂`.
* `resourceIndep_expectedOfflineVal_lower_uniform`, `resourceIndep_expectedOfflineVal_lower`:
  `n`-independent `Ω(T^{1 / (1 + α)})` lower bound on `expectedOfflineVal` and fixed-model
  corollary.

## Source correspondence

* Section 4 and Appendix F, Theorem `\ref{TRMain2}` (`\eqref{PR21}`):
  `regret_atp2Policy_le`.
* Section 4 and Appendix G, Theorem `\ref{Main4}` (`\eqref{maineq5}`):
  `resourceIndep_expectedOfflineVal_lower_uniform`, `resourceIndep_expectedOfflineVal_lower`.

## Formalization notes

See `Papers/arxiv-2012.07933/Errata.lean` regarding the required boundary hypotheses `0 < F_i(ωbar)`
for finiteness of `\hat{K}` and nondegeneracy of the asymptotic lower bound.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_07933

/-! ### `n`-independent `O(m log T)` regret bound for `ATP₂` (Theorem `\ref{TRMain2}`) -/

section ATP2Regret

private theorem atp2_bound_I {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hm : 0 < m) (hr_nn : ∀ i, 0 ≤ rVal i) {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    {rem : ℕ} {cState : Fin m → ℝ} (hc0 : ∀ j, 0 ≤ cState j) (hcPos : 0 < ∑ j, cState j)
    (htop : sharedThreshold M rVal (rem + 1) cState < ⊤)
    (hle_ω : (sharedThreshold M rVal (rem + 1) cState).toReal ≤ ωbar / maxReward rVal) :
    ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i)
            (rVal i * (sharedThreshold M rVal (rem + 1) cState).toReal) -
          ProbabilityTheory.cdf (M.sizeLaw i)
            (min (cState (maxCapIndex hm cState))
              (rVal i * (sharedThreshold M rVal (rem + 1) cState).toReal))) ≤
      (typicalM lam gam1 gam2 * maxReward rVal * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) := by
  let j_t := maxCapIndex hm cState
  let a := cState j_t
  let μ := (sharedThreshold M rVal (rem + 1) cState).toReal
  let rMax := maxReward rVal
  have ha_pos : 0 < a := cState_maxCapIndex_pos_of_sum_pos hm hcPos
  have hc_le_ma : ∑ j, cState j ≤ (m : ℝ) * a := sum_le_mul_cState_maxCapIndex hm cState
  have hrem1_pos : (0 : ℝ) < ((rem + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos rem)
  have hinv : sharedIntSize M rVal μ = (∑ j, cState j) / ((rem + 1 : ℕ) : ℝ) :=
    sharedIntSize_sharedThreshold_eq M rVal (Nat.succ_ne_zero rem) hc0 htop
  have hμ_pos : 0 < μ := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    have hdiv : (∑ j, cState j) / ((rem + 1 : ℕ) : ℝ) = 0 := by
      rw [← hinv, ← h0, sharedIntSize_zero]
    exact (div_pos hcPos hrem1_pos).ne' hdiv
  have ⟨i₀, _⟩ := exists_p_pos M
  have hrMax_nn : 0 ≤ rMax := maxReward_nonneg rVal
  have htypM_pos : 0 < typicalM lam gam1 gam2 := zero_lt_one.trans
    (one_lt_typicalM (gam2 := gam2) (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1)
  by_cases hcut : rMax * μ ≤ a
  · have hzero : ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) -
          ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [min_eq_right ((mul_le_mul_of_nonneg_right (le_maxReward rVal i) hμ_pos.le).trans hcut),
          sub_self, mul_zero]
    rw [hzero]
    positivity
  · have ha_lt : a < rMax * μ := not_le.mp hcut
    have hrMax_pos : 0 < rMax := pos_of_mul_pos_left (ha_pos.trans ha_lt) hμ_pos.le
    have hterm : ∀ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) -
          ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ))) ≤
        (typicalM lam gam1 gam2 / μ) * (M.p i * intSize (M.sizeLaw i) (rVal i * μ)) := by
      intro i
      have hsub_le : ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) -
          ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ)) ≤
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) := by
        have := (hTyp i).prob
        linarith [ProbabilityTheory.cdf_nonneg (M.sizeLaw i) (min a (rVal i * μ))]
      have h1 : M.p i * rVal i *
          (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) -
            ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ))) ≤
          M.p i * (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ)) := by
        rw [mul_assoc (M.p i)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub_le (hr_nn i)) (M.p_nonneg i)
      refine h1.trans ?_
      rcases eq_or_lt_of_le (hr_nn i) with hr0 | hri_pos
      · simp [← hr0]
      · have hri_le : rVal i * μ ≤ ωbar := by
          calc rVal i * μ ≤ rMax * (ωbar / rMax) := mul_le_mul (le_maxReward rVal i) hle_ω
                hμ_pos.le hrMax_pos.le
            _ = ωbar := mul_div_cancel₀ ωbar hrMax_pos.ne'
        have hM2 := (hTyp i).mul_cdf_le_typicalM2_mul_integral ⟨mul_pos hri_pos hμ_pos, hri_le⟩
        have hM : (rVal i * μ) * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) ≤
            typicalM lam gam1 gam2 * intSize (M.sizeLaw i) (rVal i * μ) :=
          hM2.trans (mul_le_mul_of_nonneg_right
            (typicalM2_le_typicalM lam gam1 gam2) (intSize_nonneg (M.sizeLaw i) _))
        have hdiv : rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) ≤
            (typicalM lam gam1 gam2 / μ) * intSize (M.sizeLaw i) (rVal i * μ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hμ_pos]
          linarith [show (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ)) * μ =
            (rVal i * μ) * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) by ring]
        calc M.p i * (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ))
            ≤ M.p i * ((typicalM lam gam1 gam2 / μ) * intSize (M.sizeLaw i) (rVal i * μ)) :=
              mul_le_mul_of_nonneg_left hdiv (M.p_nonneg i)
          _ = (typicalM lam gam1 gam2 / μ) * (M.p i * intSize (M.sizeLaw i) (rVal i * μ)) := by
              ring
    have hsum1 := (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [← Finset.mul_sum, ← sharedIntSize_def, hinv])
    calc ∑ i : Fin n, M.p i * rVal i *
          (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ) -
            ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ)))
        ≤ (typicalM lam gam1 gam2 / μ) * ((∑ j, cState j) / ((rem + 1 : ℕ) : ℝ)) := hsum1
      _ ≤ (typicalM lam gam1 gam2 * (rMax / a)) * ((∑ j, cState j) / ((rem + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ htypM_pos.le)
            (div_nonneg hcPos.le hrem1_pos.le)
          rw [inv_eq_one_div, div_le_div_iff₀ hμ_pos ha_pos, one_mul]
          exact ha_lt.le
      _ = (typicalM lam gam1 gam2 * rMax / ((rem + 1 : ℕ) : ℝ)) * ((∑ j, cState j) / a) := by ring
      _ ≤ (typicalM lam gam1 gam2 * rMax / ((rem + 1 : ℕ) : ℝ)) * (m : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((div_le_iff₀ ha_pos).mpr ?_)
            (div_nonneg (mul_nonneg htypM_pos.le hrMax_nn) hrem1_pos.le)
          linarith [hc_le_ma]
      _ = (typicalM lam gam1 gam2 * rMax * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) := by ring

private theorem atp2_bound_II {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hr_nn : ∀ i, 0 ≤ rVal i) {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    {rem : ℕ} (hrem_pos : 0 < rem) {cState : Fin m → ℝ} (hc0 : ∀ j, 0 ≤ cState j)
    (htop_t : sharedThreshold M rVal (rem + 1) cState < ⊤)
    (htop_t1 : sharedThreshold M rVal rem cState < ⊤)
    (hμ1_pos : 0 < (sharedThreshold M rVal rem cState).toReal) :
    (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i)
            (rVal i * (sharedThreshold M rVal (rem + 1) cState).toReal) -
          ProbabilityTheory.cdf (M.sizeLaw i)
            (rVal i * (sharedThreshold M rVal rem cState).toReal)) ≤
      -((∑ j, cState j) /
        ((sharedThreshold M rVal rem cState).toReal * ((rem + 1 : ℕ) : ℝ))) := by
  let μ0 := (sharedThreshold M rVal (rem + 1) cState).toReal
  let μ1 := (sharedThreshold M rVal rem cState).toReal
  have hμ01 : μ0 ≤ μ1 := ENNReal.toReal_mono htop_t1.ne
    (sharedThreshold_anti_rem M rVal hc0 (Nat.le_succ rem))
  have hinv0 := sharedIntSize_sharedThreshold_eq M rVal (Nat.succ_ne_zero rem) hc0 htop_t
  have hinv1 := sharedIntSize_sharedThreshold_eq M rVal hrem_pos.ne' hc0 htop_t1
  have hterm : ∀ i : Fin n,
      M.p i * (intSize (M.sizeLaw i) (rVal i * μ1) - intSize (M.sizeLaw i) (rVal i * μ0)) ≤
        μ1 * (M.p i * rVal i * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0))) := by
    intro i
    have := (hTyp i).prob
    have ha : 0 ≤ rVal i * μ0 := mul_nonneg (hr_nn i) ENNReal.toReal_nonneg
    have hab : rVal i * μ0 ≤ rVal i * μ1 := mul_le_mul_of_nonneg_left hμ01 (hr_nn i)
    have hint_eq : intSize (M.sizeLaw i) (rVal i * μ1) - intSize (M.sizeLaw i) (rVal i * μ0) =
        ∫ u in Set.Ioc (rVal i * μ0) (rVal i * μ1), u ∂(M.sizeLaw i) := by
      have h1 := setIntegral_thresholdFun_diff (M.sizeLaw i)
        (ENNReal.ofReal_le_ofReal hab) ENNReal.ofReal_lt_top
      rw [ENNReal.toReal_ofReal (ha.trans hab), ENNReal.toReal_ofReal ha] at h1
      refine Eq.trans h1.symm (congrArg (fun S ↦ ∫ u in S, u ∂(M.sizeLaw i)) ?_)
      ext u; simp only [Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · intro ⟨h1', h2'⟩
        have hu_pos : 0 < u := ENNReal.ofReal_pos.mp (bot_le.trans_lt h1')
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff hu_pos).mp h1',
          (ENNReal.ofReal_le_ofReal_iff (ha.trans hab)).mp h2'⟩
      · intro ⟨h1', h2'⟩
        exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h1', ENNReal.ofReal_le_ofReal h2'⟩
    have hint_le : ∫ u in Set.Ioc (rVal i * μ0) (rVal i * μ1), u ∂(M.sizeLaw i) ≤
        (rVal i * μ1) * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0)) := by
      have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc (rVal i * μ0) (rVal i * μ1))
          (M.sizeLaw i) := continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ u in Set.Ioc (rVal i * μ0) (rVal i * μ1), u ∂(M.sizeLaw i)
          ≤ ∫ _u in Set.Ioc (rVal i * μ0) (rVal i * μ1), (rVal i * μ1) ∂(M.sizeLaw i) :=
            setIntegral_mono_on hid integrableOn_const measurableSet_Ioc fun _ hu ↦ hu.2
        _ = (rVal i * μ1) * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
              ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub _ hab, mul_comm]
    rw [hint_eq]
    calc M.p i * ∫ u in Set.Ioc (rVal i * μ0) (rVal i * μ1), u ∂(M.sizeLaw i)
        ≤ M.p i * ((rVal i * μ1) * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0))) :=
          mul_le_mul_of_nonneg_left hint_le (M.p_nonneg i)
      _ = μ1 * (M.p i * rVal i * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0))) := by ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hdiff_eq : ∑ i : Fin n, M.p i *
        (intSize (M.sizeLaw i) (rVal i * μ1) - intSize (M.sizeLaw i) (rVal i * μ0)) =
      (∑ j, cState j) / ((rem : ℝ) * ((rem + 1 : ℕ) : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change sharedIntSize M rVal μ1 - sharedIntSize M rVal μ0 = _
    rw [hinv1, hinv0]
    have hr0 : (rem : ℝ) ≠ 0 := (Nat.cast_pos.mpr hrem_pos).ne'
    have hrem1_cast : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := Nat.cast_succ rem
    have hr1 : (rem : ℝ) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg rem) zero_lt_one).ne'
    rw [hrem1_cast]; field_simp; ring
  rw [hdiff_eq, ← Finset.mul_sum] at hsum
  have hdiv : (∑ j, cState j) / (μ1 * (rem : ℝ) * ((rem + 1 : ℕ) : ℝ)) ≤
      ∑ i : Fin n, M.p i * rVal i * (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
        ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0)) := by
    have hmul_eq : (∑ j, cState j) / (μ1 * (rem : ℝ) * ((rem + 1 : ℕ) : ℝ)) =
        ((∑ j, cState j) / ((rem : ℝ) * ((rem + 1 : ℕ) : ℝ))) / μ1 := by
      rw [div_div]; congr 1; ring
    rw [hmul_eq, div_le_iff₀ hμ1_pos]; linarith
  have hneg : -(rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0)) =
      (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0) -
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hneg]
  have hrpos : (0 : ℝ) < rem := Nat.cast_pos.mpr hrem_pos
  calc -(rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) -
          ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0))
      ≤ -(rem : ℝ) * ((∑ j, cState j) / (μ1 * (rem : ℝ) * ((rem + 1 : ℕ) : ℝ))) := by
        nlinarith
    _ = -((∑ j, cState j) / (μ1 * ((rem + 1 : ℕ) : ℝ))) := by
        field_simp [hrpos.ne', hμ1_pos.ne']

private theorem sum_update_sub_eq {m : ℕ} (cState : Fin m → ℝ) (j₀ : Fin m) (w : ℝ) :
    ∑ j : Fin m, Function.update cState j₀ (cState j₀ - w) j = (∑ j : Fin m, cState j) - w := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ cState (Finset.mem_univ j₀), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase j₀, Function.update cState j₀ (cState j₀ - w) j =
      ∑ j ∈ Finset.univ.erase j₀, cState j :=
    Finset.sum_congr rfl fun j hj ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hj) (cState j₀ - w) cState
  rw [hrest]; ring

private theorem atp2_bound_III {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hm : 0 < m) (hr_nn : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    {rem : ℕ} (hrem_pos : 0 < rem) {cState : Fin m → ℝ} (hc0 : ∀ j, 0 ≤ cState j)
    (hcPos : 0 < ∑ j, cState j)
    (htop_t : sharedThreshold M rVal (rem + 1) cState < ⊤)
    (htop_t1 : sharedThreshold M rVal rem cState < ⊤)
    (hμ1_le : (sharedThreshold M rVal rem cState).toReal ≤ ωbar / maxReward rVal) :
    ∑ i : Fin n, M.p i * ∫ w in Set.Ioc 0
        (min (cState (maxCapIndex hm cState))
          (rVal i * (sharedThreshold M rVal (rem + 1) cState).toReal)),
        (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
          (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
            cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
              sharedThreshold M rVal rem
                (Function.update cState (maxCapIndex hm cState)
                  (cState (maxCapIndex hm cState) - w)))) ∂(M.sizeLaw i) ≤
      ((typicalM lam gam1 gam2 - 1) * maxReward rVal * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) +
        (∑ j, cState j) /
          ((sharedThreshold M rVal rem cState).toReal * ((rem + 1 : ℕ) : ℝ)) := by
  let j_t := maxCapIndex hm cState
  let a := cState j_t
  let s := (∑ j, cState j) - a
  let μ0 := (sharedThreshold M rVal (rem + 1) cState).toReal
  let μ1 := (sharedThreshold M rVal rem cState).toReal
  let rMax := maxReward rVal
  let typM := typicalM lam gam1 gam2
  have ha_pos : 0 < a := cState_maxCapIndex_pos_of_sum_pos hm hcPos
  have hs_nn : 0 ≤ s := sub_nonneg.mpr (Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ _))
  have hrem_r : (0 : ℝ) < rem := Nat.cast_pos.mpr hrem_pos
  have hrem1_r : (0 : ℝ) < ((rem + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos rem)
  have hrMax_pos : 0 < rMax := maxReward_pos rVal (let ⟨i, _, hi⟩ := hpos; ⟨i, hi⟩)
  have hμ01 : μ0 ≤ μ1 := ENNReal.toReal_mono htop_t1.ne
    (sharedThreshold_anti_rem M rVal hc0 (Nat.le_succ rem))
  have hinv0 := sharedIntSize_sharedThreshold_eq M rVal (Nat.succ_ne_zero rem) hc0 htop_t
  have hinv1 := sharedIntSize_sharedThreshold_eq M rVal hrem_pos.ne' hc0 htop_t1
  have hμ1_pos : 0 < μ1 := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    dsimp only [μ1] at h0
    have hdiv : (∑ j, cState j) / (rem : ℝ) = 0 := by rw [← hinv1, ← h0, sharedIntSize_zero]
    exact (div_pos hcPos hrem_r).ne' hdiv
  have htop_wt : weightedThreshold M.p rVal M.sizeLaw ((s + a) / (rem : ℝ)) < ⊤ := by
    rw [show s + a = ∑ j, cState j from sub_add_cancel _ _,
      ← sharedThreshold_eq_weightedThreshold M rVal hrem_pos.ne' cState]
    exact htop_t1
  have hbd_wt :
      rMax * (weightedThreshold M.p rVal M.sizeLaw ((s + a) / (rem : ℝ))).toReal ≤ ωbar := by
    rw [show s + a = ∑ j, cState j from sub_add_cancel _ _,
      ← sharedThreshold_eq_weightedThreshold M rVal hrem_pos.ne' cState]
    exact (le_div_iff₀' hrMax_pos).mp hμ1_le
  have ⟨i₀, _⟩ := hpos
  have htypM_sub : 0 ≤ typM - 1 := sub_nonneg.mpr (one_lt_typicalM (gam2 := gam2)
    (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1).le
  have hinner_term : ∀ i : Fin n,
      ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
        (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
          (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
            cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
              sharedThreshold M rVal rem (Function.update cState j_t (a - w)))) ∂(M.sizeLaw i) ≤
      ((typM - 1) / (a * μ1)) * (rMax * μ1) * intSize (M.sizeLaw i) (rVal i * μ0) +
        (1 / μ1) * intSize (M.sizeLaw i) (rVal i * μ0) := by
    intro i
    have := (hTyp i).prob
    let b := min a (rVal i * μ0)
    have hb_nn : 0 ≤ b := le_min ha_pos.le (mul_nonneg (hr_nn i) ENNReal.toReal_nonneg)
    have hpt : ∀ w ∈ Set.Ioc 0 b,
        (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
          (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
            cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
              sharedThreshold M rVal rem (Function.update cState j_t (a - w)))) ≤
        ((typM - 1) * w ^ 2) / (a * μ1) + w / μ1 := by
      intro w hw
      have hw_Icc : w ∈ Set.Icc 0 a := ⟨hw.1.le, hw.2.trans (min_le_left _ _)⟩
      have hws := weighted_secondOrder_sensitivity_bound M.p_nonneg hr_nn hpos hTyp hω
        hrMax_pos (le_maxReward rVal) hs_nn ha_pos hrem_r htop_wt hbd_wt hw_Icc
      rw [show s + a = ∑ j, cState j from sub_add_cancel _ _,
        ← sharedThreshold_eq_weightedThreshold M rVal hrem_pos.ne' cState,
        ← sum_update_sub_eq cState j_t w,
        ← sharedThreshold_eq_weightedThreshold M rVal hrem_pos.ne'
          (Function.update cState j_t (a - w))] at hws
      exact hws
    have hL_meas : Measurable (fun w : ℝ ↦
        (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
          (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
            cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
              sharedThreshold M rVal rem (Function.update cState j_t (a - w))))) := by
      refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        (measurable_const.sub ?_))
      have hupd : Measurable (fun w : ℝ ↦ Function.update cState j_t (a - w)) :=
        Measurable.of_eval fun j ↦ by
          by_cases hj : j = j_t
          · subst hj; simp only [Function.update_self]; exact measurable_const.sub measurable_id
          · simp only [Function.update_of_ne hj]; exact measurable_const
      exact (cdfExt_mono (M.sizeLaw k)).measurable.comp
        (measurable_const.mul ((measurable_sharedThreshold M rVal rem).comp hupd))
    have hL_int : IntegrableOn (fun w : ℝ ↦
        (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
          (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
            cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
              sharedThreshold M rVal rem (Function.update cState j_t (a - w)))))
        (Set.Ioc 0 b) (M.sizeLaw i) := by
      refine (IntegrableOn.of_bound (measure_Ioc_lt_top) hL_meas.aestronglyMeasurable
        ((rem : ℝ) * rMax) (ae_of_all _ fun w ↦ ?_))
      let A : Fin n → ℝ≥0∞ := fun k ↦
        ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState
      let B : Fin n → ℝ≥0∞ := fun k ↦
        ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem (Function.update cState j_t (a - w))
      have habs : ∀ k, |cdfExt (M.sizeLaw k) (A k) - cdfExt (M.sizeLaw k) (B k)| ≤ 1 := fun k ↦ by
        rw [abs_le]
        have h1 := cdfExt_nonneg (M.sizeLaw k) (A k); have h2 := cdfExt_le_one (M.sizeLaw k) (A k)
        have h3 := cdfExt_nonneg (M.sizeLaw k) (B k); have h4 := cdfExt_le_one (M.sizeLaw k) (B k)
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrem_r.le]
      refine mul_le_mul_of_nonneg_left ?_ hrem_r.le
      calc |∑ k : Fin n, M.p k * rVal k * (cdfExt (M.sizeLaw k) (A k) - cdfExt (M.sizeLaw k) (B k))|
          ≤ ∑ k : Fin n, |M.p k * rVal k *
              (cdfExt (M.sizeLaw k) (A k) - cdfExt (M.sizeLaw k) (B k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, M.p k * rMax := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (M.p_nonneg k) (hr_nn k))]
            exact (mul_le_of_le_one_right (mul_nonneg (M.p_nonneg k) (hr_nn k)) (habs k)).trans
              (mul_le_mul_of_nonneg_left (le_maxReward rVal k) (M.p_nonneg k))
        _ = rMax := by rw [← Finset.sum_mul, M.p_sum_eq_one, one_mul]
    have hsq_int : IntegrableOn (fun w : ℝ ↦ w ^ 2) (Set.Ioc 0 b) (M.sizeLaw i) :=
      ((continuous_pow 2).continuousOn.integrableOn_Icc (μ := M.sizeLaw i)).mono_set
        Set.Ioc_subset_Icc_self
    have hid_int : IntegrableOn (fun w : ℝ ↦ w) (Set.Ioc 0 b) (M.sizeLaw i) :=
      integrableOn_id_Ioc (M.sizeLaw i) b
    have hR_int : IntegrableOn (fun w : ℝ ↦ ((typM - 1) * w ^ 2) / (a * μ1) + w / μ1)
        (Set.Ioc 0 b) (M.sizeLaw i) := by
      have heq : (fun w : ℝ ↦ ((typM - 1) * w ^ 2) / (a * μ1) + w / μ1) =
          fun w ↦ ((typM - 1) / (a * μ1)) * w ^ 2 + (1 / μ1) * w := by ext w; ring
      rw [heq]; exact (hsq_int.const_mul _).add (hid_int.const_mul _)
    have hmono1 := setIntegral_mono_on hL_int hR_int measurableSet_Ioc hpt
    have hR_eq : ∫ w in Set.Ioc 0 b, ((typM - 1) * w ^ 2) / (a * μ1) + w / μ1 ∂(M.sizeLaw i) =
        ((typM - 1) / (a * μ1)) * ∫ w in Set.Ioc 0 b, w ^ 2 ∂(M.sizeLaw i) +
          (1 / μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) := by
      rw [show (fun w : ℝ ↦ ((typM - 1) * w ^ 2) / (a * μ1) + w / μ1) =
        fun w ↦ ((typM - 1) / (a * μ1)) * w ^ 2 + (1 / μ1) * w from by ext w; ring,
        integral_add (hsq_int.const_mul _) (hid_int.const_mul _),
        integral_const_mul, integral_const_mul]
    have hsq_le : ∫ w in Set.Ioc 0 b, w ^ 2 ∂(M.sizeLaw i) ≤
        (rMax * μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) := by
      calc ∫ w in Set.Ioc 0 b, w ^ 2 ∂(M.sizeLaw i)
          ≤ ∫ w in Set.Ioc 0 b, (rMax * μ1) * w ∂(M.sizeLaw i) := by
            refine setIntegral_mono_on hsq_int (hid_int.const_mul _) measurableSet_Ioc fun w hw ↦ ?_
            have hb_le : b ≤ rMax * μ1 := (min_le_right _ _).trans
              (mul_le_mul (le_maxReward rVal i) hμ01 ENNReal.toReal_nonneg hrMax_pos.le)
            nlinarith [hw.1, hw.2, hb_le]
        _ = (rMax * μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) := integral_const_mul _ _
    have hid_le : ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) ≤ intSize (M.sizeLaw i) (rVal i * μ0) := by
      change intSize (M.sizeLaw i) b ≤ intSize (M.sizeLaw i) (rVal i * μ0)
      exact intSize_mono (M.sizeLaw i) (min_le_right _ _)
    have hid_nn : 0 ≤ ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) := intSize_nonneg (M.sizeLaw i) b
    rw [hR_eq] at hmono1
    refine hmono1.trans ?_
    have hc1 : 0 ≤ (typM - 1) / (a * μ1) := div_nonneg htypM_sub (mul_pos ha_pos hμ1_pos).le
    have hc2 : 0 ≤ (1 : ℝ) / μ1 := div_nonneg zero_le_one hμ1_pos.le
    calc ((typM - 1) / (a * μ1)) * ∫ w in Set.Ioc 0 b, w ^ 2 ∂(M.sizeLaw i) +
          (1 / μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i)
        ≤ ((typM - 1) / (a * μ1)) * ((rMax * μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i)) +
            (1 / μ1) * ∫ w in Set.Ioc 0 b, w ∂(M.sizeLaw i) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq_le hc1) le_rfl
      _ ≤ ((typM - 1) / (a * μ1)) * ((rMax * μ1) * intSize (M.sizeLaw i) (rVal i * μ0)) +
            (1 / μ1) * intSize (M.sizeLaw i) (rVal i * μ0) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hid_le (mul_nonneg hrMax_pos.le hμ1_pos.le)) hc1)
            (mul_le_mul_of_nonneg_left hid_le hc2)
      _ = ((typM - 1) / (a * μ1)) * (rMax * μ1) * intSize (M.sizeLaw i) (rVal i * μ0) +
            (1 / μ1) * intSize (M.sizeLaw i) (rVal i * μ0) := by ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hinner_term i) (M.p_nonneg i)
  have hsum_eq : ∑ i : Fin n, M.p i *
        (((typM - 1) / (a * μ1)) * (rMax * μ1) * intSize (M.sizeLaw i) (rVal i * μ0) +
          (1 / μ1) * intSize (M.sizeLaw i) (rVal i * μ0)) =
      (((typM - 1) * rMax / a) + 1 / μ1) * sharedIntSize M rVal μ0 := by
    rw [sharedIntSize_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [ha_pos.ne', hμ1_pos.ne']
  rw [hsum_eq, hinv0] at hsum
  have hc_le_ma : ∑ j, cState j ≤ (m : ℝ) * a := sum_le_mul_cState_maxCapIndex hm cState
  refine hsum.trans ?_
  rw [show (((typM - 1) * rMax / a) + 1 / μ1) * ((∑ j, cState j) / ((rem + 1 : ℕ) : ℝ)) =
    ((typM - 1) * rMax / ((rem + 1 : ℕ) : ℝ)) * ((∑ j, cState j) / a) +
      (∑ j, cState j) / (μ1 * ((rem + 1 : ℕ) : ℝ)) by ring]
  refine add_le_add ?_ le_rfl
  rw [show ((typM - 1) * rMax * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) =
    ((typM - 1) * rMax / ((rem + 1 : ℕ) : ℝ)) * (m : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha_pos).mpr (by linarith [hc_le_ma]))
    (div_nonneg (mul_nonneg htypM_sub hrMax_pos.le) hrem1_r.le)

private theorem atp2RegretGap_succ_le {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hm : 0 < m) (hr : IsResourceIndep M rVal) (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    {c : Fin m → ℝ} {rem : ℕ} (hrem : atp2CutIndex M rVal c ωbar ≤ rem)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ dState : Fin m → ℝ, (∀ j, 0 ≤ dState j) → ∑ j, dState j ≤ ∑ j, c j →
      atp2RegretGap M rVal rem dState ≤ B) :
    ∀ cState : Fin m → ℝ, (∀ j, 0 ≤ cState j) → ∑ j, cState j ≤ ∑ j, c j →
      atp2RegretGap M rVal (rem + 1) cState ≤
        B + ((2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal) /
          ((rem + 1 : ℕ) : ℝ) := by
  intro cState hc0 hcSum
  have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
  have ⟨i₀, _⟩ := hpos
  have htypM_gt := one_lt_typicalM (gam2 := gam2)
    (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1
  have hcoeff_nn : 0 ≤ (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal :=
    mul_nonneg (by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, htypM_gt])
      (maxReward_nonneg rVal)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hc0 j) with hsum0 | hcPos
  · have hθ0 : sharedThreshold M rVal (rem + 1) cState = 0 := by
      refine le_antisymm ?_ bot_le
      simpa using sharedThreshold_le_of_le_sharedIntSize M rVal (Nat.succ_ne_zero rem) cState le_rfl
        (by rw [← hsum0, zero_div, sharedIntSize_zero])
    have hprop0 : atp2ProphetTerm M rVal (rem + 1) cState = 0 := by
      simp only [atp2ProphetTerm_def, hθ0, mul_zero]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
        have := (hTyp i).prob
        rw [cdfExt_zero _ (hTyp i).nonpos_zero, mul_zero])
    have hgap0 : atp2RegretGap M rVal (rem + 1) cState ≤ 0 := by
      rw [atp2RegretGap_def, hprop0, zero_sub]
      exact neg_nonpos.mpr (atp2Val_nonneg M rVal (rem + 1) cState)
    exact hgap0.trans (add_nonneg hB_nn (div_nonneg hcoeff_nn (Nat.cast_nonneg _)))
  · have hrem_pos : 0 < rem := by
      have hden := sharedIntSize_cut_pos hr_nn hpos hTyp hω
      have hcut1 : 1 ≤ atp2CutIndex M rVal c ωbar := by
        rw [atp2CutIndex_def]
        exact Nat.ceil_pos.mpr (div_pos (hcPos.trans_le hcSum) hden)
      exact Nat.le_trans hcut1 hrem
    have hμ0_le := sharedThreshold_le_of_cutIndex M rVal hm hr hTyp hω hpos hcSum
      (Nat.succ_pos rem) (hrem.trans (Nat.le_succ rem))
    have hμ1_le := sharedThreshold_le_of_cutIndex M rVal hm hr hTyp hω hpos hcSum
      hrem_pos hrem
    have htop_t := hμ0_le.2; have htop_t1 := hμ1_le.2
    have hμ1_toReal_le : (sharedThreshold M rVal rem cState).toReal ≤ ωbar / maxReward rVal :=
      ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (hTyp i₀).ωbar_pos.le (maxReward_pos rVal (let ⟨i, _, hi⟩ := hpos; ⟨i, hi⟩)).le)
        hμ1_le.1
    have hμ0_toReal_le : (sharedThreshold M rVal (rem + 1) cState).toReal ≤ ωbar / maxReward rVal :=
      ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (hTyp i₀).ωbar_pos.le (maxReward_pos rVal (let ⟨i, _, hi⟩ := hpos; ⟨i, hi⟩)).le)
        hμ0_le.1
    have hinv1 := sharedIntSize_sharedThreshold_eq M rVal hrem_pos.ne' hc0 htop_t1
    have hμ1_pos : 0 < (sharedThreshold M rVal rem cState).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
        have hdiv : (∑ j, cState j) / (rem : ℝ) = 0 := by rw [← hinv1, ← h0, sharedIntSize_zero]
        exact (div_pos hcPos (Nat.cast_pos.mpr hrem_pos)).ne' hdiv
    let j_t := maxCapIndex hm cState
    let a := cState j_t
    let μ0 := (sharedThreshold M rVal (rem + 1) cState).toReal
    let μ1 := (sharedThreshold M rVal rem cState).toReal
    have hcut_eq : ∀ i : Fin n,
        (min (ENNReal.ofReal (cState (maxCapIndex hm cState)))
            (ENNReal.ofReal (rVal i) * sharedThreshold M rVal (rem + 1) cState)).toReal =
          min a (rVal i * μ0) := fun i ↦
      min_ofReal_mul_toReal (hc0 j_t) (hr_nn i) htop_t.ne
    have hbell := atp2Val_succ M rVal hr hm rem (hc0 j_t)
    simp_rw [hcut_eq] at hbell
    let p_stay : ℝ := 1 - ∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i)
      (min a (rVal i * μ0))
    have hp_stay_nn : 0 ≤ p_stay := by
      have hpi : ∀ i : Fin n,
          M.p i * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0)) ≤ M.p i := fun i ↦ by
        have := (hTyp i).prob
        exact mul_le_of_le_one_right (M.p_nonneg i) (ProbabilityTheory.cdf_le_one _ _)
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpi i, M.p_sum_eq_one]
    have hInt_prop : ∀ i : Fin n, IntegrableOn (fun w : ℝ ↦
        atp2ProphetTerm M rVal rem (Function.update cState j_t (a - w)))
        (Set.Ioc 0 (min a (rVal i * μ0))) (M.sizeLaw i) := by
      intro i
      have := (hTyp i).prob
      have hm_p : Measurable (fun w : ℝ ↦
          atp2ProphetTerm M rVal rem (Function.update cState j_t (a - w))) := by
        simp_rw [atp2ProphetTerm_def]
        refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_)
        have hupd : Measurable (fun w : ℝ ↦ Function.update cState j_t (a - w)) :=
          Measurable.of_eval fun j ↦ by
            by_cases hj : j = j_t
            · subst hj; simp only [Function.update_self]; exact measurable_const.sub measurable_id
            · simp only [Function.update_of_ne hj]; exact measurable_const
        exact (cdfExt_mono (M.sizeLaw k)).measurable.comp
          (measurable_const.mul ((measurable_sharedThreshold M rVal rem).comp hupd))
      refine IntegrableOn.of_bound measure_Ioc_lt_top hm_p.aestronglyMeasurable
        ((rem : ℝ) * maxReward rVal) (ae_of_all _ fun w ↦ ?_)
      rw [atp2ProphetTerm_def]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg rem) (Finset.sum_nonneg
        fun k _ ↦ mul_nonneg (mul_nonneg (M.p_nonneg k) (hr_nn k)) (cdfExt_nonneg _ _)))]
      calc (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k * cdfExt (M.sizeLaw k) _
          ≤ (rem : ℝ) * ∑ k : Fin n, M.p k * maxReward rVal :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
              calc M.p k * rVal k * cdfExt (M.sizeLaw k) _
                  ≤ M.p k * rVal k * 1 := mul_le_mul_of_nonneg_left (cdfExt_le_one _ _)
                    (mul_nonneg (M.p_nonneg k) (hr_nn k))
                _ = M.p k * rVal k := mul_one _
                _ ≤ M.p k * maxReward rVal :=
                    mul_le_mul_of_nonneg_left (le_maxReward rVal k) (M.p_nonneg k))
              (Nat.cast_nonneg rem)
        _ = (rem : ℝ) * maxReward rVal := by rw [← Finset.sum_mul, M.p_sum_eq_one, one_mul]
    have hInt_val : ∀ i : Fin n, IntegrableOn (fun w : ℝ ↦
        atp2Val M rVal rem (Function.update cState j_t (a - w)))
        (Set.Ioc 0 (min a (rVal i * μ0))) (M.sizeLaw i) := by
      intro i
      have := (hTyp i).prob
      have hupd : Measurable (fun w : ℝ ↦ Function.update cState j_t (a - w)) :=
        Measurable.of_eval fun j ↦ by
          by_cases hj : j = j_t
          · subst hj; simp only [Function.update_self]; exact measurable_const.sub measurable_id
          · simp only [Function.update_of_ne hj]; exact measurable_const
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((measurable_atp2Val M rVal rem).comp hupd).aestronglyMeasurable
        ((rem : ℝ) * maxReward rVal) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (atp2Val_nonneg M rVal rem _)]
      exact atp2Val_le_mul_maxReward M rVal hr rem _
    have hgap_avg :
        p_stay * atp2RegretGap M rVal rem cState +
          ∑ i : Fin n, M.p i * ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i) ≤ B := by
      have hterm_gap : ∀ i : Fin n,
          ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i) ≤
          B * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0)) := by
        intro i
        have := (hTyp i).prob
        have hle_B : ∀ w ∈ Set.Ioc 0 (min a (rVal i * μ0)),
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ≤ B := fun w hw ↦ by
          refine hB _ (fun j ↦ ?_) ?_
          · by_cases hj : j = j_t
            · subst hj; rw [Function.update_self]; linarith [hw.2, min_le_left a (rVal i * μ0)]
            · rw [Function.update_of_ne hj]; exact hc0 j
          · rw [sum_update_sub_eq]; linarith [hw.1]
        have hInt_gap : IntegrableOn (fun w : ℝ ↦
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)))
            (Set.Ioc 0 (min a (rVal i * μ0))) (M.sizeLaw i) := by
          simp_rw [atp2RegretGap_def]
          exact (hInt_prop i).sub (hInt_val i)
        have hmono := setIntegral_mono_on hInt_gap integrableOn_const measurableSet_Ioc hle_B
        refine hmono.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hb_nn : 0 ≤ min a (rVal i * μ0) :=
          le_min (hc0 j_t) (mul_nonneg (hr_nn i) ENNReal.toReal_nonneg)
        rw [Measure.measureReal_Ioc_eq_cdf_sub _ hb_nn, (hTyp i).cdf_eq_zero_of_nonpos le_rfl,
          sub_zero]
      have hstay_B : p_stay * atp2RegretGap M rVal rem cState ≤ p_stay * B :=
        mul_le_mul_of_nonneg_left (hB cState hc0 hcSum) hp_stay_nn
      calc p_stay * atp2RegretGap M rVal rem cState +
            ∑ i : Fin n, M.p i * ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
              atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i)
          ≤ p_stay * B + ∑ i : Fin n, M.p i * (B * ProbabilityTheory.cdf (M.sizeLaw i)
              (min a (rVal i * μ0))) :=
            add_le_add hstay_B (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hterm_gap i) (M.p_nonneg i))
        _ = B := by
            dsimp only [p_stay]
            rw [show ∑ i : Fin n, M.p i * (B * ProbabilityTheory.cdf (M.sizeLaw i)
                (min a (rVal i * μ0))) =
              B * ∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i)
                (min a (rVal i * μ0)) by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring]
            ring
    have hdecomp : atp2RegretGap M rVal (rem + 1) cState =
        (p_stay * atp2RegretGap M rVal rem cState +
          ∑ i : Fin n, M.p i * ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i)) +
        (∑ i : Fin n, M.p i * rVal i *
          (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0) -
            ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0)))) +
        ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
          (ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0) -
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1))) +
        (∑ i : Fin n, M.p i * ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
          (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
            (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
              cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
                sharedThreshold M rVal rem
                  (Function.update cState j_t (a - w)))) ∂(M.sizeLaw i)) := by
      have hprop0 : atp2ProphetTerm M rVal (rem + 1) cState =
          ((rem : ℝ) + 1) * ∑ i : Fin n, M.p i * rVal i *
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ0) := by
        rw [atp2ProphetTerm_def]; push_cast
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by
          rw [cdfExt_ofReal_mul (hr_nn i) htop_t.ne]
      have hprop1 : atp2ProphetTerm M rVal rem cState =
          (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) := by
        rw [atp2ProphetTerm_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by
          rw [cdfExt_ofReal_mul (hr_nn i) htop_t1.ne]
      have hint_sub : ∀ i : Fin n,
          ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2RegretGap M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i) =
          (∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2ProphetTerm M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i)) -
          ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            atp2Val M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i) := fun i ↦ by
        simp_rw [atp2RegretGap_def]
        exact integral_sub (hInt_prop i) (hInt_val i)
      have hint_diff : ∀ i : Fin n,
          ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
            (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
              (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
                cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
                  sharedThreshold M rVal rem (Function.update cState j_t (a - w)))) ∂(M.sizeLaw i) =
          atp2ProphetTerm M rVal rem cState *
              ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0)) -
            ∫ w in Set.Ioc 0 (min a (rVal i * μ0)),
              atp2ProphetTerm M rVal rem (Function.update cState j_t (a - w)) ∂(M.sizeLaw i) := by
        intro i
        have := (hTyp i).prob
        have heq_fn : (fun w : ℝ ↦ (rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
              (cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) * sharedThreshold M rVal rem cState) -
                cdfExt (M.sizeLaw k) (ENNReal.ofReal (rVal k) *
                  sharedThreshold M rVal rem (Function.update cState j_t (a - w))))) =
            fun w ↦ atp2ProphetTerm M rVal rem cState -
              atp2ProphetTerm M rVal rem (Function.update cState j_t (a - w)) := by
          ext w; simp only [atp2ProphetTerm_def, mul_sub, Finset.sum_sub_distrib]
        rw [heq_fn, integral_sub integrableOn_const (hInt_prop i), setIntegral_const, smul_eq_mul]
        have hb_nn : 0 ≤ min a (rVal i * μ0) :=
          le_min (hc0 j_t) (mul_nonneg (hr_nn i) ENNReal.toReal_nonneg)
        rw [Measure.measureReal_Ioc_eq_cdf_sub _ hb_nn, (hTyp i).cdf_eq_zero_of_nonpos le_rfl,
          sub_zero, mul_comm]
      rw [atp2RegretGap_def, hbell, hprop0]
      simp_rw [hint_sub, hint_diff, hprop1]
      have hstay_mul :
          p_stay * ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
              ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1) - atp2Val M rVal rem cState) =
            ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
              ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1)) -
            (∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0))) *
              ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
                ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1)) -
            p_stay * atp2Val M rVal rem cState := by
        dsimp only [p_stay]; ring
      have hprop_sum :
          ∑ i : Fin n, M.p i * (((rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
                ProbabilityTheory.cdf (M.sizeLaw k) (rVal k * μ1)) *
              ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0))) =
            (∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0))) *
              ((rem : ℝ) * ∑ k : Fin n, M.p k * rVal k *
                ProbabilityTheory.cdf (M.sizeLaw k) (rVal k * μ1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add]
      rw [show p_stay * atp2RegretGap M rVal rem cState =
        ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1)) -
          (∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0))) *
            ((rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
              ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μ1)) -
          p_stay * atp2Val M rVal rem cState by rw [atp2RegretGap_def, hprop1]; exact hstay_mul,
        hprop_sum]
      have hcancel :
          ∑ i : Fin n, M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0)) -
            ∑ i : Fin n, M.p i * (rVal i *
              ProbabilityTheory.cdf (M.sizeLaw i) (min a (rVal i * μ0))) = 0 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun i _ ↦ by ring
      rw [Finset.sum_add_distrib]
      dsimp only [p_stay, j_t, a]
      linarith [hcancel]
    have hI := atp2_bound_I M rVal hm hr_nn hTyp hc0 hcPos htop_t hμ0_toReal_le
    have hII := atp2_bound_II M rVal hr_nn hTyp hrem_pos hc0 htop_t htop_t1 hμ1_pos
    have hIII := atp2_bound_III M rVal hm hr_nn hpos hTyp hω hrem_pos hc0 hcPos htop_t htop_t1
      hμ1_toReal_le
    rw [hdecomp]
    have hsum_bd :
        (typicalM lam gam1 gam2 * maxReward rVal * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) +
          (-((∑ j, cState j) / (μ1 * ((rem + 1 : ℕ) : ℝ)))) +
          (((typicalM lam gam1 gam2 - 1) * maxReward rVal * (m : ℝ)) / ((rem + 1 : ℕ) : ℝ) +
            (∑ j, cState j) / (μ1 * ((rem + 1 : ℕ) : ℝ))) =
        ((2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal) /
          ((rem + 1 : ℕ) : ℝ) := by ring
    linarith

private theorem atp2RegretGap_le {m n T : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hr : IsResourceIndep M rVal) {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) (hm : 0 < m)
    (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i) :
    atp2RegretGap M rVal T c ≤
      (Real.log T + 1) * (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) *
          maxReward rVal +
        maxReward rVal * (atp2CutIndex M rVal c ωbar : ℝ) := by
  have ⟨i₀, _⟩ := exists_p_pos M
  have htypM_gt := one_lt_typicalM (gam2 := gam2)
    (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1
  let K := atp2CutIndex M rVal c ωbar
  let C : ℝ := (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal
  have hC_nn : 0 ≤ C :=
    mul_nonneg (by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, htypM_gt])
      (maxReward_nonneg rVal)
  have hlog_nn : 0 ≤ Real.log T + 1 := by
    by_cases hT0 : T = 0
    · subst hT0; simp
    · linarith [Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hT0))]
  by_cases hTK : T ≤ K
  · calc atp2RegretGap M rVal T c
        ≤ (T : ℝ) * maxReward rVal := atp2RegretGap_le_mul_maxReward M rVal hr hm T c
      _ ≤ (K : ℝ) * maxReward rVal :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hTK) (maxReward_nonneg rVal)
      _ = maxReward rVal * (K : ℝ) := mul_comm _ _
      _ ≤ (Real.log T + 1) * C + maxReward rVal * (K : ℝ) :=
          le_add_of_nonneg_left (mul_nonneg hlog_nn hC_nn)
      _ = _ := by dsimp only [C]; ring
  · have hKT : K ≤ T := (not_le.mp hTK).le
    have hind : ∀ k : ℕ, ∀ cState : Fin m → ℝ, (∀ j, 0 ≤ cState j) →
        ∑ j, cState j ≤ ∑ j, c j →
        atp2RegretGap M rVal (K + k) cState ≤
          maxReward rVal * (K : ℝ) +
            C * ∑ s ∈ Finset.Ico K (K + k), (1 : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro cState _ _
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
        exact (atp2RegretGap_le_mul_maxReward M rVal hr hm K cState).trans_eq (mul_comm _ _)
      | succ k ih =>
        have hB_nn : 0 ≤ maxReward rVal * (K : ℝ) +
            C * ∑ s ∈ Finset.Ico K (K + k), (1 : ℝ) / ((s + 1 : ℕ) : ℝ) :=
          add_nonneg (mul_nonneg (maxReward_nonneg rVal) (Nat.cast_nonneg K))
            (mul_nonneg hC_nn (Finset.sum_nonneg fun s _ ↦ by positivity))
        have hstep := atp2RegretGap_succ_le M rVal hm hr hpos hTyp hω
          (Nat.le_add_right K k) hB_nn ih
        intro cState hc0 hcSum
        refine (hstep cState hc0 hcSum).trans_eq ?_
        rw [← add_assoc (K : ℕ) k 1, Finset.sum_Ico_succ_top (Nat.le_add_right K k)]
        ring
    have hharm : ∑ s ∈ Finset.Ico K T, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ Real.log T + 1 := by
      calc ∑ s ∈ Finset.Ico K T, (1 : ℝ) / ((s + 1 : ℕ) : ℝ)
          ≤ ∑ s ∈ Finset.range T, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
              (fun _ _ _ ↦ by positivity)
        _ = (harmonic T : ℝ) := by
            rw [harmonic, Rat.cast_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by push_cast; simp [one_div]
        _ ≤ 1 + Real.log T := harmonic_le_one_add_log T
        _ = Real.log T + 1 := add_comm _ _
    have hspec := hind (T - K) c hc le_rfl
    rw [Nat.add_sub_of_le hKT] at hspec
    calc atp2RegretGap M rVal T c
        ≤ maxReward rVal * (K : ℝ) +
            C * ∑ s ∈ Finset.Ico K T, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) := hspec
      _ ≤ maxReward rVal * (K : ℝ) + C * (Real.log T + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hharm hC_nn)
      _ = _ := by dsimp only [C]; ring

/-- In the resource-independent setting under typical-class regularity and `0 < F_i(\bar{\omega})`,
`ATP₂` achieves `O(m \log T)` regret with zero dependence on `n`. -/
theorem regret_atp2Policy_le {m n T : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hr : IsResourceIndep M rVal) {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) :
    regret M.arrivalMeasure c (atp2Policy M rVal T c) ≤
      (Real.log T + 1) * (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) *
          maxReward rVal +
        maxReward rVal * (atp2CutIndex M rVal c ωbar : ℝ) := by
  have ⟨i₀, _⟩ := exists_p_pos M
  have htypM_gt := one_lt_typicalM (gam2 := gam2)
    (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1
  have hcoeff_nn : 0 ≤ (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal :=
    mul_nonneg (by nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, htypM_gt])
      (maxReward_nonneg rVal)
  have hlog_nn : 0 ≤ Real.log T + 1 := by
    by_cases hT0 : T = 0
    · subst hT0; simp
    · linarith [Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hT0))]
  have hrhs_nn : 0 ≤ (Real.log T + 1) *
      (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * maxReward rVal +
      maxReward rVal * (atp2CutIndex M rVal c ωbar : ℝ) := by
    rw [mul_assoc]
    exact add_nonneg (mul_nonneg hlog_nn hcoeff_nn)
      (mul_nonneg (maxReward_nonneg rVal) (Nat.cast_nonneg _))
  by_cases hm : 0 < m
  · have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
    by_cases hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i
    · have hreg_gap : regret M.arrivalMeasure c (atp2Policy M rVal T c) ≤
          atp2RegretGap M rVal T c := by
        rw [regret_def, atp2RegretGap_def, atp2Val_def, atp2ProphetTerm_def]
        exact sub_le_sub_right (expectedOfflineVal_le_resourceIndep_bound M rVal hr c hc T) _
      exact hreg_gap.trans (atp2RegretGap_le M rVal hr hTyp hω hc hm hpos)
    · have hzero : ∀ i : Fin n, M.p i * rVal i = 0 := fun i ↦ by
        rcases eq_or_lt_of_le (M.p_nonneg i) with hp0 | hp_pos
        · simp [← hp0]
        · rcases eq_or_lt_of_le (hr_nn i) with hr0 | hr_pos
          · simp [← hr0]
          · exact absurd ⟨i, hp_pos, hr_pos⟩ hpos
      have hoff_le : expectedOfflineVal M.arrivalMeasure c T ≤ 0 := by
        refine (expectedOfflineVal_le_resourceIndep_bound M rVal hr c hc T).trans_eq ?_
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_mul])
      have hreg_le : regret M.arrivalMeasure c (atp2Policy M rVal T c) ≤ 0 := by
        rw [regret_def, ← atp2Val_def]
        linarith [atp2Val_nonneg M rVal T c]
      exact hreg_le.trans hrhs_nn
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
    have hreg_le : regret M.arrivalMeasure c (atp2Policy M rVal T c) ≤ 0 := by
      rw [regret_def, expectedOfflineVal_eq_zero_of_isEmpty M hc (Or.inl rfl), ← atp2Val_def]
      linarith [atp2Val_nonneg M rVal T c]
    exact hreg_le.trans hrhs_nn

end ATP2Regret

/-! ### `n`-independent `\Omega(T^{1 / (1 + \alpha)})` lower bound (Theorem `\ref{Main4}`) -/

section ResourceIndepLower

private theorem typical_alpha_pos {lam gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam2 : 1 < gam2) : 0 < -Real.log gam2 / Real.log lam :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos hgam2)) (Real.log_neg hlam0 hlam1)

private theorem lam_rpow_alpha_eq {lam gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam2 : 1 < gam2) : lam ^ (-Real.log gam2 / Real.log lam) = gam2⁻¹ := by
  have hlog : Real.log lam ≠ 0 := (Real.log_neg hlam0 hlam1).ne
  rw [Real.rpow_def_of_pos hlam0, mul_div_cancel₀ _ hlog, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hgam2)]

private theorem intSize_sub_eq_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    intSize μ b - intSize μ a = ∫ u in Set.Ioc a b, u ∂μ := by
  have h1 := setIntegral_thresholdFun_diff μ (ENNReal.ofReal_le_ofReal hab) ENNReal.ofReal_lt_top
  rw [ENNReal.toReal_ofReal (ha.trans hab), ENNReal.toReal_ofReal ha] at h1
  refine Eq.trans h1.symm (congrArg (fun S ↦ ∫ u in S, u ∂μ) ?_)
  ext u; simp only [Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · intro ⟨h1', h2'⟩
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (bot_le.trans_lt h1'))).mp h1',
      (ENNReal.ofReal_le_ofReal_iff (ha.trans hab)).mp h2'⟩
  · intro ⟨h1', h2'⟩
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h1', ENNReal.ofReal_le_ofReal h2'⟩

private theorem intSize_dyadic_tail_lower {μ : Measure ℝ} {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (h : IsTypicalClass μ f ωbar lam gam1 gam2) {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) (l : ℕ) :
    w * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) *
        ProbabilityTheory.cdf μ w ≤
      intSize μ (w * lam ^ l) := by
  have := h.prob
  have hgam2_gt : 1 < gam2 := h.one_lt_gam1.trans h.gam1_lt_gam2
  have hgam2_pos : 0 < gam2 := zero_lt_one.trans hgam2_gt
  have hlam_nn : 0 ≤ lam := h.lam_pos.le
  have hcdf_iter : ∀ u ∈ Set.Ioc 0 ωbar, ∀ k : ℕ,
      ProbabilityTheory.cdf μ u ≤ gam2 ^ k * ProbabilityTheory.cdf μ (u * lam ^ k) := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mem : u * lam ^ k ∈ Set.Ioc 0 ωbar := ⟨mul_pos hu.1 (pow_pos h.lam_pos k),
        (mul_le_of_le_one_right hu.1.le (pow_le_one₀ hlam_nn h.lam_lt_one.le)).trans hu.2⟩
      have hbz := (h.behavior_at_zero_Ioc (u * lam ^ k) hk_mem).2
      rw [show lam * (u * lam ^ k) = u * lam ^ (k + 1) by rw [pow_succ]; ring] at hbz
      calc ProbabilityTheory.cdf μ u
          ≤ gam2 ^ k * ProbabilityTheory.cdf μ (u * lam ^ k) := ih
        _ ≤ gam2 ^ k * (gam2 * ProbabilityTheory.cdf μ (u * lam ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hbz (pow_nonneg hgam2_pos.le k)
        _ = gam2 ^ (k + 1) * ProbabilityTheory.cdf μ (u * lam ^ (k + 1)) := by
            rw [pow_succ]; ring
  let a : ℕ → ℝ := fun k ↦ w * lam ^ (l + k)
  have ha_mem : ∀ k, a k ∈ Set.Ioc 0 ωbar := fun k ↦ ⟨mul_pos hw.1 (pow_pos h.lam_pos _),
    (mul_le_of_le_one_right hw.1.le (pow_le_one₀ hlam_nn h.lam_lt_one.le)).trans hw.2⟩
  have ha_succ_le : ∀ k, a (k + 1) ≤ a k := fun k ↦ by
    dsimp only [a]; rw [← add_assoc, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hlam_nn _) h.lam_lt_one.le)
      hw.1.le
  let C : ℝ := w * (gam1 - 1) * (lam / gam2) ^ (l + 1) * ProbabilityTheory.cdf μ w
  have hstep : ∀ k : ℕ, C * (lam / gam2) ^ k ≤ intSize μ (a k) - intSize μ (a (k + 1)) := by
    intro k
    rw [intSize_sub_eq_Ioc (ha_mem (k + 1)).1.le (ha_succ_le k)]
    have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc (a (k + 1)) (a k)) μ :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hlow_int : a (k + 1) *
          (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1))) ≤
        ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ := by
      calc a (k + 1) * (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)))
          = ∫ _u in Set.Ioc (a (k + 1)) (a k), a (k + 1) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub _ (ha_succ_le k),
              mul_comm]
        _ ≤ ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ :=
            setIntegral_mono_on integrableOn_const hid measurableSet_Ioc fun _ hu ↦ hu.1.le
    have hbz1 := (h.behavior_at_zero_Ioc (a k) (ha_mem k)).1
    rw [show lam * a k = a (k + 1) by dsimp only [a]; rw [← add_assoc, pow_succ]; ring] at hbz1
    have hcdf_k := hcdf_iter w hw (l + k + 1)
    have hpow_g2 : 0 < gam2 ^ (l + k + 1) := pow_pos hgam2_pos _
    have hcdf_div : ProbabilityTheory.cdf μ w / gam2 ^ (l + k + 1) ≤
        ProbabilityTheory.cdf μ (a (k + 1)) := by
      dsimp only [a]; rw [div_le_iff₀' hpow_g2, ← add_assoc]; linarith
    have hdiff_ge : (gam1 - 1) * (ProbabilityTheory.cdf μ w / gam2 ^ (l + k + 1)) ≤
        ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)) := by
      have h1 : (gam1 - 1) * ProbabilityTheory.cdf μ (a (k + 1)) ≤
          ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)) := by linarith
      exact (mul_le_mul_of_nonneg_left hcdf_div (sub_nonneg.mpr h.one_lt_gam1.le)).trans h1
    have hpow_mul := mul_le_mul_of_nonneg_left hdiff_ge (ha_mem (k + 1)).1.le
    refine (le_trans ?_ (hpow_mul.trans hlow_int))
    dsimp only [C, a]; rw [div_pow, div_pow, show l + k + 1 = (l + 1) + k by ring, pow_add,
      pow_add (gam2 : ℝ)]
    ring_nf; exact le_rfl
  have hfin : ∀ N : ℕ, C * ((1 - (lam / gam2) ^ N) / (1 - lam / gam2)) ≤ intSize μ (w * lam ^ l) :=
    fun N ↦ by
      have hsum_le : ∑ k ∈ Finset.range N, C * (lam / gam2) ^ k ≤
          ∑ k ∈ Finset.range N, (intSize μ (a k) - intSize μ (a (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      rw [← Finset.mul_sum,
        geom_sum_eq (div_lt_one hgam2_pos |>.mpr (h.lam_lt_one.trans hgam2_gt)).ne,
        Finset.sum_range_sub' (fun k ↦ intSize μ (a k)) N,
        show ((lam / gam2) ^ N - 1) / (lam / gam2 - 1) =
          (1 - (lam / gam2) ^ N) / (1 - lam / gam2) by rw [← neg_div_neg_eq]; ring] at hsum_le
      have ha0 : a 0 = w * lam ^ l := by simp [a]
      rw [ha0] at hsum_le
      linarith [intSize_nonneg μ (a N)]
  have hratio_lt : lam / gam2 < 1 := (div_lt_one hgam2_pos).mpr (h.lam_lt_one.trans hgam2_gt)
  have htend : Tendsto (fun N : ℕ ↦ C * ((1 - (lam / gam2) ^ N) / (1 - lam / gam2)))
      atTop (𝓝 (C * ((1 - 0) / (1 - lam / gam2)))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hlam_nn hgam2_pos.le) hratio_lt)).div_const _)
  have hlim := le_of_tendsto htend (Eventually.of_forall hfin)
  refine le_trans ?_ hlim
  have hden : gam2 - lam ≠ 0 := sub_ne_zero.mpr (h.lam_lt_one.trans hgam2_gt).ne'
  have h1 : 1 - lam / gam2 ≠ 0 := sub_ne_zero.mpr hratio_lt.ne'
  dsimp only [C]; rw [sub_zero, one_div]; field_simp [hgam2_pos.ne', hden, h1]
  ring_nf; exact le_rfl

private theorem atp2ProphetTerm_lower_uniform {m n : ℕ} (hm : 0 < m) (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (hr : IsResourceIndep M rVal) {f : Fin n → ℝ → ℝ}
    {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i) {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hcPos : 0 < ∑ j, c j) {T : ℕ} (hT : atp2CutIndex M rVal c ωbar ≤ T) :
    let α := -Real.log gam2 / Real.log lam
    let rMax := maxReward rVal
    let B := ωbar / rMax
    let K' := max (atp2CutIndex M rVal c ωbar : ℝ) 1
    ((typicalM1 lam gam1 gam2 * lam * ∑ j, c j) / B) *
        (((gam2 - lam) / ((gam1 - 1) * lam)) * K') ^ (-(1 / (1 + α))) *
        (T : ℝ) ^ (1 / (1 + α)) ≤
      atp2ProphetTerm M rVal T c := by
  intro α rMax B K'
  have ⟨i₀, hi₀_p, hi₀_r⟩ := hpos
  have htyp0 := hTyp i₀
  have hlam0 := htyp0.lam_pos; have hlam1 := htyp0.lam_lt_one
  have hgam1 := htyp0.one_lt_gam1; have hgam2 := hgam1.trans htyp0.gam1_lt_gam2
  have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
  have hrMax_pos : 0 < rMax := maxReward_pos rVal ⟨i₀, hi₀_r⟩
  have hB_pos : 0 < B := div_pos htyp0.ωbar_pos hrMax_pos
  have hden_pos := sharedIntSize_cut_pos hr_nn hpos hTyp hω
  have hK_ge1 : 1 ≤ atp2CutIndex M rVal c ωbar := by
    rw [atp2CutIndex_def]; exact Nat.ceil_pos.mpr (div_pos hcPos hden_pos)
  have hT_pos : 0 < T := Nat.le_trans hK_ge1 hT
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hμ_le := sharedThreshold_le_of_cutIndex M rVal hm hr hTyp hω hpos le_rfl hT_pos hT
  let μT := (sharedThreshold M rVal T c).toReal
  have hinvT := sharedIntSize_sharedThreshold_eq M rVal hT_pos.ne' hc hμ_le.2
  have hμT_pos : 0 < μT := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    dsimp only [μT] at h0
    have hdiv : (∑ j, c j) / (T : ℝ) = 0 := by rw [← hinvT, ← h0, sharedIntSize_zero]
    exact (div_pos hcPos hT_r).ne' hdiv
  have hμT_le_B : μT ≤ B := ENNReal.toReal_le_of_le_ofReal hB_pos.le hμ_le.1
  have hlog_lam_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  let l : ℕ := Nat.floor (Real.log (μT / B) / Real.log lam) + 1
  have hlog_ratio_nn : 0 ≤ Real.log (μT / B) / Real.log lam :=
    div_nonneg_of_nonpos
      (Real.log_nonpos (div_pos hμT_pos hB_pos).le ((div_le_one hB_pos).mpr hμT_le_B))
      hlog_lam_neg.le
  have hl_ge : (l : ℝ) - 1 ≤ Real.log (μT / B) / Real.log lam := by
    dsimp only [l]; push_cast; linarith [Nat.floor_le hlog_ratio_nn]
  have hl_lt : Real.log (μT / B) / Real.log lam < (l : ℝ) := by
    dsimp only [l]; push_cast; exact Nat.lt_floor_add_one _
  have hlam_l_le : lam ^ l * B ≤ μT := by
    have h1 : (l : ℝ) * Real.log lam < Real.log (μT / B) := by
      have := mul_lt_mul_of_neg_right hl_lt hlog_lam_neg
      rwa [div_mul_cancel₀ _ hlog_lam_neg.ne] at this
    have h2 : lam ^ l ≤ μT / B := by
      rw [← Real.exp_log hlam0, ← Real.exp_nat_mul, ← Real.exp_log (div_pos hμT_pos hB_pos)]
      exact (Real.exp_lt_exp.mpr h1).le
    exact (le_div_iff₀ hB_pos).mp h2
  have hμT_le_lam_l1 : μT ≤ lam ^ l * B / lam := by
    have h1 : Real.log (μT / B) ≤ ((l : ℝ) - 1) * Real.log lam := by
      have := mul_le_mul_of_nonpos_right hl_ge hlog_lam_neg.le
      rwa [div_mul_cancel₀ _ hlog_lam_neg.ne] at this
    have h2 : μT / B ≤ lam ^ (l - 1) := by
      rw [← Real.exp_log (div_pos hμT_pos hB_pos), ← Real.exp_log hlam0, ← Real.exp_nat_mul]
      have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le _)
        rw [Nat.cast_sub hl1, Nat.cast_one]
      rw [hcast]
      exact Real.exp_le_exp.mpr h1
    have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le _)
    have hpow_eq : lam ^ (l - 1) = lam ^ l / lam := by
      conv_rhs => rw [← Nat.sub_add_cancel hl1, pow_succ, mul_div_cancel_right₀ _ hlam0.ne']
    rw [hpow_eq] at h2
    calc μT ≤ (lam ^ l / lam) * B := (div_le_iff₀ hB_pos).mp h2
      _ = lam ^ l * B / lam := by ring
  let S_B := ∑ i : Fin n, M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * B)
  have hSB_ge : sharedIntSize M rVal B ≤ B * S_B := by
    rw [sharedIntSize_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := (hTyp i).prob
    have h1 := intSize_le_mul_cdf (M.sizeLaw i) (mul_nonneg (hr_nn i) hB_pos.le)
    calc M.p i * intSize (M.sizeLaw i) (rVal i * B)
        ≤ M.p i * (rVal i * B * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * B)) :=
          mul_le_mul_of_nonneg_left h1 (M.p_nonneg i)
      _ = B * (M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * B)) := by ring
  have hSB_pos : 0 < S_B := pos_of_mul_pos_right (hden_pos.trans_le hSB_ge) hB_pos.le
  have hK_bd : (∑ j, c j) / (B * S_B) ≤ K' := by
    have hceil : (∑ j, c j) / sharedIntSize M rVal B ≤ (atp2CutIndex M rVal c ωbar : ℝ) := by
      simpa only [atp2CutIndex_def, ← sharedIntSize_def] using
        Nat.le_ceil ((∑ j, c j) / sharedIntSize M rVal B)
    exact ((div_le_div_of_nonneg_left hcPos.le hden_pos hSB_ge).trans hceil).trans
      (le_max_left _ _)
  have htail : B * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) * S_B ≤
      (∑ j, c j) / (T : ℝ) := by
    rw [← hinvT, sharedIntSize_def]
    dsimp only [S_B]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hr_nn i) with hr0 | hri_pos
    · simp [← hr0]
    · have hw_mem : rVal i * B ∈ Set.Ioc 0 ωbar := ⟨mul_pos hri_pos hB_pos, by
        calc rVal i * B ≤ rMax * (ωbar / rMax) := mul_le_mul_of_nonneg_right (le_maxReward rVal i)
              hB_pos.le
          _ = ωbar := mul_div_cancel₀ ωbar hrMax_pos.ne'⟩
      have hdy := intSize_dyadic_tail_lower (hTyp i) hw_mem l
      have hmono := intSize_mono (M.sizeLaw i)
        (show rVal i * B * lam ^ l ≤ rVal i * μT by
          calc rVal i * B * lam ^ l = rVal i * (lam ^ l * B) := by ring
            _ ≤ rVal i * μT := mul_le_mul_of_nonneg_left hlam_l_le hri_pos.le)
      calc B * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) *
            (M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * B))
          = M.p i * (rVal i * B * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) *
              ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * B)) := by ring
        _ ≤ M.p i * intSize (M.sizeLaw i) (rVal i * μT) :=
            mul_le_mul_of_nonneg_left (hdy.trans hmono) (M.p_nonneg i)
  let Q := ((∑ j, c j) * (gam2 - lam)) / (B * (gam1 - 1) * lam * S_B)
  have hQ_pos : 0 < Q := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    positivity
  have hQ_le : Q ≤ ((gam2 - lam) / ((gam1 - 1) * lam)) * K' := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    calc Q = ((gam2 - lam) / ((gam1 - 1) * lam)) * ((∑ j, c j) / (B * S_B)) := by
          dsimp only [Q]; field_simp
      _ ≤ ((gam2 - lam) / ((gam1 - 1) * lam)) * K' :=
          mul_le_mul_of_nonneg_left hK_bd (by positivity)
  have hlam_gam2_pow : (lam / gam2) ^ l ≤ Q / (T : ℝ) := by
    have hpow1 : (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) =
        (lam / gam2) ^ l * (lam / (gam2 - lam)) := by
      rw [pow_succ]; field_simp [(sub_ne_zero.mpr (hlam1.trans hgam2).ne'),
        (zero_lt_one.trans hgam2).ne']
    rw [show B * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) * S_B =
      B * (gam1 - 1) * ((lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam))) * S_B by ring,
      hpow1] at htail
    have hden_pos1 : 0 < B * (gam1 - 1) * lam * S_B := by
      have : 0 < gam1 - 1 := sub_pos.mpr hgam1; positivity
    have hden_pos2 : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    rw [le_div_iff₀ hT_r, le_div_iff₀' hden_pos1]
    calc B * (gam1 - 1) * lam * S_B * ((lam / gam2) ^ l * (T : ℝ))
        = (T : ℝ) * ((gam2 - lam) *
            (B * (gam1 - 1) * ((lam / gam2) ^ l * (lam / (gam2 - lam))) * S_B)) := by
          field_simp [hden_pos2.ne']
      _ ≤ (T : ℝ) * ((gam2 - lam) * ((∑ j, c j) / (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hden_pos2.le) hT_r.le
      _ = (∑ j, c j) * (gam2 - lam) := by field_simp [hT_r.ne']
  have hα_pos : 0 < α := typical_alpha_pos hlam0 hlam1 hgam2
  have h1α_pos : 0 < 1 + α := by linarith
  have hlam_rpow : lam / gam2 = lam ^ (1 + α) := by
    rw [Real.rpow_add hlam0, Real.rpow_one, lam_rpow_alpha_eq hlam0 hlam1 hgam2, div_eq_mul_inv]
  have hpow_rpow : (lam ^ l) ^ (1 + α) ≤ Q / (T : ℝ) := by
    calc (lam ^ l) ^ (1 + α) = (lam ^ (l : ℝ)) ^ (1 + α) := by rw [Real.rpow_natCast]
      _ = lam ^ ((l : ℝ) * (1 + α)) := (Real.rpow_mul hlam0.le _ _).symm
      _ = (lam ^ (1 + α)) ^ (l : ℝ) := by rw [mul_comm, Real.rpow_mul hlam0.le]
      _ = (lam / gam2) ^ l := by rw [← hlam_rpow, Real.rpow_natCast]
      _ ≤ Q / (T : ℝ) := hlam_gam2_pow
  have hlam_l_rpow : lam ^ l ≤ (Q / (T : ℝ)) ^ (1 / (1 + α)) := by
    have h := Real.rpow_le_rpow (pow_pos hlam0 l |>.le |> fun _ ↦ Real.rpow_nonneg
      (pow_pos hlam0 l).le _) hpow_rpow (one_div_pos.mpr h1α_pos).le
    rwa [← Real.rpow_mul (pow_pos hlam0 l).le, mul_one_div_cancel h1α_pos.ne',
      Real.rpow_one] at h
  have hinv_lam_l : (Q / (T : ℝ)) ^ (-(1 / (1 + α))) ≤ (lam ^ l)⁻¹ := by
    rw [Real.rpow_neg (div_pos hQ_pos hT_r).le]
    exact (inv_anti₀ (pow_pos hlam0 l) hlam_l_rpow)
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK'_const_pos : 0 < ((gam2 - lam) / ((gam1 - 1) * lam)) * K' := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    positivity
  have hQ_rpow_ge : (((gam2 - lam) / ((gam1 - 1) * lam)) * K') ^ (-(1 / (1 + α))) *
        (T : ℝ) ^ (1 / (1 + α)) ≤
      (lam ^ l)⁻¹ := by
    have hneg_le : (((gam2 - lam) / ((gam1 - 1) * lam)) * K') ^ (-(1 / (1 + α))) ≤
        Q ^ (-(1 / (1 + α))) := by
      rw [Real.rpow_neg hK'_const_pos.le, Real.rpow_neg hQ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hQ_pos _) (Real.rpow_le_rpow hQ_pos.le hQ_le
        (one_div_pos.mpr h1α_pos).le)
    have hsplit_QT : (Q / (T : ℝ)) ^ (-(1 / (1 + α))) =
        Q ^ (-(1 / (1 + α))) * (T : ℝ) ^ (1 / (1 + α)) := by
      rw [Real.rpow_neg (div_pos hQ_pos hT_r).le, Real.div_rpow hQ_pos.le hT_r.le,
        Real.rpow_neg hQ_pos.le]
      field_simp [(Real.rpow_pos_of_pos hQ_pos _).ne', (Real.rpow_pos_of_pos hT_r _).ne']
    calc (((gam2 - lam) / ((gam1 - 1) * lam)) * K') ^ (-(1 / (1 + α))) *
          (T : ℝ) ^ (1 / (1 + α))
        ≤ Q ^ (-(1 / (1 + α))) * (T : ℝ) ^ (1 / (1 + α)) :=
          mul_le_mul_of_nonneg_right hneg_le (Real.rpow_nonneg hT_r.le _)
      _ = (Q / (T : ℝ)) ^ (-(1 / (1 + α))) := hsplit_QT.symm
      _ ≤ (lam ^ l)⁻¹ := hinv_lam_l
  have hM1_le : typicalM1 lam gam1 gam2 * ((∑ j, c j) / (T : ℝ)) ≤
      μT * ∑ i : Fin n, M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT) := by
    rw [← hinvT, sharedIntSize_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hr_nn i) with hr0 | hri_pos
    · simp [← hr0, intSize_of_nonpos]
    · have hri_mem : rVal i * μT ∈ Set.Ioc 0 ωbar := ⟨mul_pos hri_pos hμT_pos, by
        calc rVal i * μT ≤ rMax * B := mul_le_mul (le_maxReward rVal i) hμT_le_B hμT_pos.le
              hrMax_pos.le
          _ = ωbar := mul_div_cancel₀ ωbar hrMax_pos.ne'⟩
      have h1 := (hTyp i).typicalM1_mul_integral_le hri_mem
      change typicalM1 lam gam1 gam2 * intSize (M.sizeLaw i) (rVal i * μT) ≤
        (rVal i * μT) * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT) at h1
      calc typicalM1 lam gam1 gam2 * (M.p i * intSize (M.sizeLaw i) (rVal i * μT))
          = M.p i * (typicalM1 lam gam1 gam2 * intSize (M.sizeLaw i) (rVal i * μT)) := by ring
        _ ≤ M.p i * ((rVal i * μT) * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT)) :=
            mul_le_mul_of_nonneg_left h1 (M.p_nonneg i)
        _ = μT * (M.p i * rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT)) := by ring
  have hprop_eq : atp2ProphetTerm M rVal T c =
      (T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT) := by
    rw [atp2ProphetTerm_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by
      rw [cdfExt_ofReal_mul (hr_nn i) hμ_le.2.ne]
  rw [hprop_eq]
  have hM1_pos : 0 < typicalM1 lam gam1 gam2 := typicalM1_pos hlam1 hgam1 htyp0.gam1_lt_gam2
  have h1 : (typicalM1 lam gam1 gam2 * ∑ j, c j) / μT ≤
      (T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT) := by
    rw [div_le_iff₀ hμT_pos]
    calc typicalM1 lam gam1 gam2 * ∑ j, c j
        = (T : ℝ) * (typicalM1 lam gam1 gam2 * ((∑ j, c j) / (T : ℝ))) := by
          field_simp [hT_r.ne']
      _ ≤ (T : ℝ) * (μT * ∑ i : Fin n, M.p i * rVal i *
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT)) :=
          mul_le_mul_of_nonneg_left hM1_le hT_r.le
      _ = ((T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
            ProbabilityTheory.cdf (M.sizeLaw i) (rVal i * μT)) * μT := by ring
  have h2 : ((typicalM1 lam gam1 gam2 * lam * ∑ j, c j) / B) * (lam ^ l)⁻¹ ≤
      (typicalM1 lam gam1 gam2 * ∑ j, c j) / μT := by
    have hdiv_le : (lam ^ l * B / lam)⁻¹ ≤ μT⁻¹ := inv_anti₀ hμT_pos hμT_le_lam_l1
    calc ((typicalM1 lam gam1 gam2 * lam * ∑ j, c j) / B) * (lam ^ l)⁻¹
        = (typicalM1 lam gam1 gam2 * ∑ j, c j) * (lam ^ l * B / lam)⁻¹ := by
          field_simp [hB_pos.ne', hlam0.ne', (pow_pos hlam0 l).ne']
      _ ≤ (typicalM1 lam gam1 gam2 * ∑ j, c j) * μT⁻¹ :=
          mul_le_mul_of_nonneg_left hdiv_le (mul_pos hM1_pos hcPos).le
      _ = (typicalM1 lam gam1 gam2 * ∑ j, c j) / μT := div_eq_mul_inv _ _ |>.symm
  have hpref_nn : 0 ≤ (typicalM1 lam gam1 gam2 * lam * ∑ j, c j) / B := by positivity
  exact ((mul_le_mul_of_nonneg_left hQ_rpow_ge hpref_nn).trans (h2.trans h1)).trans_eq'
    (by ring)

/-- In the resource-independent setting under typical-class regularity, the boundary condition
`0 < F_i(\bar{\omega})`, and fixed macro parameters
`(m, \bar{\omega}, \lambda, \gamma_1, \gamma_2, r_{\max}, \sum_j c_j, K)`, there exist
`\alpha > 0` satisfying `1 / \gamma_2 = \lambda^\alpha`, `C > 0`, and `T₀ : \mathbb{N}`
independent of `n` such that `C * T^{1 / (1 + \alpha)} \le \mathbb{E}[V^{\mathrm{off}}(\mathbf{I})]`
for all `T \ge T₀`. -/
theorem resourceIndep_expectedOfflineVal_lower_uniform {m : ℕ} (hm : 0 < m)
    {ωbar lam gam1 gam2 rMax cSum : ℝ} (hωbar : 0 < ωbar) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hgam1 : 1 < gam1) (hgam2 : gam1 < gam2)
    (hrMax : 0 < rMax) (hcSum : 0 < cSum) (K : ℕ) :
    ∃ α C : ℝ, ∃ T₀ : ℕ, 0 < α ∧ 1 / gam2 = lam ^ α ∧ 0 < C ∧
      ∀ {n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
        (f : Fin n → ℝ → ℝ) (c : Fin m → ℝ),
        IsResourceIndep M rVal →
        (∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2) →
        (∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) →
        (∃ i, 0 < M.p i ∧ 0 < rVal i) →
        (∀ j, 0 ≤ c j) →
        maxReward rVal = rMax →
        ∑ j, c j = cSum →
        atp2CutIndex M rVal c ωbar ≤ K →
        ∀ T : ℕ, T₀ ≤ T →
          C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal M.arrivalMeasure c T := by
  let α : ℝ := -Real.log gam2 / Real.log lam
  have hα_pos : 0 < α := typical_alpha_pos hlam0 hlam1 (hgam1.trans hgam2)
  have hr_pos : 0 < 1 / (1 + α) := one_div_pos.mpr (by linarith)
  let B : ℝ := ωbar / rMax
  have hB_pos : 0 < B := div_pos hωbar hrMax
  let K' : ℝ := max (K : ℝ) 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₀ : ℝ := ((typicalM1 lam gam1 gam2 * lam * cSum) / B) *
    (((gam2 - lam) / ((gam1 - 1) * lam)) * K') ^ (-(1 / (1 + α)))
  have hM1_pos : 0 < typicalM1 lam gam1 gam2 := typicalM1_pos hlam1 hgam1 hgam2
  have hC₀_pos : 0 < C₀ := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans (hgam1.trans hgam2))
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    dsimp only [C₀]
    exact mul_pos (div_pos (mul_pos (mul_pos hM1_pos hlam0) hcSum) hB_pos)
      (Real.rpow_pos_of_pos (by positivity) _)
  let A : ℝ := (2 * (m : ℝ) * typicalM lam gam1 gam2 - (m : ℝ)) * rMax
  have htypM_gt : 1 < typicalM lam gam1 gam2 := one_lt_typicalM hlam0 hlam1 hgam1
  have hA_pos : 0 < A := mul_pos (by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    nlinarith) hrMax
  let E : ℝ := A + rMax * (K : ℝ)
  let ε : ℝ := (C₀ / 2) / (2 * E)
  have hE_pos : 0 < E := add_pos_of_pos_of_nonneg hA_pos (mul_nonneg hrMax.le (Nat.cast_nonneg K))
  have hε_pos : 0 < ε := by positivity
  have hlo : ∀ᶠ T : ℕ in atTop, ‖Real.log (T : ℝ)‖ ≤ ε * ‖(T : ℝ) ^ (1 / (1 + α))‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr_pos).bound hε_pos)
  rcases Filter.eventually_atTop.mp hlo with ⟨T₁, hT₁⟩
  have htend_pow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 / (1 + α))) atTop atTop :=
    (tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop
  rcases Filter.eventually_atTop.mp (htend_pow.eventually_ge_atTop (4 * E / C₀)) with ⟨T₂, hT₂⟩
  refine ⟨α, C₀ / 2, max K (max (max T₁ T₂) 1), hα_pos,
    by rw [one_div]; exact (lam_rpow_alpha_eq hlam0 hlam1 (hgam1.trans hgam2)).symm,
    by linarith, ?_⟩
  intro n M rVal f c hr hTyp hω hpos hc hrMax_eq hcSum_eq hK_le T hT
  have hTK : atp2CutIndex M rVal c ωbar ≤ T :=
    hK_le.trans ((le_max_left K _).trans hT)
  have hT1 : T₁ ≤ T := (le_max_left T₁ T₂ |>.trans (le_max_left _ 1) |>.trans
    (le_max_right K _) |>.trans hT)
  have hT2 : T₂ ≤ T := (le_max_right T₁ T₂ |>.trans (le_max_left _ 1) |>.trans
    (le_max_right K _) |>.trans hT)
  have hT_ge1 : 1 ≤ T := (le_max_right (max T₁ T₂) 1 |>.trans (le_max_right K _) |>.trans hT)
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  have hprop := atp2ProphetTerm_lower_uniform hm M rVal hr hTyp hω hpos hc
    (hcSum_eq.symm ▸ hcSum) hTK
  have hK'_le : max (atp2CutIndex M rVal c ωbar : ℝ) 1 ≤ K' :=
    max_le_max (Nat.cast_le.mpr hK_le) le_rfl
  have hC₀_le : C₀ ≤ ((typicalM1 lam gam1 gam2 * lam * ∑ j, c j) / B) *
      (((gam2 - lam) / ((gam1 - 1) * lam)) *
        max (atp2CutIndex M rVal c ωbar : ℝ) 1) ^ (-(1 / (1 + α))) := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans (hgam1.trans hgam2))
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    have hK'_atp_pos : 0 < ((gam2 - lam) / ((gam1 - 1) * lam)) *
        max (atp2CutIndex M rVal c ωbar : ℝ) 1 := by
      have : (0 : ℝ) < max (atp2CutIndex M rVal c ωbar : ℝ) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    dsimp only [C₀]
    rw [hcSum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hK'_atp_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hK'_atp_pos _)
      (Real.rpow_le_rpow hK'_atp_pos.le (mul_le_mul_of_nonneg_left hK'_le (by positivity))
        (one_div_pos.mpr (by linarith)).le)
  have hprop_C₀ : C₀ * (T : ℝ) ^ (1 / (1 + α)) ≤ atp2ProphetTerm M rVal T c := by
    rw [hrMax_eq] at hprop
    exact (mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hT_r.le _)).trans hprop
  have hgap := atp2RegretGap_le (T := T) M rVal hr hTyp hω hc hm hpos
  have hreg_E : atp2ProphetTerm M rVal T c - expectedOfflineVal M.arrivalMeasure c T ≤
      (Real.log T + 1) * A + rMax * (K : ℝ) := by
    have hgap_off : expectedPolicyReward M.arrivalMeasure (atp2Policy M rVal T c) ≤
        expectedOfflineVal M.arrivalMeasure c T := by
      rw [← sub_nonneg, ← regret_def]
      exact M.regret_nonneg (atp2Policy_isFeasible M rVal T hc)
    have h1 : atp2ProphetTerm M rVal T c -
        expectedPolicyReward M.arrivalMeasure (atp2Policy M rVal T c) ≤
        (Real.log T + 1) * A + rMax * (K : ℝ) := by
      rw [atp2RegretGap_def, atp2Val_def] at hgap
      refine hgap.trans ?_
      rw [hrMax_eq, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK_le) hrMax.le)
    linarith
  have hlog_bd : Real.log T ≤ ε * (T : ℝ) ^ (1 / (1 + α)) := by
    have h := hT₁ T hT1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hT_ge1)),
      abs_of_nonneg (Real.rpow_nonneg hT_r.le _)] at h
    exact h
  have hpow_ge : 4 * E / C₀ ≤ (T : ℝ) ^ (1 / (1 + α)) := hT₂ T hT2
  have herr_bd : (Real.log T + 1) * A + rMax * (K : ℝ) ≤
      (C₀ / 2) * (T : ℝ) ^ (1 / (1 + α)) := by
    have hlog_ge0 : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT_ge1)
    have h1 : (Real.log T + 1) * A + rMax * (K : ℝ) ≤ (Real.log T + 1) * E := by
      have hA_le : A ≤ E := le_add_of_nonneg_right (mul_nonneg hrMax.le (Nat.cast_nonneg K))
      nlinarith [show rMax * (K : ℝ) ≤ E - A from by dsimp only [E]; linarith]
    have h2 : Real.log T * E ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
      calc Real.log T * E ≤ (ε * (T : ℝ) ^ (1 / (1 + α))) * E :=
            mul_le_mul_of_nonneg_right hlog_bd hE_pos.le
        _ = (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
            dsimp only [ε]; field_simp [hE_pos.ne']; ring
    have h3 : E ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
      calc E = (C₀ / 4) * (4 * E / C₀) := by field_simp [hC₀_pos.ne']
        _ ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    linarith
  linarith

/-- For any fixed resource-independent model satisfying typical-class regularity and
`0 < F_i(\bar{\omega})` with nontrivial reward and positive initial total capacity,
`\mathbb{E}[V^{\mathrm{off}}(\mathbf{I})] = \Omega(T^{1 / (1 + \alpha)})`. -/
theorem resourceIndep_expectedOfflineVal_lower {m n : ℕ} (hm : 0 < m)
    (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) (hr : IsResourceIndep M rVal)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i) {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hcPos : 0 < ∑ j, c j) :
    ∃ α C : ℝ, ∃ T₀ : ℕ, 0 < α ∧ 1 / gam2 = lam ^ α ∧ 0 < C ∧
      ∀ T : ℕ, T₀ ≤ T → C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal M.arrivalMeasure c T := by
  have ⟨i₀, _, hi₀⟩ := hpos
  have htyp0 := hTyp i₀
  obtain ⟨α, C, T₀, hα, hlamα, hC, hunif⟩ :=
    resourceIndep_expectedOfflineVal_lower_uniform hm htyp0.ωbar_pos htyp0.lam_pos
      htyp0.lam_lt_one htyp0.one_lt_gam1 htyp0.gam1_lt_gam2 (maxReward_pos rVal ⟨i₀, hi₀⟩)
      hcPos (atp2CutIndex M rVal c ωbar)
  exact ⟨α, C, T₀, hα, hlamα, hC, hunif M rVal f c hr hTyp hω hpos hc rfl rfl le_rfl⟩

end ResourceIndepLower

end Papers.arxiv_2012_07933

end
