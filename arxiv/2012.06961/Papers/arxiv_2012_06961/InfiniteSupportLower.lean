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

public import Papers.arxiv_2012_06961.InfiniteSupportBase

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Stationary Infinite-Support Lower Bound (`prop:infinitesupportlower`)

Establishes the `Ω(√T / (log T)^2)` minimax lower bound (Proposition `prop:infinitesupportlower`)
for `arXiv:2012.06961` on the horizon-independent infinite-support stationary distribution
`infSuppMeasure` constructed in `Papers.arxiv_2012_06961.InfiniteSupportBase`.

## Main declarations

* Stationary lower bound: `prop_infinitesupportlower`, `prop_infinitesupportlower_exists`.

## Source correspondence

Formalizes Section 3.2 (Proposition `\ref{prop:infinitesupportlower}`) and Appendix A
(proof of Proposition `\ref{prop:infinitesupportlower}`, lines 1399–1476) of
`arXiv:2012.06961`.

## Formalization Notes

In Appendix A (line 1429) of `arXiv:2012.06961`, the probabilities of `A_1` and `A_3` are
printed with swapped signs relative to the atom weights in line 1403 (`P(A_1) = 1/2 - 2^{-k}`,
`P(A_2) = 2^{-(k+1)}`, `P(A_3) = 1/2 + 2^{-(k+1)}`). The formalization uses the exact atom
weights from line 1403 (scaled by `1/2` to satisfy `|f| ≤ 1`) and establishes the
`Ω(√T / (log T)^2)` lower bound directly via first-half/second-half independence, Chebyshev's
inequality, and the quantitative Berry–Esseen theorem.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_06961

/-! ### 1. Tier Partition Helpers -/

private noncomputable def tierOneSet (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {θ | (infSuppAtom (k - 1)).1 ≤ θ.1}
private noncomputable def tierTwoSet (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) := {infSuppAtom k}
private noncomputable def tierThreeSet (k : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
  {θ | θ.1 ≤ (infSuppAtom (k + 1)).1}

private lemma measurableSet_tierOne (k : ℕ) : MeasurableSet (tierOneSet k) :=
  (isClosed_le continuous_const continuous_subtype_val).measurableSet
private lemma measurableSet_tierTwo (k : ℕ) : MeasurableSet (tierTwoSet k) :=
  MeasurableSet.singleton _
private lemma measurableSet_tierThree (k : ℕ) : MeasurableSet (tierThreeSet k) :=
  (isClosed_le continuous_subtype_val continuous_const).measurableSet

private lemma atom_mem_tierOne_iff {k j : ℕ} (hk : 2 ≤ k) :
    infSuppAtom j ∈ tierOneSet k ↔ j ∈ Finset.Ico 1 k := by
  simp only [tierOneSet, Set.mem_ofPred_eq, Finset.mem_Ico]
  rw [infSuppAtom_of_ne_zero (by omega)]
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  rw [hcast]
  by_cases hj0 : j = 0
  · subst hj0; rw [infSuppAtom_zero]
    have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
    constructor <;> intro h <;> [linarith; omega]
  · rw [infSuppAtom_of_ne_zero hj0]
    have hj_pos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    refine ⟨fun h ↦ ?_, fun ⟨_, hjk⟩ ↦ ?_⟩
    · have hle := (div_le_div_iff₀ hk_pos hj_pos).mp (by linarith : 1 / (2 * (k : ℝ)) ≤ _)
      have hnat : j + 1 ≤ k := by exact_mod_cast (show (j : ℝ) + 1 ≤ (k : ℝ) by linarith)
      omega
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
      have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hk_pos hj_pos]; linarith
      linarith

private lemma atom_mem_tierThree_of_not {k j : ℕ} (hk : 2 ≤ k)
    (h1 : infSuppAtom j ∉ tierOneSet k) (h2 : infSuppAtom j ∉ tierTwoSet k) :
    infSuppAtom j ∈ tierThreeSet k := by
  have hnot_ico : ¬ (1 ≤ j ∧ j < k) := by simpa [atom_mem_tierOne_iff hk, Finset.mem_Ico] using h1
  have hne_k : j ≠ k := fun h ↦ h2 (by simp [tierTwoSet, h])
  simp only [tierThreeSet, Set.mem_ofPred_eq, infSuppAtom_of_ne_zero (Nat.succ_ne_zero k)]
  by_cases hj0 : j = 0
  · subst hj0; rw [infSuppAtom_zero]
    linarith [div_pos one_pos (show (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) + 1) by positivity)]
  · rw [infSuppAtom_of_ne_zero hj0]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hdiv : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

private lemma sum_Ico_half_pow (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ (j + 1) = 1 / 2 - (1 / 2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private lemma infSuppMeasure_real_tierOne {k : ℕ} (hk : 2 ≤ k) :
    infSuppMeasure.real (tierOneSet k) = 1 / 2 - (1 / 2 : ℝ) ^ k := by
  rw [Measure.real, infSuppMeasure_def, Measure.sum_apply _ (measurableSet_tierOne k)]
  have htsum : (∑' j : ℕ, (ENNReal.ofReal (infSuppWeight j) • Measure.dirac (infSuppAtom j))
      (tierOneSet k)) = ∑ j ∈ Finset.Ico 1 k, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    rw [tsum_eq_sum (s := Finset.Ico 1 k)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      simp [smul_apply, Measure.dirac_apply' _ (measurableSet_tierOne k),
        (atom_mem_tierOne_iff hk).mpr hj, infSuppWeight_of_ne_zero hj_ne]
    · intro j hj
      simp [smul_apply, Measure.dirac_apply' _ (measurableSet_tierOne k),
        show infSuppAtom j ∉ tierOneSet k from fun h ↦ hj ((atom_mem_tierOne_iff hk).mp h)]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    sum_Ico_half_pow k (by omega)]
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact ENNReal.toReal_ofReal (by linarith [pow_one (1 / 2 : ℝ)])

private lemma infSuppMeasure_real_tierTwo {k : ℕ} (hk : 2 ≤ k) :
    infSuppMeasure.real (tierTwoSet k) = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [Measure.real, tierTwoSet, infSuppMeasure_singleton_atom,
    infSuppWeight_of_ne_zero (by omega), ENNReal.toReal_ofReal (by positivity)]

private lemma disjoint_tierOne_tierTwo {k : ℕ} (hk : 2 ≤ k) :
    Disjoint (tierOneSet k) (tierTwoSet k) :=
  Set.disjoint_singleton_right.mpr fun hmem ↦ by
    have hlt := Finset.mem_Ico.mp ((atom_mem_tierOne_iff hk).mp hmem); omega

private lemma infSuppMeasure_real_tierOne_union_tierTwo {k : ℕ} (hk : 2 ≤ k) :
    infSuppMeasure.real (tierOneSet k ∪ tierTwoSet k) = 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
  have : IsProbabilityMeasure infSuppMeasure := isProbabilityMeasure_infSuppMeasure
  rw [measureReal_union (disjoint_tierOne_tierTwo hk) (measurableSet_tierTwo k),
    infSuppMeasure_real_tierOne hk, infSuppMeasure_real_tierTwo hk]; ring

/-! ### 2. Modular Helpers and Proposition `prop:infinitesupportlower` -/

private lemma exists_scale_index {T : ℕ} (hT : 64 ≤ T) :
    ∃ k : ℕ, 2 ≤ k ∧
      (1 : ℝ) / √(T : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) ∧
      (1 / 2 : ℝ) ^ (k + 1) < 2 / √(T : ℝ) ∧
      (k : ℝ) + 1 ≤ Real.log (T : ℝ) := by
  have hsqrt_ge : (8 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT)
  have hsqrt_pos : 0 < √(T : ℝ) := by linarith
  let m : ℕ := Nat.floor (√(T : ℝ))
  have hm_ge : 8 ≤ m := Nat.le_floor hsqrt_ge
  let r : ℕ := Nat.log 2 m
  have hr_ge : 3 ≤ r := by
    have hlog8 : Nat.log 2 8 = 3 := by decide
    exact hlog8 ▸ Nat.log_mono_right hm_ge
  have hpow_le_m : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt_pow : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  let k : ℕ := r - 1
  have hr_eq : k + 1 = r := by omega
  have h2_le_sqrt : (2 : ℝ) ^ (k + 1) ≤ √(T : ℝ) := by
    rw [hr_eq]
    calc (2 : ℝ) ^ r = ((2 ^ r : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (m : ℝ) := Nat.cast_le.mpr hpow_le_m
      _ ≤ √(T : ℝ) := Nat.floor_le hsqrt_pos.le
  have hsqrt_lt_2 : √(T : ℝ) < (2 : ℝ) ^ (k + 2) := by
    have hsucc_r : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 2) := by
      have : r + 1 = k + 2 := by omega
      rw [← this]; exact_mod_cast hm_lt_pow
    exact (Nat.lt_floor_add_one (√(T : ℝ))).trans_le hsucc_r
  have hlo : (1 : ℝ) / √(T : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h2_le_sqrt
  have hhi : (1 / 2 : ℝ) ^ (k + 1) < 2 / √(T : ℝ) := by
    rw [one_div_pow, div_lt_div_iff₀ (by positivity) hsqrt_pos, one_mul]
    have hpow2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    linarith
  have hlog : (k : ℝ) + 1 ≤ Real.log (T : ℝ) := by
    have h4pow : (4 : ℝ) ^ (k + 1) ≤ (T : ℝ) := by
      calc (4 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (√(T : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2_le_sqrt 2
        _ = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
    have hlog4 : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ (k + 1)) h4pow
    rw [Real.log_pow] at hlog_le; push_cast at hlog_le
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨k, by omega, hlo, hhi, hlog⟩

lemma card_filter_splitMerge {M N₂ T : ℕ} (hMN : M + N₂ = T)
    (p : (Fin M → Set.Icc (0 : ℝ) 1) × (Fin N₂ → Set.Icc (0 : ℝ) 1))
    (S : Set (Set.Icc (0 : ℝ) 1)) [DecidablePred fun t : Fin T ↦ splitMerge hMN p t ∈ S] :
    ((Finset.univ.filter fun t : Fin T ↦ splitMerge hMN p t ∈ S).card : ℝ) =
      (∑ i : Fin M, S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (p.1 i)) +
        ∑ j : Fin N₂, S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (p.2 j) := by
  have hsum_ind : ((Finset.univ.filter fun t : Fin T ↦ splitMerge hMN p t ∈ S).card : ℝ) =
      ∑ t : Fin T, S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (splitMerge hMN p t) := by
    rw [Finset.sum_indicator_eq_sum_filter]; simp
  rw [hsum_ind, ← Equiv.sum_comp (finCongr hMN), Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      change S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (splitMerge hMN p ⟨i.1, _⟩) = _
      rw [splitMerge_lt hMN p i.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (M + j.1 < M) := by omega
    have hsub : M + j.1 - M = j.1 := by omega
    change S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (splitMerge hMN p ⟨M + j.1, _⟩) = _
    rw [splitMerge_ge hMN p hnot]
    simp [hsub]

private lemma tier_partition_of_mem_range {T k : ℕ} (hk : 2 ≤ k)
    {H : Fin T → Set.Icc (0 : ℝ) 1} (hsupp : ∀ t, H t ∈ Set.range infSuppAtom)
    [DecidablePred fun t : Fin T ↦ H t ∈ tierOneSet k]
    [DecidablePred fun t : Fin T ↦ H t ∈ tierTwoSet k]
    [DecidablePred fun t : Fin T ↦ H t ∈ tierThreeSet k] :
    let T₁ := Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k
    let T₂ := Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k
    let T₃ := Finset.univ.filter fun t : Fin T ↦ H t ∈ tierThreeSet k
    T₁ ∪ T₂ ∪ T₃ = Finset.univ ∧ Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧ Disjoint T₂ T₃ ∧
      (∀ t ∈ T₁, (infSuppAtom (k - 1)).1 ≤ (H t).1) ∧
      (∀ t ∈ T₂, (H t).1 = (infSuppAtom k).1) ∧
      (∀ t ∈ T₃, (H t).1 ≤ (infSuppAtom (k + 1)).1) := by
  intro T₁ T₂ T₃
  have hlt23 : (infSuppAtom (k + 1)).1 < (infSuppAtom k).1 := by
    rw [infSuppAtom_of_ne_zero (Nat.succ_ne_zero k), infSuppAtom_of_ne_zero (by omega)]
    push_cast
    have : 1 / (2 * ((k : ℝ) + 1 + 1)) < 1 / (2 * ((k : ℝ) + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hlt12 : (infSuppAtom k).1 < (infSuppAtom (k - 1)).1 := by
    rw [infSuppAtom_of_ne_zero (by omega), infSuppAtom_of_ne_zero (by omega)]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast]
    have : 1 / (2 * ((k : ℝ) + 1)) < 1 / (2 * (k : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hd12 : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    Set.disjoint_left.mp (disjoint_tierOne_tierTwo hk) h1 h2
  have hd13 : Disjoint T₁ T₃ := Finset.disjoint_filter.mpr fun t _ h1 h3 ↦ by
    change (infSuppAtom (k - 1)).1 ≤ (H t).1 at h1
    change (H t).1 ≤ (infSuppAtom (k + 1)).1 at h3
    linarith
  have hd23 : Disjoint T₂ T₃ := Finset.disjoint_filter.mpr fun t _ h2 h3 ↦ by
    have h2' : (H t).1 = (infSuppAtom k).1 := congrArg Subtype.val h2
    change (H t).1 ≤ (infSuppAtom (k + 1)).1 at h3
    linarith
  have hcov : T₁ ∪ T₂ ∪ T₃ = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T₁, T₂, T₃]
    by_cases h1 : H t ∈ tierOneSet k
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : H t ∈ tierTwoSet k
      · exact Or.inl (Or.inr h2)
      · obtain ⟨j, hj⟩ := hsupp t
        exact Or.inr (hj ▸ atom_mem_tierThree_of_not hk (hj.symm ▸ h1) (hj.symm ▸ h2))
  exact ⟨hcov, hd12, hd13, hd23, fun _ ht ↦ (Finset.mem_filter.mp ht).2,
    fun _ ht ↦ congrArg Subtype.val (Finset.mem_filter.mp ht).2,
    fun _ ht ↦ (Finset.mem_filter.mp ht).2⟩

private noncomputable def firstHalfGood (M k : ℕ) : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
  (Set.univ.pi fun _ : Fin M ↦ Set.range infSuppAtom) ∩
    ({h₁ | |∑ i : Fin M, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
        (M : ℝ) * infSuppMeasure.real (tierOneSet k)| ≤ √(M : ℝ)} ∩
      {h₁ | |∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
        (M : ℝ) * infSuppMeasure.real (tierTwoSet k)| ≤
          (1 / 2) * (M : ℝ) * infSuppMeasure.real (tierTwoSet k)})
private lemma measurableSet_firstHalfGood (M k : ℕ) : MeasurableSet (firstHalfGood M k) :=
  (MeasurableSet.univ_pi fun _ ↦ (Set.countable_range infSuppAtom).measurableSet).inter
    ((measurableSet_le (continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ
      fun i _ ↦ (measurable_const.indicator (measurableSet_tierOne k)).comp
        (measurable_pi_apply i)).sub measurable_const)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ
        fun i _ ↦ (measurable_const.indicator (measurableSet_tierTwo k)).comp
          (measurable_pi_apply i)).sub measurable_const)) measurable_const))
private noncomputable def secondHalfTail (N₂ : ℕ) (S : Set (Set.Icc (0 : ℝ) 1)) (s : ℝ) :
    Set (Fin N₂ → Set.Icc (0 : ℝ) 1) :=
  (Set.univ.pi fun _ : Fin N₂ ↦ Set.range infSuppAtom) ∩
    {h₂ | (√((N₂ : ℝ) * (infSuppMeasure.real S * (1 - infSuppMeasure.real S))))⁻¹ *
      ∑ j : Fin N₂, s * (S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) -
        infSuppMeasure.real S) ≤ -20}
private lemma measurableSet_secondHalfTail (N₂ : ℕ) {S : Set (Set.Icc (0 : ℝ) 1)}
    (hS : MeasurableSet S) (s : ℝ) : MeasurableSet (secondHalfTail N₂ S s) :=
  (MeasurableSet.univ_pi fun _ ↦ (Set.countable_range infSuppAtom).measurableSet).inter
    (measurableSet_le (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (((measurable_const.indicator hS).comp
        (measurable_pi_apply j)).sub measurable_const))) measurable_const)
private noncomputable def firstHalfTierTwoAct {T M N₂ : ℕ} (hMN : M + N₂ = T) (k : ℕ)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) (h₁ : Fin M → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) *
    (π.act (splitMerge hMN (h₁, fun _ ↦ infSuppAtom 0)) ⟨i.1, by omega⟩) 0
private lemma measurable_firstHalfTierTwoAct {T M N₂ : ℕ} (hMN : M + N₂ = T) (k : ℕ)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T)) :
    Measurable (firstHalfTierTwoAct hMN k π) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_const.indicator (measurableSet_tierTwo k)).comp (measurable_pi_apply i)).mul
      ((measurable_pi_apply 0).comp ((π.measurable_act ⟨i.1, by omega⟩).comp
        ((measurable_splitMerge hMN).comp (measurable_id.prodMk measurable_const))))
private lemma tier_atom_gaps {k : ℕ} (hk : 2 ≤ k) :
    (infSuppAtom k).1 - (infSuppAtom (k + 1)).1 = 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ (infSuppAtom (k - 1)).1 - (infSuppAtom k).1 ∧
    (infSuppAtom (k + 1)).1 ≤ (infSuppAtom k).1 ∧
    (infSuppAtom k).1 ≤ (infSuppAtom (k - 1)).1 := by
  have hgap23 : (infSuppAtom k).1 - (infSuppAtom (k + 1)).1 =
      1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [infSuppAtom_of_ne_zero (by omega), infSuppAtom_of_ne_zero (Nat.succ_ne_zero k)]
    push_cast; field_simp; ring
  have hgap12 : (infSuppAtom (k - 1)).1 - (infSuppAtom k).1 =
      1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
    rw [infSuppAtom_of_ne_zero (by omega), infSuppAtom_of_ne_zero (by omega)]
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    rw [hcast]; field_simp; ring
  have hgap_le : 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
      (infSuppAtom (k - 1)).1 - (infSuppAtom k).1 := by
    rw [hgap12, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpos23 : 0 < (infSuppAtom k).1 - (infSuppAtom (k + 1)).1 := by rw [hgap23]; positivity
  have hpos12 : 0 < (infSuppAtom (k - 1)).1 - (infSuppAtom k).1 := by rw [hgap12]; positivity
  exact ⟨hgap23, hgap_le, by linarith, by linarith⟩
private lemma tier_probs_bounds {k : ℕ} (hk : 2 ≤ k) :
    ((1 / 4 : ℝ) ≤ infSuppMeasure.real (tierOneSet k) ∧
      infSuppMeasure.real (tierOneSet k) ≤ 1 / 2) ∧
    ((1 / 4 : ℝ) ≤ infSuppMeasure.real (tierOneSet k ∪ tierTwoSet k) ∧
      infSuppMeasure.real (tierOneSet k ∪ tierTwoSet k) ≤ 1 / 2) := by
  have h1 := infSuppMeasure_real_tierOne hk
  have h12 := infSuppMeasure_real_tierOne_union_tierTwo hk
  have hpk : (1 / 2 : ℝ) ^ k ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)
  have hpk1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  exact ⟨⟨by linarith, by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]⟩,
    ⟨by linarith, by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]⟩⟩
lemma sqrt_half_var_ge {T N₂ : ℕ} {p : ℝ} (hT : 0 < (T : ℝ)) (hN2 : (T : ℝ) / 2 ≤ (N₂ : ℝ))
    (hlo : (1 / 4 : ℝ) ≤ p) (hhi : p ≤ 1 / 2) :
    √(T : ℝ) / 4 ≤ √((N₂ : ℝ) * (p * (1 - p))) := by
  have hp_var : (1 / 8 : ℝ) ≤ p * (1 - p) := by nlinarith
  have hB : (T : ℝ) / 16 ≤ (N₂ : ℝ) * (p * (1 - p)) := by
    calc (T : ℝ) / 16 = ((T : ℝ) / 2) * (1 / 8) := by ring
      _ ≤ (N₂ : ℝ) * (p * (1 - p)) := mul_le_mul hN2 hp_var (by norm_num) (by linarith)
  calc √(T : ℝ) / 4 = √((T : ℝ) / 16) := by
        rw [Real.sqrt_div hT.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ √((N₂ : ℝ) * (p * (1 - p))) := Real.sqrt_le_sqrt hB
lemma causal_splitMerge_firstHalf {T M N₂ : ℕ} (hMN : M + N₂ = T)
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T))
    (h₁ : Fin M → Set.Icc (0 : ℝ) 1) (h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1) (i : Fin M) :
    π.act (splitMerge hMN (h₁, h₂)) ⟨i.1, by omega⟩ =
      π.act (splitMerge hMN (h₁, fun _ ↦ infSuppAtom 0)) ⟨i.1, by omega⟩ :=
  π.causal ⟨i.1, by omega⟩ _ _ fun s hs ↦ by
    rw [splitMerge_lt hMN (h₁, h₂) (Nat.lt_of_le_of_lt hs i.2),
      splitMerge_lt hMN (h₁, fun _ ↦ infSuppAtom 0) (Nat.lt_of_le_of_lt hs i.2)]
lemma firstHalf_tierTwo_sum_le {T M N₂ : ℕ} (hMN : M + N₂ = T)
    (S : Set (Set.Icc (0 : ℝ) 1))
    (h₁ : Fin M → Set.Icc (0 : ℝ) 1) (h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1)
    {g : Fin T → ℝ} (hg : ∀ t, 0 ≤ g t)
    [DecidablePred fun t : Fin T ↦ splitMerge hMN (h₁, h₂) t ∈ S] :
    ∑ i : Fin M, S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) * g ⟨i.1, by omega⟩ ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ splitMerge hMN (h₁, h₂) t ∈ S), g t := by
  classical
  let fMap : Fin M → Fin T := fun i ↦ ⟨i.1, by omega⟩
  have hf_inj : Set.InjOn fMap (Finset.univ.filter fun i : Fin M ↦ h₁ i ∈ S) :=
    fun _ _ _ _ h ↦ Fin.ext (by simpa [fMap] using congrArg Fin.val h)
  have hlhs : (∑ i : Fin M, S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) * g ⟨i.1, by omega⟩) =
      ∑ t ∈ (Finset.univ.filter fun i : Fin M ↦ h₁ i ∈ S).image fMap, g t := by
    rw [Finset.sum_image hf_inj, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : h₁ i ∈ S <;> simp [hi, fMap]
  rw [hlhs]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun t _ _ ↦ hg t)
  rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp only [fMap]
    rw [splitMerge_lt hMN (h₁, h₂) i.2]
    exact (Finset.mem_filter.mp hi).2⟩

private lemma firstHalf_good_prob_ge {M k : ℕ} (hM : 0 < M) (hk : 2 ≤ k)
    (hMp2 : (16 : ℝ) ≤ (M : ℝ) * infSuppMeasure.real (tierTwoSet k)) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin M ↦ infSuppMeasure).real (firstHalfGood M k) := by
  have : IsProbabilityMeasure infSuppMeasure := isProbabilityMeasure_infSuppMeasure
  let μ₁ : Measure (Fin M → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ infSuppMeasure
  let p₁ : ℝ := infSuppMeasure.real (tierOneSet k)
  let p₂ : ℝ := infSuppMeasure.real (tierTwoSet k)
  let G_s : Set (Fin M → Set.Icc (0 : ℝ) 1) := Set.univ.pi fun _ ↦ Set.range infSuppAtom
  let G_1 : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | |∑ i : Fin M, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
      (M : ℝ) * p₁| ≤ √(M : ℝ)}
  let G_2 : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | |∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) -
      (M : ℝ) * p₂| ≤ (1 / 2) * (M : ℝ) * p₂}
  have hGs_m : MeasurableSet G_s :=
    MeasurableSet.univ_pi fun _ ↦ (Set.countable_range infSuppAtom).measurableSet
  have hsupp : μ₁.real G_sᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hGs_m, Measure.real, Measure.pi_pi]
    simp [infSuppMeasure_range_atom]
  have hz1 : μ₁.real G_1ᶜ ≤ 1 / 4 := by
    have hsub : G_1ᶜ ⊆ {h₁ | √(M : ℝ) ≤ |∑ i : Fin M,
        (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * p₁|} := by
      intro h₁ hh₁
      simp only [G_1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh₁ ⊢
      exact hh₁.le
    have hcheb := binomial_chebyshev_bound infSuppMeasure (measurableSet_tierOne k) M
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM))
    refine (measureReal_mono hsub).trans (hcheb.trans ?_)
    rw [Real.sq_sqrt (Nat.cast_nonneg M), mul_assoc,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]
    nlinarith [sq_nonneg (p₁ - 1 / 2)]
  have hz2 : μ₁.real G_2ᶜ ≤ 1 / 4 := by
    have hp2_pos : 0 < p₂ := by
      rw [show p₂ = (1 / 2 : ℝ) ^ (k + 1) from infSuppMeasure_real_tierTwo hk]; positivity
    have hsub : G_2ᶜ ⊆ {h₁ | (1 / 2) * (M : ℝ) * p₂ ≤ |∑ i : Fin M,
        (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) - (M : ℝ) * p₂|} := by
      intro h₁ hh₁
      simp only [G_2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hh₁ ⊢
      exact hh₁.le
    have hcheb := binomial_chebyshev_bound infSuppMeasure (measurableSet_tierTwo k) M
      (show 0 < (1 / 2) * (M : ℝ) * p₂ by positivity)
    refine (measureReal_mono hsub).trans (hcheb.trans ?_)
    have hnum : (M : ℝ) * p₂ * (1 - p₂) ≤ (M : ℝ) * p₂ := by nlinarith
    have hdiv : (M : ℝ) * p₂ / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2 = 4 / ((M : ℝ) * p₂) := by
      have hne : (M : ℝ) * p₂ ≠ 0 := by positivity
      field_simp [hne]; ring
    calc (M : ℝ) * p₂ * (1 - p₂) / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2
        ≤ (M : ℝ) * p₂ / ((1 / 2 : ℝ) * (M : ℝ) * p₂) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 4 / ((M : ℝ) * p₂) := hdiv
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcompl : (firstHalfGood M k)ᶜ = G_sᶜ ∪ (G_1ᶜ ∪ G_2ᶜ) := by
    simp [firstHalfGood, G_s, G_1, G_2, p₁, p₂]
  have hu : μ₁.real (firstHalfGood M k)ᶜ ≤ μ₁.real G_sᶜ + (μ₁.real G_1ᶜ + μ₁.real G_2ᶜ) := by
    rw [hcompl]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
  linarith [probReal_compl_eq_one_sub (measurableSet_firstHalfGood M k) (μ := μ₁)]

private lemma secondHalf_tail_prob_ge {N₂ : ℕ} (hN2 : 1 ≤ N₂) {S : Set (Set.Icc (0 : ℝ) 1)}
    (hS : MeasurableSet S) (hp_lo : (1 / 4 : ℝ) ≤ infSuppMeasure.real S)
    (hp_hi : infSuppMeasure.real S ≤ 1 / 2) {s : ℝ} (hs : |s| = 1)
    {α : ℝ} (hα : α = cdf (gaussianReal 0 1) (-20)) (herr : 729 / √(N₂ : ℝ) ≤ α / 2) :
    α / 2 ≤ (Measure.pi fun _ : Fin N₂ ↦ infSuppMeasure).real (secondHalfTail N₂ S s) := by
  classical
  have : IsProbabilityMeasure infSuppMeasure := isProbabilityMeasure_infSuppMeasure
  let μ₂ : Measure (Fin N₂ → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ infSuppMeasure
  let G_s : Set (Fin N₂ → Set.Icc (0 : ℝ) 1) := Set.univ.pi fun _ ↦ Set.range infSuppAtom
  let E_raw : Set (Fin N₂ → Set.Icc (0 : ℝ) 1) :=
    {h₂ | (√((N₂ : ℝ) * (infSuppMeasure.real S * (1 - infSuppMeasure.real S))))⁻¹ *
      ∑ j : Fin N₂, s * (S.indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) -
        infSuppMeasure.real S) ≤ -20}
  have hGs_m : MeasurableSet G_s :=
    MeasurableSet.univ_pi fun _ ↦ (Set.countable_range infSuppAtom).measurableSet
  have hsupp : μ₂.real G_sᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hGs_m, Measure.real, Measure.pi_pi]
    simp [infSuppMeasure_range_atom]
  have hbe := bernoulli_berryEsseen_tail infSuppMeasure hS hp_lo hp_hi hN2 hs (-20)
  have hsub : E_raw ⊆ secondHalfTail N₂ S s ∪ G_sᶜ := fun h₂ hh₂ ↦
    if hg : h₂ ∈ G_s then Or.inl ⟨hg, hh₂⟩ else Or.inr hg
  have hdiff := (measureReal_mono (μ := μ₂) hsub).trans (measureReal_union_le _ _)
  linarith

private lemma regret_on_high_branch {T M N₂ k : ℕ} (hM_eq : M = T / 2) (hMN : M + N₂ = T)
    (hT : 64 ≤ T) (hk : 2 ≤ k) (hp2_hi : (1 / 2 : ℝ) ^ (k + 1) < 2 / √(T : ℝ))
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T))
    {h₁ : Fin M → Set.Icc (0 : ℝ) 1} {h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1}
    (hh1 : h₁ ∈ firstHalfGood M k)
    (hh4 : (∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤
      firstHalfTierTwoAct hMN k π h₁)
    (hh2 : h₂ ∈ secondHalfTail N₂ (tierOneSet k) (-1)) :
    (1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        ((1 / 4) * (M : ℝ) * infSuppMeasure.real (tierTwoSet k)) ≤
      offlineOptVal lowerX lowerF lowerG (halfCap T) (splitMerge hMN (h₁, h₂)) -
        policyReward lowerF (splitMerge hMN (h₁, h₂)) (π.act (splitMerge hMN (h₁, h₂))) := by
  classical
  rcases hh1 with ⟨hsupp1, hz1, hz2⟩
  rcases hh2 with ⟨hsupp2, hhigh⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2 hhigh
  let H := splitMerge hMN (h₁, h₂)
  have hH_supp (t : Fin T) : H t ∈ Set.range infSuppAtom := by
    dsimp only [H]
    by_cases ht : t.1 < M
    · rw [splitMerge_lt hMN (h₁, h₂) ht]; exact hsupp1 ⟨t.1, ht⟩ (mem_univ _)
    · rw [splitMerge_ge hMN (h₁, h₂) ht]; exact hsupp2 ⟨t.1 - M, by omega⟩ (mem_univ _)
  obtain ⟨hcov, hd12, hd13, hd23, hH1, hH2, hH3⟩ := tier_partition_of_mem_range hk hH_supp
  obtain ⟨_, hgap_le, hr32, hr21⟩ := tier_atom_gaps hk
  obtain ⟨⟨hp1_lo, hp1_hi⟩, _⟩ := tier_probs_bounds hk
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hMN_r : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
  have hM_le_half : (M : ℝ) ≤ (T : ℝ) / 2 := by
    have : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hM_eq ▸ Nat.mul_div_le T 2)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by linarith
  let p₁ : ℝ := infSuppMeasure.real (tierOneSet k)
  let p₂ : ℝ := infSuppMeasure.real (tierTwoSet k)
  have hp1_eq : p₁ = 1 / 2 - (1 / 2 : ℝ) ^ k := infSuppMeasure_real_tierOne hk
  have hp2_eq : p₂ = (1 / 2 : ℝ) ^ (k + 1) := infSuppMeasure_real_tierTwo hk
  have hsqrtB1 := sqrt_half_var_ge hT_pos hN2_ge_half hp1_lo hp1_hi
  have hB1_pos : 0 < √((N₂ : ℝ) * (p₁ * (1 - p₁))) := by linarith
  have hsum2 : (N₂ : ℝ) * p₁ + 5 * √(T : ℝ) ≤
      ∑ j : Fin N₂, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) := by
    have hle := mul_le_mul_of_nonneg_left hhigh hB1_pos.le
    rw [mul_inv_cancel_left₀ hB1_pos.ne'] at hle
    have hrew : ∑ j : Fin N₂, (-1 : ℝ) *
          ((tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) - p₁) =
        (N₂ : ℝ) * p₁ -
          ∑ j : Fin N₂, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) := by
      simp only [neg_one_mul, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrew] at hle; linarith
  have hcard_ge : (M : ℝ) ≤
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k).card : ℝ) := by
    rw [card_filter_splitMerge hMN (h₁, h₂) (tierOneSet k)]
    have hz1_lo : (M : ℝ) * p₁ - √(M : ℝ) ≤
        ∑ i : Fin M, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      linarith [(abs_le.mp hz1).1]
    have hsqrtM : √(M : ℝ) ≤ √(T : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hTp1 : (T : ℝ) / 2 - 4 * √(T : ℝ) ≤ (T : ℝ) * p₁ := by
      have h2k : (1 / 2 : ℝ) ^ k = 2 * p₂ := by rw [hp2_eq]; ring
      have hp2_t : (T : ℝ) * p₂ ≤ 2 * √(T : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hp2_eq ▸ hp2_hi.le) hT_pos.le
        have hsq : (T : ℝ) * (2 / √(T : ℝ)) = 2 * √(T : ℝ) := by
          have := Real.mul_self_sqrt hT_pos.le; field_simp [hsqrtT_pos.ne']; linarith
        linarith
      nlinarith [hp1_eq]
    nlinarith
  have hu2_ge : (1 / 4) * (M : ℝ) * p₂ ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0 := by
    have hact_eq : firstHalfTierTwoAct hMN k π h₁ =
        ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) *
          (π.act H ⟨i.1, by omega⟩) 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [causal_splitMerge_firstHalf hMN π h₁ h₂ i]
    have hfirst_le := hact_eq ▸ firstHalf_tierTwo_sum_le hMN (tierTwoSet k) h₁ h₂
      (g := fun t ↦ (π.act H t) 0) (fun t ↦ (mem_lowerX_iff.mp ((π.feasible H).mem_X t)).1)
    have hz2_lo : (1 / 2) * (M : ℝ) * p₂ ≤
        ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      linarith [(abs_le.mp hz2).1]
    linarith
  have hcap_eq : halfCap T = fun _ ↦ (M : ℝ) := by rw [halfCap_def, hM_eq]
  have hfeas : offlineFeasible lowerX lowerG (fun _ ↦ (M : ℝ)) H (π.act H) := by
    rw [← hcap_eq]; exact π.feasible H
  have hopt_eq : offlineOptVal lowerX lowerF lowerG (halfCap T) H =
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H := by rw [hcap_eq]
  rw [show splitMerge hMN (h₁, h₂) = H from rfl, hopt_eq]
  have hex := offlineRegret_ge_of_high_demand hfeas
    hcov hd12 hd13 hd23 (infSuppAtom (k + 1)).2.1 hr32 hr21 hH1 hH2 hH3 hcard_ge
  have hp2_nn : 0 ≤ p₂ := ENNReal.toReal_nonneg
  calc (1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) * ((1 / 4) * (M : ℝ) * p₂)
      ≤ ((infSuppAtom (k - 1)).1 - (infSuppAtom k).1) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0 :=
        mul_le_mul hgap_le hu2_ge (by positivity) (by linarith)
    _ ≤ offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H -
          policyReward lowerF H (π.act H) := hex

private lemma regret_on_low_branch {T M N₂ k : ℕ} (hM_eq : M = T / 2) (hMN : M + N₂ = T)
    (hT : 64 ≤ T) (hk : 2 ≤ k) (hp2_lo : (1 : ℝ) / √(T : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1))
    (π : CausalPolicy lowerX lowerG (halfCap T) (T := T))
    {h₁ : Fin M → Set.Icc (0 : ℝ) 1} {h₂ : Fin N₂ → Set.Icc (0 : ℝ) 1}
    (hh1 : h₁ ∈ firstHalfGood M k)
    (hh4 : ¬ (∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤
      firstHalfTierTwoAct hMN k π h₁)
    (hh2 : h₂ ∈ secondHalfTail N₂ (tierOneSet k ∪ tierTwoSet k) 1) :
    (1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
        ((1 / 4) * (M : ℝ) * infSuppMeasure.real (tierTwoSet k)) ≤
      offlineOptVal lowerX lowerF lowerG (halfCap T) (splitMerge hMN (h₁, h₂)) -
        policyReward lowerF (splitMerge hMN (h₁, h₂)) (π.act (splitMerge hMN (h₁, h₂))) := by
  classical
  rcases hh1 with ⟨hsupp1, hz1, hz2⟩
  rcases hh2 with ⟨hsupp2, hlow⟩
  simp only [Set.mem_ofPred_eq] at hz1 hz2 hlow
  let H := splitMerge hMN (h₁, h₂)
  have hH_supp (t : Fin T) : H t ∈ Set.range infSuppAtom := by
    dsimp only [H]
    by_cases ht : t.1 < M
    · rw [splitMerge_lt hMN (h₁, h₂) ht]; exact hsupp1 ⟨t.1, ht⟩ (mem_univ _)
    · rw [splitMerge_ge hMN (h₁, h₂) ht]; exact hsupp2 ⟨t.1 - M, by omega⟩ (mem_univ _)
  obtain ⟨hcov, hd12, hd13, hd23, hH1, hH2, hH3⟩ := tier_partition_of_mem_range hk hH_supp
  obtain ⟨hgap23, _, hr32, hr21⟩ := tier_atom_gaps hk
  obtain ⟨_, hp12_lo, hp12_hi⟩ := tier_probs_bounds hk
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqrtT_ge : (8 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT)
  have hMN_r : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
  have hM_le_half : (M : ℝ) ≤ (T : ℝ) / 2 := by
    have : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hM_eq ▸ Nat.mul_div_le T 2)
    linarith
  have hM_ge_half_sub : (T : ℝ) / 2 - 1 / 2 ≤ (M : ℝ) := by
    have : (T : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast (show T ≤ 2 * M + 1 by omega)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by linarith
  let p₁ : ℝ := infSuppMeasure.real (tierOneSet k)
  let p₂ : ℝ := infSuppMeasure.real (tierTwoSet k)
  let p₁₂ : ℝ := infSuppMeasure.real (tierOneSet k ∪ tierTwoSet k)
  have hp1_eq : p₁ = 1 / 2 - (1 / 2 : ℝ) ^ k := infSuppMeasure_real_tierOne hk
  have hp2_eq : p₂ = (1 / 2 : ℝ) ^ (k + 1) := infSuppMeasure_real_tierTwo hk
  have hp12_eq : p₁₂ = 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) :=
    infSuppMeasure_real_tierOne_union_tierTwo hk
  have hsqrtB12 := sqrt_half_var_ge hT_pos hN2_ge_half hp12_lo hp12_hi
  have hB12_pos : 0 < √((N₂ : ℝ) * (p₁₂ * (1 - p₁₂))) := by linarith
  have hsum2 : ∑ j : Fin N₂,
        (tierOneSet k ∪ tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) ≤
      (N₂ : ℝ) * p₁₂ - 5 * √(T : ℝ) := by
    have hle := mul_le_mul_of_nonneg_left hlow hB12_pos.le
    rw [mul_inv_cancel_left₀ hB12_pos.ne'] at hle
    have hrew : ∑ j : Fin N₂, (1 : ℝ) *
          ((tierOneSet k ∪ tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j) - p₁₂) =
        (∑ j : Fin N₂, (tierOneSet k ∪ tierTwoSet k).indicator
          (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₂ j)) - (N₂ : ℝ) * p₁₂ := by
      simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hrew] at hle; linarith
  have hcard_le :
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k).card : ℝ) +
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) ≤ (M : ℝ) := by
    have hunion_card :
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k).card : ℝ) +
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) =
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k ∪ tierTwoSet k).card : ℝ) := by
      have heq : (Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k) ∪
          (Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k) =
          Finset.univ.filter fun t : Fin T ↦ H t ∈ tierOneSet k ∪ tierTwoSet k := by
        ext t; simp [mem_union]
      rw [← heq, Finset.card_union_of_disjoint hd12, Nat.cast_add]
    rw [hunion_card, card_filter_splitMerge hMN (h₁, h₂) (tierOneSet k ∪ tierTwoSet k)]
    have hfirst_add : ∑ i : Fin M,
          (tierOneSet k ∪ tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) =
        (∑ i : Fin M, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) +
          ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        congrFun (Set.indicator_union_of_disjoint (disjoint_tierOne_tierTwo hk) _) (h₁ i)
    rw [hfirst_add]
    have hz1_hi : ∑ i : Fin M, (tierOneSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) ≤
        (M : ℝ) * p₁ + √(M : ℝ) := by linarith [(abs_le.mp hz1).2]
    have hz2_hi : ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) ≤
        (3 / 2) * (M : ℝ) * p₂ := by linarith [(abs_le.mp hz2).2]
    have hsqrtM : √(M : ℝ) ≤ √(T : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hTp2_ge : √(T : ℝ) ≤ (T : ℝ) * p₂ := by
      have := mul_le_mul_of_nonneg_left (hp2_eq ▸ hp2_lo) hT_pos.le
      have hsq : (T : ℝ) * (1 / √(T : ℝ)) = √(T : ℝ) := by
        have := Real.mul_self_sqrt hT_pos.le; field_simp [hsqrtT_pos.ne']; linarith
      linarith
    have hp12_sum : p₁ + p₂ = p₁₂ := by rw [hp1_eq, hp2_eq, hp12_eq]; ring
    nlinarith
  have hrem2_ge : (1 / 4) * (M : ℝ) * p₂ ≤
      ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) -
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0 := by
    have hdiff_eq :
        (∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) -
          firstHalfTierTwoAct hMN k π h₁ =
        ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) *
          (1 - (π.act H ⟨i.1, by omega⟩) 0) := by
      dsimp only [firstHalfTierTwoAct]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← causal_splitMerge_firstHalf hMN π h₁ h₂ i]; ring
    have hrhs_eq :
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) -
          ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0 =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (1 - (π.act H t) 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfirst_le :
        (∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) -
          firstHalfTierTwoAct hMN k π h₁ ≤
        ((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) -
          ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0 := by
      rw [hdiff_eq, hrhs_eq]
      exact firstHalf_tierTwo_sum_le hMN (tierTwoSet k) h₁ h₂ (g := fun t ↦ 1 - (π.act H t) 0)
        (fun t ↦ sub_nonneg.mpr (mem_lowerX_iff.mp ((π.feasible H).mem_X t)).2)
    have hz2_lo : (1 / 2) * (M : ℝ) * p₂ ≤
        ∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i) := by
      linarith [(abs_le.mp hz2).1]
    linarith [not_le.mp hh4]
  have hcap_eq : halfCap T = fun _ ↦ (M : ℝ) := by rw [halfCap_def, hM_eq]
  have hfeas : offlineFeasible lowerX lowerG (fun _ ↦ (M : ℝ)) H (π.act H) := by
    rw [← hcap_eq]; exact π.feasible H
  have hopt_eq : offlineOptVal lowerX lowerF lowerG (halfCap T) H =
      offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H := by rw [hcap_eq]
  rw [show splitMerge hMN (h₁, h₂) = H from rfl, hopt_eq]
  have hex := offlineRegret_ge_of_low_demand hfeas
    hcov hd12 hd13 hd23 (infSuppAtom (k + 1)).2.1 hr32 hr21 hH1 hH2 hH3 hcard_le
  calc (1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) * ((1 / 4) * (M : ℝ) * p₂)
      = ((infSuppAtom k).1 - (infSuppAtom (k + 1)).1) * ((1 / 4) * (M : ℝ) * p₂) := by rw [hgap23]
    _ ≤ ((infSuppAtom k).1 - (infSuppAtom (k + 1)).1) *
          (((Finset.univ.filter fun t : Fin T ↦ H t ∈ tierTwoSet k).card : ℝ) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ H t ∈ tierTwoSet k), (π.act H t) 0) :=
        mul_le_mul_of_nonneg_left hrem2_ge (by linarith)
    _ ≤ offlineOptVal lowerX lowerF lowerG (fun _ ↦ (M : ℝ)) H -
          policyReward lowerF H (π.act H) := hex

/-- **Proposition `prop:infinitesupportlower`** (Section 3.2 / Appendix A): on the stationary
infinite-support 1-resource linear instance `(lowerX, lowerF, lowerG, halfCap T)` with
horizon-independent distribution `infSuppMeasure`, every causal online policy incurs expected
regret `Ω(√T / (log T)^2)`. -/
theorem prop_infinitesupportlower :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ π : CausalPolicy lowerX lowerG (halfCap T) (T := T),
      C * √(T : ℝ) / (Real.log (T : ℝ)) ^ 2 ≤
        expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ infSuppMeasure) π := by
  have : IsProbabilityMeasure infSuppMeasure := isProbabilityMeasure_infSuppMeasure
  let α : ℝ := cdf (gaussianReal 0 1) (-20)
  have hα_pos : 0 < α := cdf_gaussianReal_pos (-20)
  let T₀ : ℕ := max 2500 (Nat.ceil ((2 * 1458 / α) ^ 2) + 1)
  refine ⟨α / 192, by positivity, T₀, fun T hT π ↦ ?_⟩
  have hT_2500 : 2500 ≤ T := (le_max_left _ _).trans hT
  have hT_64 : 64 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_ge : (50 : ℝ) ≤ √(T : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hT_2500)
  have hsqrtT_pos : 0 < √(T : ℝ) := by linarith
  have herr_half : 1458 / √(T : ℝ) ≤ α / 2 := by
    have hT_ceil : (2 * 1458 / α) ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by have := (le_max_right 2500 _).trans hT; omega))
    have hsqrt_ge : 2 * 1458 / α ≤ √(T : ℝ) := Real.le_sqrt_of_sq_le hT_ceil
    rw [div_le_iff₀ hsqrtT_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (show (0 : ℝ) ≤ α / 2 by positivity)
    have hsimp : α / 2 * (2 * 1458 / α) = 1458 := by field_simp [hα_pos.ne']
    linarith
  obtain ⟨k, hk_ge, hp2_lo, hp2_hi, hk_log⟩ := exists_scale_index hT_64
  let M : ℕ := T / 2
  let N₂ : ℕ := T - M
  have hMN : M + N₂ = T := Nat.add_sub_of_le (Nat.div_le_self T 2)
  have hM_ge_third : (T : ℝ) / 3 ≤ (M : ℝ) := by
    have : (T : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (show T ≤ 3 * M by omega)
    linarith
  have hN2_ge_half : (T : ℝ) / 2 ≤ (N₂ : ℝ) := by
    have h1 : 2 * (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.mul_div_le T 2)
    have h2 : (M : ℝ) + (N₂ : ℝ) = (T : ℝ) := by exact_mod_cast hMN
    linarith
  obtain ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp12_lo, hp12_hi⟩⟩ := tier_probs_bounds hk_ge
  have hMp2_ge : √(T : ℝ) / 3 ≤ (M : ℝ) * infSuppMeasure.real (tierTwoSet k) := by
    calc √(T : ℝ) / 3 = ((T : ℝ) / 3) * (1 / √(T : ℝ)) := by
          have := Real.mul_self_sqrt hT_pos.le; field_simp [hsqrtT_pos.ne']; linarith
      _ ≤ (M : ℝ) * infSuppMeasure.real (tierTwoSet k) :=
          mul_le_mul hM_ge_third (infSuppMeasure_real_tierTwo hk_ge ▸ hp2_lo)
            (by positivity) (Nat.cast_nonneg M)
  have h729_le : 729 / √(N₂ : ℝ) ≤ α / 2 := by
    have hsqrtN2 : √(T : ℝ) / 2 ≤ √(N₂ : ℝ) := by
      calc √(T : ℝ) / 2 = √((T : ℝ) / 4) := by
            rw [Real.sqrt_div hT_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
        _ ≤ √(N₂ : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc 729 / √(N₂ : ℝ) ≤ 729 / (√(T : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtN2
      _ = 1458 / √(T : ℝ) := by ring
      _ ≤ α / 2 := herr_half
  let μ₁ : Measure (Fin M → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ infSuppMeasure
  let μ₂ : Measure (Fin N₂ → Set.Icc (0 : ℝ) 1) := Measure.pi fun _ ↦ infSuppMeasure
  let G₁ := firstHalfGood M k
  let H₄' : Set (Fin M → Set.Icc (0 : ℝ) 1) :=
    {h₁ | (∑ i : Fin M, (tierTwoSet k).indicator (1 : Set.Icc (0 : ℝ) 1 → ℝ) (h₁ i)) / 2 ≤
      firstHalfTierTwoAct hMN k π h₁}
  let E_high := secondHalfTail N₂ (tierOneSet k) (-1)
  let E_low := secondHalfTail N₂ (tierOneSet k ∪ tierTwoSet k) 1
  have hG1_meas : MeasurableSet G₁ := measurableSet_firstHalfGood M k
  have hH4_meas : MeasurableSet H₄' :=
    measurableSet_le ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator (measurableSet_tierTwo k)).comp (measurable_pi_apply i)).div_const
        2) (measurable_firstHalfTierTwoAct hMN k π)
  have hE_high_meas : MeasurableSet E_high :=
    measurableSet_secondHalfTail N₂ (measurableSet_tierOne k) (-1)
  have hE_low_meas : MeasurableSet E_low :=
    measurableSet_secondHalfTail N₂ ((measurableSet_tierOne k).union (measurableSet_tierTwo k)) 1
  have hμ1_G1 : (1 / 2 : ℝ) ≤ μ₁.real G₁ := firstHalf_good_prob_ge (by omega) hk_ge (by linarith)
  have hμ2_high : α / 2 ≤ μ₂.real E_high := secondHalf_tail_prob_ge (by omega)
    (measurableSet_tierOne k) hp1_lo hp1_hi (s := -1) (by norm_num) rfl h729_le
  have hμ2_low : α / 2 ≤ μ₂.real E_low := secondHalf_tail_prob_ge (by omega)
    ((measurableSet_tierOne k).union (measurableSet_tierTwo k)) hp12_lo hp12_hi (s := 1)
    (by norm_num) rfl h729_le
  let Δ : ℝ := 1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2))
  let v : ℝ := Δ * ((1 / 4) * (M : ℝ) * infSuppMeasure.real (tierTwoSet k))
  have hv_nn : 0 ≤ v := by
    have : 0 ≤ infSuppMeasure.real (tierTwoSet k) := ENNReal.toReal_nonneg; positivity
  let R : (Fin T → Set.Icc (0 : ℝ) 1) → ℝ := fun H ↦
    offlineOptVal lowerX lowerF lowerG (halfCap T) H - policyReward lowerF H (π.act H)
  let D₁ := (G₁ ∩ H₄') ×ˢ E_high; let D₂ := (G₁ \ H₄') ×ˢ E_low
  have hD1_meas : MeasurableSet D₁ := (hG1_meas.inter hH4_meas).prod hE_high_meas
  have hD2_meas : MeasurableSet D₂ := (hG1_meas.diff hH4_meas).prod hE_low_meas
  have hD_disj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
  have hR_meas : Measurable R :=
    (measurable_offlineOptVal lowerBound_assumptionOne (halfCap_nonneg T)).sub
      (π.measurable_policyReward lowerBound_assumptionOne)
  have hR_int : Integrable R (Measure.pi fun _ : Fin T ↦ infSuppMeasure) :=
    (integrable_offlineOptVal lowerBound_assumptionOne (halfCap_nonneg T) _).sub
      (π.integrable_policyReward lowerBound_assumptionOne _)
  have hmp := measurePreserving_splitMerge infSuppMeasure hMN
  have hR_comp_int : Integrable (fun p ↦ R (splitMerge hMN p)) (μ₁.prod μ₂) :=
    (integrable_map_measure hR_meas.aestronglyMeasurable
      (measurable_splitMerge hMN).aemeasurable).mp (hmp.map_eq.symm ▸ hR_int)
  have hreg_eq : expectedRegret lowerX lowerF lowerG (halfCap T) (fun _ ↦ infSuppMeasure) π =
      ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) := by
    rw [expectedRegret_def]
    have h := integral_map (μ := μ₁.prod μ₂) (measurable_splitMerge hMN).aemeasurable
      (f := R) (by rw [hmp.map_eq]; exact hR_meas.aestronglyMeasurable)
    rw [hmp.map_eq] at h; exact h
  have hD_mass : α / 4 ≤ (μ₁.prod μ₂).real (D₁ ∪ D₂) := by
    rw [measureReal_union hD_disj hD2_meas]
    have hm1 : (μ₁.prod μ₂).real D₁ = μ₁.real (G₁ ∩ H₄') * μ₂.real E_high := by
      simp [D₁, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hm2 : (μ₁.prod μ₂).real D₂ = μ₁.real (G₁ \ H₄') * μ₂.real E_low := by
      simp [D₂, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    have hdisj_G1 : Disjoint (G₁ ∩ H₄') (G₁ \ H₄') := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hsplit : μ₁.real (G₁ ∩ H₄') + μ₁.real (G₁ \ H₄') = μ₁.real G₁ := by
      rw [← measureReal_union (μ := μ₁) hdisj_G1 (hG1_meas.diff hH4_meas), Set.inter_union_sdiff]
    rw [hm1, hm2]
    calc α / 4 = (1 / 2) * (α / 2) := by ring
      _ ≤ μ₁.real G₁ * (α / 2) := mul_le_mul_of_nonneg_right hμ1_G1 (by positivity)
      _ = μ₁.real (G₁ ∩ H₄') * (α / 2) + μ₁.real (G₁ \ H₄') * (α / 2) := by rw [← add_mul, hsplit]
      _ ≤ μ₁.real (G₁ ∩ H₄') * μ₂.real E_high + μ₁.real (G₁ \ H₄') * μ₂.real E_low :=
          add_le_add (mul_le_mul_of_nonneg_left hμ2_high ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left hμ2_low ENNReal.toReal_nonneg)
  have hint_ge : v * (α / 4) ≤ ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) := by
    calc v * (α / 4) ≤ v * (μ₁.prod μ₂).real (D₁ ∪ D₂) := mul_le_mul_of_nonneg_left hD_mass hv_nn
      _ = ∫ _p in D₁ ∪ D₂, v ∂(μ₁.prod μ₂) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in D₁ ∪ D₂, R (splitMerge hMN p) ∂(μ₁.prod μ₂) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hR_comp_int.integrableOn
            (hD1_meas.union hD2_meas) fun ⟨h₁, h₂⟩ hp ↦ hp.elim
              (fun h ↦ regret_on_high_branch rfl hMN hT_64 hk_ge hp2_hi π h.1.1 h.1.2 h.2)
              (fun h ↦ regret_on_low_branch rfl hMN hT_64 hk_ge hp2_lo π h.1.1 h.1.2 h.2)
      _ ≤ ∫ p, R (splitMerge hMN p) ∂(μ₁.prod μ₂) :=
          setIntegral_le_integral hR_comp_int (Eventually.of_forall fun p ↦
            sub_nonneg.mpr (offlineOptVal_ge_of_feasible lowerBound_assumptionOne (π.feasible _)))
  rw [hreg_eq]; refine le_trans ?_ hint_ge
  have hlogT_pos : 0 < Real.log (T : ℝ) :=
    Real.log_pos (by linarith [show (64 : ℝ) ≤ T by exact_mod_cast hT_64])
  have hΔ_ge : 1 / (4 * (Real.log (T : ℝ)) ^ 2) ≤ Δ := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2_le : (k : ℝ) + 2 ≤ 2 * Real.log (T : ℝ) := by
      linarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]]
    linarith [mul_le_mul hk_log hk2_le (by positivity) hlogT_pos.le]
  have hv_ge : √(T : ℝ) / (48 * (Real.log (T : ℝ)) ^ 2) ≤ v := by
    calc √(T : ℝ) / (48 * (Real.log (T : ℝ)) ^ 2)
        = (1 / (4 * (Real.log (T : ℝ)) ^ 2)) * ((1 / 4) * (√(T : ℝ) / 3)) := by ring
      _ ≤ Δ * ((1 / 4) * ((M : ℝ) * infSuppMeasure.real (tierTwoSet k))) :=
          mul_le_mul hΔ_ge (mul_le_mul_of_nonneg_left hMp2_ge (by norm_num))
            (by positivity) (by positivity)
      _ = v := by dsimp only [v]; ring
  calc α / 192 * √(T : ℝ) / (Real.log (T : ℝ)) ^ 2
      = (√(T : ℝ) / (48 * (Real.log (T : ℝ)) ^ 2)) * (α / 4) := by ring
    _ ≤ v * (α / 4) := mul_le_mul_of_nonneg_right hv_ge (by positivity)

/-- Existential-instance form of **Proposition `prop:infinitesupportlower`**: there exists an
instance satisfying `AssumptionOne` and `ZeroActionNonneg` together with an infinite-support
stationary probability distribution achieving expected regret `Ω(√T / (log T)^2)`. -/
theorem prop_infinitesupportlower_exists :
    ∃ (k m : ℕ) (Θ : Type) (_ : MetricSpace Θ) (_ : MeasurableSpace Θ) (_ : BorelSpace Θ)
      (X : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Θ → ℝ) (g : (Fin k → ℝ) → Θ → Fin m → ℝ)
      (q : ℝ) (c : ℕ → Fin m → ℝ) (P : Measure Θ),
      AssumptionOne X f g q ∧ ZeroActionNonneg f ∧ (∀ T i, 0 ≤ c T i) ∧
      IsProbabilityMeasure P ∧ Set.Infinite {θ : Θ | 0 < P {θ}} ∧
      ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ π : CausalPolicy X g (c T) (T := T),
        C * √(T : ℝ) / (Real.log (T : ℝ)) ^ 2 ≤
          expectedRegret X f g (c T) (fun _ ↦ P) π :=
  ⟨1, 1, Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
    lowerX, lowerF, lowerG, 1, halfCap, infSuppMeasure,
    lowerBound_assumptionOne, lowerBound_zeroActionNonneg, halfCap_nonneg,
    isProbabilityMeasure_infSuppMeasure, infinite_atoms_infSuppMeasure,
    prop_infinitesupportlower⟩

end Papers.arxiv_2012_06961
