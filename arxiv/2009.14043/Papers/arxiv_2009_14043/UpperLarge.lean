module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Boeckenhauer, Elisabet
   Burjons, Fabian Frei, Juraj Hromkovic, Henri Lotze, Peter Rossmanith, "Online Simple Knapsack
   with Reservation Costs", arXiv:2009.14043, https://arxiv.org/abs/2009.14043. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_14043.Trigger
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Large Reservation Costs (`φ - 1 ≤ α < 1`)

This module formalizes Section 2.3 (Algorithm 3 `fig:Alub`, Lemma 9 `lem:res_size_bigalpha`,
Lemma 10 `lem:order2`, and Theorem 11 `thm:ublarge`) of Boeckenhauer, Burjons, Frei, Hromkovic,
Lotze, and Rossmanith, *Online Simple Knapsack with Reservation Costs* (`arXiv:2009.14043`),
using Mathlib's `Real.goldenRatio` (`φ`).

## Main definitions

* `algLarge`: Algorithm 3 (`fig:Alub`), defined as `triggerAlg α (1 - α)`.

## Main results

* `lem_res_size_bigalpha`: the total reserved size `R` of Algorithm 3 is always `< 1` (in
  particular `≤ 1`).
* `lem_order2`: prefix-sorting reduction preserving competitive ratio `> 1 / (1 - α)`.
* `thm_ublarge`: Algorithm 3 achieves competitive ratio at most `1 / (1 - α)` for
  `φ - 1 ≤ α < 1`.
* `algLarge_isNonrejecting`: Algorithm 3 is nonrejecting for `φ - 1 ≤ α < 1`.
-/

public section

namespace Papers.arxiv_2009_14043

/-- Algorithm 3 (`fig:Alub`, `main.tex:1116-1132`): threshold-trigger algorithm with threshold
`τ = 1 - α`. -/
noncomputable def algLarge (α : ℝ) : OnlineAlgorithm :=
  triggerAlg α (1 - α)

/-- Helper: `(φ - 1)^2 + (φ - 1) - 1 = 0`. -/
theorem goldenRatio_sub_one_sq :
    (Real.goldenRatio - 1) ^ 2 + (Real.goldenRatio - 1) - 1 = 0 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  linarith

/-- Helper: `1 / 2 < φ - 1`. -/
theorem half_lt_goldenRatio_sub_one : (1 : ℝ) / 2 < Real.goldenRatio - 1 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  nlinarith

/-- For `φ - 1 ≤ α`, we have `0 ≤ α^2 + α - 1`. -/
theorem goldenRatio_quad_nonneg {α : ℝ} (hα : Real.goldenRatio - 1 ≤ α) :
    0 ≤ α ^ 2 + α - 1 := by
  have h0 := goldenRatio_sub_one_sq
  have hpos : 0 < Real.goldenRatio - 1 := lt_trans (by norm_num) half_lt_goldenRatio_sub_one
  nlinarith

/-- Lemma 9 (`lem:res_size_bigalpha`, `main.tex:1134-1137`): For Algorithm 3 (`fig:Alub`),
the total reserved size `R` is strictly less than `1` (hence never larger than `1`). -/
theorem lem_res_size_bigalpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) :
    (algLarge α).reservedSum xs < 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h := triggerAlg_reservedSum_lt hα0 hα1 h1α hxs
  rwa [div_self (ne_of_gt h1α)] at h

/-- Lemma 10 (`lem:order2`, `main.tex:1155-1163`): If `xs` triggers Algorithm 3 at `k` and has
competitive ratio strictly larger than `1 / (1 - α)`, then permuting the first `k` elements into
decreasing order yields a valid instance triggering at `k` with competitive ratio strictly larger
than `1 / (1 - α)`. -/
theorem lem_order2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α (1 - α) xs k)
    (hbad : (1 / (1 - α)) * (algLarge α).gain α xs < optGain xs) :
    ∃ (ys : List ℝ) (hlen : ys.length = xs.length),
      ValidInstance ys ∧
      (ys.take k.val).Perm (xs.take k.val) ∧
      ys.drop k.val = xs.drop k.val ∧
      (∀ i j : Fin ys.length, i.val < j.val → j.val < k.val → ys[j] ≤ ys[i]) ∧
      IsTriggerAt α (1 - α) ys ⟨k.val, hlen.symm ▸ k.isLt⟩ ∧
      (1 / (1 - α)) * (algLarge α).gain α ys < optGain ys := by
  obtain ⟨ys, hlen, hys, hperm, hdrop, hdec, htrig_y, hgain_y, hopt_y⟩ :=
    triggerAlg_sort_prefix hα0 hα1.le hxs htrig
  refine ⟨ys, hlen, hys, hperm, hdrop, hdec, htrig_y, ?_⟩
  unfold algLarge at hbad ⊢
  rw [hgain_y, hopt_y]
  exact hbad

/-- Case-1 algebraic bound for Algorithm 3: if `optGain (xs.take (m+2)) + xs[m] > 1` where
`m + 1` triggers packing, then `optGain (xs.take (m+2)) - α * (xs.take (m+1)).sum ≥ 1 - α`. -/
private theorem algLarge_case1_bound {α : ℝ} (hφ : Real.goldenRatio - 1 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {m : ℕ} (hk : m + 1 < xs.length)
    (htrig : IsTriggerAt α (1 - α) xs ⟨m + 1, hk⟩)
    (hover : 1 < optGain (xs.take (m + 2)) + xs[m]'(Nat.lt_of_succ_lt hk)) :
    1 - α ≤ optGain (xs.take (m + 2)) - α * (xs.take (m + 1)).sum := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hquad : 0 ≤ α ^ 2 + α - 1 := goldenRatio_quad_nonneg hφ
  have hm_lt : m < xs.length := Nat.lt_of_succ_lt hk
  have hxm_nn : 0 ≤ xs[m]'hm_lt := hxs.getElem_nonneg ⟨m, hm_lt⟩
  have hnot_trig_m : xs[m]'hm_lt + (1 - α) * (xs.take m).sum < 1 - α := by
    have := (isTriggerAt_iff.mp htrig).1 ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
    simpa using this
  have hR_split : (xs.take (m + 1)).sum = (xs.take m).sum + xs[m]'hm_lt := by
    rw [List.take_succ_eq_append_getElem hm_lt, List.sum_append, List.sum_singleton]
  rw [hR_split]
  have hα_pos : 0 < α := lt_of_lt_of_le (lt_trans (by norm_num) half_lt_goldenRatio_sub_one) hφ
  suffices h : 0 ≤ (1 - α) * (optGain (xs.take (m + 2)) - α * ((xs.take m).sum + xs[m]'hm_lt) -
      (1 - α)) by nlinarith
  nlinarith

/-- Helper: given `zs = ys.take m ++ [ys[m+1]]` (removing `ys[m]`), any optimal packing of `zs`
lifts to a feasible packing of `ys.take (m + 2)` disjoint from index `m`. -/
theorem exists_lifted_dropM_packing {ys : List ℝ} {m : ℕ} (hk : m + 1 < ys.length) :
    let tk := ys.take (m + 2)
    let zs := ys.take m ++ [ys[m + 1]'hk]
    ∃ T : Finset (Fin tk.length),
      (⟨m, by simp [tk, List.length_take]; omega⟩ : Fin tk.length) ∉ T ∧
      packingSum tk T ≤ 1 ∧ packingSum tk T = optGain zs := by
  classical
  intro tk zs
  obtain ⟨S, hSle, hSeq⟩ := exists_optPacking zs
  have htk_len : tk.length = m + 2 := by simp [tk, List.length_take]; omega
  have hzs_len : zs.length = m + 1 := by simp [zs, List.length_take]; omega
  let f : Fin zs.length ↪ Fin tk.length :=
    ⟨fun j => if j.val < m then ⟨j.val, by omega⟩ else ⟨m + 1, by omega⟩, by
      intro a b hab
      apply Fin.ext
      have ha : a.val < m + 1 := by omega
      have hb : b.val < m + 1 := by omega
      have hval := congrArg Fin.val hab
      dsimp only at hval
      by_cases ham : a.val < m <;> by_cases hbm : b.val < m <;> simp [ham, hbm] at hval <;> omega⟩
  have hf_val : ∀ j : Fin zs.length, (f j).val = if j.val < m then j.val else m + 1 := by
    intro j
    change (if j.val < m then (⟨j.val, by omega⟩ : Fin tk.length)
      else ⟨m + 1, by omega⟩).val = _
    split_ifs <;> rfl
  have hf_get : ∀ j : Fin zs.length, tk[f j] = zs[j] := by
    intro j
    have hj : j.val < m + 1 := by omega
    have hlen_tm : (ys.take m).length = m := by simp [List.length_take]; omega
    by_cases hjm : j.val < m
    · have hfv : (f j).val = j.val := by simp [hf_val, hjm]
      have h1 : tk[f j] = ys[j.val]'(by omega) := by
        simp only [tk, Fin.getElem_fin, List.getElem_take, hfv]
      have h2 : zs[j] = ys[j.val]'(by omega) := by
        simp only [zs, Fin.getElem_fin,
          List.getElem_append_left (by omega : j.val < (ys.take m).length), List.getElem_take]
      rw [h1, h2]
    · have hjeq : j.val = m := by omega
      have hfv : (f j).val = m + 1 := by simp [hf_val, hjm]
      have h1 : tk[f j] = ys[m + 1]'hk := by
        simp only [tk, Fin.getElem_fin, List.getElem_take, hfv]
      have h2 : zs[j] = ys[m + 1]'hk := by
        have hlen_le : (ys.take m).length ≤ j.val := by omega
        change (ys.take m ++ [ys[m + 1]'hk])[j.val] = ys[m + 1]'hk
        rw [List.getElem_append_right hlen_le]
        simp [hlen_tm, hjeq]
      rw [h1, h2]
  refine ⟨S.map f, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
    have hval := congrArg Fin.val hj
    rw [hf_val] at hval
    dsimp only at hval
    split_ifs at hval <;> omega
  · have hsum : packingSum tk (S.map f) = packingSum zs S := by
      rw [packingSum_eq_sum, packingSum_eq_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => hf_get j
    rw [hsum]; exact hSle
  · have hsum : packingSum tk (S.map f) = packingSum zs S := by
      rw [packingSum_eq_sum, packingSum_eq_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => hf_get j
    rw [hsum, hSeq]

/-- Helper: if `ys` triggers `τ` at `m + 1` and `τ ≤ ys[m + 1] + (1 - α) * (ys.take m).sum`,
then `zs = ys.take m ++ [ys[m + 1]]` is valid and triggers `τ` at index `m`. -/
theorem dropM_isTriggerAt {α τ : ℝ} {ys : List ℝ} (hys : ValidInstance ys)
    {m : ℕ} (hk : m + 1 < ys.length) (htrig : IsTriggerAt α τ ys ⟨m + 1, hk⟩)
    (hstill : τ ≤ ys[m + 1]'hk + (1 - α) * (ys.take m).sum) :
    let zs := ys.take m ++ [ys[m + 1]'hk]
    ValidInstance zs ∧
    IsTriggerAt α τ zs ⟨m, by simp [zs, List.length_take]; omega⟩ := by
  intro zs
  have hlen_tm : (ys.take m).length = m := by simp [List.length_take]; omega
  constructor
  · rw [validInstance_iff]
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact validInstance_iff.mp hys x (List.mem_of_mem_take hx1)
    · rw [List.mem_singleton.mp hx2]
      exact ⟨hys.getElem_nonneg ⟨m + 1, hk⟩, hys.getElem_le_one ⟨m + 1, hk⟩⟩
  · rw [isTriggerAt_iff]
    constructor
    · intro j hjm
      have hj_lt : j.val < m := hjm
      have hget : zs[j] = ys[j.val]'(by omega) := by
        simp only [zs, Fin.getElem_fin,
          List.getElem_append_left (by omega : j.val < (ys.take m).length), List.getElem_take]
      have htake : zs.take j.val = ys.take j.val := by
        simp only [zs, List.take_append_of_le_length (by omega : j.val ≤ (ys.take m).length),
          List.take_take, Nat.min_eq_left hj_lt.le]
      rw [hget, htake]
      have hlt_fin : (⟨j.val, by omega⟩ : Fin ys.length) < ⟨m + 1, hk⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact (isTriggerAt_iff.mp htrig).1 ⟨j.val, by omega⟩ hlt_fin
    · have hget : zs[m]'(by simp [zs, List.length_take]; omega) = ys[m + 1]'hk := by
        simp only [zs, List.getElem_append_right (by omega : (ys.take m).length ≤ m), hlen_tm,
          Nat.sub_self, List.getElem_singleton]
      have htake : zs.take m = ys.take m := by
        simp only [zs, List.take_append_of_le_length (by omega : m ≤ (ys.take m).length),
          List.take_take, Nat.min_self]
      simpa [Fin.getElem_fin, hget, htake] using hstill

/-- Core inductive theorem for Algorithm 3: whenever `xs` triggers packing at `k`,
the achieved gain is at least `1 - α`. -/
theorem algLarge_trigger_gain_ge {α : ℝ} (hφ : Real.goldenRatio - 1 ≤ α) (hα1 : α < 1)
    {xs : List ℝ} (hxs : ValidInstance xs) {k : Fin xs.length}
    (htrig : IsTriggerAt α (1 - α) xs k) :
    1 - α ≤ (algLarge α).gain α xs := by
  classical
  have hα0 : 0 < α := lt_of_lt_of_le (lt_trans (by norm_num) half_lt_goldenRatio_sub_one) hφ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα_half : 1 / 2 < α := lt_of_lt_of_le half_lt_goldenRatio_sub_one hφ
  suffices h : ∀ (n : ℕ) (xs : List ℝ), ValidInstance xs →
      ∀ (k : Fin xs.length), k.val = n → IsTriggerAt α (1 - α) xs k →
      1 - α ≤ optGain (xs.take (k.val + 1)) - α * (xs.take k.val).sum by
    unfold algLarge
    rw [triggerAlg_isTriggerAt_gain hxs htrig]
    exact h k.val xs hxs k rfl htrig
  intro n
  induction n with
  | zero =>
    intro xs hxs k hk0 htrig
    have hge : 1 - α ≤ xs[k] := by
      have h2 := (isTriggerAt_iff.mp htrig).2
      rw [hk0, List.take_zero, List.sum_nil, mul_zero, add_zero] at h2
      exact h2
    have hopt : xs[k] ≤ optGain (xs.take (k.val + 1)) := by
      have hlen : 0 < (xs.take (k.val + 1)).length := by
        rw [List.length_take]; omega
      have hget : (xs.take (k.val + 1))[0]'hlen = xs[k] := by
        rw [List.getElem_take]; simp only [Fin.getElem_fin, hk0]
      rw [← hget]
      exact getElem_le_optGain (hxs.take (k.val + 1)) ⟨0, hlen⟩
    have hopt0 : xs[k] ≤ optGain (xs.take 1) := by simpa [hk0] using hopt
    simp only [hk0, List.take_zero, List.sum_nil, mul_zero, sub_zero, zero_add]
    linarith
  | succ m ih =>
    intro xs hxs k hkm htrig
    obtain ⟨ys, hlen_y, hys, _, _, hdec, htrig_y, hgain_y, _⟩ :=
      triggerAlg_sort_prefix hα0 hα1.le hxs htrig
    let ky : Fin ys.length := ⟨k.val, hlen_y.symm ▸ k.isLt⟩
    have hgain_eq : optGain (ys.take (ky.val + 1)) - α * (ys.take ky.val).sum =
        optGain (xs.take (k.val + 1)) - α * (xs.take k.val).sum := by
      rw [← triggerAlg_isTriggerAt_gain hys htrig_y, ← triggerAlg_isTriggerAt_gain hxs htrig]
      exact hgain_y
    rw [← hgain_eq]
    have hky_len : m + 1 < ys.length := hkm ▸ ky.isLt
    have hm_lt : m < ys.length := Nat.lt_of_succ_lt hky_len
    set tk := ys.take (m + 2)
    have htk_eq : ys.take (ky.val + 1) = tk := by simp [tk, ky, hkm]
    have htk_k : ys.take ky.val = ys.take (m + 1) := by simp [ky, hkm]
    rw [htk_eq, htk_k]
    have htk_len : tk.length = m + 2 := by simp [tk, List.length_take]; omega
    have htk_val : ValidInstance tk := hys.take (m + 2)
    have hR_lt_one : (ys.take (m + 1)).sum < 1 := by
      have h1 := lem_res_size_bigalpha hα0.le hα1 hys
      unfold algLarge at h1
      rw [triggerAlg_isTriggerAt_reservedSum htrig_y] at h1
      simpa [ky, hkm] using h1
    have hR_split : (ys.take (m + 1)).sum = (ys.take m).sum + ys[m]'hm_lt := by
      rw [List.take_succ_eq_append_getElem hm_lt, List.sum_append, List.sum_singleton]
    have htrig_ge : 1 - α ≤ ys[m + 1]'hky_len + (1 - α) * (ys.take (m + 1)).sum := by
      have := (isTriggerAt_iff.mp htrig_y).2
      simpa [ky, hkm] using this
    have htk_sum : tk.sum = (ys.take (m + 1)).sum + ys[m + 1]'hky_len := by
      change (ys.take (m + 1 + 1)).sum = _
      rw [List.take_succ_eq_append_getElem hky_len, List.sum_append, List.sum_singleton]
    by_cases hall_fit : tk.sum ≤ 1
    · rw [optGain_eq_sum_of_sum_le_one htk_val hall_fit, htk_sum]
      linarith
    push Not at hall_fit
    have htrig_m1 : IsTriggerAt α (1 - α) ys ⟨m + 1, hky_len⟩ := by
      convert htrig_y using 1; exact Fin.ext hkm.symm
    let idxM : Fin tk.length := ⟨m, by omega⟩
    let idxK : Fin tk.length := ⟨m + 1, by omega⟩
    have htk_get : ∀ i : Fin tk.length, tk[i] = ys[i.val]'(by omega) := fun i => List.getElem_take
    -- Case A: Removing ys[m] still triggers packing (handles ys[m] = 0 and Case 2a uniformly!)
    by_cases hstill : 1 - α ≤ ys[m + 1]'hky_len + (1 - α) * (ys.take m).sum
    · set zs := ys.take m ++ [ys[m + 1]'hky_len]
      have ⟨hzs_val, hzs_trig⟩ := dropM_isTriggerAt hys hky_len htrig_m1 hstill
      have hzs_len : zs.length = m + 1 := by simp [zs, List.length_take]; omega
      have hih := ih zs hzs_val ⟨m, by omega⟩ rfl hzs_trig
      have hzs_tk1 : zs.take (m + 1) = zs := List.take_of_length_le (by omega)
      have hzs_tkm : zs.take m = ys.take m := by
        have hlen_tm : (ys.take m).length = m := by simp [List.length_take]; omega
        simp only [zs, List.take_append_of_le_length (by omega : m ≤ (ys.take m).length),
          List.take_take, Nat.min_self]
      rw [hzs_tk1, hzs_tkm] at hih
      obtain ⟨T, hTnotM, hTle, hTeq⟩ := exists_lifted_dropM_packing hky_len
      by_cases hTfit : packingSum tk T + ys[m]'hm_lt ≤ 1
      · have hins_sum : packingSum tk (insert idxM T) = ys[m]'hm_lt + packingSum tk T := by
          rw [packingSum_insert tk hTnotM, htk_get idxM]
        have hle_opt : ys[m]'hm_lt + optGain zs ≤ optGain tk := by
          rw [← hTeq, ← hins_sum]
          exact le_optGain (by linarith)
        have hxm_nn : 0 ≤ ys[m]'hm_lt := hys.getElem_nonneg ⟨m, hm_lt⟩
        rw [hR_split]
        nlinarith
      · push Not at hTfit
        have hT_le_opt : packingSum tk T ≤ optGain tk := le_optGain hTle
        exact algLarge_case1_bound hφ hα1 hys hky_len htrig_m1 (by linarith)
    · -- Now removing ys[m] does NOT trigger packing!
      push Not at hstill
      have hxm_pos : 0 < ys[m]'hm_lt := by nlinarith
      -- Split Case 1 vs Case 2b on whether some optimal packing excludes idxM
      by_cases hcase1 : ∃ S : Finset (Fin tk.length),
          packingSum tk S ≤ 1 ∧ packingSum tk S = optGain tk ∧ idxM ∉ S
      · obtain ⟨S, hSle, hSeq, hnotM⟩ := hcase1
        have hover : 1 < optGain tk + ys[m]'hm_lt := by
          by_contra hfitM
          push Not at hfitM
          have hsum_ins : packingSum tk (insert idxM S) = ys[m]'hm_lt + packingSum tk S := by
            rw [packingSum_insert tk hnotM, htk_get idxM]
          have hle_opt := le_optGain (xs := tk) (S := insert idxM S) (by linarith)
          linarith
        exact algLarge_case1_bound hφ hα1 hys hky_len htrig_m1 hover
      · -- Case 2b: Every optimal packing contains idxM!
        push Not at hcase1
        obtain ⟨S, hSle, hSeq⟩ := exists_optPacking tk
        have hM_in_S : idxM ∈ S := hcase1 S hSle hSeq
        -- Step 1: idxK ∈ S! Because (ys.take m).sum + ys[m+1] < 1 and > (ys.take (m+1)).sum!
        have hnot_trig_m : ys[m]'hm_lt + (1 - α) * (ys.take m).sum < 1 - α := by
          have := (isTriggerAt_iff.mp htrig_m1).1 ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
          simpa using this
        have hxm_plus_R : ys[m]'hm_lt + (ys.take (m + 1)).sum < 1 := by
          have h1 : α * ys[m]'hm_lt + (1 - α) * (ys.take (m + 1)).sum < 1 - α := by
            rw [hR_split]; linarith
          nlinarith
        have hxm_lt_xk : ys[m]'hm_lt < ys[m + 1]'hky_len := by linarith
        have hdropM_fit : (ys.take m).sum + ys[m + 1]'hky_len < 1 := by
          have htm_nn : 0 ≤ (ys.take m).sum := by
            rw [← packingSum_univ]; exact packingSum_nonneg (hys.take m) _
          nlinarith
        have hK_in_S : idxK ∈ S := by
          by_contra hnotK
          -- Without idxK, packingSum tk S ≤ (ys.take (m + 1)).sum
          have hS_le_R : packingSum tk S ≤ (ys.take (m + 1)).sum := by
            have hsum_eraseK : packingSum tk (Finset.univ.erase idxK) = (ys.take (m + 1)).sum := by
              have h1 := add_packingSum_erase tk (Finset.mem_univ idxK)
              rw [packingSum_univ, htk_sum, htk_get idxK] at h1
              linarith
            rw [← hsum_eraseK]
            refine packingSum_le_of_subset htk_val (fun i hi => ?_)
            rw [Finset.mem_erase]
            exact ⟨fun heq => hnotK (heq ▸ hi), Finset.mem_univ i⟩
          -- Meanwhile univ.erase idxM fits and has sum (ys.take m).sum + ys[m + 1] > R!
          have hsum_eraseM : packingSum tk (Finset.univ.erase idxM) =
              (ys.take m).sum + ys[m + 1]'hky_len := by
            have h1 := add_packingSum_erase tk (Finset.mem_univ idxM)
            rw [packingSum_univ, htk_sum, hR_split, htk_get idxM] at h1
            linarith
          have hle_opt := le_optGain (xs := tk) (S := Finset.univ.erase idxM)
            (hsum_eraseM.le.trans hdropM_fit.le)
          linarith
        -- Step 2: Since tk.sum > 1, some j ∉ S exists; necessarily j.val < m!
        have hex_notS : ∃ j : Fin tk.length, j ∉ S := by
          by_contra hall
          push Not at hall
          have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [hSu, packingSum_univ] at hSle
          linarith
        obtain ⟨j, hj_notS⟩ := hex_notS
        have hj_neM : j ≠ idxM := fun heq => hj_notS (heq ▸ hM_in_S)
        have hj_neK : j ≠ idxK := fun heq => hj_notS (heq ▸ hK_in_S)
        have hj_lt_m : j.val < m := by
          have h1 : j.val < m + 2 := by omega
          have h2 : j.val ≠ m := fun heq => hj_neM (Fin.ext heq)
          have h3 : j.val ≠ m + 1 := fun heq => hj_neK (Fin.ext heq)
          omega
        -- Step 3: ys[m] ≤ ys[j] (by decreasing order of first m + 1 items)
        have hxm_le_xj : ys[m]'hm_lt ≤ ys[j.val]'(by omega) := by
          have := hdec ⟨j.val, by omega⟩ ⟨m, hm_lt⟩ hj_lt_m (by simp [hkm])
          simpa using this
        -- Step 4: swapping M for j exceeds 1 (otherwise optimal without M)
        have hswapM : 1 < packingSum tk S - ys[m]'hm_lt + ys[j.val]'(by omega) := by
          by_contra hfit
          push Not at hfit
          let S' := insert j (S.erase idxM)
          have hj_not_er : j ∉ S.erase idxM := fun h => hj_notS (Finset.mem_of_mem_erase h)
          have hsumS' :
              packingSum tk S' = packingSum tk S - ys[m]'hm_lt + ys[j.val]'(by omega) := by
            have h1 := add_packingSum_erase tk hM_in_S
            rw [htk_get idxM] at h1
            rw [packingSum_insert tk hj_not_er, htk_get j]
            linarith
          have hS'le : packingSum tk S' ≤ 1 := by linarith
          have hS'ge : optGain tk ≤ packingSum tk S' := by linarith
          have hS'eq : packingSum tk S' = optGain tk := le_antisymm (le_optGain hS'le) hS'ge
          have hM_not_S' : idxM ∉ S' := by
            simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            exact ⟨hj_neM.symm, fun h _ => h rfl⟩
          exact hM_not_S' (hcase1 S' hS'le hS'eq)
        -- Step 5: ys[j] ≤ ys[m + 1] (since (S.erase idxK) ∪ {j} ⊆ univ.erase idxK fits as R < 1!)
        have hxj_le_xk : ys[j.val]'(by omega) ≤ ys[m + 1]'hky_len := by
          let S'' := insert j (S.erase idxK)
          have hj_not_er : j ∉ S.erase idxK := fun h => hj_notS (Finset.mem_of_mem_erase h)
          have hsub_erK : S'' ⊆ Finset.univ.erase idxK := by
            intro r hr
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ r⟩
            rcases Finset.mem_insert.mp hr with rfl | hr2
            · exact hj_neK
            · exact (Finset.mem_erase.mp hr2).1
          have hsum_eraseK : packingSum tk (Finset.univ.erase idxK) = (ys.take (m + 1)).sum := by
            have h1 := add_packingSum_erase tk (Finset.mem_univ idxK)
            rw [packingSum_univ, htk_sum, htk_get idxK] at h1
            linarith
          have hS''le : packingSum tk S'' ≤ 1 := by
            have h1 := packingSum_le_of_subset htk_val hsub_erK
            linarith
          have hsumS'' : packingSum tk S'' =
              packingSum tk S - ys[m + 1]'hky_len + ys[j.val]'(by omega) := by
            have h1 := add_packingSum_erase tk hK_in_S
            rw [htk_get idxK] at h1
            rw [packingSum_insert tk hj_not_er, htk_get j]
            linarith
          have hle_opt := le_optGain hS''le
          linarith
        -- Step 6: Final algebra (clearing 1 - α > 0)!
        have hxj_nn : 0 ≤ ys[j.val]'(by omega) := hys.getElem_nonneg ⟨j.val, by omega⟩
        rw [← hSeq]
        suffices hgoal : 0 ≤ (1 - α) * (packingSum tk S - α * (ys.take (m + 1)).sum - (1 - α)) by
          nlinarith
        have hxm_lb : ys[m + 1]'hky_len + (1 - α) * (ys.take (m + 1)).sum - (1 - α) <
            (1 - α) * ys[m]'hm_lt := by
          rw [hR_split]; linarith
        nlinarith

/-- Theorem 11 (`thm:ublarge`, `main.tex:1230-1234`): Algorithm 3 (`fig:Alub`) achieves competitive
ratio at most `1 / (1 - α)` for all `φ - 1 ≤ α < 1`. -/
theorem thm_ublarge {α : ℝ} (hφ : Real.goldenRatio - 1 ≤ α) (hα1 : α < 1) :
    IsCompetitive α (algLarge α) (1 / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα0 : 0 < α := lt_of_lt_of_le (lt_trans (by norm_num) half_lt_goldenRatio_sub_one) hφ
  rw [isCompetitive_iff]
  refine ⟨div_pos one_pos h1α, fun xs hxs => ?_⟩
  rcases noTrigger_or_exists_isTriggerAt α (1 - α) xs with hnt | ⟨k, htrig⟩
  · -- No trigger: R < 1 so all items fit, OPT = xs.sum, ALG = (1 - α) * xs.sum
    have hR : (algLarge α).reservedSum xs < 1 := lem_res_size_bigalpha hα0.le hα1 hxs
    have hsum_eq : (algLarge α).reservedSum xs = xs.sum := by
      unfold algLarge
      rw [OnlineAlgorithm.reservedSum_eq, (triggerAlg_noTrigger_indices hnt).2, packingSum_univ]
    have hsum_le : xs.sum ≤ 1 := by linarith
    have hgain : (algLarge α).gain α xs = (1 - α) * xs.sum :=
      triggerAlg_noTrigger_gain hxs hnt hsum_le
    rw [optGain_eq_sum_of_sum_le_one hxs hsum_le, hgain]
    have hcancel : 1 / (1 - α) * ((1 - α) * xs.sum) = xs.sum := by
      field_simp [ne_of_gt h1α]
    rw [hcancel]
  · -- Triggered at k: gain ≥ 1 - α, so (1 / (1 - α)) * gain ≥ 1 ≥ optGain xs
    have hgain := algLarge_trigger_gain_ge hφ hα1 hxs htrig
    have hopt := optGain_le_one xs
    have h1 : 1 ≤ 1 / (1 - α) * (algLarge α).gain α xs := by
      have : 1 / (1 - α) * (1 - α) = 1 := by field_simp [ne_of_gt h1α]
      calc (1 : ℝ) = 1 / (1 - α) * (1 - α) := this.symm
        _ ≤ 1 / (1 - α) * (algLarge α).gain α xs :=
          mul_le_mul_of_nonneg_left hgain (div_pos one_pos h1α).le
    exact hopt.trans h1

/-- Algorithm 3 (`fig:Alub`) is nonrejecting for all `φ - 1 ≤ α < 1`. -/
theorem algLarge_isNonrejecting {α : ℝ} (hφ : Real.goldenRatio - 1 ≤ α) (hα1 : α < 1) :
    (algLarge α).IsNonrejecting := by
  have hα0 : 0 < α := lt_of_lt_of_le (lt_trans (by norm_num) half_lt_goldenRatio_sub_one) hφ
  unfold algLarge
  refine triggerAlg_isNonrejecting_of_opt_gt_reserved fun xs hxs k htrig => ?_
  have hgain := algLarge_trigger_gain_ge hφ hα1 hxs htrig
  unfold algLarge at hgain
  rw [triggerAlg_isTriggerAt_gain hxs htrig] at hgain
  have hR := lem_res_size_bigalpha hα0.le hα1 hxs
  unfold algLarge at hR
  rw [triggerAlg_isTriggerAt_reservedSum htrig] at hR
  nlinarith

end Papers.arxiv_2009_14043
