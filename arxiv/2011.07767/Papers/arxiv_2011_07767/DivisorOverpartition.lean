module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.DivisorTwoModFour

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Section 6: Overpartition Identity (Proposition 2.7) and Odd-Smallest-Part Identity

This module establishes the `c = z = 1` and `c = 1, z = -1` specializations of `(6.1)` together
with Proposition 2.7 (`(2.9)`) and Proposition 6.1 from Sections 2.1 and 6 of `arXiv:2011.07767`
under standard Lean axioms:

- `overpartition_qseries` (`(6.4)`), `proposition_2_7` (`(2.9)`), `proposition_2_7_four` (`n = 4`),
  and `proposition_2_7_zero_fails` (`n = 0` boundary disproof).
- `odd_smallest_distinct_qseries` (`(6.7)`) and `proposition_6_1` (Dixit--Maji `(5.8)`).

## Main declarations

- `Papers.«arxiv-2011.07767».overpartition_qseries`
- `Papers.«arxiv-2011.07767».proposition_2_7`
- `Papers.«arxiv-2011.07767».proposition_2_7_four`
- `Papers.«arxiv-2011.07767».proposition_2_7_zero_fails`
- `Papers.«arxiv-2011.07767».odd_smallest_distinct_qseries`
- `Papers.«arxiv-2011.07767».proposition_6_1`

## Source correspondence

Source file: `main.tex`:
- Section 2.1 (`L481–502`): Proposition 2.7 (`(2.9)`) and `n = 4` table.
- Section 6 (`L1313–1404`): eqs. `(6.4)`, `(6.7)`, and Proposition 6.1.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Overpartition Generating Function and Proposition 2.7 -/

private def overpTerm (s q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then s ^ k * q ^ ((L + 1) * (k + 1))
  else if k = 0 then 1 else 2 * s ^ k * q ^ ((i.1 + 1) * k)

private def overpG (s q : ℂ) (t : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  ∏ i : Fin (t.1 + 1), overpTerm s q t.1 i (t.2 i)

private lemma overpTerm_summable_norm {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖overpTerm s q L i k‖ := by
  have hqi : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  have hS : Summable fun k : ℕ ↦ 2 * (‖q‖ ^ (i.1 + 1)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hqi).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hS
  have hsk : ‖s‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
  dsimp only [overpTerm]; split_ifs with hi hk
  · subst hi; simp only [Fin.val_last]
    rw [norm_mul, norm_pow, norm_pow, mul_add, mul_one, pow_add, pow_mul]
    have hqL : ‖q‖ ^ (L + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h1 : ‖s‖ ^ k * ((‖q‖ ^ (L + 1)) ^ k * ‖q‖ ^ (L + 1)) ≤
        1 * ((‖q‖ ^ (L + 1)) ^ k * 1) := by gcongr
    linarith [pow_nonneg (pow_nonneg (norm_nonneg q) (L + 1)) k]
  · subst hk; simp
  · rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_mul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsk (by norm_num))
      (by positivity)).trans_eq (by ring)

private lemma overpTerm_tsum {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, overpTerm s q L i k) =
      if i = Fin.last L then q ^ (L + 1) / (1 - s * q ^ (L + 1))
      else (1 + s * q ^ (i.1 + 1)) / (1 - s * q ^ (i.1 + 1)) := by
  have hsq : ‖s * q ^ (i.1 + 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hs).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _))
  have h1sq : 1 - s * q ^ (i.1 + 1) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hsq; exact lt_irrefl 1 hsq
  have hS := (overpTerm_summable_norm hs hq L i).of_norm
  split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hsq
    have h1 : (fun k : ℕ ↦ overpTerm s q L (Fin.last L) k) =
        fun k ↦ q ^ (L + 1) * (s * q ^ (L + 1)) ^ k := by
      ext k; simp only [overpTerm, ↓reduceIte]; rw [mul_pow, pow_mul, pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hsq, div_eq_mul_inv]
  · rw [hS.tsum_eq_zero_add]
    have h0 : overpTerm s q L i 0 = 1 := by simp [overpTerm, hi]
    have h1 : (fun k : ℕ ↦ overpTerm s q L i (k + 1)) =
        fun k ↦ (2 * s * q ^ (i.1 + 1)) * (s * q ^ (i.1 + 1)) ^ k := by
      ext k; simp only [overpTerm, hi, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [mul_pow, pow_mul, pow_succ', pow_succ']; ring
    rw [h0, h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hsq]
    field_simp [h1sq]; ring

private lemma overpG_summable {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ ≤ 1 / 3) :
    Summable (overpG s q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine (summable_sigma_prod (fun _ ↦ 1) (overpTerm s q) (1 / 2 : ℝ) (2 / 3 : ℝ)
    (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1) (fun _ ↦ by norm_num)
    (overpTerm_summable_norm hs hq1) fun L ↦ ?_).congr fun t ↦ by simp [overpG]
  have hi_le : ∀ i : Fin (L + 1), (∑' k : ℕ, ‖overpTerm s q L i k‖) ≤
      if i = Fin.last L then (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ L else 2 := fun i ↦ by
    have hqi : ‖q‖ ^ (i.1 + 1) ≤ 1 / 3 := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hq
    have hqi_lt : ‖q‖ ^ (i.1 + 1) < 1 := hqi.trans_lt (by norm_num)
    have hqiR : ‖‖q‖ ^ (i.1 + 1)‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hqi_lt
    have hsk : ∀ k : ℕ, ‖s‖ ^ k ≤ 1 := fun k ↦ pow_le_one₀ (norm_nonneg s) hs
    split_ifs with hi
    · subst hi; simp only [Fin.val_last] at hqi hqi_lt hqiR ⊢
      have hS : Summable fun k : ℕ ↦ ‖q‖ ^ (L + 1) * (‖q‖ ^ (L + 1)) ^ k :=
        (summable_geometric_of_lt_one (by positivity) hqi_lt).mul_left _
      refine ((overpTerm_summable_norm hs hq1 L (Fin.last L)).tsum_le_tsum (fun k ↦ ?_) hS).trans
        ?_
      · simp only [overpTerm, ↓reduceIte, norm_mul, norm_pow]
        rw [mul_add, mul_one, pow_add, pow_mul]
        exact (mul_le_mul_of_nonneg_right (hsk k) (by positivity)).trans_eq (by ring)
      · rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqiR]
        have hinv : (1 - ‖q‖ ^ (L + 1))⁻¹ ≤ (3 / 2 : ℝ) := by
          simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) (by linarith)
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg q) hq (L + 1)) hinv (by positivity)
          (by positivity)).trans_eq (by rw [pow_succ']; ring)
    · have hS : Summable fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 2 * (1 / 3 : ℝ) ^ k :=
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 3 : ℝ) < 1)).mul_left 2).of_nonneg_of_le
          (fun k ↦ by split_ifs <;> positivity)
          fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
      refine ((overpTerm_summable_norm hs hq1 L i).tsum_le_tsum (fun k ↦ ?_) hS).trans_eq ?_
      · dsimp only [overpTerm]; simp only [hi, ↓reduceIte]; split_ifs with hk
        · simp
        · rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_mul, Complex.norm_ofNat]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hsk k) (by norm_num))
            (pow_le_pow_left₀ (by positivity) hqi k) (by positivity) (by positivity)).trans_eq
            (by ring)
      · rw [hS.tsum_eq_zero_add]
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h13 : (fun k : ℕ ↦ 2 * (1 / 3 : ℝ) ^ (k + 1)) =
            fun k ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by ext k; rw [pow_succ']; ring
        rw [h13, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    fun i _ ↦ hi_le i).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ L), mul_assoc, ← mul_pow]; norm_num

private lemma overp_L_eq {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1) (L : ℕ) :
    TauCeti.qPochhammer (-s * q) q L * q ^ (L + 1) / TauCeti.qPochhammer (s * q) q (L + 1) =
      ∑' k : Fin (L + 1) → ℕ, overpG s q ⟨L, k⟩ := by
  simp only [overpG]
  rw [← TauCeti.prod_tsum_of_summable_norm (overpTerm_summable_norm hs hq L),
    Finset.prod_congr rfl fun i _ ↦ overpTerm_tsum hs hq L i, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc, Finset.prod_div_distrib,
    div_mul_div_comm]
  have hden_split : (∏ i : Fin (L + 1), (1 - s * q ^ (i.1 + 1))) =
      (∏ i : Fin L, (1 - s * q ^ (i.1 + 1))) * (1 - s * q ^ (L + 1)) := by
    rw [Fin.prod_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
  rw [← hden_split, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 + s * q ^ (k + 1)) L,
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 - s * q ^ (k + 1)) (L + 1)]
  congr 1
  · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  · exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ']; ring

private lemma overpG_partition_term (s q : ℂ) {m : ℕ} (p : (m + 1).Partition) :
    overpG s q (rankTupleEquiv.symm ⟨m, p⟩) =
      (s ^ (p.parts.card - 1) * (2 : ℂ) ^ (p.numDistinctParts - 1)) * q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  let k : Fin (L + 1) → ℕ := fun i ↦
    if i = Fin.last L then partMult p (i.1 + 1) - 1 else partMult p (i.1 + 1)
  have hpm_last : 1 ≤ partMult p (L + 1) := by
    have hmem := Nat.Partition.largestPart_mem_parts (Nat.succ_pos m) p
    rw [hL] at hmem; exact partMult_pos_iff.mpr hmem
  rw [rankTupleEquiv_symm_apply]
  dsimp only [overpG, L]
  have hsplit : ∀ i : Fin (L + 1),
      overpTerm s q L i (k i) =
        s ^ (k i) * (if i ≠ Fin.last L ∧ k i ≠ 0 then (2 : ℂ) else 1) *
          q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := fun i ↦ by
    dsimp only [overpTerm, k]
    by_cases hi : i = Fin.last L
    · subst hi; simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Fin.val_last]
      rw [Nat.sub_add_cancel hpm_last, mul_one]
    · simp only [hi, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases hpi : partMult p (i.1 + 1) = 0
      · simp only [hpi, ↓reduceIte, not_true_eq_false, pow_zero, mul_zero, one_mul]
      · simp only [hpi, not_false_eq_true, ↓reduceIte]; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hsum_k : ∑ i : Fin (L + 1), k i = p.parts.card - 1 := by
    have h1 : (∑ i : Fin (L + 1), k i) + 1 = ∑ i : Fin (L + 1), partMult p (i.1 + 1) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hcs : ∀ j : Fin L, k j.castSucc = partMult p (j.1 + 1) := fun j ↦ by
        simp [k, Fin.castSucc_ne_last]
      rw [Finset.sum_congr rfl fun j _ ↦ hcs j]
      simp only [k, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
      rw [add_assoc, Nat.sub_add_cancel hpm_last]
    rw [sum_fin_partMult p (by omega)] at h1; omega
  have hprod_two :
      (∏ i : Fin (L + 1), if i ≠ Fin.last L ∧ k i ≠ 0 then (2 : ℂ) else 1) =
        (2 : ℂ) ^ (p.numDistinctParts - 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hnd : p.numDistinctParts =
        (Finset.univ.filter fun i : Fin (L + 1) ↦
          (if i = Fin.last L then k i + 1 else k i) ≠ 0).card := by
      have hk_eq : (⟨fun i : Fin (L + 1) ↦ if i = Fin.last L then k i + 1 else k i, by simp⟩ :
          {κ : Fin (L + 1) → ℕ // 1 ≤ κ (Fin.last L)}) = equivLargestPartEq L ⟨m + 1, ⟨p, hL⟩⟩ := by
        ext i; dsimp only [k]; split_ifs with hi
        · subst hi; dsimp; simp only [Fin.val_last, equivLargestPartEq_apply_val]
          exact Nat.sub_add_cancel hpm_last
        · rw [equivLargestPartEq_apply_val]
      have hp_eq : ((equivLargestPartEq L).symm
          ⟨fun i ↦ if i = Fin.last L then k i + 1 else k i, by simp⟩).2.1.parts = p.parts :=
        congrArg (fun x : (n : ℕ) × {q : n.Partition // q.largestPart = L + 1} ↦ x.2.1.parts)
          ((equivLargestPartEq L).symm_apply_eq.mpr hk_eq)
      rw [Nat.Partition.numDistinctParts_def, ← hp_eq, ← Nat.Partition.numDistinctParts_def,
        numDistinctParts_equivLargestPartEq_symm]
    have hsplit_set :
        (Finset.univ.filter fun i : Fin (L + 1) ↦
          (if i = Fin.last L then k i + 1 else k i) ≠ 0) =
          insert (Fin.last L)
            (Finset.univ.filter fun i : Fin (L + 1) ↦ i ≠ Fin.last L ∧ k i ≠ 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = Fin.last L <;> simp [hi]
    rw [hnd, hsplit_set, Finset.card_insert_of_notMem (by simp), Nat.add_sub_cancel]
  rw [hsum_k, hprod_two, sum_fin_mul_partMult p (by omega)]

/-- **Equation `(6.4)`**: Specialization `c = z = 1` of `(6.1)`. -/
theorem overpartition_qseries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (-q) q n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer q q (n + 1)) ^ 2) =
      ∑' n : ℕ, TauCeti.qPochhammer (-q) q n * q ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
  have h61 := agl_bivariate_d_neg_one (c := 1) (q := q) (z := 1) hq
    (by simpa using hq) one_ne_zero fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
      rw [one_mul, pow_succ']; exact one_sub_mul_pow_ne_zero hq hq j
  simpa [sq] using h61

/-- **Proposition 2.7 (`(2.9)`)**: For every positive integer `n`,
`overpartitionCount n = 2 * ∑_{π ∈ P*(n)} ω(π)`. -/
theorem proposition_2_7 {n : ℕ} (hn : 0 < n) :
    (Nat.Partition.overpartitionCount n : ℤ) = 2 * ∑ p ∈ compactPartitions n, omegaWeight p := by
  let C₁ : ∀ m, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)} → ℂ :=
    fun _ p ↦ (omegaWeight p.1 : ℂ)
  let C₂ : ∀ m, (m + 1).Partition → ℂ := fun _ p ↦ (2 : ℂ) ^ (p.numDistinctParts - 1)
  let A : ℕ → ℂ := fun m ↦ if m = 0 then 0 else ∑ p ∈ compactPartitions m, (omegaWeight p : ℂ)
  let B : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ p : m.Partition, (2 : ℂ) ^ (p.numDistinctParts - 1)
  have hCA : ∀ m : ℕ, A (m + 1) = ∑ a : {p // p ∈ compactPartitions (m + 1)}, C₁ m a :=
    fun m ↦ by
      dsimp only [A, C₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), ← Finset.sum_coe_sort]
  have hCB : ∀ m : ℕ, B (m + 1) = ∑ a : (m + 1).Partition, C₂ m a := fun m ↦ by
    dsimp only [B, C₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
  have hcoef := eq_of_two_reindexed_qseries compactTupleEquiv rankTupleEquiv (omegaG 1)
    (overpG 1)
    (fun q L ↦ (1 : ℂ) ^ L * TauCeti.qPochhammer (-(1 : ℂ) * q) q L *
      q ^ ((L + 1) * (L + 2) / 2) / (TauCeti.qPochhammer ((1 : ℂ) * q) q (L + 1)) ^ 2)
    (fun q L ↦ TauCeti.qPochhammer (-(1 : ℂ) * q) q L * q ^ (L + 1) /
      TauCeti.qPochhammer ((1 : ℂ) * q) q (L + 1))
    C₁ C₂ A B rfl rfl hCA hCB (fun q hq ↦ omegaG_summable (by norm_num) hq)
    (fun q hq ↦ overpG_summable (by norm_num) hq) (fun q hq L ↦ omega_L_eq (by norm_num) hq L)
    (fun q hq L ↦ overp_L_eq (by norm_num) hq L)
    (fun q _ _ p ↦ by simpa [C₁] using omegaG_compact_term 1 q p.1 p.2)
    (fun q _ _ p ↦ by simpa [C₂] using overpG_partition_term 1 q p)
    (fun q hq ↦ by simpa only [one_pow, one_mul, neg_one_mul] using overpartition_qseries hq) n
  simp only [A, B, hn.ne', ↓reduceIte] at hcoef
  have hZ : (∑ p : n.Partition, (2 : ℤ) ^ (p.numDistinctParts - 1)) =
      ∑ p ∈ compactPartitions n, omegaWeight p :=
    Int.cast_injective (α := ℂ) (by push_cast; exact hcoef.symm)
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow]
  push_cast; rw [← hZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← pow_succ', Nat.sub_add_cancel (Nat.Partition.numDistinctParts_pos hn p),
    Nat.Partition.numDistinctParts_def]

private def partOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private lemma sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- Concrete illustration of `proposition_2_7` at `n = 4`. -/
theorem proposition_2_7_four :
    Nat.Partition.overpartitionCount 4 = 14 ∧
      2 * ∑ p ∈ compactPartitions 4, omegaWeight p = 14 := by
  have him : (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩; exact Nat.Partition.sort_parts_four p
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨partOfList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
  have h4 : Nat.Partition.overpartitionCount 4 = 14 := by
    rw [Nat.Partition.overpartitionCount_eq_sum_two_pow, show
        (∑ p : Nat.Partition 4, 2 ^ p.parts.toFinset.card) =
          ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image
            (fun p ↦ p.parts.sort (· ≥ ·)), 2 ^ w.toFinset.card from by
      rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
      exact Finset.sum_congr rfl fun p _ ↦ by congr 2; ext a; simp [Multiset.mem_sort], him]
    decide
  refine ⟨h4, ?_⟩
  rw [← proposition_2_7 (by decide : 0 < 4), h4]; rfl

/-- `proposition_2_7` genuinely fails at `n = 0`: `overpartitionCount 0 = 1` while the compact
partition sum is `0`. -/
theorem proposition_2_7_zero_fails :
    (Nat.Partition.overpartitionCount 0 : ℤ) ≠ 2 * ∑ p ∈ compactPartitions 0, omegaWeight p := by
  simp [Nat.Partition.overpartitionCount_zero, compactPartitions_zero]

/-! ### Odd Smallest-Part Distinct Partitions: `(6.7)` and Proposition 6.1 -/

private def oddMaxTerm (q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then if Even k then q ^ ((L + 1) * (k + 1)) else 0
  else q ^ ((i.1 + 1) * (k + 1))

private def oddMaxG (q : ℂ) (t : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  (-1 : ℂ) ^ t.1 * ∏ i : Fin (t.1 + 1), oddMaxTerm q t.1 i (t.2 i)

private lemma oddMaxTerm_summable_norm {q : ℂ} (hq : ‖q‖ < 1) (L : ℕ) (i : Fin (L + 1)) :
    Summable fun k : ℕ ↦ ‖oddMaxTerm q L i k‖ := by
  have hqi : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  have hS : Summable fun k : ℕ ↦ ‖q‖ ^ (i.1 + 1) * (‖q‖ ^ (i.1 + 1)) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hqi).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hS
  have hqn : ‖q ^ ((i.1 + 1) * (k + 1))‖ = ‖q‖ ^ (i.1 + 1) * (‖q‖ ^ (i.1 + 1)) ^ k := by
    rw [norm_pow, mul_add, mul_one, pow_add, pow_mul, mul_comm]
  dsimp only [oddMaxTerm]; split_ifs with hi hk
  · subst hi; exact le_of_eq hqn
  · rw [norm_zero]; positivity
  · exact le_of_eq hqn

private lemma oddMaxTerm_tsum {q : ℂ} (hq : ‖q‖ < 1) (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, oddMaxTerm q L i k) =
      if i = Fin.last L then q ^ (L + 1) / (1 - q ^ (2 * (L + 1)))
      else q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1)) := by
  have hqi : ‖q ^ (i.1 + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  split_ifs with hi
  · subst hi
    have hq2 : ‖q ^ (2 * (L + 1))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hbij : (∑' j : ℕ, q ^ ((L + 1) * (2 * j + 1))) =
        ∑' k : ℕ, oddMaxTerm q L (Fin.last L) k := by
      have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun _ _ h ↦
        Nat.mul_left_cancel (by decide) h
      have hsupp : Function.support (fun k : ℕ ↦ oddMaxTerm q L (Fin.last L) k) ⊆
          Set.range (fun j : ℕ ↦ 2 * j) := fun k hk ↦ by
        rw [Function.mem_support] at hk; by_contra hnot; apply hk
        simp only [oddMaxTerm, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦
          absurd ⟨j, by simpa [two_mul] using hj.symm⟩ hnot
      simpa [oddMaxTerm, even_two_mul] using hinj.tsum_eq hsupp
    rw [← hbij]
    have h1 : (fun j : ℕ ↦ q ^ ((L + 1) * (2 * j + 1))) =
        fun j ↦ q ^ (L + 1) * (q ^ (2 * (L + 1))) ^ j := by
      ext j; rw [mul_add, mul_one, pow_add, pow_mul]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hq2, div_eq_mul_inv]
  · have h1 : (fun k : ℕ ↦ oddMaxTerm q L i k) =
        fun k ↦ q ^ (i.1 + 1) * (q ^ (i.1 + 1)) ^ k := by
      ext k; simp only [oddMaxTerm, hi, ↓reduceIte]; rw [mul_add, mul_one, pow_add, pow_mul]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hqi, div_eq_mul_inv]

private lemma oddMaxG_summable {q : ℂ} (hq : ‖q‖ ≤ 1 / 3) : Summable (oddMaxG q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine summable_sigma_prod (fun L ↦ (-1 : ℂ) ^ L) (oddMaxTerm q) ((3 / 2 : ℝ) * ‖q‖) ‖q‖
    (norm_nonneg q) hq1 (fun L ↦ by simp) (oddMaxTerm_summable_norm hq1) fun L ↦ ?_
  have hi_le : ∀ i : Fin (L + 1), (∑' k : ℕ, ‖oddMaxTerm q L i k‖) ≤
      if i = Fin.last L then (3 / 2 : ℝ) * ‖q‖ ^ (L + 1) else 1 := fun i ↦ by
    have hqi_lt : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero _)
    have hqi_le : ‖q‖ ^ (i.1 + 1) ≤ 1 / 3 := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hq
    have hS : Summable fun k : ℕ ↦ ‖q‖ ^ (i.1 + 1) * (‖q‖ ^ (i.1 + 1)) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hqi_lt).mul_left _
    have hle : (∑' k : ℕ, ‖oddMaxTerm q L i k‖) ≤ ‖q‖ ^ (i.1 + 1) / (1 - ‖q‖ ^ (i.1 + 1)) := by
      refine ((oddMaxTerm_summable_norm hq1 L i).tsum_le_tsum (fun k ↦ ?_) hS).trans_eq ?_
      · dsimp only [oddMaxTerm]; split_ifs with hi
        · subst hi; exact le_of_eq (by simp [norm_pow, mul_add, pow_add, pow_mul, mul_pow]; ring)
        · rw [norm_zero]; positivity
        · exact le_of_eq (by simp [norm_pow, mul_add, pow_add, pow_mul, mul_pow]; ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqi_lt, div_eq_mul_inv]
    refine hle.trans ?_; split_ifs with hi
    · subst hi; simp only [Fin.val_last] at hqi_le ⊢
      have hinv : (1 - ‖q‖ ^ (L + 1))⁻¹ ≤ (3 / 2 : ℝ) := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) (by linarith)
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
    · exact div_le_one_of_le₀ (by linarith) (by linarith)
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    fun i _ ↦ hi_le i).trans_eq ?_
  rw [Fin.prod_univ_castSucc]; simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const_one,
    one_mul, pow_succ']; ring

private lemma oddMax_L_eq {q : ℂ} (hq : ‖q‖ < 1) (L : ℕ) :
    (-1 : ℂ) ^ L * q ^ ((L + 1) * (L + 2) / 2) /
        ((1 + q ^ (L + 1)) * TauCeti.qPochhammer q q (L + 1)) =
      ∑' k : Fin (L + 1) → ℕ, oddMaxG q ⟨L, k⟩ := by
  simp only [oddMaxG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (oddMaxTerm_summable_norm hq L),
    Finset.prod_congr rfl fun i _ ↦ oddMaxTerm_tsum hq L i, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
  have hsplit :
      (∏ i : Fin L, q ^ (i.1 + 1) / (1 - q ^ (i.1 + 1))) *
          (q ^ (L + 1) / (1 - q ^ (2 * (L + 1)))) =
        (∏ i : Fin (L + 1), q ^ (i.1 + 1)) /
          ((1 + q ^ (L + 1)) * ∏ i : Fin (L + 1), (1 - q ^ (i.1 + 1))) := by
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (L + 1) ↦ q ^ (i.1 + 1)),
      Fin.prod_univ_castSucc (f := fun i : Fin (L + 1) ↦ 1 - q ^ (i.1 + 1))]
    simp only [Fin.val_castSucc, Fin.val_last, Finset.prod_div_distrib]
    have hfac : (1 + q ^ (L + 1)) * (1 - q ^ (L + 1)) = 1 - q ^ (2 * (L + 1)) := by
      rw [two_mul, pow_add]; ring
    rw [div_mul_div_comm, ← hfac]; ring
  rw [hsplit, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_tri L, TauCeti.qPochhammer_def,
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 - q ^ (k + 1)) (L + 1)]
  have hden : (∏ x ∈ Finset.range (L + 1), (1 - q ^ (x + 1))) =
      ∏ x ∈ Finset.range (L + 1), (1 - q * q ^ x) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [hden]; ring

private lemma oddMaxG_compact_term (q : ℂ) {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ compactPartitions (m + 1)) :
    oddMaxG q (compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      (if Odd (partMult p p.largestPart) then (-1 : ℂ) ^ (p.largestPart - 1) else 0) *
        q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  have hmult_pos : ∀ i : Fin (L + 1), 1 ≤ partMult p (i.1 + 1) := fun i ↦
    partMult_pos_iff.mpr ((isCompactPartition_iff.mp (mem_compactPartitions.mp hp)).2
      (i.1 + 1) (by omega) (by omega))
  rw [compactTupleEquiv_symm_apply]
  dsimp only [oddMaxG, L]
  have hev_iff : Even (partMult p (L + 1) - 1) ↔ Odd (partMult p p.largestPart) := by
    have hpos := hmult_pos (Fin.last L); simp only [Fin.val_last] at hpos
    rw [hL, Nat.even_sub hpos]; simp
  have hprod_f :
      (∏ i : Fin (L + 1), oddMaxTerm q L i (partMult p (i.1 + 1) - 1)) =
        (if Odd (partMult p p.largestPart) then (1 : ℂ) else 0) * q ^ (m + 1) := by
    rw [Fin.prod_univ_castSucc]
    have hcs : ∀ j : Fin L,
        oddMaxTerm q L j.castSucc (partMult p (j.castSucc.1 + 1) - 1) =
          q ^ ((j.1 + 1) * partMult p (j.1 + 1)) := fun j ↦ by
      have hpos := hmult_pos j.castSucc
      simp only [oddMaxTerm, Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc] at hpos ⊢
      rw [Nat.sub_add_cancel hpos]
    rw [Finset.prod_congr rfl fun j _ ↦ hcs j]
    dsimp only [oddMaxTerm]; simp only [↓reduceIte, Fin.val_last, hev_iff]
    split_ifs with hodd
    · have hpow : (∏ i : Fin L, q ^ ((i.1 + 1) * partMult p (i.1 + 1))) *
          q ^ ((L + 1) * (partMult p (L + 1) - 1 + 1)) =
          ∏ i : Fin (L + 1), q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := by
        have hlast : 1 ≤ partMult p (L + 1) := by simpa using hmult_pos (Fin.last L)
        rw [Nat.sub_add_cancel hlast, Fin.prod_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
      rw [one_mul, hpow, Finset.prod_pow_eq_pow_sum, sum_fin_mul_partMult p (by omega)]
    · simp
  rw [hprod_f]; split_ifs <;> ring

/-- **Equation `(6.7)`**: Specialization `c = 1, z = -1` of `(6.1)`. -/
theorem odd_smallest_distinct_qseries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 + q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer q q n * q ^ (n + 1) / TauCeti.qPochhammer (-q) q (n + 1) := by
  have h61 := agl_bivariate_d_neg_one (c := 1) (q := q) (z := -1) hq
    (by simpa using hq) one_ne_zero fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
      rw [neg_one_mul, pow_succ', ← neg_mul]
      exact one_sub_mul_pow_ne_zero hq (by simpa using hq) j
  have hL :
      (∑' n : ℕ, (-1 : ℂ) ^ n * TauCeti.qPochhammer (-(1 : ℂ) * q) q n *
          q ^ ((n + 1) * (n + 2) / 2) / (TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1) *
            TauCeti.qPochhammer ((1 : ℂ) * q) q (n + 1))) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 + q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    have hqn := qPochhammer_ne_zero_of_norm_lt_one hq (by simpa using hq : ‖-q‖ < 1) n
    rw [neg_one_mul, one_mul, TauCeti.qPochhammer_succ (-q) q n, neg_mul, sub_neg_eq_add,
      ← pow_succ']
    field_simp [hqn]
  have hR :
      (∑' n : ℕ, TauCeti.qPochhammer (-(-1 : ℂ) * q / 1) q n * (1 : ℂ) ^ n * q ^ (n + 1) /
          TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1)) =
        ∑' n : ℕ, TauCeti.qPochhammer q q n * q ^ (n + 1) / TauCeti.qPochhammer (-q) q (n + 1) :=
    tsum_congr fun n ↦ by simp
  rw [← hL, ← hR]; exact h61

/-- **Proposition 6.1** (Dixit--Maji `(5.8)`): For every positive integer `n`,
`∑_{π ∈ P(n)} (-1)^{ℓ(π) - 1} 2^{ν_d(π) - 1} = ∑_{π ∈ D(n), s(π) odd} (-1)^{#(π) - 1}`. -/
theorem proposition_6_1 {n : ℕ} (hn : 0 < n) :
    (∑ p : n.Partition, (-1 : ℤ) ^ (p.largestPart - 1) * (2 : ℤ) ^ (p.numDistinctParts - 1)) =
      ∑ p ∈ (Nat.Partition.distincts n).filter (fun p ↦ Odd p.smallestPart),
        (-1 : ℤ) ^ (p.parts.card - 1) := by
  let C₁ : ∀ m, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)} → ℂ :=
    fun _ p ↦ if Odd (partMult p.1 p.1.largestPart) then (-1 : ℂ) ^ (p.1.largestPart - 1) else 0
  let C₂ : ∀ m, (m + 1).Partition → ℂ :=
    fun _ p ↦ (-1 : ℂ) ^ (p.parts.card - 1) * (2 : ℂ) ^ (p.numDistinctParts - 1)
  let A : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ p ∈ (compactPartitions m).filter (fun p ↦ Odd (partMult p p.largestPart)),
      (-1 : ℂ) ^ (p.largestPart - 1)
  let B : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ p : m.Partition, (-1 : ℂ) ^ (p.parts.card - 1) * (2 : ℂ) ^ (p.numDistinctParts - 1)
  have hCA : ∀ m : ℕ, A (m + 1) = ∑ a : {p // p ∈ compactPartitions (m + 1)}, C₁ m a :=
    fun m ↦ by
      dsimp only [A, C₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), Finset.sum_filter,
        ← Finset.sum_coe_sort]
  have hCB : ∀ m : ℕ, B (m + 1) = ∑ a : (m + 1).Partition, C₂ m a := fun m ↦ by
    dsimp only [B, C₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
  have hcoef := eq_of_two_reindexed_qseries compactTupleEquiv rankTupleEquiv oddMaxG (overpG (-1))
    (fun q L ↦ (-1 : ℂ) ^ L * q ^ ((L + 1) * (L + 2) / 2) /
      ((1 + q ^ (L + 1)) * TauCeti.qPochhammer q q (L + 1)))
    (fun q L ↦ TauCeti.qPochhammer (-(-1 : ℂ) * q) q L * q ^ (L + 1) /
      TauCeti.qPochhammer ((-1 : ℂ) * q) q (L + 1))
    C₁ C₂ A B rfl rfl hCA hCB (fun q hq ↦ oddMaxG_summable hq)
    (fun q hq ↦ overpG_summable (by norm_num) hq) (fun q hq L ↦ oddMax_L_eq hq L)
    (fun q hq L ↦ overp_L_eq (by norm_num) hq L)
    (fun q _ _ p ↦ oddMaxG_compact_term q p.1 p.2)
    (fun q _ _ p ↦ overpG_partition_term (-1) q p)
    (fun q hq ↦ by
      simpa only [neg_one_mul, neg_neg, one_mul] using odd_smallest_distinct_qseries hq) n
  simp only [A, B, hn.ne', ↓reduceIte] at hcoef
  have hZ :
      (∑ p : n.Partition, (-1 : ℤ) ^ (p.parts.card - 1) * (2 : ℤ) ^ (p.numDistinctParts - 1)) =
        ∑ p ∈ (compactPartitions n).filter (fun p ↦ Odd (partMult p p.largestPart)),
          (-1 : ℤ) ^ (p.largestPart - 1) :=
    Int.cast_injective (α := ℂ) (by push_cast; exact hcoef.symm)
  have hconj_L :
      (∑ p : n.Partition, (-1 : ℤ) ^ (p.largestPart - 1) * (2 : ℤ) ^ (p.numDistinctParts - 1)) =
        ∑ p : n.Partition, (-1 : ℤ) ^ (p.parts.card - 1) * (2 : ℤ) ^ (p.numDistinctParts - 1) := by
    rw [← Equiv.sum_comp (Equiv.mk Nat.Partition.conjugate Nat.Partition.conjugate
      conjugate_conjugate conjugate_conjugate)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Equiv.coe_fn_mk, Nat.Partition.largestPart_conjugate,
      Nat.Partition.numDistinctParts_conjugate]
  have hconj_R :
      (∑ p ∈ (compactPartitions n).filter (fun p ↦ Odd (partMult p p.largestPart)),
          (-1 : ℤ) ^ (p.largestPart - 1)) =
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p ↦ Odd p.smallestPart),
          (-1 : ℤ) ^ (p.parts.card - 1) := by
    rw [Finset.sum_filter, sum_compactPartitions_eq_sum_distincts hn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hodd := odd_partMult_largestPart_iff_odd_conjugate_smallestPart p.conjugate
    rw [conjugate_conjugate] at hodd
    simp only [hodd]; rw [Nat.Partition.largestPart_conjugate]
  rw [hconj_L, hZ, hconj_R]

end Papers.arxiv_2011_07767
