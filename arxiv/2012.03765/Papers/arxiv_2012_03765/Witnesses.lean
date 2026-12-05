module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyuan Jia, Yupei Liu, Xiaoyu Cao, Neil
   Zhenqiang Gong, "Certified Robustness of Nearest Neighbors against Data Poisoning and
   Backdoor Attacks", arXiv:2012.03765, https://arxiv.org/abs/2012.03765. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03765.JointCertification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses and Counterexamples for `arXiv:2012.03765`

This module provides concrete, non-degenerate ground witnesses on `X = ℝ` (with standard Euclidean
metric) and `L = Fin 3` (`c = 3` classes with ranking `0 < 1 < 2`) for:

- **Counterexample to the literal ordering condition of Theorem 3**
  (`theorem_3_literal_ordering_counterexample`): demonstrates that Equation (4)
  (`\label{lossless_condition}` at `main.tex:268`), which sorts by
  `(s_{a_i} - s_{b_i}) · I(a_i = y_i)` without the tie-breaking indicator `+ I(a_i > b_i)`,
  is insufficient for Theorem 3 even on a duplicate-free training set with strict clean margins,
  `e = 1`, `m = 3`, and `w = 3 ≤ m`.
- **Counterexample showing joint certification fails for kNN**
  (`knn_joint_certification_counterexample`): illustrates the remark in Section 3.2
  (`main.tex:256, 281`) that kNN does not support Theorem 3's joint certification bound.
- **Figure 1 witness** (`joint_strictly_beats_individual_witness`): concrete instance with `e = 3`
  and `m = 2` testing examples where individual certification gives `0` while joint certification
  (and ISLAND) certifies `1 / 2`.
- **Joint-hypothesis non-vacuity witnesses** for Theorems 1, 2, 3, and 4 on intended-domain
  objects (`theorems_1_and_2_nonvacuous`, `theorems_3_and_4_nonvacuous`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03765

/-! ### Private Evaluation Helpers on `ℝ × Fin 3` -/

private lemma rnnNeighbors_replicate {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (n : ℕ) (p : X × L) (x : X) :
    rnnNeighbors r (Multiset.replicate n p) x =
      if dist p.1 x ≤ r then Multiset.replicate n p else 0 := by
  induction n with
  | zero =>
    simp only [Multiset.replicate_zero, rnnNeighbors_zero, ite_self]
  | succ k ih =>
    rw [Multiset.replicate_succ, rnnNeighbors_cons, ih]
    by_cases h : dist p.1 x ≤ r
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]

private lemma voteCount_replicate {X L : Type*} [DecidableEq L]
    (n : ℕ) (p : X × L) (l : L) :
    voteCount (Multiset.replicate n p) l = if p.2 = l then n else 0 := by
  by_cases h : p.2 = l
  · simp only [h, ↓reduceIte]
    have hall : ∀ q ∈ Multiset.replicate n p, q.2 = l := fun q hq ↦ by
      rw [Multiset.eq_of_mem_replicate hq, h]
    simpa only [Multiset.card_replicate] using voteCount_eq_card_of_forall_eq hall
  · simp only [h, ↓reduceIte]
    refine voteCount_eq_zero_of_forall_ne fun q hq ↦ ?_
    rw [Multiset.eq_of_mem_replicate hq]
    exact h

private lemma runnerUpLabel_of_counts_fin3 {N : Multiset (ℝ × Fin 3)}
    {a b : Fin 3} (ha : majorityVote N = a) (hab : b ≠ a)
    (hcheck : ∀ l : Fin 3, l ≠ a →
      voteCount N l < voteCount N b ∨ (voteCount N l = voteCount N b ∧ l ≤ b)) :
    runnerUpLabel N = b :=
  (runnerUpLabel_eq_iff N (ha.symm ▸ hab)).mpr (fun l hl ↦ hcheck l (ha ▸ hl))

private lemma multiset_sub_eq_of_eq_add {α : Type*} [DecidableEq α] {D M R : Multiset α}
    (h : D = M + R) : D - M = R := by
  rw [h]
  ext z
  simp only [Multiset.count_sub, Multiset.count_add]
  omega

/-- Canonical collision-free lexicographic ranking embedding `ℝ × Fin 3 ↪ ℝ ×ₗ Fin 3`. -/
def realFin3Rank : ℝ × Fin 3 ↪ ℝ ×ₗ Fin 3 :=
  ⟨fun p ↦ toLex p, fun _ _ h ↦ by simpa only [EmbeddingLike.apply_eq_iff_eq] using h⟩

/-! ### Counterexample to Literal Equation (4) in Theorem 3 -/

/-- Concrete counterexample showing that the literal ordering hypothesis Equation (4)
(`\label{lossless_condition}`, `main.tex:268`) of Theorem 3 — sorting by
`(s_{a_i} - s_{b_i}) · I(a_i = y_i)` without the tie-breaking indicator `+ I(a_i > b_i)` —
does NOT guarantee `jointGroupLowerBound ≤ CA(e)`, even when `D_tr` has no duplicate points,
every test point has a strict clean margin (`s_a > s_b`, zero clean ties), `e = 1`, `m = 3`,
and `w = 3 ≤ m`. -/
theorem theorem_3_literal_ordering_counterexample :
    ∃ (D_tr : Multiset (ℝ × Fin 3)) (U : List (ℝ × Fin 3)),
      D_tr.Nodup ∧
      U.length = 3 ∧
      Function.Injective (fun i : Fin U.length ↦ rnnPredict 1 D_tr U[i].1) ∧
      (∀ i : Fin U.length,
        voteCount (rnnNeighbors 1 D_tr U[i].1) (runnerUpLabel (rnnNeighbors 1 D_tr U[i].1)) <
          voteCount (rnnNeighbors 1 D_tr U[i].1) (majorityVote (rnnNeighbors 1 D_tr U[i].1))) ∧
      Antitone (fun i : Fin U.length ↦ literalMarginKey 1 D_tr U[i]) ∧
      jointOptIndex 1 D_tr U 1 = 3 ∧
      certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 1 <
        jointGroupLowerBound 1 D_tr U 1 := by
  set D_tr : Multiset (ℝ × Fin 3) :=
    ↑[((0 : ℝ), (0 : Fin 3)), (1 / 10, 0), (2 / 10, 0), (3 / 10, 1),
      (10, 1), (101 / 10, 1), (102 / 10, 1), (103 / 10, 0), (20, 2)]
  set U : List (ℝ × Fin 3) := [((0 : ℝ), (0 : Fin 3)), (10, 1), (20, 1)]
  -- Compute clean rNN neighborhoods at `x = 0, 10, 20`.
  have hN0 : rnnNeighbors 1 D_tr 0 =
      ↑[((0 : ℝ), (0 : Fin 3)), (1 / 10, 0), (2 / 10, 0), (3 / 10, 1)] := by
    change rnnNeighbors 1
      ((0, 0) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 0 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
    rfl
  have hN10 : rnnNeighbors 1 D_tr 10 =
      ↑[((10 : ℝ), (1 : Fin 3)), (101 / 10, 1), (102 / 10, 1), (103 / 10, 0)] := by
    change rnnNeighbors 1
      ((0, 0) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 10 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
    rfl
  have hN20 : rnnNeighbors 1 D_tr 20 = ↑[((20 : ℝ), (2 : Fin 3))] := by
    change rnnNeighbors 1
      ((0, 0) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 20 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
  -- Vote counts at `0, 10, 20`.
  have hv0 : voteCount (rnnNeighbors 1 D_tr 0) 0 = 3 ∧
      voteCount (rnnNeighbors 1 D_tr 0) 1 = 1 ∧
      voteCount (rnnNeighbors 1 D_tr 0) 2 = 0 := by
    rw [hN0]
    refine ⟨?_, ?_, ?_⟩ <;>
      (change voteCount ((0, 0) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ 0) _ = _;
       simp only [voteCount_cons, voteCount_zero]; decide)
  have hv10 : voteCount (rnnNeighbors 1 D_tr 10) 0 = 1 ∧
      voteCount (rnnNeighbors 1 D_tr 10) 1 = 3 ∧
      voteCount (rnnNeighbors 1 D_tr 10) 2 = 0 := by
    rw [hN10]
    refine ⟨?_, ?_, ?_⟩ <;>
      (change voteCount ((10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ 0) _ = _;
       simp only [voteCount_cons, voteCount_zero]; decide)
  have hv20 : voteCount (rnnNeighbors 1 D_tr 20) 0 = 0 ∧
      voteCount (rnnNeighbors 1 D_tr 20) 1 = 0 ∧
      voteCount (rnnNeighbors 1 D_tr 20) 2 = 1 := by
    rw [hN20]
    refine ⟨?_, ?_, ?_⟩ <;>
      (change voteCount ((20, 2) ::ₘ 0) _ = _;
       simp only [voteCount_cons, voteCount_zero]; decide)
  -- Clean majority and runner-up labels.
  have ha0 : majorityVote (rnnNeighbors 1 D_tr 0) = 0 := by
    refine (majorityVote_eq_iff _ 0).mpr fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inl (by change voteCount _ 1 < voteCount _ 0; omega)
    · exact Or.inl (by change voteCount _ 2 < voteCount _ 0; omega)
  have hb0 : runnerUpLabel (rnnNeighbors 1 D_tr 0) = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha0 (by decide) fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (by change voteCount _ 2 < voteCount _ 1; omega)
  have ha10 : majorityVote (rnnNeighbors 1 D_tr 10) = 1 := by
    refine (majorityVote_eq_iff _ 1).mpr fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by change voteCount _ 0 < voteCount _ 1; omega)
    · exact absurd rfl hl
    · exact Or.inl (by change voteCount _ 2 < voteCount _ 1; omega)
  have hb10 : runnerUpLabel (rnnNeighbors 1 D_tr 10) = 0 := by
    refine runnerUpLabel_of_counts_fin3 ha10 (by decide) fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd rfl hl
    · exact Or.inl (by change voteCount _ 2 < voteCount _ 0; omega)
  have ha20 : majorityVote (rnnNeighbors 1 D_tr 20) = 2 := by
    refine (majorityVote_eq_iff _ 2).mpr fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by change voteCount _ 0 < voteCount _ 2; omega)
    · exact Or.inl (by change voteCount _ 1 < voteCount _ 2; omega)
    · exact absurd rfl hl
  have hb20 : runnerUpLabel (rnnNeighbors 1 D_tr 20) = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha20 (by decide) fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨by change voteCount _ 0 = voteCount _ 1; omega, by decide⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd rfl hl
  -- Evaluate `literalMarginKey` and `jointMisclassCost` at `e = 1`.
  have hlit0 : literalMarginKey 1 D_tr (0, 0) = 2 := by
    rw [literalMarginKey_eq, ha0, hb0, hv0.1, hv0.2.1]; norm_num
  have hlit10 : literalMarginKey 1 D_tr (10, 1) = 2 := by
    rw [literalMarginKey_eq, ha10, hb10, hv10.1, hv10.2.1]; norm_num
  have hlit20 : literalMarginKey 1 D_tr (20, 1) = 0 := by
    rw [literalMarginKey_eq, ha20]; simp only [Fin.reduceEq, ↓reduceIte]
  have hcost0 : jointMisclassCost 1 D_tr 1 (0, 0) = 1 := by
    rw [jointMisclassCost_eq_max_sub, tieAdjustedCorrectMargin_eq, ha0, hb0, hv0.1, hv0.2.1]
    simp only [↓reduceIte, Fin.not_lt_zero, add_zero]
    norm_num
  have hcost10 : jointMisclassCost 1 D_tr 1 (10, 1) = 2 := by
    rw [jointMisclassCost_eq_max_sub, tieAdjustedCorrectMargin_eq, ha10, hb10, hv10.1, hv10.2.1]
    have hlt01 : (0 : Fin 3) < 1 := by decide
    simp only [hlt01, ↓reduceIte]
    norm_num
  have hcost20 : jointMisclassCost 1 D_tr 1 (20, 1) = 0 := by
    rw [jointMisclassCost_eq_max_sub, tieAdjustedCorrectMargin_eq, ha20]
    simp only [Fin.reduceEq, ↓reduceIte]
    norm_num
  -- Compute `jointOptIndex 1 D_tr U 1 = 3`.
  have hw : jointOptIndex 1 D_tr U 1 = 3 := by
    refine jointOptIndex_eq_of_bounds 1 D_tr U 1 (by omega) ?_ ?_
    · have hf :
          (Finset.univ.filter fun i : Fin U.length ↦ 3 ≤ i.val + 1) = {⟨2, by simp [U]⟩} := by
        ext i; fin_cases i <;> simp [U]
      rw [hf, Finset.sum_singleton]
      change jointMisclassCost 1 D_tr 1 (20, 1) ≤ 1
      omega
    · intro w' hw1 hwlt
      have hcases : w' = 1 ∨ w' = 2 := by omega
      rcases hcases with rfl | rfl
      · have hf : (Finset.univ.filter fun i : Fin U.length ↦ 1 ≤ i.val + 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_add_iff_nonneg_left,
            zero_le]
        rw [hf]
        change (1 : ℤ) < ∑ i : Fin 3, jointMisclassCost 1 D_tr 1 U[i]
        rw [Fin.sum_univ_three]
        change (1 : ℤ) < jointMisclassCost 1 D_tr 1 (0, 0) +
          jointMisclassCost 1 D_tr 1 (10, 1) + jointMisclassCost 1 D_tr 1 (20, 1)
        omega
      · have hf : (Finset.univ.filter fun i : Fin U.length ↦ 2 ≤ i.val + 1) =
            {⟨1, by simp [U]⟩, ⟨2, by simp [U]⟩} := by
          ext i; fin_cases i <;> simp [U]
        rw [hf, Finset.sum_pair (by decide)]
        change (1 : ℤ) < jointMisclassCost 1 D_tr 1 (10, 1) + jointMisclassCost 1 D_tr 1 (20, 1)
        omega
  -- Construct poisoned dataset `D_tr'` modifying `(0, 0)` to `(0, 1)` (`poisoningSize ≤ 1`).
  set D_rest : Multiset (ℝ × Fin 3) :=
    ↑[((1 / 10 : ℝ), (0 : Fin 3)), (2 / 10, 0), (3 / 10, 1),
      (10, 1), (101 / 10, 1), (102 / 10, 1), (103 / 10, 0), (20, 2)]
  set D_tr' : Multiset (ℝ × Fin 3) := ((0 : ℝ), (1 : Fin 3)) ::ₘ D_rest
  have hD_tr_eq : D_tr = ((0 : ℝ), (0 : Fin 3)) ::ₘ D_rest := rfl
  have hS : poisoningSize D_tr D_tr' ≤ 1 := by
    rw [hD_tr_eq]
    exact poisoningSize_le_one_of_isSingleEdit (IsSingleEdit.modify D_rest (0, 0) (0, 1))
  -- Under `D_tr'`, both `x = 0` (tie `2 = 2` broken to `1 > 0`) and `x = 20` are misclassified.
  have hN0' : rnnNeighbors 1 D_tr' 0 =
      ↑[((0 : ℝ), (1 : Fin 3)), (1 / 10, 0), (2 / 10, 0), (3 / 10, 1)] := by
    change rnnNeighbors 1
      ((0, 1) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 0 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
    rfl
  have hN10' : rnnNeighbors 1 D_tr' 10 =
      ↑[((10 : ℝ), (1 : Fin 3)), (101 / 10, 1), (102 / 10, 1), (103 / 10, 0)] := by
    change rnnNeighbors 1
      ((0, 1) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 10 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
    rfl
  have hN20' : rnnNeighbors 1 D_tr' 20 = ↑[((20 : ℝ), (2 : Fin 3))] := by
    change rnnNeighbors 1
      ((0, 1) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ
        (10, 1) ::ₘ (101 / 10, 1) ::ₘ (102 / 10, 1) ::ₘ (103 / 10, 0) ::ₘ (20, 2) ::ₘ 0) 20 = _
    simp only [rnnNeighbors_cons, rnnNeighbors_zero, Real.dist_eq]
    norm_num
  have hp0' : rnnPredict 1 D_tr' 0 = 1 := by
    rw [rnnPredict_eq_majorityVote, hN0']
    set M0 : Multiset (ℝ × Fin 3) :=
      ↑[((0 : ℝ), (1 : Fin 3)), (1 / 10, 0), (2 / 10, 0), (3 / 10, 1)]
    have hvc : voteCount M0 0 = 2 ∧ voteCount M0 1 = 2 ∧ voteCount M0 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (change voteCount ((0, 1) ::ₘ (1 / 10, 0) ::ₘ (2 / 10, 0) ::ₘ (3 / 10, 1) ::ₘ 0) _ = _;
         simp only [voteCount_cons, voteCount_zero]; decide)
    refine (majorityVote_eq_iff M0 1).mpr fun l hl ↦ ?_
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨by change voteCount M0 0 = voteCount M0 1; omega, by decide⟩
    · exact absurd rfl hl
    · exact Or.inl (by change voteCount M0 2 < voteCount M0 1; omega)
  have hp10' : rnnPredict 1 D_tr' 10 = 1 := by
    rw [rnnPredict_eq_majorityVote, hN10', ← hN10, ha10]
  have hp20' : rnnPredict 1 D_tr' 20 = 2 := by
    rw [rnnPredict_eq_majorityVote, hN20', ← hN20, ha20]
  have hcorr' : correctCount (rnnPredict 1) D_tr' (U : Multiset (ℝ × Fin 3)) = 1 := by
    change correctCount (rnnPredict 1) D_tr' ((0, 0) ::ₘ (10, 1) ::ₘ (20, 1) ::ₘ 0) = 1
    simp only [correctCount_cons, correctCount_zero, hp0', hp10', hp20']
    decide
  have hCA_lt : certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 1 <
      jointGroupLowerBound 1 D_tr U 1 := by
    calc
      certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 1
          ≤ accuracy (rnnPredict 1) D_tr' (U : Multiset (ℝ × Fin 3)) :=
            certifiedAccuracy_le_accuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) hS
      _ < jointGroupLowerBound 1 D_tr U 1 := by
            rw [jointGroupLowerBound_eq_div, hw]
            refine accuracy_lt_of_correctCount_lt (rnnPredict 1) D_tr' (U : Multiset (ℝ × Fin 3))
              (by simp [U]) ?_
            rw [hcorr']
            simp only [U, List.length_cons, List.length_nil, Multiset.coe_card]
            norm_num
  -- Assemble all conditions.
  refine ⟨D_tr, U, ?_, rfl, ?_, ?_, ?_, hw, hCA_lt⟩
  · -- `D_tr.Nodup`
    rw [Multiset.coe_nodup]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      not_or, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · -- Distinct clean predicted labels (`0, 1, 2`).
    intro i j heq
    by_contra hne
    dsimp only at heq
    rw [rnnPredict_eq_majorityVote, rnnPredict_eq_majorityVote] at heq
    fin_cases i <;> fin_cases j <;> dsimp only at heq hne
    · exact hne rfl
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha0, ha10]
        at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha0, ha20]
        at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha10, ha0]
        at heq
      exact absurd heq (by decide)
    · exact hne rfl
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha10, ha20]
        at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha20, ha0]
        at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha20, ha10]
        at heq
      exact absurd heq (by decide)
    · exact hne rfl
  · -- Strict clean margins (`s_b < s_a`) at every example.
    intro i
    fin_cases i <;> dsimp only
    · change voteCount (rnnNeighbors 1 D_tr 0) (runnerUpLabel (rnnNeighbors 1 D_tr 0)) <
        voteCount (rnnNeighbors 1 D_tr 0) (majorityVote (rnnNeighbors 1 D_tr 0))
      rw [ha0, hb0]; omega
    · change voteCount (rnnNeighbors 1 D_tr 10) (runnerUpLabel (rnnNeighbors 1 D_tr 10)) <
        voteCount (rnnNeighbors 1 D_tr 10) (majorityVote (rnnNeighbors 1 D_tr 10))
      rw [ha10, hb10]; omega
    · change voteCount (rnnNeighbors 1 D_tr 20) (runnerUpLabel (rnnNeighbors 1 D_tr 20)) <
        voteCount (rnnNeighbors 1 D_tr 20) (majorityVote (rnnNeighbors 1 D_tr 20))
      rw [ha20, hb20]; omega
  · -- Literal Equation (4) (`2 ≥ 2 ≥ 0`).
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact le_rfl
    · change literalMarginKey 1 D_tr (10, 1) ≤ literalMarginKey 1 D_tr (0, 0); omega
    · change literalMarginKey 1 D_tr (20, 1) ≤ literalMarginKey 1 D_tr (0, 0); omega
    · exact absurd hij (by decide)
    · exact le_rfl
    · change literalMarginKey 1 D_tr (20, 1) ≤ literalMarginKey 1 D_tr (10, 1); omega
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl

/-! ### Counterexample Showing kNN Does Not Support Joint Certification (`main.tex:256, 281`) -/

/-- Concrete counterexample illustrating the remark in Section 3.2 (`main.tex:256, 281`) that
Theorem 3's joint certification bound does not hold for `k`-nearest neighbors: on `k = 6`, `e = 1`,
`U = [(-1, 0), (1, 1)]` with distinct predicted labels (`0 ≠ 1`), adding a single point `(0, 2)`
simultaneously evicts a neighbor from both `6`-NN neighborhoods and drives accuracy to `0 < 1/2`. -/
theorem knn_joint_certification_counterexample :
    ∃ (D_tr : Multiset (ℝ × Fin 3)) (U : List (ℝ × Fin 3)),
      U.length = 2 ∧
      Function.Injective (fun i : Fin U.length ↦ knnPredict realFin3Rank 6 D_tr U[i].1) ∧
      (∀ i : Fin U.length, knnPredict realFin3Rank 6 D_tr U[i].1 = U[i].2) ∧
      certifiedAccuracy (knnPredict realFin3Rank 6) D_tr (U : Multiset (ℝ × Fin 3)) 1 = 0 := by
  set M_L : Multiset (ℝ × Fin 3) :=
    Multiset.replicate 4 ((-3 : ℝ), (0 : Fin 3)) +
    Multiset.replicate 2 ((-5 / 2 : ℝ), (2 : Fin 3))
  set M_R : Multiset (ℝ × Fin 3) :=
    Multiset.replicate 4 ((3 : ℝ), (1 : Fin 3)) +
    Multiset.replicate 2 ((5 / 2 : ℝ), (2 : Fin 3))
  set D_tr : Multiset (ℝ × Fin 3) := M_L + M_R
  set U : List (ℝ × Fin 3) := [((-1 : ℝ), (0 : Fin 3)), (1, 1)]
  -- Clean 6-NN at `-1` and `1`.
  have hK_neg1 : knnNeighbors realFin3Rank 6 D_tr (-1) = M_L := by
    classical
    symm
    refine eq_knnNeighbors_of_spec realFin3Rank 6 D_tr M_L (-1) (Multiset.le_add_right M_L M_R)
      ?_ ?_
    · simp only [D_tr, M_L, M_R, Multiset.card_add, Multiset.card_replicate]
      norm_num
    · intro p hp q hq
      have hsub : D_tr - M_L = M_R := multiset_sub_eq_of_eq_add rfl
      rw [hsub] at hq
      simp only [M_L, M_R, Multiset.mem_add, Multiset.mem_replicate] at hp hq
      rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
  have hK_pos1 : knnNeighbors realFin3Rank 6 D_tr 1 = M_R := by
    classical
    symm
    refine eq_knnNeighbors_of_spec realFin3Rank 6 D_tr M_R 1 (Multiset.le_add_left M_R M_L)
      ?_ ?_
    · simp only [D_tr, M_L, M_R, Multiset.card_add, Multiset.card_replicate]
      norm_num
    · intro p hp q hq
      have hsub : D_tr - M_R = M_L := multiset_sub_eq_of_eq_add (add_comm M_L M_R)
      rw [hsub] at hq
      simp only [M_L, M_R, Multiset.mem_add, Multiset.mem_replicate] at hp hq
      rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1
          (by simp only [Real.dist_eq]; norm_num)
  have hp_neg1 : knnPredict realFin3Rank 6 D_tr (-1) = 0 := by
    rw [knnPredict_eq_majorityVote, hK_neg1, majorityVote_eq_iff]
    intro l hl
    simp only [M_L, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  have hp_pos1 : knnPredict realFin3Rank 6 D_tr 1 = 1 := by
    rw [knnPredict_eq_majorityVote, hK_pos1, majorityVote_eq_iff]
    intro l hl
    simp only [M_R, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by decide)
    · exact absurd rfl hl
    · exact Or.inl (by decide)
  -- Poisoned dataset `D_tr'` adds one point `(0, 2)` at distance `1` from both `-1` and `1`.
  set D_tr' : Multiset (ℝ × Fin 3) := ((0 : ℝ), (2 : Fin 3)) ::ₘ D_tr
  have hS : poisoningSize D_tr D_tr' ≤ 1 :=
    poisoningSize_le_one_of_isSingleEdit (IsSingleEdit.add D_tr (0, 2))
  set M_L' : Multiset (ℝ × Fin 3) :=
    ((0 : ℝ), (2 : Fin 3)) ::ₘ
      (Multiset.replicate 3 ((-3 : ℝ), (0 : Fin 3)) +
       Multiset.replicate 2 ((-5 / 2 : ℝ), (2 : Fin 3)))
  set R_L' : Multiset (ℝ × Fin 3) := Multiset.replicate 1 ((-3 : ℝ), (0 : Fin 3)) + M_R
  have hsplitL : D_tr' = M_L' + R_L' := by
    have h4 : Multiset.replicate 4 ((-3 : ℝ), (0 : Fin 3)) =
        Multiset.replicate 3 ((-3 : ℝ), (0 : Fin 3)) +
        Multiset.replicate 1 ((-3 : ℝ), (0 : Fin 3)) :=
      (Multiset.replicate_add 3 1 _).symm
    simp only [D_tr', D_tr, M_L, M_L', R_L', h4, Multiset.cons_add]
    abel_nf
  have hK'_neg1 : knnNeighbors realFin3Rank 6 D_tr' (-1) = M_L' := by
    classical
    symm
    refine eq_knnNeighbors_of_spec realFin3Rank 6 D_tr' M_L' (-1)
      (hsplitL ▸ Multiset.le_add_right M_L' R_L') ?_ ?_
    · simp only [D_tr', D_tr, M_L, M_R, M_L', Multiset.card_cons, Multiset.card_add,
        Multiset.card_replicate]
      norm_num
    · intro p hp q hq
      have hsub : D_tr' - M_L' = R_L' := multiset_sub_eq_of_eq_add hsplitL
      rw [hsub] at hq
      simp only [M_L', R_L', M_R, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate]
        at hp hq
      rcases hp with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact le_rfl
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank (-1)
          (by simp only [Real.dist_eq]; norm_num)
  set M_R' : Multiset (ℝ × Fin 3) :=
    ((0 : ℝ), (2 : Fin 3)) ::ₘ
      (Multiset.replicate 3 ((3 : ℝ), (1 : Fin 3)) +
       Multiset.replicate 2 ((5 / 2 : ℝ), (2 : Fin 3)))
  set R_R' : Multiset (ℝ × Fin 3) := M_L + Multiset.replicate 1 ((3 : ℝ), (1 : Fin 3))
  have hsplitR : D_tr' = M_R' + R_R' := by
    have h4 : Multiset.replicate 4 ((3 : ℝ), (1 : Fin 3)) =
        Multiset.replicate 3 ((3 : ℝ), (1 : Fin 3)) +
        Multiset.replicate 1 ((3 : ℝ), (1 : Fin 3)) :=
      (Multiset.replicate_add 3 1 _).symm
    simp only [D_tr', D_tr, M_R, M_R', R_R', h4, Multiset.cons_add]
    abel_nf
  have hK'_pos1 : knnNeighbors realFin3Rank 6 D_tr' 1 = M_R' := by
    classical
    symm
    refine eq_knnNeighbors_of_spec realFin3Rank 6 D_tr' M_R' 1
      (hsplitR ▸ Multiset.le_add_right M_R' R_R') ?_ ?_
    · simp only [D_tr', D_tr, M_L, M_R, M_R', Multiset.card_cons, Multiset.card_add,
        Multiset.card_replicate]
      norm_num
    · intro p hp q hq
      have hsub : D_tr' - M_R' = R_R' := multiset_sub_eq_of_eq_add hsplitR
      rw [hsub] at hq
      simp only [M_R', R_R', M_L, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate]
        at hp hq
      rcases hp with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hq with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact le_rfl
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
      · exact knnKeyEmbedding_le_of_dist_lt realFin3Rank 1 (by simp only [Real.dist_eq]; norm_num)
  have hp'_neg1 : knnPredict realFin3Rank 6 D_tr' (-1) = 2 := by
    rw [knnPredict_eq_majorityVote, hK'_neg1, majorityVote_eq_iff]
    intro l hl
    simp only [M_L', voteCount_cons, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inl (by decide)
    · exact absurd rfl hl
  have hp'_pos1 : knnPredict realFin3Rank 6 D_tr' 1 = 2 := by
    rw [knnPredict_eq_majorityVote, hK'_pos1, majorityVote_eq_iff]
    intro l hl
    simp only [M_R', voteCount_cons, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by decide)
    · exact Or.inr ⟨by decide, by decide⟩
    · exact absurd rfl hl
  have hacc0 : accuracy (knnPredict realFin3Rank 6) D_tr' (U : Multiset (ℝ × Fin 3)) = 0 := by
    have hcnt : correctCount (knnPredict realFin3Rank 6) D_tr' (U : Multiset (ℝ × Fin 3)) = 0 := by
      change correctCount (knnPredict realFin3Rank 6) D_tr' ((-1, 0) ::ₘ (1, 1) ::ₘ 0) = 0
      simp only [correctCount_cons, correctCount_zero, hp'_neg1, hp'_pos1]
      decide
    have hmul := accuracy_mul_card (knnPredict realFin3Rank 6) D_tr' (U : Multiset (ℝ × Fin 3))
      (by simp [U])
    rw [hcnt, Nat.cast_zero] at hmul
    have hne : ((U : Multiset (ℝ × Fin 3)).card : ℝ) ≠ 0 := by simp [U]
    exact (mul_eq_zero.mp hmul).resolve_right hne
  refine ⟨D_tr, U, rfl, ?_, ?_, ?_⟩
  · intro i j heq
    by_contra hne
    dsimp only at heq
    fin_cases i <;> fin_cases j <;> dsimp only at heq hne
    · exact hne rfl
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
        hp_neg1, hp_pos1] at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
        hp_neg1, hp_pos1] at heq
      exact absurd heq (by decide)
    · exact hne rfl
  · intro i
    fin_cases i <;> dsimp only
    · simpa only [U, Fin.getElem_fin, List.getElem_cons_zero] using hp_neg1
    · simpa only [U, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] using hp_pos1
  · apply le_antisymm
    · exact (certifiedAccuracy_le_accuracy (knnPredict realFin3Rank 6) D_tr
        (U : Multiset (ℝ × Fin 3)) hS).trans (le_of_eq hacc0)
    · rw [le_certifiedAccuracy_iff]
      intro D'' _
      exact accuracy_nonneg _ _ _

/-! ### Figure 1 Witness: Joint Certification Strictly Beats Individual Certification -/

/-- Concrete Figure 1 witness (`main.tex:142-149, 155`): with `e = 3` and two testing examples,
Theorem 2 individual certification yields `0`, whereas Theorem 3 joint certification (and ISLAND)
certifies accuracy `1 / 2`. -/
theorem joint_strictly_beats_individual_witness :
    ∃ (D_tr : Multiset (ℝ × Fin 3)) (U : List (ℝ × Fin 3)),
      U.length = 2 ∧
      Function.Injective (fun i : Fin U.length ↦ rnnPredict 1 D_tr U[i].1) ∧
      Antitone (fun i : Fin U.length ↦ tieAdjustedCorrectMargin 1 D_tr U[i]) ∧
      individualCertBound (rnnNeighbors 1) D_tr (U : Multiset (ℝ × Fin 3)) 3 = 0 ∧
      jointGroupLowerBound 1 D_tr U 3 = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 3 := by
  set D_tr : Multiset (ℝ × Fin 3) :=
    Multiset.replicate 6 ((0 : ℝ), (0 : Fin 3)) +
    Multiset.replicate 1 ((0 : ℝ), (1 : Fin 3)) +
    Multiset.replicate 6 ((10 : ℝ), (1 : Fin 3)) +
    Multiset.replicate 1 ((10 : ℝ), (0 : Fin 3))
  set U : List (ℝ × Fin 3) := [((10 : ℝ), (1 : Fin 3)), (0, 0)]
  have hN0 : rnnNeighbors 1 D_tr 0 =
      Multiset.replicate 6 ((0 : ℝ), (0 : Fin 3)) +
      Multiset.replicate 1 ((0 : ℝ), (1 : Fin 3)) := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have hN10 : rnnNeighbors 1 D_tr 10 =
      Multiset.replicate 6 ((10 : ℝ), (1 : Fin 3)) +
      Multiset.replicate 1 ((10 : ℝ), (0 : Fin 3)) := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have ha0 : majorityVote (rnnNeighbors 1 D_tr 0) = 0 := by
    rw [hN0, majorityVote_eq_iff]
    intro l hl
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  have hb0 : runnerUpLabel (rnnNeighbors 1 D_tr 0) = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha0 (by decide) fun l hl ↦ ?_
    rw [hN0]
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (by decide)
  have ha10 : majorityVote (rnnNeighbors 1 D_tr 10) = 1 := by
    rw [hN10, majorityVote_eq_iff]
    intro l hl
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by decide)
    · exact absurd rfl hl
    · exact Or.inl (by decide)
  have hb10 : runnerUpLabel (rnnNeighbors 1 D_tr 10) = 0 := by
    refine runnerUpLabel_of_counts_fin3 ha10 (by decide) fun l hl ↦ ?_
    rw [hN10]
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd rfl hl
    · exact Or.inl (by decide)
  have hrad0 : ¬ (((3 : ℕ) : ℤ) ≤ certifiedRadius (rnnNeighbors 1 D_tr 0)) := by
    rw [le_certifiedRadius_iff, ha0, hb0, hN0]
    simp only [voteCount_add, voteCount_replicate, Fin.not_lt_zero, ↓reduceIte]
    norm_num
  have hrad10 : ¬ (((3 : ℕ) : ℤ) ≤ certifiedRadius (rnnNeighbors 1 D_tr 10)) := by
    rw [le_certifiedRadius_iff, ha10, hb10, hN10]
    have h01 : (0 : Fin 3) < 1 := by decide
    simp only [voteCount_add, voteCount_replicate, h01, ↓reduceIte]
    norm_num
  have htm10 : tieAdjustedCorrectMargin 1 D_tr (10, 1) = 6 := by
    rw [tieAdjustedCorrectMargin_eq, ha10, hb10, hN10]
    have h01 : (0 : Fin 3) < 1 := by decide
    simp only [voteCount_add, voteCount_replicate, h01, ↓reduceIte]
    norm_num
  have htm0 : tieAdjustedCorrectMargin 1 D_tr (0, 0) = 5 := by
    rw [tieAdjustedCorrectMargin_eq, ha0, hb0, hN0]
    simp only [voteCount_add, voteCount_replicate, Fin.not_lt_zero, ↓reduceIte]
    norm_num
  have hcost10 : jointMisclassCost 1 D_tr 3 (10, 1) = 3 := by
    rw [jointMisclassCost_eq_max_sub, htm10]; norm_num
  have hcost0 : jointMisclassCost 1 D_tr 3 (0, 0) = 2 := by
    rw [jointMisclassCost_eq_max_sub, htm0]; norm_num
  have hw : jointOptIndex 1 D_tr U 3 = 2 := by
    refine jointOptIndex_eq_of_bounds 1 D_tr U 3 (by omega) ?_ ?_
    · have hf :
          (Finset.univ.filter fun i : Fin U.length ↦ 2 ≤ i.val + 1) = {⟨1, by simp [U]⟩} := by
        ext i; fin_cases i <;> simp [U]
      rw [hf, Finset.sum_singleton]
      change jointMisclassCost 1 D_tr 3 (0, 0) ≤ 3
      omega
    · intro w' hw1 hwlt
      have hw'1 : w' = 1 := by omega
      subst hw'1
      have hf : (Finset.univ.filter fun i : Fin U.length ↦ 1 ≤ i.val + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_add_iff_nonneg_left,
          zero_le]
      rw [hf]
      change (3 : ℤ) < ∑ i : Fin 2, jointMisclassCost 1 D_tr 3 U[i]
      rw [Fin.sum_univ_two]
      change (3 : ℤ) < jointMisclassCost 1 D_tr 3 (10, 1) + jointMisclassCost 1 D_tr 3 (0, 0)
      omega
  have hdistinct : Function.Injective fun i : Fin U.length ↦ rnnPredict 1 D_tr U[i].1 := by
    intro i j heq
    by_contra hne
    dsimp only at heq
    rw [rnnPredict_eq_majorityVote, rnnPredict_eq_majorityVote] at heq
    fin_cases i <;> fin_cases j <;> dsimp only at heq hne
    · exact hne rfl
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha0, ha10]
        at heq
      exact absurd heq (by decide)
    · simp only [U, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ha0, ha10]
        at heq
      exact absurd heq (by decide)
    · exact hne rfl
  have hantitone : Antitone fun i : Fin U.length ↦ tieAdjustedCorrectMargin 1 D_tr U[i] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
    · exact le_rfl
    · change tieAdjustedCorrectMargin 1 D_tr (0, 0) ≤ tieAdjustedCorrectMargin 1 D_tr (10, 1); omega
    · exact absurd hij (by decide)
    · exact le_rfl
  have hind0 : individualCertBound (rnnNeighbors 1) D_tr (U : Multiset (ℝ × Fin 3)) 3 = 0 := by
    rw [individualCertBound_eq_div, individualCertCount_eq_card_filter]
    have hfilt :
        ((U : Multiset (ℝ × Fin 3)).filter fun p ↦
          majorityVote (rnnNeighbors 1 D_tr p.1) = p.2 ∧
            ((3 : ℕ) : ℤ) ≤ certifiedRadius (rnnNeighbors 1 D_tr p.1)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro p hp
      simp only [U, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact fun h ↦ hrad10 h.2
      · exact fun h ↦ hrad0 h.2
    rw [hfilt, Multiset.card_zero, Nat.cast_zero, zero_div]
  have hjb : jointGroupLowerBound 1 D_tr U 3 = 1 / 2 := by
    rw [jointGroupLowerBound_eq_div, hw]
    simp only [U, List.length_cons, List.length_nil]
    norm_num
  have hCA : (1 / 2 : ℝ) ≤ certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 3 := by
    calc
      (1 / 2 : ℝ) = jointGroupLowerBound 1 D_tr U 3 := hjb.symm
      _ ≤ certifiedAccuracy (rnnPredict 1) D_tr (U : Multiset (ℝ × Fin 3)) 3 :=
        rnn_joint_group_certification 1 D_tr U 3 hdistinct hantitone
  exact ⟨D_tr, U, rfl, hdistinct, hantitone, hind0, hjb, hCA⟩

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses for Theorems 1–4 -/

/-- Joint-hypothesis non-vacuity witness for **Theorem 1** (kNN and rNN) and **Theorem 2**
on `ℝ` with `Fin 3` labels: concrete training and testing datasets with strictly positive
certified radius `e = 1` and strictly positive certified accuracy `= 1`. -/
theorem theorems_1_and_2_nonvacuous :
    ∃ (D_tr D_te : Multiset (ℝ × Fin 3)),
      0 < D_te.card ∧
      (1 : ℤ) ≤ certifiedRadius (rnnNeighbors 1 D_tr 0) ∧
      (1 : ℤ) ≤ certifiedRadius (knnNeighbors realFin3Rank 5 D_tr 0) ∧
      individualCertBound (rnnNeighbors 1) D_tr D_te 1 = 1 ∧
      individualCertBound (knnNeighbors realFin3Rank 5) D_tr D_te 1 = 1 ∧
      (1 : ℝ) ≤ certifiedAccuracy (rnnPredict 1) D_tr D_te 1 ∧
      (1 : ℝ) ≤ certifiedAccuracy (knnPredict realFin3Rank 5) D_tr D_te 1 := by
  set D_tr : Multiset (ℝ × Fin 3) :=
    Multiset.replicate 4 ((0 : ℝ), (0 : Fin 3)) +
    Multiset.replicate 1 ((0 : ℝ), (1 : Fin 3))
  set D_te : Multiset (ℝ × Fin 3) := ↑[((0 : ℝ), (0 : Fin 3))]
  have hNr : rnnNeighbors 1 D_tr 0 = D_tr := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have hNk : knnNeighbors realFin3Rank 5 D_tr 0 = D_tr := by
    classical
    symm
    refine eq_knnNeighbors_of_spec realFin3Rank 5 D_tr D_tr 0 le_rfl ?_ ?_
    · simp only [D_tr, Multiset.card_add, Multiset.card_replicate]; norm_num
    · intro _ _ q hq
      have h0 : D_tr - D_tr = 0 := by
        ext z; simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
      rw [h0] at hq
      exact absurd hq (Multiset.notMem_zero q)
  have ha : majorityVote D_tr = 0 := by
    rw [majorityVote_eq_iff]
    intro l hl
    simp only [D_tr, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  have hb : runnerUpLabel D_tr = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha (by decide) fun l hl ↦ ?_
    simp only [D_tr, voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (by decide)
  have hrad : ((1 : ℕ) : ℤ) ≤ certifiedRadius D_tr := by
    rw [le_certifiedRadius_iff, ha, hb]
    simp only [D_tr, voteCount_add, voteCount_replicate, Fin.not_lt_zero, ↓reduceIte]
    norm_num
  have hind_r : individualCertBound (rnnNeighbors 1) D_tr D_te 1 = 1 := by
    rw [individualCertBound_eq_div, individualCertCount_eq_card_filter]
    have hfilt : (D_te.filter fun p ↦ majorityVote (rnnNeighbors 1 D_tr p.1) = p.2 ∧
        ((1 : ℕ) : ℤ) ≤ certifiedRadius (rnnNeighbors 1 D_tr p.1)) = D_te := by
      rw [Multiset.filter_eq_self]
      intro p hp
      have hp0 : p = (0, 0) := by
        simpa only [D_te, Multiset.mem_coe, List.mem_singleton] using hp
      rw [hp0, hNr]
      exact ⟨ha, hrad⟩
    rw [hfilt]
    simp only [D_te, Multiset.coe_card, List.length_singleton, Nat.cast_one, div_one]
  have hind_k : individualCertBound (knnNeighbors realFin3Rank 5) D_tr D_te 1 = 1 := by
    rw [individualCertBound_eq_div, individualCertCount_eq_card_filter]
    have hfilt : (D_te.filter fun p ↦ majorityVote (knnNeighbors realFin3Rank 5 D_tr p.1) = p.2 ∧
        ((1 : ℕ) : ℤ) ≤ certifiedRadius (knnNeighbors realFin3Rank 5 D_tr p.1)) = D_te := by
      rw [Multiset.filter_eq_self]
      intro p hp
      have hp0 : p = (0, 0) := by
        simpa only [D_te, Multiset.mem_coe, List.mem_singleton] using hp
      rw [hp0, hNk]
      exact ⟨ha, hrad⟩
    rw [hfilt]
    simp only [D_te, Multiset.coe_card, List.length_singleton, Nat.cast_one, div_one]
  refine ⟨D_tr, D_te, by simp [D_te], hNr.symm ▸ hrad, hNk.symm ▸ hrad, hind_r, hind_k, ?_, ?_⟩
  · calc
      (1 : ℝ) = individualCertBound (rnnNeighbors 1) D_tr D_te 1 := hind_r.symm
      _ ≤ certifiedAccuracy (rnnPredict 1) D_tr D_te 1 :=
        rnn_individual_certification 1 D_tr D_te 1
  · calc
      (1 : ℝ) = individualCertBound (knnNeighbors realFin3Rank 5) D_tr D_te 1 := hind_k.symm
      _ ≤ certifiedAccuracy (knnPredict realFin3Rank 5) D_tr D_te 1 :=
        knn_individual_certification realFin3Rank 5 D_tr D_te 1

/-- Joint-hypothesis non-vacuity witness for **Theorem 3** and **Theorem 4** on `ℝ` with `Fin 3`
labels and `lam = 2` disjoint label-distinct groups of total size `3`, certifying `CA(3) ≥ 2 / 3`
strictly above zero. -/
theorem theorems_3_and_4_nonvacuous :
    ∃ (D_tr D_te : Multiset (ℝ × Fin 3)) (U : Fin 2 → List (ℝ × Fin 3)),
      0 < D_te.card ∧
      (∑ j : Fin 2, (U j : Multiset (ℝ × Fin 3))) = D_te ∧
      (∀ j : Fin 2, ((U j).map fun p ↦ rnnPredict 1 D_tr p.1).Nodup) ∧
      (2 / 3 : ℝ) ≤
        (∑ j : Fin 2,
          jointGroupLowerBound 1 D_tr (sortGroupByMargin 1 D_tr (U j)) 3 * ((U j).length : ℝ)) /
          (∑ j : Fin 2, ((U j).length : ℝ)) ∧
      (2 / 3 : ℝ) ≤ certifiedAccuracy (rnnPredict 1) D_tr D_te 3 := by
  set D_tr : Multiset (ℝ × Fin 3) :=
    Multiset.replicate 6 ((0 : ℝ), (0 : Fin 3)) +
    Multiset.replicate 1 ((0 : ℝ), (1 : Fin 3)) +
    Multiset.replicate 6 ((10 : ℝ), (1 : Fin 3)) +
    Multiset.replicate 1 ((10 : ℝ), (0 : Fin 3)) +
    Multiset.replicate 8 ((20 : ℝ), (2 : Fin 3))
  set U : Fin 2 → List (ℝ × Fin 3) := fun j ↦
    if j = 0 then [((10 : ℝ), (1 : Fin 3)), (0, 0)] else [((20 : ℝ), (2 : Fin 3))]
  set D_te : Multiset (ℝ × Fin 3) := ∑ j : Fin 2, (U j : Multiset (ℝ × Fin 3))
  have hN0 : rnnNeighbors 1 D_tr 0 =
      Multiset.replicate 6 ((0 : ℝ), (0 : Fin 3)) +
      Multiset.replicate 1 ((0 : ℝ), (1 : Fin 3)) := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have hN10 : rnnNeighbors 1 D_tr 10 =
      Multiset.replicate 6 ((10 : ℝ), (1 : Fin 3)) +
      Multiset.replicate 1 ((10 : ℝ), (0 : Fin 3)) := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have hN20 : rnnNeighbors 1 D_tr 20 = Multiset.replicate 8 ((20 : ℝ), (2 : Fin 3)) := by
    simp only [D_tr, rnnNeighbors_add, rnnNeighbors_replicate, Real.dist_eq]
    norm_num
  have ha0 : majorityVote (rnnNeighbors 1 D_tr 0) = 0 := by
    rw [hN0, majorityVote_eq_iff]
    intro l hl
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  have hb0 : runnerUpLabel (rnnNeighbors 1 D_tr 0) = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha0 (by decide) fun l hl ↦ ?_
    rw [hN0]; simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact absurd rfl hl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (by decide)
  have ha10 : majorityVote (rnnNeighbors 1 D_tr 10) = 1 := by
    rw [hN10, majorityVote_eq_iff]
    intro l hl
    simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by decide)
    · exact absurd rfl hl
    · exact Or.inl (by decide)
  have hb10 : runnerUpLabel (rnnNeighbors 1 D_tr 10) = 0 := by
    refine runnerUpLabel_of_counts_fin3 ha10 (by decide) fun l hl ↦ ?_
    rw [hN10]; simp only [voteCount_add, voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd rfl hl
    · exact Or.inl (by decide)
  have ha20 : majorityVote (rnnNeighbors 1 D_tr 20) = 2 := by
    rw [hN20, majorityVote_eq_iff]
    intro l hl
    simp only [voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact absurd rfl hl
  have hb20 : runnerUpLabel (rnnNeighbors 1 D_tr 20) = 1 := by
    refine runnerUpLabel_of_counts_fin3 ha20 (by decide) fun l hl ↦ ?_
    rw [hN20]; simp only [voteCount_replicate]
    fin_cases l <;> dsimp only at hl ⊢
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd rfl hl
  have htm10 : tieAdjustedCorrectMargin 1 D_tr (10, 1) = 6 := by
    rw [tieAdjustedCorrectMargin_eq, ha10, hb10, hN10]
    have h01 : (0 : Fin 3) < 1 := by decide
    simp only [voteCount_add, voteCount_replicate, h01, ↓reduceIte]
    norm_num
  have htm0 : tieAdjustedCorrectMargin 1 D_tr (0, 0) = 5 := by
    rw [tieAdjustedCorrectMargin_eq, ha0, hb0, hN0]
    simp only [voteCount_add, voteCount_replicate, Fin.not_lt_zero, ↓reduceIte]
    norm_num
  have htm20 : tieAdjustedCorrectMargin 1 D_tr (20, 2) = 9 := by
    rw [tieAdjustedCorrectMargin_eq, ha20, hb20, hN20]
    have h12 : (1 : Fin 3) < 2 := by decide
    simp only [voteCount_replicate, h12, ↓reduceIte]
    norm_num
  have hcost10 : jointMisclassCost 1 D_tr 3 (10, 1) = 3 := by
    rw [jointMisclassCost_eq_max_sub, htm10]; norm_num
  have hcost0 : jointMisclassCost 1 D_tr 3 (0, 0) = 2 := by
    rw [jointMisclassCost_eq_max_sub, htm0]; norm_num
  have hcost20 : jointMisclassCost 1 D_tr 3 (20, 2) = 6 := by
    rw [jointMisclassCost_eq_max_sub, htm20]; norm_num
  -- Both `U 0` and `U 1` are already sorted by `tieAdjustedCorrectMargin`.
  have hsort0 : sortGroupByMargin 1 D_tr (U 0) = U 0 := by
    have hperm := sortGroupByMargin_perm 1 D_tr (U 0)
    have hanti := sortGroupByMargin_antitone 1 D_tr (U 0)
    have hU0 : U 0 = [((10 : ℝ), (1 : Fin 3)), (0, 0)] := rfl
    have hlen : (sortGroupByMargin 1 D_tr (U 0)).length = 2 := by
      rw [hperm.length_eq, hU0]; rfl
    match hs : sortGroupByMargin 1 D_tr (U 0) with
    | [] => simp [hs] at hlen
    | [a] => simp [hs] at hlen
    | a :: b :: c :: rest => simp [hs] at hlen
    | [a, b] =>
      rw [hs, hU0] at hperm
      have ha_mem : a ∈ [((10 : ℝ), (1 : Fin 3)), (0, 0)] :=
        hperm.subset (List.mem_cons.mpr (Or.inl rfl))
      have hb_mem : b ∈ [((10 : ℝ), (1 : Fin 3)), (0, 0)] :=
        hperm.subset (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      have hne_ab : a ≠ b := by
        have hnd : ([((10 : ℝ), (1 : Fin 3)), (0, 0)]).Nodup := by
          simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          norm_num
        have hnd' := hperm.nodup_iff.mpr hnd
        exact (List.nodup_cons.mp hnd').1 ∘ (List.mem_singleton.mpr ·)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hne_ab
      · rfl
      · have h01 : (⟨0, by simp [hs]⟩ : Fin (sortGroupByMargin 1 D_tr (U 0)).length) ≤
            ⟨1, by simp [hs]⟩ := Fin.le_def.mpr (Nat.zero_le 1)
        have hle := hanti h01
        simp only [hs, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
          htm0, htm10] at hle
        omega
      · exact absurd rfl hne_ab
  have hsort1 : sortGroupByMargin 1 D_tr (U 1) = U 1 :=
    List.perm_singleton.mp (sortGroupByMargin_perm 1 D_tr (U 1))
  have hw0 : jointOptIndex 1 D_tr (U 0) 3 = 2 := by
    refine jointOptIndex_eq_of_bounds 1 D_tr (U 0) 3 (by omega) ?_ ?_
    · have hf : (Finset.univ.filter fun i : Fin (U 0).length ↦ 2 ≤ i.val + 1) =
          {⟨1, by simp [U]⟩} := by
        ext i; fin_cases i <;> simp [U]
      rw [hf, Finset.sum_singleton]
      change jointMisclassCost 1 D_tr 3 (0, 0) ≤ 3
      omega
    · intro w' hw1 hwlt
      have hw'1 : w' = 1 := by omega
      subst hw'1
      have hf : (Finset.univ.filter fun i : Fin (U 0).length ↦ 1 ≤ i.val + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_add_iff_nonneg_left,
          zero_le]
      rw [hf]
      change (3 : ℤ) < ∑ i : Fin 2, jointMisclassCost 1 D_tr 3 (U 0)[i]
      rw [Fin.sum_univ_two]
      change (3 : ℤ) < jointMisclassCost 1 D_tr 3 (10, 1) + jointMisclassCost 1 D_tr 3 (0, 0)
      omega
  have hw1 : jointOptIndex 1 D_tr (U 1) 3 = 2 :=
    jointOptIndex_singleton_of_lt 1 D_tr 3 (20, 2) (by omega)
  have hdistinct : ∀ j : Fin 2, ((U j).map fun p ↦ rnnPredict 1 D_tr p.1).Nodup := by
    intro j
    fin_cases j <;> dsimp only
    · change ([((10 : ℝ), (1 : Fin 3)), (0, 0)].map fun p ↦ rnnPredict 1 D_tr p.1).Nodup
      simp only [List.map_cons, List.map_nil, rnnPredict_eq_majorityVote, ha10, ha0,
        List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true]
      decide
    · change ([((20 : ℝ), (2 : Fin 3))].map fun p ↦ rnnPredict 1 D_tr p.1).Nodup
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self]
  have hbound :
      (∑ j : Fin 2,
        jointGroupLowerBound 1 D_tr (sortGroupByMargin 1 D_tr (U j)) 3 * ((U j).length : ℝ)) /
        (∑ j : Fin 2, ((U j).length : ℝ)) = 2 / 3 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hsort0, hsort1,
      jointGroupLowerBound_eq_div, jointGroupLowerBound_eq_div, hw0, hw1]
    simp only [U, ↓reduceIte, Fin.reduceEq, List.length_cons, List.length_nil]
    norm_num
  have hCA := rnn_joint_certification 1 D_tr D_te 3 U rfl hdistinct
  refine ⟨D_tr, D_te, U, ?_, rfl, hdistinct, le_of_eq hbound.symm, hbound ▸ hCA⟩
  simp only [D_te, Fin.sum_univ_two, U, ↓reduceIte, Fin.reduceEq, Multiset.card_add,
    Multiset.coe_card, List.length_cons, List.length_nil]
  omega

end Papers.arxiv_2012_03765
