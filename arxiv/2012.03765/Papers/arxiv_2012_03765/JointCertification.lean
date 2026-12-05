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

public import Papers.arxiv_2012_03765.IndividualCertification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Joint Certification of rNN and ISLAND Grouping (Theorems 3 and 4)

This module formalizes Section 3.2 and Appendix C of
Jinyuan Jia, Yupei Liu, Xiaoyu Cao, and Neil Zhenqiang Gong,
*"Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks"*
(`arXiv:2012.03765`):

- Per-example joint misclassification cost `jointMisclassCost` and the optimization index
  `jointOptIndex` solving Equation (5).
- **Theorem 3**: joint certification lower bound on a
  group `U` of testing examples with pairwise distinct rNN predicted labels under the repaired
  non-increasing tie-adjusted margin ordering (`rnn_joint_group_certification`), the sharper
  non-increasing cost ordering (`rnn_joint_group_certification_of_antitone_cost`), and an
  ordering-free sorted variant (`rnn_joint_group_certification_sorted`).
  (A concrete counterexample showing that the literal tie-unadjusted ordering of Equation (4),
  is insufficient is proved in `Witnesses.lean`.)
- **Theorem 4** (`\label{joint_dataset_aggregate_opt}`, Appendix C): weighted-average
  aggregation of group certified accuracy bounds over any partition of `D_te` into disjoint
  groups (`joint_certification_aggregate`, `rnn_joint_certification`,
  `rnn_joint_certification_ordered`).
- **ISLAND grouping** (Section 3.2): formalization of the Isolation and Division (`ISLAND`)
  partitioning algorithm (`islandGroups`, `islandCertBound`), proof that it yields a valid
  label-distinct partition of `D_te` (`islandGroups_valid`), soundness via Theorem 4
  (`island_certification_sound`), and proof that ISLAND always dominates Theorem 2 individual
  certification (`individual_le_island_bound`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03765

/-! ### Joint Misclassification Cost and Optimization Index -/

/-- Literal margin sort key `(s_a - s_b) · I(a = y)` from Equation (4) of `arXiv:2012.03765`,
without the tie-breaking indicator
`I(a > b)`. -/
noncomputable def literalMarginKey {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (p : X × L) : ℤ :=
  if majorityVote (rnnNeighbors r D_tr p.1) = p.2 then
    (voteCount (rnnNeighbors r D_tr p.1) (majorityVote (rnnNeighbors r D_tr p.1)) : ℤ) -
      (voteCount (rnnNeighbors r D_tr p.1) (runnerUpLabel (rnnNeighbors r D_tr p.1)) : ℤ)
  else 0

/-- Evaluation formula for `literalMarginKey`. -/
theorem literalMarginKey_eq {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (p : X × L) :
    literalMarginKey r D_tr p =
      if majorityVote (rnnNeighbors r D_tr p.1) = p.2 then
        (voteCount (rnnNeighbors r D_tr p.1) (majorityVote (rnnNeighbors r D_tr p.1)) : ℤ) -
          (voteCount (rnnNeighbors r D_tr p.1) (runnerUpLabel (rnnNeighbors r D_tr p.1)) : ℤ)
      else 0 := by
  rfl

/-- Tie-adjusted margin sort key `(s_a - s_b + I(a > b)) · I(a = y)`, which repairs Equation (4)
of `arXiv:2012.03765` so that the summands in Equation (5) are
guaranteed to be non-increasing. -/
noncomputable def tieAdjustedCorrectMargin {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (p : X × L) : ℤ :=
  if majorityVote (rnnNeighbors r D_tr p.1) = p.2 then
    (voteCount (rnnNeighbors r D_tr p.1) (majorityVote (rnnNeighbors r D_tr p.1)) : ℤ) -
      (voteCount (rnnNeighbors r D_tr p.1) (runnerUpLabel (rnnNeighbors r D_tr p.1)) : ℤ) +
      if runnerUpLabel (rnnNeighbors r D_tr p.1) < majorityVote (rnnNeighbors r D_tr p.1)
      then 1 else 0
  else 0

/-- Evaluation formula for `tieAdjustedCorrectMargin`. -/
theorem tieAdjustedCorrectMargin_eq {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (p : X × L) :
    tieAdjustedCorrectMargin r D_tr p =
      if majorityVote (rnnNeighbors r D_tr p.1) = p.2 then
        (voteCount (rnnNeighbors r D_tr p.1) (majorityVote (rnnNeighbors r D_tr p.1)) : ℤ) -
          (voteCount (rnnNeighbors r D_tr p.1) (runnerUpLabel (rnnNeighbors r D_tr p.1)) : ℤ) +
          if runnerUpLabel (rnnNeighbors r D_tr p.1) < majorityVote (rnnNeighbors r D_tr p.1)
          then 1 else 0
      else 0 := by
  rfl

/-- Lower bound `max(s_a - s_b - e + I(a > b), 0) · I(a = y)` on the number of removed
`a`-labeled neighbors required for rNN to misclassify `p = (x, y)` at poisoning size `e`
(Theorem 3, Equation (5) of `arXiv:2012.03765`). -/
noncomputable def jointMisclassCost {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (p : X × L) : ℤ :=
  if majorityVote (rnnNeighbors r D_tr p.1) = p.2 then
    max ((voteCount (rnnNeighbors r D_tr p.1) (majorityVote (rnnNeighbors r D_tr p.1)) : ℤ) -
      (voteCount (rnnNeighbors r D_tr p.1) (runnerUpLabel (rnnNeighbors r D_tr p.1)) : ℤ) -
      (e : ℤ) +
      if runnerUpLabel (rnnNeighbors r D_tr p.1) < majorityVote (rnnNeighbors r D_tr p.1)
      then 1 else 0) 0
  else 0

/-- `jointMisclassCost` is always nonnegative. -/
theorem jointMisclassCost_nonneg {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (p : X × L) :
    (0 : ℤ) ≤ jointMisclassCost r D_tr e p := by
  unfold jointMisclassCost
  by_cases hp : majorityVote (rnnNeighbors r D_tr p.1) = p.2
  · simp only [hp, ↓reduceIte]
    exact le_max_right _ _
  · simp only [hp, ↓reduceIte, le_refl]

/-- `jointMisclassCost` equals `max (tieAdjustedCorrectMargin - e) 0`. -/
theorem jointMisclassCost_eq_max_sub {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (p : X × L) :
    jointMisclassCost r D_tr e p = max (tieAdjustedCorrectMargin r D_tr p - (e : ℤ)) 0 := by
  unfold jointMisclassCost tieAdjustedCorrectMargin
  by_cases hp : majorityVote (rnnNeighbors r D_tr p.1) = p.2
  · simp only [hp, ↓reduceIte]
    congr 1
    omega
  · simp only [hp, ↓reduceIte]
    exact (max_eq_right (sub_nonpos.mpr (Int.natCast_nonneg e))).symm

/-- Monotonicity: if `p` has at least as large `tieAdjustedCorrectMargin` as `q`, then its
`jointMisclassCost` at every poisoning size `e` is also at least as large. -/
theorem jointMisclassCost_mono_of_tieAdjustedMargin {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) {p q : X × L}
    (h : tieAdjustedCorrectMargin r D_tr q ≤ tieAdjustedCorrectMargin r D_tr p) :
    jointMisclassCost r D_tr e q ≤ jointMisclassCost r D_tr e p := by
  rw [jointMisclassCost_eq_max_sub, jointMisclassCost_eq_max_sub]
  exact max_le_max_right 0 (Int.sub_le_sub_right h _)

/-- `e < jointMisclassCost r D_tr e p` holds if and only if `p` is individually certified correct
by Theorem 1 at poisoning size `e`. -/
theorem lt_jointMisclassCost_iff {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (p : X × L) :
    (e : ℤ) < jointMisclassCost r D_tr e p ↔
      majorityVote (rnnNeighbors r D_tr p.1) = p.2 ∧
        (e : ℤ) ≤ certifiedRadius (rnnNeighbors r D_tr p.1) := by
  rw [le_certifiedRadius_iff, jointMisclassCost_eq_max_sub, tieAdjustedCorrectMargin_eq]
  by_cases hp : majorityVote (rnnNeighbors r D_tr p.1) = p.2
  · simp only [hp, ↓reduceIte, true_and, lt_max_iff]
    constructor
    · rintro (h | h) <;> omega
    · intro h
      exact Or.inl (by omega)
  · simp only [hp, ↓reduceIte, false_and, iff_false]
    omega

/-- Optimal index `w = argmin_{w' ≥ 1} w'` subject to `∑_{i=w'}^m jointMisclassCost(U_i) ≤ e`
(Equation (5), `\label{optimizationw}` of `arXiv:2012.03765`). -/
noncomputable def jointOptIndex {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) : ℕ :=
  sInf { w' : ℕ | 1 ≤ w' ∧
    (∑ i : Fin U.length with w' ≤ i.val + 1, jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ) }

private lemma jointOptIndex_feasible_length_add_one {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) :
    U.length + 1 ∈ { w' : ℕ | 1 ≤ w' ∧
      (∑ i : Fin U.length with w' ≤ i.val + 1, jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ) } := by
  refine ⟨by omega, ?_⟩
  have hemp : (Finset.univ.filter fun i : Fin U.length ↦ U.length + 1 ≤ i.val + 1) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hemp, Finset.sum_empty]
  exact Int.natCast_nonneg e

/-- `jointOptIndex` satisfies `1 ≤ w` and the tail-sum feasibility constraint of Equation (5). -/
theorem jointOptIndex_spec {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) :
    1 ≤ jointOptIndex r D_tr U e ∧
      (∑ i : Fin U.length with jointOptIndex r D_tr U e ≤ i.val + 1,
        jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ) :=
  Nat.sInf_mem ⟨U.length + 1, jointOptIndex_feasible_length_add_one r D_tr U e⟩

/-- `jointOptIndex` is at most `U.length + 1`. -/
theorem jointOptIndex_le_length_add_one {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) :
    jointOptIndex r D_tr U e ≤ U.length + 1 :=
  Nat.sInf_le (jointOptIndex_feasible_length_add_one r D_tr U e)

/-- Minimality of `jointOptIndex`: any feasible `w' ≥ 1` satisfies `jointOptIndex ≤ w'`. -/
theorem jointOptIndex_le_of_feasible {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) {w' : ℕ}
    (hw1 : 1 ≤ w')
    (hsum : (∑ i : Fin U.length with w' ≤ i.val + 1,
      jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ)) :
    jointOptIndex r D_tr U e ≤ w' :=
  Nat.sInf_le ⟨hw1, hsum⟩

/-- Characterization of `jointOptIndex` by feasibility at `w` and infeasibility below `w`. -/
theorem jointOptIndex_eq_of_bounds {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) {w : ℕ}
    (hw1 : 1 ≤ w)
    (hfeas : (∑ i : Fin U.length with w ≤ i.val + 1,
      jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ))
    (hinfeas : ∀ w' : ℕ, 1 ≤ w' → w' < w →
      (e : ℤ) < ∑ i : Fin U.length with w' ≤ i.val + 1,
        jointMisclassCost r D_tr e U[i]) :
    jointOptIndex r D_tr U e = w := by
  apply le_antisymm
  · exact jointOptIndex_le_of_feasible r D_tr U e hw1 hfeas
  · by_contra hlt
    push Not at hlt
    have hspec := jointOptIndex_spec r D_tr U e
    have hbad := hinfeas (jointOptIndex r D_tr U e) hspec.1 hlt
    omega

/-- The joint certification group lower bound `(w - 1) / |U|` from Theorem 3 of
`arXiv:2012.03765`. -/
noncomputable def jointGroupLowerBound {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) : ℝ :=
  ((jointOptIndex r D_tr U e - 1 : ℕ) : ℝ) / (U.length : ℝ)

/-- Ratio formula for `jointGroupLowerBound`. -/
theorem jointGroupLowerBound_eq_div {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ) :
    jointGroupLowerBound r D_tr U e =
      ((jointOptIndex r D_tr U e - 1 : ℕ) : ℝ) / (U.length : ℝ) := by
  rfl

/-- For a singleton group `[p]` with `e < jointMisclassCost r D_tr e p`, `jointOptIndex = 2`. -/
theorem jointOptIndex_singleton_of_lt {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (p : X × L)
    (hlt : (e : ℤ) < jointMisclassCost r D_tr e p) :
    jointOptIndex r D_tr [p] e = 2 := by
  refine jointOptIndex_eq_of_bounds r D_tr [p] e (by omega) ?_ ?_
  · have hemp : (Finset.univ.filter fun i : Fin [p].length ↦ 2 ≤ i.val + 1) = ∅ := by
      ext i
      simp only [List.length_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    exact Int.natCast_nonneg e
  · intro w' hw1 hwlt
    have hw'eq : w' = 1 := by omega
    subst hw'eq
    have huniv :
        (Finset.univ.filter fun i : Fin [p].length ↦ 1 ≤ i.val + 1) = {⟨0, by simp⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have hi : i.val < 1 := i.isLt
      omega
    rw [huniv, Finset.sum_singleton]
    exact hlt

/-! ### Combinatorial Rearrangement and Per-Example Removal Bound -/

private lemma sum_tail_le_sum_subset_of_antitone {m : ℕ} {c : Fin m → ℤ}
    (hc : Antitone c) (S : Finset (Fin m)) :
    (∑ i : Fin m with m - S.card ≤ i.val, c i) ≤ ∑ i ∈ S, c i := by
  set T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ m - S.card ≤ i.val
  have hScard_le : S.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have hTcard : T.card = S.card := by
    have hbij : T.card = (Finset.Ico (m - S.card) m).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro n hn
        rw [Finset.mem_Ico] at hn
        exact ⟨⟨n, hn.2⟩,
          by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hn.1, rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  have hdisj1 : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (T ∩ S) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hST_union : (S ∩ T) ∪ (S \ T) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ T <;> simp only [hx, and_true, and_false, not_true_eq_false,
      not_false_eq_true, or_false, false_or]
  have hTS_union : (T ∩ S) ∪ (T \ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ S <;> simp only [hx, and_true, and_false, not_true_eq_false,
      not_false_eq_true, or_false, false_or]
  have hS_split : ∑ i ∈ S, c i = (∑ i ∈ S ∩ T, c i) + (∑ i ∈ S \ T, c i) := by
    rw [← Finset.sum_union hdisj1, hST_union]
  have hT_split : ∑ i ∈ T, c i = (∑ i ∈ S ∩ T, c i) + (∑ i ∈ T \ S, c i) := by
    rw [Finset.inter_comm S T, ← Finset.sum_union hdisj2, hTS_union]
  have hdiff_card : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm T S] at h2
    omega
  change ∑ i ∈ T, c i ≤ ∑ i ∈ S, c i
  rw [hS_split, hT_split]
  have hdiff_le : ∑ i ∈ T \ S, c i ≤ ∑ i ∈ S \ T, c i := by
    by_cases h0 : (S \ T).card = 0
    · have hST : S \ T = ∅ := Finset.card_eq_zero.mp h0
      have hTS : T \ S = ∅ := Finset.card_eq_zero.mp (hdiff_card ▸ h0)
      rw [hST, hTS]
    · have hpos : (0 : ℤ) < ((S \ T).card : ℤ) := by omega
      have hmul : ((S \ T).card : ℤ) * (∑ j ∈ T \ S, c j) ≤
          ((T \ S).card : ℤ) * (∑ i ∈ S \ T, c i) := by
        calc
          ((S \ T).card : ℤ) * (∑ j ∈ T \ S, c j)
              = ∑ j ∈ T \ S, ∑ _i ∈ S \ T, c j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ _j ∈ T \ S, ∑ i ∈ S \ T, c i := by
                refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
                have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
                have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
                simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hiT hjT
                exact hc (Fin.le_def.mpr (by omega))
          _ = ((T \ S).card : ℤ) * (∑ i ∈ S \ T, c i) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← hdiff_card] at hmul
      exact le_of_mul_le_mul_left hmul hpos
  omega

/-- Key rNN per-example bound (proof of Theorem 3, `main.tex:281-284`): if `D_tr'` has
`poisoningSize D_tr D_tr' ≤ e` and rNN misclassifies `(x, y)` under `D_tr'`, then the number of
removed clean `a`-labeled neighbors in `D_tr - D_tr'` is at least
`jointMisclassCost r D_tr e (x, y)`. -/
theorem jointMisclassCost_le_removed_votes {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L] [DecidableEq X]
    (r : ℝ) (D_tr D_tr' : Multiset (X × L)) (e : ℕ) (p : X × L)
    (hS : poisoningSize D_tr D_tr' ≤ e)
    (hmis : rnnPredict r D_tr' p.1 ≠ p.2) :
    jointMisclassCost r D_tr e p ≤ voteCount (D_tr - D_tr') (rnnPredict r D_tr p.1) := by
  set N := rnnNeighbors r D_tr p.1 with hN_def
  set N' := rnnNeighbors r D_tr' p.1 with hN'_def
  set a := majorityVote N with ha_def
  have hpred : rnnPredict r D_tr p.1 = a := by rw [rnnPredict_eq_majorityVote]
  rw [hpred]
  by_cases hay : a = p.2
  · set a' := majorityVote N' with ha'_def
    have hne : a' ≠ a := by
      rw [ha'_def, hN'_def, ← rnnPredict_eq_majorityVote, hay]
      exact hmis
    -- Lower bound on `s_a*` in terms of removed `a`-labeled neighbors `e_i`.
    set e_i := voteCount (rnnNeighbors r (D_tr - D_tr') p.1) a
    have he_i_le : e_i ≤ voteCount (D_tr - D_tr') a :=
      voteCount_le_voteCount (rnnNeighbors_le r (D_tr - D_tr') p.1) a
    have hsa_lb : voteCount N a ≤ voteCount N' a + e_i := by
      have hle : N ≤ N' + rnnNeighbors r (D_tr - D_tr') p.1 := by
        rw [rnnNeighbors_sub, ← hN_def, ← hN'_def, Multiset.le_iff_count]
        intro q
        simp only [Multiset.count_add, Multiset.count_sub]
        omega
      calc
        voteCount N a ≤ voteCount (N' + rnnNeighbors r (D_tr - D_tr') p.1) a :=
          voteCount_le_voteCount hle a
        _ = voteCount N' a + e_i := voteCount_add N' _ a
    -- Upper bound on `s_{a'}*` using at most `e` added neighbors.
    have hsa'_ub : voteCount N' a' ≤ voteCount N a' + e := by
      have h1 := voteCount_sub_le_card_sub N' N a'
      have h2 : (N' - N).card ≤ poisoningSize D_tr D_tr' :=
        rnnNeighbors_sub_right_card_le r D_tr D_tr' p.1
      omega
    -- Since `a'` wins in `N'`, `a'` beats `a` lexicographically in `N'`.
    have hbeats := (majorityVote_eq_iff N' a').mp rfl a hne.symm
    have hcomp := tieAdjustedMargin_le_competitor N hne
    rw [← ha_def] at hcomp
    have hcost_le :
        (voteCount N a : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) - (e : ℤ) +
          (if runnerUpLabel N < a then 1 else 0) ≤ (e_i : ℤ) := by
      by_cases ha'a : a' < a
      · simp only [ha'a, ↓reduceIte] at hcomp
        rcases hbeats with hlt | ⟨_, hlt⟩
        · omega
        · exact absurd hlt (not_lt.mpr (le_of_lt ha'a))
      · simp only [ha'a, ↓reduceIte] at hcomp
        rcases hbeats with hlt | ⟨heq, _⟩ <;> omega
    have hlhs : jointMisclassCost r D_tr e p =
        max ((voteCount N a : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) - (e : ℤ) +
          if runnerUpLabel N < a then 1 else 0) 0 := by
      unfold jointMisclassCost
      rw [← hN_def, ← ha_def]
      simp only [hay, ↓reduceIte]
    rw [hlhs]
    exact max_le (le_trans hcost_le (Int.ofNat_le.mpr he_i_le)) (Int.natCast_nonneg _)
  · have hlhs : jointMisclassCost r D_tr e p = 0 := by
      unfold jointMisclassCost
      rw [← hN_def, ← ha_def]
      simp only [hay, ↓reduceIte]
    rw [hlhs]
    exact Int.natCast_nonneg _

private lemma correctCount_coe_list {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D : Multiset (X × L)) (U : List (X × L)) :
    correctCount M D (U : Multiset (X × L)) +
      (Finset.univ.filter fun i : Fin U.length ↦ M D U[i].1 ≠ U[i].2).card = U.length := by
  induction U with
  | nil =>
    simp only [Multiset.coe_nil, correctCount_zero, List.length_nil, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty, add_zero]
  | cons p U ih =>
    have hcoe : ((p :: U : List (X × L)) : Multiset (X × L)) = p ::ₘ (U : Multiset (X × L)) := rfl
    rw [hcoe, correctCount_cons]
    set S := Finset.univ.filter fun i : Fin (p :: U).length ↦ M D (p :: U)[i].1 ≠ (p :: U)[i].2
    set S' := Finset.univ.filter fun i : Fin U.length ↦ M D U[i].1 ≠ U[i].2
    have hlen : (p :: U).length = U.length + 1 := rfl
    have hS : S.card = S'.card + if M D p.1 = p.2 then 0 else 1 := by
      have hsucc : (S.filter fun i : Fin (p :: U).length ↦ i ≠ 0).card = S'.card := by
        refine Finset.card_bij (fun i hi ↦ i.pred (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).1
          have hne0 := (Finset.mem_filter.mp hi).2
          have hmem : M D (p :: U)[i].1 ≠ (p :: U)[i].2 := (Finset.mem_filter.mp h1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hget : U[i.pred hne0] = (p :: U)[i] := by
            cases i with
            | mk v hv =>
              cases v with
              | zero => exact absurd rfl hne0
              | succ k => rfl
          simpa only [hget] using hmem
        · intro i₁ _ i₂ _ heq
          have hsucc_eq := congrArg Fin.succ heq
          simpa only [Fin.succ_pred] using hsucc_eq
        · intro j hj
          have hjmem : M D U[j].1 ≠ U[j].2 := (Finset.mem_filter.mp hj).2
          refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.succ_ne_zero j⟩
          exact hjmem
      have hsplit : S.card =
          (S.filter fun i ↦ i = 0).card + (S.filter fun i ↦ i ≠ 0).card := by
        simpa only [not_not] using
          (Finset.card_filter_add_card_filter_not (s := S) (· = 0)).symm
      rw [hsplit, hsucc, add_comm]
      congr 1
      by_cases hp : M D p.1 = p.2
      · simp only [hp, ↓reduceIte]
        have hemp : (S.filter fun i ↦ i = 0) = ∅ := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hne hi0
          subst hi0
          exact hne hp
        rw [hemp, Finset.card_empty]
      · simp only [hp, ↓reduceIte]
        have hsing : (S.filter fun i ↦ i = 0) = {0} := by
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.2
          · rintro rfl
            exact ⟨hp, rfl⟩
        rw [hsing, Finset.card_singleton]
    by_cases hp : M D p.1 = p.2 <;> simp only [hp, ↓reduceIte] at hS ⊢ <;> omega

/-! ### Theorem 3: Group Joint Certification for rNN -/

/-- **Theorem 3 (rNN group joint certification — sharp antitone-cost form)**
(`\label{nn_certified_theorem_opt}` of `arXiv:2012.03765`): for any group `U` of testing examples
with pairwise distinct rNN predicted labels ordered so that `jointMisclassCost` is non-increasing,
the certified accuracy of rNN on `U` at poisoning size `e` is at least `(w - 1) / |U|`. -/
theorem rnn_joint_group_certification_of_antitone_cost {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ)
    (hdistinct : Function.Injective fun i : Fin U.length ↦ rnnPredict r D_tr U[i].1)
    (hantitone : Antitone fun i : Fin U.length ↦ jointMisclassCost r D_tr e U[i]) :
    jointGroupLowerBound r D_tr U e ≤
      certifiedAccuracy (rnnPredict r) D_tr (U : Multiset (X × L)) e := by
  classical
  rw [le_certifiedAccuracy_iff]
  intro D_tr' hS
  set S : Finset (Fin U.length) :=
    Finset.univ.filter fun i : Fin U.length ↦ rnnPredict r D_tr' U[i].1 ≠ U[i].2
  -- Step 1: Total cost over misclassified examples is bounded by `e`.
  have hsum_S : (∑ i ∈ S, jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ) := by
    calc
      ∑ i ∈ S, jointMisclassCost r D_tr e U[i]
          ≤ ∑ i ∈ S, (voteCount (D_tr - D_tr') (rnnPredict r D_tr U[i].1) : ℤ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact jointMisclassCost_le_removed_votes r D_tr D_tr' e U[i] hS
              (Finset.mem_filter.mp hi).2
      _ = ((∑ i ∈ S, voteCount (D_tr - D_tr') (rnnPredict r D_tr U[i].1) : ℕ) : ℤ) := by
            exact (Nat.cast_sum S _).symm
      _ = ((∑ l ∈ S.image (fun i : Fin U.length ↦ rnnPredict r D_tr U[i].1),
            voteCount (D_tr - D_tr') l : ℕ) : ℤ) := by
            congr 1
            exact (Finset.sum_image fun i _ j _ heq ↦ hdistinct heq).symm
      _ ≤ ((D_tr - D_tr').card : ℤ) :=
            Int.ofNat_le.mpr (sum_voteCount_le_card (D_tr - D_tr') _)
      _ ≤ (poisoningSize D_tr D_tr' : ℤ) :=
            Int.ofNat_le.mpr (card_sub_le_poisoningSize D_tr D_tr')
      _ ≤ (e : ℤ) := Int.ofNat_le.mpr hS
  -- Step 2: By antitonicity, the last `|S|` terms sum to at most `e`.
  have htail :
      (∑ i : Fin U.length with U.length - S.card + 1 ≤ i.val + 1,
        jointMisclassCost r D_tr e U[i]) ≤ (e : ℤ) := by
    have hfilt :
        (Finset.univ.filter fun i : Fin U.length ↦ U.length - S.card + 1 ≤ i.val + 1) =
          (Finset.univ.filter fun i : Fin U.length ↦ U.length - S.card ≤ i.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfilt]
    exact le_trans (sum_tail_le_sum_subset_of_antitone hantitone S) hsum_S
  -- Step 3: Minimality of `jointOptIndex` yields `w - 1 ≤ correctCount`.
  have hw_le : jointOptIndex r D_tr U e ≤ U.length - S.card + 1 :=
    jointOptIndex_le_of_feasible r D_tr U e (by omega) htail
  have hcorr : correctCount (rnnPredict r) D_tr' (U : Multiset (X × L)) + S.card = U.length :=
    correctCount_coe_list (rnnPredict r) D_tr' U
  have hbound_nat : jointOptIndex r D_tr U e - 1 ≤
      correctCount (rnnPredict r) D_tr' (U : Multiset (X × L)) := by
    omega
  rw [jointGroupLowerBound]
  have hcard_eq : ((U : Multiset (X × L)).card : ℝ) = (U.length : ℝ) := by
    simp only [Multiset.coe_card]
  rw [← hcard_eq]
  exact div_le_accuracy (rnnPredict r) D_tr' (U : Multiset (X × L)) (Nat.cast_le.mpr hbound_nat)

/-- **Theorem 3 (rNN group joint certification — repaired Equation (4) ordering)**
(`\label{nn_certified_theorem_opt}` of `arXiv:2012.03765`): for any group `U` of testing examples
with pairwise distinct rNN predicted labels ordered in non-increasing tie-adjusted margin
`(s_{a_i} - s_{b_i} + I(a_i > b_i)) · I(a_i = y_i)`, the certified accuracy of rNN on `U` at
poisoning size `e` is at least `(w - 1) / |U|`. -/
theorem rnn_joint_group_certification {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ)
    (hdistinct : Function.Injective fun i : Fin U.length ↦ rnnPredict r D_tr U[i].1)
    (horder : Antitone fun i : Fin U.length ↦ tieAdjustedCorrectMargin r D_tr U[i]) :
    jointGroupLowerBound r D_tr U e ≤
      certifiedAccuracy (rnnPredict r) D_tr (U : Multiset (X × L)) e :=
  rnn_joint_group_certification_of_antitone_cost r D_tr U e hdistinct fun _ _ hij ↦
    jointMisclassCost_mono_of_tieAdjustedMargin r D_tr e (horder hij)

/-- Sort a group `U` of testing examples in non-increasing order of `tieAdjustedCorrectMargin`. -/
noncomputable def sortGroupByMargin {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) : List (X × L) := by
  classical
  exact U.mergeSort fun p q ↦
    decide (tieAdjustedCorrectMargin r D_tr q ≤ tieAdjustedCorrectMargin r D_tr p)

/-- `sortGroupByMargin r D_tr U` is a permutation of `U`. -/
theorem sortGroupByMargin_perm {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) :
    (sortGroupByMargin r D_tr U).Perm U := by
  classical
  exact List.mergeSort_perm U _

/-- `sortGroupByMargin r D_tr U` has the same length as `U`. -/
theorem sortGroupByMargin_length {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) :
    (sortGroupByMargin r D_tr U).length = U.length :=
  (sortGroupByMargin_perm r D_tr U).length_eq

/-- `sortGroupByMargin r D_tr U` is sorted in non-increasing order of
`tieAdjustedCorrectMargin`. -/
theorem sortGroupByMargin_antitone {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) :
    Antitone fun i : Fin (sortGroupByMargin r D_tr U).length ↦
      tieAdjustedCorrectMargin r D_tr (sortGroupByMargin r D_tr U)[i] := by
  classical
  have hpw : (sortGroupByMargin r D_tr U).Pairwise fun p q ↦
      tieAdjustedCorrectMargin r D_tr q ≤ tieAdjustedCorrectMargin r D_tr p := by
    have hms := List.pairwise_mergeSort
      (le := fun p q ↦
        decide (tieAdjustedCorrectMargin r D_tr q ≤ tieAdjustedCorrectMargin r D_tr p))
      (fun a b c hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b ↦ by
        rcases le_total (tieAdjustedCorrectMargin r D_tr b) (tieAdjustedCorrectMargin r D_tr a)
          with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
      U
    exact hms.imp fun h ↦ of_decide_eq_true h
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt

private lemma injective_of_nodup_map {α β : Type*} (f : α → β) {L : List α}
    (h : (L.map f).Nodup) : Function.Injective fun i : Fin L.length ↦ f L[i] := by
  intro i j heq
  rw [List.nodup_iff_injective_getElem] at h
  have hi : i.val < (L.map f).length := by simpa only [List.length_map] using i.isLt
  have hj : j.val < (L.map f).length := by simpa only [List.length_map] using j.isLt
  have h1 : (L.map f)[i.val]'hi = (L.map f)[j.val]'hj := by
    rw [List.getElem_map, List.getElem_map]
    exact heq
  have h2 : (⟨i.val, hi⟩ : Fin (L.map f).length) = ⟨j.val, hj⟩ := h h1
  exact Fin.ext (congrArg (Fin.val (n := (L.map f).length)) h2)

/-- Ordering-free **Theorem 3**: for any group `U` whose testing examples have pairwise distinct
rNN predicted labels (`(U.map fun p ↦ rnnPredict r D_tr p.1).Nodup`), sorting `U` by
`tieAdjustedCorrectMargin` gives a valid lower bound on `CA(e)` for `U`. -/
theorem rnn_joint_group_certification_sorted {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (U : List (X × L)) (e : ℕ)
    (hdistinct : (U.map fun p ↦ rnnPredict r D_tr p.1).Nodup) :
    jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr U) e ≤
      certifiedAccuracy (rnnPredict r) D_tr (U : Multiset (X × L)) e := by
  have hperm := sortGroupByMargin_perm r D_tr U
  have hcoe : (sortGroupByMargin r D_tr U : Multiset (X × L)) = (U : Multiset (X × L)) :=
    Quot.sound hperm
  rw [← hcoe]
  exact rnn_joint_group_certification r D_tr (sortGroupByMargin r D_tr U) e
    (injective_of_nodup_map _ ((hperm.map _).nodup_iff.mpr hdistinct))
    (sortGroupByMargin_antitone r D_tr U)

/-! ### Theorem 4: Dataset Joint Certification -/

/-- **Theorem 4 (abstract aggregation)** (`\label{joint_dataset_aggregate_opt}`, Appendix C of
`arXiv:2012.03765`): if `D_te` is partitioned into `lam` disjoint groups `U 0, ..., U (lam - 1)`
and `μ j` lower-bounds `CA(e)` on group `U j`, then the size-weighted average of `μ j` lower-bounds
`CA(e)` on `D_te`. -/
theorem joint_certification_aggregate {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ)
    {lam : ℕ} (U : Fin lam → List (X × L))
    (hpart : (∑ j : Fin lam, (U j : Multiset (X × L))) = D_te)
    (μ : Fin lam → ℝ)
    (hμ : ∀ j : Fin lam, μ j ≤ certifiedAccuracy M D_tr (U j : Multiset (X × L)) e) :
    (∑ j : Fin lam, μ j * ((U j).length : ℝ)) / (∑ j : Fin lam, ((U j).length : ℝ)) ≤
      certifiedAccuracy M D_tr D_te e := by
  rw [le_certifiedAccuracy_iff]
  intro D_tr' hS
  have hcard : (∑ j : Fin lam, ((U j).length : ℝ)) = (D_te.card : ℝ) := by
    rw [← hpart, Multiset.card_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Multiset.coe_card]
  rw [hcard]
  refine div_le_accuracy M D_tr' D_te ?_
  rw [← hpart, correctCount_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h0 : (U j).length = 0
  · simp only [h0, Nat.cast_zero, mul_zero, Nat.cast_nonneg]
  · have hpos : 0 < (U j : Multiset (X × L)).card := by
      simpa only [Multiset.coe_card] using Nat.pos_of_ne_zero h0
    have hacc : μ j ≤ accuracy M D_tr' (U j : Multiset (X × L)) :=
      le_trans (hμ j) (certifiedAccuracy_le_accuracy M D_tr (U j : Multiset (X × L)) hS)
    have hmul := mul_le_mul_of_nonneg_right hacc (Nat.cast_nonneg (U j : Multiset (X × L)).card)
    rw [accuracy_mul_card M D_tr' (U j : Multiset (X × L)) hpos] at hmul
    simpa only [Multiset.coe_card] using hmul

/-- **Theorem 4 (Joint Certification for rNN — general partition)**
(`\label{joint_dataset_aggregate_opt}`, Equation (6) of `arXiv:2012.03765`): given any partition
of `D_te` into `lam` disjoint groups each having pairwise distinct rNN predicted labels, the
weighted average of the Theorem 3 group bounds lower-bounds `CA(e)` on `D_te`. -/
theorem rnn_joint_certification {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr D_te : Multiset (X × L)) (e : ℕ)
    {lam : ℕ} (U : Fin lam → List (X × L))
    (hpart : (∑ j : Fin lam, (U j : Multiset (X × L))) = D_te)
    (hdistinct : ∀ j : Fin lam, ((U j).map fun p ↦ rnnPredict r D_tr p.1).Nodup) :
    (∑ j : Fin lam,
      jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr (U j)) e * ((U j).length : ℝ)) /
      (∑ j : Fin lam, ((U j).length : ℝ)) ≤
      certifiedAccuracy (rnnPredict r) D_tr D_te e :=
  joint_certification_aggregate (rnnPredict r) D_tr D_te e U hpart
    (fun j ↦ jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr (U j)) e)
    (fun j ↦ rnn_joint_group_certification_sorted r D_tr (U j) e (hdistinct j))

/-- **Theorem 4 (Joint Certification for rNN — pre-ordered groups)**
(`\label{joint_dataset_aggregate_opt}` of `arXiv:2012.03765`): version in which each group `U j`
is already ordered in non-increasing tie-adjusted margin, invoking Theorem 3 directly without
re-sorting. -/
theorem rnn_joint_certification_ordered {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr D_te : Multiset (X × L)) (e : ℕ)
    {lam : ℕ} (U : Fin lam → List (X × L))
    (hpart : (∑ j : Fin lam, (U j : Multiset (X × L))) = D_te)
    (hdistinct : ∀ j : Fin lam,
      Function.Injective fun i : Fin (U j).length ↦ rnnPredict r D_tr (U j)[i].1)
    (horder : ∀ j : Fin lam,
      Antitone fun i : Fin (U j).length ↦ tieAdjustedCorrectMargin r D_tr (U j)[i]) :
    (∑ j : Fin lam, jointGroupLowerBound r D_tr (U j) e * ((U j).length : ℝ)) /
      (∑ j : Fin lam, ((U j).length : ℝ)) ≤
      certifiedAccuracy (rnnPredict r) D_tr D_te e :=
  joint_certification_aggregate (rnnPredict r) D_tr D_te e U hpart
    (fun j ↦ jointGroupLowerBound r D_tr (U j) e)
    (fun j ↦ rnn_joint_group_certification r D_tr (U j) e (hdistinct j) (horder j))

/-! ### ISLAND Grouping Strategy (Section 3.2) -/

private noncomputable def pickMaxForLabel {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (l : L) :
    List (X × L) → Option ((X × L) × List (X × L))
  | [] => none
  | p :: ps =>
    if rnnPredict r D_tr p.1 = l then
      match pickMaxForLabel r D_tr e l ps with
      | none => some (p, ps)
      | some (q, rest) =>
        if jointMisclassCost r D_tr e q ≤ jointMisclassCost r D_tr e p then
          some (p, ps)
        else
          some (q, p :: rest)
    else
      match pickMaxForLabel r D_tr e l ps with
      | none => none
      | some (q, rest) => some (q, p :: rest)

private lemma pickMaxForLabel_none_iff {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (l : L) (rem : List (X × L)) :
    pickMaxForLabel r D_tr e l rem = none ↔ ∀ p ∈ rem, rnnPredict r D_tr p.1 ≠ l := by
  induction rem with
  | nil => simp only [pickMaxForLabel, List.not_mem_nil, false_implies, implies_true]
  | cons p ps ih =>
    simp only [pickMaxForLabel, List.mem_cons, forall_eq_or_imp]
    by_cases hp : rnnPredict r D_tr p.1 = l
    · simp only [hp, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
      cases pickMaxForLabel r D_tr e l ps with
      | none => exact Option.some_ne_none _
      | some qr =>
        dsimp only
        split_ifs <;> simp only [not_false_eq_true]
    · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      cases hps : pickMaxForLabel r D_tr e l ps with
      | none =>
        dsimp only
        simp only [true_iff]
        exact ih.mp hps
      | some qr =>
        dsimp only
        simp only [Option.some_ne_none, false_iff]
        intro hall
        have hnone := ih.mpr hall
        rw [hnone] at hps
        simp only [reduceCtorEq] at hps

private lemma pickMaxForLabel_some_spec {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (l : L) :
    ∀ {rem : List (X × L)} {q : X × L} {rest : List (X × L)},
      pickMaxForLabel r D_tr e l rem = some (q, rest) →
        rnnPredict r D_tr q.1 = l ∧ (q :: rest).Perm rem := by
  intro rem
  induction rem with
  | nil =>
    intro q rest h
    simp only [pickMaxForLabel, reduceCtorEq] at h
  | cons p ps ih =>
    intro q rest h
    simp only [pickMaxForLabel] at h
    by_cases hp : rnnPredict r D_tr p.1 = l
    · simp only [hp, ↓reduceIte] at h
      cases hps : pickMaxForLabel r D_tr e l ps with
      | none =>
        rw [hps] at h
        dsimp only at h
        injection h with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        exact ⟨hp, List.Perm.refl _⟩
      | some qr =>
        rw [hps] at h
        dsimp only at h
        obtain ⟨hq', hperm'⟩ := ih hps
        split_ifs at h
        · injection h with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          exact ⟨hp, List.Perm.refl _⟩
        · injection h with hpair
          injection hpair with h1 h2
          subst h1; subst h2
          exact ⟨hq', (List.Perm.swap p qr.1 qr.2).trans (List.Perm.cons p hperm')⟩
    · simp only [hp, ↓reduceIte] at h
      cases hps : pickMaxForLabel r D_tr e l ps with
      | none =>
        rw [hps] at h
        dsimp only at h
        simp only [reduceCtorEq] at h
      | some qr =>
        rw [hps] at h
        dsimp only at h
        obtain ⟨hq', hperm'⟩ := ih hps
        injection h with hpair
        injection hpair with h1 h2
        subst h1; subst h2
        exact ⟨hq', (List.Perm.swap p qr.1 qr.2).trans (List.Perm.cons p hperm')⟩

private noncomputable def extractIslandGroup {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) :
    List L → List (X × L) → List (X × L) × List (X × L)
  | [], rem => ([], rem)
  | l :: ls, rem =>
    match pickMaxForLabel r D_tr e l rem with
    | none => extractIslandGroup r D_tr e ls rem
    | some (p, rest) =>
      let res := extractIslandGroup r D_tr e ls rest
      (p :: res.1, res.2)

private lemma extractIslandGroup_spec {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) :
    ∀ (labels : List L) (rem : List (X × L)),
      let res := extractIslandGroup r D_tr e labels rem
      (res.1 ++ res.2).Perm rem ∧
        (∀ p ∈ res.1, rnnPredict r D_tr p.1 ∈ labels) ∧
        (labels.Nodup → (res.1.map fun p ↦ rnnPredict r D_tr p.1).Nodup) ∧
        ((∃ p ∈ rem, rnnPredict r D_tr p.1 ∈ labels) → res.1 ≠ []) := by
  intro labels
  induction labels with
  | nil =>
    intro rem
    refine ⟨List.Perm.refl _, fun _ hp ↦ absurd hp (List.not_mem_nil), fun _ ↦ List.nodup_nil, ?_⟩
    rintro ⟨_, _, hp⟩
    exact absurd hp List.not_mem_nil
  | cons l ls ih =>
    intro rem
    dsimp only [extractIslandGroup]
    cases hpick : pickMaxForLabel r D_tr e l rem with
    | none =>
      obtain ⟨hperm, hmem, hnodup, hne⟩ := ih rem
      refine ⟨hperm, fun p hp ↦ List.mem_cons_of_mem l (hmem p hp),
        fun hnd ↦ hnodup (List.nodup_cons.mp hnd).2, ?_⟩
      rintro ⟨p, hprem, hpl⟩
      rcases List.mem_cons.mp hpl with heq | hls
      · exact absurd heq ((pickMaxForLabel_none_iff r D_tr e l rem).mp hpick p hprem)
      · exact hne ⟨p, hprem, hls⟩
    | some pr =>
      obtain ⟨hpl, hperm_pr⟩ := pickMaxForLabel_some_spec r D_tr e l hpick
      obtain ⟨hperm_rec, hmem_rec, hnodup_rec, _⟩ := ih pr.2
      refine ⟨?_, ?_, ?_, fun _ ↦ List.cons_ne_nil _ _⟩
      · exact (List.Perm.cons pr.1 hperm_rec).trans hperm_pr
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hrec
        · exact List.mem_cons.mpr (Or.inl hpl)
        · exact List.mem_cons.mpr (Or.inr (hmem_rec p hrec))
      · intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnodup_rec hnd.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨q, hqrec, hqeq⟩ := hmem
        have hqls := hmem_rec q hqrec
        rw [hqeq, hpl] at hqls
        exact hnd.1 hqls

private noncomputable def islandGroupRec {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) : List (X × L) → List (List (X × L))
  | [] => []
  | p :: ps =>
    let labels := (Finset.univ : Finset L).sort (· ≤ ·)
    let res := extractIslandGroup r D_tr e labels (p :: ps)
    res.1 :: islandGroupRec r D_tr e res.2
termination_by rem => rem.length
decreasing_by
  have hspec := extractIslandGroup_spec r D_tr e labels (p :: ps)
  have hperm : (res.1 ++ res.2).Perm (p :: ps) := hspec.1
  have hne : res.1 ≠ [] := hspec.2.2.2
    ⟨p, List.mem_cons.mpr (Or.inl rfl), by simp only [labels, Finset.mem_sort, Finset.mem_univ]⟩
  have hlen : res.1.length + res.2.length = (p :: ps).length := by
    simpa only [List.length_append] using hperm.length_eq
  have hpos : 0 < res.1.length := List.length_pos_of_ne_nil hne
  change res.2.length < (p :: ps).length
  omega

private lemma islandGroupRec_spec {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (e : ℕ) (rem : List (X × L)) :
    (islandGroupRec r D_tr e rem).flatten.Perm rem ∧
      ∀ g ∈ islandGroupRec r D_tr e rem,
        (g.map fun p ↦ rnnPredict r D_tr p.1).Nodup := by
  induction hn : rem.length using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    cases rem with
    | nil =>
      simp only [islandGroupRec, List.flatten_nil, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact List.Perm.refl _
    | cons p ps =>
      unfold islandGroupRec
      set labels := (Finset.univ : Finset L).sort (· ≤ ·)
      set res := extractIslandGroup r D_tr e labels (p :: ps)
      have hspec := extractIslandGroup_spec r D_tr e labels (p :: ps)
      have hne : res.1 ≠ [] := hspec.2.2.2
        ⟨p, List.mem_cons.mpr (Or.inl rfl), by simp only [labels, Finset.mem_sort, Finset.mem_univ]⟩
      have hlen : res.1.length + res.2.length = (p :: ps).length := by
        simpa only [List.length_append] using hspec.1.length_eq
      have hlt : res.2.length < k := by
        have hpos : 0 < res.1.length := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨hperm_tail, hnd_tail⟩ := ih res.2.length hlt res.2 rfl
      refine ⟨?_, ?_⟩
      · rw [List.flatten_cons]
        exact (List.Perm.append_left res.1 hperm_tail).trans hspec.1
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hgtail
        · exact hspec.2.2.1 ((Finset.univ : Finset L).sort_nodup (· ≤ ·))
        · exact hnd_tail g hgtail

private lemma filter_trichotomy_perm {α : Type*} (f : α → ℤ) (e : ℕ)
    (hnn : ∀ a, (0 : ℤ) ≤ f a) (L : List α) :
    (L.filter (fun p ↦ decide (f p = 0)) ++
      L.filter (fun p ↦ decide ((e : ℤ) < f p)) ++
      L.filter (fun p ↦ decide (0 < f p ∧ f p ≤ (e : ℤ)))).Perm L := by
  induction L with
  | nil => simp only [List.filter_nil, List.append_nil]; exact List.Perm.refl _
  | cons p ps ih =>
    simp only [List.filter_cons]
    have hp := hnn p
    by_cases h0 : f p = 0
    · simp only [h0, decide_true, ↓reduceIte, not_lt.mpr (Int.natCast_nonneg e), lt_irrefl,
        false_and, decide_false, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons p ih
    · by_cases h1 : (e : ℤ) < f p
      · have h2 : ¬ (0 < f p ∧ f p ≤ (e : ℤ)) := by omega
        simp only [h0, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.append_assoc, List.cons_append]
        refine List.perm_middle.trans ?_
        rw [← List.append_assoc]
        exact List.Perm.cons p ih
      · have h2 : 0 < f p ∧ f p ≤ (e : ℤ) := by omega
        simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (List.Perm.cons p ih)

/-- The ISLAND grouping algorithm (Isolation and Division, Section 3.2 of `arXiv:2012.03765`):
isolates `D_te⁰` (`jointMisclassCost = 0`) and `D_te¹` (`e < jointMisclassCost`, individually
certified) into singleton groups, and greedily partitions the remaining examples `D_te²` into
label-distinct groups choosing the maximum-cost remaining example per label. -/
noncomputable def islandGroups {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (D_te : List (X × L)) (e : ℕ) : List (List (X × L)) := by
  classical
  let D0 := D_te.filter fun p ↦ decide (jointMisclassCost r D_tr e p = 0)
  let D1 := D_te.filter fun p ↦ decide ((e : ℤ) < jointMisclassCost r D_tr e p)
  let D2 := D_te.filter fun p ↦
    decide (0 < jointMisclassCost r D_tr e p ∧ jointMisclassCost r D_tr e p ≤ (e : ℤ))
  exact D0.map (fun p ↦ [p]) ++ D1.map (fun p ↦ [p]) ++ islandGroupRec r D_tr e D2

/-- ISLAND produces a valid partition of `D_te` into disjoint groups each having pairwise distinct
rNN predicted labels. -/
theorem islandGroups_valid {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (D_te : List (X × L)) (e : ℕ) :
    (islandGroups r D_tr D_te e).flatten.Perm D_te ∧
      ∀ g ∈ islandGroups r D_tr D_te e,
        (g.map fun p ↦ rnnPredict r D_tr p.1).Nodup := by
  classical
  unfold islandGroups
  set D0 := D_te.filter fun p ↦ decide (jointMisclassCost r D_tr e p = 0)
  set D1 := D_te.filter fun p ↦ decide ((e : ℤ) < jointMisclassCost r D_tr e p)
  set D2 := D_te.filter fun p ↦
    decide (0 < jointMisclassCost r D_tr e p ∧ jointMisclassCost r D_tr e p ≤ (e : ℤ))
  have hpart : (D0 ++ D1 ++ D2).Perm D_te :=
    filter_trichotomy_perm (jointMisclassCost r D_tr e) e
      (jointMisclassCost_nonneg r D_tr e) D_te
  obtain ⟨hperm2, hnd2⟩ := islandGroupRec_spec r D_tr e D2
  refine ⟨?_, ?_⟩
  · have hflat_sing : ∀ L : List (X × L), (L.map fun p ↦ [p]).flatten = L := by
      intro L
      induction L with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
    rw [List.flatten_append, List.flatten_append, hflat_sing D0, hflat_sing D1]
    exact (List.Perm.append_left (D0 ++ D1) hperm2).trans hpart
  · intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | hg2
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self]
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self]
    · exact hnd2 g hg2

/-- Joint certification lower bound achieved by the ISLAND grouping strategy. -/
noncomputable def islandCertBound {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (D_te : List (X × L)) (e : ℕ) : ℝ :=
  let G := islandGroups r D_tr D_te e
  (∑ j : Fin G.length,
    jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr G[j]) e * ((G[j]).length : ℝ)) /
    (∑ j : Fin G.length, ((G[j]).length : ℝ))

private lemma sum_coe_list_eq_flatten {α : Type*} (G : List (List α)) :
    (∑ j : Fin G.length, (G[j] : Multiset α)) = (G.flatten : Multiset α) := by
  induction G with
  | nil => simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, List.flatten_nil,
      Multiset.coe_nil]
  | cons g gs ih =>
    rw [List.flatten_cons, ← Multiset.coe_add, ← ih]
    exact Fin.sum_univ_succ (fun j : Fin (gs.length + 1) ↦ ((g :: gs)[j] : Multiset α))

/-- Soundness of ISLAND joint certification: `islandCertBound` is a valid lower bound on `CA(e)`
for rNN (via Theorem 4). -/
theorem island_certification_sound {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (D_te : List (X × L)) (e : ℕ) :
    islandCertBound r D_tr D_te e ≤
      certifiedAccuracy (rnnPredict r) D_tr (D_te : Multiset (X × L)) e := by
  set G := islandGroups r D_tr D_te e
  obtain ⟨hflat, hnd⟩ := islandGroups_valid r D_tr D_te e
  have hpart : (∑ j : Fin G.length, (G[j] : Multiset (X × L))) = (D_te : Multiset (X × L)) := by
    rw [sum_coe_list_eq_flatten]
    exact Quot.sound hflat
  exact rnn_joint_certification r D_tr (D_te : Multiset (X × L)) e (fun j : Fin G.length ↦ G[j])
    hpart (fun j ↦ hnd G[j] (List.getElem_mem j.isLt))

/-- ISLAND joint certification always achieves a certified accuracy lower bound at least as large
as Theorem 2 individual certification on rNN. -/
theorem individual_le_island_bound {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nontrivial L]
    (r : ℝ) (D_tr : Multiset (X × L)) (D_te : List (X × L)) (e : ℕ) :
    individualCertBound (rnnNeighbors r) D_tr (D_te : Multiset (X × L)) e ≤
      islandCertBound r D_tr D_te e := by
  classical
  set G := islandGroups r D_tr D_te e
  obtain ⟨hflat, _⟩ := islandGroups_valid r D_tr D_te e
  have hdenom :
      (∑ j : Fin G.length, ((G[j]).length : ℝ)) = ((D_te : Multiset (X × L)).card : ℝ) := by
    have hsum : (∑ j : Fin G.length, (G[j] : Multiset (X × L))) = (D_te : Multiset (X × L)) :=
      (sum_coe_list_eq_flatten G).trans (Quot.sound hflat)
    rw [← hsum, Multiset.card_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Multiset.coe_card]
  rw [individualCertBound_eq_div, islandCertBound]
  change (individualCertCount (rnnNeighbors r) D_tr (D_te : Multiset (X × L)) e : ℝ) /
      ((D_te : Multiset (X × L)).card : ℝ) ≤
    (∑ j : Fin G.length,
      jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr G[j]) e * ((G[j]).length : ℝ)) /
      (∑ j : Fin G.length, ((G[j]).length : ℝ))
  rw [hdenom]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- Rewrite the numerator as a sum over `G` as a list.
  have hnum_eq :
      (∑ j : Fin G.length,
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr G[j]) e * ((G[j]).length : ℝ)) =
      (G.map fun g ↦
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ)).sum := by
    have h1 := List.sum_ofFn (f := fun j : Fin G.length ↦
      jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr G[j]) e * ((G[j]).length : ℝ))
    have hofFn : List.ofFn (fun j : Fin G.length ↦
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr G[j]) e * ((G[j]).length : ℝ)) =
      G.map fun g ↦
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ) := by
      refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      rfl
    rw [← hofFn, h1]
  rw [hnum_eq]
  set D0 := D_te.filter fun p ↦ decide (jointMisclassCost r D_tr e p = 0)
  set D1 := D_te.filter fun p ↦ decide ((e : ℤ) < jointMisclassCost r D_tr e p)
  set D2 := D_te.filter fun p ↦
    decide (0 < jointMisclassCost r D_tr e p ∧ jointMisclassCost r D_tr e p ≤ (e : ℤ))
  have hG_eq : G = D0.map (fun p ↦ [p]) ++ D1.map (fun p ↦ [p]) ++ islandGroupRec r D_tr e D2 := by
    rfl
  have hterm_nonneg : ∀ g : List (X × L),
      (0 : ℝ) ≤ jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ) :=
    fun g ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hD1_sum :
      ((D1.map fun p ↦ [p]).map fun g ↦
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ)).sum =
      (D1.length : ℝ) := by
    have hD1_mem : ∀ p ∈ D1, (e : ℤ) < jointMisclassCost r D_tr e p := by
      intro p hp
      have h := (List.mem_filter.mp hp).2
      exact of_decide_eq_true h
    have hmap : ((D1.map fun p ↦ [p]).map fun g ↦
        jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ)) =
        D1.map (fun _ ↦ (1 : ℝ)) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      have hsort : sortGroupByMargin r D_tr [p] = [p] :=
        List.perm_singleton.mp (sortGroupByMargin_perm r D_tr [p])
      simp only [Function.comp_apply, hsort, jointGroupLowerBound,
        jointOptIndex_singleton_of_lt r D_tr e p (hD1_mem p hp), List.length_singleton]
      norm_num
    have hsum_ones : ∀ L : List (X × L), (L.map (fun _ ↦ (1 : ℝ))).sum = (L.length : ℝ) := by
      intro L
      induction L with
      | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]
      | cons _ ts ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        linarith
    rw [hmap, hsum_ones]
  have hind_eq : individualCertCount (rnnNeighbors r) D_tr (D_te : Multiset (X × L)) e =
      D1.length := by
    rw [individualCertCount_eq_card_filter, Multiset.filter_coe, Multiset.coe_card]
    congr 1
    refine List.filter_congr fun p _ ↦ ?_
    simp only [decide_eq_decide]
    exact (lt_jointMisclassCost_iff r D_tr e p).symm
  rw [hind_eq, hG_eq, List.map_append, List.map_append, List.sum_append, List.sum_append, hD1_sum]
  have hnn0 : (0 : ℝ) ≤ ((D0.map fun p ↦ [p]).map fun g ↦
      jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      exact hterm_nonneg g
  have hnn2 : (0 : ℝ) ≤ ((islandGroupRec r D_tr e D2).map fun g ↦
      jointGroupLowerBound r D_tr (sortGroupByMargin r D_tr g) e * (g.length : ℝ)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      exact hterm_nonneg g
  linarith

end Papers.arxiv_2012_03765
