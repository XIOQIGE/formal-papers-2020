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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Certified Robustness of Nearest Neighbors

This module formalizes the foundational objects from Section 2 and Section 3.1 of
Jinyuan Jia, Yupei Liu, Xiaoyu Cao, and Neil Zhenqiang Gong,
*"Certified Robustness of Nearest Neighbors against Data Poisoning and Backdoor Attacks"*
(`arXiv:2012.03765`):

- Multiset datasets and the data poisoning size $S(D_{tr}, D_{tr}^*)$ together with its
  characterization as the minimum number of single-example add, remove, or modify edits.
- Deterministic label tie-breaking via lexicographic maximization over `(voteCount, label)`
  for both the predicted label $a$ (`majorityVote`) and the runner-up label $b$
  (`runnerUpLabel`).
- Radius nearest neighbors (`rnnNeighbors`, `rnnPredict`) and $k$-nearest neighbors with
  deterministic collision-free ranking (`knnNeighbors`, `knnPredict`).
- Individual certified radius (`certifiedRadius`) and certified accuracy $CA(e)$
  (`accuracy`, `certifiedAccuracy`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03765

/-! ### Poisoning Size and Single-Example Edit Distance -/

/-- The poisoning size `S(D, D') = max(|D'|, |D|) - |D' ∩ D|` between two multiset training
datasets (Section 2 of `arXiv:2012.03765`). -/
noncomputable def poisoningSize {α : Type*} (D D' : Multiset α) : ℕ := by
  classical
  exact max D'.card D.card - (D' ∩ D).card

/-- A single-example poisoning operation: adding, removing, or modifying one training example. -/
inductive IsSingleEdit {α : Type*} : Multiset α → Multiset α → Prop
  /-- Add one training example `z` to `D`. -/
  | add (D : Multiset α) (z : α) : IsSingleEdit D (z ::ₘ D)
  /-- Remove one training example `z` from `z ::ₘ D`. -/
  | remove (D : Multiset α) (z : α) : IsSingleEdit (z ::ₘ D) D
  /-- Modify one training example `z` in `z ::ₘ D` into `z'`. -/
  | modify (D : Multiset α) (z z' : α) : IsSingleEdit (z ::ₘ D) (z' ::ₘ D)

/-- `ReachableInEdits n D D'` holds when `D'` can be obtained from `D` by a sequence of exactly
`n` single-example add, remove, or modify operations. -/
inductive ReachableInEdits {α : Type*} : ℕ → Multiset α → Multiset α → Prop
  /-- Zero edits leave the dataset unchanged. -/
  | zero (D : Multiset α) : ReachableInEdits 0 D D
  /-- One single-example edit followed by `n` edits. -/
  | step {n : ℕ} {D₁ D₂ D₃ : Multiset α} :
      IsSingleEdit D₁ D₂ → ReachableInEdits n D₂ D₃ → ReachableInEdits (n + 1) D₁ D₃

/-- Explicit formula for `poisoningSize` when `DecidableEq α` is available. -/
theorem poisoningSize_eq_max_card_sub_inter {α : Type*} [DecidableEq α] (D D' : Multiset α) :
    poisoningSize D D' = max D'.card D.card - (D' ∩ D).card := by
  unfold poisoningSize
  congr 2
  exact congrArg (fun inst ↦ @Multiset.inter α inst D' D) (Subsingleton.elim _ _)

/-- `poisoningSize` equals the maximum of the two directional multiset difference sizes
`|(D - D')|` and `|(D' - D)|`. -/
theorem poisoningSize_eq_max_sub {α : Type*} [DecidableEq α] (D D' : Multiset α) :
    poisoningSize D D' = max (D - D').card (D' - D).card := by
  rw [poisoningSize_eq_max_card_sub_inter]
  have h1 : (D' ∩ D).card ≤ D.card := Multiset.card_le_card Multiset.inter_le_right
  have h2 : (D' ∩ D).card ≤ D'.card := Multiset.card_le_card Multiset.inter_le_left
  have hsub1 : (D - D').card + (D' ∩ D).card = D.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  have hsub2 : (D' - D).card + (D' ∩ D).card = D'.card := by
    rw [← Multiset.card_add]
    congr 1
    ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega
  omega

/-- The poisoning size of a dataset with itself is `0`. -/
@[simp]
theorem poisoningSize_self {α : Type*} (D : Multiset α) : poisoningSize D D = 0 := by
  classical
  rw [poisoningSize_eq_max_sub]
  have h : D - D = 0 := by
    ext x
    simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
  simp only [h, Multiset.card_zero, max_self]

/-- The poisoning size is symmetric in its two dataset arguments. -/
theorem poisoningSize_comm {α : Type*} (D D' : Multiset α) :
    poisoningSize D D' = poisoningSize D' D := by
  classical
  rw [poisoningSize_eq_max_sub, poisoningSize_eq_max_sub, max_comm]

/-- The poisoning size vanishes if and only if the two multiset datasets are equal. -/
@[simp]
theorem poisoningSize_eq_zero {α : Type*} {D D' : Multiset α} :
    poisoningSize D D' = 0 ↔ D = D' := by
  classical
  rw [poisoningSize_eq_max_sub]
  constructor
  · intro h
    have h1 : (D - D').card = 0 := by omega
    have h2 : (D' - D).card = 0 := by omega
    have hs1 : D - D' = 0 := Multiset.card_eq_zero.mp h1
    have hs2 : D' - D = 0 := Multiset.card_eq_zero.mp h2
    ext x
    have hc1 := congrArg (Multiset.count x) hs1
    have hc2 := congrArg (Multiset.count x) hs2
    simp only [Multiset.count_sub, Multiset.count_zero] at hc1 hc2
    omega
  · rintro rfl
    have h : D - D = 0 := by
      ext x
      simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
    simp only [h, Multiset.card_zero, max_self]

/-- The number of removed examples `|(D - D')|` is at most `poisoningSize D D'`. -/
theorem card_sub_le_poisoningSize {α : Type*} [DecidableEq α] (D D' : Multiset α) :
    (D - D').card ≤ poisoningSize D D' := by
  rw [poisoningSize_eq_max_sub]
  exact le_max_left _ _

/-- The number of added examples `|(D' - D)|` is at most `poisoningSize D D'`. -/
theorem card_sub_right_le_poisoningSize {α : Type*} [DecidableEq α] (D D' : Multiset α) :
    (D' - D).card ≤ poisoningSize D D' := by
  rw [poisoningSize_eq_max_sub]
  exact le_max_right _ _

/-- The poisoning size satisfies the triangle inequality on multisets. -/
theorem poisoningSize_triangle {α : Type*} (D₁ D₂ D₃ : Multiset α) :
    poisoningSize D₁ D₃ ≤ poisoningSize D₁ D₂ + poisoningSize D₂ D₃ := by
  classical
  rw [poisoningSize_eq_max_sub, poisoningSize_eq_max_sub, poisoningSize_eq_max_sub]
  have hle1 : D₁ - D₃ ≤ (D₁ - D₂) + (D₂ - D₃) := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [Multiset.count_sub, Multiset.count_add]
    omega
  have hle2 : D₃ - D₁ ≤ (D₃ - D₂) + (D₂ - D₁) := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [Multiset.count_sub, Multiset.count_add]
    omega
  have hc1 : (D₁ - D₃).card ≤ (D₁ - D₂).card + (D₂ - D₃).card := by
    simpa only [Multiset.card_add] using Multiset.card_le_card hle1
  have hc2 : (D₃ - D₁).card ≤ (D₃ - D₂).card + (D₂ - D₁).card := by
    simpa only [Multiset.card_add] using Multiset.card_le_card hle2
  omega

/-- Every single-example add, remove, or modify operation has poisoning size at most `1`. -/
theorem poisoningSize_le_one_of_isSingleEdit {α : Type*} {D D' : Multiset α}
    (h : IsSingleEdit D D') : poisoningSize D D' ≤ 1 := by
  classical
  rw [poisoningSize_eq_max_sub]
  cases h with
  | add _ z =>
    have h1 : D - (z ::ₘ D) = 0 := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_zero]
      split_ifs <;> omega
    have h2 : (z ::ₘ D) - D = {z} := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    simp only [h1, h2, Multiset.card_zero, Multiset.card_singleton]
    omega
  | remove _ z =>
    have h1 : (z ::ₘ D') - D' = {z} := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    have h2 : D' - (z ::ₘ D') = 0 := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_zero]
      split_ifs <;> omega
    simp only [h1, h2, Multiset.card_zero, Multiset.card_singleton]
    omega
  | modify D₀ z z' =>
    have h1 : (z ::ₘ D₀) - (z' ::ₘ D₀) ≤ {z} := by
      rw [Multiset.le_iff_count]
      intro x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    have h2 : (z' ::ₘ D₀) - (z ::ₘ D₀) ≤ {z'} := by
      rw [Multiset.le_iff_count]
      intro x
      simp only [Multiset.count_sub, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    have hc1 : ((z ::ₘ D₀) - (z' ::ₘ D₀)).card ≤ 1 := by
      simpa only [Multiset.card_singleton] using Multiset.card_le_card h1
    have hc2 : ((z' ::ₘ D₀) - (z ::ₘ D₀)).card ≤ 1 := by
      simpa only [Multiset.card_singleton] using Multiset.card_le_card h2
    omega

/-- Any sequence of `n` single-example edits has poisoning size at most `n`. -/
theorem poisoningSize_le_of_reachableInEdits {α : Type*} {n : ℕ} {D D' : Multiset α}
    (h : ReachableInEdits n D D') : poisoningSize D D' ≤ n := by
  induction h with
  | zero D₀ => simp only [poisoningSize_self, le_refl]
  | @step m D₁ D₂ D₃ hstep _ ih =>
    have h1 := poisoningSize_le_one_of_isSingleEdit hstep
    have htri := poisoningSize_triangle D₁ D₂ D₃
    omega

private lemma count_erase_eq {α : Type*} [DecidableEq α] (s : Multiset α) (z x : α) :
    (s.erase z).count x = if x = z then s.count x - 1 else s.count x := by
  split_ifs with hx
  · subst hx
    exact Multiset.count_erase_self x s
  · exact Multiset.count_erase_of_ne hx s

private lemma exists_singleEdit_step {α : Type*} {D D' : Multiset α} {n : ℕ}
    (h : poisoningSize D D' = n + 1) :
    ∃ D₁ : Multiset α, IsSingleEdit D D₁ ∧ poisoningSize D₁ D' = n := by
  classical
  rw [poisoningSize_eq_max_sub] at h
  by_cases h1 : (D - D').card = 0
  · have h2 : (D' - D).card = n + 1 := by omega
    have hne : D' - D ≠ 0 := fun hz ↦ by simp [hz] at h2
    obtain ⟨z', hz'⟩ := Multiset.exists_mem_of_ne_zero hne
    have hcnt : D.count z' < D'.count z' := by
      have hc := Multiset.count_pos.mpr hz'
      rw [Multiset.count_sub] at hc
      omega
    refine ⟨z' ::ₘ D, IsSingleEdit.add D z', ?_⟩
    rw [poisoningSize_eq_max_sub]
    have hsub1 : (z' ::ₘ D) - D' = D - D' := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons]
      split_ifs with hx
      · subst hx; omega
      · omega
    have hsub2 : D' - (z' ::ₘ D) = (D' - D).erase z' := by
      ext x
      simp only [Multiset.count_sub, Multiset.count_cons, count_erase_eq]
      split_ifs with hx
      · subst hx; omega
      · omega
    rw [hsub1, hsub2, Multiset.card_erase_of_mem hz', Nat.pred_eq_sub_one]
    omega
  · by_cases h2 : (D' - D).card = 0
    · have h1' : (D - D').card = n + 1 := by omega
      have hne : D - D' ≠ 0 := fun hz ↦ by simp [hz] at h1'
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
      have hcnt : D'.count z < D.count z := by
        have hc := Multiset.count_pos.mpr hz
        rw [Multiset.count_sub] at hc
        omega
      have hzD : z ∈ D := Multiset.count_pos.mp (by omega)
      refine ⟨D.erase z, ?_, ?_⟩
      · simpa only [Multiset.cons_erase hzD] using IsSingleEdit.remove (D.erase z) z
      · rw [poisoningSize_eq_max_sub]
        have hsub1 : D.erase z - D' = (D - D').erase z := by
          ext x
          simp only [Multiset.count_sub, count_erase_eq]
          split_ifs with hx
          · subst hx; omega
          · omega
        have hsub2 : D' - D.erase z = D' - D := by
          ext x
          simp only [Multiset.count_sub, count_erase_eq]
          split_ifs with hx
          · subst hx; omega
          · omega
        rw [hsub1, hsub2, Multiset.card_erase_of_mem hz, Nat.pred_eq_sub_one]
        omega
    · have hne1 : D - D' ≠ 0 := fun hz ↦ h1 (by simp [hz])
      have hne2 : D' - D ≠ 0 := fun hz ↦ h2 (by simp [hz])
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne1
      obtain ⟨z', hz'⟩ := Multiset.exists_mem_of_ne_zero hne2
      have hcnt1 : D'.count z < D.count z := by
        have hc := Multiset.count_pos.mpr hz
        rw [Multiset.count_sub] at hc
        omega
      have hcnt2 : D.count z' < D'.count z' := by
        have hc := Multiset.count_pos.mpr hz'
        rw [Multiset.count_sub] at hc
        omega
      have hzD : z ∈ D := Multiset.count_pos.mp (by omega)
      refine ⟨z' ::ₘ D.erase z, ?_, ?_⟩
      · simpa only [Multiset.cons_erase hzD] using IsSingleEdit.modify (D.erase z) z z'
      · rw [poisoningSize_eq_max_sub]
        have hsub1 : (z' ::ₘ D.erase z) - D' = (D - D').erase z := by
          ext x
          simp only [Multiset.count_sub, Multiset.count_cons, count_erase_eq]
          by_cases hxz : x = z <;> by_cases hxz' : x = z'
          · subst hxz; subst hxz'; omega
          · subst hxz; simp only [hxz', ↓reduceIte]; omega
          · subst hxz'; simp only [hxz, ↓reduceIte]; omega
          · simp only [hxz, hxz', ↓reduceIte]; omega
        have hsub2 : D' - (z' ::ₘ D.erase z) = (D' - D).erase z' := by
          ext x
          simp only [Multiset.count_sub, Multiset.count_cons, count_erase_eq]
          by_cases hxz : x = z <;> by_cases hxz' : x = z'
          · subst hxz; subst hxz'; omega
          · subst hxz; simp only [hxz', ↓reduceIte]; omega
          · subst hxz'; simp only [hxz, ↓reduceIte]; omega
          · simp only [hxz, hxz', ↓reduceIte]; omega
        rw [hsub1, hsub2, Multiset.card_erase_of_mem hz, Multiset.card_erase_of_mem hz',
          Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]
        omega

/-- Every poisoned dataset `D'` is reachable from `D` in exactly `poisoningSize D D'`
single-example edit operations. -/
theorem reachableInEdits_poisoningSize {α : Type*} (D D' : Multiset α) :
    ReachableInEdits (poisoningSize D D') D D' := by
  generalize hn : poisoningSize D D' = n
  induction n generalizing D with
  | zero =>
    have hEq : D = D' := poisoningSize_eq_zero.mp hn
    subst hEq
    exact ReachableInEdits.zero D
  | succ m ih =>
    obtain ⟨D₁, hstep, hsz⟩ := exists_singleEdit_step hn
    exact ReachableInEdits.step hstep (ih D₁ hsz)

/-- `poisoningSize D D'` equals the minimum number of single-example add/remove/modify edits
transforming `D` into `D'` (Section 2 of `arXiv:2012.03765`). -/
theorem poisoningSize_eq_sInf_reachableInEdits {α : Type*} (D D' : Multiset α) :
    poisoningSize D D' = sInf { n : ℕ | ReachableInEdits n D D' } := by
  apply le_antisymm
  · refine le_csInf ⟨poisoningSize D D', reachableInEdits_poisoningSize D D'⟩ ?_
    intro n hn
    exact poisoningSize_le_of_reachableInEdits hn
  · exact Nat.sInf_le (reachableInEdits_poisoningSize D D')

/-! ### Majority Vote and Deterministic Tie-Breaking -/

/-- Number of votes `s_l` for label `l` among a multiset `N` of labeled nearest neighbors. -/
def voteCount {X L : Type*} [DecidableEq L] (N : Multiset (X × L)) (l : L) : ℕ :=
  (N.filter fun p ↦ p.2 = l).card

/-- `voteCount` is additive over multiset addition. -/
@[simp]
theorem voteCount_add {X L : Type*} [DecidableEq L] (N₁ N₂ : Multiset (X × L)) (l : L) :
    voteCount (N₁ + N₂) l = voteCount N₁ l + voteCount N₂ l := by
  simp only [voteCount, Multiset.filter_add, Multiset.card_add]

/-- `voteCount` on the empty neighborhood is `0`. -/
@[simp]
theorem voteCount_zero {X L : Type*} [DecidableEq L] (l : L) :
    voteCount (0 : Multiset (X × L)) l = 0 := by
  simp only [voteCount, Multiset.filter_zero, Multiset.card_zero]

/-- `voteCount` on a cons multiset increments by `1` when the label matches. -/
@[simp]
theorem voteCount_cons {X L : Type*} [DecidableEq L] (p : X × L) (N : Multiset (X × L)) (l : L) :
    voteCount (p ::ₘ N) l = voteCount N l + if p.2 = l then 1 else 0 := by
  simp only [voteCount, Multiset.filter_cons]
  split_ifs
  · simp only [Multiset.singleton_add, Multiset.card_cons]
  · simp only [zero_add, add_zero]

/-- `voteCount` is monotone with respect to multiset inclusion. -/
@[gcongr]
theorem voteCount_le_voteCount {X L : Type*} [DecidableEq L] {N₁ N₂ : Multiset (X × L)}
    (h : N₁ ≤ N₂) (l : L) : voteCount N₁ l ≤ voteCount N₂ l :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

/-- `voteCount N l` never exceeds `N.card`. -/
theorem voteCount_le_card {X L : Type*} [DecidableEq L] (N : Multiset (X × L)) (l : L) :
    voteCount N l ≤ N.card :=
  Multiset.card_le_card (Multiset.filter_le _ N)

/-- If every element of `N` has label `l`, then `voteCount N l = N.card`. -/
theorem voteCount_eq_card_of_forall_eq {X L : Type*} [DecidableEq L] {N : Multiset (X × L)} {l : L}
    (h : ∀ p ∈ N, p.2 = l) : voteCount N l = N.card := by
  rw [voteCount, Multiset.filter_eq_self.mpr h]

/-- If no element of `N` has label `l`, then `voteCount N l = 0`. -/
theorem voteCount_eq_zero_of_forall_ne {X L : Type*} [DecidableEq L] {N : Multiset (X × L)} {l : L}
    (h : ∀ p ∈ N, p.2 ≠ l) : voteCount N l = 0 := by
  rw [voteCount, Multiset.filter_eq_nil.mpr h, Multiset.card_zero]

/-- For any `n ≤ voteCount N l`, there exists a sub-multiset `R ≤ N` of cardinality `n` whose
elements all carry label `l`. -/
theorem exists_submultiset_of_le_voteCount {X L : Type*} [DecidableEq L]
    (N : Multiset (X × L)) (l : L) {n : ℕ} (hn : n ≤ voteCount N l) :
    ∃ R : Multiset (X × L), R ≤ N ∧ R.card = n ∧ ∀ p ∈ R, p.2 = l := by
  have hex : ∀ (M : Multiset (X × L)) (m : ℕ), m ≤ M.card →
      ∃ R : Multiset (X × L), R ≤ M ∧ R.card = m := by
    intro M
    induction M using Multiset.induction with
    | empty =>
      intro m hm
      have h0 : m = 0 := by simpa only [Multiset.card_zero, Nat.le_zero] using hm
      subst h0
      exact ⟨0, le_rfl, rfl⟩
    | cons a s ih =>
      intro m hm
      cases m with
      | zero => exact ⟨0, Multiset.zero_le _, rfl⟩
      | succ k =>
        rw [Multiset.card_cons] at hm
        obtain ⟨R, hRle, hRcard⟩ := ih k (Nat.le_of_succ_le_succ hm)
        exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRle, by rw [Multiset.card_cons, hRcard]⟩
  obtain ⟨R, hRle, hRcard⟩ := hex (N.filter fun p ↦ p.2 = l) n hn
  refine ⟨R, le_trans hRle (Multiset.filter_le _ N), hRcard, fun p hp ↦ ?_⟩
  exact (Multiset.mem_filter.mp (Multiset.mem_of_le hRle hp)).2

/-- Vote count difference is bounded by the size of the removed sub-multiset. -/
theorem voteCount_sub_le_card_sub {X L : Type*} [DecidableEq X] [DecidableEq L]
    (N₁ N₂ : Multiset (X × L)) (l : L) :
    voteCount N₁ l ≤ voteCount N₂ l + (N₁ - N₂).card := by
  have hle : N₁ ≤ N₂ + (N₁ - N₂) := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  calc
    voteCount N₁ l ≤ voteCount (N₂ + (N₁ - N₂)) l := voteCount_le_voteCount hle l
    _ = voteCount N₂ l + voteCount (N₁ - N₂) l := voteCount_add N₂ (N₁ - N₂) l
    _ ≤ voteCount N₂ l + (N₁ - N₂).card := Nat.add_le_add_left (voteCount_le_card _ l) _

/-- The sum of vote counts over a finite set of distinct labels is at most `N.card`. -/
theorem sum_voteCount_le_card {X L : Type*} [DecidableEq L] (N : Multiset (X × L))
    (S : Finset L) : (∑ l ∈ S, voteCount N l) ≤ N.card := by
  classical
  have hcard : ∀ T : Finset L,
      (∑ l ∈ T, voteCount N l) = (N.filter fun p ↦ p.2 ∈ T).card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.notMem_empty, Multiset.filter_false, Multiset.card_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hpart :
          N.filter (fun p ↦ p.2 ∈ insert a T) =
            N.filter (fun p ↦ p.2 = a) + N.filter (fun p ↦ p.2 ∈ T) := by
        ext p
        simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert]
        by_cases hpa : p.2 = a
        · simp only [hpa, ha, true_or, ↓reduceIte, add_zero]
        · simp only [hpa, false_or, ↓reduceIte, zero_add]
      rw [hpart, Multiset.card_add]
      rfl
  rw [hcard S]
  exact Multiset.card_le_card (Multiset.filter_le _ N)

/-- Deterministic label maximizer over a nonempty finite set `s` of labels: selects the label
maximizing `(voteCount N l, l)` lexicographically (largest vote count, ties broken by largest
label). -/
def maxLabelOn {X L : Type*} [LinearOrder L] (N : Multiset (X × L))
    (s : Finset L) (hs : s.Nonempty) : L :=
  (ofLex ((s.image fun l ↦ toLex (voteCount N l, l)).max' (hs.image _))).2

private lemma maxLabelOn_spec {X L : Type*} [LinearOrder L] (N : Multiset (X × L))
    (s : Finset L) (hs : s.Nonempty) :
    maxLabelOn N s hs ∈ s ∧
      ∀ l ∈ s, toLex (voteCount N l, l) ≤ toLex (voteCount N (maxLabelOn N s hs),
        maxLabelOn N s hs) := by
  set img := s.image fun l ↦ toLex (voteCount N l, l)
  set m := img.max' (hs.image _)
  have hm_mem : m ∈ img := Finset.max'_mem img (hs.image _)
  obtain ⟨l₀, hl₀s, hl₀eq⟩ := Finset.mem_image.mp hm_mem
  have heq : maxLabelOn N s hs = l₀ := by
    change (ofLex m).2 = l₀
    rw [← hl₀eq]
    rfl
  rw [heq]
  refine ⟨hl₀s, fun l hl ↦ ?_⟩
  rw [hl₀eq]
  exact Finset.le_max' img _ (Finset.mem_image_of_mem _ hl)

/-- `maxLabelOn N s hs` belongs to `s`. -/
theorem maxLabelOn_mem {X L : Type*} [LinearOrder L] (N : Multiset (X × L))
    (s : Finset L) (hs : s.Nonempty) : maxLabelOn N s hs ∈ s :=
  (maxLabelOn_spec N s hs).1

/-- Every label `l ∈ s` is dominated lexicographically by `maxLabelOn N s hs`. -/
theorem lex_le_maxLabelOn {X L : Type*} [LinearOrder L] (N : Multiset (X × L))
    (s : Finset L) (hs : s.Nonempty) {l : L} (hl : l ∈ s) :
    toLex (voteCount N l, l) ≤
      toLex (voteCount N (maxLabelOn N s hs), maxLabelOn N s hs) :=
  (maxLabelOn_spec N s hs).2 l hl

/-- Characterization of `maxLabelOn N s hs`: a label `a ∈ s` equals `maxLabelOn N s hs` if and
only if it lexicographically dominates every `l ∈ s`. -/
theorem maxLabelOn_eq_iff {X L : Type*} [LinearOrder L] (N : Multiset (X × L))
    (s : Finset L) (hs : s.Nonempty) {a : L} (ha : a ∈ s) :
    maxLabelOn N s hs = a ↔
      ∀ l ∈ s, toLex (voteCount N l, l) ≤ toLex (voteCount N a, a) := by
  constructor
  · rintro rfl
    exact fun l hl ↦ lex_le_maxLabelOn N s hs hl
  · intro h
    have h1 := lex_le_maxLabelOn N s hs ha
    have h2 := h (maxLabelOn N s hs) (maxLabelOn_mem N s hs)
    have heq := le_antisymm h2 h1
    exact congrArg (fun z ↦ (ofLex z).2) heq

/-- The predicted label `a` under deterministic majority vote over all labels in `L`: selects the
label with the largest vote count, breaking ties by largest label in `L` (Section 3.1 of
`arXiv:2012.03765`). -/
def majorityVote {X L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (N : Multiset (X × L)) : L :=
  maxLabelOn N Finset.univ Finset.univ_nonempty

/-- The runner-up label `b` among all labels distinct from `majorityVote N`, using the same
deterministic tie-breaking order (largest vote count, ties broken by largest label). -/
def runnerUpLabel {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) : L :=
  maxLabelOn N (Finset.univ.erase (majorityVote N)) (by
    obtain ⟨b, hb⟩ := exists_ne (majorityVote N)
    exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩)

/-- Every label `l` is dominated lexicographically by `majorityVote N`. -/
theorem lex_le_majorityVote {X L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (N : Multiset (X × L)) (l : L) :
    toLex (voteCount N l, l) ≤ toLex (voteCount N (majorityVote N), majorityVote N) :=
  lex_le_maxLabelOn N Finset.univ Finset.univ_nonempty (Finset.mem_univ l)

/-- Every label `l` has at most as many votes as `majorityVote N`. -/
theorem voteCount_le_majorityVote {X L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (N : Multiset (X × L)) (l : L) :
    voteCount N l ≤ voteCount N (majorityVote N) := by
  have h := lex_le_majorityVote N l
  rw [Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- `majorityVote N = a` if and only if `a` strictly beats every other label `l ≠ a` in vote count
or ties in vote count with `l < a`. -/
theorem majorityVote_eq_iff {X L : Type*} [Fintype L] [LinearOrder L] [Nonempty L]
    (N : Multiset (X × L)) (a : L) :
    majorityVote N = a ↔
      ∀ l : L, l ≠ a →
        voteCount N l < voteCount N a ∨ (voteCount N l = voteCount N a ∧ l < a) := by
  rw [majorityVote, maxLabelOn_eq_iff N Finset.univ Finset.univ_nonempty (Finset.mem_univ a)]
  constructor
  · intro h l hne
    have hle := h l (Finset.mem_univ l)
    rw [Prod.Lex.le_iff] at hle
    rcases hle with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, lt_of_le_of_ne hle hne⟩
  · intro h l _
    by_cases hEq : l = a
    · subst hEq; exact le_rfl
    · rw [Prod.Lex.le_iff]
      rcases h l hEq with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, le_of_lt hlt⟩

/-- `runnerUpLabel N` is distinct from `majorityVote N`. -/
theorem runnerUpLabel_ne_majorityVote {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) : runnerUpLabel N ≠ majorityVote N := by
  have hm := maxLabelOn_mem N (Finset.univ.erase (majorityVote N)) (by
    obtain ⟨b, hb⟩ := exists_ne (majorityVote N)
    exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩)
  exact (Finset.mem_erase.mp hm).1

/-- Every label `l ≠ majorityVote N` is dominated lexicographically by `runnerUpLabel N`. -/
theorem lex_le_runnerUpLabel {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) {l : L} (hl : l ≠ majorityVote N) :
    toLex (voteCount N l, l) ≤ toLex (voteCount N (runnerUpLabel N), runnerUpLabel N) :=
  lex_le_maxLabelOn N (Finset.univ.erase (majorityVote N)) _
    (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)

/-- Every label `l ≠ majorityVote N` has at most as many votes as `runnerUpLabel N`. -/
theorem voteCount_le_runnerUpLabel {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) {l : L} (hl : l ≠ majorityVote N) :
    voteCount N l ≤ voteCount N (runnerUpLabel N) := by
  have h := lex_le_runnerUpLabel N hl
  rw [Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Characterization of `runnerUpLabel N`: a label `b ≠ majorityVote N` equals `runnerUpLabel N` if
and only if it lexicographically dominates every label distinct from `majorityVote N`. -/
theorem runnerUpLabel_eq_iff {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) {b : L} (hb : b ≠ majorityVote N) :
    runnerUpLabel N = b ↔
      ∀ l : L, l ≠ majorityVote N →
        voteCount N l < voteCount N b ∨ (voteCount N l = voteCount N b ∧ l ≤ b) := by
  rw [runnerUpLabel, maxLabelOn_eq_iff N (Finset.univ.erase (majorityVote N)) _
    (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)]
  constructor
  · intro h l hl
    have hle := h l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
    rwa [Prod.Lex.le_iff] at hle
  · intro h l hl
    rw [Prod.Lex.le_iff]
    exact h l (Finset.mem_erase.mp hl).1

/-- The tie-adjusted vote margin `s_a - s_b + I(a > b)` is always at least `1`. -/
theorem one_le_tieAdjustedMargin {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) :
    (1 : ℤ) ≤ (voteCount N (majorityVote N) : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) +
      if runnerUpLabel N < majorityVote N then 1 else 0 := by
  have hne := runnerUpLabel_ne_majorityVote N
  have hbeats := (majorityVote_eq_iff N (majorityVote N)).mp rfl (runnerUpLabel N) hne
  rcases hbeats with hlt | ⟨heq, hlt⟩
  · split_ifs <;> omega
  · simp only [heq, sub_self, zero_add, hlt, ↓reduceIte, le_refl]

/-- Key comparison lemma showing how the tie-adjusted margin `s_a - s_b + I(a > b)` against the
runner-up `b` controls every other competitor label `l ≠ a`. -/
theorem tieAdjustedMargin_le_competitor {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) {l : L} (hl : l ≠ majorityVote N) :
    (voteCount N (majorityVote N) : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) +
      (if runnerUpLabel N < majorityVote N then (1 : ℤ) else 0) ≤
    (voteCount N (majorityVote N) : ℤ) - (voteCount N l : ℤ) +
      (if l < majorityVote N then (1 : ℤ) else 0) := by
  have hlex := lex_le_runnerUpLabel N hl
  rw [Prod.Lex.le_iff] at hlex
  simp only [ofLex_toLex] at hlex
  rcases hlex with hlt | ⟨heq, hle⟩
  · split_ifs <;> omega
  · rw [heq]
    by_cases hla : l < majorityVote N
    · simp only [hla, ↓reduceIte]
      split_ifs <;> omega
    · have hba : ¬ runnerUpLabel N < majorityVote N := fun hlt ↦ hla (lt_of_le_of_lt hle hlt)
      simp only [hla, hba, ↓reduceIte, le_refl]

/-! ### Radius Nearest Neighbors (rNN) and $k$-Nearest Neighbors (kNN) -/

/-- Radius nearest neighbors of `x` in training dataset `D` within radius `r` (Section 2 of
`arXiv:2012.03765`). -/
noncomputable def rnnNeighbors {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (D : Multiset (X × L)) (x : X) : Multiset (X × L) := by
  classical
  exact D.filter fun p ↦ dist p.1 x ≤ r

/-- Characterization of `rnnNeighbors` as a multiset filter. -/
theorem rnnNeighbors_eq_filter {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (D : Multiset (X × L)) (x : X) [DecidablePred fun p : X × L ↦ dist p.1 x ≤ r] :
    rnnNeighbors r D x = D.filter fun p ↦ dist p.1 x ≤ r := by
  unfold rnnNeighbors
  congr 1

/-- `rnnNeighbors` distributes over multiset addition. -/
@[simp]
theorem rnnNeighbors_add {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (D₁ D₂ : Multiset (X × L)) (x : X) :
    rnnNeighbors r (D₁ + D₂) x = rnnNeighbors r D₁ x + rnnNeighbors r D₂ x := by
  classical
  simp only [rnnNeighbors_eq_filter, Multiset.filter_add]

/-- `rnnNeighbors` of the empty dataset is empty. -/
@[simp]
theorem rnnNeighbors_zero {X L : Type*} [PseudoMetricSpace X] (r : ℝ) (x : X) :
    rnnNeighbors r (0 : Multiset (X × L)) x = 0 := by
  classical
  simp only [rnnNeighbors_eq_filter, Multiset.filter_zero]

/-- `rnnNeighbors` on a cons multiset includes `p` iff `dist p.1 x ≤ r`. -/
@[simp]
theorem rnnNeighbors_cons {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (p : X × L) (D : Multiset (X × L)) (x : X) :
    rnnNeighbors r (p ::ₘ D) x =
      if dist p.1 x ≤ r then p ::ₘ rnnNeighbors r D x else rnnNeighbors r D x := by
  classical
  simp only [rnnNeighbors_eq_filter, Multiset.filter_cons]
  split_ifs
  · simp only [Multiset.singleton_add]
  · simp only [zero_add]

/-- The label predicted by radius nearest neighbors (rNN) with radius `r` trained on `D` for test
input `x`. -/
noncomputable def rnnPredict {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nonempty L]
    (r : ℝ) (D : Multiset (X × L)) (x : X) : L :=
  majorityVote (rnnNeighbors r D x)

/-- `rnnPredict r D x` equals the deterministic majority vote over `rnnNeighbors r D x`. -/
theorem rnnPredict_eq_majorityVote {X L : Type*} [PseudoMetricSpace X]
    [Fintype L] [LinearOrder L] [Nonempty L]
    (r : ℝ) (D : Multiset (X × L)) (x : X) :
    rnnPredict r D x = majorityVote (rnnNeighbors r D x) := by
  rfl

/-- `rnnNeighbors r D x` is a sub-multiset of `D`. -/
theorem rnnNeighbors_le {X L : Type*} [PseudoMetricSpace X]
    (r : ℝ) (D : Multiset (X × L)) (x : X) :
    rnnNeighbors r D x ≤ D := by
  classical
  rw [rnnNeighbors_eq_filter]
  exact Multiset.filter_le _ D

/-- Membership characterization for `rnnNeighbors`. -/
theorem mem_rnnNeighbors {X L : Type*} [PseudoMetricSpace X]
    {r : ℝ} {D : Multiset (X × L)} {x : X} {p : X × L} :
    p ∈ rnnNeighbors r D x ↔ p ∈ D ∧ dist p.1 x ≤ r := by
  classical
  rw [rnnNeighbors_eq_filter, Multiset.mem_filter]

/-- `rnnNeighbors` commutes with multiset intersection. -/
theorem rnnNeighbors_inter {X L : Type*} [PseudoMetricSpace X] [DecidableEq X] [DecidableEq L]
    (r : ℝ) (D₁ D₂ : Multiset (X × L)) (x : X) :
    rnnNeighbors r (D₁ ∩ D₂) x = rnnNeighbors r D₁ x ∩ rnnNeighbors r D₂ x := by
  classical
  simp only [rnnNeighbors_eq_filter]
  ext p
  simp only [Multiset.count_filter, Multiset.count_inter]
  split_ifs <;> simp only [min_self]

/-- `rnnNeighbors` commutes with multiset subtraction. -/
theorem rnnNeighbors_sub {X L : Type*} [PseudoMetricSpace X] [DecidableEq X] [DecidableEq L]
    (r : ℝ) (D₁ D₂ : Multiset (X × L)) (x : X) :
    rnnNeighbors r (D₁ - D₂) x = rnnNeighbors r D₁ x - rnnNeighbors r D₂ x := by
  classical
  simp only [rnnNeighbors_eq_filter]
  ext p
  simp only [Multiset.count_filter, Multiset.count_sub]
  split_ifs <;> simp only [Nat.sub_self]

private noncomputable def sortBy {α β : Type*} [LinearOrder β]
    (key : α ↪ β) (D : Multiset α) : List α :=
  @Multiset.sort α D (fun p q ↦ key p ≤ key q)
    (Classical.decRel _)
    ⟨fun _ _ _ ↦ le_trans⟩
    ⟨fun _ _ h₁ h₂ ↦ key.injective (le_antisymm h₁ h₂)⟩
    ⟨fun _ _ ↦ le_total _ _⟩

private lemma coe_sortBy {α β : Type*} [LinearOrder β] (key : α ↪ β) (D : Multiset α) :
    (sortBy key D : Multiset α) = D :=
  @Multiset.sort_eq α D (fun p q ↦ key p ≤ key q)
    (Classical.decRel _)
    ⟨fun _ _ _ ↦ le_trans⟩
    ⟨fun _ _ h₁ h₂ ↦ key.injective (le_antisymm h₁ h₂)⟩
    ⟨fun _ _ ↦ le_total _ _⟩

private lemma pairwise_sortBy {α β : Type*} [LinearOrder β] (key : α ↪ β) (D : Multiset α) :
    (sortBy key D).Pairwise (fun p q ↦ key p ≤ key q) :=
  @Multiset.pairwise_sort α D (fun p q ↦ key p ≤ key q)
    (Classical.decRel _)
    ⟨fun _ _ _ ↦ le_trans⟩
    ⟨fun _ _ h₁ h₂ ↦ key.injective (le_antisymm h₁ h₂)⟩
    ⟨fun _ _ ↦ le_total _ _⟩

/-- First `k` elements of a multiset `D` ordered by an injective key `key : α ↪ β` into a linear
order `β`. -/
noncomputable def topKBy {α β : Type*} [LinearOrder β]
    (key : α ↪ β) (k : ℕ) (D : Multiset α) : Multiset α :=
  ((sortBy key D).take k : Multiset α)

private lemma topKBy_add_drop {α β : Type*} [LinearOrder β]
    (key : α ↪ β) (k : ℕ) (D : Multiset α) :
    topKBy key k D + ((sortBy key D).drop k : Multiset α) = D := by
  change (((sortBy key D).take k : Multiset α) + ((sortBy key D).drop k : Multiset α)) = D
  rw [Multiset.coe_add, List.take_append_drop, coe_sortBy]

/-- `topKBy key k D` is a sub-multiset of `D`. -/
theorem topKBy_le {α β : Type*} [LinearOrder β]
    (key : α ↪ β) (k : ℕ) (D : Multiset α) : topKBy key k D ≤ D :=
  calc
    topKBy key k D ≤ topKBy key k D + ((sortBy key D).drop k : Multiset α) :=
      Multiset.le_add_right _ _
    _ = D := topKBy_add_drop key k D

/-- The cardinality of `topKBy key k D` is `min k D.card`. -/
theorem topKBy_card {α β : Type*} [LinearOrder β]
    (key : α ↪ β) (k : ℕ) (D : Multiset α) : (topKBy key k D).card = min k D.card := by
  have hlen : (sortBy key D).length = D.card := by
    simpa only [Multiset.coe_card] using congrArg Multiset.card (coe_sortBy key D)
  change (((sortBy key D).take k : Multiset α)).card = min k D.card
  rw [Multiset.coe_card, List.length_take, hlen]

/-- `topKBy key k D` is monotone in `k`. -/
theorem topKBy_mono_k {α β : Type*} [LinearOrder β]
    (key : α ↪ β) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (D : Multiset α) :
    topKBy key k₁ D ≤ topKBy key k₂ D := by
  change ((sortBy key D).take k₁ : Multiset α) ≤ ((sortBy key D).take k₂ : Multiset α)
  have hsub : (sortBy key D).take k₁ <+: (sortBy key D).take k₂ := by
    simpa only [List.take_take, min_eq_left hk] using
      List.take_prefix k₁ ((sortBy key D).take k₂)
  exact Multiset.coe_le.mpr hsub.sublist.subperm

/-- Every element selected by `topKBy key k D` has key `≤` every element excluded from it. -/
theorem topKBy_le_of_mem_sub {α β : Type*} [LinearOrder β] [DecidableEq α]
    (key : α ↪ β) (k : ℕ) (D : Multiset α) {x y : α}
    (hx : x ∈ topKBy key k D) (hy : y ∈ D - topKBy key k D) :
    key x ≤ key y := by
  have hdrop : D - topKBy key k D = ((sortBy key D).drop k : Multiset α) := by
    calc
      D - topKBy key k D =
          topKBy key k D + ((sortBy key D).drop k : Multiset α) - topKBy key k D := by
        rw [topKBy_add_drop key k D]
      _ = ((sortBy key D).drop k : Multiset α) := by
        ext z
        simp only [Multiset.count_sub, Multiset.count_add]
        omega
  rw [hdrop] at hy
  have hx' : x ∈ (sortBy key D).take k := Multiset.mem_coe.mp hx
  have hy' : y ∈ (sortBy key D).drop k := Multiset.mem_coe.mp hy
  have hpw := pairwise_sortBy key D
  rw [← List.take_append_drop k (sortBy key D), List.pairwise_append] at hpw
  exact hpw.2.2 x hx' y hy'

/-- Uniqueness characterization of `topKBy`: any sub-multiset `M ≤ D` of size `min k D.card` whose
elements have key `≤` every element of `D - M` equals `topKBy key k D`. -/
theorem eq_topKBy_of_spec {α β : Type*} [LinearOrder β] [DecidableEq α]
    (key : α ↪ β) (k : ℕ) (D M : Multiset α)
    (hle : M ≤ D) (hcard : M.card = min k D.card)
    (hord : ∀ x ∈ M, ∀ y ∈ D - M, key x ≤ key y) :
    M = topKBy key k D := by
  set T := topKBy key k D
  have hTle : T ≤ D := topKBy_le key k D
  have hTcard : T.card = min k D.card := topKBy_card key k D
  by_contra hne
  have hnot1 : ¬ M ≤ T := fun h ↦ hne (Multiset.eq_of_le_of_card_le h (by omega))
  have hnot2 : ¬ T ≤ M := fun h ↦ hne (Multiset.eq_of_le_of_card_le h (by omega)).symm
  rw [Multiset.le_iff_count] at hnot1 hnot2
  push Not at hnot1 hnot2
  obtain ⟨x, hx⟩ := hnot1
  obtain ⟨y, hy⟩ := hnot2
  have hD_x : M.count x ≤ D.count x := Multiset.le_iff_count.mp hle x
  have hD_y : T.count y ≤ D.count y := Multiset.le_iff_count.mp hTle y
  have hxM : x ∈ M := Multiset.count_pos.mp (by omega)
  have hxDT : x ∈ D - T := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
  have hyT : y ∈ T := Multiset.count_pos.mp (by omega)
  have hyDM : y ∈ D - M := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
  have h1 : key x ≤ key y := hord x hxM y hyDM
  have h2 : key y ≤ key x := topKBy_le_of_mem_sub key k D hyT hxDT
  have hxy : x = y := key.injective (le_antisymm h1 h2)
  subst hxy
  omega

/-- Intersecting `topKBy key k D` with any sub-multiset `C ≤ D` yields a `topKBy` prefix of `C`. -/
theorem topKBy_inter_eq_topKBy {α β : Type*} [LinearOrder β] [DecidableEq α]
    (key : α ↪ β) (k : ℕ) {C D : Multiset α} (hCD : C ≤ D) :
    topKBy key k D ∩ C = topKBy key (topKBy key k D ∩ C).card C := by
  have hleC : topKBy key k D ∩ C ≤ C := Multiset.inter_le_right
  have hcard : (topKBy key k D ∩ C).card = min (topKBy key k D ∩ C).card C.card := by
    exact (min_eq_left (Multiset.card_le_card hleC)).symm
  refine eq_topKBy_of_spec key (topKBy key k D ∩ C).card C (topKBy key k D ∩ C) hleC hcard ?_
  intro x hx y hy
  have hxT : x ∈ topKBy key k D := (Multiset.mem_inter.mp hx).1
  have hy_cnt : 0 < (C - (topKBy key k D ∩ C)).count y := Multiset.count_pos.mpr hy
  rw [Multiset.count_sub, Multiset.count_inter] at hy_cnt
  have hCD_y : C.count y ≤ D.count y := Multiset.le_iff_count.mp hCD y
  have hyDT : y ∈ D - topKBy key k D :=
    Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
  exact topKBy_le_of_mem_sub key k D hxT hyDT

/-- Lexicographic key `(dist p.1 x, toDual (rank p))` for deterministic kNN neighbor selection:
smaller distance is preferred, and distance ties are broken in favor of larger `rank p`
(Section 3.1 of `arXiv:2012.03765`). -/
def knnKeyEmbedding {X L R : Type*} [PseudoMetricSpace X]
    (rank : X × L ↪ R) (x : X) : X × L ↪ ℝ ×ₗ Rᵒᵈ :=
  ⟨fun p ↦ toLex (dist p.1 x, OrderDual.toDual (rank p)), fun p q h ↦ by
    have h2 : OrderDual.toDual (rank p) = OrderDual.toDual (rank q) :=
      congrArg (fun z ↦ (ofLex z).2) h
    exact rank.injective (OrderDual.ofDual_inj.mp h2)⟩

/-- Strict distance comparison implies the kNN lexicographic key inequality. -/
theorem knnKeyEmbedding_le_of_dist_lt {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    (rank : X × L ↪ R) (x : X) {p q : X × L} (h : dist p.1 x < dist q.1 x) :
    knnKeyEmbedding rank x p ≤ knnKeyEmbedding rank x q := by
  change toLex (dist p.1 x, OrderDual.toDual (rank p)) ≤
    toLex (dist q.1 x, OrderDual.toDual (rank q))
  rw [Prod.Lex.le_iff]
  exact Or.inl h

/-- The `k` nearest neighbors of `x` in training dataset `D` using deterministic collision-free
tie-breaking `rank : X × L ↪ R` (preferring larger `rank` on distance ties). -/
noncomputable def knnNeighbors {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    (rank : X × L ↪ R) (k : ℕ) (D : Multiset (X × L)) (x : X) : Multiset (X × L) :=
  topKBy (knnKeyEmbedding rank x) k D

/-- `knnNeighbors rank k D x` selects the top `k` elements of `D` under `knnKeyEmbedding rank x`. -/
theorem knnNeighbors_eq_topKBy {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    (rank : X × L ↪ R) (k : ℕ) (D : Multiset (X × L)) (x : X) :
    knnNeighbors rank k D x = topKBy (knnKeyEmbedding rank x) k D := by
  rfl

/-- Characterization of `knnNeighbors`: any sub-multiset `M ≤ D` of size `min k D.card` whose
elements have key `≤` every element of `D - M` equals `knnNeighbors rank k D x`. -/
theorem eq_knnNeighbors_of_spec {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [DecidableEq X] [DecidableEq L]
    (rank : X × L ↪ R) (k : ℕ) (D M : Multiset (X × L)) (x : X)
    (hle : M ≤ D) (hcard : M.card = min k D.card)
    (hord : ∀ p ∈ M, ∀ q ∈ D - M, knnKeyEmbedding rank x p ≤ knnKeyEmbedding rank x q) :
    M = knnNeighbors rank k D x :=
  eq_topKBy_of_spec (knnKeyEmbedding rank x) k D M hle hcard hord

/-- The label predicted by `k`-nearest neighbors (kNN) with tie-breaking ranking `rank` trained on
`D` for test input `x`. -/
noncomputable def knnPredict {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [Fintype L] [LinearOrder L] [Nonempty L]
    (rank : X × L ↪ R) (k : ℕ) (D : Multiset (X × L)) (x : X) : L :=
  majorityVote (knnNeighbors rank k D x)

/-- `knnPredict rank k D x` equals the deterministic majority vote over
`knnNeighbors rank k D x`. -/
theorem knnPredict_eq_majorityVote {X L R : Type*} [PseudoMetricSpace X] [LinearOrder R]
    [Fintype L] [LinearOrder L] [Nonempty L]
    (rank : X × L ↪ R) (k : ℕ) (D : Multiset (X × L)) (x : X) :
    knnPredict rank k D x = majorityVote (knnNeighbors rank k D x) := by
  rfl

/-! ### Certified Radius and Certified Accuracy -/

/-- Individual certified poisoning radius
`e* = ⌈(s_a - s_b + I(a > b)) / 2⌉ - 1` from Theorem 1 and Theorem 2 of `arXiv:2012.03765`. -/
noncomputable def certifiedRadius {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) : ℤ :=
  ⌈(((voteCount N (majorityVote N) : ℝ) - (voteCount N (runnerUpLabel N) : ℝ) +
    if runnerUpLabel N < majorityVote N then (1 : ℝ) else 0) / 2)⌉ - 1

/-- Integer equivalence for `certifiedRadius`: `e ≤ ⌈d / 2⌉ - 1 ↔ 2 * e < d`. -/
theorem le_certifiedRadius_iff {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) (e : ℕ) :
    (e : ℤ) ≤ certifiedRadius N ↔
      (2 * (e : ℤ)) < (voteCount N (majorityVote N) : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) +
        if runnerUpLabel N < majorityVote N then 1 else 0 := by
  set d : ℤ := (voteCount N (majorityVote N) : ℤ) - (voteCount N (runnerUpLabel N) : ℤ) +
    if runnerUpLabel N < majorityVote N then 1 else 0
  have hd_cast : ((d : ℝ) / 2) =
      (((voteCount N (majorityVote N) : ℝ) - (voteCount N (runnerUpLabel N) : ℝ) +
        if runnerUpLabel N < majorityVote N then (1 : ℝ) else 0) / 2) := by
    simp only [d]
    split_ifs <;> push_cast <;> ring
  rw [certifiedRadius, ← hd_cast]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hdiv : (d : ℝ) / 2 ≤ ((e : ℤ) : ℝ) := by
      have hcast : (d : ℝ) ≤ (2 * (e : ℤ) : ℝ) := by exact_mod_cast hle
      push_cast at hcast ⊢
      linarith
    have hceil : ⌈(d : ℝ) / 2⌉ ≤ (e : ℤ) := Int.ceil_le.mpr hdiv
    omega
  · intro h
    have hlt : ((e : ℤ) : ℝ) < (d : ℝ) / 2 := by
      have hcast : (2 * (e : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast h
      push_cast at hcast ⊢
      linarith
    have hceil : (e : ℤ) < ⌈(d : ℝ) / 2⌉ := Int.lt_ceil.mpr hlt
    omega

/-- `certifiedRadius N` is always nonnegative. -/
theorem certifiedRadius_nonneg {X L : Type*} [Fintype L] [LinearOrder L] [Nontrivial L]
    (N : Multiset (X × L)) : (0 : ℤ) ≤ certifiedRadius N := by
  have h := (le_certifiedRadius_iff N 0).mpr (by
    have h1 := one_le_tieAdjustedMargin N
    omega)
  exact_mod_cast h

/-- Number of testing examples in `D_te` correctly classified by `M D`. -/
def correctCount {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) : ℕ :=
  (D_te.filter fun p ↦ M D p.1 = p.2).card

/-- `correctCount` is additive over testing datasets. -/
@[simp]
theorem correctCount_add {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te₁ D_te₂ : Multiset (X × L)) :
    correctCount M D (D_te₁ + D_te₂) = correctCount M D D_te₁ + correctCount M D D_te₂ := by
  simp only [correctCount, Multiset.filter_add, Multiset.card_add]

/-- `correctCount` on the empty testing dataset is `0`. -/
@[simp]
theorem correctCount_zero {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D : Multiset (X × L)) :
    correctCount M D 0 = 0 := by
  simp only [correctCount, Multiset.filter_zero, Multiset.card_zero]

/-- `correctCount` on a cons testing dataset increments by `1` iff the example is predicted
correctly. -/
@[simp]
theorem correctCount_cons {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D : Multiset (X × L)) (p : X × L) (D_te : Multiset (X × L)) :
    correctCount M D (p ::ₘ D_te) = correctCount M D D_te + if M D p.1 = p.2 then 1 else 0 := by
  simp only [correctCount, Multiset.filter_cons]
  split_ifs
  · simp only [Multiset.singleton_add, Multiset.card_cons]
  · simp only [zero_add, add_zero]

/-- `correctCount` is additive over finite indexed sums of testing datasets. -/
theorem correctCount_sum {X L ι : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D : Multiset (X × L))
    (s : Finset ι) (f : ι → Multiset (X × L)) :
    correctCount M D (∑ i ∈ s, f i) = ∑ i ∈ s, correctCount M D (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, correctCount_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, correctCount_add, ih]

/-- `correctCount` never exceeds `D_te.card`. -/
theorem correctCount_le_card {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) :
    correctCount M D D_te ≤ D_te.card :=
  Multiset.card_le_card (Multiset.filter_le _ D_te)

/-- Testing accuracy of classifier `M D` on testing dataset `D_te`. -/
noncomputable def accuracy {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) : ℝ :=
  (correctCount M D D_te : ℝ) / (D_te.card : ℝ)

/-- Testing accuracy is always nonnegative. -/
theorem accuracy_nonneg {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) :
    0 ≤ accuracy M D D_te :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Multiplying testing accuracy by the testing dataset size recovers the correct count when
`D_te` is nonempty. -/
theorem accuracy_mul_card {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) (h : 0 < D_te.card) :
    accuracy M D D_te * (D_te.card : ℝ) = (correctCount M D D_te : ℝ) := by
  have hne : (D_te.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
  exact div_mul_cancel₀ _ hne

/-- Any lower bound `c ≤ correctCount M D D_te` yields `c / |D_te| ≤ accuracy M D D_te`. -/
theorem div_le_accuracy {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) {c : ℝ}
    (hc : c ≤ (correctCount M D D_te : ℝ)) :
    c / (D_te.card : ℝ) ≤ accuracy M D D_te :=
  div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

/-- Strict upper bound on `accuracy` from a strict upper bound on `correctCount`. -/
theorem accuracy_lt_of_correctCount_lt {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L)) {c : ℝ}
    (hpos : 0 < D_te.card) (hc : (correctCount M D D_te : ℝ) < c * (D_te.card : ℝ)) :
    accuracy M D D_te < c :=
  (div_lt_iff₀ (Nat.cast_pos.mpr hpos)).mpr hc

/-- If `P p` implies `M D p.1 = p.2` for all `p ∈ D_te`, then the number of examples satisfying `P`
is at most `correctCount M D D_te`. -/
theorem card_filter_le_correctCount {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D D_te : Multiset (X × L))
    (P : X × L → Prop) [DecidablePred P]
    (hP : ∀ p ∈ D_te, P p → M D p.1 = p.2) :
    (D_te.filter P).card ≤ correctCount M D D_te := by
  classical
  refine Multiset.card_le_card ?_
  rw [Multiset.le_iff_count]
  intro p
  simp only [Multiset.count_filter]
  by_cases hp : p ∈ D_te
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hP p hp h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  · have hzero : D_te.count p = 0 := Multiset.count_eq_zero.mpr hp
    simp only [hzero, ite_self, le_rfl]

/-- Certified accuracy `CA(e)` at poisoning size `e` (Equation (1) of `arXiv:2012.03765`):
the minimum testing accuracy over all poisoned training datasets `D'` with
`poisoningSize D_tr D' ≤ e`. -/
noncomputable def certifiedAccuracy {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ) : ℝ :=
  sInf ((fun D' ↦ accuracy M D' D_te) '' { D' : Multiset (X × L) | poisoningSize D_tr D' ≤ e })

private lemma accuracy_image_nonempty {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    ((fun D' ↦ accuracy M D' D_te) ''
      { D' : Multiset (X × L) | poisoningSize D_tr D' ≤ e }).Nonempty :=
  ⟨accuracy M D_tr D_te, D_tr, by simp only [Set.mem_ofPred_eq, poisoningSize_self, zero_le], rfl⟩

private lemma accuracy_image_bddBelow {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    BddBelow ((fun D' ↦ accuracy M D' D_te) ''
      { D' : Multiset (X × L) | poisoningSize D_tr D' ≤ e }) :=
  ⟨0, fun _ ⟨D', _, hEq⟩ ↦ hEq ▸ accuracy_nonneg M D' D_te⟩

/-- Certified accuracy `CA(e)` is a lower bound on the accuracy of every poisoned dataset `D'`
with `poisoningSize D_tr D' ≤ e`. -/
theorem certifiedAccuracy_le_accuracy {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) {e : ℕ}
    {D' : Multiset (X × L)} (h : poisoningSize D_tr D' ≤ e) :
    certifiedAccuracy M D_tr D_te e ≤ accuracy M D' D_te :=
  csInf_le (accuracy_image_bddBelow M D_tr D_te e) ⟨D', h, rfl⟩

/-- `c ≤ certifiedAccuracy M D_tr D_te e` if and only if every poisoned dataset `D'` with
`poisoningSize D_tr D' ≤ e` achieves accuracy at least `c`. -/
theorem le_certifiedAccuracy_iff {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ) (c : ℝ) :
    c ≤ certifiedAccuracy M D_tr D_te e ↔
      ∀ D' : Multiset (X × L), poisoningSize D_tr D' ≤ e → c ≤ accuracy M D' D_te := by
  constructor
  · intro hc D' hD'
    exact le_trans hc (certifiedAccuracy_le_accuracy M D_tr D_te hD')
  · intro h
    refine le_csInf (accuracy_image_nonempty M D_tr D_te e) ?_
    rintro _ ⟨D', hD', rfl⟩
    exact h D' hD'

/-- The infimum defining `certifiedAccuracy` is attained as an exact minimum by some poisoned
training dataset `D'` with `poisoningSize D_tr D' ≤ e`. -/
theorem exists_poisoned_eq_certifiedAccuracy {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) (e : ℕ) :
    ∃ D' : Multiset (X × L),
      poisoningSize D_tr D' ≤ e ∧ accuracy M D' D_te = certifiedAccuracy M D_tr D_te e := by
  set S : Set ℕ :=
    { n : ℕ | ∃ D' : Multiset (X × L), poisoningSize D_tr D' ≤ e ∧ correctCount M D' D_te = n }
  have hSne : S.Nonempty :=
    ⟨correctCount M D_tr D_te, D_tr, by simp only [poisoningSize_self, zero_le], rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hSne
  obtain ⟨D', hD', hcnt⟩ := hmem
  refine ⟨D', hD', le_antisymm ?_ (certifiedAccuracy_le_accuracy M D_tr D_te hD')⟩
  rw [le_certifiedAccuracy_iff]
  intro D'' hD''
  have hle : sInf S ≤ correctCount M D'' D_te := Nat.sInf_le ⟨D'', hD'', rfl⟩
  rw [accuracy, accuracy, hcnt]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- At poisoning size `0`, certified accuracy equals the clean testing accuracy. -/
@[simp]
theorem certifiedAccuracy_zero {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) :
    certifiedAccuracy M D_tr D_te 0 = accuracy M D_tr D_te := by
  apply le_antisymm
  · exact certifiedAccuracy_le_accuracy M D_tr D_te (by simp only [poisoningSize_self, le_refl])
  · rw [le_certifiedAccuracy_iff]
    intro D' hD'
    have hEq : D_tr = D' := poisoningSize_eq_zero.mp (Nat.le_zero.mp hD')
    rw [hEq]

/-- Certified accuracy is antitone (non-increasing) in the poisoning size `e`. -/
theorem certifiedAccuracy_antitone {X L : Type*} [DecidableEq L]
    (M : Multiset (X × L) → X → L) (D_tr D_te : Multiset (X × L)) :
    Antitone (certifiedAccuracy M D_tr D_te) := by
  intro e₁ e₂ he
  rw [le_certifiedAccuracy_iff]
  intro D' hD'
  exact certifiedAccuracy_le_accuracy M D_tr D_te (le_trans hD' he)

end Papers.arxiv_2012_03765
