module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanny Dufossé, Christoph Dürr, Noël Nadal,
   Denis Trystram, Óscar C. Vásquez, "Scheduling with a processing time oracle",
   arXiv:2005.03394, https://arxiv.org/abs/2005.03394. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_03394.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dominance Properties (Section 4)

This module formalizes Section 4 (*Dominance properties*, `main.tex:552-667`) of
*Scheduling with a processing time oracle* (`arXiv:2005.03394`):

## Main results

* `ratio''_eq_ratio'_succ`: equality `ratio''(c, d, e, f) = ratio'(c, d + 1, e, f - 1)`.
* `lem_restricted` (, `main.tex:573-576`):
  `ratio'(c, d + 1, e, f - 1) < ratio'(c, d, e, f)` for reachable nodes with `e > 0` and `f ≥ 1`.
* `lem_postponing_adaptive` (, `main.tex:588-592`):
  `ratio(c, d, e, f) = ratio'(c, d, e, f)` in the adaptive model (proved unconditionally without
  needing Conjecture 1, with immediate corollary under `TwoPhaseConjecture`).
* `lem_postponing_nonAdaptive`: under `TwoPhaseConjectureNonAdaptive`, there is an optimal
  non-adaptive strategy that is both two-phase and postponing (`T^a E^{n-a}`).
* `lem_suffix_Ep_adaptive` and `lem_suffix_Ep_nonAdaptive` (,
  `main.tex:653-655`): at the last untested job (`f = 1`), executing untested strictly dominates
  testing and making the last job short is an optimal adversarial response (strictly when `e > 0`).
-/

public section

namespace Papers.arxiv_2005_03394

/-! ### Reachability Preservation & Leaf Excess -/

private theorem reachableNode_Tp {x : ℝ} (hx : 0 ≤ x) {n c d f' : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e (f' + 1)) :
    ReachableNode x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f' := by
  rw [reachableNode_iff] at h ⊢
  rcases h with ⟨hsum, hlb⟩
  refine ⟨by omega, ?_⟩
  have hd' : n - (c + 1 + d + f') = n - (c + d + (f' + 1)) := by omega
  rw [executedLongRankLB_eq] at hlb ⊢
  rw [hd']
  set d' := n - (c + d + (f' + 1))
  have hd'_nn : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg _
  have hdiff : ((f' : ℝ) + (d : ℝ)) ≤ (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) := by
    push_cast; linarith
  have hmul : (d' : ℝ) * ((f' : ℝ) + (d : ℝ)) ≤ (d' : ℝ) * (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff hd'_nn
  have hpos : (0 : ℝ) ≤ ((f' + 1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem reachableNode_Tx {x : ℝ} {n c d f' : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e (f' + 1)) :
    ReachableNode x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f' := by
  rw [reachableNode_iff] at h ⊢
  rcases h with ⟨hsum, hlb⟩
  refine ⟨by omega, ?_⟩
  have hd' : n - (c + (d + 1) + f') = n - (c + d + (f' + 1)) := by omega
  rw [executedLongRankLB_eq] at hlb ⊢
  rw [hd']
  have hfd : ((f' : ℝ) + ((d + 1 : ℕ) : ℝ)) = (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) := by
    push_cast; ring
  rw [hfd]
  have hpos : (0 : ℝ) ≤ ((f' + 1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

private theorem reachableNode_Ep {x : ℝ} (hx : 0 ≤ x) {n c d f' : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e (f' + 1)) :
    ReachableNode x n (c + 1) d e f' := by
  rw [reachableNode_iff] at h ⊢
  rcases h with ⟨hsum, hlb⟩
  refine ⟨by omega, ?_⟩
  have hd' : n - (c + 1 + d + f') = n - (c + d + (f' + 1)) := by omega
  rw [executedLongRankLB_eq] at hlb ⊢
  rw [hd']
  set d' := n - (c + d + (f' + 1))
  have hd'_nn : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg _
  have hdiff : ((f' : ℝ) + (d : ℝ)) ≤ (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) := by
    push_cast; linarith
  have hmul : (d' : ℝ) * ((f' : ℝ) + (d : ℝ)) ≤ (d' : ℝ) * (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff hd'_nn
  nlinarith

private theorem reachableNode_Ex {x : ℝ} {n c d f' : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e (f' + 1)) :
    ReachableNode x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f' := by
  rw [reachableNode_iff] at h ⊢
  rcases h with ⟨hsum, hlb⟩
  refine ⟨by omega, ?_⟩
  have hd' : n - (c + d + f') = n - (c + d + (f' + 1)) + 1 := by omega
  rw [executedLongRankLB_eq] at hlb ⊢
  rw [hd']
  set d' := n - (c + d + (f' + 1))
  have hid :
      (((d' + 1 : ℕ) : ℝ) * ((f' : ℝ) + (d : ℝ)) +
        ((d' + 1 : ℕ) : ℝ) * (((d' + 1 : ℕ) : ℝ) + 1) / 2) =
      ((d' : ℝ) * (((f' + 1 : ℕ) : ℝ) + (d : ℝ)) + (d' : ℝ) * ((d' : ℝ) + 1) / 2) +
        ((f' + 1 + d : ℕ) : ℝ) := by
    push_cast; ring
  rw [hid]
  linarith

private theorem reachableNode_L {x : ℝ} {n c d' f : ℕ} {e : ℝ}
    (h : ReachableNode x n c (d' + 1) e f) :
    ReachableNode x n c d' (e + x * ((f + (d' + 1) : ℕ) : ℝ)) f := by
  rw [reachableNode_iff] at h ⊢
  rcases h with ⟨hsum, hlb⟩
  refine ⟨by omega, ?_⟩
  have hd_exec : n - (c + d' + f) = n - (c + (d' + 1) + f) + 1 := by omega
  rw [executedLongRankLB_eq] at hlb ⊢
  rw [hd_exec]
  set k := n - (c + (d' + 1) + f)
  have hid :
      (((k + 1 : ℕ) : ℝ) * ((f : ℝ) + (d' : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2) =
      ((k : ℝ) * ((f : ℝ) + ((d' + 1 : ℕ) : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) +
        ((f + (d' + 1) : ℕ) : ℝ) := by
    push_cast; ring
  rw [hid]
  linarith

private theorem reachableNode_leaf_excess_le {p x : ℝ} (hx : 0 ≤ x) {n c d : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e 1) :
    optCostOfLong p x n (n - (c + 1)) ≤
      baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [reachableNode_iff] at h
  rcases h with ⟨hsum, hlb⟩
  have hnc : n - (c + 1) = d + (n - (c + d + 1)) := by omega
  rw [optCostOfLong_eq, hnc]
  set k := n - (c + d + 1)
  rw [executedLongRankLB_eq] at hlb
  have hid :
      x * ((k : ℝ) * (((1 : ℕ) : ℝ) + (d : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) +
        x * (d : ℝ) * ((d : ℝ) + 1) / 2 =
      x * ((d + k : ℕ) : ℝ) * (((d + k : ℕ) : ℝ) + 1) / 2 + x * (k : ℝ) := by
    push_cast; ring
  have hxk : 0 ≤ x * (k : ℝ) := by positivity
  linarith

private theorem reachableNode_leaf_excess_lt {p x : ℝ} (hx : 0 < x) {n c d : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e 1) (he : 0 < e) :
    optCostOfLong p x n (n - (c + 1)) <
      baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  rw [reachableNode_iff] at h
  rcases h with ⟨hsum, hlb⟩
  have hnc : n - (c + 1) = d + (n - (c + d + 1)) := by omega
  rw [optCostOfLong_eq, hnc]
  set k := n - (c + d + 1)
  by_cases hk : k = 0
  · simp only [hk, add_zero]
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [executedLongRankLB_eq] at hlb
    have hid :
        x * ((k : ℝ) * (((1 : ℕ) : ℝ) + (d : ℝ)) + (k : ℝ) * ((k : ℝ) + 1) / 2) +
          x * (d : ℝ) * ((d : ℝ) + 1) / 2 =
        x * ((d + k : ℕ) : ℝ) * (((d + k : ℕ) : ℝ) + 1) / 2 + x * (k : ℝ) := by
      push_cast; ring
    have hxk : 0 < x * (k : ℝ) := mul_pos hx hk_pos
    linarith

private theorem div_lt_div_of_sub_le {a o da do_ : ℝ}
    (ho : 0 < o) (hao : o < a) (hda : 0 < da) (hdo : da ≤ do_) :
    (a + da) / (o + do_) < a / o := by
  have ho' : 0 < o + do_ := by linarith
  rw [div_lt_div_iff₀ ho' ho]
  nlinarith

private theorem div_le_div_of_sub_le {a o da do_ : ℝ}
    (ho : 0 < o) (hao : o ≤ a) (hda : 0 ≤ da) (hdo : da ≤ do_) :
    (a + da) / (o + do_) ≤ a / o := by
  have ho' : 0 < o + do_ := by linarith
  rw [div_le_div_iff₀ ho' ho]
  nlinarith

/-! ### Lemma 1 (, `main.tex:573-584`) -/

private theorem leafRatio_execLong_eq_succ_d (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    leafRatio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) = leafRatio p x n c (d + 1) e := by
  rw [leafRatio_eq, leafRatio_eq]
  congr 1
  push_cast
  ring

/-- Equality part of Lemma 1 (`main.tex:583`): for any `f ≥ 1`, `ratio''(c, d, e, f)` equals
`ratio'(c, d + 1, e, f - 1)`. -/
theorem ratio''_eq_ratio'_succ {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) (e : ℝ),
    ratio'' p x n c d e (f + 1) = ratio' p x n c (d + 1) e f := by
  induction f with
  | zero =>
    intro c d e
    rw [ratio''_one, ratio''_zero, ratio''_zero, ratio'_zero, leafRatio_execLong_eq_succ_d]
    apply min_eq_right
    apply leafRatio_mono_e hp hx hn
    have hpos : (0 : ℝ) ≤ ((1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  | succ f' ih =>
    intro c d e
    rw [ratio''_succ_succ, ratio'_succ]
    have hrank : f' + 2 + d = f' + 1 + (d + 1) := by omega
    rw [hrank, ih (c + 1) d, ih c (d + 1), ih (c + 1) d, ih c d]

/-- Strict inequality between restricted and unrestricted adversary (`main.tex:578-582`):
for any reachable node `(c, d, e, f)` with `e > 0` and `f ≥ 1`,
`ratio''(c, d, e, f) < ratio'(c, d, e, f)`. -/
theorem ratio''_lt_ratio' {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) (e : ℝ),
    ReachableNode x n c d e (f + 1) → 0 < e →
    ratio'' p x n c d e (f + 1) < ratio' p x n c d e (f + 1) := by
  induction f with
  | zero =>
    intro c d e hreach he
    rw [ratio''_eq_ratio'_succ hp hx.le hn 0 c d e, ratio'_zero, ratio'_succ,
      ratio'_zero, ratio'_zero, ratio'_zero, ratio'_zero]
    apply lt_min
    · refine lt_max_of_lt_right ?_
      apply leafRatio_strictMono_e hp hx.le hn
      have hpos : (0 : ℝ) < ((0 + 1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · refine lt_max_of_lt_left ?_
      have hsum : c + d + 1 ≤ n := hreach.sum_le
      have hnc : n - c = n - (c + 1) + 1 := by omega
      have hopt_diff :
          optCostOfLong p x n (n - c) =
            optCostOfLong p x n (n - (c + 1)) + x * ((n - c : ℕ) : ℝ) := by
        rw [optCostOfLong_eq, optCostOfLong_eq, hnc]
        push_cast
        ring
      have halg_diff :
          baseCost p n + e + x * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) / 2 =
            (baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2) +
              x * ((d + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [leafRatio_eq, leafRatio_eq, hopt_diff, halg_diff]
      have ho : 0 < optCostOfLong p x n (n - (c + 1)) :=
        optCostOfLong_pos hp hx.le hn (n - (c + 1))
      have hao : optCostOfLong p x n (n - (c + 1)) <
          baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2 :=
        reachableNode_leaf_excess_lt hx hreach he
      have hda : 0 < x * ((d + 1 : ℕ) : ℝ) := by positivity
      have hle : d + 1 ≤ n - c := by omega
      have hdo : x * ((d + 1 : ℕ) : ℝ) ≤ x * ((n - c : ℕ) : ℝ) := by
        have hle_r : ((d + 1 : ℕ) : ℝ) ≤ ((n - c : ℕ) : ℝ) := Nat.cast_le.mpr hle
        nlinarith
      exact div_lt_div_of_sub_le ho hao hda hdo
  | succ f' ih =>
    intro c d e hreach he
    rw [ratio''_succ_succ, ratio'_succ]
    have hpos_r : (0 : ℝ) < ((f' + 2 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := ih (c + 1) d (e + ((f' + 2 + d : ℕ) : ℝ))
      (reachableNode_Tp hx.le hreach) (by linarith)
    have h2 := ih c (d + 1) (e + ((f' + 2 + d : ℕ) : ℝ))
      (reachableNode_Tx hreach) (by linarith)
    have h3 := ih (c + 1) d e (reachableNode_Ep hx.le hreach) he
    have h4 := ih c d (e + x * ((f' + 2 + d : ℕ) : ℝ))
      (reachableNode_Ex hreach) (by positivity)
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (max_lt_max h1 h2))
                 (lt_of_le_of_lt (min_le_right _ _) (max_lt_max h3 h4))

/-- Lemma 1 (, `main.tex:573-576`): for any reachable node `(c, d, e, f)`
with `e > 0` and `f ≥ 1`, `ratio'(c, d + 1, e, f - 1) < ratio'(c, d, e, f)`. -/
theorem lem_restricted {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {c d f : ℕ} {e : ℝ} (hreach : ReachableNode x n c d e f) (he : 0 < e) (hf : 1 ≤ f) :
    ratio' p x n c (d + 1) e (f - 1) < ratio' p x n c d e f := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
  rw [Nat.succ_sub_one, ← ratio''_eq_ratio'_succ hp hx.le hn f' c d e]
  exact ratio''_lt_ratio' hp hx hn f' c d e hreach he

/-- Special case of Lemma 1 matching the pre-execution-phase setting `c + d + f = n`
(`main.tex:560`), where reachability requires only `e > 0`. -/
theorem lem_restricted_of_sum_eq {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {c d f : ℕ} {e : ℝ} (hsum : c + d + f = n) (he : 0 < e) (hf : 1 ≤ f) :
    ratio' p x n c (d + 1) e (f - 1) < ratio' p x n c d e f :=
  lem_restricted hp hx hn (reachableNode_of_eq hsum he.le) he hf

/-! ### Lemma 2 (, `main.tex:588-649`) -/

/-- Immediate execution of tested short jobs (`main.tex:594`): moving a short job execution
earlier past any action (a test, a long job, or another short job) never increases total
completion time. -/
theorem totalCompletionTime_swap_execShort_le {p x : ℝ} (hx : 0 ≤ x)
    (a : ScheduleAction) (s₁ s₂ : List ScheduleAction) :
    totalCompletionTime p x (s₁ ++ .execShort :: a :: s₂) ≤
      totalCompletionTime p x (s₁ ++ a :: .execShort :: s₂) := by
  rw [totalCompletionTime_eq_sum_rank, totalCompletionTime_eq_sum_rank]
  rw [rankSum_append, rankSum_append]
  have hcnt : execCount (.execShort :: a :: s₂) = execCount (a :: .execShort :: s₂) := by
    cases a <;> simp
  rw [hcnt]
  suffices h : rankSum p x (.execShort :: a :: s₂) ≤ rankSum p x (a :: .execShort :: s₂) by
    linarith
  cases a with
  | test =>
    simp only [rankSum_cons, execCount_cons_execShort, execCount_cons_test,
      ScheduleAction.duration_execShort, ScheduleAction.duration_test]
    push_cast
    linarith
  | execShort =>
    exact le_rfl
  | execLong =>
    simp only [rankSum_cons, execCount_cons_execShort, execCount_cons_execLong,
      ScheduleAction.duration_execShort, ScheduleAction.duration_execLong]
    push_cast
    linarith

/-- Competitive ratio attained from `(c, d, e, f)` if all remaining `f` untested jobs are short
and executed untested without further tests. -/
noncomputable def allShortRatio (p x : ℝ) (n c d : ℕ) (e : ℝ) (f : ℕ) : ℝ :=
  leafRatio p x n (c + f) d e

private theorem allShortRatio_le_ratio' {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) (e : ℝ),
    allShortRatio p x n c d e f ≤ ratio' p x n c d e f := by
  induction f with
  | zero =>
    intro c d e
    simp [allShortRatio]
  | succ f' ih =>
    intro c d e
    rw [ratio'_succ]
    apply le_min
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : allShortRatio p x n c d e (f' + 1) = allShortRatio p x n (c + 1) d e f' := by
        unfold allShortRatio
        congr 1
        omega
      rw [h1]
      refine le_trans (ih (c + 1) d e) ?_
      apply ratio'_mono_e hp hx hn
      have hpos : (0 : ℝ) ≤ ((f' + 1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · refine le_trans ?_ (le_max_left _ _)
      have h1 : allShortRatio p x n c d e (f' + 1) = allShortRatio p x n (c + 1) d e f' := by
        unfold allShortRatio
        congr 1
        omega
      rw [h1]
      exact ih (c + 1) d e

private theorem allShortRatio_lt_ratio'_pred_d {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) (c d' f : ℕ) (e : ℝ) (hf : 1 ≤ f) :
    allShortRatio p x n c (d' + 1) e f <
      ratio' p x n c d' (e + x * ((f + (d' + 1) : ℕ) : ℝ)) f := by
  refine lt_of_lt_of_le ?_ (allShortRatio_le_ratio' hp hx.le hn f c d' _)
  unfold allShortRatio
  rw [leafRatio_eq, leafRatio_eq]
  have hden : 0 < optCostOfLong p x n (n - (c + f)) := optCostOfLong_pos hp hx.le hn (n - (c + f))
  apply div_lt_div_of_pos_right _ hden
  have hnum :
      (baseCost p n + (e + x * ((f + (d' + 1) : ℕ) : ℝ)) + x * (d' : ℝ) * ((d' : ℝ) + 1) / 2) -
      (baseCost p n + e + x * ((d' + 1 : ℕ) : ℝ) * (((d' + 1 : ℕ) : ℝ) + 1) / 2) =
      x * (f : ℝ) := by
    push_cast
    ring
  have hxf : 0 < x * (f : ℝ) := mul_pos hx (Nat.cast_pos.mpr (by omega))
  linarith

/-- Key unconditional inequality replacing the two-phase hypothesis in the adaptive proof of
Lemma 2: `C = ratio'(c + 1, d, e, f') ≤ max (allShortRatio c d e (f' + 1)) B`. -/
private theorem ratio'_succ_c_le_max {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (f' : ℕ) : ∀ (c d : ℕ) (e : ℝ),
    ratio' p x n (c + 1) d e f' ≤
      max (allShortRatio p x n c d e (f' + 1))
          (ratio' p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f') := by
  induction f' with
  | zero =>
    intro c d e
    rw [ratio'_zero, ratio'_zero]
    unfold allShortRatio
    exact le_max_left _ _
  | succ f'' ih =>
    intro c d e
    set r0 := allShortRatio p x n c d e (f'' + 2)
    set Y := ratio' p x n (c + 1) d (e + x * ((f'' + 1 + d : ℕ) : ℝ)) f''
    set B := ratio' p x n c d (e + x * ((f'' + 2 + d : ℕ) : ℝ)) (f'' + 1)
    have hYB : Y ≤ B := by
      dsimp only [B]
      rw [ratio'_succ]
      apply le_min
      · refine le_trans ?_ (le_max_left _ _)
        apply ratio'_mono_e hp hx.le hn
        have hpos : (0 : ℝ) ≤ ((f'' + 1 + d : ℕ) : ℝ) := Nat.cast_nonneg _
        have hxstep : x * ((f'' + 1 + d : ℕ) : ℝ) ≤ x * ((f'' + 2 + d : ℕ) : ℝ) := by
          push_cast; nlinarith
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        apply ratio'_mono_e hp hx.le hn
        push_cast
        nlinarith
    have hr0_eq : allShortRatio p x n (c + 1) d e (f'' + 1) = r0 := by
      unfold r0 allShortRatio
      congr 1
      omega
    have hih : ratio' p x n (c + 2) d e f'' ≤ max r0 Y := by
      rw [← hr0_eq]
      exact ih (c + 1) d e
    rw [ratio'_succ]
    refine le_trans (min_le_right _ _) ?_
    exact max_le (le_trans hih (max_le_max_left r0 hYB)) (le_trans hYB (le_max_right r0 B))

/-- Lemma 2 (, `main.tex:588-592`), adaptive model:
for every reachable node `(c, d, e, f)` of the adaptive game tree, the optimal algorithm is
postponing, i.e., `ratio(c, d, e, f) = ratio'(c, d, e, f)`. This holds unconditionally without
requiring Conjecture 1. -/
theorem lem_postponing_adaptive {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (d c : ℕ) (e : ℝ),
    ReachableNode x n c d e f →
    ratio p x n c d e f = ratio' p x n c d e f := by
  induction f with
  | zero =>
    intro d c e _
    simp
  | succ f' ihf =>
    intro d
    induction d with
    | zero =>
      intro c e hreach
      rw [ratio_succ_zero, ratio'_succ]
      rw [ihf 0 (c + 1) _ (reachableNode_Tp hx.le hreach),
          ihf 1 c _ (reachableNode_Tx hreach),
          ihf 0 (c + 1) _ (reachableNode_Ep hx.le hreach),
          ihf 0 c _ (reachableNode_Ex hreach)]
    | succ d' ihd =>
      intro c e hreach
      rw [ratio_succ_succ, ratio'_succ]
      have hTp := ihf (d' + 1) (c + 1) _ (reachableNode_Tp hx.le hreach)
      have hTx := ihf (d' + 2) c _ (reachableNode_Tx hreach)
      have hEp := ihf (d' + 1) (c + 1) _ (reachableNode_Ep hx.le hreach)
      have hEx := ihf (d' + 1) c _ (reachableNode_Ex hreach)
      have hL := ihd c _ (reachableNode_L hreach)
      rw [hTp, hTx, hEp, hEx, hL]
      apply min_eq_left
      refine le_trans (min_le_right _ _) ?_
      have hreachA := reachableNode_L hreach
      have he_nonneg : 0 ≤ e := hreach.e_nonneg hx.le
      have heA_pos : 0 < e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ) := by
        have hr_pos : (0 : ℝ) < ((f' + 1 + (d' + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith
      have hAB : ratio' p x n c (d' + 1) (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) f' <
          ratio' p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1) := by
        simpa using lem_restricted hp hx hn hreachA heA_pos (by omega : 1 ≤ f' + 1)
      have hAr0 : allShortRatio p x n c (d' + 1) e (f' + 1) <
          ratio' p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1) :=
        allShortRatio_lt_ratio'_pred_d hp hx hn c d' (f' + 1) e (by omega)
      have hC_le : ratio' p x n (c + 1) (d' + 1) e f' ≤
          max (allShortRatio p x n c (d' + 1) e (f' + 1))
              (ratio' p x n c (d' + 1) (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) f') :=
        ratio'_succ_c_le_max hp hx hn f' c (d' + 1) e
      have hAC : ratio' p x n (c + 1) (d' + 1) e f' <
          ratio' p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1) :=
        lt_of_le_of_lt hC_le (max_lt hAr0 hAB)
      exact max_le hAC.le hAB.le

/-- Corollary of Lemma 2 at the root `(0, 0, 0, n)` of the adaptive game tree. -/
theorem lem_postponing_adaptive_root {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ratio p x n 0 0 0 n = ratio' p x n 0 0 0 n :=
  lem_postponing_adaptive hp hx hn n 0 0 0 (reachableNode_root n)

/-- Lemma 2 stated explicitly under `TwoPhaseConjecture`. -/
theorem lem_postponing_adaptive_of_conjecture {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) (_hconj : TwoPhaseConjecture) :
    ratio p x n 0 0 0 n = ratio' p x n 0 0 0 n :=
  lem_postponing_adaptive_root hp hx hn

/-! ### Non-Adaptive Dominance & Lemma 2 (Non-Adaptive Model) -/

/-- Swapping `execLong` past `exec` (`L E → E L`) pointwise reduces or preserves algorithm cost
on every adversary job vector. -/
private theorem evalCmdsExtra_swap_execLong_exec {x : ℝ} (hx : 0 ≤ x)
    (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x (.exec :: .execLong :: rest) d e vs ≤
      evalCmdsExtra x (.execLong :: .exec :: rest) d e vs := by
  cases d with
  | zero =>
    cases vs with
    | nil => simp
    | cons v vs' => cases v <;> simp
  | succ d' =>
    cases vs with
    | nil => simp
    | cons v vs' =>
      cases v with
      | short =>
        simp only [evalCmdsExtra_exec_short, evalCmdsExtra_execLong_succ, List.length_cons]
        apply evalCmdsExtra_mono_e
        push_cast
        nlinarith
      | long =>
        simp only [evalCmdsExtra_exec_long, evalCmdsExtra_execLong_succ, List.length_cons]
        apply evalCmdsExtra_mono_e
        push_cast
        linarith

/-- Key comparison for `T L` vs `E`: moving one pending long job from executed-at-rank
`vs.length + d' + 1` back to pending `d' + 1` increases total cost during `rest` by at most
`cmdJobCount rest` (at most `1` per test in `rest`). -/
private theorem evalCmdsExtra_succ_d_le {x : ℝ} (hx : 0 ≤ x) (rest : List NonAdaptiveCmd) :
    ∀ (d' : ℕ) (e : ℝ) (vs : List JobType),
    evalCmdsExtra x rest (d' + 1) e vs ≤
      evalCmdsExtra x rest d'
        (e + (cmdJobCount rest : ℝ) + x * ((vs.length + d' + 1 : ℕ) : ℝ)) vs := by
  induction rest with
  | nil =>
    intro d' e vs
    simp only [evalCmdsExtra_nil, cmdJobCount_nil, Nat.cast_zero, add_zero]
    have hnn : (0 : ℝ) ≤ (vs.length : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  | cons cmd rest' ih =>
    intro d' e vs
    cases cmd with
    | test =>
      cases vs with
      | nil =>
        simp only [evalCmdsExtra_test_nil, cmdJobCount_cons_test]
        refine le_trans (ih d' e []) ?_
        apply evalCmdsExtra_mono_e
        push_cast
        linarith
      | cons v vs' =>
        cases v with
        | short =>
          simp only [evalCmdsExtra_test_short, cmdJobCount_cons_test, List.length_cons]
          refine le_trans (ih d' (e + ((vs'.length + 1 + (d' + 1) : ℕ) : ℝ)) vs') ?_
          apply evalCmdsExtra_mono_e
          push_cast
          nlinarith
        | long =>
          simp only [evalCmdsExtra_test_long, cmdJobCount_cons_test, List.length_cons]
          refine le_trans (ih (d' + 1) (e + ((vs'.length + 1 + (d' + 1) : ℕ) : ℝ)) vs') ?_
          apply evalCmdsExtra_mono_e
          push_cast
          linarith
    | exec =>
      cases vs with
      | nil =>
        simp only [evalCmdsExtra_exec_nil, cmdJobCount_cons_exec]
        refine le_trans (ih d' e []) ?_
        apply evalCmdsExtra_mono_e
        push_cast
        linarith
      | cons v vs' =>
        cases v with
        | short =>
          simp only [evalCmdsExtra_exec_short, cmdJobCount_cons_exec, List.length_cons]
          refine le_trans (ih d' e vs') ?_
          apply evalCmdsExtra_mono_e
          push_cast
          nlinarith
        | long =>
          simp only [evalCmdsExtra_exec_long, cmdJobCount_cons_exec, List.length_cons]
          refine le_trans (ih d' (e + x * ((vs'.length + 1 + (d' + 1) : ℕ) : ℝ)) vs') ?_
          apply evalCmdsExtra_mono_e
          push_cast
          nlinarith
    | execLong =>
      simp only [cmdJobCount_cons_execLong]
      cases d' with
      | zero =>
        simp only [evalCmdsExtra_execLong_succ, evalCmdsExtra_execLong_zero]
        apply evalCmdsExtra_mono_e
        push_cast
        linarith
      | succ d'' =>
        simp only [evalCmdsExtra_execLong_succ]
        refine le_trans (ih d'' (e + x * ((vs.length + (d'' + 1) + 1 : ℕ) : ℝ)) vs) ?_
        apply evalCmdsExtra_mono_e
        push_cast
        nlinarith

/-- Replacing `T :: L :: rest` by `E :: rest` strictly decreases algorithm cost on every nonempty
adversary suffix `v :: vs'` when `cmdJobCount rest = vs'.length`. -/
private theorem evalCmdsExtra_exec_lt_test_execLong {x : ℝ} (hx : 0 ≤ x)
    (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ) (v : JobType) (vs' : List JobType)
    (hlen : cmdJobCount rest = vs'.length) :
    evalCmdsExtra x (.exec :: rest) d e (v :: vs') <
      evalCmdsExtra x (.test :: .execLong :: rest) d e (v :: vs') := by
  cases v with
  | long =>
    simp only [evalCmdsExtra_exec_long, evalCmdsExtra_test_long, evalCmdsExtra_execLong_succ]
    apply evalCmdsExtra_strictMono_e
    have hpos : (0 : ℝ) < ((vs'.length + 1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : (vs'.length + d + 1 : ℕ) = vs'.length + 1 + d := by omega
    rw [hsum]
    linarith
  | short =>
    cases d with
    | zero =>
      simp only [evalCmdsExtra_exec_short, evalCmdsExtra_test_short, evalCmdsExtra_execLong_zero]
      apply evalCmdsExtra_strictMono_e
      have hpos : (0 : ℝ) < ((vs'.length + 1 + 0 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    | succ d' =>
      simp only [evalCmdsExtra_exec_short, evalCmdsExtra_test_short, evalCmdsExtra_execLong_succ]
      refine lt_of_le_of_lt (evalCmdsExtra_succ_d_le hx rest d' e vs') ?_
      apply evalCmdsExtra_strictMono_e
      rw [hlen]
      push_cast
      linarith

private theorem evalCmdsExtra_congr_suffix_rel {x : ℝ} (R : ℝ → ℝ → Prop)
    (pref s₁ s₂ : List NonAdaptiveCmd)
    (h : ∀ d e vs, vs.length = cmdJobCount s₁ →
      R (evalCmdsExtra x s₁ d e vs) (evalCmdsExtra x s₂ d e vs)) :
    ∀ d e vs, vs.length = cmdJobCount pref + cmdJobCount s₁ →
      R (evalCmdsExtra x (pref ++ s₁) d e vs) (evalCmdsExtra x (pref ++ s₂) d e vs) := by
  induction pref with
  | nil =>
    intro d e vs hlen
    simp only [cmdJobCount_nil, zero_add] at hlen
    exact h d e vs hlen
  | cons cmd rest ih =>
    intro d e vs hlen
    cases cmd with
    | test =>
      cases vs with
      | nil => simp at hlen; omega
      | cons v vs' =>
        simp only [cmdJobCount_cons_test, List.length_cons] at hlen
        cases v <;>
          simp only [List.cons_append, evalCmdsExtra_test_short, evalCmdsExtra_test_long] <;>
          exact ih _ _ _ (by omega)
    | exec =>
      cases vs with
      | nil => simp at hlen; omega
      | cons v vs' =>
        simp only [cmdJobCount_cons_exec, List.length_cons] at hlen
        cases v <;>
          simp only [List.cons_append, evalCmdsExtra_exec_short, evalCmdsExtra_exec_long] <;>
          exact ih _ _ _ (by omega)
    | execLong =>
      simp only [cmdJobCount_cons_execLong] at hlen
      cases d with
      | zero =>
        simp only [List.cons_append, evalCmdsExtra_execLong_zero]
        exact ih 0 e vs hlen
      | succ d' =>
        simp only [List.cons_append, evalCmdsExtra_execLong_succ]
        exact ih _ _ _ hlen

private theorem evalCmdsExtra_append_execLong_nil (x : ℝ) (cmds : List NonAdaptiveCmd)
    (d : ℕ) (e : ℝ) (vs : List JobType) (hlen : cmdJobCount cmds = vs.length) :
    evalCmdsExtra x (cmds ++ [.execLong]) d e vs = evalCmdsExtra x cmds d e vs := by
  have h := evalCmdsExtra_congr_suffix_rel (x := x) (· = ·) cmds [.execLong] [] (by
    intro d' e' vs' hlen'
    simp only [cmdJobCount_cons_execLong, cmdJobCount_nil] at hlen'
    have hnil : vs' = [] := List.eq_nil_of_length_eq_zero hlen'
    subst hnil
    cases d' with
    | zero => simp
    | succ d'' =>
      simp only [evalCmdsExtra_execLong_succ, evalCmdsExtra_nil, List.length_nil, zero_add]
      push_cast
      ring) d e vs (by simp [hlen])
  simpa using h

private theorem evalCmdsExtra_congr_suffix {x : ℝ} (pref s₁ s₂ : List NonAdaptiveCmd)
    (h : ∀ d e vs, vs.length = cmdJobCount s₁ →
      evalCmdsExtra x s₁ d e vs ≤ evalCmdsExtra x s₂ d e vs) :
    ∀ d e vs, vs.length = cmdJobCount pref + cmdJobCount s₁ →
      evalCmdsExtra x (pref ++ s₁) d e vs ≤ evalCmdsExtra x (pref ++ s₂) d e vs :=
  evalCmdsExtra_congr_suffix_rel (· ≤ ·) pref s₁ s₂ h

private theorem evalCmdsExtra_congr_suffix_lt {x : ℝ} (pref s₁ s₂ : List NonAdaptiveCmd)
    (h : ∀ d e vs, vs.length = cmdJobCount s₁ →
      evalCmdsExtra x s₁ d e vs < evalCmdsExtra x s₂ d e vs) :
    ∀ d e vs, vs.length = cmdJobCount pref + cmdJobCount s₁ →
      evalCmdsExtra x (pref ++ s₁) d e vs < evalCmdsExtra x (pref ++ s₂) d e vs :=
  evalCmdsExtra_congr_suffix_rel (· < ·) pref s₁ s₂ h

private theorem isTwoPhaseActions_iff_replicate (l : List AlgAction) :
    IsTwoPhaseActions l ↔ ∃ a ≤ l.length,
      l = List.replicate a .test ++ List.replicate (l.length - a) .exec := by
  induction l with
  | nil =>
    simp only [isTwoPhaseActions_nil, List.length_nil, true_iff]
    exact ⟨0, le_rfl, rfl⟩
  | cons x rest ih =>
    cases x with
    | test =>
      simp only [isTwoPhaseActions_cons_test, List.length_cons]
      rw [ih]
      constructor
      · rintro ⟨a, ha, hrest⟩
        refine ⟨a + 1, by omega, ?_⟩
        rw [List.replicate_succ, List.cons_append,
          show rest.length + 1 - (a + 1) = rest.length - a by omega]
        exact congrArg (AlgAction.test :: ·) hrest
      · rintro ⟨a, ha, heq⟩
        cases a with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, Nat.sub_zero,
            List.replicate_succ] at heq
          cases heq
        | succ a' =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
          refine ⟨a', by omega, ?_⟩
          rw [show rest.length - a' = rest.length + 1 - (a' + 1) by omega]
          exact heq
    | exec =>
      simp only [isTwoPhaseActions_cons_exec, List.length_cons]
      constructor
      · intro hnot
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ,
          List.cons.injEq, true_and]
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun y hy => ?_⟩
        cases y with
        | test => exact absurd hy hnot
        | exec => rfl
      · rintro ⟨a, ha, heq⟩
        cases a with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ,
            List.cons.injEq, true_and] at heq
          intro hmem
          rw [heq] at hmem
          simp at hmem
        | succ a' =>
          simp only [List.replicate_succ, List.cons_append] at heq
          cases heq

private theorem twoPhaseStrategy_cmds_eq (n a : ℕ) (ha : a ≤ n) :
    (NonAdaptiveStrategy.ofPostponing (twoPhaseStrategy n a)).cmds =
      List.replicate a .test ++ List.replicate (n - a) .exec := by
  rw [ofPostponing_cmds]
  apply List.ext_getElem
  · simp [ha]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, twoPhaseStrategy_eq]
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi])]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hi]

private theorem cmds_jobCount_append (l₁ l₂ : List NonAdaptiveCmd) :
    cmdJobCount (l₁ ++ l₂) = cmdJobCount l₁ + cmdJobCount l₂ := by
  induction l₁ with
  | nil => simp
  | cons c rest ih => cases c <;> simp [ih] <;> omega

private theorem teActions_append (l₁ l₂ : List NonAdaptiveCmd) :
    cmdTeActions (l₁ ++ l₂) = cmdTeActions l₁ ++ cmdTeActions l₂ := by
  induction l₁ with
  | nil => simp
  | cons c rest ih => cases c <;> simp [ih]

private theorem isPostponing_eq_ofPostponing_twoPhase {n : ℕ} (s : NonAdaptiveStrategy n)
    (hpost : CmdIsPostponing s.cmds) (h2p : CmdIsTwoPhase s.cmds) :
    ∃ a ≤ n, s = NonAdaptiveStrategy.ofPostponing (twoPhaseStrategy n a) := by
  rw [cmdIsPostponing_iff] at hpost
  rw [cmdIsTwoPhase_iff] at h2p
  have hte := (isTwoPhaseActions_iff_replicate (cmdTeActions s.cmds)).mp h2p
  rw [length_cmdTeActions, s.jobCount_eq] at hte
  rcases hte with ⟨a, ha, hte_eq⟩
  refine ⟨a, ha, ?_⟩
  ext1
  rw [twoPhaseStrategy_cmds_eq n a ha]
  have hmap : ∀ l : List NonAdaptiveCmd, NonAdaptiveCmd.execLong ∉ l →
      l = (cmdTeActions l).map fun act => match act with | .test => .test | .exec => .exec := by
    intro l hl
    induction l with
    | nil => simp
    | cons c rest ih =>
      cases c with
      | test =>
        simp only [cmdTeActions_cons_test, List.map_cons, List.cons.injEq, true_and]
        exact ih (fun hm => hl (List.mem_cons_of_mem _ hm))
      | exec =>
        simp only [cmdTeActions_cons_exec, List.map_cons, List.cons.injEq, true_and]
        exact ih (fun hm => hl (List.mem_cons_of_mem _ hm))
      | execLong => exact absurd List.mem_cons_self hl
  rw [hmap s.cmds hpost, hte_eq, List.map_append, List.map_replicate, List.map_replicate]

private theorem nonAdaptive_elim_twoPhase_execLong {n : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hn : 0 < n) (s : NonAdaptiveStrategy n)
    (h2p : CmdIsTwoPhase s.cmds)
    (hopt : ∀ s' : NonAdaptiveStrategy n,
      nonAdaptiveWorstRatio p x s ≤ nonAdaptiveWorstRatio p x s') :
    ∃ s_post : NonAdaptiveStrategy n, CmdIsPostponing s_post.cmds ∧ CmdIsTwoPhase s_post.cmds ∧
      nonAdaptiveWorstRatio p x s_post ≤ nonAdaptiveWorstRatio p x s := by
  suffices h : ∀ m (s : NonAdaptiveStrategy n),
      (s.cmds.filter (· == .execLong)).length = m →
      CmdIsTwoPhase s.cmds →
      (∀ s' : NonAdaptiveStrategy n, nonAdaptiveWorstRatio p x s ≤ nonAdaptiveWorstRatio p x s') →
      ∃ s_post : NonAdaptiveStrategy n, CmdIsPostponing s_post.cmds ∧ CmdIsTwoPhase s_post.cmds ∧
        nonAdaptiveWorstRatio p x s_post ≤ nonAdaptiveWorstRatio p x s by
    exact h _ s rfl h2p hopt
  intro m
  induction m with
  | zero =>
    intro s hm h2p _
    refine ⟨s, ?_, h2p, le_rfl⟩
    rw [cmdIsPostponing_iff]
    intro hmem
    have hpos : 0 < (s.cmds.filter (· == .execLong)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, by decide⟩)
    omega
  | succ m' ih =>
    intro s hm h2p hopt
    have hmem : NonAdaptiveCmd.execLong ∈ s.cmds := by
      have hpos : 0 < (s.cmds.filter (· == .execLong)).length := by omega
      obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hpos
      have ⟨h1, h2⟩ := List.mem_filter.mp hc
      simp only [beq_iff_eq] at h2
      rwa [h2] at h1
    have hsplit : ∃ pref suff, s.cmds = pref ++ .execLong :: suff ∧ .execLong ∉ pref := by
      have hgen : ∀ l : List NonAdaptiveCmd, NonAdaptiveCmd.execLong ∈ l →
          ∃ pref suff, l = pref ++ .execLong :: suff ∧ .execLong ∉ pref := by
        intro l
        induction l with
        | nil => intro hm; cases hm
        | cons c rest ih_l =>
          intro hm
          cases c with
          | execLong => exact ⟨[], rest, rfl, List.not_mem_nil⟩
          | test =>
            have hmem' : NonAdaptiveCmd.execLong ∈ rest := by
              rcases List.mem_cons.mp hm with h | h
              · cases h
              · exact h
            obtain ⟨pref, suff, heq, hnot⟩ := ih_l hmem'
            exact ⟨.test :: pref, suff, by simp [heq], by simp [hnot]⟩
          | exec =>
            have hmem' : NonAdaptiveCmd.execLong ∈ rest := by
              rcases List.mem_cons.mp hm with h | h
              · cases h
              · exact h
            obtain ⟨pref, suff, heq, hnot⟩ := ih_l hmem'
            exact ⟨.exec :: pref, suff, by simp [heq], by simp [hnot]⟩
      exact hgen s.cmds hmem
    obtain ⟨pref, suff, hcmds, hnot_pref⟩ := hsplit
    by_cases htest_pref : NonAdaptiveCmd.test ∉ pref
    · have hd0 : ∀ e vs, evalCmdsExtra x (pref ++ .execLong :: suff) 0 e vs =
          evalCmdsExtra x (pref ++ suff) 0 e vs := by
        clear hcmds hm h2p hopt
        induction pref with
        | nil => intro e vs; simp
        | cons c rest ihp =>
          cases c with
          | test => exact absurd List.mem_cons_self htest_pref
          | execLong => exact absurd List.mem_cons_self hnot_pref
          | exec =>
            intro e vs
            cases vs with
            | nil =>
              simp only [List.cons_append, evalCmdsExtra_exec_nil]
              exact ihp (fun hm => hnot_pref (List.mem_cons_of_mem _ hm))
                (fun hm => htest_pref (List.mem_cons_of_mem _ hm)) e []
            | cons v vs' =>
              cases v <;>
                simp only [List.cons_append, evalCmdsExtra_exec_short, evalCmdsExtra_exec_long] <;>
                exact ihp (fun hm => hnot_pref (List.mem_cons_of_mem _ hm))
                  (fun hm => htest_pref (List.mem_cons_of_mem _ hm)) _ vs'
      let s1 : NonAdaptiveStrategy n :=
        { cmds := pref ++ suff
          jobCount_eq := by
            have := s.jobCount_eq
            rw [hcmds, cmds_jobCount_append, cmdJobCount_cons_execLong] at this
            rw [cmds_jobCount_append]
            exact this }
      have hs1_eq : nonAdaptiveWorstRatio p x s1 = nonAdaptiveWorstRatio p x s := by
        rw [nonAdaptiveWorstRatio_eq, nonAdaptiveWorstRatio_eq]
        refine Finset.sup'_congr Finset.univ_nonempty rfl fun v _ => ?_
        rw [nonAdaptiveRatio_eq, nonAdaptiveRatio_eq, nonAdaptiveAlgCost_eq, nonAdaptiveAlgCost_eq]
        simp only [s1, hcmds, hd0]
      have hm1 : (s1.cmds.filter (· == .execLong)).length = m' := by
        have : (s.cmds.filter (· == .execLong)).length =
            (s1.cmds.filter (· == .execLong)).length + 1 := by
          simp [s1, hcmds, List.filter_append]; omega
        omega
      have h2p1 : CmdIsTwoPhase s1.cmds := by
        rw [cmdIsTwoPhase_iff] at h2p ⊢
        rw [hcmds, teActions_append, cmdTeActions_cons_execLong] at h2p
        simpa [s1, teActions_append] using h2p
      obtain ⟨s_post, hp1, hp2, hle⟩ := ih s1 hm1 h2p1 (fun s' => by rw [hs1_eq]; exact hopt s')
      exact ⟨s_post, hp1, hp2, by linarith [hs1_eq]⟩
    · push Not at htest_pref
      by_cases htest_suff : NonAdaptiveCmd.test ∉ suff
      · have hpush_all : ∀ (t : List NonAdaptiveCmd), NonAdaptiveCmd.test ∉ t →
            ∀ d e vs,
              evalCmdsExtra x (t ++ [.execLong]) d e vs ≤
                evalCmdsExtra x (.execLong :: t) d e vs := by
          intro t ht
          induction t with
          | nil => intro d e vs; exact le_rfl
          | cons c t' iht =>
            cases c with
            | test => exact absurd List.mem_cons_self ht
            | execLong =>
              intro d e vs
              have ht' : NonAdaptiveCmd.test ∉ t' := fun hm => ht (List.mem_cons_of_mem _ hm)
              cases d with
              | zero =>
                conv_lhs => rw [List.cons_append, evalCmdsExtra_execLong_zero]
                conv_rhs => rw [evalCmdsExtra_execLong_zero]
                exact iht ht' 0 e vs
              | succ d' =>
                conv_lhs => rw [List.cons_append, evalCmdsExtra_execLong_succ]
                conv_rhs => rw [evalCmdsExtra_execLong_succ]
                exact iht ht' d' _ vs
            | exec =>
              intro d e vs
              have ht' : NonAdaptiveCmd.test ∉ t' := fun hm => ht (List.mem_cons_of_mem _ hm)
              refine le_trans ?_ (evalCmdsExtra_swap_execLong_exec hx.le t' d e vs)
              cases vs with
              | nil =>
                simp only [List.cons_append, evalCmdsExtra_exec_nil]
                exact iht ht' d e []
              | cons v vs' =>
                cases v <;>
                  simp only [List.cons_append, evalCmdsExtra_exec_short,
                    evalCmdsExtra_exec_long] <;>
                  exact iht ht' d _ vs'
        let s1 : NonAdaptiveStrategy n :=
          { cmds := pref ++ suff
            jobCount_eq := by
              have := s.jobCount_eq
              rw [hcmds, cmds_jobCount_append, cmdJobCount_cons_execLong] at this
              rw [cmds_jobCount_append]
              exact this }
        have hs1_le : nonAdaptiveWorstRatio p x s1 ≤ nonAdaptiveWorstRatio p x s := by
          rw [nonAdaptiveWorstRatio_eq, nonAdaptiveWorstRatio_eq]
          apply Finset.sup'_le
          intro v _
          refine le_trans ?_
            (Finset.le_sup' (fun w => nonAdaptiveRatio p x s w) (Finset.mem_univ v))
          rw [nonAdaptiveRatio_eq, nonAdaptiveRatio_eq,
            nonAdaptiveAlgCost_eq, nonAdaptiveAlgCost_eq]
          apply div_le_div_of_nonneg_right _ (optCost_pos hp hx.le hn v).le
          have hlen_v : ((List.finRange n).map v).length = cmdJobCount pref + cmdJobCount suff := by
            rw [List.length_map, List.length_finRange, ← cmds_jobCount_append]
            exact s1.jobCount_eq.symm
          have h1 : evalCmdsExtra x ((pref ++ suff) ++ [.execLong]) 0 0 ((List.finRange n).map v) =
              evalCmdsExtra x (pref ++ suff) 0 0 ((List.finRange n).map v) :=
            evalCmdsExtra_append_execLong_nil x (pref ++ suff) 0 0 _ (by
              rw [List.length_map, List.length_finRange]; exact s1.jobCount_eq)
          have h2 : evalCmdsExtra x (pref ++ (suff ++ [.execLong])) 0 0 ((List.finRange n).map v) ≤
              evalCmdsExtra x (pref ++ (.execLong :: suff)) 0 0 ((List.finRange n).map v) := by
            exact evalCmdsExtra_congr_suffix pref (suff ++ [NonAdaptiveCmd.execLong])
              (NonAdaptiveCmd.execLong :: suff)
              (fun d e vs _ => hpush_all suff htest_suff d e vs) 0 0 _
              (by rw [cmds_jobCount_append, cmdJobCount_cons_execLong, cmdJobCount_nil, add_zero]
                  exact hlen_v)
          rw [List.append_assoc] at h1
          simp only [s1, hcmds]
          linarith
        have hm1 : (s1.cmds.filter (· == .execLong)).length = m' := by
          have : (s.cmds.filter (· == .execLong)).length =
              (s1.cmds.filter (· == .execLong)).length + 1 := by
            simp [s1, hcmds, List.filter_append]; omega
          omega
        have h2p1 : CmdIsTwoPhase s1.cmds := by
          rw [cmdIsTwoPhase_iff] at h2p ⊢
          rw [hcmds, teActions_append, cmdTeActions_cons_execLong] at h2p
          simpa [s1, teActions_append] using h2p
        obtain ⟨s_post, hp1, hp2, hle⟩ := ih s1 hm1 h2p1 (fun s' => le_trans hs1_le (hopt s'))
        exact ⟨s_post, hp1, hp2, le_trans hle hs1_le⟩
      · push Not at htest_suff
        have hexec_pref : NonAdaptiveCmd.exec ∉ pref := by
          intro hex
          have hex_te : AlgAction.exec ∈ cmdTeActions pref := by
            clear hcmds hm h2p hopt htest_pref htest_suff hnot_pref
            induction pref with
            | nil => cases hex
            | cons c rest ihp =>
              cases c with
              | exec => simp
              | test =>
                simp only [cmdTeActions_cons_test]
                rcases List.mem_cons.mp hex with h | h
                · cases h
                · exact List.mem_cons_of_mem _ (ihp h)
              | execLong =>
                simp only [cmdTeActions_cons_execLong]
                rcases List.mem_cons.mp hex with h | h
                · cases h
                · exact ihp h
          have htest_te : AlgAction.test ∈ cmdTeActions suff := by
            clear hcmds hm h2p hopt htest_pref hnot_pref hex hex_te
            induction suff with
            | nil => cases htest_suff
            | cons c rest ihs =>
              cases c with
              | test => simp
              | exec =>
                simp only [cmdTeActions_cons_exec]
                rcases List.mem_cons.mp htest_suff with h | h
                · cases h
                · exact List.mem_cons_of_mem _ (ihs h)
              | execLong =>
                simp only [cmdTeActions_cons_execLong]
                rcases List.mem_cons.mp htest_suff with h | h
                · cases h
                · exact ihs h
          rw [cmdIsTwoPhase_iff, hcmds, teActions_append, cmdTeActions_cons_execLong] at h2p
          have hcontra : ∀ l₁ l₂ : List AlgAction,
              IsTwoPhaseActions (l₁ ++ l₂) → AlgAction.exec ∈ l₁ → AlgAction.test ∈ l₂ → False := by
            intro l₁ l₂
            induction l₁ with
            | nil => intro _ h _; cases h
            | cons a r ihl =>
              intro htp hm1 hm2
              cases a with
              | test =>
                simp only [List.cons_append, isTwoPhaseActions_cons_test] at htp
                rcases List.mem_cons.mp hm1 with h | h
                · cases h
                · exact ihl htp h hm2
              | exec =>
                simp only [List.cons_append, isTwoPhaseActions_cons_exec] at htp
                exact htp (List.mem_append_right r hm2)
          exact hcontra (cmdTeActions pref) (cmdTeActions suff) h2p hex_te htest_te
        have hpref_ne : pref ≠ [] := by
          intro hnil; rw [hnil] at htest_pref; cases htest_pref
        have hlast_test : pref.getLast hpref_ne = NonAdaptiveCmd.test := by
          have hmem_last : pref.getLast hpref_ne ∈ pref := List.getLast_mem hpref_ne
          cases h : pref.getLast hpref_ne with
          | test => rfl
          | exec => rw [h] at hmem_last; exact absurd hmem_last hexec_pref
          | execLong => rw [h] at hmem_last; exact absurd hmem_last hnot_pref
        set pref' := pref.dropLast
        have hpref_eq : pref = pref' ++ [.test] := by
          rw [← hlast_test]
          exact (List.dropLast_append_getLast hpref_ne).symm
        let s_better : NonAdaptiveStrategy n :=
          { cmds := pref' ++ .exec :: suff
            jobCount_eq := by
              have := s.jobCount_eq
              rw [hcmds, hpref_eq, List.append_assoc, cmds_jobCount_append] at this
              rw [cmds_jobCount_append]
              simpa using this }
        have hlt : nonAdaptiveWorstRatio p x s_better < nonAdaptiveWorstRatio p x s := by
          rw [nonAdaptiveWorstRatio_eq, nonAdaptiveWorstRatio_eq]
          rw [Finset.sup'_lt_iff]
          intro v _
          refine lt_of_lt_of_le ?_
            (Finset.le_sup' (fun w => nonAdaptiveRatio p x s w) (Finset.mem_univ v))
          rw [nonAdaptiveRatio_eq, nonAdaptiveRatio_eq,
            nonAdaptiveAlgCost_eq, nonAdaptiveAlgCost_eq]
          apply div_lt_div_of_pos_right _ (optCost_pos hp hx.le hn v)
          have hlen_v : ((List.finRange n).map v).length =
              cmdJobCount pref' + cmdJobCount (NonAdaptiveCmd.exec :: suff) := by
            rw [List.length_map, List.length_finRange, ← cmds_jobCount_append]
            exact s_better.jobCount_eq.symm
          have hstrict :
              evalCmdsExtra x (pref' ++ (.exec :: suff)) 0 0 ((List.finRange n).map v) <
                evalCmdsExtra x (pref' ++ (.test :: .execLong :: suff)) 0 0
                  ((List.finRange n).map v) := by
            apply evalCmdsExtra_congr_suffix_lt pref' (.exec :: suff) (.test :: .execLong :: suff)
            · intro d e vs hvs
              simp only [cmdJobCount_cons_exec] at hvs
              cases vs with
              | nil => simp at hvs
              | cons v0 vs' =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hvs
                exact evalCmdsExtra_exec_lt_test_execLong hx.le suff d e v0 vs' hvs.symm
            · exact hlen_v
          simp only [s_better, hcmds, hpref_eq, List.append_assoc, List.singleton_append]
          linarith
        exact absurd (hopt s_better) (not_le_of_gt hlt)

/-- Lemma 2 (, `main.tex:588-592`), non-adaptive model:
under Conjecture 1 for the non-adaptive model (`TwoPhaseConjectureNonAdaptive`), there is an
optimal non-adaptive strategy that is postponing and two-phase (`T^a E^{n-a}`), achieving
`nonAdaptiveTwoPhaseOptRatio p x n = nonAdaptivePostponingOptRatio p x n`. -/
theorem lem_postponing_nonAdaptive {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (hconj : TwoPhaseConjectureNonAdaptive) :
    (∃ a : Fin (n + 1), ∀ s : NonAdaptiveStrategy n,
      postponingWorstRatio p x (twoPhaseStrategy n a.val) ≤ nonAdaptiveWorstRatio p x s) ∧
    nonAdaptiveTwoPhaseOptRatio p x n = nonAdaptivePostponingOptRatio p x n := by
  rw [twoPhaseConjectureNonAdaptive_iff] at hconj
  obtain ⟨s, hs2p, hsopt⟩ := hconj p x n hp hx hn
  obtain ⟨s_post, hpost, h2p, hle⟩ :=
    nonAdaptive_elim_twoPhase_execLong hp hx hn s hs2p hsopt
  obtain ⟨a, ha, rfl⟩ := isPostponing_eq_ofPostponing_twoPhase s_post hpost h2p
  have ha_opt : ∀ s' : NonAdaptiveStrategy n,
      postponingWorstRatio p x (twoPhaseStrategy n a) ≤ nonAdaptiveWorstRatio p x s' := by
    intro s'
    rw [← nonAdaptiveWorstRatio_ofPostponing]
    exact le_trans hle (hsopt s')
  refine ⟨⟨⟨a, Nat.lt_succ_of_le ha⟩, ha_opt⟩, ?_⟩
  apply le_antisymm
  · rw [nonAdaptiveTwoPhaseOptRatio_eq, nonAdaptivePostponingOptRatio_eq]
    apply Finset.le_inf'
    intro u _
    refine le_trans (Finset.inf'_le (fun b : Fin (n + 1) =>
      postponingWorstRatio p x (twoPhaseStrategy n b.val))
      (Finset.mem_univ ⟨a, Nat.lt_succ_of_le ha⟩)) ?_
    have h := ha_opt (.ofPostponing u)
    rwa [nonAdaptiveWorstRatio_ofPostponing] at h
  · rw [nonAdaptivePostponingOptRatio_eq, nonAdaptiveTwoPhaseOptRatio_eq]
    apply Finset.le_inf'
    intro b _
    exact Finset.inf'_le (fun u : Fin n → AlgAction => postponingWorstRatio p x u)
      (Finset.mem_univ (twoPhaseStrategy n b.val))

/-! ### Lemma 3 (, `main.tex:653-667`) -/

/-- Lemma 3 (, `main.tex:653-655`), adaptive model:
at any reachable node `(c, d, e, 1)` with a single untested job remaining, executing that job
untested strictly dominates testing it (`valE < valT`, so `ratio = ratio' = valE`), and making
the last job short is an optimal adversarial response (`leafRatio(c + 1, d, e) ≥
leafRatio(c, d, e + x * (1 + d))`, strictly when `e > 0`). -/
theorem lem_suffix_Ep_adaptive {p x : ℝ} (hp : 0 < p) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {c d : ℕ} {e : ℝ} (hreach : ReachableNode x n c d e 1) :
    let valT := max (ratio p x n (c + 1) d (e + ((1 + d : ℕ) : ℝ)) 0)
                    (ratio p x n c (d + 1) (e + ((1 + d : ℕ) : ℝ)) 0)
    let valE := max (ratio p x n (c + 1) d e 0)
                    (ratio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) 0)
    valE < valT ∧
    ratio p x n c d e 1 = valE ∧
    ratio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) 0 ≤ ratio p x n (c + 1) d e 0 ∧
    (0 < e → ratio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) 0 < ratio p x n (c + 1) d e 0) := by
  dsimp only
  have hpost : ratio p x n c d e 1 = ratio' p x n c d e 1 :=
    lem_postponing_adaptive hp hx hn 1 d c e hreach
  have hsum : c + d + 1 ≤ n := hreach.sum_le
  have hnc : n - c = n - (c + 1) + 1 := by omega
  have hopt_diff :
      optCostOfLong p x n (n - c) =
        optCostOfLong p x n (n - (c + 1)) + x * ((n - c : ℕ) : ℝ) := by
    rw [optCostOfLong_eq, optCostOfLong_eq, hnc]; push_cast; ring
  have halg_diff :
      baseCost p n + e + x * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) + 1) / 2 =
        (baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2) +
          x * ((d + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hle_ep_ex :
      leafRatio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) ≤ leafRatio p x n (c + 1) d e := by
    rw [leafRatio_execLong_eq_succ_d, leafRatio_eq, leafRatio_eq, hopt_diff, halg_diff]
    exact div_le_div_of_sub_le (optCostOfLong_pos hp hx.le hn (n - (c + 1)))
      (reachableNode_leaf_excess_le hx.le hreach) (by positivity)
      (by have : ((d + 1 : ℕ) : ℝ) ≤ ((n - c : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith)
  have hlt_ep_ex : 0 < e →
      leafRatio p x n c d (e + x * ((1 + d : ℕ) : ℝ)) < leafRatio p x n (c + 1) d e := by
    intro he
    rw [leafRatio_execLong_eq_succ_d, leafRatio_eq, leafRatio_eq, hopt_diff, halg_diff]
    exact div_lt_div_of_sub_le (optCostOfLong_pos hp hx.le hn (n - (c + 1)))
      (reachableNode_leaf_excess_lt hx hreach he) (by positivity)
      (by have : ((d + 1 : ℕ) : ℝ) ≤ ((n - c : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); nlinarith)
  have hvalE_lt_valT :
      max (leafRatio p x n (c + 1) d e) (leafRatio p x n c d (e + x * ((1 + d : ℕ) : ℝ))) <
      max (leafRatio p x n (c + 1) d (e + ((1 + d : ℕ) : ℝ)))
          (leafRatio p x n c (d + 1) (e + ((1 + d : ℕ) : ℝ))) := by
    rw [max_eq_left hle_ep_ex]
    refine lt_max_of_lt_left ?_
    apply leafRatio_strictMono_e hp hx.le hn
    have hpos : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  simp only [ratio_zero]
  refine ⟨hvalE_lt_valT, ?_, hle_ep_ex, hlt_ep_ex⟩
  rw [hpost, ratio'_succ, ratio'_zero, ratio'_zero, ratio'_zero, ratio'_zero]
  have h01 : (0 + 1 + d : ℕ) = 1 + d := by omega
  rw [h01, min_eq_right hvalE_lt_valT.le]

/-- Lemma 3 (, `main.tex:653-655`), non-adaptive model:
for any postponing non-adaptive strategy `u : Fin (n + 1) → AlgAction` that tests the last job,
replacing the last action by `exec` strictly reduces the algorithm cost and competitive ratio
on every adversary profile `v`, so no optimal postponing strategy tests the last job. -/
theorem lem_suffix_Ep_nonAdaptive {n : ℕ} {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    (u : Fin (n + 1) → AlgAction) (hlast : u (Fin.last n) = .test) :
    let u' : Fin (n + 1) → AlgAction := Function.update u (Fin.last n) .exec
    (∀ v : Fin (n + 1) → JobType, competitiveRatio p x u' v < competitiveRatio p x u v) ∧
    postponingWorstRatio p x u' < postponingWorstRatio p x u := by
  dsimp only
  set u' : Fin (n + 1) → AlgAction := Function.update u (Fin.last n) .exec
  have hpoint : ∀ v : Fin (n + 1) → JobType,
      competitiveRatio p x u' v < competitiveRatio p x u v := by
    intro v
    rw [competitiveRatio_eq, competitiveRatio_eq]
    apply div_lt_div_of_pos_right _ (optCost_pos hp hx (Nat.succ_pos n) v)
    rw [← nonAdaptiveAlgCost_ofPostponing, ← nonAdaptiveAlgCost_ofPostponing]
    rw [nonAdaptiveAlgCost_eq, nonAdaptiveAlgCost_eq]
    let toCmd (a : AlgAction) : NonAdaptiveCmd :=
      match a with | .test => .test | .exec => .exec
    have hcmds_eq (w : Fin (n + 1) → AlgAction) :
        (NonAdaptiveStrategy.ofPostponing w).cmds = (List.finRange (n + 1)).map (toCmd ∘ w) := by
      rw [ofPostponing_cmds]
      apply List.map_congr_left
      intro j _
      cases h : w j <;> simp [toCmd, h]
    rw [hcmds_eq u', hcmds_eq u]
    have hfr : List.finRange (n + 1) =
        (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_finRange]
        by_cases hi : i < n
        · rw [List.getElem_append_left (by simp [hi])]
          simp
        · have hieq : i = n := by simp at h1; omega
          subst hieq
          rw [List.getElem_append_right (by simp)]
          simp [Fin.last]
    have hmap_pref :
        ((List.finRange n).map Fin.castSucc).map (toCmd ∘ u') =
        ((List.finRange n).map Fin.castSucc).map (toCmd ∘ u) := by
      apply List.map_congr_left
      intro j hj
      rw [List.mem_map] at hj
      rcases hj with ⟨k, _, rfl⟩
      simp [u', Fin.castSucc_ne_last]
    set pref := ((List.finRange n).map Fin.castSucc).map (toCmd ∘ u)
    have hfr_u' : (List.finRange (n + 1)).map (toCmd ∘ u') = pref ++ [.exec] := by
      rw [hfr, List.map_append, List.map_singleton, hmap_pref]
      simp only [Function.comp_apply, u', Function.update_self, toCmd]
    have hfr_u : (List.finRange (n + 1)).map (toCmd ∘ u) = pref ++ [.test] := by
      rw [hfr, List.map_append, List.map_singleton]
      simp only [Function.comp_apply, hlast]
      rfl
    rw [hfr_u', hfr_u]
    have hpref_cnt : cmdJobCount pref = n := by
      have h : ∀ l : List (Fin (n + 1)), cmdJobCount (l.map (toCmd ∘ u)) = l.length := by
        intro l; induction l with
        | nil => simp
        | cons a r ih => cases h : u a <;> simp [toCmd, h, ih]
      rw [show pref = ((List.finRange n).map Fin.castSucc).map (toCmd ∘ u) from rfl, h]
      simp
    have hlen_v : ((List.finRange (n + 1)).map v).length =
        cmdJobCount pref + cmdJobCount [NonAdaptiveCmd.exec] := by
      simp [hpref_cnt]
    have hstrict : evalCmdsExtra x (pref ++ [.exec]) 0 0 ((List.finRange (n + 1)).map v) <
        evalCmdsExtra x (pref ++ [.test]) 0 0 ((List.finRange (n + 1)).map v) := by
      apply evalCmdsExtra_congr_suffix_lt pref [.exec] [.test]
      · intro d e vs hvs
        simp only [cmdJobCount_cons_exec, cmdJobCount_nil, zero_add] at hvs
        cases vs with
        | nil => simp at hvs
        | cons v0 vs' =>
          have hnil : vs' = [] := by
            simp only [List.length_cons] at hvs
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          cases v0 with
          | short =>
            simp only [evalCmdsExtra_exec_short, evalCmdsExtra_test_short, evalCmdsExtra_nil,
              List.length_nil, zero_add]
            have hpos : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            linarith
          | long =>
            simp only [evalCmdsExtra_exec_long, evalCmdsExtra_test_long, evalCmdsExtra_nil,
              List.length_nil, zero_add]
            have hpos : (0 : ℝ) < ((1 + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            push_cast
            linarith
      · exact hlen_v
    linarith
  refine ⟨hpoint, ?_⟩
  rw [postponingWorstRatio_eq, postponingWorstRatio_eq]
  rw [Finset.sup'_lt_iff]
  intro v _
  exact lt_of_lt_of_le (hpoint v)
    (Finset.le_sup' (fun w => competitiveRatio p x u w) (Finset.mem_univ v))

end Papers.arxiv_2005_03394
