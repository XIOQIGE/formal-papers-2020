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
public import Papers.arxiv_2005_03394.Dominance
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Non-Adaptive Algorithms (Section 5)

This module formalizes Section 5 (*Non adaptive algorithms*, `main.tex:669-768`) of
*Scheduling with a processing time oracle* (`arXiv:2005.03394`):

## Main definitions

* `canonicalAdv`: canonical adversary response `(Tx)^d (Tp)^{a-d} (Ex)^{f-d} (Ep)^{n-a+d-f}`.
* `nonAdaptiveBlockAlg`, `nonAdaptiveBlockRatio`: exact closed-form cost and competitive ratio of
  `twoPhaseStrategy n a` against `canonicalAdv n a d f`.
* `optTestedLong`: constant-time exact integer maximizer `d*` of `nonAdaptiveBlockAlg` over
  `max(0, f - (n - a)) ≤ d ≤ min(a, f)`.
* `optimalNonAdaptiveAlg`: `Cslib.Algorithms.Lean.TimeM ℕ` algorithm computing the optimal
  two-phase non-adaptive strategy `a*` and equilibrium schedule `(a*, d*, f*)` in `O(n²)` time
  (unit-cost real-RAM model).

## Main results

* `lem_nonAdaptive_adversary_form` (Section 5 Lemma, `main.tex:681-684`): the adversarial best
  response to any two-phase strategy `T^a E^{n-a}` has the form `(Tx)^* (Tp)^* (Ex)^* (Ep)^*`.
* `thm_nonAdaptive_polytime` and `thm_nonAdaptive_time_isBigO` (Theorem 1, `main.tex:703-706`):
  `optimalNonAdaptiveAlg` computes the optimal two-phase non-adaptive strategy and equilibrium
  schedule in `O(n²)` time, and under `TwoPhaseConjectureNonAdaptive` solves the full
  non-adaptive model.
* `paper_nonAdaptive_alg_formula_discrepancy` and `paper_algo2_min_over_f_discrepancy`:
  formalization-note witnesses documenting the spurious `+ d(d+1)/2` term in `main.tex:721` and
  the `min`-over-`f` loop in Algorithm 2 (`main.tex:752-761`).
-/

public section

namespace Papers.arxiv_2005_03394

open Cslib.Algorithms.Lean

/-! ### Canonical Block Adversary & Adjacent Exchange Lemma (Section 5 Lemma, `main.tex:681-694`) -/

/-- Canonical adversary strategy for parameters `(n, a, d, f)` with `d ≤ a ≤ n`, `d ≤ f`, and
`f - d ≤ n - a`: the first `d` tested jobs are long (`Tx`), the remaining `a - d` tested jobs are
short (`Tp`), the first `f - d` untested jobs are long (`Ex`), and the remaining `n - a - (f - d)`
untested jobs are short (`Ep`). -/
def canonicalAdv (n a d f : ℕ) : Fin n → JobType :=
  fun j =>
    if j.val < d then .long
    else if j.val < a then .short
    else if j.val < a + (f - d) then .long
    else .short

/-- Number of long jobs in a `List JobType`. -/
def listLongCount (vs : List JobType) : ℕ :=
  (vs.filter (· == .long)).length

private theorem listLongCount_append (v₁ v₂ : List JobType) :
    listLongCount (v₁ ++ v₂) = listLongCount v₁ + listLongCount v₂ := by
  simp [listLongCount, List.filter_append]

private theorem listLongCount_replicate_long (k : ℕ) :
    listLongCount (List.replicate k .long) = k := by
  induction k with
  | zero => simp [listLongCount]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [listLongCount]

private theorem listLongCount_replicate_short (k : ℕ) :
    listLongCount (List.replicate k .short) = 0 := by
  induction k with
  | zero => simp [listLongCount]
  | succ k ih =>
    rw [List.replicate_succ]
    simp [listLongCount]

private theorem listLongCount_le_length (vs : List JobType) : listLongCount vs ≤ vs.length := by
  unfold listLongCount
  exact List.length_filter_le _ _

private theorem listLongCount_map_finRange {n : ℕ} (v : Fin n → JobType) :
    listLongCount ((List.finRange n).map v) = longCount v := by
  unfold listLongCount
  rw [longCount_eq, List.filter_map]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hnd : ((List.finRange n).filter ((fun x => x == JobType.long) ∘ v)).Nodup :=
    hnodup.filter _
  rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp

/-- Adjacent exchange in the testing phase (`Tp Tx → Tx Tp`, `main.tex:692-693`):
swapping a tested short job followed by a tested long job increases `ALG` by `+1`. -/
theorem evalCmdsExtra_swap_Tp_Tx (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.test :: .test :: rest) d e (.short :: .long :: vs) + 1 =
      evalCmdsExtra x (.test :: .test :: rest) d e (.long :: .short :: vs) := by
  simp only [evalCmdsExtra_test_short, evalCmdsExtra_test_long, List.length_cons]
  rw [← evalCmdsExtra_add_e]
  congr 1
  push_cast
  ring

/-- Adjacent exchange in the execution phase (`Ep Ex → Ex Ep`, `main.tex:692`):
swapping an untested short job followed by an untested long job increases `ALG` by `+x`. -/
theorem evalCmdsExtra_swap_Ep_Ex (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.exec :: .exec :: rest) d e (.short :: .long :: vs) + x =
      evalCmdsExtra x (.exec :: .exec :: rest) d e (.long :: .short :: vs) := by
  simp only [evalCmdsExtra_exec_short, evalCmdsExtra_exec_long, List.length_cons]
  rw [← evalCmdsExtra_add_e]
  congr 1
  push_cast
  ring

private theorem evalCmdsExtra_test_block_le (x : ℝ) (rest : List NonAdaptiveCmd)
    (vs_t vs_r : List JobType) :
    ∀ (d : ℕ) (e : ℝ),
    evalCmdsExtra x (List.replicate vs_t.length .test ++ rest) d e (vs_t ++ vs_r) ≤
      evalCmdsExtra x (List.replicate vs_t.length .test ++ rest) d e
        ((List.replicate (listLongCount vs_t) .long ++
          List.replicate (vs_t.length - listLongCount vs_t) .short) ++ vs_r) := by
  induction vs_t with
  | nil =>
    intro d e
    simp [listLongCount]
  | cons v t ih =>
    intro d e
    cases v with
    | long =>
      have hcnt : listLongCount (JobType.long :: t) = listLongCount t + 1 := by
        simp [listLongCount]
      have hlen : t.length + 1 - (listLongCount t + 1) = t.length - listLongCount t := by omega
      rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append]
      rw [hcnt, hlen, List.replicate_succ, List.cons_append, List.cons_append]
      simp only [evalCmdsExtra_test_long, List.length_append, List.length_replicate]
      have hlen_eq : listLongCount t + (t.length - listLongCount t) = t.length := by
        have := listLongCount_le_length t; omega
      rw [hlen_eq]
      exact ih (d + 1) _
    | short =>
      have hcnt : listLongCount (JobType.short :: t) = listLongCount t := by
        simp [listLongCount]
      have hsub : t.length + 1 - listLongCount t = (t.length - listLongCount t) + 1 := by
        have := listLongCount_le_length t; omega
      rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append]
      have hstep1 :
          evalCmdsExtra x (.test :: (List.replicate t.length .test ++ rest)) d e
            (.short :: (t ++ vs_r)) ≤
          evalCmdsExtra x (.test :: (List.replicate t.length .test ++ rest)) d e
            (.short :: ((List.replicate (listLongCount t) .long ++
              List.replicate (t.length - listLongCount t) .short) ++ vs_r)) := by
        simp only [evalCmdsExtra_test_short, List.length_append, List.length_replicate]
        have hlen_eq : listLongCount t + (t.length - listLongCount t) = t.length := by
          have := listLongCount_le_length t; omega
        rw [hlen_eq]
        exact ih d _
      refine le_trans hstep1 ?_
      rw [hcnt, hsub]
      set k := listLongCount t
      set s := t.length - k
      have hkt : k + s = t.length := by
        have hle := listLongCount_le_length t
        omega
      rw [← hkt]
      have hbubble : ∀ (m : ℕ) (tail : List JobType) (cmd_tail : List NonAdaptiveCmd)
          (d0 : ℕ) (e0 : ℝ),
          evalCmdsExtra x (List.replicate (m + 1) .test ++ cmd_tail) d0 e0
            (.short :: (List.replicate m .long ++ tail)) ≤
          evalCmdsExtra x (List.replicate (m + 1) .test ++ cmd_tail) d0 e0
            (List.replicate m .long ++ (.short :: tail)) := by
        intro m
        induction m with
        | zero => intro tail cmd_tail d0 e0; simp
        | succ m' ihm =>
          intro tail cmd_tail d0 e0
          have hrep1 : List.replicate (m' + 1 + 1) NonAdaptiveCmd.test ++ cmd_tail =
              .test :: .test :: (List.replicate m' .test ++ cmd_tail) := by
            rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
          have hrep2 : List.replicate (m' + 1) JobType.long = .long :: List.replicate m' .long :=
            List.replicate_succ
          rw [hrep1, hrep2, List.cons_append]
          have hswap :
              evalCmdsExtra x (.test :: .test :: (List.replicate m' .test ++ cmd_tail)) d0 e0
                (.short :: .long :: (List.replicate m' .long ++ tail)) ≤
              evalCmdsExtra x (.test :: .test :: (List.replicate m' .test ++ cmd_tail)) d0 e0
                (.long :: .short :: (List.replicate m' .long ++ tail)) := by
            have := evalCmdsExtra_swap_Tp_Tx x (List.replicate m' .test ++ cmd_tail) d0 e0
              (List.replicate m' .long ++ tail)
            linarith
          refine le_trans hswap ?_
          simp only [List.cons_append, evalCmdsExtra_test_long]
          have hlen_l : (JobType.short :: (List.replicate m' JobType.long ++ tail)).length =
              (List.replicate m' JobType.long ++ (JobType.short :: tail)).length := by
            simp; omega
          rw [← hlen_l]
          have hrep3 : .test :: (List.replicate m' NonAdaptiveCmd.test ++ cmd_tail) =
              List.replicate (m' + 1) .test ++ cmd_tail := by
            rw [List.replicate_succ, List.cons_append]
          rw [hrep3]
          exact ihm tail cmd_tail (d0 + 1) _
      have h1 : List.replicate (k + s) NonAdaptiveCmd.test ++ rest =
          List.replicate k .test ++ (List.replicate s .test ++ rest) := by
        rw [List.replicate_add, List.append_assoc]
      have h2 : .test :: (List.replicate (k + s) NonAdaptiveCmd.test ++ rest) =
          List.replicate (k + 1) .test ++ (List.replicate s .test ++ rest) := by
        rw [h1, List.replicate_succ, List.cons_append]
      rw [h2, List.append_assoc]
      refine le_trans (hbubble k (List.replicate s .short ++ vs_r)
        (List.replicate s .test ++ rest) d e) ?_
      have hrep_s : List.replicate (s + 1) JobType.short = .short :: List.replicate s .short :=
        List.replicate_succ
      rw [List.append_assoc, hrep_s, List.cons_append]

private theorem evalCmdsExtra_exec_block_le {x : ℝ} (hx : 0 ≤ x) (vs_e : List JobType) :
    ∀ (d : ℕ) (e : ℝ),
    evalCmdsExtra x (List.replicate vs_e.length .exec) d e vs_e ≤
      evalCmdsExtra x (List.replicate vs_e.length .exec) d e
        (List.replicate (listLongCount vs_e) .long ++
          List.replicate (vs_e.length - listLongCount vs_e) .short) := by
  induction vs_e with
  | nil =>
    intro d e
    simp [listLongCount]
  | cons v t ih =>
    intro d e
    cases v with
    | long =>
      have hcnt : listLongCount (JobType.long :: t) = listLongCount t + 1 := by
        simp [listLongCount]
      have hlen : t.length + 1 - (listLongCount t + 1) = t.length - listLongCount t := by omega
      rw [List.length_cons, List.replicate_succ, hcnt, hlen, List.replicate_succ, List.cons_append]
      simp only [evalCmdsExtra_exec_long, List.length_append, List.length_replicate]
      have hlen_eq : listLongCount t + (t.length - listLongCount t) = t.length := by
        have := listLongCount_le_length t; omega
      rw [hlen_eq]
      exact ih d _
    | short =>
      have hcnt : listLongCount (JobType.short :: t) = listLongCount t := by
        simp [listLongCount]
      have hsub : t.length + 1 - listLongCount t = (t.length - listLongCount t) + 1 := by
        have := listLongCount_le_length t; omega
      rw [List.length_cons, List.replicate_succ]
      have hstep1 :
          evalCmdsExtra x (.exec :: List.replicate t.length .exec) d e (.short :: t) ≤
          evalCmdsExtra x (.exec :: List.replicate t.length .exec) d e
            (.short :: (List.replicate (listLongCount t) .long ++
              List.replicate (t.length - listLongCount t) .short)) := by
        simp only [evalCmdsExtra_exec_short]
        exact ih d e
      refine le_trans hstep1 ?_
      rw [hcnt, hsub]
      set k := listLongCount t
      set s := t.length - k
      have hkt : k + s = t.length := by
        have hle := listLongCount_le_length t
        omega
      rw [← hkt]
      have hbubble : ∀ (m : ℕ) (tail : List JobType) (cmd_tail : List NonAdaptiveCmd)
          (d0 : ℕ) (e0 : ℝ),
          evalCmdsExtra x (List.replicate (m + 1) .exec ++ cmd_tail) d0 e0
            (.short :: (List.replicate m .long ++ tail)) ≤
          evalCmdsExtra x (List.replicate (m + 1) .exec ++ cmd_tail) d0 e0
            (List.replicate m .long ++ (.short :: tail)) := by
        intro m
        induction m with
        | zero => intro tail cmd_tail d0 e0; simp
        | succ m' ihm =>
          intro tail cmd_tail d0 e0
          have hrep1 : List.replicate (m' + 1 + 1) NonAdaptiveCmd.exec ++ cmd_tail =
              .exec :: .exec :: (List.replicate m' .exec ++ cmd_tail) := by
            rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
          have hrep2 : List.replicate (m' + 1) JobType.long = .long :: List.replicate m' .long :=
            List.replicate_succ
          rw [hrep1, hrep2, List.cons_append]
          have hswap :
              evalCmdsExtra x (.exec :: .exec :: (List.replicate m' .exec ++ cmd_tail)) d0 e0
                (.short :: .long :: (List.replicate m' .long ++ tail)) ≤
              evalCmdsExtra x (.exec :: .exec :: (List.replicate m' .exec ++ cmd_tail)) d0 e0
                (.long :: .short :: (List.replicate m' .long ++ tail)) := by
            have := evalCmdsExtra_swap_Ep_Ex x (List.replicate m' .exec ++ cmd_tail) d0 e0
              (List.replicate m' .long ++ tail)
            linarith
          refine le_trans hswap ?_
          simp only [List.cons_append, evalCmdsExtra_exec_long]
          have hlen_l : (JobType.short :: (List.replicate m' JobType.long ++ tail)).length =
              (List.replicate m' JobType.long ++ (JobType.short :: tail)).length := by
            simp; omega
          rw [← hlen_l]
          have hrep3 : .exec :: (List.replicate m' NonAdaptiveCmd.exec ++ cmd_tail) =
              List.replicate (m' + 1) .exec ++ cmd_tail := by
            rw [List.replicate_succ, List.cons_append]
          rw [hrep3]
          exact ihm tail cmd_tail d0 _
      have h2 : .exec :: List.replicate (k + s) NonAdaptiveCmd.exec =
          List.replicate (k + 1) .exec ++ List.replicate s .exec := by
        rw [List.replicate_add, List.replicate_succ, List.cons_append]
      rw [h2]
      refine le_trans (hbubble k (List.replicate s .short) (List.replicate s .exec) d e) ?_
      have hrep_s : List.replicate (s + 1) JobType.short = .short :: List.replicate s .short :=
        List.replicate_succ
      rw [hrep_s]

private theorem map_canonicalAdv_eq (n a d f : ℕ) (ha : a ≤ n) (hda : d ≤ a) (hdf : d ≤ f)
    (hfd : f - d ≤ n - a) :
    (List.finRange n).map (canonicalAdv n a d f) =
      (List.replicate d .long ++ List.replicate (a - d) .short) ++
        (List.replicate (f - d) .long ++ List.replicate (n - a - (f - d)) .short) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, canonicalAdv]
    by_cases hlt1 : i < d
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hlt1])]
      simp [hlt1]
    · by_cases hlt2 : i < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [hlt1, hlt2]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hlt3 : i < a + (f - d)
        · rw [List.getElem_append_left (by simp; omega)]
          simp [hlt1, hlt2, hlt3]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [hlt1, hlt2, hlt3]

/-- The canonical adversary `canonicalAdv n a d f` has exactly `f` long jobs. -/
theorem longCount_canonicalAdv (n a d f : ℕ) (ha : a ≤ n) (hda : d ≤ a) (hdf : d ≤ f)
    (hfd : f - d ≤ n - a) :
    longCount (canonicalAdv n a d f) = f := by
  rw [← listLongCount_map_finRange, map_canonicalAdv_eq n a d f ha hda hdf hfd]
  simp only [listLongCount_append, listLongCount_replicate_long, listLongCount_replicate_short]
  omega

private theorem twoPhaseStrategy_cmds_eq_local (n a : ℕ) (ha : a ≤ n) :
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

private theorem evalCmdsExtra_test_then_exec_le {x : ℝ} (hx : 0 ≤ x)
    (a b : ℕ) (vs_t vs_e : List JobType) (ht : vs_t.length = a) (he : vs_e.length = b) :
    evalCmdsExtra x (List.replicate a .test ++ List.replicate b .exec) 0 0 (vs_t ++ vs_e) ≤
      evalCmdsExtra x (List.replicate a .test ++ List.replicate b .exec) 0 0
        ((List.replicate (listLongCount vs_t) .long ++
          List.replicate (a - listLongCount vs_t) .short) ++
         (List.replicate (listLongCount vs_e) .long ++
          List.replicate (b - listLongCount vs_e) .short)) := by
  subst ht; subst he
  refine le_trans
    (evalCmdsExtra_test_block_le x (List.replicate vs_e.length .exec) vs_t vs_e 0 0) ?_
  set l_t := List.replicate (listLongCount vs_t) JobType.long ++
    List.replicate (vs_t.length - listLongCount vs_t) JobType.short
  have hlt_len : l_t.length = vs_t.length := by
    simp [l_t, listLongCount_le_length vs_t]
  have hprefix : ∀ (p_l : List JobType) (d : ℕ) (e : ℝ),
      evalCmdsExtra x (List.replicate p_l.length .test ++ List.replicate vs_e.length .exec) d e
        (p_l ++ vs_e) ≤
      evalCmdsExtra x (List.replicate p_l.length .test ++ List.replicate vs_e.length .exec) d e
        (p_l ++ (List.replicate (listLongCount vs_e) .long ++
          List.replicate (vs_e.length - listLongCount vs_e) .short)) := by
    intro p_l
    induction p_l with
    | nil =>
      intro d e
      simp only [List.length_nil, List.replicate_zero, List.nil_append]
      exact evalCmdsExtra_exec_block_le hx vs_e d e
    | cons v r ihr =>
      intro d e
      rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons_append]
      have hlen_e : (List.replicate (listLongCount vs_e) JobType.long ++
          List.replicate (vs_e.length - listLongCount vs_e) JobType.short).length =
          vs_e.length := by
        simp [listLongCount_le_length vs_e]
      cases v <;>
        simp only [evalCmdsExtra_test_short, evalCmdsExtra_test_long, List.length_append, hlen_e]
      · exact ihr d _
      · exact ihr (d + 1) _
  rw [← hlt_len]
  exact hprefix l_t 0 0

/-- Section 5 Lemma (`main.tex:681-684`): the adversarial best response to any two-phase
non-adaptive strategy `T^a E^{n-a}` (`0 ≤ a ≤ n`) has the canonical form
`(Tx)^d (Tp)^{a-d} (Ex)^{f-d} (Ep)^{n-a+d-f}` with `d ≤ a`, `d ≤ f`, and `f - d ≤ n - a`. -/
theorem lem_nonAdaptive_adversary_form {n a : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n) (ha : a ≤ n) (v : Fin n → JobType) :
    ∃ d f : ℕ, d ≤ a ∧ d ≤ f ∧ f ≤ n ∧ f - d ≤ n - a ∧ f = longCount v ∧
      competitiveRatio p x (twoPhaseStrategy n a) v ≤
        competitiveRatio p x (twoPhaseStrategy n a) (canonicalAdv n a d f) := by
  set vs := (List.finRange n).map v
  have hvs_len : vs.length = n := by simp [vs]
  set vs_t := vs.take a
  set vs_e := vs.drop a
  have hsplit : vs = vs_t ++ vs_e := (List.take_append_drop a vs).symm
  have ht_len : vs_t.length = a := by simp [vs_t, hvs_len, ha]
  have he_len : vs_e.length = n - a := by simp [vs_e, hvs_len]
  set d := listLongCount vs_t
  set b := listLongCount vs_e
  set f := d + b
  have hda : d ≤ a := by rw [← ht_len]; exact listLongCount_le_length vs_t
  have hbn : b ≤ n - a := by rw [← he_len]; exact listLongCount_le_length vs_e
  have hdf : d ≤ f := Nat.le_add_right d b
  have hfd : f - d ≤ n - a := by omega
  have hfn : f ≤ n := by omega
  have hf_eq : f = longCount v := by
    rw [← listLongCount_map_finRange]
    change d + b = listLongCount vs
    rw [hsplit, listLongCount_append]
  refine ⟨d, f, hda, hdf, hfn, hfd, hf_eq, ?_⟩
  rw [competitiveRatio_eq, competitiveRatio_eq]
  have hopt_eq : optCost p x (canonicalAdv n a d f) = optCost p x v := by
    rw [optCost_eq, optCost_eq, longCount_canonicalAdv n a d f ha hda hdf hfd, hf_eq]
  rw [hopt_eq]
  apply div_le_div_of_nonneg_right _ (optCost_pos hp hx hn v).le
  rw [← nonAdaptiveAlgCost_ofPostponing, ← nonAdaptiveAlgCost_ofPostponing]
  rw [nonAdaptiveAlgCost_eq, nonAdaptiveAlgCost_eq, twoPhaseStrategy_cmds_eq_local n a ha]
  have hcanon_map := map_canonicalAdv_eq n a d f ha hda hdf hfd
  rw [hcanon_map]
  have hbf : f - d = b := by omega
  rw [hbf]
  have hle := evalCmdsExtra_test_then_exec_le hx a (n - a) vs_t vs_e ht_len he_len
  change baseCost p n + evalCmdsExtra x (List.replicate a .test ++ List.replicate (n - a) .exec)
      0 0 vs ≤ _
  rw [hsplit]
  linarith

/-! ### Exact Closed Form `ALG(d)` & Constant-Time Maximizer `d*` (Theorem 1, `main.tex:703-768`) -/

/-- Exact algorithm cost `ALG(n, a, d, f)` of `twoPhaseStrategy n a` against
`canonicalAdv n a d f` (correcting the spurious `+ d(d+1)/2` term in `main.tex:721`). -/
noncomputable def nonAdaptiveBlockAlg (p x : ℝ) (n a d f : ℕ) : ℝ :=
  baseCost p n
    + (d : ℝ) * (n : ℝ)
    + ((a : ℝ) - (d : ℝ)) * (2 * (n : ℝ) - ((a : ℝ) - (d : ℝ)) + 1) / 2
    + x * ((f : ℝ) - (d : ℝ)) *
        (2 * ((n : ℝ) - (a : ℝ) + (d : ℝ)) - ((f : ℝ) - (d : ℝ)) + 1) / 2
    + x * (d : ℝ) * ((d : ℝ) + 1) / 2

/-- Competitive ratio `ALG(n, a, d, f) / OPT(n, f)` of `twoPhaseStrategy n a` against
`canonicalAdv n a d f`. -/
noncomputable def nonAdaptiveBlockRatio (p x : ℝ) (n a d f : ℕ) : ℝ :=
  nonAdaptiveBlockAlg p x n a d f / optCostOfLong p x n f

/-- Defining formula for `nonAdaptiveBlockAlg`. -/
theorem nonAdaptiveBlockAlg_eq (p x : ℝ) (n a d f : ℕ) :
    nonAdaptiveBlockAlg p x n a d f =
      baseCost p n
        + (d : ℝ) * (n : ℝ)
        + ((a : ℝ) - (d : ℝ)) * (2 * (n : ℝ) - ((a : ℝ) - (d : ℝ)) + 1) / 2
        + x * ((f : ℝ) - (d : ℝ)) *
            (2 * ((n : ℝ) - (a : ℝ) + (d : ℝ)) - ((f : ℝ) - (d : ℝ)) + 1) / 2
        + x * (d : ℝ) * ((d : ℝ) + 1) / 2 := by rfl

/-- Defining formula for `nonAdaptiveBlockRatio`. -/
theorem nonAdaptiveBlockRatio_eq (p x : ℝ) (n a d f : ℕ) :
    nonAdaptiveBlockRatio p x n a d f =
      nonAdaptiveBlockAlg p x n a d f / optCostOfLong p x n f := by rfl

private theorem evalCmdsExtra_replicate_Tx (x : ℝ) (k : ℕ) (rest : List NonAdaptiveCmd)
    (d : ℕ) (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x (List.replicate k .test ++ rest) d e (List.replicate k .long ++ vs) =
      evalCmdsExtra x rest (d + k) (e + (k : ℝ) * ((vs.length + k + d : ℕ) : ℝ)) vs := by
  induction k generalizing d e with
  | zero => simp
  | succ k' ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    simp only [evalCmdsExtra_test_long, List.length_append, List.length_replicate]
    rw [ih (d + 1)]
    congr 1
    · omega
    · push_cast; ring

private theorem evalCmdsExtra_replicate_Tp (x : ℝ) (m : ℕ) (rest : List NonAdaptiveCmd)
    (d : ℕ) (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x (List.replicate m .test ++ rest) d e (List.replicate m .short ++ vs) =
      evalCmdsExtra x rest d
        (e + (m : ℝ) * (2 * ((vs.length + d : ℕ) : ℝ) + (m : ℝ) + 1) / 2) vs := by
  induction m generalizing e with
  | zero => simp
  | succ m' ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    simp only [evalCmdsExtra_test_short, List.length_append, List.length_replicate]
    rw [ih]
    congr 1
    push_cast; ring

private theorem evalCmdsExtra_replicate_Ex (x : ℝ) (b : ℕ) (rest : List NonAdaptiveCmd)
    (d : ℕ) (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x (List.replicate b .exec ++ rest) d e (List.replicate b .long ++ vs) =
      evalCmdsExtra x rest d
        (e + x * (b : ℝ) * (2 * ((vs.length + d : ℕ) : ℝ) + (b : ℝ) + 1) / 2) vs := by
  induction b generalizing e with
  | zero => simp
  | succ b' ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    simp only [evalCmdsExtra_exec_long, List.length_append, List.length_replicate]
    rw [ih]
    congr 1
    push_cast; ring

private theorem evalCmdsExtra_replicate_Ep (x : ℝ) (s : ℕ) (d : ℕ) (e : ℝ) :
    evalCmdsExtra x (List.replicate s .exec) d e (List.replicate s .short) =
      e + x * (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s' ih =>
    rw [List.replicate_succ, List.replicate_succ, evalCmdsExtra_exec_short]
    exact ih

/-- Exact identity between Algorithm 1's cost on `(twoPhaseStrategy n a, canonicalAdv n a d f)`
and the closed-form quadratic `nonAdaptiveBlockAlg p x n a d f`. -/
theorem algCost_twoPhase_canonicalAdv {n a d f : ℕ} (p x : ℝ)
    (ha : a ≤ n) (hda : d ≤ a) (hdf : d ≤ f) (hfd : f - d ≤ n - a) :
    algCost p x (twoPhaseStrategy n a) (canonicalAdv n a d f) =
      nonAdaptiveBlockAlg p x n a d f := by
  rw [← nonAdaptiveAlgCost_ofPostponing, nonAdaptiveAlgCost_eq]
  rw [twoPhaseStrategy_cmds_eq_local n a ha, map_canonicalAdv_eq n a d f ha hda hdf hfd]
  set m := a - d
  set b := f - d
  set s := n - a - b
  have ha_eq : a = d + m := by omega
  have hna_eq : n - a = b + s := by omega
  rw [hna_eq]
  conv_lhs => rw [ha_eq]
  rw [List.replicate_add, List.append_assoc, List.append_assoc]
  rw [evalCmdsExtra_replicate_Tx]
  rw [evalCmdsExtra_replicate_Tp]
  rw [List.replicate_add]
  rw [evalCmdsExtra_replicate_Ex]
  rw [evalCmdsExtra_replicate_Ep]
  simp only [List.length_append, List.length_replicate, zero_add]
  have hlen1 : m + (b + s) + d = n := by omega
  have hlen2 : b + s + d = n - a + d := by omega
  have hlen3 : s + d = n - a - b + d := by omega
  rw [hlen1, hlen2, hlen3]
  unfold nonAdaptiveBlockAlg
  have hm_r : (m : ℝ) = (a : ℝ) - (d : ℝ) := by
    simpa [m] using (Nat.cast_sub hda : ((a - d : ℕ) : ℝ) = (a : ℝ) - (d : ℝ))
  have hb_r : (b : ℝ) = (f : ℝ) - (d : ℝ) := by
    simpa [b] using (Nat.cast_sub hdf : ((f - d : ℕ) : ℝ) = (f : ℝ) - (d : ℝ))
  have hna_r : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub ha
  have hs_r : ((n - a - b : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) - ((f : ℝ) - (d : ℝ)) := by
    rw [Nat.cast_sub hfd, hna_r, hb_r]
  push_cast
  rw [hm_r, hb_r, hna_r, hs_r]
  ring

/-- Exact competitive ratio identity on `(twoPhaseStrategy n a, canonicalAdv n a d f)`. -/
theorem competitiveRatio_twoPhase_canonicalAdv {n a d f : ℕ} (p x : ℝ)
    (ha : a ≤ n) (hda : d ≤ a) (hdf : d ≤ f) (hfd : f - d ≤ n - a) :
    competitiveRatio p x (twoPhaseStrategy n a) (canonicalAdv n a d f) =
      nonAdaptiveBlockRatio p x n a d f := by
  rw [competitiveRatio_eq, optCost_eq, longCount_canonicalAdv n a d f ha hda hdf hfd,
    algCost_twoPhase_canonicalAdv p x ha hda hdf hfd]
  rfl

/-- Discrete first difference of `nonAdaptiveBlockAlg` in `d`:
`ALG(d + 1) - ALG(d) = (a + (a + 2f - n + 1) x) - (1 + 2x)(d + 1)`. -/
theorem nonAdaptiveBlockAlg_succ_sub (p x : ℝ) (n a d f : ℕ) :
    nonAdaptiveBlockAlg p x n a (d + 1) f - nonAdaptiveBlockAlg p x n a d f =
      ((a : ℝ) + ((a : ℝ) + 2 * (f : ℝ) - (n : ℝ) + 1) * x) -
        (1 + 2 * x) * ((d : ℝ) + 1) := by
  unfold nonAdaptiveBlockAlg
  push_cast
  ring

/-- Constant-time exact integer maximizer `d*` of `d ↦ nonAdaptiveBlockAlg p x n a d f` over the
feasible interval `max(0, f - (n - a)) ≤ d ≤ min(a, f)`. -/
noncomputable def optTestedLong (x : ℝ) (n a f : ℕ) : ℕ :=
  let lo := f - (n - a)
  let hi := min a f
  let dStar : ℝ := ((a : ℝ) + ((a : ℝ) + 2 * (f : ℝ) - (n : ℝ) + 1) * x) / (1 + 2 * x)
  min hi (max lo (Int.toNat ⌊dStar⌋))

/-- Feasibility bounds for `optTestedLong x n a f`: `f - (n - a) ≤ d* ≤ min(a, f)`. -/
theorem optTestedLong_bounds (x : ℝ) {n a f : ℕ} (ha : a ≤ n) (hf : f ≤ n) :
    f - (n - a) ≤ optTestedLong x n a f ∧
    optTestedLong x n a f ≤ a ∧
    optTestedLong x n a f ≤ f := by
  unfold optTestedLong
  dsimp only
  have hlohi : f - (n - a) ≤ min a f := by omega
  refine ⟨?_, ?_, ?_⟩
  · exact le_min hlohi (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)

/-- Optimality of `optTestedLong x n a f`: it maximizes `nonAdaptiveBlockAlg p x n a d f` over
all feasible `d` (`d ≤ a`, `d ≤ f`, `f - d ≤ n - a`). -/
theorem nonAdaptiveBlockAlg_le_optTestedLong (p : ℝ) {x : ℝ} (hx : 0 ≤ x)
    {n a d f : ℕ} (hda : d ≤ a) (hdf : d ≤ f) (hfd : f - d ≤ n - a) :
    nonAdaptiveBlockAlg p x n a d f ≤
      nonAdaptiveBlockAlg p x n a (optTestedLong x n a f) f := by
  set lo := f - (n - a)
  set hi := min a f
  set dStar : ℝ := ((a : ℝ) + ((a : ℝ) + 2 * (f : ℝ) - (n : ℝ) + 1) * x) / (1 + 2 * x)
  set dOpt := optTestedLong x n a f
  have hden : 0 < 1 + 2 * x := by linarith
  have hdiff_eq : ∀ k : ℕ,
      nonAdaptiveBlockAlg p x n a (k + 1) f - nonAdaptiveBlockAlg p x n a k f =
        (1 + 2 * x) * (dStar - ((k : ℝ) + 1)) := by
    intro k
    rw [nonAdaptiveBlockAlg_succ_sub]
    have hmul : (1 + 2 * x) * dStar = (a : ℝ) + ((a : ℝ) + 2 * (f : ℝ) - (n : ℝ) + 1) * x :=
      mul_div_cancel₀ _ hden.ne'
    linarith
  have hd_lo : lo ≤ d := by omega
  have hd_hi : d ≤ hi := Nat.le_min.mpr ⟨hda, hdf⟩
  have hopt_def : dOpt = min hi (max lo (Int.toNat ⌊dStar⌋)) := rfl
  rcases le_total d dOpt with hle | hge
  · -- d ≤ dOpt: every step k → k + 1 with d ≤ k < dOpt has k + 1 ≤ dOpt ≤ dStar!
    have hstep : ∀ k : ℕ, d ≤ k → k < dOpt →
        nonAdaptiveBlockAlg p x n a k f ≤ nonAdaptiveBlockAlg p x n a (k + 1) f := by
      intro k _ hk
      have hk1_le : k + 1 ≤ Int.toNat ⌊dStar⌋ := by
        have hk1_max : k + 1 ≤ max lo (Int.toNat ⌊dStar⌋) := by
          have : k + 1 ≤ dOpt := hk
          rw [hopt_def] at this
          exact le_trans this (min_le_right _ _)
        rcases max_cases lo (Int.toNat ⌊dStar⌋) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · omega
        · omega
      have hfloor_pos : (0 : ℤ) < (k + 1 : ℤ) := by omega
      have hle_floor : ((k + 1 : ℕ) : ℤ) ≤ ⌊dStar⌋ := by
        have h1 : (k + 1 : ℤ) ≤ (Int.toNat ⌊dStar⌋ : ℤ) := by exact_mod_cast hk1_le
        by_cases hfl : 0 ≤ ⌊dStar⌋
        · rwa [Int.toNat_of_nonneg hfl] at h1
        · have : Int.toNat ⌊dStar⌋ = 0 := Int.toNat_of_nonpos (by omega)
          omega
      have hle_real : ((k : ℝ) + 1) ≤ dStar := by
        have h1 : (((k + 1 : ℕ) : ℤ) : ℝ) ≤ (⌊dStar⌋ : ℝ) := Int.cast_le.mpr hle_floor
        have h2 : (⌊dStar⌋ : ℝ) ≤ dStar := Int.floor_le dStar
        push_cast at h1
        linarith
      have hd := hdiff_eq k
      nlinarith
    have hchain : ∀ (g : ℕ → ℝ) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
        (∀ k, k₁ ≤ k → k < k₂ → g k ≤ g (k + 1)) → g k₁ ≤ g k₂ := by
      intro g k₁ k₂ hle' hs
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle'
      induction t with
      | zero => simp
      | succ t' ih =>
        refine le_trans (ih (by omega) (fun k hk1 hk2 => hs k hk1 (by omega))) ?_
        rw [← Nat.add_assoc]
        exact hs (k₁ + t') (by omega) (by omega)
    exact hchain (fun k => nonAdaptiveBlockAlg p x n a k f) d dOpt hle hstep
  · -- dOpt ≤ d: every step k → k + 1 with dOpt ≤ k < d has k + 1 > ⌊dStar⌋, so dStar < k + 1!
    have hstep : ∀ k : ℕ, dOpt ≤ k → k < d →
        nonAdaptiveBlockAlg p x n a (k + 1) f ≤ nonAdaptiveBlockAlg p x n a k f := by
      intro k hk hkd
      have hgt : Int.toNat ⌊dStar⌋ ≤ k := by
        have hk_lt_hi : k < hi := lt_of_lt_of_le hkd hd_hi
        have hdopt_lt_hi : dOpt < hi := lt_of_le_of_lt hk hk_lt_hi
        have hmin : dOpt = max lo (Int.toNat ⌊dStar⌋) := by
          rw [hopt_def] at hdopt_lt_hi ⊢
          rcases min_cases hi (max lo (Int.toNat ⌊dStar⌋)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · omega
          · exact hm
        have : Int.toNat ⌊dStar⌋ ≤ dOpt := by rw [hmin]; exact le_max_right _ _
        omega
      have hfloor_lt : ⌊dStar⌋ < ((k + 1 : ℕ) : ℤ) := by
        by_cases hfl : 0 ≤ ⌊dStar⌋
        · have : (Int.toNat ⌊dStar⌋ : ℤ) = ⌊dStar⌋ := Int.toNat_of_nonneg hfl
          omega
        · omega
      have hlt_real : dStar < ((k : ℝ) + 1) := by
        have h1 : dStar < (⌊dStar⌋ : ℝ) + 1 := Int.lt_floor_add_one dStar
        have h2 : (⌊dStar⌋ : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
          have : ⌊dStar⌋ + 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
          exact_mod_cast this
        push_cast at h2
        linarith
      have hd := hdiff_eq k
      nlinarith
    have hchain : ∀ (g : ℕ → ℝ) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
        (∀ k, k₁ ≤ k → k < k₂ → g (k + 1) ≤ g k) → g k₂ ≤ g k₁ := by
      intro g k₁ k₂ hle' hs
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle'
      induction t with
      | zero => simp
      | succ t' ih =>
        refine le_trans ?_ (ih (by omega) (fun k hk1 hk2 => hs k hk1 (by omega)))
        rw [← Nat.add_assoc]
        exact hs (k₁ + t') (by omega) (by omega)
    exact hchain (fun k => nonAdaptiveBlockAlg p x n a k f) dOpt d hge hstep

/-- Worst-case competitive ratio of `twoPhaseStrategy n a` equals the maximum of
`nonAdaptiveBlockRatio p x n a (optTestedLong x n a f) f` over `0 ≤ f ≤ n`. -/
theorem postponingWorstRatio_twoPhase_eq_sup {n a : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n) (ha : a ≤ n) :
    postponingWorstRatio p x (twoPhaseStrategy n a) =
      Finset.univ.sup' Finset.univ_nonempty (fun f : Fin (n + 1) =>
        nonAdaptiveBlockRatio p x n a (optTestedLong x n a f.val) f.val) := by
  apply le_antisymm
  · rw [postponingWorstRatio_eq]
    apply Finset.sup'_le
    intro v _
    obtain ⟨d, f, hda, hdf, hfn, hfd, _, hle⟩ :=
      lem_nonAdaptive_adversary_form hp hx hn ha v
    refine le_trans hle ?_
    rw [competitiveRatio_twoPhase_canonicalAdv p x ha hda hdf hfd]
    have hopt_le : nonAdaptiveBlockRatio p x n a d f ≤
        nonAdaptiveBlockRatio p x n a (optTestedLong x n a f) f := by
      unfold nonAdaptiveBlockRatio
      apply div_le_div_of_nonneg_right _ (optCostOfLong_pos hp hx hn f).le
      exact nonAdaptiveBlockAlg_le_optTestedLong p hx hda hdf hfd
    refine le_trans hopt_le ?_
    let fFin : Fin (n + 1) := ⟨f, Nat.lt_succ_of_le hfn⟩
    have hf_eq : f = fFin.val := rfl
    rw [hf_eq]
    exact Finset.le_sup' (fun f' : Fin (n + 1) =>
      nonAdaptiveBlockRatio p x n a (optTestedLong x n a f'.val) f'.val)
      (Finset.mem_univ fFin)
  · apply Finset.sup'_le
    intro f _
    have hf : f.val ≤ n := Nat.lt_succ_iff.mp f.isLt
    obtain ⟨hlo, hda, hdf⟩ := optTestedLong_bounds x ha hf
    have hfd : f.val - optTestedLong x n a f.val ≤ n - a := by omega
    rw [← competitiveRatio_twoPhase_canonicalAdv p x ha hda hdf hfd]
    rw [postponingWorstRatio_eq]
    exact Finset.le_sup' (fun v => competitiveRatio p x (twoPhaseStrategy n a) v)
      (Finset.mem_univ (canonicalAdv n a (optTestedLong x n a f.val) f.val))

/-! ### `O(n²)` `TimeM ℕ` Algorithm (Theorem 1 & Corrected Algorithm 2, `main.tex:703-768`) -/

/-- Constant-time evaluation of `(d*, ALG(d*)/OPT(f))` for fixed `(a, f)` in `TimeM ℕ`
(charging 10 unit real-RAM ticks for the closed-form formula, floor, and ratio evaluation). -/
noncomputable def optTestedLongM (p x : ℝ) (n a f : ℕ) : TimeM ℕ (ℕ × ℝ) := do
  TimeM.tick 10
  let d := optTestedLong x n a f
  pure (d, nonAdaptiveBlockRatio p x n a d f)

/-- Inner loop over `f = 0, ..., k` finding the adversary's worst-case `(d*, f*, maxRatio)` for a
fixed number `a` of tested jobs. -/
noncomputable def worstOverFM (p x : ℝ) (n a : ℕ) : ℕ → TimeM ℕ (ℕ × ℕ × ℝ)
  | 0 => do
      let (d0, r0) ← optTestedLongM p x n a 0
      pure (d0, 0, r0)
  | k + 1 => do
      let (db, fb, rb) ← worstOverFM p x n a k
      let (d, r) ← optTestedLongM p x n a (k + 1)
      TimeM.tick 1
      if rb < r then pure (d, k + 1, r) else pure (db, fb, rb)

/-- Outer loop over `a = 0, ..., k` minimizing the worst-case competitive ratio to find the
equilibrium `(a*, d*, f*, bestRatio)`. -/
noncomputable def optimalNonAdaptiveAuxM (p x : ℝ) (n : ℕ) : ℕ → TimeM ℕ (ℕ × ℕ × ℕ × ℝ)
  | 0 => do
      let (d0, f0, r0) ← worstOverFM p x n 0 n
      pure (0, d0, f0, r0)
  | k + 1 => do
      let (ab, db, fb, rb) ← optimalNonAdaptiveAuxM p x n k
      let (d, f, r) ← worstOverFM p x n (k + 1) n
      TimeM.tick 1
      if r < rb then pure (k + 1, d, f, r) else pure (ab, db, fb, rb)

/-- `O(n²)` algorithm computing the optimal two-phase non-adaptive strategy `a*` and equilibrium
schedule `(a*, d*, f*, bestRatio)` (Theorem 1 & corrected Algorithm 2, `main.tex:703-768`). -/
noncomputable def optimalNonAdaptiveAlg (p x : ℝ) (n : ℕ) : TimeM ℕ (ℕ × ℕ × ℕ × ℝ) :=
  optimalNonAdaptiveAuxM p x n n

private theorem optTestedLongM_ret (p x : ℝ) (n a f : ℕ) :
    (optTestedLongM p x n a f).ret =
      (optTestedLong x n a f, nonAdaptiveBlockRatio p x n a (optTestedLong x n a f) f) := by
  simp [optTestedLongM]

private theorem optTestedLongM_time (p x : ℝ) (n a f : ℕ) :
    (optTestedLongM p x n a f).time = 10 := by
  simp [optTestedLongM]

private theorem worstOverFM_time (p x : ℝ) (n a k : ℕ) :
    (worstOverFM p x n a k).time = 10 + 11 * k := by
  induction k with
  | zero => simp [worstOverFM, optTestedLongM_time]
  | succ k' ih =>
    simp only [worstOverFM, TimeM.time_bind, ih, optTestedLongM_time]
    split_ifs <;> simp [TimeM.time_tick, TimeM.time_pure] <;> omega

private theorem optimalNonAdaptiveAuxM_time (p x : ℝ) (n k : ℕ) :
    (optimalNonAdaptiveAuxM p x n k).time = (10 + 11 * n) + (11 + 11 * n) * k := by
  induction k with
  | zero => simp [optimalNonAdaptiveAuxM, worstOverFM_time]
  | succ k' ih =>
    simp only [optimalNonAdaptiveAuxM, TimeM.time_bind, ih, worstOverFM_time]
    split_ifs <;> simp [TimeM.time_tick, TimeM.time_pure] <;> ring

/-- Exact quadratic time bound on `optimalNonAdaptiveAlg`: at most `12 * (n + 1)²` ticks. -/
theorem optimalNonAdaptiveAlg_time_le (p x : ℝ) (n : ℕ) :
    (optimalNonAdaptiveAlg p x n).time ≤ 12 * (n + 1) ^ 2 := by
  unfold optimalNonAdaptiveAlg
  rw [optimalNonAdaptiveAuxM_time]
  nlinarith

/-- Asymptotic `O(n²)` running time of `optimalNonAdaptiveAlg` (Theorem 1, `main.tex:703-706`). -/
theorem thm_nonAdaptive_time_isBigO (p x : ℝ) :
    (fun n : ℕ => ((optimalNonAdaptiveAlg p x n).time : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨48, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hle : ((optimalNonAdaptiveAlg p x n).time : ℝ) ≤ 12 * ((n : ℝ) + 1) ^ 2 := by
    exact_mod_cast optimalNonAdaptiveAlg_time_le p x n
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ ((optimalNonAdaptiveAlg p x n).time : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  nlinarith

private theorem worstOverFM_spec (p x : ℝ) (n a k : ℕ) :
    let res := (worstOverFM p x n a k).ret
    res.2.1 ≤ k ∧
    res.1 = optTestedLong x n a res.2.1 ∧
    res.2.2 = nonAdaptiveBlockRatio p x n a res.1 res.2.1 ∧
    ∀ f ≤ k, nonAdaptiveBlockRatio p x n a (optTestedLong x n a f) f ≤ res.2.2 := by
  induction k with
  | zero =>
    simp only [worstOverFM, TimeM.ret_bind, optTestedLongM_ret, TimeM.ret_pure]
    refine ⟨le_rfl, trivial, trivial, fun f hf => ?_⟩
    have hf0 : f = 0 := Nat.le_zero.mp hf
    subst hf0
    exact le_rfl
  | succ k' ih =>
    dsimp only at ih
    simp only [worstOverFM, TimeM.ret_bind, optTestedLongM_ret]
    rcases ih with ⟨hfk, hdk, hrk, hmax⟩
    split_ifs with hlt
    · simp only [TimeM.ret_pure]
      refine ⟨le_rfl, trivial, trivial, fun f hf => ?_⟩
      rcases Nat.lt_or_eq_of_le hf with hltf | rfl
      · exact le_trans (hmax f (Nat.lt_succ_iff.mp hltf)) hlt.le
      · exact le_rfl
    · simp only [TimeM.ret_pure]
      refine ⟨Nat.le_succ_of_le hfk, hdk, hrk, fun f hf => ?_⟩
      rcases Nat.lt_or_eq_of_le hf with hltf | rfl
      · exact hmax f (Nat.lt_succ_iff.mp hltf)
      · exact le_of_not_gt hlt

private theorem worstOverFM_eq_postponingWorstRatio {n a : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n) (ha : a ≤ n) :
    (worstOverFM p x n a n).ret.2.2 = postponingWorstRatio p x (twoPhaseStrategy n a) := by
  rw [postponingWorstRatio_twoPhase_eq_sup hp hx hn ha]
  obtain ⟨hf, hd, hr, hmax⟩ := worstOverFM_spec p x n a n
  apply le_antisymm
  · rw [hr, hd]
    let fFin : Fin (n + 1) := ⟨(worstOverFM p x n a n).ret.2.1, Nat.lt_succ_of_le hf⟩
    have hf_eq : (worstOverFM p x n a n).ret.2.1 = fFin.val := rfl
    rw [hf_eq]
    exact Finset.le_sup' (fun f' : Fin (n + 1) =>
      nonAdaptiveBlockRatio p x n a (optTestedLong x n a f'.val) f'.val)
      (Finset.mem_univ fFin)
  · apply Finset.sup'_le
    intro f _
    exact hmax f.val (Nat.lt_succ_iff.mp f.isLt)

private theorem optimalNonAdaptiveAuxM_spec {n : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    let res := (optimalNonAdaptiveAuxM p x n k).ret
    res.1 ≤ k ∧
    res.2.2.1 ≤ n ∧
    res.2.1 = optTestedLong x n res.1 res.2.2.1 ∧
    res.2.2.2 = postponingWorstRatio p x (twoPhaseStrategy n res.1) ∧
    res.2.2.2 = nonAdaptiveBlockRatio p x n res.1 res.2.1 res.2.2.1 ∧
    ∀ a ≤ k, res.2.2.2 ≤ postponingWorstRatio p x (twoPhaseStrategy n a) := by
  induction k with
  | zero =>
    simp only [optimalNonAdaptiveAuxM, TimeM.ret_bind, TimeM.ret_pure]
    obtain ⟨hf0, hd0, hr0, _⟩ := worstOverFM_spec p x n 0 n
    have hw0 := worstOverFM_eq_postponingWorstRatio hp hx hn (Nat.zero_le n)
    refine ⟨le_rfl, hf0, hd0, hw0, hr0, fun a ha => ?_⟩
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst ha0
    exact hw0.le
  | succ k' ih =>
    obtain ⟨hab, hfb, hdb, hrb_w, hrb_b, hmin⟩ := ih (Nat.le_of_succ_le hk)
    simp only [optimalNonAdaptiveAuxM, TimeM.ret_bind]
    obtain ⟨hf1, hd1, hr1, _⟩ := worstOverFM_spec p x n (k' + 1) n
    have hw1 := worstOverFM_eq_postponingWorstRatio hp hx hn hk
    split_ifs with hlt
    · simp only [TimeM.ret_pure]
      refine ⟨le_rfl, hf1, hd1, hw1, hr1, fun a ha => ?_⟩
      rcases Nat.lt_or_eq_of_le ha with hlta | rfl
      · exact le_trans hlt.le (hmin a (Nat.lt_succ_iff.mp hlta))
      · exact hw1.le
    · simp only [TimeM.ret_pure]
      refine ⟨Nat.le_succ_of_le hab, hfb, hdb, hrb_w, hrb_b, fun a ha => ?_⟩
      rcases Nat.lt_or_eq_of_le ha with hlta | rfl
      · exact hmin a (Nat.lt_succ_iff.mp hlta)
      · rw [← hw1]; exact le_of_not_gt hlt

/-- Theorem 1 (`main.tex:703-706`): in the non-adaptive two-phase model, `optimalNonAdaptiveAlg`
computes the equilibrium schedule `(a*, d*, f*)` and optimal algorithmic strategy
`twoPhaseStrategy n a*` achieving `nonAdaptiveTwoPhaseOptRatio p x n` in time `≤ 12 * (n + 1)²`
(`O(n²)`). -/
theorem thm_nonAdaptive_polytime {n : ℕ} {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n) :
    let res := (optimalNonAdaptiveAlg p x n).ret
    let aStar := res.1
    let dStar := res.2.1
    let fStar := res.2.2.1
    let ratioStar := res.2.2.2
    aStar ≤ n ∧ dStar ≤ aStar ∧ dStar ≤ fStar ∧ fStar ≤ n ∧ fStar - dStar ≤ n - aStar ∧
    ratioStar = nonAdaptiveTwoPhaseOptRatio p x n ∧
    ratioStar = postponingWorstRatio p x (twoPhaseStrategy n aStar) ∧
    ratioStar = competitiveRatio p x (twoPhaseStrategy n aStar)
      (canonicalAdv n aStar dStar fStar) ∧
    (optimalNonAdaptiveAlg p x n).time ≤ 12 * (n + 1) ^ 2 := by
  dsimp only
  have htime := optimalNonAdaptiveAlg_time_le p x n
  unfold optimalNonAdaptiveAlg at htime ⊢
  obtain ⟨ha, hf, hd, hrw, hrb, hmin⟩ := optimalNonAdaptiveAuxM_spec hp hx hn n le_rfl
  obtain ⟨hlo, hda, hdf⟩ := optTestedLong_bounds x ha hf
  have hfd : (optimalNonAdaptiveAuxM p x n n).ret.2.2.1 -
      (optimalNonAdaptiveAuxM p x n n).ret.2.1 ≤ n - (optimalNonAdaptiveAuxM p x n n).ret.1 := by
    rw [hd]; omega
  have hda' : (optimalNonAdaptiveAuxM p x n n).ret.2.1 ≤
      (optimalNonAdaptiveAuxM p x n n).ret.1 := by
    rw [hd]; exact hda
  have hdf' : (optimalNonAdaptiveAuxM p x n n).ret.2.1 ≤
      (optimalNonAdaptiveAuxM p x n n).ret.2.2.1 := by
    rw [hd]; exact hdf
  have hopt_eq : (optimalNonAdaptiveAuxM p x n n).ret.2.2.2 =
      nonAdaptiveTwoPhaseOptRatio p x n := by
    rw [nonAdaptiveTwoPhaseOptRatio_eq]
    apply le_antisymm
    · apply Finset.le_inf'
      intro b _
      exact hmin b.val (Nat.lt_succ_iff.mp b.isLt)
    · rw [hrw]
      exact Finset.inf'_le (fun b : Fin (n + 1) =>
        postponingWorstRatio p x (twoPhaseStrategy n b.val))
        (Finset.mem_univ ⟨(optimalNonAdaptiveAuxM p x n n).ret.1, Nat.lt_succ_of_le ha⟩)
  refine ⟨ha, hda', hdf', hf, hfd, hopt_eq, hrw, ?_, htime⟩
  rw [competitiveRatio_twoPhase_canonicalAdv p x ha hda' hdf' hfd]
  exact hrb

/-- Corollary of Theorem 1 under Conjecture 1 (`TwoPhaseConjectureNonAdaptive`): the strategy
`twoPhaseStrategy n a*` returned by `optimalNonAdaptiveAlg` in `O(n²)` time is optimal over ALL
general (possibly non-postponing, non-two-phase) non-adaptive strategies. -/
theorem thm_nonAdaptive_optimal_of_conjecture {n : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hn : 0 < n) (hconj : TwoPhaseConjectureNonAdaptive) :
    let aStar := (optimalNonAdaptiveAlg p x n).ret.1
    ∀ s : NonAdaptiveStrategy n,
      postponingWorstRatio p x (twoPhaseStrategy n aStar) ≤ nonAdaptiveWorstRatio p x s := by
  dsimp only
  obtain ⟨⟨a0, ha0⟩, _⟩ := lem_postponing_nonAdaptive hp hx hn hconj
  obtain ⟨_, _, _, _, _, hopt_eq, hrw, _, _⟩ := thm_nonAdaptive_polytime hp hx.le hn
  intro s
  have hle0 : postponingWorstRatio p x (twoPhaseStrategy n (optimalNonAdaptiveAlg p x n).ret.1) ≤
      postponingWorstRatio p x (twoPhaseStrategy n a0.val) := by
    rw [← hrw, hopt_eq, nonAdaptiveTwoPhaseOptRatio_eq]
    exact Finset.inf'_le (fun b : Fin (n + 1) =>
      postponingWorstRatio p x (twoPhaseStrategy n b.val)) (Finset.mem_univ a0)
  exact le_trans hle0 (ha0 s)

/-! ### Formalization-Note Witnesses for Section 5 Proof & Pseudocode Discrepancies -/

/-- Formalization-note witness (`main.tex:720-729`): the expanded expression `ALG(d)` in the proof
of Theorem 1 includes a spurious term `d (d + 1) / 2` ("cost of part 1", `main.tex:721`) in
addition to `d n`, which exceeds the true Algorithm 1 cost `algCost` by `d (d + 1) / 2`. At
`n = 4, a = 1, d = 1, f = 1, p = 3/10, x = 47/10`, this excess equals `1`. -/
theorem paper_nonAdaptive_alg_formula_discrepancy :
    let p : ℝ := 3 / 10
    let x : ℝ := 47 / 10
    let n : ℕ := 4
    let a : ℕ := 1
    let d : ℕ := 1
    let f : ℕ := 1
    let algPaper : ℝ :=
      (d : ℝ) * ((d : ℝ) + 1) / 2
      + (d : ℝ) * (n : ℝ)
      + (1 + p) * ((a : ℝ) - (d : ℝ)) * ((a : ℝ) - (d : ℝ) + 1) / 2
      + (1 + p) * ((a : ℝ) - (d : ℝ)) * ((n : ℝ) - (a : ℝ) + (d : ℝ))
      + (p + x) * ((f : ℝ) - (d : ℝ)) * ((f : ℝ) - (d : ℝ) + 1) / 2
      + (p + x) * ((f : ℝ) - (d : ℝ)) * ((n : ℝ) - (a : ℝ) + 2 * (d : ℝ) - (f : ℝ))
      + p * ((n : ℝ) - (a : ℝ) + (d : ℝ) - (f : ℝ)) *
          ((n : ℝ) - (a : ℝ) + (d : ℝ) - (f : ℝ) + 1) / 2
      + p * ((n : ℝ) - (a : ℝ) - (f : ℝ) + (d : ℝ)) * (d : ℝ)
      + (p + x) * (d : ℝ) * ((d : ℝ) + 1) / 2
    algPaper - algCost p x (twoPhaseStrategy n a) (canonicalAdv n a d f) = 1 := by
  dsimp only
  rw [algCost_twoPhase_canonicalAdv (3 / 10 : ℝ) (47 / 10) (by omega) (by omega) (by omega)
    (by omega)]
  unfold nonAdaptiveBlockAlg
  rw [baseCost_eq]
  norm_num

/-- Formalization-note witness (`main.tex:752-761`, Algorithm 2): minimizing `ALG(d) / OPT` jointly
over both `a` and `f` returns ratio `1` (at `a = 0, f = 0`), whereas the true non-adaptive
minimax equilibrium ratio at `n = 2, p = 1, x = 4` (Table 1) is `11 / 7`. -/
theorem paper_algo2_min_over_f_discrepancy :
    nonAdaptiveBlockRatio (1 : ℝ) 4 2 0 0 0 = 1 ∧
    nonAdaptiveTwoPhaseOptRatio (1 : ℝ) 4 2 = 11 / 7 := by
  refine ⟨?_, ?_⟩
  · unfold nonAdaptiveBlockRatio nonAdaptiveBlockAlg
    rw [optCostOfLong_eq, baseCost_eq]
    norm_num
  · have hopt11 : optTestedLong (4 : ℝ) 2 1 1 = 1 := by
      unfold optTestedLong
      have harg : (((1 : ℕ) : ℝ) + (((1 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) * 4) /
          (1 + 2 * (4 : ℝ)) = 1 := by norm_num
      simp only [harg, Int.floor_one]
      decide
    have h0 : postponingWorstRatio (1 : ℝ) 4 (twoPhaseStrategy 2 0) = 11 / 7 := by
      rw [postponingWorstRatio_twoPhase_eq_sup (by norm_num) (by norm_num) (by omega) (by omega)]
      apply le_antisymm
      · apply Finset.sup'_le; intro f _
        fin_cases f <;>
          simp only [nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optTestedLong,
            optCostOfLong_eq, baseCost_eq, Nat.zero_min, Nat.min_zero] <;>
          norm_num
      · refine le_trans ?_ (Finset.le_sup' (fun f : Fin 3 =>
          nonAdaptiveBlockRatio (1 : ℝ) 4 2 0 (optTestedLong 4 2 0 f.val) f.val)
          (Finset.mem_univ (1 : Fin 3)))
        simp only [Fin.val_one, nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optTestedLong,
          optCostOfLong_eq, baseCost_eq, Nat.zero_min]
        norm_num
    have h1 : postponingWorstRatio (1 : ℝ) 4 (twoPhaseStrategy 2 1) = 5 / 3 := by
      rw [postponingWorstRatio_twoPhase_eq_sup (by norm_num) (by norm_num) (by omega) (by omega)]
      apply le_antisymm
      · apply Finset.sup'_le; intro f _
        fin_cases f
        · simp only [nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optTestedLong,
            optCostOfLong_eq, baseCost_eq, Nat.min_zero, Nat.zero_min]
          norm_num
        · simp only [hopt11, nonAdaptiveBlockRatio, nonAdaptiveBlockAlg,
            optCostOfLong_eq, baseCost_eq]
          norm_num
        · have h12 : optTestedLong (4 : ℝ) 2 1 2 = 1 := by
            have hb := optTestedLong_bounds (4 : ℝ) (n := 2) (a := 1) (f := 2) (by omega) (by omega)
            omega
          simp only [h12, nonAdaptiveBlockRatio, nonAdaptiveBlockAlg,
            optCostOfLong_eq, baseCost_eq]
          norm_num
      · refine le_trans ?_ (Finset.le_sup' (fun f : Fin 3 =>
          nonAdaptiveBlockRatio (1 : ℝ) 4 2 1 (optTestedLong 4 2 1 f.val) f.val)
          (Finset.mem_univ (0 : Fin 3)))
        simp only [Fin.val_zero, nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optTestedLong,
          optCostOfLong_eq, baseCost_eq, Nat.min_zero, Nat.zero_min]
        norm_num
    have h2 : postponingWorstRatio (1 : ℝ) 4 (twoPhaseStrategy 2 2) = 2 := by
      rw [postponingWorstRatio_twoPhase_eq_sup (by norm_num) (by norm_num) (by omega) (by omega)]
      apply le_antisymm
      · apply Finset.sup'_le; intro f _
        have h2f : optTestedLong (4 : ℝ) 2 2 f.val = f.val := by
          have hb := optTestedLong_bounds (4 : ℝ) (n := 2) (a := 2) (f := f.val) (by omega)
            (Nat.lt_succ_iff.mp f.isLt)
          omega
        rw [h2f]
        fin_cases f <;>
          simp only [nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optCostOfLong_eq,
            baseCost_eq] <;>
          norm_num
      · refine le_trans ?_ (Finset.le_sup' (fun f : Fin 3 =>
          nonAdaptiveBlockRatio (1 : ℝ) 4 2 2 (optTestedLong 4 2 2 f.val) f.val)
          (Finset.mem_univ (0 : Fin 3)))
        simp only [Fin.val_zero, nonAdaptiveBlockRatio, nonAdaptiveBlockAlg, optTestedLong,
          optCostOfLong_eq, baseCost_eq, Nat.min_zero, Nat.zero_min]
        norm_num
    rw [nonAdaptiveTwoPhaseOptRatio_eq]
    apply le_antisymm
    · refine le_trans (Finset.inf'_le (fun a : Fin 3 =>
        postponingWorstRatio (1 : ℝ) 4 (twoPhaseStrategy 2 a.val)) (Finset.mem_univ (0 : Fin 3))) ?_
      simp [h0]
    · apply Finset.le_inf'
      intro a _
      fin_cases a
      · simp [h0]
      · simp [h1]; norm_num
      · simp [h2]; norm_num

end Papers.arxiv_2005_03394
