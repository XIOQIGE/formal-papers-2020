module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Tedja, "Sorting Lists with Equal
   Keys Using Mergesort in Linear Time", arXiv:2012.08589, https://arxiv.org/abs/2012.08589.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2012_08589.Baseline
public import Papers.arxiv_2012_08589.Defs
public import Papers.arxiv_2012_08589.HopMerge
public import Papers.arxiv_2012_08589.HopMergesort
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Time Complexity Recurrence, Asymptotics, and Witnesses (Section 6 & Abstract)

This module formalizes:
1. The exact recurrence relation of Section 6 (`main.tex:105-141`) of Albert Tedja,
   *Sorting Lists with Equal Keys Using Mergesort in Linear Time* (`arXiv:2012.08589`),
   including every intermediate expansion step and its closed-form solution
   `T(n) = 2n + n log₂ k - k`.
2. Asymptotic `Asymptotics.IsBigO` complexity theorems (`O(n log₂ k)` for `k ≥ 2`, and linear
   `O(n)` for constant `k ≥ 1`) for **both** the Section 6 recurrence and the actual linked-list
   algorithm `hopSortList` (`main.tex:41`, `main.tex:140`, `main.tex:224`).
3. Concrete non-degenerate intended-domain witnesses demonstrating stability on keyed payloads,
   strict hop-pointer segments, `O(k)` unique-key counting, and strict comparison savings over
   the baseline algorithm (`main.tex:188`, `main.tex:226-228`).

## Main definitions

- `recurrenceT`: Section 6 recurrence `T(k, m)` representing `T(2 ^ m * k)` with base case
  `T(k) = k + k log₂ k` and recursive step `T(2n) = 2 T(n) + k` (`main.tex:109-112`).

## Main results

- `recurrenceT_expand`: expansion identity `T(2^(r+s) * k) = 2^r * T(2^s * k) + (2^r - 1) * k`
  (`main.tex:125`).
- `recurrenceT_closed_form`: closed-form solution `T(2^m * k) = 2n + n log₂ k - k` for
  `n = 2^m * k` (`main.tex:136`).
- `recurrenceT_distinct_keys`: reduction to `n + n log₂ n` when `k = n` (`main.tex:140`).
- `recurrenceT_isBigO_linear` & `recurrenceT_isBigO_n_log_k`: asymptotic `O(n)` and
  `O(n log₂ k)` bounds for `recurrenceT` (`main.tex:140`).
- `hopSortList_linear_time_const_k` & `hopSortList_isBigO_n_log_k`: asymptotic `O(n)` (for
  bounded `k ≤ K`) and `O(n log₂ k)` (for `k ≥ 2`) comparison and step complexity of the actual
  in-place linked-list algorithm `hopSortList` (`main.tex:41`, `main.tex:140`, `main.tex:224`).
- `hopSortList_witness_keyed_payloads` & `hopSortList_beats_baseline_witness`: concrete
  non-degenerate joint non-vacuity and comparison-savings witnesses.
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Section 6 Recurrence Relation (`main.tex:105-141`) -/

/-- The Section 6 recurrence relation (`main.tex:109-112`) evaluated at `n = 2 ^ m * k`:
- base case (`m = 0`, `n = k`): `T(k) = k + k * log₂ k`;
- recursive step (`m + 1`, `n > k`): `T(2 * n') = 2 * T(n') + k`. -/
@[expose] noncomputable def recurrenceT (k : ℕ) : ℕ → ℝ
  | 0 => (k : ℝ) + (k : ℝ) * Real.logb 2 k
  | m + 1 => 2 * recurrenceT k m + (k : ℝ)

@[simp] theorem recurrenceT_zero (k : ℕ) :
    recurrenceT k 0 = (k : ℝ) + (k : ℝ) * Real.logb 2 k := rfl

@[simp] theorem recurrenceT_succ (k m : ℕ) :
    recurrenceT k (m + 1) = 2 * recurrenceT k m + (k : ℝ) := rfl

/-- Section 6 expansion identity (`main.tex:120-125`):
expanding `T(n)` `r` times (putting `p = 2 ^ r`, `n = 2 ^ (r + s) * k`, `n / p = 2 ^ s * k`)
gives `T(n) = p * T(n / p) + (p - 1) * k`. -/
theorem recurrenceT_expand (k r s : ℕ) :
    recurrenceT k (r + s) = (2 ^ r : ℝ) * recurrenceT k s + ((2 ^ r : ℝ) - 1) * (k : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_add, recurrenceT_succ, ih, pow_succ]
    ring

/-- Section 6 closed-form solution (`main.tex:129-138`):
for `n = 2 ^ m * k`, setting `p = 2 ^ m = n / k` yields `T(n) = 2n + n * log₂ k - k`. -/
theorem recurrenceT_closed_form (k m : ℕ) :
    let n : ℕ := 2 ^ m * k
    recurrenceT k m = 2 * (n : ℝ) + (n : ℝ) * Real.logb 2 k - (k : ℝ) := by
  have hexp := recurrenceT_expand k m 0
  rw [add_zero, recurrenceT_zero] at hexp
  rw [hexp]
  push_cast
  ring

/-- Section 6 distinct-key specialization (`main.tex:140`):
when `k = n` (`m = 0`), the closed form `2n + n log₂ k - k` reduces back to the conventional
mergesort expression `n + n log₂ n`. -/
theorem recurrenceT_distinct_keys (n : ℕ) :
    recurrenceT n 0 = (n : ℝ) + (n : ℝ) * Real.logb 2 n ∧
    2 * (n : ℝ) + (n : ℝ) * Real.logb 2 n - (n : ℝ) = (n : ℝ) + (n : ℝ) * Real.logb 2 n := by
  exact ⟨rfl, by ring⟩

/-- Section 6 linear-time asymptotics for constant `k ≥ 1` (`main.tex:140`):
for any fixed `k ≥ 1`, `T(2 ^ m * k) = O(2 ^ m * k)` as `m → ∞`. -/
theorem recurrenceT_isBigO_linear {k : ℕ} (hk : 1 ≤ k) :
    (fun m : ℕ ↦ recurrenceT k m) =O[Filter.atTop] (fun m : ℕ ↦ ((2 ^ m * k : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 + Real.logb 2 k, Filter.Eventually.of_forall fun m ↦ ?_⟩
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Real.log_pos (by norm_num)).le
  have hcf := recurrenceT_closed_form k m
  dsimp only at hcf
  have hnonneg : 0 ≤ recurrenceT k m := by
    rw [hcf]
    have hpow : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := m)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hn_ge_k : (k : ℝ) ≤ ((2 ^ m * k : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hprod : 0 ≤ ((2 ^ m * k : ℕ) : ℝ) * Real.logb 2 k := by positivity
    linarith
  rw [Real.norm_of_nonneg hnonneg, Real.norm_natCast, hcf]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Section 6 `O(n log₂ k)` asymptotics for `k ≥ 2` (`main.tex:140`):
for any fixed `k ≥ 2`, `T(2 ^ m * k) = O((2 ^ m * k) * log₂ k)` as `m → ∞`. -/
theorem recurrenceT_isBigO_n_log_k {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ recurrenceT k m) =O[Filter.atTop]
      (fun m : ℕ ↦ ((2 ^ m * k : ℕ) : ℝ) * Real.logb 2 k) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.Eventually.of_forall fun m ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge_one : 1 ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hcf := recurrenceT_closed_form k m
  dsimp only at hcf
  have hn_pos : (0 : ℝ) ≤ ((2 ^ m * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnonneg : 0 ≤ recurrenceT k m := by
    rw [hcf]
    have hpow : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := m)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hn_ge_k : (k : ℝ) ≤ ((2 ^ m * k : ℕ) : ℝ) := by push_cast; nlinarith
    have hprod : 0 ≤ ((2 ^ m * k : ℕ) : ℝ) * Real.logb 2 k := by nlinarith
    linarith
  have hrhs_nonneg : 0 ≤ ((2 ^ m * k : ℕ) : ℝ) * Real.logb 2 k := by nlinarith
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrhs_nonneg, hcf]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-! ### Asymptotic complexity of the actual linked-list algorithm `hopSortList` -/

private theorem nat_clog_two_le_real_logb_add_one {k : ℕ} (hk : 2 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 k + 1 := by
  have hc_pos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlt_pow : 2 ^ (Nat.clog 2 k - 1) < k :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 k - 1) := by positivity
  have hlt_real : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hlt_pow
  have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 k - 1)) < Real.log (k : ℝ) :=
    Real.log_lt_log hpow_pos hlt_real
  rw [Real.log_pow] at hlog_lt
  have hdiv : ((Nat.clog 2 k - 1 : ℕ) : ℝ) < Real.logb 2 (k : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    exact hlog_lt
  have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
  linarith

/-- **Main Linear-Time Theorem (`arXiv:2012.08589`, Abstract & Sections 6, 8)**:
For any constant bound `K : ℕ` on the number of distinct keys and any family of input lists
`xs : ι → List α` with `distinctKeyCount key (xs i) ≤ K`, both the key-comparison count and the
total elementary operation count of `hopSortList key (xs i)` are `O((xs i).length)`. -/
theorem hopSortList_linear_time_const_k {ι α κ : Type*} [LinearOrder κ] (l : Filter ι)
    (key : α → κ) (K : ℕ) (xs : ι → List α)
    (hK : ∀ i, distinctKeyCount key (xs i) ≤ K) :
    (fun i ↦ ((hopSortList key (xs i)).time.comparisons : ℝ)) =O[l]
      (fun i ↦ ((xs i).length : ℝ)) ∧
    (fun i ↦ ((hopSortList key (xs i)).time.steps : ℝ)) =O[l]
      (fun i ↦ ((xs i).length : ℝ)) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(Nat.clog 2 K + 4 : ℕ), Filter.Eventually.of_forall fun i ↦ ?_⟩
    simp only [Real.norm_natCast]
    have hcmp := hopSortList_comparisons_le key (xs i)
    have hclog : Nat.clog 2 (distinctKeyCount key (xs i)) ≤ Nat.clog 2 K :=
      Nat.clog_mono_right 2 (hK i)
    have hle : (hopSortList key (xs i)).time.comparisons ≤
        (Nat.clog 2 K + 4) * (xs i).length := by
      calc (hopSortList key (xs i)).time.comparisons
          ≤ (xs i).length * Nat.clog 2 (distinctKeyCount key (xs i)) + 4 * (xs i).length := hcmp
        _ ≤ (xs i).length * Nat.clog 2 K + 4 * (xs i).length :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hclog) _
        _ = (Nat.clog 2 K + 4) * (xs i).length := by ring
    exact_mod_cast hle
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(Nat.clog 2 K + 8 : ℕ), Filter.Eventually.of_forall fun i ↦ ?_⟩
    simp only [Real.norm_natCast]
    have hst := hopSortList_steps_le key (xs i)
    have hclog : Nat.clog 2 (distinctKeyCount key (xs i)) ≤ Nat.clog 2 K :=
      Nat.clog_mono_right 2 (hK i)
    have hle : (hopSortList key (xs i)).time.steps ≤
        (Nat.clog 2 K + 8) * (xs i).length := by
      calc (hopSortList key (xs i)).time.steps
          ≤ (xs i).length * Nat.clog 2 (distinctKeyCount key (xs i)) + 8 * (xs i).length := hst
        _ ≤ (xs i).length * Nat.clog 2 K + 8 * (xs i).length :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hclog) _
        _ = (Nat.clog 2 K + 8) * (xs i).length := by ring
    exact_mod_cast hle

/-- **Main `O(n log₂ k)` Theorem (`arXiv:2012.08589`, Abstract & Section 6)**:
For any family of input lists `xs : ι → List α` with `2 ≤ distinctKeyCount key (xs i)`, both
the key-comparison count and total elementary operation count of `hopSortList key (xs i)` are
`O((xs i).length * Real.logb 2 (distinctKeyCount key (xs i)))`. -/
theorem hopSortList_isBigO_n_log_k {ι α κ : Type*} [LinearOrder κ] (l : Filter ι)
    (key : α → κ) (xs : ι → List α)
    (hk2 : ∀ i, 2 ≤ distinctKeyCount key (xs i)) :
    (fun i ↦ ((hopSortList key (xs i)).time.comparisons : ℝ)) =O[l]
      (fun i ↦ ((xs i).length : ℝ) * Real.logb 2 (distinctKeyCount key (xs i))) ∧
    (fun i ↦ ((hopSortList key (xs i)).time.steps : ℝ)) =O[l]
      (fun i ↦ ((xs i).length : ℝ) * Real.logb 2 (distinctKeyCount key (xs i))) := by
  have hlog_ge : ∀ i, 1 ≤ Real.logb 2 (distinctKeyCount key (xs i) : ℝ) := by
    intro i
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hk2 i)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6, Filter.Eventually.of_forall fun i ↦ ?_⟩
    have hn : (0 : ℝ) ≤ ((xs i).length : ℝ) := Nat.cast_nonneg _
    have hl : 1 ≤ Real.logb 2 (distinctKeyCount key (xs i) : ℝ) := hlog_ge i
    have hclog := nat_clog_two_le_real_logb_add_one (hk2 i)
    have hcmp : ((hopSortList key (xs i)).time.comparisons : ℝ) ≤
        ((xs i).length : ℝ) * (Nat.clog 2 (distinctKeyCount key (xs i)) : ℝ) +
        4 * ((xs i).length : ℝ) := by
      exact_mod_cast hopSortList_comparisons_le key (xs i)
    rw [Real.norm_natCast, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨10, Filter.Eventually.of_forall fun i ↦ ?_⟩
    have hn : (0 : ℝ) ≤ ((xs i).length : ℝ) := Nat.cast_nonneg _
    have hl : 1 ≤ Real.logb 2 (distinctKeyCount key (xs i) : ℝ) := hlog_ge i
    have hclog := nat_clog_two_le_real_logb_add_one (hk2 i)
    have hst : ((hopSortList key (xs i)).time.steps : ℝ) ≤
        ((xs i).length : ℝ) * (Nat.clog 2 (distinctKeyCount key (xs i)) : ℝ) +
        8 * ((xs i).length : ℝ) := by
      exact_mod_cast hopSortList_steps_le key (xs i)
    rw [Real.norm_natCast, Real.norm_of_nonneg (by nlinarith)]
    nlinarith

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

private theorem list_eq_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ {ys : List α}, ys.Pairwise (fun a b ↦ p a = false → p b = false) →
      ys = ys.filter p ++ ys.filter (fun x ↦ !p x)
  | [], _ => rfl
  | x :: xs, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := list_eq_filter_append_filter_not p hpw.2
    cases hx : p x
    · have hall : ∀ y ∈ xs, p y = false := fun y hy ↦ hpw.1 y hy hx
      have hfilt : xs.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using hall)
      have hfilt' : xs.filter (fun z ↦ !p z) = xs :=
        List.filter_eq_self.mpr (by intro y hy; simp [hall y hy])
      simp [hx, hfilt, hfilt']
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact congrArg (x :: ·) ih

/-- Non-degenerate intended-domain witness: sorting a 6-element keyed-payload dataset
`[(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)]` (`n = 6, k = 3`, exercising both carry merges
and stack draining) with `hopSortList` yields the exact stably sorted sequence, preserves maximal
hop-pointer segments (`hop 1 = 4`, `hop 3 = 5`, `hop 0 = 2`), counts `3` distinct keys in `3` hop
steps (`0` comparisons), and reaches peak stack depth `2` (`6 < 2 ^ 3`). -/
theorem hopSortList_witness_keyed_payloads :
    (∃ outSegs,
      RepStrictHopChain
        (hopSortList Prod.fst
          ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1
        (valOfList ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)))
        Prod.fst
        (hopSortList Prod.fst
          ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1
        outSegs ∧
      (flattenSegs outSegs).map
        (valOfList ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))) =
        [(1, 1), (1, 4), (2, 3), (2, 5), (3, 0), (3, 2)] ∧
      IsStableSorted Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))
        ((flattenSegs outSegs).map
          (valOfList ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))))) ∧
    (hopSortList Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1 =
      some ⟨1, by decide⟩ ∧
    (hopSortList Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
      ⟨1, by decide⟩ = ⟨4, by decide⟩ ∧
    (hopSortList Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
      ⟨3, by decide⟩ = ⟨5, by decide⟩ ∧
    (hopSortList Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
      ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    (countDistinctByHops
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1).ret = 3 ∧
    (countDistinctByHops
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1).time.steps = 3 ∧
    (countDistinctByHops
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1).time.comparisons =
      0 ∧
    (hopSortList Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.2 = 2 := by
  have hobs :
      (match (hopSortList Prod.fst
          ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret with
      | (hd, st, maxD) =>
        (hd, st.hop ⟨1, by decide⟩, st.hop ⟨3, by decide⟩, st.hop ⟨0, by decide⟩, maxD)) =
      (some ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, 2) :=
    rfl
  have hobs5 :
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.1 =
        some ⟨1, by decide⟩ ∧
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
        ⟨1, by decide⟩ = ⟨4, by decide⟩ ∧
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
        ⟨3, by decide⟩ = ⟨5, by decide⟩ ∧
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.1.hop
        ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
      (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret.2.2 = 2 := by
    generalize (hopSortList Prod.fst
        ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))).ret = p at hobs ⊢
    rcases p with ⟨hd, st, maxD⟩
    simp only [Prod.mk.injEq] at hobs
    exact hobs
  rcases hobs5 with ⟨hhd, hh1, hh3, hh0, hmaxD⟩
  rcases hopSortList_correct Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) with
    ⟨outSegs, hstrict, hstab, _, _, _⟩
  let ys := (flattenSegs outSegs).map
    (valOfList ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)))
  have hys_keys : ∀ x ∈ ys, x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by
    intro x hx
    have hmem : x ∈ ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) :=
      hstab.perm.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hys_split1 :
      ys = ys.filter (fun x ↦ decide (x.1 = 1)) ++
        ys.filter (fun x ↦ !decide (x.1 = 1)) := by
    apply list_eq_filter_append_filter_not
    refine hstab.sorted.imp_of_mem fun {a b} ha hb hab hfa ↦ ?_
    have ha1 : a.1 ≠ 1 := by simpa using hfa
    have ha_k := hys_keys a ha
    have hb_k := hys_keys b hb
    simp only [decide_eq_false_iff_not]
    omega
  let rest := ys.filter (fun x ↦ !decide (x.1 = 1))
  have hrest_pw : rest.Pairwise (fun a b ↦ a.1 ≤ b.1) := hstab.sorted.filter _
  have hrest_split :
      rest = rest.filter (fun x ↦ decide (x.1 = 2)) ++
        rest.filter (fun x ↦ !decide (x.1 = 2)) := by
    apply list_eq_filter_append_filter_not
    refine hrest_pw.imp_of_mem fun {a b} ha hb hab hfa ↦ ?_
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    have ha_k := hys_keys a ha'.1
    have hb_k := hys_keys b hb'.1
    have ha1 : a.1 ≠ 1 := by simpa using ha'.2
    have ha2 : a.1 ≠ 2 := by simpa using hfa
    simp only [decide_eq_false_iff_not]
    omega
  have hf1 : ys.filter (fun x ↦ decide (x.1 = 1)) = [(1, 1), (1, 4)] := by
    rw [hstab.filter_eq 1]; rfl
  have hf2 : rest.filter (fun x ↦ decide (x.1 = 2)) = [(2, 3), (2, 5)] := by
    have hfilt : rest.filter (fun x ↦ decide (x.1 = 2)) =
        ys.filter (fun x ↦ decide (x.1 = 2)) := by
      dsimp only [rest]
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h2 : x.1 = 2 <;> simp [h2]
    rw [hfilt, hstab.filter_eq 2]; rfl
  have hf3 : rest.filter (fun x ↦ !decide (x.1 = 2)) = [(3, 0), (3, 2)] := by
    have hfilt : rest.filter (fun x ↦ !decide (x.1 = 2)) =
        ys.filter (fun x ↦ decide (x.1 = 3)) := by
      dsimp only [rest]
      rw [List.filter_filter]
      apply List.filter_congr
      intro x hx
      have hk := hys_keys x hx
      rcases hk with h | h | h <;> simp [h]
    rw [hfilt, hstab.filter_eq 3]; rfl
  have hys_eq : ys = [(1, 1), (1, 4), (2, 3), (2, 5), (3, 0), (3, 2)] := by
    have hrest_eq : rest = [(2, 3), (2, 5), (3, 0), (3, 2)] := by
      rw [hrest_split, hf2, hf3]; rfl
    rw [hys_split1, hf1]
    exact congrArg ([(1, 1), (1, 4)] ++ ·) hrest_eq
  have hcnt := hopSortList_countDistinct Prod.fst
    ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))
  have hdk : distinctKeyCount Prod.fst
      ([(3, 0), (1, 1), (3, 2), (2, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) = 3 := by decide
  exact ⟨⟨outSegs, hstrict, hys_eq, hstab⟩, hhd, hh1, hh3, hh0,
    hcnt.1.trans hdk, hcnt.2.2.trans hdk, hcnt.2.1, hmaxD⟩

/-- Concrete comparison-savings witness (`main.tex:188`): on an 8-element equal-key sequence
`[(1, 0), ..., (1, 7)]` (`n = 8, k = 1`), `hopSortList` performs strictly fewer key comparisons
(`7`) than `baselineSortList` (`12`). -/
theorem hopSortList_beats_baseline_witness :
    let xs : List (ℕ × ℕ) :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7)]
    (hopSortList Prod.fst xs).time.comparisons = 7 ∧
    (baselineSortList Prod.fst xs).time.comparisons = 12 ∧
    (hopSortList Prod.fst xs).time.comparisons <
      (baselineSortList Prod.fst xs).time.comparisons := by
  intro xs
  have h1 : (hopSortList Prod.fst xs).time.comparisons = 7 := by decide
  have h2 : (baselineSortList Prod.fst xs).time.comparisons = 12 := by decide
  exact ⟨h1, h2, by omega⟩

end Papers.arxiv_2012_08589
