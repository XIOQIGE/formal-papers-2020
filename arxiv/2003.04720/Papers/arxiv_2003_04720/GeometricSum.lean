module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Pandey, "The mean and variance in
   coupons required to complete a collection", arXiv:2003.04720 (v1),
   https://arxiv.org/abs/2003.04720v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04720.Model
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage Decomposition and Geometric-Sum Proof for the Uniform Coupon Collector

This module formalizes the stage-by-stage geometric waiting-time decomposition of the coupon
collection time on the canonical i.i.d. sequence space `ℕ → Fin n` under
`couponLaw (uniformSimplex n)`.

## Main declarations

* `Papers.arxiv_2003_04720.stageHit`, `Papers.arxiv_2003_04720.stageHit_def`,
  `Papers.arxiv_2003_04720.stageWait`, `Papers.arxiv_2003_04720.stageWait_def`:
  1-indexed hitting times for collecting `m` distinct coupon types and the waiting times
  `stageWait ω m = stageHit ω (m + 1) - stageHit ω m` to advance from `m` to `m + 1` types.
* `Papers.arxiv_2003_04720.stageHit_zero`, `Papers.arxiv_2003_04720.stageWait_zero_eq_one`,
  `Papers.arxiv_2003_04720.stageHit_lt_stageHit_succ`,
  `Papers.arxiv_2003_04720.stageHit_n_eq_collectionTime`,
  `Papers.arxiv_2003_04720.collectionTime_eq_sum_range_stageWait`,
  `Papers.arxiv_2003_04720.collectionTime_eq_sum_stageWait`:
  strict monotonicity of stage hitting times and deterministic telescoping decomposition of
  `collectionTime` into stage waiting times.
* `Papers.arxiv_2003_04720.stageSuccessProb`, `Papers.arxiv_2003_04720.stageSuccessProb_coe`,
  `Papers.arxiv_2003_04720.stageSuccessProb_ne_zero`:
  the stage success probability `(n - m) / n` in `unitInterval`.
* `Papers.arxiv_2003_04720.couponLaw_uniform_stageWait_eq_succ`,
  `Papers.arxiv_2003_04720.map_stageWait_sub_one_eq_pi`:
  exact cylinder PMF and finite product measure law of `(fun ω m => stageWait ω m - 1)` on
  `Fin n → ℕ`.
* `Papers.arxiv_2003_04720.ae_one_le_stageWait`,
  `Papers.arxiv_2003_04720.hasLaw_stageWait_sub_one`,
  `Papers.arxiv_2003_04720.integral_stageWait`,
  `Papers.arxiv_2003_04720.variance_stageWait`,
  `Papers.arxiv_2003_04720.memLp_stageWait_two`,
  `Papers.arxiv_2003_04720.iIndepFun_stageWait`:
  shifted-geometric laws, moments, `L²` integrability, and mutual independence of the stage
  waiting times.
* `Papers.arxiv_2003_04720.integral_collectionTime_uniform_eq_harmonic`,
  `Papers.arxiv_2003_04720.variance_collectionTime_uniform_eq`:
  closed-form expectation `n * H_n` and variance `n^2 * H_{n,2} - n * H_n` under
  `couponLaw (uniformSimplex n)`.
* `Papers.arxiv_2003_04720.integral_collectionTime_uniform_two`,
  `Papers.arxiv_2003_04720.stageWait_sum_one_based_trunc_ne`,
  `Papers.arxiv_2003_04720.stageWait_sum_one_based_pointwise_ne`:
  `n = 2` witness and counterexamples showing that 1-based stage sums omit `stageWait ω 0 = 1`.

## Source correspondence

* `coupon_collectors.tex` (lines 115–145).

## Formalization Notes

* In `coupon_collectors.tex` (lines 123 and 131), the decomposition
  of `N` into stage waiting times `N_m` (defined as draws needed to go from `m` to `m + 1`
  coupons) is indexed from `m = 1` to `n` instead of `m = 0` to `n - 1`; see
  `stageWait_sum_one_based_trunc_ne`, `stageWait_sum_one_based_pointwise_ne`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2003_04720

/-! ### Stage Hitting Times and Deterministic Telescoping Decomposition -/

/-- The 1-indexed number of draws at which `m` distinct coupon types have first been collected
(totalized to `0` if `m` distinct types are never reached). -/
noncomputable def stageHit {n : ℕ} (ω : ℕ → Fin n) (m : ℕ) : ℕ :=
  by classical exact if h : ∃ k, (seenUpTo ω k).card = m then Nat.find h else 0

/-- Unfolding equation for `stageHit`. -/
lemma stageHit_def {n : ℕ} (ω : ℕ → Fin n) (m : ℕ) :
    stageHit ω m =
      by classical exact if h : ∃ k, (seenUpTo ω k).card = m then Nat.find h else 0 :=
  rfl

/-- The waiting time in draws required to advance from `m` distinct collected coupon types to
`m + 1` distinct collected coupon types. -/
noncomputable def stageWait {n : ℕ} (ω : ℕ → Fin n) (m : ℕ) : ℕ :=
  stageHit ω (m + 1) - stageHit ω m

/-- Unfolding equation for `stageWait`. -/
lemma stageWait_def {n : ℕ} (ω : ℕ → Fin n) (m : ℕ) :
    stageWait ω m = stageHit ω (m + 1) - stageHit ω m :=
  rfl

private lemma seenUpTo_card_mono {n : ℕ} (ω : ℕ → Fin n) {a b : ℕ} (hab : a ≤ b) :
    (seenUpTo ω a).card ≤ (seenUpTo ω b).card :=
  Finset.card_le_card (seenUpTo_mono hab)

private lemma seenUpTo_card_succ_le {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) :
    (seenUpTo ω (k + 1)).card ≤ (seenUpTo ω k).card + 1 := by
  rw [seenUpTo_succ]
  exact Finset.card_insert_le _ _

private lemma exists_seenUpTo_card_eq_of_le {n : ℕ} (ω : ℕ → Fin n) {K m : ℕ}
    (hm : m ≤ (seenUpTo ω K).card) :
    ∃ k ≤ K, (seenUpTo ω k).card = m := by
  induction K generalizing m with
  | zero =>
    simp only [seenUpTo_zero, Finset.card_empty, Nat.le_zero] at hm
    subst hm
    exact ⟨0, le_rfl, by simp⟩
  | succ K ih =>
    by_cases hmK : m ≤ (seenUpTo ω K).card
    · obtain ⟨k, hk, hcard⟩ := ih hmK
      exact ⟨k, Nat.le_succ_of_le hk, hcard⟩
    · have hsucc := seenUpTo_card_succ_le ω K
      exact ⟨K + 1, le_rfl, by omega⟩

/-- Reaching `0` distinct coupon types takes `0` draws. -/
@[simp]
lemma stageHit_zero {n : ℕ} (ω : ℕ → Fin n) : stageHit ω 0 = 0 := by
  classical
  have hex : ∃ k, (seenUpTo ω k).card = 0 := ⟨0, by simp⟩
  rw [stageHit, dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simp))

private lemma stageHit_spec {n : ℕ} {ω : ℕ → Fin n} {m : ℕ}
    (h : ∃ k, (seenUpTo ω k).card = m) :
    (seenUpTo ω (stageHit ω m)).card = m := by
  classical
  rw [stageHit, dite_eq_left h]
  exact Nat.find_spec h

/-- Collecting the very first distinct coupon always takes `1` draw. -/
@[simp]
lemma stageWait_zero_eq_one {n : ℕ} (ω : ℕ → Fin n) : stageWait ω 0 = 1 := by
  classical
  have h1 : (seenUpTo ω 1).card = 1 := by
    have hs : seenUpTo ω 1 = {ω 0} := by
      rw [seenUpTo_succ, seenUpTo_zero, insert_empty_eq]
    rw [hs, Finset.card_singleton]
  have hex : ∃ k, (seenUpTo ω k).card = 1 := ⟨1, h1⟩
  have hhit1 : stageHit ω 1 = 1 := by
    rw [stageHit, dite_eq_left hex]
    refine le_antisymm (Nat.find_min' hex h1) ?_
    by_contra! hlt
    have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    have hspec := Nat.find_spec hex
    rw [h0, seenUpTo_zero, Finset.card_empty] at hspec
    omega
  rw [stageWait, hhit1, stageHit_zero]

private lemma allCollected_eq_univ {n : ℕ} (ω : ℕ → Fin n) (k : ℕ) :
    allCollected ω k ↔ seenUpTo ω k = Finset.univ := by
  rw [allCollected_iff, Finset.eq_univ_iff_forall]

/-- When all `n` coupons eventually appear, the stage hitting times are strictly increasing
for `m < n`. -/
lemma stageHit_lt_stageHit_succ {n : ℕ} {ω : ℕ → Fin n}
    (hω : ∀ j : Fin n, ∃ r, ω r = j) {m : ℕ} (hm : m < n) :
    stageHit ω m < stageHit ω (m + 1) := by
  obtain ⟨K, hK⟩ := exists_allCollected_of_forall_exists hω
  have hcardK : (seenUpTo ω K).card = n := by
    rw [allCollected_eq_univ] at hK
    simp [hK]
  obtain ⟨k0, _, hk0⟩ := exists_seenUpTo_card_eq_of_le ω (show m ≤ (seenUpTo ω K).card by omega)
  obtain ⟨k1, _, hk1⟩ :=
    exists_seenUpTo_card_eq_of_le ω (show m + 1 ≤ (seenUpTo ω K).card by omega)
  have hs0 := stageHit_spec ⟨k0, hk0⟩
  have hs1 := stageHit_spec ⟨k1, hk1⟩
  by_contra! hle
  have hmono := seenUpTo_card_mono ω hle
  omega

/-- Reaching `n` distinct coupon types coincides with `collectionTime` when all `n` coupons
appear. -/
lemma stageHit_n_eq_collectionTime {n : ℕ} {ω : ℕ → Fin n}
    (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    stageHit ω n = collectionTime ω := by
  classical
  have hcol := exists_allCollected_of_forall_exists hω
  obtain ⟨K, hK⟩ := exists_allCollected_of_forall_exists hω
  have hcardK : (seenUpTo ω K).card = n := by
    rw [allCollected_eq_univ] at hK
    simp [hK]
  have hex : ∃ k, (seenUpTo ω k).card = n := ⟨K, hcardK⟩
  apply le_antisymm
  · rw [stageHit, dite_eq_left hex]
    have hcol_le := (collectionTime_le_iff hcol (collectionTime ω)).mp le_rfl
    rw [allCollected_eq_univ] at hcol_le
    exact Nat.find_min' hex (by simp [hcol_le])
  · rw [collectionTime_le_iff hcol, allCollected_eq_univ]
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [stageHit_spec hex])

private lemma sum_range_stageWait_eq_stageHit {n : ℕ} {ω : ℕ → Fin n}
    (hω : ∀ j : Fin n, ∃ r, ω r = j) {r : ℕ} (hr : r ≤ n) :
    ∑ m ∈ Finset.range r, stageWait ω m = stageHit ω r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr), stageWait]
    have hlt := stageHit_lt_stageHit_succ hω (Nat.lt_of_succ_le hr)
    exact Nat.add_sub_cancel' hlt.le

/-- Deterministic telescoping decomposition of `collectionTime` as a sum over `Finset.range n`. -/
theorem collectionTime_eq_sum_range_stageWait {n : ℕ} {ω : ℕ → Fin n}
    (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    collectionTime ω = ∑ m ∈ Finset.range n, stageWait ω m := by
  rw [sum_range_stageWait_eq_stageHit hω le_rfl, stageHit_n_eq_collectionTime hω]

/-- Deterministic telescoping decomposition of `collectionTime` as a sum over `m : Fin n`. -/
theorem collectionTime_eq_sum_stageWait {n : ℕ} {ω : ℕ → Fin n}
    (hω : ∀ j : Fin n, ∃ r, ω r = j) :
    collectionTime ω = ∑ m : Fin n, stageWait ω m := by
  rw [Fin.sum_univ_eq_sum_range, collectionTime_eq_sum_range_stageWait hω]

/-! ### Prefix Counting and Joint Stage Waiting-Time Distribution -/

private def stageLen (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => stageLen k r + (k r + 1)

private lemma stageLen_eq_sum_range (k : ℕ → ℕ) (r : ℕ) :
    stageLen k r = ∑ m ∈ Finset.range r, (k m + 1) := by
  induction r with
  | zero => simp [stageLen]
  | succ r ih => simp [stageLen, Finset.sum_range_succ, ih]

private lemma stageLen_mono (k : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    stageLen k a ≤ stageLen k b := by
  rw [stageLen_eq_sum_range, stageLen_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma exists_stage_of_lt_stageLen (k : ℕ → ℕ) {r t : ℕ} (ht : t < stageLen k r) :
    ∃ m < r, stageLen k m ≤ t ∧ t < stageLen k (m + 1) := by
  induction r with
  | zero =>
    simp [stageLen] at ht
  | succ r ih =>
    by_cases htr : t < stageLen k r
    · obtain ⟨m, hm, h1, h2⟩ := ih htr
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    · exact ⟨r, Nat.lt_succ_self r, Nat.le_of_not_lt htr, ht⟩

private def prefixSeen {n L : ℕ} (v : Fin L → Fin n) (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin L => i.1 < t)).image v

@[simp]
private lemma prefixSeen_zero {n L : ℕ} (v : Fin L → Fin n) : prefixSeen v 0 = ∅ := by
  simp [prefixSeen]

private lemma prefixSeen_succ {n L : ℕ} (v : Fin L → Fin n) {t : ℕ} (ht : t < L) :
    prefixSeen v (t + 1) = insert (v ⟨t, ht⟩) (prefixSeen v t) := by
  have hfilt : Finset.univ.filter (fun i : Fin L => i.1 < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin L => i.1 < t)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixSeen, hfilt, Finset.image_insert, prefixSeen]

private lemma prefixSeen_eq_seenUpTo {n L : ℕ} {v : Fin L → Fin n} {ω : ℕ → Fin n}
    (hω : ∀ i : Fin L, ω i.1 = v i) {t : ℕ} (ht : t ≤ L) :
    prefixSeen v t = seenUpTo ω t := by
  ext x
  simp only [prefixSeen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_seenUpTo_iff]
  constructor
  · rintro ⟨i, hit, rfl⟩
    exact ⟨i.1, hit, hω i⟩
  · rintro ⟨r, hrt, rfl⟩
    exact ⟨⟨r, lt_of_lt_of_le hrt ht⟩, hrt, (hω _).symm⟩

private lemma prefixSeen_congr {n L₁ L₂ : ℕ} {v₁ : Fin L₁ → Fin n} {v₂ : Fin L₂ → Fin n}
    (hL : L₁ ≤ L₂) (hv : ∀ i : Fin L₁, v₁ i = v₂ ⟨i.1, lt_of_lt_of_le i.2 hL⟩)
    {t : ℕ} (ht : t ≤ L₁) :
    prefixSeen v₁ t = prefixSeen v₂ t := by
  ext x
  simp only [prefixSeen, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hit, rfl⟩
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hL⟩, hit, (hv i).symm⟩
  · rintro ⟨i, hit, rfl⟩
    exact ⟨⟨i.1, lt_of_lt_of_le hit ht⟩, hit, hv _⟩

private def IsValidStagePrefix {n : ℕ} (k : ℕ → ℕ) (r : ℕ)
    (v : Fin (stageLen k r) → Fin n) : Prop :=
  ∀ m (hm : m ∈ Finset.range r),
    (∀ j (hj : j ∈ Finset.range (k m)),
      v ⟨stageLen k m + j, by
        have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
        have h2 := stageLen_mono k (Nat.add_one_le_of_lt (Finset.mem_range.mp hm))
        have hj' := Finset.mem_range.mp hj
        omega⟩ ∈ prefixSeen v (stageLen k m)) ∧
    v ⟨stageLen k m + k m, by
      have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
      have h2 := stageLen_mono k (Nat.add_one_le_of_lt (Finset.mem_range.mp hm))
      omega⟩ ∉ prefixSeen v (stageLen k m)

private lemma prefixSeen_add_eq_of_isValid {n : ℕ} {k : ℕ → ℕ} {r : ℕ}
    {v : Fin (stageLen k r) → Fin n} (hv : IsValidStagePrefix k r v)
    {m : ℕ} (hm : m < r) {j : ℕ} (hj : j ≤ k m) :
    prefixSeen v (stageLen k m + j) = prefixSeen v (stageLen k m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < k m := Nat.lt_of_succ_le hj
    have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
    have h2 : stageLen k (m + 1) ≤ stageLen k r := stageLen_mono k (Nat.add_one_le_of_lt hm)
    have hlt : stageLen k m + j < stageLen k r := by omega
    rw [← Nat.add_assoc, prefixSeen_succ v hlt, ih (Nat.le_of_succ_le hj)]
    have hmem := (hv m (Finset.mem_range.mpr hm)).1 j (Finset.mem_range.mpr hj_lt)
    exact Finset.insert_eq_of_mem hmem

private lemma prefixSeen_stageLen_card_of_isValid {n : ℕ} {k : ℕ → ℕ} {r : ℕ}
    {v : Fin (stageLen k r) → Fin n} (hv : IsValidStagePrefix k r v)
    {q : ℕ} (hq : q ≤ r) :
    (prefixSeen v (stageLen k q)).card = q := by
  induction q with
  | zero => simp [stageLen]
  | succ q ih =>
    have hq_lt : q < r := Nat.lt_of_succ_le hq
    have h1 : stageLen k (q + 1) = stageLen k q + (k q + 1) := rfl
    have h2 : stageLen k (q + 1) ≤ stageLen k r := stageLen_mono k hq
    have hlt : stageLen k q + k q < stageLen k r := by omega
    have hsucc_eq : prefixSeen v (stageLen k (q + 1)) =
        insert (v ⟨stageLen k q + k q, hlt⟩) (prefixSeen v (stageLen k q)) := by
      rw [h1, ← Nat.add_assoc, prefixSeen_succ v hlt,
        prefixSeen_add_eq_of_isValid hv hq_lt le_rfl]
    have hnotmem := (hv q (Finset.mem_range.mpr hq_lt)).2
    rw [hsucc_eq, Finset.card_insert_of_notMem hnotmem, ih (Nat.le_of_succ_le hq)]

private lemma prefixSeen_lt_stageLen_card_lt {n : ℕ} {k : ℕ → ℕ} {r : ℕ}
    {v : Fin (stageLen k r) → Fin n} (hv : IsValidStagePrefix k r v)
    {q : ℕ} (hq : q ≤ r) {t : ℕ} (ht : t < stageLen k q) :
    (prefixSeen v t).card < q := by
  obtain ⟨m, hm, h1, h2⟩ := exists_stage_of_lt_stageLen k ht
  have hsucc : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
  have hle : t - stageLen k m ≤ k m := by omega
  have hteq : stageLen k m + (t - stageLen k m) = t := Nat.add_sub_cancel' h1
  have hseen : prefixSeen v t = prefixSeen v (stageLen k m) := by
    rw [← hteq]
    exact prefixSeen_add_eq_of_isValid hv (lt_of_lt_of_le hm hq) hle
  rw [hseen, prefixSeen_stageLen_card_of_isValid hv (le_of_lt (lt_of_lt_of_le hm hq))]
  exact hm

private lemma forall_stageWait_eq_succ_iff {n : ℕ} (k : Fin n → ℕ) (ω : ℕ → Fin n) :
    (∀ m : Fin n, stageWait ω m = k m + 1) ↔
      IsValidStagePrefix (fun m => if h : m < n then k ⟨m, h⟩ else 0) n
        (fun i => ω i.1) := by
  let kExt : ℕ → ℕ := fun m => if h : m < n then k ⟨m, h⟩ else 0
  let L : ℕ := stageLen kExt n
  let v : Fin L → Fin n := fun i => ω i.1
  change (∀ m : Fin n, stageWait ω m = k m + 1) ↔ IsValidStagePrefix kExt n v
  have hv_eq : ∀ i : Fin L, ω i.1 = v i := fun _ => rfl
  constructor
  · intro hω
    have hhit : ∀ r ≤ n, stageHit ω r = stageLen kExt r := by
      intro r hr
      induction r with
      | zero => simp [stageLen]
      | succ r ih =>
        have hr_lt : r < n := Nat.lt_of_succ_le hr
        have hw : stageHit ω (r + 1) - stageHit ω r = kExt r + 1 := by
          simpa [kExt, hr_lt, stageWait] using hω ⟨r, hr_lt⟩
        have hadd : stageHit ω (r + 1) = stageHit ω r + (kExt r + 1) := by omega
        rw [hadd, ih (Nat.le_of_succ_le hr)]
        rfl
    have hcard_hit : ∀ r ≤ n, (seenUpTo ω (stageHit ω r)).card = r := by
      intro r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have hex : ∃ t, (seenUpTo ω t).card = r := by
          by_contra hno
          have h0 : stageHit ω r = 0 := by
            classical
            simp [stageHit, hno]
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have heq := hhit (r' + 1) hr
          rw [h0] at heq
          change 0 = stageLen kExt r' + (kExt r' + 1) at heq
          omega
        exact stageHit_spec hex
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hs_eq : stageLen kExt m = stageHit ω m := (hhit m (Nat.le_of_lt hm_lt)).symm
    have hs1_eq : stageLen kExt (m + 1) = stageHit ω (m + 1) := (hhit (m + 1) hm_lt).symm
    have hstep_card : ∀ j ≤ kExt m, (seenUpTo ω (stageLen kExt m + j)).card = m := by
      intro j hj
      have h1 : stageLen kExt (m + 1) = stageLen kExt m + (kExt m + 1) := rfl
      have hle1 : stageHit ω m ≤ stageLen kExt m + j := by omega
      have hlt2 : stageLen kExt m + j < stageHit ω (m + 1) := by omega
      have hge : m ≤ (seenUpTo ω (stageLen kExt m + j)).card := by
        simpa [hcard_hit m (Nat.le_of_lt hm_lt)] using seenUpTo_card_mono ω hle1
      have hlt_m1 : (seenUpTo ω (stageLen kExt m + j)).card < m + 1 := by
        by_contra! hge_m1
        obtain ⟨t, ht_le, ht_card⟩ := exists_seenUpTo_card_eq_of_le ω hge_m1
        have hex1 : ∃ u, (seenUpTo ω u).card = m + 1 := ⟨t, ht_card⟩
        have hfind_le : stageHit ω (m + 1) ≤ t := by
          classical
          rw [stageHit, dite_eq_left hex1]
          exact Nat.find_min' hex1 ht_card
        omega
      omega
    have hseen_eq : ∀ j ≤ kExt m,
        seenUpTo ω (stageLen kExt m + j) = seenUpTo ω (stageLen kExt m) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < kExt m := Nat.lt_of_succ_le hj
        have hsame_card : (insert (ω (stageLen kExt m + j))
            (seenUpTo ω (stageLen kExt m + j))).card =
            (seenUpTo ω (stageLen kExt m + j)).card := by
          rw [← seenUpTo_succ, Nat.add_assoc, hstep_card (j + 1) hj,
            hstep_card j (Nat.le_of_succ_le hj)]
        have hmem : ω (stageLen kExt m + j) ∈ seenUpTo ω (stageLen kExt m + j) := by
          by_contra hnot
          rw [Finset.card_insert_of_notMem hnot] at hsame_card
          omega
        rw [← Nat.add_assoc, seenUpTo_succ, Finset.insert_eq_of_mem hmem,
          ih (Nat.le_of_succ_le hj)]
    have hs_le_L : stageLen kExt m ≤ L := stageLen_mono kExt (Nat.le_of_lt hm_lt)
    rw [prefixSeen_eq_seenUpTo hv_eq hs_le_L]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj_lt : j < kExt m := Finset.mem_range.mp hj
      have hmem : ω (stageLen kExt m + j) ∈ seenUpTo ω (stageLen kExt m + j) := by
        by_contra hnot
        have hcard1 : (seenUpTo ω (stageLen kExt m + (j + 1))).card =
            (seenUpTo ω (stageLen kExt m + j)).card + 1 := by
          rw [← Nat.add_assoc, seenUpTo_succ, Finset.card_insert_of_notMem hnot]
        rw [hstep_card (j + 1) hj_lt, hstep_card j (Nat.le_of_succ_le hj_lt)] at hcard1
        omega
      rw [hseen_eq j (Nat.le_of_succ_le hj_lt)] at hmem
      exact hmem
    · rw [← hseen_eq (kExt m) le_rfl]
      intro hmem
      have hcard_eq : (seenUpTo ω (stageLen kExt (m + 1))).card =
          (seenUpTo ω (stageLen kExt m + kExt m)).card := by
        have h1 : stageLen kExt (m + 1) = stageLen kExt m + kExt m + 1 := rfl
        rw [h1, seenUpTo_succ, Finset.insert_eq_of_mem hmem]
      rw [hs1_eq, hcard_hit (m + 1) hm_lt, hstep_card (kExt m) le_rfl] at hcard_eq
      omega
  · intro hv
    have hhit : ∀ r ≤ n, stageHit ω r = stageLen kExt r := by
      intro r hr
      have hr_le_L : stageLen kExt r ≤ L := stageLen_mono kExt hr
      have hcard_r : (seenUpTo ω (stageLen kExt r)).card = r := by
        rw [← prefixSeen_eq_seenUpTo hv_eq hr_le_L]
        exact prefixSeen_stageLen_card_of_isValid hv hr
      have hex : ∃ t, (seenUpTo ω t).card = r := ⟨stageLen kExt r, hcard_r⟩
      classical
      rw [stageHit, dite_eq_left hex]
      refine le_antisymm (Nat.find_min' hex hcard_r) ?_
      by_contra! hlt
      have ht_le_L : Nat.find hex ≤ L := le_of_lt (lt_of_lt_of_le hlt hr_le_L)
      have hlt_card : (seenUpTo ω (Nat.find hex)).card < r := by
        rw [← prefixSeen_eq_seenUpTo hv_eq ht_le_L]
        exact prefixSeen_lt_stageLen_card_lt hv hr hlt
      have hspec := Nat.find_spec hex
      omega
    intro m
    have hm1 : m.1 + 1 ≤ n := m.2
    have hm0 : m.1 ≤ n := Nat.le_of_lt m.2
    rw [stageWait, hhit (m.1 + 1) hm1, hhit m.1 hm0]
    have h1 : stageLen kExt (m.1 + 1) = stageLen kExt m.1 + (kExt m.1 + 1) := rfl
    have hk : kExt m.1 = k m := dite_eq_left m.2
    omega

private def restrictPrefix {n : ℕ} (k : ℕ → ℕ) (r : ℕ)
    (v : Fin (stageLen k (r + 1)) → Fin n) : Fin (stageLen k r) → Fin n :=
  fun i => v ⟨i.1, by
    have hi := i.2
    have h1 : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
    omega⟩

private def concatStage {n : ℕ} (k : ℕ → ℕ) (r : ℕ)
    (v₁ : Fin (stageLen k r) → Fin n) (v₂ : Fin (k r) → Fin n) (x : Fin n) :
    Fin (stageLen k (r + 1)) → Fin n :=
  fun i =>
    if h1 : i.1 < stageLen k r then v₁ ⟨i.1, h1⟩
    else if h2 : i.1 < stageLen k r + k r then v₂ ⟨i.1 - stageLen k r, by omega⟩
    else x

private def concatStageEquiv {n : ℕ} (k : ℕ → ℕ) (r : ℕ) :
    (Fin (stageLen k r) → Fin n) × (Fin (k r) → Fin n) × Fin n ≃
      (Fin (stageLen k (r + 1)) → Fin n) where
  toFun p := concatStage k r p.1 p.2.1 p.2.2
  invFun v :=
    (restrictPrefix k r v,
      fun j => v ⟨stageLen k r + j.1, by
        have hj := j.2
        have h1 : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
        omega⟩,
      v ⟨stageLen k r + k r, by
        have h1 : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
        omega⟩)
  left_inv p := by
    rcases p with ⟨v₁, v₂, x⟩
    ext i
    · simp [restrictPrefix, concatStage, i.2]
    · simp only [concatStage]
      have hi := i.2
      have h1 : ¬ (stageLen k r + i.1 < stageLen k r) := by omega
      have h2 : stageLen k r + i.1 < stageLen k r + k r := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      simp
    · simp only [concatStage]
      have h1 : ¬ (stageLen k r + k r < stageLen k r) := by omega
      have h2 : ¬ (stageLen k r + k r < stageLen k r + k r) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
  right_inv v := by
    funext i
    have hi := i.2
    have h1' : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
    simp only [concatStage, restrictPrefix]
    split_ifs with h1 h2
    · rfl
    · refine congrArg v (Fin.ext ?_)
      dsimp only
      omega
    · refine congrArg v (Fin.ext ?_)
      dsimp only
      omega

private lemma isValidStagePrefix_concatStage_iff {n : ℕ} (k : ℕ → ℕ) (r : ℕ)
    (v₁ : Fin (stageLen k r) → Fin n) (v₂ : Fin (k r) → Fin n) (x : Fin n) :
    IsValidStagePrefix k (r + 1) (concatStage k r v₁ v₂ x) ↔
      IsValidStagePrefix k r v₁ ∧
        (∀ j : Fin (k r), v₂ j ∈ prefixSeen v₁ (stageLen k r)) ∧
        x ∉ prefixSeen v₁ (stageLen k r) := by
  set v := concatStage k r v₁ v₂ x
  have hle : stageLen k r ≤ stageLen k (r + 1) := stageLen_mono k (Nat.le_succ r)
  have hv_congr : ∀ i : Fin (stageLen k r),
      v₁ i = v ⟨i.1, lt_of_lt_of_le i.2 hle⟩ := by
    intro i
    simp [v, concatStage, i.2]
  have hseen_r : prefixSeen v (stageLen k r) = prefixSeen v₁ (stageLen k r) :=
    (prefixSeen_congr hle hv_congr le_rfl).symm
  have hx_eq : v ⟨stageLen k r + k r, by
      have h1 : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
      omega⟩ = x := by
    have h1 : ¬ (stageLen k r + k r < stageLen k r) := by omega
    have h2 : ¬ (stageLen k r + k r < stageLen k r + k r) := by omega
    simp [v, concatStage, h1]
  have hv2_eq : ∀ j (hj : j < k r), v ⟨stageLen k r + j, by
      have h1 : stageLen k (r + 1) = stageLen k r + (k r + 1) := rfl
      omega⟩ = v₂ ⟨j, hj⟩ := by
    intro j hj
    have h1 : ¬ (stageLen k r + j < stageLen k r) := by omega
    have h2 : stageLen k r + j < stageLen k r + k r := by omega
    simp [v, concatStage, h1, h2]
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hm_lt : m < r := Finset.mem_range.mp hm
      have hm_le : stageLen k m ≤ stageLen k r := stageLen_mono k (Nat.le_of_lt hm_lt)
      have hseen_m : prefixSeen v (stageLen k m) = prefixSeen v₁ (stageLen k m) :=
        (prefixSeen_congr hle hv_congr hm_le).symm
      have hvm := hv m (Finset.mem_range.mpr (Nat.lt_succ_of_lt hm_lt))
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj_lt : j < k m := Finset.mem_range.mp hj
        have hlt_r : stageLen k m + j < stageLen k r := by
          have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
          have h2 := stageLen_mono k (Nat.add_one_le_of_lt hm_lt)
          omega
        have hvj : v ⟨stageLen k m + j, lt_of_lt_of_le hlt_r hle⟩ =
            v₁ ⟨stageLen k m + j, hlt_r⟩ := by
          simp [v, concatStage, hlt_r]
        rw [← hseen_m, ← hvj]
        exact hvm.1 j hj
      · have hlt_r : stageLen k m + k m < stageLen k r := by
          have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
          have h2 := stageLen_mono k (Nat.add_one_le_of_lt hm_lt)
          omega
        have hlast : v ⟨stageLen k m + k m, lt_of_lt_of_le hlt_r hle⟩ =
            v₁ ⟨stageLen k m + k m, hlt_r⟩ := by
          simp [v, concatStage, hlt_r]
        rw [← hseen_m, ← hlast]
        exact hvm.2
    · intro j
      have hvr := (hv r (Finset.mem_range.mpr (Nat.lt_succ_self r))).1
        j.1 (Finset.mem_range.mpr j.2)
      rw [hseen_r, hv2_eq j.1 j.2] at hvr
      exact hvr
    · have hvr := (hv r (Finset.mem_range.mpr (Nat.lt_succ_self r))).2
      rw [hseen_r, hx_eq] at hvr
      exact hvr
  · rintro ⟨hv₁, hv₂, hx⟩ m hm
    rcases Nat.lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hm) with hm_lt | hm_eq
    · have hm_le : stageLen k m ≤ stageLen k r := stageLen_mono k (Nat.le_of_lt hm_lt)
      have hseen_m : prefixSeen v (stageLen k m) = prefixSeen v₁ (stageLen k m) :=
        (prefixSeen_congr hle hv_congr hm_le).symm
      have hvm := hv₁ m (Finset.mem_range.mpr hm_lt)
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj_lt : j < k m := Finset.mem_range.mp hj
        have hlt_r : stageLen k m + j < stageLen k r := by
          have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
          have h2 := stageLen_mono k (Nat.add_one_le_of_lt hm_lt)
          omega
        have hvj : v ⟨stageLen k m + j, lt_of_lt_of_le hlt_r hle⟩ =
            v₁ ⟨stageLen k m + j, hlt_r⟩ := by
          simp [v, concatStage, hlt_r]
        rw [hseen_m, hvj]
        exact hvm.1 j hj
      · have hlt_r : stageLen k m + k m < stageLen k r := by
          have h1 : stageLen k (m + 1) = stageLen k m + (k m + 1) := rfl
          have h2 := stageLen_mono k (Nat.add_one_le_of_lt hm_lt)
          omega
        have hlast : v ⟨stageLen k m + k m, lt_of_lt_of_le hlt_r hle⟩ =
            v₁ ⟨stageLen k m + k m, hlt_r⟩ := by
          simp [v, concatStage, hlt_r]
        rw [hseen_m, hlast]
        exact hvm.2
    · subst hm_eq
      rw [hseen_r, hx_eq]
      refine ⟨fun j hj => ?_, hx⟩
      have hj_lt : j < k m := Finset.mem_range.mp hj
      rw [hv2_eq j hj_lt]
      exact hv₂ ⟨j, hj_lt⟩

private noncomputable def validPrefixes (n : ℕ) (k : ℕ → ℕ) (r : ℕ) :
    Finset (Fin (stageLen k r) → Fin n) :=
  by classical exact Finset.univ.filter (IsValidStagePrefix k r)

private lemma validPrefixes_card_eq {n : ℕ} (k : ℕ → ℕ) {r : ℕ} (hr : r ≤ n) :
    (validPrefixes n k r).card = ∏ m ∈ Finset.range r, m ^ (k m) * (n - m) := by
  classical
  induction r with
  | zero =>
    have huniv : validPrefixes n k 0 = Finset.univ := by
      ext v
      simp [validPrefixes, IsValidStagePrefix]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have h0 : stageLen k 0 = 0 := rfl
    rw [h0, Fintype.card_fin, pow_zero]
    simp
  | succ r ih =>
    have hr_le : r ≤ n := Nat.le_of_succ_le hr
    let fiber : (Fin (stageLen k r) → Fin n) → Finset ((Fin (k r) → Fin n) × Fin n) :=
      fun v₁ =>
        (Fintype.piFinset fun _ : Fin (k r) => prefixSeen v₁ (stageLen k r)) ×ˢ
          (Finset.univ \ prefixSeen v₁ (stageLen k r))
    let emb : (Σ _ : Fin (stageLen k r) → Fin n, (Fin (k r) → Fin n) × Fin n) →
        (Fin (stageLen k (r + 1)) → Fin n) :=
      fun p => concatStage k r p.1 p.2.1 p.2.2
    have hemb_inj : Function.Injective emb := by
      have heq : emb = (concatStageEquiv k r) ∘ (Equiv.sigmaEquivProd _ _) := rfl
      rw [heq]
      exact (concatStageEquiv k r).injective.comp (Equiv.sigmaEquivProd _ _).injective
    have himg : ((validPrefixes n k r).sigma fiber).image emb = validPrefixes n k (r + 1) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_sigma, validPrefixes, Finset.mem_filter,
        Finset.mem_univ, true_and, fiber, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨v₁, v₂, x⟩, ⟨hv₁, hv₂, hx⟩, rfl⟩
        exact (isValidStagePrefix_concatStage_iff k r v₁ v₂ x).mpr ⟨hv₁, hv₂, hx⟩
      · intro hv
        obtain ⟨⟨v₁, v₂, x⟩, rfl⟩ := (concatStageEquiv k r).surjective v
        obtain ⟨hv₁, hv₂, hx⟩ := (isValidStagePrefix_concatStage_iff k r v₁ v₂ x).mp hv
        exact ⟨⟨v₁, v₂, x⟩, ⟨hv₁, hv₂, hx⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_sigma]
    have hfiber_card : ∀ v₁ ∈ validPrefixes n k r,
        (fiber v₁).card = r ^ (k r) * (n - r) := by
      intro v₁ hv₁
      simp only [validPrefixes, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁
      have hcardS : (prefixSeen v₁ (stageLen k r)).card = r :=
        prefixSeen_stageLen_card_of_isValid hv₁ le_rfl
      rw [Finset.card_product, Fintype.card_piFinset,
        Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hcardS]
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, ih hr_le,
      Finset.prod_range_succ]

private def prefixCylinder {n L : ℕ} (v : Fin L → Fin n) : Set (ℕ → Fin n) :=
  {ω : ℕ → Fin n | ∀ i : Fin L, ω i.1 = v i}

private lemma prefixCylinder_eq_pi {n L : ℕ} (v : Fin L → Fin n) :
    prefixCylinder v =
      ((Finset.range L : Finset ℕ) : Set ℕ).pi
        (fun t => if h : t < L then ({v ⟨t, h⟩} : Set (Fin n)) else Set.univ) := by
  ext ω
  simp only [prefixCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h t ht
    rw [dite_eq_left ht, Set.mem_singleton_iff]
    exact h ⟨t, ht⟩
  · intro h i
    have hi := h i.1 i.2
    rwa [dite_eq_left i.2, Set.mem_singleton_iff] at hi

private lemma measurableSet_prefixCylinder {n L : ℕ} (v : Fin L → Fin n) :
    MeasurableSet (prefixCylinder v) := by
  rw [prefixCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun t _ => by
    split_ifs <;> simp

private lemma couponLaw_pi {n : ℕ} (p : StdSimplex ℝ≥0 (Fin n))
    (s : Finset ℕ) (t : ℕ → Set (Fin n)) (ht : ∀ r ∈ s, MeasurableSet (t r)) :
    couponLaw p ((s : Set ℕ).pi t) =
      ∏ r ∈ s, TauCeti.Probability.categoricalMeasure p (t r) := by
  change Measure.infinitePi (fun _ : ℕ => TauCeti.Probability.categoricalMeasure p)
    ((s : Set ℕ).pi t) = _
  exact Measure.infinitePi_pi _ ht

private lemma couponLaw_uniform_prefixCylinder (n : ℕ) [NeZero n] {L : ℕ}
    (v : Fin L → Fin n) :
    couponLaw (uniformSimplex n) (prefixCylinder v) = ((n : ℝ≥0∞)⁻¹) ^ L := by
  rw [prefixCylinder_eq_pi,
    couponLaw_pi _ _ _ (fun t _ => by split_ifs <;> simp)]
  have hprod :
      (∏ t ∈ Finset.range L, TauCeti.Probability.categoricalMeasure (uniformSimplex n)
        (if h : t < L then ({v ⟨t, h⟩} : Set (Fin n)) else Set.univ)) =
      ∏ _t ∈ Finset.range L, ((n : ℝ≥0∞)⁻¹) := by
    refine Finset.prod_congr rfl fun t ht => ?_
    have htL : t < L := Finset.mem_range.mp ht
    rw [dite_eq_left htL, TauCeti.Probability.categoricalMeasure_singleton, uniformSimplex_weights,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne n)), ENNReal.coe_natCast]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- The success probability `(n - m) / n` of collecting a previously unseen coupon when `m`
distinct coupon types have already been collected out of `n`. -/
noncomputable def stageSuccessProb (n : ℕ) (m : Fin n) : unitInterval :=
  ⟨((n - m.1 : ℕ) : ℝ) / n,
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n m.1) (Nat.cast_nonneg _)⟩

/-- Real coercion of `stageSuccessProb`. -/
@[simp]
lemma stageSuccessProb_coe (n : ℕ) (m : Fin n) :
    (stageSuccessProb n m : ℝ) = ((n - m.1 : ℕ) : ℝ) / n :=
  rfl

/-- Every stage success probability is strictly positive (`≠ 0`). -/
lemma stageSuccessProb_ne_zero (n : ℕ) (m : Fin n) :
    stageSuccessProb n m ≠ 0 := by
  intro h0
  have hcoe : (stageSuccessProb n m : ℝ) = 0 := congrArg Subtype.val h0
  rw [stageSuccessProb_coe] at hcoe
  have hnum : (0 : ℝ) < ((n - m.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt m.2)
  have hden : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt m.2)
  exact (div_pos hnum hden).ne' hcoe

/-- Joint cylinder PMF of the stage waiting times `(stageWait ω 0, ..., stageWait ω (n - 1))`
under `couponLaw (uniformSimplex n)`. -/
theorem couponLaw_uniform_stageWait_eq_succ (n : ℕ) [NeZero n] (k : Fin n → ℕ) :
    couponLaw (uniformSimplex n) {ω | ∀ m : Fin n, stageWait ω m = k m + 1} =
      ∏ m : Fin n, geometricMeasure (stageSuccessProb n m) {k m} := by
  classical
  let kExt : ℕ → ℕ := fun m => if h : m < n then k ⟨m, h⟩ else 0
  let L : ℕ := stageLen kExt n
  have hevent : {ω : ℕ → Fin n | ∀ m : Fin n, stageWait ω m = k m + 1} =
      ⋃ v ∈ validPrefixes n kExt n, prefixCylinder v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, validPrefixes,
      Finset.mem_filter, Finset.mem_univ, true_and, prefixCylinder]
    rw [forall_stageWait_eq_succ_iff]
    constructor
    · intro hv
      exact ⟨fun i => ω i.1, hv, fun _ => rfl⟩
    · rintro ⟨v, hv, hωv⟩
      have hfn : (fun i : Fin L => ω i.1) = v := funext hωv
      rw [hfn]
      exact hv
  have hdisj : Set.PairwiseDisjoint (validPrefixes n kExt n : Set (Fin L → Fin n))
      prefixCylinder := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext i
    exact (h1 i).symm.trans (h2 i)
  rw [hevent, measure_biUnion_finset hdisj (fun v _ => measurableSet_prefixCylinder v)]
  simp_rw [couponLaw_uniform_prefixCylinder]
  rw [Finset.sum_const, nsmul_eq_mul, validPrefixes_card_eq kExt le_rfl]
  have hL : L = ∑ m : Fin n, (k m + 1) := by
    change stageLen kExt n = ∑ m : Fin n, (k m + 1)
    rw [stageLen_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun m : ℕ => kExt m + 1) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [kExt, m.2]
  have hprod_nat : (∏ m ∈ Finset.range n, m ^ (kExt m) * (n - m)) =
      ∏ m : Fin n, m.1 ^ (k m) * (n - m.1) := by
    rw [← Fin.prod_univ_eq_prod_range (fun m : ℕ => m ^ kExt m * (n - m)) n]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [kExt, m.2]
  rw [hL, hprod_nat]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [geometricMeasure_singleton (stageSuccessProb_ne_zero n m)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1_sub : 1 - (stageSuccessProb n m : ℝ) = (m.1 : ℝ) / (n : ℝ) := by
    rw [stageSuccessProb_coe, Nat.cast_sub m.2.le]
    field_simp
    ring
  rw [h1_sub, stageSuccessProb_coe]
  have hinv : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_inv_of_pos hn_pos]
  have hm_cast : (m.1 : ℝ≥0∞) = ENNReal.ofReal (m.1 : ℝ) := (ENNReal.ofReal_natCast m.1).symm
  have hnm_cast : (n : ℝ≥0∞) - (m.1 : ℝ≥0∞) = ENNReal.ofReal ((n - m.1 : ℕ) : ℝ) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast m.1,
      ← ENNReal.ofReal_sub _ (Nat.cast_nonneg _), Nat.cast_sub m.2.le]
  rw [hinv, hnm_cast, hm_cast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hn_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))]
  congr 1
  rw [pow_succ]
  ring

/-! ### Measurability, Product Law, Independence, and Moments -/

private lemma measurableSet_seenUpTo_eq {n : ℕ} (t : ℕ) (S : Finset (Fin n)) :
    MeasurableSet {ω : ℕ → Fin n | seenUpTo ω t = S} := by
  have heq : {ω : ℕ → Fin n | seenUpTo ω t = S} =
      (⋂ r ∈ Finset.range t, (fun ω : ℕ → Fin n => ω r) ⁻¹' (S : Set (Fin n))) ∩
        (⋂ j ∈ S, ⋃ r ∈ Finset.range t, (fun ω : ℕ → Fin n => ω r) ⁻¹' {j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff,
      Finset.ext_iff, mem_seenUpTo_iff]
    simp_rw [exists_prop]
    constructor
    · intro h
      refine ⟨fun r hr => (h (ω r)).mp ⟨r, hr, rfl⟩, fun j hj => (h j).mpr hj⟩
    · rintro ⟨h1, h2⟩ j
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact h1 r hr
      · exact h2 j
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      measurable_pi_apply r S.measurableSet
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (Finset.range t).measurableSet_biUnion fun r _ =>
        measurable_pi_apply r (measurableSet_singleton j)

private lemma measurableSet_seenUpTo_card_eq {n : ℕ} (t m : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | (seenUpTo ω t).card = m} := by
  classical
  have heq : {ω : ℕ → Fin n | (seenUpTo ω t).card = m} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = m),
        {ω : ℕ → Fin n | seenUpTo ω t = S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun h => ⟨seenUpTo ω t, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩
  rw [heq]
  exact (Finset.univ.filter (fun S : Finset (Fin n) => S.card = m)).measurableSet_biUnion
    fun S _ => measurableSet_seenUpTo_eq t S

private lemma measurableSet_stageHit_eq_succ {n : ℕ} (m k : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | stageHit ω m = k + 1} := by
  classical
  have heq : {ω : ℕ → Fin n | stageHit ω m = k + 1} =
      {ω : ℕ → Fin n | (seenUpTo ω (k + 1)).card = m} ∩
        ⋂ t ∈ Finset.range (k + 1), {ω : ℕ → Fin n | (seenUpTo ω t).card = m}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_compl_iff]
    constructor
    · intro h
      have hex : ∃ u, (seenUpTo ω u).card = m := by
        by_contra hno
        simp [stageHit, hno] at h
      rw [stageHit, dite_eq_left hex] at h
      refine ⟨h ▸ Nat.find_spec hex, fun t ht => Nat.find_min hex (by omega)⟩
    · rintro ⟨hk1, hlt⟩
      have hex : ∃ u, (seenUpTo ω u).card = m := ⟨k + 1, hk1⟩
      rw [stageHit, dite_eq_left hex]
      refine le_antisymm (Nat.find_min' hex hk1) ?_
      by_contra! hfind
      exact hlt (Nat.find hex) hfind (Nat.find_spec hex)
  rw [heq]
  refine (measurableSet_seenUpTo_card_eq (k + 1) m).inter ?_
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    (measurableSet_seenUpTo_card_eq t m).compl

private lemma measurable_stageHit {n : ℕ} (m : ℕ) :
    Measurable (fun ω : ℕ → Fin n => stageHit ω m) := by
  refine measurable_to_countable' fun k => ?_
  rcases k with _ | k
  · have hcompl : (fun ω : ℕ → Fin n => stageHit ω m) ⁻¹' {0} =
        (⋃ k : ℕ, {ω : ℕ → Fin n | stageHit ω m = k + 1})ᶜ := by
      ext ω
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      cases h : stageHit ω m <;> simp [h]
    rw [hcompl]
    exact MeasurableSet.compl (MeasurableSet.iUnion (measurableSet_stageHit_eq_succ m))
  · exact measurableSet_stageHit_eq_succ m k

private lemma measurable_stageWait {n : ℕ} (m : ℕ) :
    Measurable (fun ω : ℕ → Fin n => stageWait ω m) :=
  (measurable_stageHit (m + 1)).sub (measurable_stageHit m)

/-- Almost surely under `couponLaw (uniformSimplex n)`, every stage waiting time `stageWait ω m`
(`m : Fin n`) is at least `1`. -/
lemma ae_one_le_stageWait (n : ℕ) [NeZero n] (m : Fin n) :
    ∀ᵐ ω ∂couponLaw (uniformSimplex n), 1 ≤ stageWait ω m := by
  have hpos : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := by
    intro j
    rw [uniformSimplex_weights]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  filter_upwards [ae_exists_hit (uniformSimplex n) hpos] with ω hω
  have hlt := stageHit_lt_stageHit_succ hω m.2
  rw [stageWait]
  omega

/-- The vector `(stageWait ω 0 - 1, ..., stageWait ω (n - 1) - 1)` has the product distribution
`Measure.pi (fun m => geometricMeasure (stageSuccessProb n m))` under
`couponLaw (uniformSimplex n)`. -/
theorem map_stageWait_sub_one_eq_pi (n : ℕ) [NeZero n] :
    (couponLaw (uniformSimplex n)).map (fun ω (m : Fin n) => stageWait ω m - 1) =
      Measure.pi (fun m => geometricMeasure (stageSuccessProb n m)) := by
  have hmeas : Measurable (fun ω : ℕ → Fin n => fun m : Fin n => stageWait ω m - 1) :=
    Measurable.of_eval fun m => (measurable_stageWait m).sub measurable_const
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton k), Measure.pi_singleton,
    ← couponLaw_uniform_stageWait_eq_succ]
  have hae_all : ∀ᵐ ω ∂couponLaw (uniformSimplex n), ∀ m : Fin n, 1 ≤ stageWait ω m :=
    ae_all_iff.mpr (ae_one_le_stageWait n)
  have hnull : couponLaw (uniformSimplex n) {ω | ¬ ∀ m : Fin n, 1 ≤ stageWait ω m} = 0 :=
    ae_iff.mp hae_all
  have hpre : (fun ω : ℕ → Fin n => fun m : Fin n => stageWait ω m - 1) ⁻¹' {k} =
      {ω : ℕ → Fin n | ∀ m : Fin n, stageWait ω m - 1 = k m} := by
    ext ω
    simp [funext_iff]
  rw [hpre]
  apply le_antisymm
  · calc
      couponLaw (uniformSimplex n) {ω | ∀ m : Fin n, stageWait ω m - 1 = k m} ≤
          couponLaw (uniformSimplex n)
            ({ω | ∀ m : Fin n, stageWait ω m = k m + 1} ∪
              {ω | ¬ ∀ m : Fin n, 1 ≤ stageWait ω m}) := by
        refine measure_mono fun ω hω => ?_
        rw [Set.mem_ofPred_eq] at hω
        by_cases h1 : ∀ m : Fin n, 1 ≤ stageWait ω m
        · exact Or.inl fun m => by have := h1 m; have := hω m; omega
        · exact Or.inr h1
      _ ≤ couponLaw (uniformSimplex n) {ω | ∀ m : Fin n, stageWait ω m = k m + 1} +
            couponLaw (uniformSimplex n) {ω | ¬ ∀ m : Fin n, 1 ≤ stageWait ω m} :=
          measure_union_le _ _
      _ = couponLaw (uniformSimplex n) {ω | ∀ m : Fin n, stageWait ω m = k m + 1} := by
          rw [hnull, add_zero]
  · refine measure_mono fun ω hω m => ?_
    rw [Set.mem_ofPred_eq] at hω
    rw [hω m, Nat.add_sub_cancel]

/-- Each shifted waiting time `stageWait ω m - 1` (`m : Fin n`) follows
`geometricMeasure (stageSuccessProb n m)` under `couponLaw (uniformSimplex n)`. -/
lemma hasLaw_stageWait_sub_one (n : ℕ) [NeZero n] (m : Fin n) :
    HasLaw (fun ω => stageWait ω m - 1) (geometricMeasure (stageSuccessProb n m))
      (couponLaw (uniformSimplex n)) := by
  have hmeas_vec : Measurable (fun ω : ℕ → Fin n => fun j : Fin n => stageWait ω j - 1) :=
    Measurable.of_eval fun j => (measurable_stageWait j).sub measurable_const
  have hmeas_m : Measurable (fun ω : ℕ → Fin n => stageWait ω m - 1) :=
    (measurable_stageWait m).sub measurable_const
  refine ⟨hmeas_m.aemeasurable, ?_⟩
  have hcomp : (fun ω : ℕ → Fin n => stageWait ω m - 1) =
      (Function.eval m) ∘ (fun ω : ℕ → Fin n => fun j : Fin n => stageWait ω j - 1) :=
    rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply m) hmeas_vec,
    map_stageWait_sub_one_eq_pi,
    (measurePreserving_eval (fun j => geometricMeasure (stageSuccessProb n j)) m).map_eq]

/-- Expectation of the stage waiting time `stageWait ω m` under `couponLaw (uniformSimplex n)`. -/
lemma integral_stageWait (n : ℕ) [NeZero n] (m : Fin n) :
    (couponLaw (uniformSimplex n))[fun ω => (stageWait ω m : ℝ)] =
      (n : ℝ) / (n - m.1 : ℕ) := by
  rw [integral_shiftedGeometric (stageSuccessProb_ne_zero n m)
    (hasLaw_stageWait_sub_one n m) (ae_one_le_stageWait n m),
    stageSuccessProb_coe, inv_div]

/-- Variance of the stage waiting time `stageWait ω m` under `couponLaw (uniformSimplex n)`. -/
lemma variance_stageWait (n : ℕ) [NeZero n] (m : Fin n) :
    variance (fun ω => (stageWait ω m : ℝ)) (couponLaw (uniformSimplex n)) =
      (m.1 : ℝ) * n / ((n - m.1 : ℕ) : ℝ) ^ 2 := by
  rw [variance_shiftedGeometric (stageSuccessProb_ne_zero n m)
    (hasLaw_stageWait_sub_one n m) (ae_one_le_stageWait n m),
    stageSuccessProb_coe]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnm_ne : ((n - m.1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt m.2).ne'
  rw [Nat.cast_sub m.2.le]
  field_simp
  ring

/-- Square-integrability (`MemLp ... 2`) of each stage waiting time `stageWait ω m` under
`couponLaw (uniformSimplex n)`. -/
lemma memLp_stageWait_two (n : ℕ) [NeZero n] (m : Fin n) :
    MemLp (fun ω => (stageWait ω m : ℝ)) 2 (couponLaw (uniformSimplex n)) := by
  exact_mod_cast memLp_shiftedGeometric (stageSuccessProb_ne_zero n m)
    (hasLaw_stageWait_sub_one n m) (ae_one_le_stageWait n m) 2

/-- Mutual independence of the stage waiting times `(fun m ω => (stageWait ω m : ℝ))` under
`couponLaw (uniformSimplex n)`. -/
lemma iIndepFun_stageWait (n : ℕ) [NeZero n] :
    iIndepFun (fun (m : Fin n) ω => (stageWait ω m : ℝ)) (couponLaw (uniformSimplex n)) := by
  have hindep_sub : iIndepFun (fun (m : Fin n) ω => stageWait ω m - 1)
      (couponLaw (uniformSimplex n)) := by
    refine (iIndepFun_iff_hasLaw_pi_pi (hasLaw_stageWait_sub_one n)).mpr ?_
    refine ⟨(Measurable.of_eval fun (m : Fin n) =>
      (measurable_stageWait m.1).sub measurable_const).aemeasurable,
      map_stageWait_sub_one_eq_pi n⟩
  have hindep_add :=
    hindep_sub.comp (fun (_ : Fin n) (k : ℕ) => (k : ℝ) + 1) (fun _ => Measurable.of_discrete)
  refine (iIndepFun_congr fun m => ?_).mp hindep_add
  filter_upwards [ae_one_le_stageWait n m] with ω hω
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hω, Nat.cast_one, sub_add_cancel]

/-! ### Expectation and Variance of `collectionTime` via Stage Decomposition -/

private lemma ae_collectionTime_eq_sum_stageWait (n : ℕ) [NeZero n] :
    (fun ω => (collectionTime ω : ℝ)) =ᵐ[couponLaw (uniformSimplex n)]
      fun ω => ∑ m : Fin n, (stageWait ω m : ℝ) := by
  have hpos : ∀ j : Fin n, 0 < (uniformSimplex n).weights j := by
    intro j
    rw [uniformSimplex_weights]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  filter_upwards [ae_exists_hit (uniformSimplex n) hpos] with ω hω
  exact_mod_cast collectionTime_eq_sum_stageWait hω

private lemma sum_inv_sub_eq_harmonic (n : ℕ) :
    (∑ m : Fin n, (((n - m.1 : ℕ) : ℝ))⁻¹) = (harmonic n : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (((n - m : ℕ) : ℝ))⁻¹) n]
  have href : ∀ p : ℕ, (∑ m ∈ Finset.range p, (((p - m : ℕ) : ℝ))⁻¹) =
      ∑ m ∈ Finset.range p, (((m + 1 : ℕ) : ℝ))⁻¹ := by
    intro p
    have h := Finset.sum_range_reflect (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) p
    rw [← h]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < p := Finset.mem_range.mp hm
    have hidx : p - 1 - m + 1 = p - m := by omega
    rw [hidx]
  rw [href n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

private lemma sum_inv_sub_sq_eq_genHarmonic (n : ℕ) :
    (∑ m : Fin n, (((n - m.1 : ℕ) : ℝ) ^ 2)⁻¹) = Harmonic.genHarmonic n 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (((n - m : ℕ) : ℝ) ^ 2)⁻¹) n,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Harmonic.genHarmonic_natCast_eq_sum_range]
  have href : (∑ m ∈ Finset.range n, (((n - m : ℕ) : ℝ) ^ 2)⁻¹) =
      ∑ m ∈ Finset.range n, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := Finset.sum_range_reflect (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) n
    rw [← h]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hidx : n - 1 - m + 1 = n - m := by omega
    rw [hidx]
  rw [href]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [one_div]

/-- Expectation of the uniform coupon collection time via the sum of geometric waiting times:
`E[collectionTime] = n * H_n`. -/
theorem integral_collectionTime_uniform_eq_harmonic (n : ℕ) [NeZero n] :
    (couponLaw (uniformSimplex n))[fun ω => (collectionTime ω : ℝ)] =
      (n : ℝ) * harmonic n := by
  rw [integral_congr_ae (ae_collectionTime_eq_sum_stageWait n),
    integral_finsetSum Finset.univ fun m _ => (memLp_stageWait_two n m).integrable one_le_two]
  simp_rw [integral_stageWait, div_eq_mul_inv, ← Finset.mul_sum, sum_inv_sub_eq_harmonic]

/-- Variance of the uniform coupon collection time via independence of the geometric waiting times:
`Var(collectionTime) = n^2 * H_{n,2} - n * H_n`. -/
theorem variance_collectionTime_uniform_eq (n : ℕ) [NeZero n] :
    variance (fun ω => (collectionTime ω : ℝ)) (couponLaw (uniformSimplex n)) =
      (n : ℝ) ^ 2 * Harmonic.genHarmonic n 2 - (n : ℝ) * harmonic n := by
  rw [variance_congr (ae_collectionTime_eq_sum_stageWait n)]
  have hsum_fn : (fun ω : ℕ → Fin n => ∑ m : Fin n, (stageWait ω m : ℝ)) =
      ∑ m : Fin n, fun ω : ℕ → Fin n => (stageWait ω m : ℝ) := by
    ext ω
    simp
  rw [hsum_fn, IndepFun.variance_sum (fun m _ => memLp_stageWait_two n m)
    (fun i _ j _ hij => (iIndepFun_stageWait n).indepFun hij)]
  simp_rw [variance_stageWait]
  have hterm : ∀ m : Fin n, (m.1 : ℝ) * n / ((n - m.1 : ℕ) : ℝ) ^ 2 =
      (n : ℝ) ^ 2 * (((n - m.1 : ℕ) : ℝ) ^ 2)⁻¹ - (n : ℝ) * (((n - m.1 : ℕ) : ℝ))⁻¹ := by
    intro m
    have hnm_ne : ((n - m.1 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt m.2).ne'
    rw [Nat.cast_sub m.2.le]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_inv_sub_sq_eq_genHarmonic, sum_inv_sub_eq_harmonic]

/-! ### Counterexample for 1-Based Stage Indexing -/

/-- Expectation of `collectionTime` at `n = 2` equals `3`. -/
lemma integral_collectionTime_uniform_two :
    (couponLaw (uniformSimplex 2))[fun ω => (collectionTime ω : ℝ)] = 3 := by
  rw [integral_collectionTime_uniform_eq_harmonic 2]
  have hh2 : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic_succ]
  rw [hh2]
  norm_num

/-- Counterexample showing that truncating the 1-based sum to `m ∈ Finset.Icc 1 (n - 1)`
(at `n = 2`) omits `m = 0` (`stageWait ω 0 = 1`) and yields expectation
`2 ≠ 3 = E[collectionTime]`. -/
theorem stageWait_sum_one_based_trunc_ne :
    (couponLaw (uniformSimplex 2))[fun ω => ∑ m ∈ Finset.Icc 1 (2 - 1), (stageWait ω m : ℝ)] ≠
      (couponLaw (uniformSimplex 2))[fun ω => (collectionTime ω : ℝ)] := by
  have hIcc : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
  have hsum_fn : (fun ω : ℕ → Fin 2 => ∑ m ∈ Finset.Icc 1 (2 - 1), (stageWait ω m : ℝ)) =
      fun ω => (stageWait ω (1 : Fin 2) : ℝ) := by
    ext ω
    rw [hIcc, Finset.sum_singleton]
    rfl
  rw [hsum_fn, integral_stageWait 2 (1 : Fin 2), integral_collectionTime_uniform_two]
  norm_num

/-- Pointwise counterexample at `n = 2`: on the alternating sequence `0, 1, 0, 1, ...`,
`collectionTime ω = 2` whereas `∑ m ∈ Finset.Icc 1 (2 - 1), stageWait ω m = 1`. -/
theorem stageWait_sum_one_based_pointwise_ne :
    ∃ ω : ℕ → Fin 2, (∑ m ∈ Finset.Icc 1 (2 - 1), stageWait ω m) ≠ collectionTime ω := by
  refine ⟨fun k => ⟨k % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have hω : ∀ j : Fin 2, ∃ r, (⟨r % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = j := by
    intro j
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hcol : collectionTime (fun k : ℕ => ⟨k % 2, Nat.mod_lt _ (by decide)⟩) =
      stageWait (fun k : ℕ => ⟨k % 2, Nat.mod_lt _ (by decide)⟩) 0 +
        stageWait (fun k : ℕ => ⟨k % 2, Nat.mod_lt _ (by decide)⟩) 1 := by
    rw [collectionTime_eq_sum_range_stageWait hω, Finset.sum_range_succ, Finset.sum_range_one]
  have hIcc : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton, hcol, stageWait_zero_eq_one]
  omega

end Papers.arxiv_2003_04720
