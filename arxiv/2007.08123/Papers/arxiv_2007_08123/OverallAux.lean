module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.Defs
public import Papers.arxiv_2007_08123.Partition2D
public import Papers.arxiv_2007_08123.GridWalk
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Auxiliary Analytic, Rank, B-Tree, and Sorted-List Primitives for Theorem 1

This module provides the shared analytic inequalities (`O(√(n / log n) · log n) = O(√(n log n))`),
finite-product linearity of expectation (`sum_pi_expectation_le`), coordinate-rank B-tree
characterizations, Pareto-optimality of global rank-product extrema, rigidity of untouched 2D
grid cells, and `TimeM ℕ` sorted-pair list utilities used by `OverallGrid.lean` and `Overall.lean`
to prove **Theorem 1** (`main.tex:290-296`) of David Eppstein's *Dynamic Products of Ranks*
(`arXiv:2007.08123`).

## Main definitions
* `btToListM`, `dedupNatM`, `mergeSortedPairsM`, `insertSortedPairM`, `shiftPairsM`,
  `blockBoundsM`, `partitionByBoundsM`: timed `TimeM ℕ` primitives for 2D cell repartitioning.

## Main results
* `nat_log2_add_one_le_four_real_log`, `sqrt_div_log_mul_log`, `real_log_le_two_sqrt_mul_log`,
  `one_le_two_sqrt_mul_log`, `sum_pi_expectation_le`: analytic and expectation bounds.
* `btree_rank_eq_rankX`, `btree_rank_eq_rankY`, `rankX_applyUpdate_eq`, `rankY_applyUpdate_eq`:
  exact rank lookup and single-update rank-shift identities.
* `isMinimal_of_rankProduct_min`, `isMaximal_of_rankProduct_max`, `untouched_cell_isRigidStep`.
* `btToListM_spec`, `dedupNatM_spec`, `mergeSortedPairsM_spec`, `insertSortedPairM_spec`,
  `shiftPairsM_spec`, `blockBoundsM_spec`, `partitionByBoundsM_spec`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 1: Analytic `√(n log n)` Bounds and Finite-Product Expectation -/

/-- For all `n ≥ 1`, `Nat.log 2 (n + 2) + 1 ≤ 4 * Real.log (n + 2)`. -/
theorem nat_log2_add_one_le_four_real_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : ((2 : ℝ) ^ Nat.log 2 (n + 2)) ≤ (n : ℝ) + 2 := by exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 (n + 2)) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog_le
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (1 / 2 : ℝ) < Real.log ((n : ℝ) + 2) := by
    have h1 : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have hmul : (Nat.log 2 (n + 2) : ℝ) * (1 / 2) ≤ (Nat.log 2 (n + 2) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le hnn
  push_cast
  linarith

/-- For all `n ≥ 1`, `√(n / log (n + 2)) * log (n + 2) = √(n * log (n + 2))`. -/
theorem sqrt_div_log_mul_log {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2) =
      Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2)
      = Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) *
          Real.sqrt (Real.log ((n : ℝ) + 2) ^ 2) := by
        rw [Real.sqrt_sq hlog_pos.le]
    _ = Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ^ 2) := by
        rw [← Real.sqrt_mul (div_nonneg hn_nn hlog_pos.le)]
    _ = Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
        congr 1; field_simp [hlog_pos.ne']

/-- For all `n ≥ 1`, `Real.log (n + 2) ≤ 2 * √(n * log (n + 2))`. -/
theorem real_log_le_two_sqrt_mul_log {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 2)
    linarith
  have hsq : Real.log ((n : ℝ) + 2) ^ 2 ≤
    (2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log ((n : ℝ) + 2))]

/-- For all `n ≥ 1`, `1 ≤ 2 * √(n * log (n + 2))`. -/
theorem one_le_two_sqrt_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    le_trans hlog2.le (Real.log_le_log (by norm_num) (by linarith))
  have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log ((n : ℝ) + 2))]

/-- Combined bound: `(√(n / log (n + 2)) + 1) * (Nat.log 2 (n + 2) + 1) ≤ 12 * √(n log (n + 2))`. -/
theorem sqrt_div_log_add_one_mul_log_le {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤
      12 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hlog := nat_log2_add_one_le_four_real_log hn
  have hmul := sqrt_div_log_mul_log hn
  have hlin := real_log_le_two_sqrt_mul_log hn
  have hnn : 0 ≤ Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1 := by positivity
  calc (Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1) * ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
      ≤ (Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1) * (4 * Real.log ((n : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hlog hnn
    _ = 4 * (Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) * Real.log ((n : ℝ) + 2)) +
          4 * Real.log ((n : ℝ) + 2) := by ring
    _ = 4 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) + 4 * Real.log ((n : ℝ) + 2) := by
        rw [hmul]
    _ ≤ 12 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by linarith

/-- Exact linearity of expectation over a finite dependent product `(i : Fin m) → α i`. -/
theorem sum_pi_expectation_le {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (f : ∀ i : Fin m, α i → ℕ) (B : Fin m → ℕ)
    (hf : ∀ i : Fin m, (∑ x : α i, f i x) ≤ B i * Fintype.card (α i)) :
    (∑ ω : (i : Fin m) → α i, ∑ i : Fin m, f i (ω i)) ≤
      (∑ i : Fin m, B i) * Fintype.card ((i : Fin m) → α i) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let e : ((j : Fin m) → α j) ≃ α i × ((j : {j : Fin m // j ≠ i}) → α j) :=
    Equiv.piSplitAt i α
  have hcard : Fintype.card ((j : Fin m) → α j) =
      Fintype.card (α i) * Fintype.card ((j : {j : Fin m // j ≠ i}) → α j) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : (∑ ω : (j : Fin m) → α j, f i (ω i)) =
      (∑ x : α i, f i x) * Fintype.card ((j : {j : Fin m // j ≠ i}) → α j) := by
    have h1 := Fintype.sum_equiv e (fun ω ↦ f i (ω i)) (fun p ↦ f i p.1) (fun _ ↦ rfl)
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _
  rw [hsum, hcard, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hf i)

/-! ### Section 2: Coordinate Ranks, Pareto Optimality, and Untouched Cell Rigidity -/

/-- Exact `x`-rank lookup via `BTree.rank` on `st.partX.elemTree`. -/
theorem btree_rank_eq_rankX {st : DynPartition2D} (h : st.Valid) {p : Point2D} (hp : p ∈ st.pts) :
    BTree.rank p.1 st.partX.elemTree + 1 = rankX st.pts p := by
  obtain ⟨hdist, hpx, _, hmemX, _⟩ := h
  have hr := BTree.rank_eq hpx.1.elem_wf p.1
  have hnd : st.partX.elems.Nodup := hpx.1.elem_wf.sorted.nodup_keys
  have hrx := rankX_eq_countP_lt_add_one hdist hp st.partX.elems hnd hmemX
  have hlen : (st.partX.elemTree.toList.filter (fun kv ↦ decide (kv.1 < p.1))).length =
      st.partX.elems.countP (fun x ↦ decide (x < p.1)) := by
    rw [List.countP_eq_length_filter]
    simp only [DynPartition1D.elems_eq, BTree.keys, List.filter_map, List.length_map]
    rfl
  rw [hr, SortedAssoc.rank_def, hlen, ← hrx]

/-- Exact `y`-rank lookup via `BTree.rank` on `st.partY.elemTree`. -/
theorem btree_rank_eq_rankY {st : DynPartition2D} (h : st.Valid) {p : Point2D} (hp : p ∈ st.pts) :
    BTree.rank p.2 st.partY.elemTree + 1 = rankY st.pts p := by
  obtain ⟨hdist, _, hpy, _, hmemY⟩ := h
  have hr := BTree.rank_eq hpy.1.elem_wf p.2
  have hnd : st.partY.elems.Nodup := hpy.1.elem_wf.sorted.nodup_keys
  have hry := rankY_eq_countP_lt_add_one hdist hp st.partY.elems hnd hmemY
  have hlen : (st.partY.elemTree.toList.filter (fun kv ↦ decide (kv.1 < p.2))).length =
      st.partY.elems.countP (fun y ↦ decide (y < p.2)) := by
    rw [List.countP_eq_length_filter]
    simp only [DynPartition1D.elems_eq, BTree.keys, List.filter_map, List.length_map]
    rfl
  rw [hr, SortedAssoc.rank_def, hlen, ← hry]

/-- Exact `x`-rank update under inserting a point `p` with fresh coordinates. -/
theorem rankX_insert_eq {P : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    {p q : Point2D} (hpX : ∀ r ∈ P, r.1 ≠ p.1) (hpY : ∀ r ∈ P, r.2 ≠ p.2) (hq : q ∈ P) :
    (rankX (insert p P) q : ℝ) = (rankX P q : ℝ) + if p.1 < q.1 then 1 else 0 := by
  classical
  have hdist' : HasDistinctCoords ((insert p P : Finset Point2D) : Set Point2D) := by
    refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hpX b hb hab.symm).elim
      · exact (hpX a ha hab).elim
      · exact hdist.1 ha hb hab
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hpY b hb hab.symm).elim
      · exact (hpY a ha hab).elim
      · exact hdist.2 ha hb hab
  let ks := (P.image Prod.fst).toList
  have hnd : ks.Nodup := Finset.nodup_toList _
  have hmem : ∀ x, x ∈ ks ↔ ∃ r ∈ P, r.1 = x := by
    intro x; simp [ks]
  have hp_not : p.1 ∉ ks := by
    intro hm; obtain ⟨r, hr, hrx⟩ := (hmem p.1).mp hm; exact hpX r hr hrx
  have hnd' : (p.1 :: ks).Nodup := List.nodup_cons.mpr ⟨hp_not, hnd⟩
  have hmem' : ∀ x, x ∈ p.1 :: ks ↔ ∃ r ∈ insert p P, r.1 = x := by
    intro x; simp only [List.mem_cons, hmem, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨r, Or.inr hr, rfl⟩
    · rintro ⟨r, rfl | hr, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩
  have h1 := rankX_eq_countP_lt_add_one hdist hq ks hnd hmem
  have h2 := rankX_eq_countP_lt_add_one hdist' (Finset.mem_insert_of_mem hq) (p.1 :: ks) hnd' hmem'
  rw [h2, h1, List.countP_cons]
  by_cases hlt : p.1 < q.1
  · simp only [hlt, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      add_zero]

/-- Exact `y`-rank update under inserting a point `p` with fresh coordinates. -/
theorem rankY_insert_eq {P : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    {p q : Point2D} (hpX : ∀ r ∈ P, r.1 ≠ p.1) (hpY : ∀ r ∈ P, r.2 ≠ p.2) (hq : q ∈ P) :
    (rankY (insert p P) q : ℝ) = (rankY P q : ℝ) + if p.2 < q.2 then 1 else 0 := by
  classical
  have hdist' : HasDistinctCoords ((insert p P : Finset Point2D) : Set Point2D) := by
    refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hpX b hb hab.symm).elim
      · exact (hpX a ha hab).elim
      · exact hdist.1 ha hb hab
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hpY b hb hab.symm).elim
      · exact (hpY a ha hab).elim
      · exact hdist.2 ha hb hab
  let ks := (P.image Prod.snd).toList
  have hnd : ks.Nodup := Finset.nodup_toList _
  have hmem : ∀ y, y ∈ ks ↔ ∃ r ∈ P, r.2 = y := by
    intro y; simp [ks]
  have hp_not : p.2 ∉ ks := by
    intro hm; obtain ⟨r, hr, hry⟩ := (hmem p.2).mp hm; exact hpY r hr hry
  have hnd' : (p.2 :: ks).Nodup := List.nodup_cons.mpr ⟨hp_not, hnd⟩
  have hmem' : ∀ y, y ∈ p.2 :: ks ↔ ∃ r ∈ insert p P, r.2 = y := by
    intro y; simp only [List.mem_cons, hmem, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨p, Or.inl rfl, rfl⟩
      · exact ⟨r, Or.inr hr, rfl⟩
    · rintro ⟨r, rfl | hr, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr, rfl⟩
  have h1 := rankY_eq_countP_lt_add_one hdist hq ks hnd hmem
  have h2 := rankY_eq_countP_lt_add_one hdist' (Finset.mem_insert_of_mem hq) (p.2 :: ks) hnd' hmem'
  rw [h2, h1, List.countP_cons]
  by_cases hlt : p.2 < q.2
  · simp only [hlt, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      add_zero]

/-- Exact `x`-rank update under deleting an existing point `p ∈ P` (`q ∈ P`, `q ≠ p`). -/
theorem rankX_erase_eq {P : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    {p q : Point2D} (hp : p ∈ P) (hq : q ∈ P) (hqp : q ≠ p) :
    (rankX (P.erase p) q : ℝ) = (rankX P q : ℝ) - if p.1 < q.1 then 1 else 0 := by
  classical
  have hdist' : HasDistinctCoords ((P.erase p : Finset Point2D) : Set Point2D) :=
    ⟨hdist.1.mono (by simp), hdist.2.mono (by simp)⟩
  have h1 := rankX_insert_eq hdist'
    (fun r hr hrx ↦ (Finset.mem_erase.mp hr).1 (hdist.1 (Finset.mem_erase.mp hr).2 hp hrx))
    (fun r hr hry ↦ (Finset.mem_erase.mp hr).1 (hdist.2 (Finset.mem_erase.mp hr).2 hp hry))
    (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  rw [Finset.insert_erase hp] at h1
  linarith

/-- Exact `y`-rank update under deleting an existing point `p ∈ P` (`q ∈ P`, `q ≠ p`). -/
theorem rankY_erase_eq {P : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    {p q : Point2D} (hp : p ∈ P) (hq : q ∈ P) (hqp : q ≠ p) :
    (rankY (P.erase p) q : ℝ) = (rankY P q : ℝ) - if p.2 < q.2 then 1 else 0 := by
  classical
  have hdist' : HasDistinctCoords ((P.erase p : Finset Point2D) : Set Point2D) :=
    ⟨hdist.1.mono (by simp), hdist.2.mono (by simp)⟩
  have h1 := rankY_insert_eq hdist'
    (fun r hr hrx ↦ (Finset.mem_erase.mp hr).1 (hdist.1 (Finset.mem_erase.mp hr).2 hp hrx))
    (fun r hr hry ↦ (Finset.mem_erase.mp hr).1 (hdist.2 (Finset.mem_erase.mp hr).2 hp hry))
    (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  rw [Finset.insert_erase hp] at h1
  linarith

/-- Under `HasDistinctCoords`, any global minimizer of `rankProduct P` is Pareto-minimal in `P`. -/
theorem isMinimal_of_rankProduct_min {P : Finset Point2D}
    (hdist : HasDistinctCoords (P : Set Point2D)) {p : Point2D} (hp : p ∈ P)
    (hmin : ∀ q ∈ P, rankProduct P p ≤ rankProduct P q) :
    IsMinimal (P : Set Point2D) p := by
  refine ⟨hp, fun q hq hqx hqy ↦ ?_⟩
  by_contra hne
  have hlt1 : q.1 < p.1 := lt_of_le_of_ne hqx (fun heq ↦ hne (hdist.1 hq hp heq))
  have hlt2 : q.2 < p.2 := lt_of_le_of_ne hqy (fun heq ↦ hne (hdist.2 hq hp heq))
  have hrx : rankX P q < rankX P p := rankX_lt_of_fst_lt hp hlt1
  have hry : rankY P q < rankY P p := rankY_lt_of_snd_lt hp hlt2
  have hposY : 0 < rankY P q := rankY_pos_of_mem hq
  have hposX : 0 < rankX P p := rankX_pos_of_mem hp
  have hprod : rankProduct P q < rankProduct P p := by
    rw [rankProduct_eq, rankProduct_eq]
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hrx hposY)
      (Nat.mul_lt_mul_of_pos_left hry hposX)
  exact not_lt_of_ge (hmin q hq) hprod

/-- Under `HasDistinctCoords`, any global maximizer of `rankProduct P` is Pareto-maximal in `P`. -/
theorem isMaximal_of_rankProduct_max {P : Finset Point2D}
    (hdist : HasDistinctCoords (P : Set Point2D)) {p : Point2D} (hp : p ∈ P)
    (hmax : ∀ q ∈ P, rankProduct P q ≤ rankProduct P p) :
    IsMaximal (P : Set Point2D) p := by
  refine ⟨hp, fun q hq hqx hqy ↦ ?_⟩
  by_contra hne
  have hlt1 : p.1 < q.1 := lt_of_le_of_ne hqx (fun heq ↦ hne (hdist.1 hq hp heq.symm))
  have hlt2 : p.2 < q.2 := lt_of_le_of_ne hqy (fun heq ↦ hne (hdist.2 hq hp heq.symm))
  have hrx : rankX P p < rankX P q := rankX_lt_of_fst_lt hq hlt1
  have hry : rankY P p < rankY P q := rankY_lt_of_snd_lt hq hlt2
  have hposY : 0 < rankY P p := rankY_pos_of_mem hp
  have hposX : 0 < rankX P q := rankX_pos_of_mem hq
  have hprod : rankProduct P p < rankProduct P q := by
    rw [rankProduct_eq, rankProduct_eq]
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hrx hposY)
      (Nat.mul_lt_mul_of_pos_left hry hposX)
  exact not_lt_of_ge (hmax q hq) hprod

/-- Helper: in any `StructValid` 1D partition, distinct active blocks are strictly ordered. -/
theorem blockElems_strict_sep {st : DynPartition1D ℝ} (h : st.StructValid)
    {id1 id2 : ℕ} (h1 : id1 ∈ st.activeIds) (h2 : id2 ∈ st.activeIds) (hne : id1 ≠ id2)
    {z : ℝ} (hz : z ∈ st.blockElems id1) :
    (∀ y ∈ st.blockElems id2, z < y) ∨ (∀ y ∈ st.blockElems id2, y < z) := by
  rcases List.mem_map.mp h1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp h2 with ⟨p2, hp2, rfl⟩
  obtain ⟨i1, hi1, hbi1⟩ := List.mem_iff_getElem.mp hp1
  obtain ⟨i2, hi2, hbi2⟩ := List.mem_iff_getElem.mp hp2
  have hne_i : i1 ≠ i2 := fun heq ↦ hne (by subst heq; rw [← hbi1, ← hbi2])
  have hzs : z ∈ blockSlice st.elems st.blocks i1 := by
    rw [← h.blockElems_eq_slice hi1, hbi1]; exact hz
  simp only [blockSlice_eq, List.getElem?_eq_getElem hi1, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at hzs
  rcases lt_or_gt_of_ne hne_i with hlt | hgt
  · left; intro y hy
    have hys : y ∈ blockSlice st.elems st.blocks i2 := by
      rw [← h.blockElems_eq_slice hi2, hbi2]; exact hy
    simp only [blockSlice_eq, List.getElem?_eq_getElem hi2, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at hys
    have hi1' : i1 + 1 < st.blocks.length := by omega
    rw [List.getElem?_eq_getElem hi1'] at hzs
    have hz_lt : z < st.blocks[i1 + 1].1 := of_decide_eq_true hzs.2.2
    have hle : st.blocks[i1 + 1].1 ≤ st.blocks[i2].1 := by
      by_cases heq : i1 + 1 = i2
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i1 + 1) i2 hi1' hi2
          (by omega)).le
    linarith [hys.2.1]
  · right; intro y hy
    have hys : y ∈ blockSlice st.elems st.blocks i2 := by
      rw [← h.blockElems_eq_slice hi2, hbi2]; exact hy
    simp only [blockSlice_eq, List.getElem?_eq_getElem hi2, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at hys
    have hi2' : i2 + 1 < st.blocks.length := by omega
    rw [List.getElem?_eq_getElem hi2'] at hys
    have hy_lt : y < st.blocks[i2 + 1].1 := of_decide_eq_true hys.2.2
    have hle : st.blocks[i2 + 1].1 ≤ st.blocks[i1].1 := by
      by_cases heq : i2 + 1 = i1
      · subst heq; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i2 + 1) i1 hi2' hi1
          (by omega)).le
    linarith [hzs.2.1]

/-- Helper: every active element `z ∈ st.elems` belongs to some active block `id ∈ st.activeIds`. -/
theorem exists_activeId_of_mem_elems {st : DynPartition1D ℝ} (h : st.StructValid)
    {z : ℝ} (hz : z ∈ st.elems) : ∃ id ∈ st.activeIds, z ∈ st.blockElems id := by
  rw [← h.flatten_eq, List.mem_flatten] at hz
  obtain ⟨sl, hsl, hz_sl⟩ := hz
  rcases List.mem_map.mp hsl with ⟨i, hi_rng, rfl⟩
  have hi : i < st.blocks.length := List.mem_range.mp hi_rng
  refine ⟨st.blocks[i].2, List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩
  rw [h.blockElems_eq_slice hi]
  exact hz_sl

/-- Untouched 1D blocks in `DynPartition2D.insertM` preserve active status and `blockElems`. -/
theorem insertM_untouched_1d {st : DynPartition2D} (h : st.Valid)
    {p : Point2D} (hxp : ∀ q ∈ st.pts, q.1 ≠ p.1) (hyp : ∀ q ∈ st.pts, q.2 ≠ p.2) :
    let (st', tx, ty) := (st.insertM p).ret
    (∀ idX, idX ∉ tx →
      (idX ∈ st'.partX.activeIds ↔ idX ∈ st.partX.activeIds) ∧
      st'.partX.blockElems idX = st.partX.blockElems idX) ∧
    (∀ idY, idY ∉ ty →
      (idY ∈ st'.partY.activeIds ↔ idY ∈ st.partY.activeIds) ∧
      st'.partY.blockElems idY = st.partY.blockElems idY) := by
  have hpx_not : p.1 ∉ st.partX.elems := fun hm ↦ by
    obtain ⟨q, hq, hqx⟩ := (h.2.2.2.1 p.1).mp hm; exact hxp q hq hqx
  have hpy_not : p.2 ∉ st.partY.elems := fun hm ↦ by
    obtain ⟨q, hq, hqy⟩ := (h.2.2.2.2 p.2).mp hm; exact hyp q hq hqy
  have hix := DynPartition1D.insertM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0)
    h.2.1 hpx_not
  have hiy := DynPartition1D.insertM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0)
    h.2.2.1 hpy_not
  rw [DynPartition2D.insertM_parts]
  exact ⟨hix.2.2.2.2.1, hiy.2.2.2.2.1⟩

/-- Untouched 1D blocks in `DynPartition2D.deleteM` preserve active status and `blockElems`. -/
theorem deleteM_untouched_1d {st : DynPartition2D} (h : st.Valid) {p : Point2D} (hp : p ∈ st.pts) :
    let (st', tx, ty) := (st.deleteM p).ret
    (∀ idX, idX ∉ tx →
      (idX ∈ st'.partX.activeIds ↔ idX ∈ st.partX.activeIds) ∧
      st'.partX.blockElems idX = st.partX.blockElems idX) ∧
    (∀ idY, idY ∉ ty →
      (idY ∈ st'.partY.activeIds ↔ idY ∈ st.partY.activeIds) ∧
      st'.partY.blockElems idY = st.partY.blockElems idY) := by
  have hpx_mem : p.1 ∈ st.partX.elems := (h.2.2.2.1 p.1).mpr ⟨p, hp, rfl⟩
  have hpy_mem : p.2 ∈ st.partY.elems := (h.2.2.2.2 p.2).mpr ⟨p, hp, rfl⟩
  have hdx := DynPartition1D.deleteM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0)
    h.2.1 hpx_mem
  have hdy := DynPartition1D.deleteM_spec f2D_concave f2D_zero.ge (fun _ h0 ↦ f2D_pos h0)
    h.2.2.1 hpy_mem
  rw [DynPartition2D.deleteM_parts]
  exact ⟨hdx.2.2.2.2.1, hdy.2.2.2.2.1⟩

/-- Every untouched active cell `(idX, idY)` (`idX ∉ tx ∧ idY ∉ ty`) after `insertM p` satisfies
`IsRigidStep (st.cell idX idY) (.insert p)`. -/
theorem untouched_cell_isRigidStep_insert {st : DynPartition2D} (h : st.Valid)
    {p : Point2D} (hxp : ∀ q ∈ st.pts, q.1 ≠ p.1) (hyp : ∀ q ∈ st.pts, q.2 ≠ p.2)
    {idX idY : ℕ} (hact : (idX, idY) ∈ st.activeCells)
    (hx_not : idX ∉ (st.insertM p).ret.2.1) (hy_not : idY ∉ (st.insertM p).ret.2.2) :
    IsRigidStep (st.cell idX idY) (.insert p) := by
  have hins := DynPartition2D.insertM_spec h hxp hyp
  have h1d := insertM_untouched_1d h hxp hyp
  dsimp only at hins h1d
  set st' := (st.insertM p).ret.1
  have hact' : idX ∈ st.partX.activeIds ∧ idY ∈ st.partY.activeIds :=
    DynPartition2D.mem_activeCells.mp hact
  have hux := h1d.1 idX hx_not
  have huy := h1d.2 idY hy_not
  have hpx_mem : p.1 ∈ st'.partX.elems := (hins.1.2.2.2.1 p.1).mpr
    ⟨p, hins.2.1 ▸ Finset.mem_insert_self p _, rfl⟩
  have hpy_mem : p.2 ∈ st'.partY.elems := (hins.1.2.2.2.2 p.2).mpr
    ⟨p, hins.2.1 ▸ Finset.mem_insert_self p _, rfl⟩
  obtain ⟨idXp, hidXp, hpX_in⟩ := exists_activeId_of_mem_elems hins.1.2.1.1 hpx_mem
  obtain ⟨idYp, hidYp, hpY_in⟩ := exists_activeId_of_mem_elems hins.1.2.2.1.1 hpy_mem
  have hp_not_cell : p ∉ st.cell idX idY := fun hm ↦
    hxp p (DynPartition2D.mem_cell.mp hm).1 rfl
  have hneX : idXp ≠ idX := fun heq ↦ by
    subst heq; rw [hux.2] at hpX_in
    have hmem : p.1 ∈ st.partX.elems := by
      have := hins.1.2.1.1
      rw [← h.2.1.1.flatten_eq, List.mem_flatten]
      rcases List.mem_map.mp hact'.1 with ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
      exact ⟨blockSlice st.partX.elems st.partX.blocks i,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        by rwa [← h.2.1.1.blockElems_eq_slice hi, hbi]⟩
    obtain ⟨q, hq, hqx⟩ := (h.2.2.2.1 p.1).mp hmem
    exact hxp q hq hqx
  have hneY : idYp ≠ idY := fun heq ↦ by
    subst heq; rw [huy.2] at hpY_in
    have hmem : p.2 ∈ st.partY.elems := by
      rw [← h.2.2.1.1.flatten_eq, List.mem_flatten]
      rcases List.mem_map.mp hact'.2 with ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
      exact ⟨blockSlice st.partY.elems st.partY.blocks i,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        by rwa [← h.2.2.1.1.blockElems_eq_slice hi, hbi]⟩
    obtain ⟨q, hq, hqy⟩ := (h.2.2.2.2 p.2).mp hmem
    exact hyp q hq hqy
  have hsepX := blockElems_strict_sep hins.1.2.1.1 hidXp (hux.1.mpr hact'.1) hneX hpX_in
  have hsepY := blockElems_strict_sep hins.1.2.2.1.1 hidYp (huy.1.mpr hact'.2) hneY hpY_in
  refine ⟨hp_not_cell, ?_, ?_⟩
  · rcases hsepX with hlt | hgt
    · exact Or.inl fun q hq ↦ hlt q.1 (hux.2 ▸ (DynPartition2D.mem_cell.mp hq).2.1)
    · exact Or.inr fun q hq ↦ hgt q.1 (hux.2 ▸ (DynPartition2D.mem_cell.mp hq).2.1)
  · rcases hsepY with hlt | hgt
    · exact Or.inl fun q hq ↦ hlt q.2 (huy.2 ▸ (DynPartition2D.mem_cell.mp hq).2.2)
    · exact Or.inr fun q hq ↦ hgt q.2 (huy.2 ▸ (DynPartition2D.mem_cell.mp hq).2.2)

/-- Every untouched active cell `(idX, idY)` (`idX ∉ tx ∧ idY ∉ ty`) after `deleteM p` satisfies
`IsRigidStep (st.cell idX idY) (.delete p)`. -/
theorem untouched_cell_isRigidStep_delete {st : DynPartition2D} (h : st.Valid)
    {p : Point2D} (hp : p ∈ st.pts)
    {idX idY : ℕ} (hact : (idX, idY) ∈ st.activeCells)
    (hx_not : idX ∉ (st.deleteM p).ret.2.1) (hy_not : idY ∉ (st.deleteM p).ret.2.2) :
    IsRigidStep (st.cell idX idY) (.delete p) := by
  have hdel := DynPartition2D.deleteM_spec h hp
  have h1d := deleteM_untouched_1d h hp
  dsimp only at hdel h1d
  set st' := (st.deleteM p).ret.1
  have hact' : idX ∈ st.partX.activeIds ∧ idY ∈ st.partY.activeIds :=
    DynPartition2D.mem_activeCells.mp hact
  have hux := h1d.1 idX hx_not
  have huy := h1d.2 idY hy_not
  have hpx_mem : p.1 ∈ st.partX.elems := (h.2.2.2.1 p.1).mpr ⟨p, hp, rfl⟩
  have hpy_mem : p.2 ∈ st.partY.elems := (h.2.2.2.2 p.2).mpr ⟨p, hp, rfl⟩
  obtain ⟨idXp, hidXp, hpX_in⟩ := exists_activeId_of_mem_elems h.2.1.1 hpx_mem
  obtain ⟨idYp, hidYp, hpY_in⟩ := exists_activeId_of_mem_elems h.2.2.1.1 hpy_mem
  have hp_not_x' : p.1 ∉ st'.partX.elems := by
    intro hm
    obtain ⟨q, hq, hqx⟩ := (hdel.1.2.2.2.1 p.1).mp hm
    rw [hdel.2.1] at hq
    exact (Finset.mem_erase.mp hq).1 (h.1.1 (Finset.mem_erase.mp hq).2 hp hqx)
  have hp_not_y' : p.2 ∉ st'.partY.elems := by
    intro hm
    obtain ⟨q, hq, hqy⟩ := (hdel.1.2.2.2.2 p.2).mp hm
    rw [hdel.2.1] at hq
    exact (Finset.mem_erase.mp hq).1 (h.1.2 (Finset.mem_erase.mp hq).2 hp hqy)
  have hneX : idXp ≠ idX := fun heq ↦ by
    subst heq; rw [← hux.2] at hpX_in
    apply hp_not_x'
    rw [← hdel.1.2.1.1.flatten_eq, List.mem_flatten]
    rcases List.mem_map.mp (hux.1.mpr hact'.1) with ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
    exact ⟨blockSlice st'.partX.elems st'.partX.blocks i,
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
      by rwa [← hdel.1.2.1.1.blockElems_eq_slice hi, hbi]⟩
  have hneY : idYp ≠ idY := fun heq ↦ by
    subst heq; rw [← huy.2] at hpY_in
    apply hp_not_y'
    rw [← hdel.1.2.2.1.1.flatten_eq, List.mem_flatten]
    rcases List.mem_map.mp (huy.1.mpr hact'.2) with ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
    exact ⟨blockSlice st'.partY.elems st'.partY.blocks i,
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
      by rwa [← hdel.1.2.2.1.1.blockElems_eq_slice hi, hbi]⟩
  have hsepX := blockElems_strict_sep h.2.1.1 hidXp hact'.1 hneX hpX_in
  have hsepY := blockElems_strict_sep h.2.2.1.1 hidYp hact'.2 hneY hpY_in
  have hp_not_cell : p ∉ st.cell idX idY := fun hm ↦ by
    have hpx := (DynPartition2D.mem_cell.mp hm).2.1
    rcases hsepX with hlt | hgt
    · exact lt_irrefl _ (hlt p.1 hpx)
    · exact lt_irrefl _ (hgt p.1 hpx)
  refine ⟨hp_not_cell, ?_, ?_⟩
  · rcases hsepX with hlt | hgt
    · exact Or.inl fun q hq ↦ hlt q.1 (DynPartition2D.mem_cell.mp hq).2.1
    · exact Or.inr fun q hq ↦ hgt q.1 (DynPartition2D.mem_cell.mp hq).2.1
  · rcases hsepY with hlt | hgt
    · exact Or.inl fun q hq ↦ hlt q.2 (DynPartition2D.mem_cell.mp hq).2.2
    · exact Or.inr fun q hq ↦ hgt q.2 (DynPartition2D.mem_cell.mp hq).2.2

/-- For an active block `id` in a `StructValid` 1D partition, its `firstKey` stored in `idInfo`
is the unique minimum element of `blockElems id`. -/
theorem block_firstKey_eq_min {st : DynPartition1D ℝ} (h : st.StructValid)
    {id : ℕ} {k : ℝ} {s : ℕ} (hl : st.idInfo.lookup id = some (k, s)) :
    k ∈ st.blockElems id ∧ ∀ z ∈ st.blockElems id, k ≤ z := by
  obtain ⟨i, hi, hbi, _⟩ := (h.idInfo_spec id k s).mp hl
  have hslice : st.blockElems id = blockSlice st.elems st.blocks i := by
    have := h.blockElems_eq_slice hi; rwa [hbi] at this
  rw [hslice]
  have hk_el : k ∈ st.elems := h.block_keys_sub (k, id) (hbi ▸ List.getElem_mem hi)
  refine ⟨?_, ?_⟩
  · simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨hk_el, le_rfl, ?_⟩
    by_cases hi1 : i + 1 < st.blocks.length
    · rw [List.getElem?_eq_getElem hi1]
      have hlt : st.blocks[i].1 < st.blocks[i + 1].1 :=
        List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega)
      rw [hbi] at hlt; exact decide_eq_true hlt
    · rw [List.getElem?_eq_none (by omega)]
  · intro z hz
    simp only [blockSlice_eq, List.getElem?_eq_getElem hi, hbi, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at hz
    exact hz.2.1

/-- An untouched active block `id ∉ touched` preserves its exact `firstKey` in `idInfo`. -/
theorem untouched_block_firstKey_eq {st st' : DynPartition1D ℝ}
    (h : st.StructValid) (h' : st'.StructValid) {id : ℕ}
    (heq_el : st'.blockElems id = st.blockElems id)
    {k k' : ℝ} {s s' : ℕ}
    (hl : st.idInfo.lookup id = some (k, s))
    (hl' : st'.idInfo.lookup id = some (k', s')) : k' = k := by
  have h1 := block_firstKey_eq_min h hl
  have h2 := block_firstKey_eq_min h' hl'
  rw [heq_el] at h2
  exact le_antisymm (h2.2 k h1.1) (h1.2 k' h2.1)

/-! ### Section 3: Timed `BTree` Enumeration & Sorted-Pair List Primitives -/

/-- Collect `tr.toList.take n` via repeated `btSelectM` (`O(n log (tr.size + 1))` ticks). -/
def btToListAuxM {α β : Type} (tr : BTree α β) :
    ℕ → List (α × β) → TimeM ℕ (List (α × β))
  | 0, acc => pure acc
  | i + 1, acc => do
    match (← btSelectM i tr) with
    | some kv => btToListAuxM tr i (kv :: acc)
    | none => btToListAuxM tr i acc

/-- Enumerate all entries of `tr` in sorted key order in `O(tr.size * log (tr.size + 1))` ticks. -/
def btToListM {α β : Type} (tr : BTree α β) : TimeM ℕ (List (α × β)) :=
  btToListAuxM tr tr.size []

private theorem btToListAuxM_spec {α β : Type} [LinearOrder α] {tr : BTree α β}
    (h : tr.IsWF 2) :
    ∀ (k : ℕ) (acc : List (α × β)), k ≤ tr.size →
      (btToListAuxM tr k acc).ret = tr.toList.take k ++ acc ∧
      (btToListAuxM tr k acc).time ≤ k * (4 * (Nat.log 2 (tr.size + 1) + 1) + 1) := by
  intro k; induction k with
  | zero => intro acc _; simp [btToListAuxM]
  | succ i ih =>
    intro acc hi
    have hsel := btSelectM_spec h i
    have hi_len : i < tr.toList.length := by rw [BTree.length_toList]; omega
    have hget : tr.toList[i]? = some (tr.toList[i]'hi_len) := List.getElem?_eq_getElem hi_len
    have hrec := ih (tr.toList[i] :: acc) (by omega)
    simp only [btToListAuxM, TimeM.ret_bind, TimeM.time_bind, hsel.1, hget]
    refine ⟨?_, ?_⟩
    · rw [hrec.1, List.take_add_one, hget, Option.toList_some, List.append_assoc,
        List.singleton_append]
    · have h1 := hsel.2; have h2 := hrec.2
      rw [Nat.succ_mul]; omega

/-- Exact specification of `btToListM`. -/
theorem btToListM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) :
    (btToListM tr).ret = tr.toList ∧
    (btToListM tr).time ≤ tr.size * (4 * (Nat.log 2 (tr.size + 1) + 1) + 1) := by
  have h1 := btToListAuxM_spec h tr.size [] le_rfl
  refine ⟨?_, h1.2⟩
  rw [btToListM, h1.1, List.append_nil, List.take_of_length_le (by rw [BTree.length_toList])]

/-- Check membership in a small `List ℕ` charging `1` tick per element. -/
def memNatListM (x : ℕ) : List ℕ → TimeM ℕ Bool
  | [] => pure false
  | y :: ys => do
    TimeM.tick 1
    if x = y then pure true else memNatListM x ys

theorem memNatListM_spec (x : ℕ) :
    ∀ l : List ℕ, (memNatListM x l).ret = decide (x ∈ l) ∧ (memNatListM x l).time ≤ l.length := by
  intro l; induction l with
  | nil => simp [memNatListM]
  | cons y ys ih =>
    simp only [memNatListM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, ih.1, List.mem_cons, false_or]
      exact ⟨trivial, by have := ih.2; omega⟩

/-- Deduplicate a small `List ℕ` (`≤ 15` elements) in `≤ l.length * l.length` ticks. -/
def dedupNatM : List ℕ → TimeM ℕ (List ℕ)
  | [] => pure []
  | x :: xs => do
    let r ← dedupNatM xs
    let b ← memNatListM x r
    if b then pure r else pure (x :: r)

theorem dedupNatM_spec :
    ∀ l : List ℕ,
      let r := (dedupNatM l).ret
      r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ l) ∧ r.length ≤ l.length ∧
      (dedupNatM l).time ≤ l.length * l.length := by
  intro l; induction l with
  | nil => simp [dedupNatM]
  | cons x xs ih =>
    dsimp only at ih ⊢
    have hm := memNatListM_spec x (dedupNatM xs).ret
    simp only [dedupNatM, TimeM.ret_bind, TimeM.time_bind, hm.1]
    split_ifs with hx
    · have hx' : x ∈ (dedupNatM xs).ret := of_decide_eq_true hx
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
      refine ⟨ih.1, fun y ↦ ?_, by have := ih.2.2.1; omega, ?_⟩
      · simp only [List.mem_cons, ih.2.1]
        exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ h1 ▸ (ih.2.1 x).mp hx') id⟩
      · have h1 := ih.2.2.2; have h2 := hm.2; have h3 := ih.2.2.1
        have hsq : xs.length * xs.length + xs.length ≤ (xs.length + 1) * (xs.length + 1) := by
          nlinarith
        omega
    · have hx' : x ∉ (dedupNatM xs).ret := fun h ↦ hx (decide_eq_true h)
      simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons]
      refine ⟨List.nodup_cons.mpr ⟨hx', ih.1⟩, fun y ↦ by simp [ih.2.1],
        by have := ih.2.2.1; omega, ?_⟩
      have h1 := ih.2.2.2; have h2 := hm.2; have h3 := ih.2.2.1
      have hsq : xs.length * xs.length + xs.length ≤ (xs.length + 1) * (xs.length + 1) := by
        nlinarith
      omega

/-- Merge two strictly `x`-sorted lists of `(origPt, rankPt)` pairs in linear time. -/
noncomputable def mergeSortedPairsM :
    List (Point2D × Point2D) → List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if x.1.1 ≤ y.1.1 then
      let r ← mergeSortedPairsM xs (y :: ys)
      pure (x :: r)
    else
      let r ← mergeSortedPairsM (x :: xs) ys
      pure (y :: r)

/-- Exact specification of `mergeSortedPairsM` on disjoint strictly `x`-sorted lists. -/
theorem mergeSortedPairsM_spec :
    ∀ (xs ys : List (Point2D × Point2D)),
      xs.Pairwise (fun u v ↦ u.1.1 < v.1.1) →
      ys.Pairwise (fun u v ↦ u.1.1 < v.1.1) →
      (∀ u ∈ xs, ∀ v ∈ ys, u.1.1 ≠ v.1.1) →
      let r := (mergeSortedPairsM xs ys).ret
      (mergeSortedPairsM xs ys).time ≤ xs.length + ys.length ∧
      r.Perm (xs ++ ys) ∧
      r.Pairwise (fun u v ↦ u.1.1 < v.1.1) := by
  intro xs; induction xs with
  | nil => intro ys _ hy _; simp [mergeSortedPairsM, hy]
  | cons x xs ihx =>
    intro ys; induction ys with
    | nil => intro hx _ _; simp [mergeSortedPairsM, hx]
    | cons y ys ihy =>
      intro hx hy hdisj
      have hxc := List.pairwise_cons.mp hx
      have hyc := List.pairwise_cons.mp hy
      simp only [mergeSortedPairsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_cons]
      by_cases hle : x.1.1 ≤ y.1.1
      · have hlt : x.1.1 < y.1.1 :=
          lt_of_le_of_ne hle (hdisj x List.mem_cons_self y List.mem_cons_self)
        have hrec := ihx (y :: ys) hxc.2 hy (fun u hu v hv ↦
          hdisj u (List.mem_cons_of_mem _ hu) v hv)
        simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure, add_zero, List.length_cons] at hrec ⊢
        refine ⟨by have := hrec.1; omega, hrec.2.1.cons x, List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩⟩
        intro z hz
        rcases List.mem_append.mp (hrec.2.1.subset hz) with h1 | h2
        · exact hxc.1 z h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hlt
          · exact lt_trans hlt (hyc.1 z h2')
      · have hlt : y.1.1 < x.1.1 := not_le.mp hle
        have hrec := ihy hx hyc.2 (fun u hu v hv ↦ hdisj u hu v (List.mem_cons_of_mem _ hv))
        simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
          TimeM.ret_pure, add_zero, List.length_cons] at hrec ⊢
        refine ⟨by have := hrec.1; omega, ?_, List.pairwise_cons.mpr ⟨?_, hrec.2.2⟩⟩
        · exact (hrec.2.1.cons y).trans List.perm_middle.symm
        · intro z hz
          rcases List.mem_append.mp (hrec.2.1.subset hz) with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact hlt
            · exact lt_trans hlt (hxc.1 z h1')
          · exact hyc.1 z h2

/-- Insert a single `(p, r)` pair into a strictly `x`-sorted pair list in `O(l.length + 1)`. -/
noncomputable def insertSortedPairM (pr : Point2D × Point2D) :
    List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [] => do TimeM.tick 1; pure [pr]
  | x :: xs => do
    TimeM.tick 1
    if pr.1.1 ≤ x.1.1 then
      pure (pr :: x :: xs)
    else
      let r ← insertSortedPairM pr xs
      pure (x :: r)

theorem insertSortedPairM_spec (pr : Point2D × Point2D) :
    ∀ xs : List (Point2D × Point2D),
      xs.Pairwise (fun u v ↦ u.1.1 < v.1.1) →
      (∀ u ∈ xs, pr.1.1 ≠ u.1.1) →
      let r := (insertSortedPairM pr xs).ret
      (insertSortedPairM pr xs).time ≤ xs.length + 1 ∧
      r.Perm (pr :: xs) ∧
      r.Pairwise (fun u v ↦ u.1.1 < v.1.1) := by
  intro xs; induction xs with
  | nil => intro _ _; simp [insertSortedPairM]
  | cons x xs ih =>
    intro hx hne
    have hxc := List.pairwise_cons.mp hx
    simp only [insertSortedPairM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons]
    by_cases hle : pr.1.1 ≤ x.1.1
    · have hlt : pr.1.1 < x.1.1 := lt_of_le_of_ne hle (hne x List.mem_cons_self)
      simp only [hle, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨by omega, List.Perm.refl _, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hx⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hlt
      · exact lt_trans hlt (hxc.1 z hz')
    · have hlt : x.1.1 < pr.1.1 := not_le.mp hle
      have hrec := ih hxc.2 (fun u hu ↦ hne u (List.mem_cons_of_mem _ hu))
      simp only [hle, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
        TimeM.ret_pure, add_zero] at hrec ⊢
      refine ⟨by have := hrec.1; omega, (hrec.2.1.cons x).trans (List.Perm.swap pr x xs),
        List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec.2.2⟩⟩
      rcases List.mem_cons.mp (hrec.2.1.subset hz) with rfl | hz'
      · exact hlt
      · exact hxc.1 z hz'

/-- Shift stored `(q, buildRank)` pairs of an old cell to exact `(q, rankPair P' q)` under a single
update `op` (and drop `p` when `op = .delete p`), in `l.length` ticks. -/
noncomputable def shiftPairsM (op : UpdateOp) (aOld bOld : ℝ) :
    List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [] => pure []
  | (q, r) :: rest => do
    TimeM.tick 1
    let tl ← shiftPairsM op aOld bOld rest
    match op with
    | .insert p =>
      let rx := r.1 - aOld + if p.1 < q.1 then 1 else 0
      let ry := r.2 - bOld + if p.2 < q.2 then 1 else 0
      pure ((q, (rx, ry)) :: tl)
    | .delete p =>
      if q = p then
        pure tl
      else
        let rx := r.1 - aOld - if p.1 < q.1 then 1 else 0
        let ry := r.2 - bOld - if p.2 < q.2 then 1 else 0
        pure ((q, (rx, ry)) :: tl)

theorem shiftPairsM_spec {P : Finset Point2D} (hdist : HasDistinctCoords (P : Set Point2D))
    (op : UpdateOp) (aOld bOld : ℝ)
    (hvalidOp : match op with
      | .insert p => (∀ q ∈ P, q.1 ≠ p.1) ∧ (∀ q ∈ P, q.2 ≠ p.2)
      | .delete p => p ∈ P) :
    ∀ xs : List (Point2D × Point2D),
      xs.Pairwise (fun u v ↦ u.1.1 < v.1.1) →
      (∀ pr ∈ xs, pr.1 ∈ P ∧
        pr.2.1 = (rankX P pr.1 : ℝ) + aOld ∧ pr.2.2 = (rankY P pr.1 : ℝ) + bOld) →
      let r := (shiftPairsM op aOld bOld xs).ret
      (shiftPairsM op aOld bOld xs).time = xs.length ∧
      r.length ≤ xs.length ∧
      r.Pairwise (fun u v ↦ u.1.1 < v.1.1) ∧
      (∀ pr, pr ∈ r ↔
        (∃ r0, (pr.1, r0) ∈ xs) ∧ pr.2 = rankPair (applyUpdate P op) pr.1 ∧
        match op with | .insert _ => True | .delete p => pr.1 ≠ p) := by
  intro xs; induction xs with
  | nil => intro _ _; simp [shiftPairsM]
  | cons hd tl ih =>
    obtain ⟨q, r0⟩ := hd
    intro hpw hall
    have hpc := List.pairwise_cons.mp hpw
    have hhd := hall (q, r0) List.mem_cons_self
    have hrec := ih hpc.2 (fun pr hpr ↦ hall pr (List.mem_cons_of_mem _ hpr))
    cases op with
    | insert p =>
      obtain ⟨hpx, hpy⟩ := hvalidOp
      have hApp : applyUpdate P (.insert p) = insert p P := by
        ext z; simp [mem_applyUpdate_insert]
      have hrX := rankX_insert_eq hdist hpx hpy hhd.1
      have hrY := rankY_insert_eq hdist hpx hpy hhd.1
      have hpair_eq : (r0.1 - aOld + if p.1 < q.1 then 1 else 0,
          r0.2 - bOld + if p.2 < q.2 then 1 else 0) = rankPair (applyUpdate P (.insert p)) q := by
        rw [hApp]
        ext
        · rw [rankPair_fst]; linarith [hhd.2.1, hrX]
        · rw [rankPair_snd]; linarith [hhd.2.2, hrY]
      simp only [shiftPairsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_pure, add_zero, List.length_cons] at hrec ⊢
      refine ⟨by omega, by omega, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec.2.2.1⟩, fun pr ↦ ?_⟩
      · obtain ⟨⟨r1, hr1⟩, _, _⟩ := (hrec.2.2.2 z).mp hz
        exact hpc.1 (z.1, r1) hr1
      · simp only [List.mem_cons, hrec.2.2.2, and_true, hpair_eq]
        constructor
        · rintro (rfl | ⟨⟨r1, hr1⟩, hrp⟩)
          · exact ⟨⟨r0, Or.inl rfl⟩, rfl⟩
          · exact ⟨⟨r1, Or.inr hr1⟩, hrp⟩
        · rintro ⟨⟨r1, hmem | hr1⟩, hrp⟩
          · simp only [Prod.mk.injEq] at hmem
            left; exact Prod.ext hmem.1 (by rw [hrp, hmem.1])
          · exact Or.inr ⟨⟨r1, hr1⟩, hrp⟩
    | delete p =>
      have hp_in : p ∈ P := hvalidOp
      have hApp : applyUpdate P (.delete p) = P.erase p := by
        ext z; simp [mem_applyUpdate_delete]
      simp only [shiftPairsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        List.length_cons] at hrec ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero]
        refine ⟨by omega, by omega, hrec.2.2.1, fun pr ↦ ?_⟩
        rw [hrec.2.2.2]
        constructor
        · rintro ⟨⟨r1, hr1⟩, hrp, hne⟩; exact ⟨⟨r1, List.mem_cons_of_mem _ hr1⟩, hrp, hne⟩
        · rintro ⟨⟨r1, hm⟩, hrp, hne⟩
          rcases List.mem_cons.mp hm with heq | hr1
          · exact absurd (Prod.mk.inj heq).1 hne
          · exact ⟨⟨r1, hr1⟩, hrp, hne⟩
      · have hrX := rankX_erase_eq hdist hp_in hhd.1 hqp
        have hrY := rankY_erase_eq hdist hp_in hhd.1 hqp
        have hpair_eq : (r0.1 - aOld - if p.1 < q.1 then 1 else 0,
            r0.2 - bOld - if p.2 < q.2 then 1 else 0) = rankPair (applyUpdate P (.delete p)) q := by
          rw [hApp]
          ext
          · rw [rankPair_fst]; linarith [hhd.2.1, hrX]
          · rw [rankPair_snd]; linarith [hhd.2.2, hrY]
        simp only [hqp, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, add_zero, List.length_cons]
        refine ⟨by omega, by omega, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrec.2.2.1⟩,
          fun pr ↦ ?_⟩
        · obtain ⟨⟨r1, hr1⟩, _, _⟩ := (hrec.2.2.2 z).mp hz
          exact hpc.1 (z.1, r1) hr1
        · simp only [List.mem_cons, hrec.2.2.2, hpair_eq]
          constructor
          · rintro (rfl | ⟨⟨r1, hr1⟩, hrp, hne⟩)
            · exact ⟨⟨r0, Or.inl rfl⟩, rfl, hqp⟩
            · exact ⟨⟨r1, Or.inr hr1⟩, hrp, hne⟩
          · rintro ⟨⟨r1, hmem | hr1⟩, hrp, hne⟩
            · simp only [Prod.mk.injEq] at hmem
              left; exact Prod.ext hmem.1 (by rw [hrp, hmem.1])
            · exact Or.inr ⟨⟨r1, hr1⟩, hrp, hne⟩

/-- Look up contiguous interval bounds `(id, lo, hi?)` for each active block ID in `ids`. -/
noncomputable def blockBoundsM (part : DynPartition1D ℝ) :
    List ℕ → TimeM ℕ (List (ℕ × ℝ × Option ℝ))
  | [] => pure []
  | id :: rest => do
    let tl ← blockBoundsM part rest
    match (← btLookupM id part.idInfo) with
    | none => pure tl
    | some (lo, _) =>
      let succOpt ← btSuccM lo part.blockTree
      pure ((id, lo, succOpt.map Prod.fst) :: tl)

/-- Membership in a half-open block interval `[lo, hi?)`. -/
@[expose] noncomputable def inBound (lo : ℝ) (hi? : Option ℝ) (z : ℝ) : Bool :=
  decide (lo ≤ z) && match hi? with | none => true | some hi => decide (z < hi)

/-- Exact specification of `blockBoundsM`: returns `(id, lo, hi?)` for each active `id ∈ ids`,
with `inBound lo hi? z = true ↔ z ∈ part.blockElems id` for all `z ∈ part.elems`. -/
theorem blockBoundsM_spec {part : DynPartition1D ℝ} (h : part.StructValid) :
    ∀ ids : List ℕ, ids.Nodup →
      let res := (blockBoundsM part ids).ret
      (blockBoundsM part ids).time ≤
        ids.length * (12 * (Nat.log 2 (part.idInfo.size + 1) + 1) +
          8 * (Nat.log 2 (part.blockTree.size + 1) + 1)) ∧
      res.length ≤ ids.length ∧
      (res.map Prod.fst).Nodup ∧
      (∀ b ∈ res, b.1 ∈ ids ∧ b.1 ∈ part.activeIds ∧
        (∃ s, part.idInfo.lookup b.1 = some (b.2.1, s)) ∧
        (∀ z ∈ part.elems, inBound b.2.1 b.2.2 z = true ↔ z ∈ part.blockElems b.1)) ∧
      (∀ id ∈ ids, id ∈ part.activeIds → ∃ lo hi?, (id, lo, hi?) ∈ res) := by
  intro ids; induction ids with
  | nil => intro _; simp [blockBoundsM]
  | cons id rest ih =>
    intro hnd
    have hnc := List.nodup_cons.mp hnd
    have hrec := ih hnc.2
    have hlu := btLookupM_spec h.idInfo_wf id
    simp only [blockBoundsM, TimeM.time_bind, TimeM.ret_bind, hlu.1, List.length_cons]
    cases hlook : part.idInfo.lookup id with
    | none =>
      simp only [TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨?_, by have := hrec.2.1; omega, hrec.2.2.1,
        fun b hb ↦ let h1 := hrec.2.2.2.1 b hb; ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩,
        fun id' hid' hact' ↦ ?_⟩
      · have h1 := hrec.1; have h2 := hlu.2; rw [Nat.succ_mul]; omega
      · rcases List.mem_cons.mp hid' with rfl | hr'
        · rcases List.mem_map.mp hact' with ⟨p, hp, rfl⟩
          obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hp
          have hsome := (h.idInfo_spec p.2 p.1 (blockSlice part.elems part.blocks i).length).mpr
            ⟨i, hi, hbi.trans (Prod.mk.eta).symm, rfl⟩
          rw [hlook] at hsome; simp at hsome
        · exact hrec.2.2.2.2 id' hr' hact'
    | some ks =>
      obtain ⟨lo, s⟩ := ks
      have hsc := btSuccM_spec h.block_wf lo
      simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero,
        hsc.1, List.length_cons, List.map_cons]
      obtain ⟨i, hi, hbi, _⟩ := (h.idInfo_spec id lo s).mp hlook
      have hsucc_eq : (BTree.succ? lo part.blockTree).map Prod.fst =
          (part.blocks[i + 1]?).map Prod.fst := by
        by_cases hi1 : i + 1 < part.blocks.length
        · have hlt : lo < part.blocks[i + 1].1 := by
            have hlt0 : part.blocks[i].1 < part.blocks[i + 1].1 :=
              List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise i (i + 1) hi hi1 (by omega)
            rwa [hbi] at hlt0
          have hs_some : BTree.succ? lo part.blockTree = some part.blocks[i + 1] := by
            rw [BTree.succ?_eq_some_iff h.block_wf]
            refine ⟨List.getElem_mem hi1, hlt, fun p hp hlp ↦ ?_⟩
            obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
            change j < part.blocks.length at hj
            change part.blocks[j] = p at hpj
            have hij : i < j := by
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hji | rfl
              · have hlt0 : part.blocks[j].1 < part.blocks[i].1 :=
                  List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j i hj hi hji
                rw [hpj, hbi] at hlt0; linarith
              · rw [hbi] at hpj; rw [← hpj] at hlp; exact lt_irrefl _ hlp
            by_cases heq : i + 1 = j
            · subst heq; rw [hpj]
            · have hlt0 : part.blocks[i + 1].1 < part.blocks[j].1 :=
                List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise (i + 1) j hi1 hj (by omega)
              rw [hpj] at hlt0; exact hlt0.le
          rw [hs_some, List.getElem?_eq_getElem hi1]
        · have hs_none : BTree.succ? lo part.blockTree = none := by
            rw [BTree.succ?_eq_none_iff h.block_wf]
            intro p hp
            obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
            change j < part.blocks.length at hj
            change part.blocks[j] = p at hpj
            have hji : j ≤ i := by omega
            rcases lt_or_eq_of_le hji with hlt | rfl
            · have hlt0 : part.blocks[j].1 < part.blocks[i].1 :=
                List.pairwise_iff_getElem.mp h.block_wf.sorted.pairwise j i hj hi hlt
              rw [hpj, hbi] at hlt0; exact hlt0.le
            · rw [hbi] at hpj; rw [← hpj]
          rw [hs_none, List.getElem?_eq_none (by omega)]
      have hin_iff : ∀ z ∈ part.elems,
          inBound lo ((BTree.succ? lo part.blockTree).map Prod.fst) z = true ↔
          z ∈ part.blockElems id := by
        intro z hz
        rw [hsucc_eq]
        have hslice : part.blockElems id = blockSlice part.elems part.blocks i := by
          have := h.blockElems_eq_slice hi; rwa [hbi] at this
        rw [hslice]
        simp only [inBound, blockSlice_eq, List.getElem?_eq_getElem hi, hbi, List.mem_filter,
          Bool.and_eq_true, decide_eq_true_eq, hz, true_and]
        cases part.blocks[i + 1]? <;> simp
      refine ⟨?_, by have := hrec.2.1; omega,
        List.nodup_cons.mpr ⟨fun hm ↦ by
          obtain ⟨b, hb, hbid⟩ := List.mem_map.mp hm
          exact hnc.1 (hbid ▸ (hrec.2.2.2.1 b hb).1), hrec.2.2.1⟩,
        fun b hb ↦ ?_, fun id' hid' hact' ↦ ?_⟩
      · have h1 := hrec.1; have h2 := hlu.2; have h3 := hsc.2; rw [Nat.succ_mul]; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨List.mem_cons_self,
            List.mem_map.mpr ⟨(lo, id), hbi ▸ List.getElem_mem hi, rfl⟩,
            ⟨s, hlook⟩, hin_iff⟩
        · have h1 := hrec.2.2.2.1 b hb'
          exact ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
      · rcases List.mem_cons.mp hid' with rfl | hr'
        · exact ⟨lo, (BTree.succ? lo part.blockTree).map Prod.fst, List.mem_cons_self⟩
        · obtain ⟨lo', hi', hmem'⟩ := hrec.2.2.2.2 id' hr' hact'
          exact ⟨lo', hi', List.mem_cons_of_mem _ hmem'⟩

/-- Filter a strictly `x`-sorted pair list by predicate `pred` in `l.length` ticks. -/
def filterPairsM (pred : Point2D → Bool) :
    List (Point2D × Point2D) → TimeM ℕ (List (Point2D × Point2D))
  | [] => pure []
  | pr :: rest => do
    TimeM.tick 1
    let tl ← filterPairsM pred rest
    if pred pr.1 then pure (pr :: tl) else pure tl

theorem filterPairsM_spec (pred : Point2D → Bool) :
    ∀ xs : List (Point2D × Point2D),
      (filterPairsM pred xs).time = xs.length ∧
      (filterPairsM pred xs).ret = xs.filter (fun pr ↦ pred pr.1) := by
  intro xs; induction xs with
  | nil => simp [filterPairsM]
  | cons pr rest ih =>
    simp only [filterPairsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.filter_cons,
      List.length_cons]
    split_ifs <;> simp [ih.1, ih.2] <;> omega

/-- Partition an `x`-sorted pair list across `≤ 15` block intervals `bounds`, returning
`(id, lo, filteredPairs)` for each `(id, lo, hi?) ∈ bounds` in `bounds.length * xs.length` ticks. -/
noncomputable def partitionByBoundsM (proj : Point2D → ℝ) (xs : List (Point2D × Point2D)) :
    List (ℕ × ℝ × Option ℝ) → TimeM ℕ (List (ℕ × ℝ × List (Point2D × Point2D)))
  | [] => pure []
  | (id, lo, hi?) :: rest => do
    let sub ← filterPairsM (fun p ↦ inBound lo hi? (proj p)) xs
    let tl ← partitionByBoundsM proj xs rest
    pure ((id, lo, sub) :: tl)

theorem partitionByBoundsM_spec (proj : Point2D → ℝ) (xs : List (Point2D × Point2D)) :
    ∀ bounds : List (ℕ × ℝ × Option ℝ),
      let res := (partitionByBoundsM proj xs bounds).ret
      (partitionByBoundsM proj xs bounds).time = bounds.length * xs.length ∧
      res = bounds.map (fun b ↦
        (b.1, b.2.1, xs.filter (fun pr ↦ inBound b.2.1 b.2.2 (proj pr.1)))) := by
  intro bounds; induction bounds with
  | nil => simp [partitionByBoundsM]
  | cons b rest ih =>
    obtain ⟨id, lo, hi?⟩ := b
    have hf := filterPairsM_spec (fun p ↦ inBound lo hi? (proj p)) xs
    simp only [partitionByBoundsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
      TimeM.ret_pure, add_zero, List.length_cons, List.map_cons, hf.1, hf.2, ih.1, ih.2]
    exact ⟨by rw [Nat.succ_mul]; omega, trivial⟩

end Papers.arxiv_2007_08123
