module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.OverallGrid
public import Papers.arxiv_2007_08123.LinearMin
public import Papers.arxiv_2007_08123.LinearMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic & Repartitioning Bounds for Theorem 1 (`arXiv:2007.08123`, Section 5)

Provides the update precondition (`ValidUpdateOp`), cell rigid-structure specifications
(`dsMinSpec`, `dsMaxSpec`), analytic `√(n log n)` comparison lemmas, rebuilt-cell cardinality
and rank-ordering lemmas, finite-set extrema helpers, and the unified Lemma 9 bound
(`lem2d_unified_bounds`) valid for all cardinalities including `card = 0`.

## Main definitions
* `ValidUpdateOp`: precondition for a dynamic insertion or deletion.
* `dsMinSpec`, `dsMaxSpec`: cell rigid-structure query specifications for minimum and maximum
  product of ranks.

## Main results
* `rebuiltItemValid_pairwise_rank`, `rebuilt_length_and_sum_le`: rebuilt-cell size and rank-order
  invariants.
* `lem2d_unified_bounds`: unified `O(√(n / log (n + 2)))` block/cell counts and
  `O(√(n log (n + 2)))` total replaced-cell sizes across both `insert` and `delete`,
  including `card = 0`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Section 1: Update Precondition & Cell Structure Specifications -/

/-- Precondition for applying an update `op` to a finite point set `P` with distinct coordinates:
insertions carry fresh `x`- and `y`-coordinates, and deletions remove a point currently in `P`. -/
@[expose] def ValidUpdateOp (P : Finset Point2D) (op : UpdateOp) : Prop :=
  match op with
  | .insert p => (∀ q ∈ P, q.1 ≠ p.1) ∧ (∀ q ∈ P, q.2 ≠ p.2)
  | .delete p => p ∈ P

/-- Characterization of `ValidUpdateOp P op`. -/
theorem validUpdateOp_iff (P : Finset Point2D) (op : UpdateOp) :
    ValidUpdateOp P op ↔ match op with
      | .insert p => (∀ q ∈ P, q.1 ≠ p.1) ∧ (∀ q ∈ P, q.2 ≠ p.2)
      | .delete p => p ∈ P := Iff.rfl

/-- Rigid-cell specification for a `MinRigidStruct` built on `pairs`: `O(log m)` query returning
a point minimizing `shiftedProduct a b` over all `pr ∈ pairs` whenever `a ≤ x` and `b ≤ y`. -/
@[expose] def dsMinSpec (pairs : List (Point2D × Point2D)) (ds : MinRigidStruct) : Prop :=
  ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
    (queryMinRigidM ds a b).time ≤ 12 * Nat.log 2 pairs.length + 12 ∧
    ∃ rStar : Point2D, ((queryMinRigidM ds a b).ret, rStar) ∈ pairs ∧
      ∀ pr ∈ pairs, shiftedProduct a b rStar ≤ shiftedProduct a b pr.2

/-- Rigid-cell specification for a `MaxRigidStruct` built on `pairs`: `O(log m)` query returning
a point maximizing `shiftedProduct a b` over all `pr ∈ pairs` whenever `a ≤ x` and `b ≤ y`. -/
@[expose] def dsMaxSpec (pairs : List (Point2D × Point2D)) (ds : MaxRigidStruct) : Prop :=
  ∀ a b : ℝ, (∀ pr ∈ pairs, a ≤ pr.2.1 ∧ b ≤ pr.2.2) →
    (queryMaxRigidM ds a b).time ≤ 350 * Nat.log 2 pairs.length + 1500 ∧
    ∃ rStar : Point2D, ((queryMaxRigidM ds a b).ret, rStar) ∈ pairs ∧
      ∀ pr ∈ pairs, shiftedProduct a b pr.2 ≤ shiftedProduct a b rStar

/-! ### Section 2: Analytic `√(n log n)` Comparison & Combinatorial Helpers -/

/-- Doubling comparison for `√(m log (m + 2))`: whenever `1 ≤ n` and `m ≤ 2 * n`,
`√(m log (m + 2)) ≤ 2 * √(n log (n + 2))`. -/
theorem sqrt_mul_log_le_two_of_le_two_mul {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) + 2)) ≤
      2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((m : ℝ) + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have hsq : (m : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hprod : (m : ℝ) * Real.log ((m : ℝ) + 2) ≤ 4 * ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
    nlinarith
  calc Real.sqrt ((m : ℝ) * Real.log ((m : ℝ) + 2))
      ≤ Real.sqrt (4 * ((n : ℝ) * Real.log ((n : ℝ) + 2))) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) :=
        Real.sqrt_mul (by norm_num) _
    _ = 2 * Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Doubling comparison for `√(m / log (m + 2))`: whenever `1 ≤ n`, `1 ≤ m`, and `m ≤ 2 * n`,
`√(m / log (m + 2)) ≤ 2 * √(n / log (n + 2))`. -/
theorem sqrt_div_log_le_two_of_le_two_mul {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm : m ≤ 2 * n) :
    Real.sqrt ((m : ℝ) / Real.log ((m : ℝ) + 2)) ≤
      2 * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlogn : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  by_cases hle : m ≤ n
  · have hle_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have h1 := concave_pos_div_antitone f2D_concave f2D_zero.ge
      (by linarith : (0 : ℝ) < (m : ℝ)) hle_r
    have hfn_pos : 0 < f2D (n : ℝ) := f2D_pos (by linarith)
    have hfm_pos : 0 < f2D (m : ℝ) := f2D_pos (by linarith)
    have hdiv : (m : ℝ) / f2D (m : ℝ) ≤ (n : ℝ) / f2D (n : ℝ) := by
      rw [div_le_div_iff₀ hfm_pos hfn_pos]
      linarith
    rw [div_f2D_eq_sqrt hm1, div_f2D_eq_sqrt hn] at hdiv
    have hnn := Real.sqrt_nonneg ((n : ℝ) / Real.log ((n : ℝ) + 2))
    linarith
  · have hgt : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n ≤ m by omega)
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
    have hlog_ge : Real.log ((n : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv : (m : ℝ) / Real.log ((m : ℝ) + 2) ≤ 4 * ((n : ℝ) / Real.log ((n : ℝ) + 2)) := by
      calc (m : ℝ) / Real.log ((m : ℝ) + 2)
          ≤ (m : ℝ) / Real.log ((n : ℝ) + 2) :=
            div_le_div_of_nonneg_left (by linarith) hlogn hlog_ge
        _ ≤ (4 * (n : ℝ)) / Real.log ((n : ℝ) + 2) :=
            div_le_div_of_nonneg_right (by linarith) hlogn.le
        _ = 4 * ((n : ℝ) / Real.log ((n : ℝ) + 2)) := by ring
    calc Real.sqrt ((m : ℝ) / Real.log ((m : ℝ) + 2))
        ≤ Real.sqrt (4 * ((n : ℝ) / Real.log ((n : ℝ) + 2))) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) :=
          Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Base-2 logarithm of `2^k * a` is at most `Nat.log 2 a + k` for `1 ≤ a`. -/
theorem nat_log2_mul_le {k a : ℕ} (ha : 1 ≤ a) :
    Nat.log 2 (2 ^ k * a) ≤ Nat.log 2 a + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * a = (2 ^ k * a) * 2 := by ring
    have hpos : 2 ^ k * a ≠ 0 := by positivity
    rw [hmul, Nat.log_mul_base (by omega) hpos]
    omega

/-- In any valid rebuilt cell item, the stored list length equals the cell cardinality. -/
theorem rebuiltItemValid_length_eq_card {part2D' : DynPartition2D}
    {it : ℕ × ℕ × ℝ × List (Point2D × Point2D)} (hrev : RebuiltItemValid part2D' it) :
    it.2.2.2.length = (part2D'.cell it.1 it.2.1).card := by
  classical
  have hnd : (it.2.2.2.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on (hrev.2.2.2.1.imp fun {u v} h heq ↦ by
      rw [heq] at h; exact lt_irrefl _ h)]
    intro u hu v hv heq
    have hu' := (hrev.2.2.2.2 u).mp hu
    have hv' := (hrev.2.2.2.2 v).mp hv
    exact Prod.ext heq (by rw [hu'.2, hv'.2, heq])
  have hto : (it.2.2.2.map Prod.fst).toFinset = part2D'.cell it.1 it.2.1 := by
    ext q
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨pr, hpr, rfl⟩; exact ((hrev.2.2.2.2 pr).mp hpr).1
    · intro hq
      exact ⟨(q, rankPair part2D'.pts q),
        (hrev.2.2.2.2 (q, rankPair part2D'.pts q)).mpr ⟨hq, rfl⟩, rfl⟩
  rw [← hto, List.toFinset_card_of_nodup hnd, List.length_map]

/-- In any valid rebuilt cell item, `x`-coordinate order implies strict `x`-rank order. -/
theorem rebuiltItemValid_pairwise_rank {part2D' : DynPartition2D}
    {it : ℕ × ℕ × ℝ × List (Point2D × Point2D)} (hrev : RebuiltItemValid part2D' it) :
    it.2.2.2.Pairwise (fun u v ↦ u.2.1 < v.2.1) := by
  refine hrev.2.2.2.1.imp_of_mem fun {u v} hu hv huv ↦ ?_
  have hu' := (hrev.2.2.2.2 u).mp hu
  have hv' := (hrev.2.2.2.2 v).mp hv
  rw [hu'.2, hv'.2]
  exact rankPair_fst_lt_of_fst_lt (DynPartition2D.mem_cell.mp hv'.1).1 huv

private theorem list_sum_map_eq_finset_sum' {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hnc := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnc.1]), ih hnc.2]

/-- Bounding rebuilt cell count and total rebuilt point count by `replacedNew`. -/
theorem rebuilt_length_and_sum_le {part2D' : DynPartition2D} {tx ty : List ℕ}
    {rebuilt : List (ℕ × ℕ × ℝ × List (Point2D × Point2D))}
    (hnd : (rebuilt.map (fun it ↦ (it.1, it.2.1))).Nodup)
    (hval : ∀ it ∈ rebuilt, (it.1 ∈ tx ∨ it.2.1 ∈ ty) ∧ RebuiltItemValid part2D' it) :
    let replacedNew : Finset (ℕ × ℕ) :=
      (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
      (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)
    rebuilt.length ≤ replacedNew.card ∧
    rebuilt.length ≤ (rebuilt.map (fun it ↦ it.2.2.2.length)).sum ∧
    (rebuilt.map (fun it ↦ it.2.2.2.length)).sum ≤
      ∑ c ∈ replacedNew, (part2D'.cell c.1 c.2).card := by
  classical
  set replacedNew : Finset (ℕ × ℕ) :=
    (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
    (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)
  have hsub : (rebuilt.map (fun it ↦ (it.1, it.2.1))).toFinset ⊆ replacedNew := by
    intro c hc
    rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨it, hit, rfl⟩
    have h0 := hval it hit
    have hact := DynPartition2D.mem_activeCells.mp h0.2.1
    rcases h0.1 with hx | hy
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hact.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hact.1, List.mem_toFinset.mpr hy⟩)
  have hlen_le : rebuilt.length ≤ replacedNew.card := by
    calc rebuilt.length = (rebuilt.map (fun it ↦ (it.1, it.2.1))).length :=
            (List.length_map _).symm
      _ = (rebuilt.map (fun it ↦ (it.1, it.2.1))).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
      _ ≤ replacedNew.card := Finset.card_le_card hsub
  have hlen_sum : rebuilt.length ≤ (rebuilt.map (fun it ↦ it.2.2.2.length)).sum := by
    have h1 : ∀ l : List (ℕ × ℕ × ℝ × List (Point2D × Point2D)),
        (∀ it ∈ l, 1 ≤ it.2.2.2.length) → l.length ≤ (l.map (fun it ↦ it.2.2.2.length)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hall
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hhd := hall hd List.mem_cons_self
        have htl := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        omega
    refine h1 rebuilt fun it hit ↦ ?_
    have hne := (hval it hit).2.2.2.1
    cases hp : it.2.2.2 with
    | nil => exact (hne hp).elim
    | cons _ _ => simp
  have hsum_eq : (rebuilt.map (fun it ↦ it.2.2.2.length)).sum =
      ((rebuilt.map (fun it ↦ (it.1, it.2.1))).map (fun c ↦ (part2D'.cell c.1 c.2).card)).sum := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun it hit ↦ rebuiltItemValid_length_eq_card (hval it hit).2
  have hsum_le : (rebuilt.map (fun it ↦ it.2.2.2.length)).sum ≤
      ∑ c ∈ replacedNew, (part2D'.cell c.1 c.2).card := by
    rw [hsum_eq, list_sum_map_eq_finset_sum' _ hnd]
    exact Finset.sum_le_sum_of_subset hsub
  exact ⟨hlen_le, hlen_sum, hsum_le⟩

/-- Existence of a minimizer of any `ℕ`-valued function on a nonempty finite set. -/
theorem exists_min_nat_finset {α : Type*} (f : α → ℕ) {s : Finset α} (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  revert hne
  refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
  intro a t _ ih _
  by_cases ht : t.Nonempty
  · obtain ⟨x, hx, hmin⟩ := ih ht
    by_cases hle : f a ≤ f x
    · exact ⟨a, Finset.mem_insert_self a t, fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans hle (hmin y hyt)⟩
    · exact ⟨x, Finset.mem_insert_of_mem hx, fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt⟩
  · exact ⟨a, Finset.mem_insert_self a t, fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact le_rfl
      · exact (ht ⟨y, hyt⟩).elim⟩

/-- Existence of a maximizer of any `ℕ`-valued function on a nonempty finite set. -/
theorem exists_max_nat_finset {α : Type*} (f : α → ℕ) {s : Finset α} (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  classical
  revert hne
  refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
  intro a t _ ih _
  by_cases ht : t.Nonempty
  · obtain ⟨x, hx, hmax⟩ := ih ht
    by_cases hle : f x ≤ f a
    · exact ⟨a, Finset.mem_insert_self a t, fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hle⟩
    · exact ⟨x, Finset.mem_insert_of_mem hx, fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt⟩
  · exact ⟨a, Finset.mem_insert_self a t, fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact le_rfl
      · exact (ht ⟨y, hyt⟩).elim⟩

/-! ### Section 3: Unified Lemma 9 Bounds (Including `card = 0`) -/

/-- Unified `O(√(n / log (n + 2)))` block/cell count and `O(√(n log (n + 2)))` replaced-size bounds
on ANY valid `DynPartition2D` (including `card = 0`) under any valid update `op`, parameterized by
`n = max part2D.pts.card 1`. -/
theorem lem2d_unified_bounds :
    ∃ K_blk K_cnt K_sz : ℝ, 0 < K_blk ∧ 0 < K_cnt ∧ 0 < K_sz ∧
    ∀ (part2D : DynPartition2D) (op : UpdateOp),
      part2D.Valid → ValidUpdateOp part2D.pts op →
      let n : ℕ := max part2D.pts.card 1
      let sDiv : ℝ := Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1
      let sMul : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))
      let (part2D', tx, ty) := match op with
        | .insert p => (part2D.insertM p).ret
        | .delete p => (part2D.deleteM p).ret
      let replacedOld : Finset (ℕ × ℕ) :=
        (tx.toFinset ×ˢ part2D.partY.activeIds.toFinset) ∪
        (part2D.partX.activeIds.toFinset ×ˢ ty.toFinset)
      let replacedNew : Finset (ℕ × ℕ) :=
        (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
        (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)
      (part2D.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partX.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (part2D'.partY.blocks.length : ℝ) ≤ K_blk * sDiv ∧
      (replacedOld.card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ replacedOld, (part2D.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul ∧
      (replacedNew.card : ℝ) ≤ K_cnt * sDiv ∧
      ((∑ c ∈ replacedNew, (part2D'.cell c.1 c.2).card : ℕ) : ℝ) ≤ K_sz * sMul := by
  classical
  obtain ⟨C1, _C2, hC1, _hC2, _, hlem1d⟩ := lem_1d (α := ℝ) f2D_concave f2D_zero.ge
    (fun _ hx ↦ f2D_pos hx)
  obtain ⟨_, C_cnt, C_sz, _, hCcnt, hCsz, hlem2d⟩ := lem_2d
  refine ⟨2 * (C1 + 1), 2 * (C_cnt + 1) + 30, 2 * (C_sz + 1) + 4,
    by positivity, by positivity, by positivity, ?_⟩
  intro part2D op h hvalidOp
  set n : ℕ := max part2D.pts.card 1
  have hn1 : 1 ≤ n := le_max_right _ _
  set sDiv : ℝ := Real.sqrt ((n : ℝ) / Real.log ((n : ℝ) + 2)) + 1
  set sMul : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 2))
  have hsDiv_ge1 : 1 ≤ sDiv := by
    have := Real.sqrt_nonneg ((n : ℝ) / Real.log ((n : ℝ) + 2)); linarith
  have hsMul_ge : (1 : ℝ) ≤ 2 * sMul := one_le_two_sqrt_mul_log hn1
  have hsMul_nn : 0 ≤ sMul := Real.sqrt_nonneg _
  have hblk_bound : ∀ (s : DynPartition2D), s.Valid → s.pts.card ≤ 2 * n →
      (s.partX.blocks.length : ℝ) ≤ 2 * (C1 + 1) * sDiv ∧
      (s.partY.blocks.length : ℝ) ≤ 2 * (C1 + 1) * sDiv := by
    intro s hs hle2n
    have hsz := DynPartition2D.sizes_eq_card hs
    by_cases h0 : s.pts.card = 0
    · have hbx : s.partX.blocks.length = 0 := by
        have h1 : s.partX.blockTree.size ≤ s.partX.elemTree.size := hs.2.1.1.blockCount_le_size
        have h2 : s.partX.elemTree.size = s.pts.card := hsz.1
        have h3 : s.partX.blocks.length = s.partX.blockTree.size := by
          simp [DynPartition1D.blocks_eq, BTree.length_toList]
        omega
      have hby : s.partY.blocks.length = 0 := by
        have h1 : s.partY.blockTree.size ≤ s.partY.elemTree.size := hs.2.2.1.1.blockCount_le_size
        have h2 : s.partY.elemTree.size = s.pts.card := hsz.2
        have h3 : s.partY.blocks.length = s.partY.blockTree.size := by
          simp [DynPartition1D.blocks_eq, BTree.length_toList]
        omega
      rw [hbx, hby]; simp only [Nat.cast_zero]
      exact ⟨by nlinarith only [hC1, hsDiv_ge1], by nlinarith only [hC1, hsDiv_ge1]⟩
    · have hm1 : 1 ≤ s.pts.card := by omega
      have hx1d := (hlem1d s.partX hs.2.1).2.1 (by omega)
      have hy1d := (hlem1d s.partY hs.2.2.1).2.1 (by omega)
      rw [hsz.1, mul_div_assoc, div_f2D_eq_sqrt hm1] at hx1d
      rw [hsz.2, mul_div_assoc, div_f2D_eq_sqrt hm1] at hy1d
      have hsq := sqrt_div_log_le_two_of_le_two_mul hn1 hm1 hle2n
      exact ⟨by nlinarith only [hx1d.1, hsq, hC1, hsDiv_ge1],
        by nlinarith only [hy1d.1, hsq, hC1, hsDiv_ge1]⟩
  by_cases hcard0 : part2D.pts.card = 0
  · have hemp : part2D.pts = ∅ := Finset.card_eq_zero.mp hcard0
    cases op with
    | delete p =>
      exfalso; simp only [ValidUpdateOp, hemp, Finset.notMem_empty] at hvalidOp
    | insert p =>
      have hins := DynPartition2D.insertM_spec h hvalidOp.1 hvalidOp.2
      dsimp only at hins ⊢
      set part2D' := (part2D.insertM p).ret.1
      set tx := (part2D.insertM p).ret.2.1
      set ty := (part2D.insertM p).ret.2.2
      have hcard' : part2D'.pts.card = 1 := by rw [hins.2.1, hemp]; simp
      have hsz := DynPartition2D.sizes_eq_card h
      have hsz' := DynPartition2D.sizes_eq_card hins.1
      have hb0 := hblk_bound part2D h (by omega)
      have hb1 := hblk_bound part2D' hins.1 (by omega)
      have hax0 : part2D.partX.activeIds = [] := by
        have h1 : part2D.partX.blockTree.size ≤ part2D.partX.elemTree.size :=
          h.2.1.1.blockCount_le_size
        have h2 : part2D.partX.elemTree.size = part2D.pts.card := hsz.1
        have h3 : part2D.partX.activeIds.length = part2D.partX.blockTree.size := by
          simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hay0 : part2D.partY.activeIds = [] := by
        have h1 : part2D.partY.blockTree.size ≤ part2D.partY.elemTree.size :=
          h.2.2.1.1.blockCount_le_size
        have h2 : part2D.partY.elemTree.size = part2D.pts.card := hsz.2
        have h3 : part2D.partY.activeIds.length = part2D.partY.blockTree.size := by
          simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hax1 : part2D'.partX.activeIds.toFinset.card ≤ 1 := by
        have h1 : part2D'.partX.blockTree.size ≤ part2D'.partX.elemTree.size :=
          hins.1.2.1.1.blockCount_le_size
        have h2 : part2D'.partX.elemTree.size = part2D'.pts.card := hsz'.1
        have h3 : part2D'.partX.activeIds.length = part2D'.partX.blockTree.size := by
          simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
        exact (List.toFinset_card_le _).trans (by omega)
      have hay1 : part2D'.partY.activeIds.toFinset.card ≤ 1 := by
        have h1 : part2D'.partY.blockTree.size ≤ part2D'.partY.elemTree.size :=
          hins.1.2.2.1.1.blockCount_le_size
        have h2 : part2D'.partY.elemTree.size = part2D'.pts.card := hsz'.2
        have h3 : part2D'.partY.activeIds.length = part2D'.partY.blockTree.size := by
          simp [DynPartition1D.activeIds_eq, DynPartition1D.blocks_eq, BTree.length_toList]
        exact (List.toFinset_card_le _).trans (by omega)
      have hrepOld_emp : (tx.toFinset ×ˢ part2D.partY.activeIds.toFinset) ∪
          (part2D.partX.activeIds.toFinset ×ˢ ty.toFinset) = ∅ := by
        rw [hax0, hay0]; simp
      have hrepNew_card : ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card ≤ 30 := by
        have htx_c : tx.toFinset.card ≤ 15 := (List.toFinset_card_le tx).trans hins.2.2.1
        have hty_c : ty.toFinset.card ≤ 15 := (List.toFinset_card_le ty).trans hins.2.2.2.1
        calc _ ≤ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset).card +
              (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset).card := Finset.card_union_le _ _
          _ = tx.toFinset.card * part2D'.partY.activeIds.toFinset.card +
              part2D'.partX.activeIds.toFinset.card * ty.toFinset.card := by
            rw [Finset.card_product, Finset.card_product]
          _ ≤ 15 * 1 + 1 * 15 := by nlinarith
          _ = 30 := by norm_num
      have hrepNew_sum : ∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
          (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset), (part2D'.cell c.1 c.2).card ≤ 1 := by
        have hsub : ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
            (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).filter
            (fun c ↦ (part2D'.cell c.1 c.2).Nonempty) ⊆ part2D'.activeCells := by
          intro c hc
          have hne := (Finset.mem_filter.mp hc).2
          by_contra hna
          rw [cell_eq_empty_of_not_active hna] at hne
          exact Finset.not_nonempty_empty hne
        have hact_eq : part2D'.activeCells =
            part2D'.partX.activeIds.toFinset ×ˢ part2D'.partY.activeIds.toFinset := by
          ext c; simp [DynPartition2D.mem_activeCells]
        have hact_card : part2D'.activeCells.card ≤ 1 := by
          rw [hact_eq, Finset.card_product]; nlinarith
        calc ∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
              (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset), (part2D'.cell c.1 c.2).card
            = ∑ c ∈ ((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
                (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).filter
                (fun c ↦ (part2D'.cell c.1 c.2).Nonempty), (part2D'.cell c.1 c.2).card := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro c hc hnot
              simp only [Finset.mem_filter, hc, true_and, Finset.not_nonempty_iff_eq_empty] at hnot
              simp [hnot]
          _ ≤ ∑ c ∈ part2D'.activeCells, (part2D'.cell c.1 c.2).card :=
              Finset.sum_le_sum_of_subset hsub
          _ ≤ ∑ _c ∈ part2D'.activeCells, 1 := Finset.sum_le_sum fun c _ ↦ by
              have : (part2D'.cell c.1 c.2).card ≤ part2D'.pts.card :=
                Finset.card_le_card fun q hq ↦ (DynPartition2D.mem_cell.mp hq).1
              omega
          _ = part2D'.activeCells.card := by simp
          _ ≤ 1 := hact_card
      refine ⟨hb0.1, hb0.2, hb1.1, hb1.2, ?_, ?_, ?_, ?_⟩
      · rw [hrepOld_emp]; simp only [Finset.card_empty, Nat.cast_zero]
        nlinarith only [hCcnt, hsDiv_ge1]
      · rw [hrepOld_emp]; simp only [Finset.sum_empty, Nat.cast_zero]
        nlinarith only [hCsz, hsMul_nn]
      · have h1 : (((tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
            (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset)).card : ℝ) ≤ 30 := by
          exact_mod_cast hrepNew_card
        nlinarith only [h1, hCcnt, hsDiv_ge1]
      · have h1 : ((∑ c ∈ (tx.toFinset ×ˢ part2D'.partY.activeIds.toFinset) ∪
            (part2D'.partX.activeIds.toFinset ×ˢ ty.toFinset),
            (part2D'.cell c.1 c.2).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hrepNew_sum
        nlinarith only [h1, hCsz, hsMul_ge, hsMul_nn]
  · have hpos : 1 ≤ part2D.pts.card := by omega
    have hn_eq : n = part2D.pts.card := max_eq_left hpos
    have h2d := hlem2d part2D h hpos
    cases op with
    | insert p =>
      have hins := DynPartition2D.insertM_spec h hvalidOp.1 hvalidOp.2
      have h2d_i := h2d.2.2.1 p hvalidOp.1 hvalidOp.2
      dsimp only at hins h2d_i ⊢
      set part2D' := (part2D.insertM p).ret.1
      have hcard'_le : part2D'.pts.card ≤ 2 * n := by
        rw [hins.2.1]; have := Finset.card_insert_le p part2D.pts; omega
      have hcard'_pos : 1 ≤ part2D'.pts.card := by
        rw [hins.2.1]; exact Finset.card_pos.mpr ⟨p, Finset.mem_insert_self p _⟩
      have hb0 := hblk_bound part2D h (by omega)
      have hb1 := hblk_bound part2D' hins.1 hcard'_le
      have hsqDiv := sqrt_div_log_le_two_of_le_two_mul hn1 hcard'_pos hcard'_le
      have hsqMul := sqrt_mul_log_le_two_of_le_two_mul hn1 hcard'_le
      have hn_cast : (part2D.pts.card : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      rw [hn_cast] at h2d_i
      have h1 := h2d_i.2.2.1
      have h2 := h2d_i.2.2.2.1
      have h3 := h2d_i.2.2.2.2.1
      have h4 := h2d_i.2.2.2.2.2
      refine ⟨hb0.1, hb0.2, hb1.1, hb1.2, ?_, ?_, ?_, ?_⟩
      · nlinarith only [h1, hCcnt, hsDiv_ge1]
      · nlinarith only [h2, hCsz, hsMul_nn]
      · nlinarith only [h3, hsqDiv, hCcnt, hsDiv_ge1]
      · nlinarith only [h4, hsqMul, hCsz, hsMul_nn]
    | delete p =>
      have hdel := DynPartition2D.deleteM_spec h hvalidOp
      have h2d_d := h2d.2.2.2 p hvalidOp
      dsimp only at hdel h2d_d ⊢
      set part2D' := (part2D.deleteM p).ret.1
      have hcard'_le : part2D'.pts.card ≤ 2 * n := by
        rw [hdel.2.1]; have := Finset.card_erase_le (s := part2D.pts) (a := p); omega
      have hb0 := hblk_bound part2D h (by omega)
      have hb1 := hblk_bound part2D' hdel.1 hcard'_le
      have hn_cast : (part2D.pts.card : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      rw [hn_cast] at h2d_d
      have h1 := h2d_d.2.2.1
      have h2 := h2d_d.2.2.2.1
      have h3 := h2d_d.2.2.2.2.1
      have h4 := h2d_d.2.2.2.2.2
      refine ⟨hb0.1, hb0.2, hb1.1, hb1.2, ?_, ?_, ?_, ?_⟩
      · nlinarith only [h1, hCcnt, hsDiv_ge1]
      · nlinarith only [h2, hCsz, hsMul_nn]
      · nlinarith only [h3, hCcnt, hsDiv_ge1]
      · nlinarith only [h4, hCsz, hsMul_nn]

end Papers.arxiv_2007_08123
