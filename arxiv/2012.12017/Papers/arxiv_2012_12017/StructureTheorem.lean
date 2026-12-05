/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2012_12017.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2012_12017.Diophantine

/-!
# The Structure Theorem for Frequent Sumsets $(hA)^{(t)}$ (arXiv:2012.12017)

This module proves Zhou and Yang's structure theorem on frequent $h$-fold integer sumsets
$(hA)^{(t)}$ (`main.tex`), together with the two key threshold
lemmas around the pivot $c'_t$ and the classical structure theorems of Nathanson and
Wu--Chen--Chen as corollaries.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2012_12017`.

* **Pivot interval and pivot membership lemmas**:
  `Int.exists_injective_coeffTuples_of_mem_Ioo`,
  `Finset.Icc_zhouYangPivot_subset_frequentNsmul`,
  `Set.Icc_zhouYangPivot_subset_frequentNsmul`,
  `Finset.zhouYangPivot_mem_frequentNsmul_succ`,
  `Set.zhouYangPivot_mem_frequentNsmul_succ`.
* **Main frequent-sumset structure theorem**:
  `Finset.exists_frequentNsmul_decomp_nonempty_Icc`,
  `Finset.exists_frequentNsmul_decomp`,
  `Set.exists_frequentNsmul_decomp`.
* **Classical sumset and frequent-sumset corollaries**:
  `Finset.exists_frequentNsmul_decomp_nathanson`,
  `Set.exists_frequentNsmul_decomp_nathanson`,
  `Finset.exists_nsmul_decomp_wuChenChen`,
  `Finset.exists_nsmul_decomp_nathanson`,
  `Set.exists_nsmul_decomp_nathanson`.

## Source correspondence

* `main.tex`:
  - Section 2 (Lemma 2.2, lines 142–193):
    `Int.exists_injective_coeffTuples_of_mem_Ioo`,
    `Finset.Icc_zhouYangPivot_subset_frequentNsmul`,
    `Set.Icc_zhouYangPivot_subset_frequentNsmul`.
  - Section 2 (Lemma 2.3, lines 196–223):
    `Finset.zhouYangPivot_mem_frequentNsmul_succ`,
    `Set.zhouYangPivot_mem_frequentNsmul_succ`.
  - Section 1 & Section 3 (Theorem 1.1, Eq. (1.1), lines 110–128 and 267–406):
    `Finset.exists_frequentNsmul_decomp_nonempty_Icc`,
    `Finset.exists_frequentNsmul_decomp`,
    `Set.exists_frequentNsmul_decomp`.
  - Section 1 (Nathanson's Theorem B, lines 102–107):
    `Finset.exists_frequentNsmul_decomp_nathanson`,
    `Set.exists_frequentNsmul_decomp_nathanson`.
  - Section 1 (Wu--Chen--Chen bound, lines 86–87):
    `Finset.exists_nsmul_decomp_wuChenChen`.
  - Section 1 (Nathanson's Theorem A, lines 81–85):
    `Finset.exists_nsmul_decomp_nathanson`,
    `Set.exists_nsmul_decomp_nathanson`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2012_12017

/-! ### Private order, index, and perturbation helpers -/

private lemma apply_pos_of_pos {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a)
    {i : Fin (k + 1)} (hi : 0 < i.1) : 0 < a i := by
  rw [← ha₀]
  exact ha (Fin.pos_iff_ne_zero.mpr (Fin.ne_of_val_ne hi.ne'))

private lemma apply_succ_pos {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a)
    (i : Fin k) : 0 < a i.succ :=
  apply_pos_of_pos ha₀ ha (Nat.succ_pos i.1)

private lemma apply_nonneg {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a)
    (i : Fin (k + 1)) : 0 ≤ a i := by
  rw [← ha₀]
  exact ha.monotone (Fin.zero_le i)

private lemma two_le_apply_of_two_le {k : ℕ} {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0)
    (ha : StrictMono a) {i : Fin (k + 1)} (hi : 2 ≤ i.1) : 2 ≤ a i := by
  have h01 : a 0 < a ⟨1, by omega⟩ := ha (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have h1i : a ⟨1, by omega⟩ < a i := ha (Fin.mk_lt_mk.mpr (by omega))
  linarith

private lemma sum_fin_eq_sum_lt_add_last {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℤ) :
    ∑ i : Fin k, f i =
      (∑ i : Fin k with i.1 + 1 < k, f i) + f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ i.1 + 1 < k) f
  have hsingleton : (Finset.univ.filter fun i : Fin k ↦ ¬ (i.1 + 1 < k)) = {lastIdx} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      lastIdx]
    omega
  rw [hsingleton, Finset.sum_singleton] at hpart
  exact hpart.symm

private lemma succ_pred_eq_last {k : ℕ} (hk : 1 ≤ k) :
    (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k).succ = Fin.last k := by
  ext1
  simp only [Fin.val_succ, Fin.val_last]
  omega

private lemma sum_pair_delta {k : ℕ} (a : Fin (k + 1) → ℤ) {y z : Fin k → ℕ}
    (j₀ j₁ : Fin k) (u v : ℤ)
    (hz : ∀ i : Fin k,
      (z i : ℤ) = (y i : ℤ) + (if i = j₀ then u else 0) + (if i = j₁ then v else 0)) :
    (((∑ i : Fin k, z i : ℕ) : ℤ) = ((∑ i : Fin k, y i : ℕ) : ℤ) + u + v) ∧
      ∑ i : Fin k, (z i : ℤ) * a i.succ =
        (∑ i : Fin k, (y i : ℤ) * a i.succ) + u * a j₀.succ + v * a j₁.succ := by
  constructor
  · rw [Nat.cast_sum, Nat.cast_sum]
    simp_rw [hz]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hterm (i : Fin k) :
        (z i : ℤ) * a i.succ =
          (y i : ℤ) * a i.succ + (if i = j₀ then u * a i.succ else 0) +
            (if i = j₁ then v * a i.succ else 0) := by
      rw [hz i]
      split_ifs <;> ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Pivot interval lemma -/

namespace Int

/-- Every integer `n` strictly between `Int.zhouYangPivot a t - a (Fin.last k)` and
`Int.zhouYangPivot a t` admits `t` distinct nonnegative integer `k`-tuples summing to `n` as linear
combinations of `a 1, ..., a k` with coordinate sum at most `Nat.zhouYangBound a t`. -/
theorem exists_injective_coeffTuples_of_mem_Ioo {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) {n : ℤ} (hlo : Int.zhouYangPivot a t - a (Fin.last k) < n)
    (hhi : n < Int.zhouYangPivot a t) :
    ∃ x : Fin t → Fin k → ℕ, Function.Injective x ∧
      ∀ s, (∑ i, x s i ≤ Nat.zhouYangBound a t) ∧ ∑ i, (x s i : ℤ) * a i.succ = n := by
  have hb_pos : ∀ i : Fin k, 0 < a i.succ := apply_succ_pos ha₀ ha
  have hb_gcd : (Finset.univ.image fun i : Fin k ↦ a i.succ).gcd id = 1 :=
    Int.gcd_image_succ_eq_one ha₀ ha hgcd
  choose y hy_sum hy_bd using fun s : Fin t ↦
    Int.exists_mod_shifted_linear_comb hb_pos hb_gcd n s.1
  have hy_upper (s : Fin t) (j : Fin k) (hj : j.1 + 1 < k) :
      y s j ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 := by
    have hbd := (hy_bd s j hj).2
    have hidx : (⟨j.1 + 1, hj⟩ : Fin k).succ = ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ := rfl
    rw [hidx] at hbd
    have hs_le : ((s.1 + 1 : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast s.isLt
    have hmul := mul_le_mul_of_nonneg_right hs_le
      (apply_nonneg ha₀ ha ⟨j.1 + 2, Nat.succ_lt_succ hj⟩)
    linarith
  have hk1 : 1 ≤ k := by omega
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
  have halast_pos : 0 < a (Fin.last k) := apply_pos_of_pos ha₀ ha (by simp; omega)
  have hy_nonneg (s : Fin t) (i : Fin k) : 0 ≤ y s i := by
    by_cases hi : i.1 + 1 < k
    · have hlo_i := (hy_bd s i hi).1
      have hpos : 0 ≤ (s.1 : ℤ) * a (⟨i.1 + 1, hi⟩ : Fin k).succ :=
        mul_nonneg (Int.natCast_nonneg s.1) (hb_pos _).le
      linarith
    · have hi_eq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
      rw [hi_eq]
      have hsplit := sum_fin_eq_sum_lt_add_last hk1 (fun j ↦ y s j * a j.succ)
      rw [hy_sum s, succ_pred_eq_last hk1] at hsplit
      have hpivot := Int.sum_mul_succ_lt_le_zhouYangPivot ha₀ ha (hy_upper s)
      have hneg1 : (-1 : ℤ) * a (Fin.last k) < y s lastIdx * a (Fin.last k) := by linarith
      have hgt : (-1 : ℤ) < y s lastIdx := lt_of_mul_lt_mul_right hneg1 halast_pos.le
      omega
  let x : Fin t → Fin k → ℕ := fun s i ↦ (y s i).natAbs
  have hx_cast (s : Fin t) (i : Fin k) : (x s i : ℤ) = y s i :=
    Int.natAbs_of_nonneg (hy_nonneg s i)
  refine ⟨x, ?_, fun s ↦ ⟨?_, ?_⟩⟩
  · intro s₁ s₂ hs
    let i₀ : Fin k := ⟨0, by omega⟩
    have hi₀ : i₀.1 + 1 < k := by dsimp only [i₀]; omega
    have hx₀ : (x s₁ i₀ : ℤ) = (x s₂ i₀ : ℤ) := congrArg Int.ofNat (congr_fun hs i₀)
    rw [hx_cast s₁ i₀, hx_cast s₂ i₀] at hx₀
    have hb₁ := hy_bd s₁ i₀ hi₀
    have hb₂ := hy_bd s₂ i₀ hi₀
    have ha₂_pos : 0 < a (⟨i₀.1 + 1, hi₀⟩ : Fin k).succ := hb_pos _
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((s₁.1 + 1 : ℕ) : ℤ) ≤ (s₂.1 : ℤ) := by exact_mod_cast hlt
      have hmul := mul_le_mul_of_nonneg_right hle ha₂_pos.le
      linarith
    · have hle : ((s₂.1 + 1 : ℕ) : ℤ) ≤ (s₁.1 : ℤ) := by exact_mod_cast hgt
      have hmul := mul_le_mul_of_nonneg_right hle ha₂_pos.le
      linarith
  · have hsum_cast : ((∑ i : Fin k, x s i : ℕ) : ℤ) = ∑ i : Fin k, y s i := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hx_cast s i
    have hlin := Int.sum_mul_succ_eq_sum_mul_last_sub hk1 a (y s)
    rw [hy_sum s, ← hsum_cast] at hlin
    have hdiff := Int.sum_mul_sub_le_zhouYangBound_add_one_mul_sub_zhouYangPivot
      hk ha₀ ha ht (hy_upper s)
    have hmul_lt :
        ((∑ i : Fin k, x s i : ℕ) : ℤ) * a (Fin.last k) <
          ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) * a (Fin.last k) := by linarith
    have hlt_z := lt_of_mul_lt_mul_right hmul_lt halast_pos.le
    have hlt_nat : ∑ i : Fin k, x s i < Nat.zhouYangBound a t + 1 := Int.ofNat_lt.mp hlt_z
    omega
  · simp_rw [hx_cast s]
    exact hy_sum s

end Int

namespace Finset

/-- The discrete interval `[Int.zhouYangPivot a t - a (Fin.last k) + 1, Int.zhouYangPivot a t - 1]`
is contained in `Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t`. -/
theorem Icc_zhouYangPivot_subset_frequentNsmul {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    Finset.Icc (Int.zhouYangPivot a t - a (Fin.last k) + 1) (Int.zhouYangPivot a t - 1) ⊆
      frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha _ ht]
  exact Int.exists_injective_coeffTuples_of_mem_Ioo hk ha₀ ha hgcd ht (by omega) (by omega)

end Finset

namespace Set

/-- Set-level form: the integer interval
`[Int.zhouYangPivot a t - a (Fin.last k) + 1, Int.zhouYangPivot a t - 1]` is contained in
`Set.frequentNsmul (Set.range a) (Nat.zhouYangBound a t) t`. -/
theorem Icc_zhouYangPivot_subset_frequentNsmul {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    Set.Icc (Int.zhouYangPivot a t - a (Fin.last k) + 1) (Int.zhouYangPivot a t - 1) ⊆
      frequentNsmul (Set.range a) (Nat.zhouYangBound a t) t := by
  have hsub := Finset.coe_subset.mpr
    (Finset.Icc_zhouYangPivot_subset_frequentNsmul hk ha₀ ha hgcd ht)
  simpa only [Finset.coe_Icc, Finset.coe_frequentNsmul ht, Finset.coe_image, Finset.coe_univ,
    Set.image_univ] using hsub

end Set

/-! ### Pivot membership at `Nat.zhouYangBound a t + 1` -/

namespace Finset

/-- For any strictly increasing sequence `0 = a 0 < a 1 < ... < a k` with `2 ≤ k` and `0 < t`,
the pivot `Int.zhouYangPivot a t` lies in
`Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t + 1) t` (without requiring
coprimality). -/
theorem zhouYangPivot_mem_frequentNsmul_succ {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    Int.zhouYangPivot a t ∈
      frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t + 1) t := by
  rw [Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha _ ht]
  let q₁ (r : Fin t) (i : Fin k) : ℤ :=
    if h : i.1 + 1 < k then ((t - r.1 : ℕ) : ℤ) * a ⟨i.1 + 2, Nat.succ_lt_succ h⟩ - 1 else 0
  let q₂ (r : Fin t) (i : Fin k) : ℤ :=
    if 1 ≤ i.1 then (r.1 : ℤ) * a i.castSucc else 0
  let q (r : Fin t) (i : Fin k) : ℤ := q₁ r i + q₂ r i
  have hq_nonneg (r : Fin t) (i : Fin k) : 0 ≤ q r i := by
    have h1 : 0 ≤ q₁ r i := by
      dsimp only [q₁]
      split_ifs with h
      · have htr : (1 : ℤ) ≤ ((t - r.1 : ℕ) : ℤ) := by
          have : 1 ≤ t - r.1 := by omega
          exact_mod_cast this
        have ha2 : 2 ≤ a ⟨i.1 + 2, Nat.succ_lt_succ h⟩ :=
          two_le_apply_of_two_le ha₀ ha (by simp)
        nlinarith
      · exact le_rfl
    have h2 : 0 ≤ q₂ r i := by
      dsimp only [q₂]
      split_ifs with h
      · exact mul_nonneg (Int.natCast_nonneg r.1) (apply_nonneg ha₀ ha _)
      · exact le_rfl
    exact add_nonneg h1 h2
  let p : Fin t → Fin k → ℕ := fun r i ↦ (q r i).natAbs
  have hp_cast (r : Fin t) (i : Fin k) : (p r i : ℤ) = q r i :=
    Int.natAbs_of_nonneg (hq_nonneg r i)
  let S : Finset (Fin k) := Finset.univ.filter fun m : Fin k ↦ 1 ≤ m.1
  have hsum_q₁ (r : Fin t) (w : Fin (k + 1) → ℤ) :
      ∑ i : Fin k, q₁ r i * w i.succ =
        ∑ m ∈ S, (((t : ℤ) - (r.1 : ℤ)) * a m.succ - 1) * w m.castSucc := by
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k ↦ i.1 + 1 < k)
      (fun i ↦ q₁ r i * w i.succ)).symm
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ (i.1 + 1 < k)), q₁ r i * w i.succ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : ¬ (i.1 + 1 < k) := (Finset.mem_filter.mp hi).2
      simp [q₁, hni]
    rw [hpart, hzero, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 + 1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro m hm
      have hm1 : 1 ≤ m.1 := (Finset.mem_filter.mp hm).2
      refine ⟨⟨m.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext1
        dsimp only
        omega
    · intro i hi
      have hik : i.1 + 1 < k := (Finset.mem_filter.mp hi).2
      have hcast_tr : ((t - r.1 : ℕ) : ℤ) = (t : ℤ) - (r.1 : ℤ) := Nat.cast_sub r.isLt.le
      have hidx1 : (⟨i.1 + 1, hik⟩ : Fin k).succ = ⟨i.1 + 2, Nat.succ_lt_succ hik⟩ := rfl
      have hidx2 : (⟨i.1 + 1, hik⟩ : Fin k).castSucc = i.succ := rfl
      simp only [q₁, hik, ↓reduceDIte, hcast_tr, hidx1, hidx2]
  have hsum_q₂ (r : Fin t) (w : Fin (k + 1) → ℤ) :
      ∑ m : Fin k, q₂ r m * w m.succ = ∑ m ∈ S, ((r.1 : ℤ) * a m.castSucc) * w m.succ := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [q₂]
    split_ifs <;> simp
  refine ⟨p, ?_, fun r ↦ ⟨?_, ?_⟩⟩
  · intro r₁ r₂ hr
    let lastIdx : Fin k := ⟨k - 1, by omega⟩
    have hnot : ¬ (lastIdx.1 + 1 < k) := by dsimp only [lastIdx]; omega
    have hge1 : 1 ≤ lastIdx.1 := by dsimp only [lastIdx]; omega
    have hp_eq : (p r₁ lastIdx : ℤ) = (p r₂ lastIdx : ℤ) :=
      congrArg Int.ofNat (congr_fun hr lastIdx)
    rw [hp_cast r₁ lastIdx, hp_cast r₂ lastIdx] at hp_eq
    dsimp only [q, q₁, q₂] at hp_eq
    simp only [hnot, ↓reduceDIte, hge1, ↓reduceIte, zero_add] at hp_eq
    have ha_pos : 0 < a lastIdx.castSucc :=
      apply_pos_of_pos ha₀ ha (by simp [lastIdx]; omega)
    have hr_val : (r₁.1 : ℤ) = (r₂.1 : ℤ) := mul_right_cancel₀ ha_pos.ne' hp_eq
    exact Fin.ext (Int.ofNat.inj hr_val)
  · have hcast_sum :
        ((∑ i : Fin k, p r i : ℕ) : ℤ) =
          (∑ i : Fin k, q₁ r i * 1) + ∑ i : Fin k, q₂ r i * 1 := by
      rw [Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hp_cast r i, mul_one, mul_one]
    have hle_z :
        ((∑ i : Fin k, p r i : ℕ) : ℤ) ≤ ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) := by
      rw [hcast_sum, hsum_q₁ r (fun _ ↦ 1), hsum_q₂ r (fun _ ↦ 1), ← Finset.sum_add_distrib,
        Int.cast_zhouYangBound_add_one_eq_sum_one_le hk ha₀ ha ht]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hmul : (r.1 : ℤ) * a m.castSucc ≤ (r.1 : ℤ) * a m.succ :=
        mul_le_mul_of_nonneg_left (ha Fin.castSucc_lt_succ).le (Int.natCast_nonneg r.1)
      linarith
    exact Int.ofNat_le.mp hle_z
  · calc ∑ i : Fin k, (p r i : ℤ) * a i.succ
        = (∑ i : Fin k, q₁ r i * a i.succ) + ∑ i : Fin k, q₂ r i * a i.succ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hp_cast r i]
          dsimp only [q]
          ring
      _ = ∑ m ∈ S, a m.castSucc * ((t : ℤ) * a m.succ - 1) := by
          rw [hsum_q₁ r a, hsum_q₂ r a, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = Int.zhouYangPivot a t := (Int.zhouYangPivot_def a t).symm

end Finset

namespace Set

/-- Set-level form: for any strictly increasing sequence `0 = a 0 < a 1 < ... < a k` with `2 ≤ k`
and `0 < t`, the pivot `Int.zhouYangPivot a t` belongs to
`Set.frequentNsmul (Set.range a) (Nat.zhouYangBound a t + 1) t`. -/
theorem zhouYangPivot_mem_frequentNsmul_succ {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) {t : ℕ} (ht : 0 < t) :
    Int.zhouYangPivot a t ∈
      frequentNsmul (Set.range a) (Nat.zhouYangBound a t + 1) t := by
  have hmem := Finset.mem_coe.mpr (Finset.zhouYangPivot_mem_frequentNsmul_succ hk ha₀ ha ht)
  simpa only [Finset.coe_frequentNsmul ht, Finset.coe_image, Finset.coe_univ,
    Set.image_univ] using hmem

end Set

/-! ### Private inductive step helpers for the main structure theorem -/

private lemma mem_singleton_sub_iff {M x : ℤ} {D : Finset ℤ} :
    x ∈ ({M} : Finset ℤ) - D ↔ M - x ∈ D := by
  rw [Finset.mem_sub]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Finset.mem_singleton.mp hu, sub_sub_cancel]
    exact hv
  · intro hx
    exact ⟨M, Finset.mem_singleton_self M, M - x, hx, sub_sub_cancel M x⟩

private lemma mem_singleton_sub_succ_iff (m : ℕ) (ak x : ℤ) (D : Finset ℤ) :
    x ∈ ({((m + 1 : ℕ) : ℤ) * ak} : Finset ℤ) - D ↔
      x - ak ∈ ({(m : ℤ) * ak} : Finset ℤ) - D := by
  rw [mem_singleton_sub_iff, mem_singleton_sub_iff]
  have heq : ((m + 1 : ℕ) : ℤ) * ak - x = (m : ℤ) * ak - (x - ak) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [heq]

private lemma coeff_le_of_notMem_frequentNsmul {k h t : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {n : ℤ}
    (hnot : n ∉ Finset.frequentNsmul (Finset.univ.image a) h t) {y : Fin k → ℕ}
    (hy_sum : ∑ i, y i ≤ h + 1) (hy_lin : ∑ i, (y i : ℤ) * a i.succ = n)
    (j : Fin k) (hj : j.1 + 1 < k) :
    (y j : ℤ) ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 := by
  by_contra hlt
  push Not at hlt
  let j₁ : Fin k := ⟨j.1 + 1, hj⟩
  have hj_ne : j ≠ j₁ := fun heq ↦ by have hv := congrArg Fin.val heq; dsimp only [j₁] at hv; omega
  have hj₁_succ : j₁.succ = ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ := rfl
  let A₁ : ℕ := (a j.succ).natAbs
  let A₂ : ℕ := (a j₁.succ).natAbs
  have hA₁_cast : (A₁ : ℤ) = a j.succ := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
  have hA₂_cast : (A₂ : ℤ) = a j₁.succ := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
  have hA₁_pos : 0 < A₁ := by have := apply_succ_pos ha₀ ha j; omega
  have hyj_ge : t * A₂ ≤ y j := by
    have hz : ((t * A₂ : ℕ) : ℤ) ≤ (y j : ℤ) := by rw [Nat.cast_mul, hA₂_cast, hj₁_succ]; omega
    exact Int.ofNat_le.mp hz
  let z : Fin t → Fin k → ℕ := fun r i ↦
    if i = j then y j - (r.1 + 1) * A₂ else if i = j₁ then y j₁ + (r.1 + 1) * A₁ else y i
  have hz_cast (r : Fin t) (i : Fin k) :
      (z r i : ℤ) =
        (y i : ℤ) + (if i = j then -(((r.1 + 1 : ℕ) : ℤ) * a j₁.succ) else 0) +
          (if i = j₁ then ((r.1 + 1 : ℕ) : ℤ) * a j.succ else 0) := by
    by_cases hij : i = j
    · subst hij
      have hle : (r.1 + 1) * A₂ ≤ y i := (Nat.mul_le_mul_right A₂ r.isLt).trans hyj_ge
      simp only [z, ↓reduceIte, hj_ne, Nat.cast_sub hle, Nat.cast_mul, hA₂_cast]
      ring
    · by_cases hij₁ : i = j₁
      · subst hij₁
        simp only [z, hij, ↓reduceIte, Nat.cast_add, Nat.cast_mul, hA₁_cast]
        ring
      · simp only [z, hij, hij₁, ↓reduceIte, add_zero]
  apply hnot
  rw [Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha h ht]
  refine ⟨z, ?_, fun r ↦ ?_⟩
  · intro r₁ r₂ hr
    have heval := congr_fun hr j₁
    simp only [z, hj_ne.symm, ↓reduceIte] at heval
    have hsucc := Nat.eq_of_mul_eq_mul_right hA₁_pos (Nat.add_left_cancel heval)
    exact Fin.ext (by omega)
  · obtain ⟨hsum_z, hlin_z⟩ := sum_pair_delta a j j₁
      (-(((r.1 + 1 : ℕ) : ℤ) * a j₁.succ)) (((r.1 + 1 : ℕ) : ℤ) * a j.succ) (hz_cast r)
    refine ⟨?_, by rw [hlin_z, hy_lin]; ring⟩
    have ha_lt : a j.succ < a j₁.succ :=
      ha (Fin.succ_lt_succ_iff.mpr (Fin.lt_def.mpr (Nat.lt_succ_self j.1)))
    have hr1 : (1 : ℤ) ≤ ((r.1 + 1 : ℕ) : ℤ) := by omega
    have hpos_drop : 1 ≤ ((r.1 + 1 : ℕ) : ℤ) * (a j₁.succ - a j.succ) := by nlinarith
    have hy_z : ((∑ i : Fin k, y i : ℕ) : ℤ) ≤ ((h + 1 : ℕ) : ℤ) := by exact_mod_cast hy_sum
    rw [Nat.cast_add, Nat.cast_one] at hy_z
    exact Int.ofNat_le.mp (by linarith)

private lemma sub_last_mem_frequentNsmul {k m t : ℕ} (hk : 1 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {n : ℤ} {x : Fin t → Fin k → ℕ}
    (hx_inj : Function.Injective x)
    (hx_sum : ∀ s, ∑ i, x s i - 1 ≤ m)
    (hx_lin : ∀ s, ∑ i, (x s i : ℤ) * a i.succ = n)
    (hx_pos : ∀ s, 1 ≤ x s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    n - a (Fin.last k) ∈ Finset.frequentNsmul (Finset.univ.image a) m t := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let x' : Fin t → Fin k → ℕ := fun s i ↦ if i = lastIdx then x s lastIdx - 1 else x s i
  have hx'_cast (s : Fin t) (i : Fin k) :
      (x' s i : ℤ) = (x s i : ℤ) + (if i = lastIdx then -1 else 0) +
        (if i = lastIdx then 0 else 0) := by
    by_cases h : i = lastIdx
    · subst h
      have hpos : 1 ≤ x s lastIdx := hx_pos s
      simp only [x', ↓reduceIte, Nat.cast_sub hpos, Nat.cast_one]
      ring
    · simp only [x', h, ↓reduceIte, add_zero]
  rw [Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha m ht]
  refine ⟨x', ?_, fun s ↦ ?_⟩
  · intro s₁ s₂ hs
    apply hx_inj
    ext i
    have hi := congr_fun hs i
    by_cases h : i = lastIdx
    · subst h
      simp only [x', ↓reduceIte] at hi
      have h1 : 1 ≤ x s₁ lastIdx := hx_pos s₁
      have h2 : 1 ≤ x s₂ lastIdx := hx_pos s₂
      omega
    · simpa only [x', h, ↓reduceIte] using hi
  · obtain ⟨hsum_z, hlin_z⟩ := sum_pair_delta a lastIdx lastIdx (-1) 0 (hx'_cast s)
    refine ⟨?_, ?_⟩
    · have hge1 : 1 ≤ ∑ i : Fin k, x s i :=
        (hx_pos s).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx))
      have hsub_eq : ∑ i : Fin k, x' s i = ∑ i : Fin k, x s i - 1 := by
        have hcast : ((∑ i : Fin k, x' s i : ℕ) : ℤ) = ((∑ i : Fin k, x s i - 1 : ℕ) : ℤ) := by
          rw [hsum_z, Nat.cast_sub hge1, Nat.cast_one]
          ring
        exact Int.ofNat.inj hcast
      rw [hsub_eq]
      exact hx_sum s
    · rw [hlin_z, hx_lin s, succ_pred_eq_last hk]
      ring

private lemma exists_greedy_carry_zero_last {k h t : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {n : ℤ} {y₀ : Fin k → ℕ}
    (hy₀_last : y₀ ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0)
    (hy₀_sum : ∑ i, y₀ i ≤ h) (hy₀_lin : ∑ i, (y₀ i : ℤ) * a i.succ = n) :
    ∃ y : Fin k → ℕ,
      y ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = 0 ∧
      ∑ i, y i ≤ h ∧
      ∑ i, (y i : ℤ) * a i.succ = n ∧
      ∀ (j : Fin k) (hj : j.1 + 1 < k), j.1 < k - 2 →
        (y j : ℤ) ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
  suffices hstep :
      ∀ m ≤ k - 2, ∃ y : Fin k → ℕ,
        y lastIdx = 0 ∧ ∑ i, y i ≤ h ∧ ∑ i, (y i : ℤ) * a i.succ = n ∧
        ∀ (j : Fin k) (hj : j.1 + 1 < k), j.1 < m →
          (y j : ℤ) ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 from
    hstep (k - 2) le_rfl
  intro m hm
  induction m with
  | zero =>
    exact ⟨y₀, hy₀_last, hy₀_sum, hy₀_lin, fun j _ hj0 ↦ (Nat.not_lt_zero j.1 hj0).elim⟩
  | succ m ih =>
    obtain ⟨y, hy_last, hy_sum, hy_lin, hy_bd⟩ := ih (by omega)
    let j₀ : Fin k := ⟨m, by omega⟩
    let j₁ : Fin k := ⟨m + 1, by omega⟩
    have hj₀_ne_last : lastIdx ≠ j₀ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [lastIdx, j₀] at hv; omega
    have hj₁_ne_last : lastIdx ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [lastIdx, j₁] at hv; omega
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [j₀, j₁] at hv; omega
    let A₁ : ℕ := (a j₀.succ).natAbs
    let A₂ : ℕ := (a j₁.succ).natAbs
    have hA₁_cast : (A₁ : ℤ) = a j₀.succ := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
    have hA₂_cast : (A₂ : ℤ) = a j₁.succ := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
    have hA₂_pos : 0 < A₂ := by have := apply_succ_pos ha₀ ha j₁; omega
    let M : ℕ := t * A₂
    let q : ℕ := y j₀ / M
    let rem : ℕ := y j₀ % M
    have hdiv : M * q + rem = y j₀ := Nat.div_add_mod (y j₀) M
    have hrem_lt : rem < M := Nat.mod_lt (y j₀) (Nat.mul_pos ht hA₂_pos)
    let y' : Fin k → ℕ := fun i ↦
      if i = j₀ then rem else if i = j₁ then y j₁ + q * (t * A₁) else y i
    have hy'_cast (i : Fin k) :
        (y' i : ℤ) =
          (y i : ℤ) + (if i = j₀ then -((q : ℤ) * (t : ℤ) * a j₁.succ) else 0) +
            (if i = j₁ then (q : ℤ) * (t : ℤ) * a j₀.succ else 0) := by
      by_cases hi0 : i = j₀
      · subst hi0
        have hdiv_z : ((M * q + rem : ℕ) : ℤ) = (y j₀ : ℤ) := congrArg Int.ofNat hdiv
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hA₂_cast] at hdiv_z
        simp only [y', ↓reduceIte, hj_ne]
        linarith
      · by_cases hi1 : i = j₁
        · subst hi1
          simp only [y', hi0, ↓reduceIte, Nat.cast_add, Nat.cast_mul, hA₁_cast]
          ring
        · simp only [y', hi0, hi1, ↓reduceIte, add_zero]
    obtain ⟨hsum_z, hlin_z⟩ := sum_pair_delta a j₀ j₁
      (-((q : ℤ) * (t : ℤ) * a j₁.succ)) ((q : ℤ) * (t : ℤ) * a j₀.succ) hy'_cast
    refine ⟨y', by simp [y', hj₀_ne_last, hj₁_ne_last, hy_last], ?_,
      by rw [hlin_z, hy_lin]; ring, fun j hj hjm ↦ ?_⟩
    · have ha_le : 0 ≤ a j₁.succ - a j₀.succ := by
        have : a j₀.succ < a j₁.succ :=
          ha (Fin.succ_lt_succ_iff.mpr (Fin.lt_def.mpr (Nat.lt_succ_self m)))
        linarith
      have hdrop : 0 ≤ (q : ℤ) * (t : ℤ) * (a j₁.succ - a j₀.succ) :=
        mul_nonneg (mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg t)) ha_le
      have hy_z : ((∑ i : Fin k, y i : ℕ) : ℤ) ≤ (h : ℤ) := by exact_mod_cast hy_sum
      exact Int.ofNat_le.mp (by linarith)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with hlt_m | heq_m
      · have hne0 : j ≠ j₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hlt_m
        have hne1 : j ≠ j₁ := fun heq ↦ by subst heq; dsimp only [j₁] at hlt_m; omega
        simp only [y', hne0, hne1, ↓reduceIte]
        exact hy_bd j hj hlt_m
      · have hj_eq : j = j₀ := Fin.ext heq_m
        have hidx : (⟨j.1 + 2, Nat.succ_lt_succ hj⟩ : Fin (k + 1)) = j₁.succ := by
          ext1; dsimp only [j₁, Fin.val_succ]; omega
        rw [hidx, hj_eq]
        simp only [y', ↓reduceIte]
        have hz : (rem : ℤ) < ((t * A₂ : ℕ) : ℤ) := by exact_mod_cast hrem_lt
        rw [Nat.cast_mul, hA₂_cast] at hz
        omega

private lemma sub_last_mem_frequentNsmul_of_gt_pivot {k h t : ℕ} (hk : 2 ≤ k)
    {a : Fin (k + 1) → ℤ} (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {n : ℤ}
    (hn : n ∈ Finset.frequentNsmul (Finset.univ.image a) h t) (hgt : Int.zhouYangPivot a t < n) :
    n - a (Fin.last k) ∈ Finset.frequentNsmul (Finset.univ.image a) h t := by
  obtain ⟨x, hx_inj, hx_mem⟩ :=
    (Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha h ht).mp hn
  have hk1 : 1 ≤ k := by omega
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
  by_cases hall : ∀ s : Fin t, 1 ≤ x s lastIdx
  · exact sub_last_mem_frequentNsmul hk1 ha₀ ha ht hx_inj
      (fun s ↦ (Nat.sub_le _ 1).trans (hx_mem s).1) (fun s ↦ (hx_mem s).2) hall
  · push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    obtain ⟨y, hy_last, hy_sum, hy_lin, hy_bd⟩ := exists_greedy_carry_zero_last hk ha₀ ha ht
      (by omega : x s₀ lastIdx = 0) (hx_mem s₀).1 (hx_mem s₀).2
    let penultIdx : Fin k := ⟨k - 2, by omega⟩
    let A₁ : ℕ := (a penultIdx.succ).natAbs
    let A₂ : ℕ := (a (Fin.last k)).natAbs
    have hA₁_cast : (A₁ : ℤ) = a penultIdx.succ := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
    have hA₂_cast : (A₂ : ℤ) = a (Fin.last k) := Int.natAbs_of_nonneg (apply_nonneg ha₀ ha _)
    have hA₁_pos : 0 < A₁ := by have := apply_succ_pos ha₀ ha penultIdx; omega
    have hypen_ge : t * A₂ ≤ y penultIdx := by
      by_contra hlt_pen
      push Not at hlt_pen
      have hall_bd (j : Fin k) (hj : j.1 + 1 < k) :
          (y j : ℤ) ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 := by
        rcases Nat.lt_or_eq_of_le (by omega : j.1 ≤ k - 2) with hlt_k2 | heq_k2
        · exact hy_bd j hj hlt_k2
        · have hj_eq : j = penultIdx := Fin.ext heq_k2
          have hidx : (⟨j.1 + 2, Nat.succ_lt_succ hj⟩ : Fin (k + 1)) = Fin.last k := by
            ext1; simp only [Fin.val_last]; omega
          rw [hidx, hj_eq]
          have hz : (y penultIdx : ℤ) < ((t * A₂ : ℕ) : ℤ) := by exact_mod_cast hlt_pen
          rw [Nat.cast_mul, hA₂_cast] at hz
          omega
      have hsplit := sum_fin_eq_sum_lt_add_last hk1 (fun j ↦ (y j : ℤ) * a j.succ)
      have hyl : y ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩ = 0 := hy_last
      rw [hy_lin, hyl, Int.ofNat_zero, zero_mul, add_zero] at hsplit
      have hle_piv := Int.sum_mul_succ_lt_le_zhouYangPivot ha₀ ha hall_bd
      linarith
    have hpen_ne_last : penultIdx ≠ lastIdx := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [penultIdx, lastIdx] at hv; omega
    let z : Fin t → Fin k → ℕ := fun r i ↦
      if i = penultIdx then y penultIdx - (r.1 + 1) * A₂
      else if i = lastIdx then (r.1 + 1) * A₁ - 1 else y i
    have hz_cast (r : Fin t) (i : Fin k) :
        (z r i : ℤ) =
          (y i : ℤ) + (if i = penultIdx then -(((r.1 + 1 : ℕ) : ℤ) * a (Fin.last k)) else 0) +
            (if i = lastIdx then ((r.1 + 1 : ℕ) : ℤ) * a penultIdx.succ - 1 else 0) := by
      by_cases hip : i = penultIdx
      · subst hip
        have hle : (r.1 + 1) * A₂ ≤ y penultIdx :=
          (Nat.mul_le_mul_right A₂ r.isLt).trans hypen_ge
        simp only [z, ↓reduceIte, hpen_ne_last, Nat.cast_sub hle, Nat.cast_mul, hA₂_cast]
        ring
      · by_cases hil : i = lastIdx
        · subst hil
          have hpos : 1 ≤ (r.1 + 1) * A₁ := Nat.mul_pos (Nat.succ_pos r.1) hA₁_pos
          have hyl : y lastIdx = 0 := hy_last
          simp only [z, hip, ↓reduceIte, hyl, Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_one,
            hA₁_cast, Nat.cast_zero]
          ring
        · simp only [z, hip, hil, ↓reduceIte, add_zero]
    rw [Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha h ht]
    refine ⟨z, ?_, fun r ↦ ?_⟩
    · intro r₁ r₂ hr
      have heval := congr_fun hr lastIdx
      simp only [z, hpen_ne_last.symm, ↓reduceIte] at heval
      have hp1 : 1 ≤ (r₁.1 + 1) * A₁ := Nat.mul_pos (Nat.succ_pos r₁.1) hA₁_pos
      have hp2 : 1 ≤ (r₂.1 + 1) * A₁ := Nat.mul_pos (Nat.succ_pos r₂.1) hA₁_pos
      have hsucc := Nat.eq_of_mul_eq_mul_right hA₁_pos
        (by omega : (r₁.1 + 1) * A₁ = (r₂.1 + 1) * A₁)
      exact Fin.ext (by omega)
    · obtain ⟨hsum_z, hlin_z⟩ := sum_pair_delta a penultIdx lastIdx
        (-(((r.1 + 1 : ℕ) : ℤ) * a (Fin.last k)))
        (((r.1 + 1 : ℕ) : ℤ) * a penultIdx.succ - 1) (hz_cast r)
      refine ⟨?_, ?_⟩
      · have ha_le : 0 ≤ a (Fin.last k) - a penultIdx.succ := by
          have := ha.monotone (Fin.le_last penultIdx.succ); linarith
        have hnonneg : 0 ≤ ((r.1 + 1 : ℕ) : ℤ) * (a (Fin.last k) - a penultIdx.succ) :=
          mul_nonneg (Int.natCast_nonneg _) ha_le
        have hy_z : ((∑ i : Fin k, y i : ℕ) : ℤ) ≤ (h : ℤ) := by exact_mod_cast hy_sum
        exact Int.ofNat_le.mp (by linarith)
      · rw [hlin_z, hy_lin, succ_pred_eq_last hk1]
        ring

private lemma exists_base_frequentNsmul_decomp {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      c ≤ Int.zhouYangPivot a t - a (Fin.last k) + 1 ∧
      Int.zhouYangPivot a t - 1 ≤ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      C ⊆ Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t ∧
      Finset.Icc c ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d) ⊆
        Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t ∧
      Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t =
        C ∪ Finset.Icc c ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d) ∪
          ({(Nat.zhouYangBound a t : ℤ) * a (Fin.last k)} - D) := by
  have hak2 : 2 ≤ a (Fin.last k) := two_le_apply_of_two_le ha₀ ha (by simp; omega)
  have hA_range (m : ℕ) :
      Finset.frequentNsmul (Finset.univ.image a) m t ⊆ Finset.Icc 0 ((m : ℤ) * a (Fin.last k)) := by
    refine Finset.frequentNsmul_subset_Icc (fun x hx ↦ ?_) m ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨apply_nonneg ha₀ ha i, ha.monotone (Fin.le_last i)⟩
  have hIcc_base := Finset.Icc_zhouYangPivot_subset_frequentNsmul hk ha₀ ha hgcd ht
  have hlo_mem := hIcc_base (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hhi_mem := hIcc_base (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hc'_lo_nonneg := (Finset.mem_Icc.mp (hA_range _ hlo_mem)).1
  have hc'_hi_le := (Finset.mem_Icc.mp (hA_range _ hhi_mem)).2
  let Sc : Finset ℤ :=
    (Finset.Icc 0 (Int.zhouYangPivot a t - a (Fin.last k) + 1)).filter
      fun m ↦ Finset.Icc m (Int.zhouYangPivot a t - 1) ⊆
        Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t
  have hSc_mem : Int.zhouYangPivot a t - a (Fin.last k) + 1 ∈ Sc :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc'_lo_nonneg, le_rfl⟩, hIcc_base⟩
  let c : ℤ := Sc.min' ⟨_, hSc_mem⟩
  have hc_in_Sc : c ∈ Sc := Finset.min'_mem Sc ⟨_, hSc_mem⟩
  have hc_nonneg : 0 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc_in_Sc).1).1
  have hc_le : c ≤ Int.zhouYangPivot a t - a (Fin.last k) + 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hc_in_Sc).1).2
  have hc_sub := (Finset.mem_filter.mp hc_in_Sc).2
  have hc_pred_notMem :
      c - 1 ∉ Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t := by
    intro hmem
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
    · have := (Finset.mem_Icc.mp (hA_range _ hmem)).1
      omega
    · have hmem_Sc : c - 1 ∈ Sc := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun x hx ↦ ?_⟩
        rw [Finset.mem_Icc] at hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · exact hmem
        · exact hc_sub (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩)
      have hmin : c ≤ c - 1 := Finset.min'_le Sc (c - 1) hmem_Sc
      omega
  let Sd : Finset ℤ :=
    (Finset.Icc 0 ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) -
      (Int.zhouYangPivot a t - 1))).filter
      fun m ↦ Finset.Icc (Int.zhouYangPivot a t - 1)
        ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - m) ⊆
          Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t
  have hSd_mem :
      (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - (Int.zhouYangPivot a t - 1) ∈ Sd := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun x hx ↦ ?_⟩
    rw [Finset.mem_Icc] at hx
    have hx_eq : x = Int.zhouYangPivot a t - 1 := by omega
    exact hx_eq ▸ hhi_mem
  let d : ℤ := Sd.min' ⟨_, hSd_mem⟩
  have hd_in_Sd : d ∈ Sd := Finset.min'_mem Sd ⟨_, hSd_mem⟩
  have hd_nonneg : 0 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_in_Sd).1).1
  have hd_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_in_Sd).1).2
  have hd_sub := (Finset.mem_filter.mp hd_in_Sd).2
  have hd_succ_notMem :
      (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d + 1 ∉
        Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t := by
    intro hmem
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have := (Finset.mem_Icc.mp (hA_range _ hmem)).2
      omega
    · have hmem_Sd : d - 1 ∈ Sd := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun x hx ↦ ?_⟩
        rw [Finset.mem_Icc] at hx
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · simpa only [sub_sub_eq_add_sub, sub_add_eq_add_sub] using hmem
        · exact hd_sub (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
      have hmin : d ≤ d - 1 := Finset.min'_le Sd (d - 1) hmem_Sd
      omega
  have hmid_base :
      Finset.Icc c ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d) ⊆
        Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    by_cases hxc : x ≤ Int.zhouYangPivot a t - 1
    · exact hc_sub (Finset.mem_Icc.mpr ⟨hx.1, hxc⟩)
    · exact hd_sub (Finset.mem_Icc.mpr ⟨by omega, hx.2⟩)
  let C : Finset ℤ :=
    Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t ∩ Finset.Icc 0 (c - 2)
  let D : Finset ℤ :=
    (Finset.Icc 0 (d - 2)).filter fun m ↦
      (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - m ∈
        Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t
  refine ⟨c, d, C, D, hc_nonneg, hd_nonneg, hc_le, by omega,
    Finset.inter_subset_right, Finset.filter_subset _ _, Finset.inter_subset_left, hmid_base, ?_⟩
  ext x
  simp only [Finset.mem_union, mem_singleton_sub_iff]
  constructor
  · intro hx
    have hrange := Finset.mem_Icc.mp (hA_range _ hx)
    have hne_c : x ≠ c - 1 := fun h ↦ hc_pred_notMem (h ▸ hx)
    have hne_d : x ≠ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d + 1 :=
      fun h ↦ hd_succ_notMem (h ▸ hx)
    by_cases hx1 : x ≤ c - 2
    · exact Or.inl (Or.inl (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hrange.1, hx1⟩⟩))
    · by_cases hx2 : x ≤ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d
      · exact Or.inl (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hx2⟩))
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
        simpa only [sub_sub_cancel] using hx
  · rintro ((hxC | hxIcc) | hxD)
    · exact (Finset.mem_inter.mp hxC).1
    · exact hmid_base hxIcc
    · have hmem := (Finset.mem_filter.mp hxD).2
      rwa [sub_sub_cancel] at hmem

private lemma frequentNsmul_succ_subset_decomp {k m t : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {c d : ℤ} {C D : Finset ℤ}
    (hc_le : c ≤ Int.zhouYangPivot a t - a (Fin.last k) + 1)
    (hd_le : Int.zhouYangPivot a t - 1 ≤ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d)
    (hC_sub : C ⊆ Finset.Icc 0 (c - 2)) (hD_sub : D ⊆ Finset.Icc 0 (d - 2))
    (hm : Nat.zhouYangBound a t ≤ m)
    (ih : Finset.frequentNsmul (Finset.univ.image a) m t =
      C ∪ Finset.Icc c ((m : ℤ) * a (Fin.last k) - d) ∪
        ({(m : ℤ) * a (Fin.last k)} - D)) :
    Finset.frequentNsmul (Finset.univ.image a) (m + 1) t ⊆
      C ∪ Finset.Icc c (((m + 1 : ℕ) : ℤ) * a (Fin.last k) - d) ∪
        ({((m + 1 : ℕ) : ℤ) * a (Fin.last k)} - D) := by
  have hak2 : 2 ≤ a (Fin.last k) := two_le_apply_of_two_le ha₀ ha (by simp; omega)
  have hmul_m : (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) ≤ (m : ℤ) * a (Fin.last k) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hm) (by omega)
  have hmul_m1 :
      ((Nat.zhouYangBound a t + 1 : ℕ) : ℤ) * a (Fin.last k) ≤
        ((m + 1 : ℕ) : ℤ) * a (Fin.last k) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.add_le_add_right hm 1)) (by omega)
  intro n hn
  by_cases hnc' : n = Int.zhouYangPivot a t
  · rw [hnc']
    refine Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, ?_⟩))
    rw [Nat.cast_add, Nat.cast_one] at hmul_m1 ⊢
    nlinarith
  · by_cases hnm : n ∈ Finset.frequentNsmul (Finset.univ.image a) m t
    · by_cases hn_le : n ≤ ((m + 1 : ℕ) : ℤ) * a (Fin.last k) - d
      · rw [ih] at hnm
        simp only [Finset.mem_union] at hnm ⊢
        rcases hnm with (hnC | hnIcc) | hnD
        · exact Or.inl (Or.inl hnC)
        · exact Or.inl (Or.inr (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hn_le⟩))
        · have hD_bd := Finset.mem_Icc.mp (hD_sub (mem_singleton_sub_iff.mp hnD))
          exact Or.inl (Or.inr (Finset.mem_Icc.mpr ⟨by omega, hn_le⟩))
      · push Not at hn_le
        have hpiv_lt : Int.zhouYangPivot a t < n := by
          rw [Nat.cast_add, Nat.cast_one] at hmul_m1 hn_le; nlinarith
        have hsub_mem := sub_last_mem_frequentNsmul_of_gt_pivot hk ha₀ ha ht hnm hpiv_lt
        rw [ih] at hsub_mem
        simp only [Finset.mem_union] at hsub_mem ⊢
        have hgt_m : (m : ℤ) * a (Fin.last k) - d < n - a (Fin.last k) := by
          rw [Nat.cast_add, Nat.cast_one] at hn_le; linarith
        rcases hsub_mem with (hC_mem | hIcc_mem) | hD_mem
        · have := (Finset.mem_Icc.mp (hC_sub hC_mem)).2; omega
        · have := (Finset.mem_Icc.mp hIcc_mem).2; omega
        · exact Or.inr ((mem_singleton_sub_succ_iff m (a (Fin.last k)) n D).mpr hD_mem)
    · obtain ⟨x, hx_inj, hx_mem⟩ :=
        (Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha (m + 1) ht).mp hn
      have hx_bd (s : Fin t) (j : Fin k) (hj : j.1 + 1 < k) :
          (x s j : ℤ) ≤ (t : ℤ) * a ⟨j.1 + 2, Nat.succ_lt_succ hj⟩ - 1 :=
        coeff_le_of_notMem_frequentNsmul ha₀ ha ht hnm (hx_mem s).1 (hx_mem s).2 j hj
      have hex_eq : ∃ s₀ : Fin t, ∑ i, x s₀ i = m + 1 := by
        by_contra hall_lt
        push Not at hall_lt
        exact hnm ((Finset.mem_frequentNsmul_image_iff_exists_injective ha₀ ha m ht).mpr
          ⟨x, hx_inj, fun s ↦ ⟨by have := (hx_mem s).1; have := hall_lt s; omega, (hx_mem s).2⟩⟩)
      obtain ⟨s₀, hs₀⟩ := hex_eq
      have hk1 : 1 ≤ k := by omega
      have hn_ge_piv : Int.zhouYangPivot a t ≤ n := by
        have hlin := Int.sum_mul_succ_eq_sum_mul_last_sub hk1 a (fun i ↦ (x s₀ i : ℤ))
        rw [(hx_mem s₀).2, ← Nat.cast_sum, hs₀] at hlin
        have hdiff := Int.sum_mul_sub_le_zhouYangBound_add_one_mul_sub_zhouYangPivot
          hk ha₀ ha ht (hx_bd s₀)
        linarith
      have hn_gt_piv : Int.zhouYangPivot a t + 1 ≤ n := by omega
      let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩
      have hx_pos (s : Fin t) : 1 ≤ x s lastIdx := by
        by_contra hzero
        have hz0 : x s lastIdx = 0 := by omega
        have hsplit := sum_fin_eq_sum_lt_add_last hk1 (fun j ↦ (x s j : ℤ) * a j.succ)
        rw [(hx_mem s).2, hz0, Int.ofNat_zero, zero_mul, add_zero] at hsplit
        have hpiv := Int.sum_mul_succ_lt_le_zhouYangPivot ha₀ ha (hx_bd s)
        linarith
      have hsub_mem := sub_last_mem_frequentNsmul (m := m) hk1 ha₀ ha ht hx_inj
        (fun s ↦ by have := (hx_mem s).1; omega) (fun s ↦ (hx_mem s).2) hx_pos
      rw [ih] at hsub_mem
      simp only [Finset.mem_union] at hsub_mem ⊢
      rcases hsub_mem with (hC_mem | hIcc_mem) | hD_mem
      · have := (Finset.mem_Icc.mp (hC_sub hC_mem)).2; omega
      · have hhi_sub := (Finset.mem_Icc.mp hIcc_mem).2
        refine Or.inl (Or.inr (Finset.mem_Icc.mpr ⟨by omega, ?_⟩))
        rw [Nat.cast_add, Nat.cast_one]; linarith
      · exact Or.inr ((mem_singleton_sub_succ_iff m (a (Fin.last k)) n D).mpr hD_mem)

private lemma decomp_subset_frequentNsmul_succ {k m t : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (ht : 0 < t) {c d : ℤ} {C D : Finset ℤ}
    (hc_le : c ≤ Int.zhouYangPivot a t - a (Fin.last k) + 1)
    (hd_le : Int.zhouYangPivot a t - 1 ≤ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d)
    (hC_base : C ⊆ Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t)
    (hmid_base : Finset.Icc c ((Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d) ⊆
      Finset.frequentNsmul (Finset.univ.image a) (Nat.zhouYangBound a t) t)
    (hm : Nat.zhouYangBound a t ≤ m)
    (ih : Finset.frequentNsmul (Finset.univ.image a) m t =
      C ∪ Finset.Icc c ((m : ℤ) * a (Fin.last k) - d) ∪
        ({(m : ℤ) * a (Fin.last k)} - D)) :
    C ∪ Finset.Icc c (((m + 1 : ℕ) : ℤ) * a (Fin.last k) - d) ∪
      ({((m + 1 : ℕ) : ℤ) * a (Fin.last k)} - D) ⊆
        Finset.frequentNsmul (Finset.univ.image a) (m + 1) t := by
  have h0_mem : (0 : ℤ) ∈ Finset.univ.image a :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ha₀⟩
  have hak_mem : a (Fin.last k) ∈ Finset.univ.image a :=
    Finset.mem_image_of_mem a (Finset.mem_univ (Fin.last k))
  intro b hb
  simp only [Finset.mem_union] at hb
  rcases hb with (hbC | hbIcc) | hbD
  · exact Finset.frequentNsmul_mono_of_zero_mem h0_mem (by omega) ht (hC_base hbC)
  · obtain ⟨hbc, hb_hi⟩ := Finset.mem_Icc.mp hbIcc
    by_cases hb1 : b ≤ (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) - d
    · exact Finset.frequentNsmul_mono_of_zero_mem h0_mem (by omega) ht
        (hmid_base (Finset.mem_Icc.mpr ⟨hbc, hb1⟩))
    · by_cases hb2 : c + a (Fin.last k) ≤ b
      · have hb_sub : b - a (Fin.last k) ∈ Finset.frequentNsmul (Finset.univ.image a) m t := by
          rw [ih]
          refine Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, ?_⟩))
          rw [Nat.cast_add, Nat.cast_one] at hb_hi; linarith
        simpa only [sub_add_cancel] using Finset.frequentNsmul_add_subset
          (Finset.univ.image a) m ht (Finset.add_mem_add hb_sub hak_mem)
      · rw [show b = Int.zhouYangPivot a t by omega]
        exact Finset.frequentNsmul_mono_of_zero_mem h0_mem (Nat.add_le_add_right hm 1) ht
          (Finset.zhouYangPivot_mem_frequentNsmul_succ hk ha₀ ha ht)
  · have hb_sub : b - a (Fin.last k) ∈ Finset.frequentNsmul (Finset.univ.image a) m t := by
      rw [ih]
      exact Finset.mem_union_right _ ((mem_singleton_sub_succ_iff m (a (Fin.last k)) b D).mp hbD)
    simpa only [sub_add_cancel] using Finset.frequentNsmul_add_subset
      (Finset.univ.image a) m ht (Finset.add_mem_add hb_sub hak_mem)

/-! ### Main structure theorem for frequent sumsets -/

namespace Finset

/-- Strengthened finset form of Zhou and Yang's frequent-sumset structure theorem: for `2 ≤ k`,
coprime strictly increasing generators `0 = a 0 < a 1 < ... < a k`, and `0 < t`, there exist
nonnegative integers `c, d` and subsets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that for every
`h ≥ Nat.zhouYangBound a t`, the middle interval `[c, h * a_k - d]` is nonempty and
`(hA)^{(t)} = C ∪ [c, h * a_k - d] ∪ ({h * a_k} - D)`. -/
theorem exists_frequentNsmul_decomp_nonempty_Icc {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ Nat.zhouYangBound a t,
        c ≤ (h : ℤ) * a (Fin.last k) - d ∧
        frequentNsmul (Finset.univ.image a) h t =
          C ∪ Finset.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) := by
  obtain ⟨c, d, C, D, hc_nonneg, hd_nonneg, hc_le, hd_le, hC_sub, hD_sub, hC_base, hmid_base,
    hbase_eq⟩ := exists_base_frequentNsmul_decomp hk ha₀ ha hgcd ht
  have hak2 : 2 ≤ a (Fin.last k) := two_le_apply_of_two_le ha₀ ha (by simp; omega)
  refine ⟨c, d, C, D, hc_nonneg, hd_nonneg, hC_sub, hD_sub, fun h hh ↦ ⟨?_, ?_⟩⟩
  · have hmul : (Nat.zhouYangBound a t : ℤ) * a (Fin.last k) ≤ (h : ℤ) * a (Fin.last k) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hh) (by omega)
    omega
  · induction h, hh using Nat.le_induction with
    | base => exact hbase_eq
    | succ m hm ih =>
      exact Finset.Subset.antisymm
        (frequentNsmul_succ_subset_decomp hk ha₀ ha ht hc_le hd_le hC_sub hD_sub hm ih)
        (decomp_subset_frequentNsmul_succ hk ha₀ ha ht hc_le hd_le hC_base hmid_base hm ih)

/-- Finset form of Zhou and Yang's frequent-sumset structure theorem: for `2 ≤ k`, coprime
strictly increasing generators `0 = a 0 < a 1 < ... < a k`, and `0 < t`, there exist nonnegative
integers `c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that
`(hA)^{(t)} = C ∪ [c, h * a_k - d] ∪ ({h * a_k} - D)` for all `h ≥ Nat.zhouYangBound a t`. -/
theorem exists_frequentNsmul_decomp {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ Nat.zhouYangBound a t,
        frequentNsmul (Finset.univ.image a) h t =
          C ∪ Finset.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) := by
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
    exists_frequentNsmul_decomp_nonempty_Icc hk ha₀ ha hgcd ht
  exact ⟨c, d, C, D, hc, hd, hC, hD, fun h hh ↦ (hdecomp h hh).2⟩

end Finset

private lemma lift_finset_decomp_to_set {B : ℕ} {M : ℤ} {F : ℕ → Finset ℤ} {G : ℕ → Set ℤ}
    (hFG : ∀ h, (F h : Set ℤ) = G h)
    (hfin : ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ B, F h = C ∪ Finset.Icc c ((h : ℤ) * M - d) ∪ ({(h : ℤ) * M} - D)) :
    ∃ (c d : ℤ) (C D : Set ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
      C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
      ∀ h ≥ B, G h = C ∪ Set.Icc c ((h : ℤ) * M - d) ∪ ({(h : ℤ) * M} - D) := by
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ := hfin
  refine ⟨c, d, (C : Set ℤ), (D : Set ℤ), hc, hd, C.finite_toSet, D.finite_toSet,
    by simpa only [Finset.coe_Icc] using Finset.coe_subset.mpr hC,
    by simpa only [Finset.coe_Icc] using Finset.coe_subset.mpr hD, fun h hh ↦ ?_⟩
  have hcoe := congrArg (fun S : Finset ℤ ↦ (S : Set ℤ)) (hdecomp h hh)
  simpa only [hFG h, Finset.coe_union, Finset.coe_Icc, Finset.coe_sub,
    Finset.coe_singleton] using hcoe

namespace Set

/-- Set-level form of Zhou and Yang's frequent-sumset structure theorem: for `2 ≤ k`, coprime
strictly increasing generators `0 = a 0 < a 1 < ... < a k`, and `0 < t`, there exist nonnegative
integers `c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that
`Set.frequentNsmul (Set.range a) h t = C ∪ [c, h * a_k - d] ∪ ({h * a_k} - D)` for all
`h ≥ Nat.zhouYangBound a t`. -/
theorem exists_frequentNsmul_decomp {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Set ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
      C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
      ∀ h ≥ Nat.zhouYangBound a t,
        frequentNsmul (Set.range a) h t =
          C ∪ Set.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) :=
  lift_finset_decomp_to_set
    (fun h ↦ by simp [Finset.coe_frequentNsmul ht])
    (Finset.exists_frequentNsmul_decomp hk ha₀ ha hgcd ht)

end Set

/-! ### Classical background corollaries and intended-domain witness -/

private lemma card_filter_two_le {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun i : Fin (k + 1) ↦ 2 ≤ i.1).card = k - 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1)))) (p := fun i : Fin (k + 1) ↦ i.1 < 2)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hsplit
  rw [Fin.card_filter_val_lt, min_eq_right (by omega)] at hsplit
  omega

private lemma zhouYangBound_le_nathanson {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (t : ℕ) :
    Nat.zhouYangBound a t ≤
      (k - 1) * (t * (a (Fin.last k)).natAbs - 1) * (a (Fin.last k)).natAbs + 1 := by
  rw [Nat.zhouYangBound_def]
  have hsum :
      ∑ i : Fin (k + 1) with 2 ≤ i.1, (t * (a i).natAbs - 1) ≤
        (k - 1) * (t * (a (Fin.last k)).natAbs - 1) := by
    calc ∑ i : Fin (k + 1) with 2 ≤ i.1, (t * (a i).natAbs - 1)
        ≤ ∑ _i : Fin (k + 1) with 2 ≤ _i.1, (t * (a (Fin.last k)).natAbs - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hnonneg : 0 ≤ a i := apply_nonneg ha₀ ha i
          have hle : a i ≤ a (Fin.last k) := ha.monotone (Fin.le_last i)
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left t (by omega)) 1
      _ = (k - 1) * (t * (a (Fin.last k)).natAbs - 1) := by
          rw [Finset.sum_const, card_filter_two_le hk, smul_eq_mul]
  have hak_pos : 1 ≤ (a (Fin.last k)).natAbs := by
    have := two_le_apply_of_two_le ha₀ ha (i := Fin.last k) (by simp; omega)
    omega
  have hmul := Nat.le_mul_of_pos_right ((k - 1) * (t * (a (Fin.last k)).natAbs - 1)) hak_pos
  omega

namespace Finset

/-- Finset form of Nathanson's frequent-sumset structure theorem with quadratic threshold
`h ≥ (k - 1) * (t * |a_k| - 1) * |a_k| + 1`. -/
theorem exists_frequentNsmul_decomp_nathanson {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ (k - 1) * (t * (a (Fin.last k)).natAbs - 1) * (a (Fin.last k)).natAbs + 1,
        frequentNsmul (Finset.univ.image a) h t =
          C ∪ Finset.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) := by
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
    exists_frequentNsmul_decomp hk ha₀ ha hgcd ht
  exact ⟨c, d, C, D, hc, hd, hC, hD,
    fun h hh ↦ hdecomp h ((zhouYangBound_le_nathanson hk ha₀ ha t).trans hh)⟩

/-- Wu--Chen--Chen structure theorem for ordinary `h`-fold sumsets `h • A` with linear threshold
`h ≥ (∑_{i=2}^k |a_i|) - k` for `2 ≤ k`. -/
theorem exists_nsmul_decomp_wuChenChen {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ (∑ i : Fin (k + 1) with 2 ≤ i.1, (a i).natAbs) - k,
        h • Finset.univ.image a =
          C ∪ Finset.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) := by
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
    exists_frequentNsmul_decomp hk ha₀ ha hgcd Nat.one_pos
  have hbound :
      Nat.zhouYangBound a 1 = (∑ i : Fin (k + 1) with 2 ≤ i.1, (a i).natAbs) - k := by
    rw [Nat.zhouYangBound_def]
    let S := Finset.univ.filter fun i : Fin (k + 1) ↦ 2 ≤ i.1
    have h1_le : ∀ i ∈ S, 1 ≤ (a i).natAbs := fun i hi ↦ by
      have := two_le_apply_of_two_le ha₀ ha (Finset.mem_filter.mp hi).2; omega
    have hsum :
        ∑ i ∈ S, (1 * (a i).natAbs - 1) = (∑ i ∈ S, (a i).natAbs) - (k - 1) := by
      simp_rw [one_mul]
      rw [Finset.sum_tsub_distrib S h1_le, Finset.sum_const, smul_eq_mul, mul_one,
        card_filter_two_le hk]
    change (∑ i ∈ S, (1 * (a i).natAbs - 1)) - 1 = (∑ i ∈ S, (a i).natAbs) - k
    rw [hsum, Nat.sub_sub, show k - 1 + 1 = k by omega]
  refine ⟨c, d, C, D, hc, hd, hC, hD, fun h hh ↦ ?_⟩
  rw [← Finset.frequentNsmul_one]
  exact hdecomp h (hbound.symm ▸ hh)

/-- Finset form of Nathanson's classical sumset structure theorem for arbitrary `k : ℕ`: for any
coprime strictly increasing integer sequence `0 = a 0 < a 1 < ... < a k`, there exist nonnegative
integers `c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that
`h • A = C ∪ [c, h * a_k - d] ∪ ({h * a_k} - D)` for all
`h ≥ (k - 1) * (|a_k| - 1) * |a_k| + 1`. -/
theorem exists_nsmul_decomp_nathanson {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) :
    ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ (k - 1) * ((a (Fin.last k)).natAbs - 1) * (a (Fin.last k)).natAbs + 1,
        h • Finset.univ.image a =
          C ∪ Finset.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) := by
  rcases k with _ | _ | k'
  · have himg : Finset.univ.image a = {0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (Fin.eq_zero i).symm ▸ ha₀, fun hx ↦ ⟨0, hx ▸ ha₀⟩⟩
    rw [himg, Finset.gcd_singleton] at hgcd
    simp only [id_eq, normalize_zero] at hgcd
    exact absurd hgcd zero_ne_one
  · obtain ⟨x, hx⟩ := Int.exists_sum_mul_eq_of_gcd_image_eq_one
      (Int.gcd_image_succ_eq_one ha₀ ha hgcd) 1
    rw [Fin.sum_univ_one] at hx
    have hs0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [hs0] at hx
    have ha1_pos : 0 < a 1 := apply_succ_pos ha₀ ha 0
    have ha1_eq : a 1 = 1 := by
      have hx_pos : 0 < x 0 := by nlinarith
      nlinarith
    have himg : Finset.univ.image a = {0, 1} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        rcases i with ⟨_ | _ | n, hn⟩
        · exact Or.inl ha₀
        · exact Or.inr ha1_eq
        · omega
      · rintro (rfl | rfl)
        · exact ⟨0, ha₀⟩
        · exact ⟨1, ha1_eq⟩
    have hnsmul : ∀ h : ℕ, 1 ≤ h → h • ({0, 1} : Finset ℤ) = Finset.Icc 0 (h : ℤ) := by
      intro h hh
      induction h, hh using Nat.le_induction with
      | base =>
        rw [one_nsmul]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_one, Finset.mem_Icc]
        omega
      | succ m _ ih =>
        rw [succ_nsmul, ih]
        ext z
        simp only [Finset.mem_add, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
          Nat.cast_add, Nat.cast_one]
        refine ⟨?_, fun ⟨hz0, hzm1⟩ ↦ ?_⟩
        · rintro ⟨u, ⟨hu0, hum⟩, v, rfl | rfl, rfl⟩ <;> omega
        · by_cases hzm : z ≤ (m : ℤ)
          · exact ⟨z, ⟨hz0, hzm⟩, 0, Or.inl rfl, add_zero z⟩
          · exact ⟨(m : ℤ), ⟨Int.natCast_nonneg m, le_rfl⟩, 1, Or.inr rfl, by omega⟩
    refine ⟨0, 0, ∅, ∅, le_rfl, le_rfl, Finset.empty_subset _, Finset.empty_subset _,
      fun h hh ↦ ?_⟩
    have halast : a (Fin.last 1) = 1 := ha1_eq
    rw [himg, halast, mul_one, sub_zero, Finset.empty_union, Finset.sub_empty, Finset.union_empty]
    exact hnsmul h (by omega)
  · obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
      exists_frequentNsmul_decomp_nathanson (by omega : 2 ≤ k' + 2) ha₀ ha hgcd Nat.one_pos
    refine ⟨c, d, C, D, hc, hd, hC, hD, fun h hh ↦ ?_⟩
    rw [← Finset.frequentNsmul_one]
    exact hdecomp h (by simpa only [one_mul] using hh)

end Finset

namespace Set

/-- Set-level form of Nathanson's frequent-sumset structure theorem with quadratic threshold
`h ≥ (k - 1) * (t * |a_k| - 1) * |a_k| + 1`. -/
theorem exists_frequentNsmul_decomp_nathanson {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) {t : ℕ}
    (ht : 0 < t) :
    ∃ (c d : ℤ) (C D : Set ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
      C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
      ∀ h ≥ (k - 1) * (t * (a (Fin.last k)).natAbs - 1) * (a (Fin.last k)).natAbs + 1,
        frequentNsmul (Set.range a) h t =
          C ∪ Set.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) :=
  lift_finset_decomp_to_set
    (fun h ↦ by simp [Finset.coe_frequentNsmul ht])
    (Finset.exists_frequentNsmul_decomp_nathanson hk ha₀ ha hgcd ht)

/-- Set-level form of Nathanson's classical sumset structure theorem for arbitrary `k : ℕ`: for
any coprime strictly increasing integer sequence `0 = a 0 < a 1 < ... < a k`, there exist
nonnegative integers `c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that
`h • Set.range a = C ∪ [c, h * a_k - d] ∪ ({h * a_k} - D)` for all
`h ≥ (k - 1) * (|a_k| - 1) * |a_k| + 1`. -/
theorem exists_nsmul_decomp_nathanson {k : ℕ} {a : Fin (k + 1) → ℤ}
    (ha₀ : a 0 = 0) (ha : StrictMono a) (hgcd : (Finset.univ.image a).gcd id = 1) :
    ∃ (c d : ℤ) (C D : Set ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
      C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
      ∀ h ≥ (k - 1) * ((a (Fin.last k)).natAbs - 1) * (a (Fin.last k)).natAbs + 1,
        h • Set.range a =
          C ∪ Set.Icc c ((h : ℤ) * a (Fin.last k) - d) ∪
            ({(h : ℤ) * a (Fin.last k)} - D) :=
  lift_finset_decomp_to_set
    (fun h ↦ by simp [Finset.coe_nsmul])
    (Finset.exists_nsmul_decomp_nathanson ha₀ ha hgcd)

end Set

namespace Finset

/-- Intended-domain witness on the non-arithmetic-progression generator tuple `![0, 2, 5, 7]` at
multiplicity threshold `t = 2`: all hypotheses hold simultaneously, `Nat.zhouYangBound` equals
`21`, and the frequent-sumset decomposition with nonempty middle interval holds for all `h ≥ 21`. -/
private theorem zhouYang_witness_0_2_5_7 :
    (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) 0 = 0 ∧
      StrictMono (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) ∧
      (Finset.univ.image (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ)).gcd id = 1 ∧
      Nat.zhouYangBound (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) 2 = 21 ∧
      ∃ (c d : ℤ) (C D : Finset ℤ),
        0 ≤ c ∧ 0 ≤ d ∧
        C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
        ∀ h ≥ (21 : ℕ),
          c ≤ (h : ℤ) * 7 - d ∧
          frequentNsmul (Finset.univ.image (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ)) h 2 =
            C ∪ Finset.Icc c ((h : ℤ) * 7 - d) ∪ ({(h : ℤ) * 7} - D) := by
  have ha₀ : (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) 0 = 0 := rfl
  have ha : StrictMono (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) := by decide
  have hgcd : (Finset.univ.image (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ)).gcd id = 1 := by decide
  have hbound : Nat.zhouYangBound (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) 2 = 21 := by
    rw [Nat.zhouYangBound_def]
    decide
  obtain ⟨c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
    exists_frequentNsmul_decomp_nonempty_Icc (k := 3) (by decide) ha₀ ha hgcd
      (t := 2) (by decide)
  rw [hbound] at hdecomp
  exact ⟨ha₀, ha, hgcd, hbound, c, d, C, D, hc, hd, hC, hD, hdecomp⟩

end Finset

end Papers.arxiv_2012_12017
