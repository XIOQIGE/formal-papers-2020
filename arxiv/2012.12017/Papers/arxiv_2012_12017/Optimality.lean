/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2012_12017.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2012_12017.Diophantine

/-!
# Optimality of the Zhou--Yang Threshold for Frequent Sumsets (arXiv:2012.12017)

This module formalizes the extremal triple construction $A = \{0, n, n + 1\}$ ($n \ge 3$) and the
optimality proof showing that the threshold $h_t = \sum_{i=2}^k (t a_i - 1) - 1$ for the structure
of $(hA)^{(t)}$ cannot be lowered to $h_t - 1$ (`main.tex`,
Remark 1.1).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2012_12017`.

* **Extremal consecutive triple (`Int`)**:
  `Int.consecutiveTriple`, `Int.consecutiveTriple_def`, `Int.consecutiveTriple_zero`,
  `Int.consecutiveTriple_one`, `Int.consecutiveTriple_two`, `Int.consecutiveTriple_last`,
  `Int.image_consecutiveTriple`, `Int.range_consecutiveTriple`,
  `Int.strictMono_consecutiveTriple`, `Int.gcd_image_consecutiveTriple`,
  `Int.zhouYangBound_consecutiveTriple`, `Int.zhouYangPivot_consecutiveTriple`.
* **Endpoint determination and pre-threshold upper bound (`Int`, `Finset`, `Set`)**:
  `Int.eq_left_endpoint_of_consecutiveTriple_decomp`,
  `Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc`,
  `Set.frequentNsmul_consecutiveTriple_pred_subset_Icc`.
* **Empty-interval convention witness and sharp optimality (`Int`, `Finset`, `Set`)**:
  `Int.exists_consecutiveTriple_three_one_decomp_pred`,
  `Set.exists_consecutiveTriple_three_one_decomp_pred`,
  `Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound`,
  `Set.not_exists_frequentNsmul_decomp_pred_zhouYangBound`.

## Source correspondence

* `main.tex`:
  - Section 1 & Section 3 (Remark 1.1, lines 129–130 and 408–455):
    - Extremal triple $A = \{0, n, n + 1\}$ and $h_t = t(n + 1) - 2$ (lines 409–411):
      `Int.consecutiveTriple`, `Int.strictMono_consecutiveTriple`,
      `Int.gcd_image_consecutiveTriple`, `Int.zhouYangBound_consecutiveTriple`,
      `Int.zhouYangPivot_consecutiveTriple`.
    - Exact determination $c_t = t n (n + 1) - 2 n$ (lines 413–421):
      `Int.eq_left_endpoint_of_consecutiveTriple_decomp`.
    - Pre-threshold inclusion $((h_t - 1)A)^{(t)} \subseteq [0, t n (n + 1) - 2(n + 1)]$
      (lines 423–453): `Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc`,
      `Set.frequentNsmul_consecutiveTriple_pred_subset_Icc`.
    - Optimality at $h = h_t - 1$ (line 454):
      `Int.exists_consecutiveTriple_three_one_decomp_pred`,
      `Set.exists_consecutiveTriple_three_one_decomp_pred`,
      `Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound`,
      `Set.not_exists_frequentNsmul_decomp_pred_zhouYangBound`.

## Formalization notes

In `main.tex`, Proof of Remark 1.1 (line 454), concluding that Eq. (1.1) fails at $h = h_t - 1$
from $c_t = t n (n + 1) - 2 n$ and $((h_t - 1)A)^{(t)} \subseteq [0, c_t - 2]$ relies on the
implicit convention that the central interval $[c_t, h a_k - d_t]$ is nonempty
($c_t \le h a_k - d_t$, guaranteed for all $h \ge h_t$ by Theorem 1.1). Under the empty-interval
convention $[u, v] = \emptyset$ for $u > v$, `Int.exists_consecutiveTriple_three_one_decomp_pred`
and `Set.exists_consecutiveTriple_three_one_decomp_pred` exhibit $n = 3, t = 1$ satisfying
Eq. (1.1) for all $h \ge h_1 - 1$, whereas requiring $c_t \le h a_k - d_t$ yields sharp optimality
for all $n \ge 3$ and $t \ge 1$ in `Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound`
and `Set.not_exists_frequentNsmul_decomp_pred_zhouYangBound`. See `README.md` for full details.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2012_12017

/-! ### Extremal triple family `A = {0, n, n + 1}` -/

namespace Int

/-- The extremal integer triple `0, n, n + 1` indexed by `Fin 3`. -/
@[expose]
def consecutiveTriple (n : ℕ) : Fin 3 → ℤ :=
  ![0, (n : ℤ), (n : ℤ) + 1]

theorem consecutiveTriple_def (n : ℕ) :
    consecutiveTriple n = ![0, (n : ℤ), (n : ℤ) + 1] :=
  rfl

@[simp, grind =]
theorem consecutiveTriple_zero (n : ℕ) : consecutiveTriple n 0 = 0 :=
  rfl

@[simp, grind =]
theorem consecutiveTriple_one (n : ℕ) : consecutiveTriple n 1 = (n : ℤ) :=
  rfl

@[simp, grind =]
theorem consecutiveTriple_two (n : ℕ) : consecutiveTriple n 2 = (n : ℤ) + 1 :=
  rfl

@[simp, grind =]
theorem consecutiveTriple_last (n : ℕ) : consecutiveTriple n (Fin.last 2) = (n : ℤ) + 1 :=
  rfl

/-- The finset image of `Int.consecutiveTriple n` over `Fin 3` is `{0, (n : ℤ), (n : ℤ) + 1}`. -/
theorem image_consecutiveTriple (n : ℕ) :
    Finset.univ.image (consecutiveTriple n) = {0, (n : ℤ), (n : ℤ) + 1} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero,
    or_false, consecutiveTriple_zero, Fin.succ_zero_eq_one, consecutiveTriple_one,
    Fin.succ_one_eq_two, consecutiveTriple_two, Finset.mem_insert, Finset.mem_singleton, eq_comm]

/-- The set range of `Int.consecutiveTriple n` over `Fin 3` is `{0, (n : ℤ), (n : ℤ) + 1}`. -/
theorem range_consecutiveTriple (n : ℕ) :
    Set.range (consecutiveTriple n) = {0, (n : ℤ), (n : ℤ) + 1} := by
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, image_consecutiveTriple]
  simp

/-- When `1 ≤ n`, `Int.consecutiveTriple n` is strictly increasing (`0 < n < n + 1`). -/
theorem strictMono_consecutiveTriple {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (consecutiveTriple n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change consecutiveTriple n 0 < consecutiveTriple n 1
    rw [consecutiveTriple_zero, consecutiveTriple_one]
    omega
  · change consecutiveTriple n 1 < consecutiveTriple n 2
    rw [consecutiveTriple_one, consecutiveTriple_two]
    omega

/-- The gcd of `{0, n, n + 1}` in `ℤ` equals `1` for every natural number `n`. -/
theorem gcd_image_consecutiveTriple (n : ℕ) :
    (Finset.univ.image (consecutiveTriple n)).gcd id = 1 := by
  let A : Finset ℤ := Finset.univ.image (consecutiveTriple n)
  have hn_mem : (n : ℤ) ∈ A :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, consecutiveTriple_one n⟩
  have hn1_mem : (n : ℤ) + 1 ∈ A :=
    Finset.mem_image.mpr ⟨2, Finset.mem_univ _, consecutiveTriple_two n⟩
  have hdvd_n : A.gcd id ∣ (n : ℤ) := Finset.gcd_dvd hn_mem
  have hdvd_n1 : A.gcd id ∣ (n : ℤ) + 1 := Finset.gcd_dvd hn1_mem
  have hdvd_one : A.gcd id ∣ 1 := by
    have hsub := dvd_sub hdvd_n1 hdvd_n
    rwa [add_sub_cancel_left] at hsub
  exact Finset.normalize_gcd.symm.trans (normalize_eq_one.mpr (isUnit_of_dvd_one hdvd_one))

private lemma gcd_natCast_add_one (n : ℕ) : Int.gcd (n : ℤ) ((n : ℤ) + 1) = 1 := by
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := (Nat.cast_add_one n).symm
  rw [hcast, Int.gcd_natCast_natCast]
  exact hcop.gcd_eq_one

/-- For `1 ≤ n` and `0 < t`, the Zhou--Yang threshold of `Int.consecutiveTriple n` equals
`t * (n + 1) - 2`. -/
theorem zhouYangBound_consecutiveTriple {n t : ℕ} (hn : 1 ≤ n) (ht : 0 < t) :
    Nat.zhouYangBound (consecutiveTriple n) t = t * (n + 1) - 2 := by
  have hcast :=
    Nat.cast_zhouYangBound (by decide : 2 ≤ 2) (consecutiveTriple_zero n)
      (strictMono_consecutiveTriple hn) ht
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ i.1) = {2} := by
    ext i
    fin_cases i <;> decide
  rw [hfilt, Finset.sum_singleton, consecutiveTriple_two] at hcast
  have hge : 2 ≤ t * (n + 1) := by nlinarith
  apply Int.ofNat_inj.mp
  rw [hcast, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- For `Int.consecutiveTriple n`, the Zhou--Yang pivot evaluates to `n * (t * (n + 1) - 1)`. -/
theorem zhouYangPivot_consecutiveTriple (n t : ℕ) :
    zhouYangPivot (consecutiveTriple n) t = (n : ℤ) * ((t : ℤ) * ((n : ℤ) + 1) - 1) := by
  rw [zhouYangPivot_def]
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ 1 ≤ i.1) = {1} := by
    ext i
    fin_cases i <;> decide
  rw [hfilt, Finset.sum_singleton]
  change consecutiveTriple n 1 * ((t : ℤ) * consecutiveTriple n 2 - 1) = _
  rw [consecutiveTriple_one, consecutiveTriple_two]

/-! ### Exact determination of `c_t` and pre-threshold upper bound -/

/-- If `{0, n, n + 1}` (`3 ≤ n`, `0 < t`) admits an asymptotic frequent-sumset decomposition
`(h • A)^{(t)} = C ∪ [c, h * (n + 1) - d] ∪ ({h * (n + 1)} - D)` with `C ⊆ [0, c - 2]` and
`D ⊆ [0, d - 2]` for all `h ≥ Nat.zhouYangBound (Int.consecutiveTriple n) t`, then the left
endpoint of the central interval is uniquely determined as `c = t * n * (n + 1) - 2 * n`. -/
theorem eq_left_endpoint_of_consecutiveTriple_decomp {n t : ℕ} (hn : 3 ≤ n) (ht : 0 < t)
    {c d : ℤ} {C D : Finset ℤ} (hC : C ⊆ Finset.Icc 0 (c - 2)) (hD : D ⊆ Finset.Icc 0 (d - 2))
    (hdecomp : ∀ h ≥ Nat.zhouYangBound (consecutiveTriple n) t,
      Finset.frequentNsmul (Finset.univ.image (consecutiveTriple n)) h t =
        C ∪ Finset.Icc c ((h : ℤ) * ((n : ℤ) + 1) - d) ∪
          ({(h : ℤ) * ((n : ℤ) + 1)} - D)) :
    c = (t : ℤ) * n * ((n : ℤ) + 1) - 2 * n := by
  let L : ℤ := (t : ℤ) * n * ((n : ℤ) + 1) - (n : ℤ) - ((n : ℤ) + 1)
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  have hn1_pos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hcop : Int.gcd (n : ℤ) ((n : ℤ) + 1) = 1 := gcd_natCast_add_one n
  have hsm : StrictMono (consecutiveTriple n) := strictMono_consecutiveTriple (by omega)
  have hL_lt_c : L < c := by
    by_contra hnot
    have hc_le : c ≤ L := le_of_not_gt hnot
    let h : ℕ := max (Nat.zhouYangBound (consecutiveTriple n) t) (L + d).natAbs
    have hh_ge : Nat.zhouYangBound (consecutiveTriple n) t ≤ h := le_max_left _ _
    have hLd_le : L + d ≤ (h : ℤ) * ((n : ℤ) + 1) := by
      have habs : ((L + d).natAbs : ℤ) ≤ (h : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
      have hle_abs : L + d ≤ ((L + d).natAbs : ℤ) := Int.le_natAbs
      have hh_nonneg : (0 : ℤ) ≤ (h : ℤ) := Int.natCast_nonneg h
      nlinarith
    have hL_mem_Icc : L ∈ Finset.Icc c ((h : ℤ) * ((n : ℤ) + 1) - d) :=
      Finset.mem_Icc.mpr ⟨hc_le, by linarith⟩
    have hL_mem : L ∈ Finset.frequentNsmul (Finset.univ.image (consecutiveTriple n)) h t := by
      rw [hdecomp h hh_ge]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hL_mem_Icc)
    obtain ⟨x, hx_inj, hx_eq⟩ :=
      (Finset.mem_frequentNsmul_image_iff_exists_injective (consecutiveTriple_zero n) hsm h ht).mp
        hL_mem
    refine not_exists_injective_nonneg_linear_sols_threshold hn_pos hn1_pos hcop ht
      ⟨fun s ↦ (x s 0, x s 1), ?_, fun s ↦ ?_⟩
    · intro s₁ s₂ hs
      apply hx_inj
      ext i
      fin_cases i
      · exact congrArg Prod.fst hs
      · exact congrArg Prod.snd hs
    · have hs := (hx_eq s).2
      rw [Fin.sum_univ_two] at hs
      change (x s 0 : ℤ) * consecutiveTriple n 1 + (x s 1 : ℤ) * consecutiveTriple n 2 = L at hs
      rw [consecutiveTriple_one, consecutiveTriple_two] at hs
      linarith
  have hc_sub_le_L : c - 1 ≤ L := by
    by_contra hnot
    have hL_lt : L < c - 1 := lt_of_not_ge hnot
    obtain ⟨uv, huv_inj, huv_eq⟩ :=
      exists_injective_nonneg_linear_sols hn_pos hn1_pos hcop hL_lt
    let H₀ : ℕ := Finset.univ.sup fun s : Fin t ↦ (uv s).1 + (uv s).2
    let h : ℕ := max (max (Nat.zhouYangBound (consecutiveTriple n) t) H₀) ((c + d).natAbs + 1)
    have hh_ge : Nat.zhouYangBound (consecutiveTriple n) t ≤ h :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hH₀_le : H₀ ≤ h := (le_max_right _ _).trans (le_max_left _ _)
    have hcd_lt : c + d < (h : ℤ) * ((n : ℤ) + 1) := by
      have habs : ((c + d).natAbs : ℤ) + 1 ≤ (h : ℤ) := by
        exact_mod_cast le_max_right (max (Nat.zhouYangBound (consecutiveTriple n) t) H₀)
          ((c + d).natAbs + 1)
      have hle_abs : c + d ≤ ((c + d).natAbs : ℤ) := Int.le_natAbs
      nlinarith
    have hc1_mem : c - 1 ∈ Finset.frequentNsmul (Finset.univ.image (consecutiveTriple n)) h t := by
      rw [Finset.mem_frequentNsmul_image_iff_exists_injective (consecutiveTriple_zero n) hsm h ht]
      refine ⟨fun s ↦ ![(uv s).1, (uv s).2], ?_, fun s ↦ ⟨?_, ?_⟩⟩
      · intro s₁ s₂ hs
        apply huv_inj
        exact Prod.ext (congr_fun hs 0) (congr_fun hs 1)
      · rw [Fin.sum_univ_two]
        change (uv s).1 + (uv s).2 ≤ h
        exact (Finset.le_sup (f := fun s : Fin t ↦ (uv s).1 + (uv s).2)
          (Finset.mem_univ s)).trans hH₀_le
      · rw [Fin.sum_univ_two]
        change ((uv s).1 : ℤ) * consecutiveTriple n 1 +
          ((uv s).2 : ℤ) * consecutiveTriple n 2 = c - 1
        rw [consecutiveTriple_one, consecutiveTriple_two]
        linarith [huv_eq s]
    rw [hdecomp h hh_ge] at hc1_mem
    rcases Finset.mem_union.mp hc1_mem with hleft | hright
    · rcases Finset.mem_union.mp hleft with hmemC | hmemIcc
      · have hIcc := Finset.mem_Icc.mp (hC hmemC)
        linarith
      · have hIcc := Finset.mem_Icc.mp hmemIcc
        linarith
    · obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_sub.mp hright
      rw [Finset.mem_singleton] at hy
      have hzIcc := Finset.mem_Icc.mp (hD hz)
      linarith
  dsimp only [L] at hL_lt_c hc_sub_le_L
  linarith

end Int

namespace Finset

/-- For `3 ≤ n` and `0 < t`, every integer with at least `t` representations of length
`Nat.zhouYangBound (Int.consecutiveTriple n) t - 1` in `{0, n, n + 1}` belongs to
`[0, t * n * (n + 1) - 2 * (n + 1)]`. -/
theorem frequentNsmul_consecutiveTriple_pred_subset_Icc {n t : ℕ} (hn : 3 ≤ n) (ht : 0 < t) :
    frequentNsmul (Finset.univ.image (Int.consecutiveTriple n))
        (Nat.zhouYangBound (Int.consecutiveTriple n) t - 1) t ⊆
      Finset.Icc 0 ((t : ℤ) * n * ((n : ℤ) + 1) - 2 * ((n : ℤ) + 1)) := by
  intro p hp
  have hsm : StrictMono (Int.consecutiveTriple n) := Int.strictMono_consecutiveTriple (by omega)
  obtain ⟨x, hx_inj, hx_bd⟩ :=
    (Finset.mem_frequentNsmul_image_iff_exists_injective (Int.consecutiveTriple_zero n) hsm _ ht).mp
      hp
  have hzb : Nat.zhouYangBound (Int.consecutiveTriple n) t - 1 = t * (n + 1) - 3 := by
    rw [Int.zhouYangBound_consecutiveTriple (by omega) ht]
    omega
  let uv : Fin t → ℕ × ℕ := fun s ↦ (x s 0, x s 1)
  have huv_inj : Function.Injective uv := by
    intro s₁ s₂ hs
    apply hx_inj
    ext i
    fin_cases i
    · exact congrArg Prod.fst hs
    · exact congrArg Prod.snd hs
  have huv_spec : ∀ s : Fin t,
      (uv s).1 + (uv s).2 ≤ t * (n + 1) - 3 ∧
        ((uv s).1 : ℤ) * n + ((uv s).2 : ℤ) * (n + 1) = p := by
    intro s
    obtain ⟨hsum, hlin⟩ := hx_bd s
    rw [Fin.sum_univ_two, hzb] at hsum
    rw [Fin.sum_univ_two] at hlin
    change (x s 0 : ℤ) * Int.consecutiveTriple n 1 +
      (x s 1 : ℤ) * Int.consecutiveTriple n 2 = p at hlin
    rw [Int.consecutiveTriple_one, Int.consecutiveTriple_two] at hlin
    exact ⟨hsum, by linarith⟩
  obtain ⟨hp_nonneg, hp_le⟩ :=
    (Int.le_mul_succ_of_injective_consecutive_sols ht huv_inj huv_spec).2
  have htn : 3 ≤ t * n := by nlinarith
  have hsub : (t * (n + 1) - 3) - (t - 1) = t * n - 2 := by
    have hmul : t * (n + 1) = t * n + t := by ring
    omega
  rw [hsub] at hp_le
  have hcast : ((t * n - 2 : ℕ) : ℤ) = (t : ℤ) * n - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    rfl
  rw [hcast] at hp_le
  exact Finset.mem_Icc.mpr ⟨hp_nonneg, by linarith⟩

end Finset

namespace Set

/-- Set-level form of `Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc`: for `3 ≤ n` and
`0 < t`, `((h_t - 1) • {0, n, n + 1})^{(t)} ⊆ [0, t * n * (n + 1) - 2 * (n + 1)]`. -/
theorem frequentNsmul_consecutiveTriple_pred_subset_Icc {n t : ℕ} (hn : 3 ≤ n) (ht : 0 < t) :
    frequentNsmul (Set.range (Int.consecutiveTriple n))
        (Nat.zhouYangBound (Int.consecutiveTriple n) t - 1) t ⊆
      Set.Icc 0 ((t : ℤ) * n * ((n : ℤ) + 1) - 2 * ((n : ℤ) + 1)) := by
  have himg : (Finset.univ.image (Int.consecutiveTriple n) : Set ℤ) =
      Set.range (Int.consecutiveTriple n) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [← himg, ← Finset.coe_frequentNsmul ht, ← Finset.coe_Icc]
  exact Finset.coe_subset.mpr (Finset.frequentNsmul_consecutiveTriple_pred_subset_Icc hn ht)

end Set

/-! ### Empty-interval witness and sharp optimality -/

namespace Int

private lemma nsmul_zero_three_four {h : ℕ} (hh : 1 ≤ h) :
    h • ({0, 3, 4} : Finset ℤ) = {0, 3, 4} ∪ Finset.Icc 6 ((h : ℤ) * 4) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · decide
  · clear hh
    induction h, hh2 using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [succ_nsmul, ih]
      ext m
      constructor
      · intro hm
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hm
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc] at hx hy ⊢
        omega
      · intro hm
        rw [Finset.mem_add]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc] at hm
        by_cases hm_old : m = 0 ∨ m = 3 ∨ m = 4 ∨ (6 ≤ m ∧ m ≤ (k : ℤ) * 4)
        · refine ⟨m, ?_, 0, by simp, add_zero m⟩
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
          omega
        · by_cases hm1 : m = (k : ℤ) * 4 + 1
          · refine ⟨(k : ℤ) * 4 - 2, ?_, 3, by simp, by omega⟩
            apply Finset.mem_union_right
            rw [Finset.mem_Icc]
            omega
          · refine ⟨m - 4, ?_, 4, by simp, by omega⟩
            apply Finset.mem_union_right
            rw [Finset.mem_Icc]
            push_cast at hm
            omega

/-- Counterexample when nonemptiness of the central interval `[c, h * a_2 - d]` is omitted: for
`n = 3` and `t = 1` (`A = {0, 3, 4}`, `h_1 = 2`), `Int.consecutiveTriple 3` satisfies `3 ≤ 3`,
`0 < 1`, `a_0 = 0`, strict monotonicity, and unit gcd, yet choosing `c = 6`, `d = 0`,
`C = {0, 3, 4} ⊆ [0, 4]`, and `D = ∅ ⊆ [0, -2]` satisfies
`(h • A)^{(1)} = C ∪ [c, h * a_2 - d] ∪ ({h * a_2} - D)` for all `h ≥ h_1 - 1 = 1` because
`[6, 4]` collapses to `∅` at `h = 1`. -/
theorem exists_consecutiveTriple_three_one_decomp_pred :
    3 ≤ (3 : ℕ) ∧ 0 < (1 : ℕ) ∧
      consecutiveTriple 3 0 = 0 ∧
      StrictMono (consecutiveTriple 3) ∧
      (Finset.univ.image (consecutiveTriple 3)).gcd id = 1 ∧
      ∃ (c d : ℤ) (C D : Finset ℤ),
        0 ≤ c ∧ 0 ≤ d ∧
        C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
        ∀ h ≥ Nat.zhouYangBound (consecutiveTriple 3) 1 - 1,
          Finset.frequentNsmul (Finset.univ.image (consecutiveTriple 3)) h 1 =
            C ∪ Finset.Icc c ((h : ℤ) * consecutiveTriple 3 (Fin.last 2) - d) ∪
              ({(h : ℤ) * consecutiveTriple 3 (Fin.last 2)} - D) := by
  refine ⟨le_rfl, Nat.one_pos, consecutiveTriple_zero 3,
    strictMono_consecutiveTriple (by decide), gcd_image_consecutiveTriple 3,
    6, 0, {0, 3, 4}, ∅, by omega, by omega, by decide, Finset.empty_subset _, ?_⟩
  intro h hh
  have hzb : Nat.zhouYangBound (consecutiveTriple 3) 1 - 1 = 1 := by
    rw [zhouYangBound_consecutiveTriple (by decide) Nat.one_pos]
  rw [hzb] at hh
  have himg : Finset.univ.image (consecutiveTriple 3) = ({0, 3, 4} : Finset ℤ) := by
    rw [image_consecutiveTriple 3]
    rfl
  have hlast : consecutiveTriple 3 (Fin.last 2) = 4 := rfl
  rw [Finset.frequentNsmul_one, himg, hlast, sub_zero, Finset.sub_empty, Finset.union_empty]
  exact nsmul_zero_three_four hh

end Int

namespace Set

/-- Set-level counterexample when nonemptiness of `[c, h * a_2 - d]` is omitted: at `n = 3` and
`t = 1` (`A = {0, 3, 4}`, `h_1 = 2`), choosing `c = 6`, `d = 0`, `C = {0, 3, 4}`, and `D = ∅`
satisfies `(h • A)^{(1)} = C ∪ [c, h * a_2 - d] ∪ ({h * a_2} - D)` for all `h ≥ h_1 - 1 = 1`. -/
theorem exists_consecutiveTriple_three_one_decomp_pred :
    3 ≤ (3 : ℕ) ∧ 0 < (1 : ℕ) ∧
      Int.consecutiveTriple 3 0 = 0 ∧
      StrictMono (Int.consecutiveTriple 3) ∧
      (Finset.univ.image (Int.consecutiveTriple 3)).gcd id = 1 ∧
      ∃ (c d : ℤ) (C D : Set ℤ),
        0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
        C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
        ∀ h ≥ Nat.zhouYangBound (Int.consecutiveTriple 3) 1 - 1,
          frequentNsmul (Set.range (Int.consecutiveTriple 3)) h 1 =
            C ∪ Set.Icc c ((h : ℤ) * Int.consecutiveTriple 3 (Fin.last 2) - d) ∪
              ({(h : ℤ) * Int.consecutiveTriple 3 (Fin.last 2)} - D) := by
  obtain ⟨h3, h1, ha0, hsm, hgcd, c, d, C, D, hc, hd, hC, hD, hdecomp⟩ :=
    Int.exists_consecutiveTriple_three_one_decomp_pred
  refine ⟨h3, h1, ha0, hsm, hgcd, c, d, (C : Set ℤ), (D : Set ℤ), hc, hd,
    C.finite_toSet, D.finite_toSet, ?_, ?_, fun h hh ↦ ?_⟩
  · rw [← Finset.coe_Icc]
    exact Finset.coe_subset.mpr hC
  · rw [← Finset.coe_Icc]
    exact Finset.coe_subset.mpr hD
  · have himg : (Finset.univ.image (Int.consecutiveTriple 3) : Set ℤ) =
        Set.range (Int.consecutiveTriple 3) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [← himg, ← Finset.coe_frequentNsmul Nat.one_pos, hdecomp h hh,
      Finset.coe_union, Finset.coe_union, Finset.coe_Icc, Finset.coe_sub, Finset.coe_singleton]

end Set

namespace Finset

/-- Sharp optimality of `Nat.zhouYangBound` on the extremal family `Int.consecutiveTriple n`
(`A = {0, n, n + 1}`): for every `3 ≤ n` and `0 < t`, there do not exist nonnegative integers
`c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that the central interval
`[c, h * a_2 - d]` is nonempty (`c ≤ h * a_2 - d`) and
`(h • A)^{(t)} = C ∪ [c, h * a_2 - d] ∪ ({h * a_2} - D)` for all
`h ≥ Nat.zhouYangBound (Int.consecutiveTriple n) t - 1`. -/
theorem not_exists_frequentNsmul_decomp_pred_zhouYangBound {n t : ℕ} (hn : 3 ≤ n) (ht : 0 < t) :
    ¬ ∃ (c d : ℤ) (C D : Finset ℤ),
      0 ≤ c ∧ 0 ≤ d ∧
      C ⊆ Finset.Icc 0 (c - 2) ∧ D ⊆ Finset.Icc 0 (d - 2) ∧
      ∀ h ≥ Nat.zhouYangBound (Int.consecutiveTriple n) t - 1,
        c ≤ (h : ℤ) * Int.consecutiveTriple n (Fin.last 2) - d ∧
        frequentNsmul (Finset.univ.image (Int.consecutiveTriple n)) h t =
          C ∪ Finset.Icc c ((h : ℤ) * Int.consecutiveTriple n (Fin.last 2) - d) ∪
            ({(h : ℤ) * Int.consecutiveTriple n (Fin.last 2)} - D) := by
  rintro ⟨c, d, C, D, hpack⟩
  obtain ⟨hC, hD, hdecomp⟩ := hpack.2.2
  have hc_eq : c = (t : ℤ) * n * ((n : ℤ) + 1) - 2 * n := by
    refine Int.eq_left_endpoint_of_consecutiveTriple_decomp hn ht hC hD fun h hh ↦ ?_
    have hpred_le : Nat.zhouYangBound (Int.consecutiveTriple n) t - 1 ≤ h :=
      (Nat.sub_le _ 1).trans hh
    simpa only [Int.consecutiveTriple_last] using (hdecomp h hpred_le).2
  obtain ⟨hc_le, hpred_eq⟩ :=
    hdecomp (Nat.zhouYangBound (Int.consecutiveTriple n) t - 1) le_rfl
  have hc_mem_Icc :
      c ∈ Finset.Icc c
        (((Nat.zhouYangBound (Int.consecutiveTriple n) t - 1 : ℕ) : ℤ) *
          Int.consecutiveTriple n (Fin.last 2) - d) :=
    Finset.mem_Icc.mpr ⟨le_rfl, hc_le⟩
  have hc_mem :
      c ∈ frequentNsmul (Finset.univ.image (Int.consecutiveTriple n))
        (Nat.zhouYangBound (Int.consecutiveTriple n) t - 1) t := by
    rw [hpred_eq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hc_mem_Icc)
  have hc_ub :=
    (Finset.mem_Icc.mp (frequentNsmul_consecutiveTriple_pred_subset_Icc hn ht hc_mem)).2
  linarith

end Finset

namespace Set

/-- Set-level sharp optimality of `Nat.zhouYangBound` on `Set.range (Int.consecutiveTriple n)`
(`A = {0, n, n + 1}`): for every `3 ≤ n` and `0 < t`, there do not exist nonnegative integers
`c, d` and finite sets `C ⊆ [0, c - 2]`, `D ⊆ [0, d - 2]` such that `c ≤ h * a_2 - d` and
`(h • A)^{(t)} = C ∪ [c, h * a_2 - d] ∪ ({h * a_2} - D)` for all
`h ≥ Nat.zhouYangBound (Int.consecutiveTriple n) t - 1`. -/
theorem not_exists_frequentNsmul_decomp_pred_zhouYangBound {n t : ℕ} (hn : 3 ≤ n) (ht : 0 < t) :
    ¬ ∃ (c d : ℤ) (C D : Set ℤ),
      0 ≤ c ∧ 0 ≤ d ∧ C.Finite ∧ D.Finite ∧
      C ⊆ Set.Icc 0 (c - 2) ∧ D ⊆ Set.Icc 0 (d - 2) ∧
      ∀ h ≥ Nat.zhouYangBound (Int.consecutiveTriple n) t - 1,
        c ≤ (h : ℤ) * Int.consecutiveTriple n (Fin.last 2) - d ∧
        frequentNsmul (Set.range (Int.consecutiveTriple n)) h t =
          C ∪ Set.Icc c ((h : ℤ) * Int.consecutiveTriple n (Fin.last 2) - d) ∪
            ({(h : ℤ) * Int.consecutiveTriple n (Fin.last 2)} - D) := by
  rintro ⟨c, d, C, D, hc, hd, hCfin, hDfin, hC, hD, hdecomp⟩
  apply Finset.not_exists_frequentNsmul_decomp_pred_zhouYangBound hn ht
  refine ⟨c, d, hCfin.toFinset, hDfin.toFinset, hc, hd, ?_, ?_, fun h hh ↦ ?_⟩
  · rw [← Finset.coe_subset, hCfin.coe_toFinset, Finset.coe_Icc]
    exact hC
  · rw [← Finset.coe_subset, hDfin.coe_toFinset, Finset.coe_Icc]
    exact hD
  · obtain ⟨hle, heq⟩ := hdecomp h hh
    refine ⟨hle, Finset.coe_injective ?_⟩
    have himg : (Finset.univ.image (Int.consecutiveTriple n) : Set ℤ) =
        Set.range (Int.consecutiveTriple n) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [Finset.coe_frequentNsmul ht, himg, heq, Finset.coe_union, Finset.coe_union,
      Finset.coe_Icc, Finset.coe_sub, Finset.coe_singleton, hCfin.coe_toFinset,
      hDfin.coe_toFinset]

end Set

end Papers.arxiv_2012_12017
