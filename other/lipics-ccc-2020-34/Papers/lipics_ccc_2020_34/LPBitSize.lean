module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Linear Programming Bit-Size Bounds (Lemma 28 Part 1)

Formalization of the bit-size bounds of Definition 9 and Lemma 28 part 1 from Daniel Dadush and
Samarth Tiwari, "On the Complexity of Branching Proofs" (LIPIcs CCC 2020), using Minkowski–Weyl
decomposition, affine Farkas duality, and Cramer's rule.

## Main results

- `bitSizeRat_ge_two`, `abs_rat_le_two_pow_bitSizeRat`, `bitSizeInt_le`,
  `bitSizeIntVec_le_of_lInfNormInt_le`: elementary bit-size bounds for rationals and integers.
- `abs_det_le_prod_row_l1`, `bitSizeRat_det_le`: row-`ℓ₁` determinant bound and bit-size bound
  for rational matrix determinants.
- `lp_max_bitSize_le`, `rational_polytope_l1Ball_subset`: Lemma 28 part 1 and `ℓ₁`-ball
  containment for bounded rational polytopes.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-! ### Section 1: Definition 9 Bit-Size Elementary Bounds -/

private lemma bitSizeRat_eq (r : ℚ) :
    bitSizeRat r = 1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1) := rfl

private lemma bitSizeVec_eq {n : ℕ} (c : Fin n → ℚ) :
    bitSizeVec c = n + ∑ i : Fin n, bitSizeRat (c i) := rfl

private lemma bitSizeMat_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    bitSizeMat A = m * n + ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j) := rfl

private lemma bitSizeIntVec_eq {n : ℕ} (a : Fin n → ℤ) :
    bitSizeIntVec a = bitSizeVec (fun i ↦ (a i : ℚ)) := rfl

private lemma l1Norm_eq {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x = ∑ i : Fin n, |x i| := rfl

theorem bitSizeRat_ge_two (r : ℚ) : 2 ≤ bitSizeRat r := by
  have hclog : 1 ≤ Nat.clog 2 (r.den + 1) :=
    Nat.clog_pos (by norm_num) (Nat.succ_lt_succ r.den_pos)
  rw [bitSizeRat_eq]; omega

@[simp] theorem bitSizeRat_neg (r : ℚ) : bitSizeRat (-r) = bitSizeRat r := by
  rw [bitSizeRat_eq, bitSizeRat_eq]; simp

@[simp] theorem bitSizeRat_zero : bitSizeRat 0 = 2 := by decide
@[simp] theorem bitSizeRat_one : bitSizeRat 1 = 3 := by decide
theorem bitSizeRat_neg_one : bitSizeRat (-1) = 3 := by decide

theorem num_add_den_le_two_pow_bitSizeRat (r : ℚ) :
    r.num.natAbs + r.den ≤ 2 ^ (bitSizeRat r - 1) := by
  have hnum := Nat.le_pow_clog (by norm_num : 1 < 2) (r.num.natAbs + 1)
  have hden := Nat.le_pow_clog (by norm_num : 1 < 2) (r.den + 1)
  set a := Nat.clog 2 (r.num.natAbs + 1)
  set b := Nat.clog 2 (r.den + 1)
  have hb_pos : 1 ≤ b := Nat.clog_pos (by norm_num) (Nat.succ_lt_succ r.den_pos)
  have hpow_a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have _hpow_b : 2 ≤ 2 ^ b :=
    (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hb_pos
  have hprod : 2 ^ a + 2 ^ b ≤ 2 ^ a * 2 ^ b + 1 := by nlinarith
  have hbit : bitSizeRat r - 1 = a + b := by rw [bitSizeRat_eq]; omega
  rw [hbit, pow_add]; omega

theorem abs_rat_le_two_pow_bitSizeRat (r : ℚ) : |(r : ℝ)| ≤ (2 : ℝ) ^ bitSizeRat r := by
  have hnum := Nat.le_pow_clog (by norm_num : 1 < 2) (r.num.natAbs + 1)
  have hnumR : |(r.num : ℝ)| ≤ (2 : ℝ) ^ Nat.clog 2 (r.num.natAbs + 1) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (by omega : r.num.natAbs ≤ 2 ^ Nat.clog 2 (r.num.natAbs + 1))
  have hden_posR : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hdenR : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    have hq : r = (r.num : ℚ) / (r.den : ℚ) := r.num_div_den.symm
    simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) hq
  have hdiv : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [hcast, abs_div, abs_of_pos hden_posR]; exact div_le_self (abs_nonneg _) hdenR
  have hexp : Nat.clog 2 (r.num.natAbs + 1) ≤ bitSizeRat r := by rw [bitSizeRat_eq]; omega
  calc |(r : ℝ)| ≤ |(r.num : ℝ)| := hdiv
    _ ≤ (2 : ℝ) ^ Nat.clog 2 (r.num.natAbs + 1) := hnumR
    _ ≤ (2 : ℝ) ^ bitSizeRat r := pow_le_pow_right₀ (by norm_num) hexp

theorem bitSizeRat_div_int_le (p q : ℤ) (hq : q ≠ 0) :
    bitSizeRat ((p : ℚ) / (q : ℚ)) ≤
      1 + Nat.clog 2 (p.natAbs + 1) + Nat.clog 2 (q.natAbs + 1) := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hmul : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := r.num_div_den
    have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    field_simp [hdenQ, hqQ] at h1; linarith
  have hmulZ : r.num * q = p * (r.den : ℤ) := by exact_mod_cast hmul
  have hnat : r.num.natAbs * q.natAbs = p.natAbs * r.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmulZ
  have hden_le : r.den ≤ q.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hq)
    (r.reduced.symm.dvd_of_dvd_mul_right ⟨p.natAbs, by linarith⟩)
  have hnum_le : r.num.natAbs ≤ p.natAbs := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [r]
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hp)
        (r.reduced.dvd_of_dvd_mul_right ⟨q.natAbs, by linarith⟩)
  have h1 := Nat.clog_mono_right 2 (Nat.succ_le_succ hnum_le)
  have h2 := Nat.clog_mono_right 2 (Nat.succ_le_succ hden_le)
  simp only [Nat.succ_eq_add_one] at h1 h2
  rw [bitSizeRat_eq]; linarith

theorem bitSizeInt_le (z : ℤ) : bitSizeRat (z : ℚ) ≤ 2 + Nat.clog 2 (z.natAbs + 1) := by
  have h := bitSizeRat_div_int_le z 1 one_ne_zero
  simp only [Int.cast_one, div_one, Int.natAbs_one] at h
  have hclog2 : Nat.clog 2 (1 + 1) = 1 := by decide
  omega

theorem bitSizeIntVec_le_of_lInfNormInt_le {n : ℕ} {a : Fin n → ℤ} {B : ℕ}
    (hB : lInfNormInt a ≤ B) :
    bitSizeIntVec a ≤ n * (3 + Nat.clog 2 (B + 1)) := by
  rw [bitSizeIntVec_eq, bitSizeVec_eq]
  have hsum : ∑ i : Fin n, bitSizeRat (a i : ℚ) ≤ n * (2 + Nat.clog 2 (B + 1)) := by
    calc ∑ i : Fin n, bitSizeRat (a i : ℚ)
        ≤ ∑ _i : Fin n, (2 + Nat.clog 2 (B + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : (a i).natAbs ≤ B := (natAbs_le_lInfNormInt a i).trans hB
          have h1 := bitSizeInt_le (a i)
          have h2 := Nat.clog_mono_right 2 (Nat.succ_le_succ hi)
          simp only [Nat.succ_eq_add_one] at h2
          linarith
      _ = n * (2 + Nat.clog 2 (B + 1)) := by simp
  calc n + ∑ i : Fin n, bitSizeRat (a i : ℚ)
      ≤ n + n * (2 + Nat.clog 2 (B + 1)) := Nat.add_le_add_left hsum n
    _ = n * (3 + Nat.clog 2 (B + 1)) := by ring

theorem abs_det_le_prod_row_l1 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    |M.det| ≤ ∏ i : Fin k, ∑ j : Fin k, |M i j| := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M i (σ i)|
      ≤ ∑ σ : Equiv.Perm (Fin k),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M i (σ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |M i (σ i)| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [abs_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
    _ = ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).map
          ⟨DFunLike.coe, DFunLike.coe_injective⟩,
          ∏ i : Fin k, |M i (f i)| := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ f : Fin k → Fin k, ∏ i : Fin k, |M i (f i)| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro f _ _; exact Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    _ = ∏ i : Fin k, ∑ j : Fin k, |M i j| := by rw [Fintype.prod_sum]

private def clearedRowDen {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) (i : Fin k) : ℕ :=
  ∏ j : Fin m, (B i j).den

private lemma clearedRowDen_pos {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) (i : Fin k) :
    0 < clearedRowDen B i :=
  Finset.prod_pos fun j _ ↦ (B i j).den_pos

private def clearedIntMat {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) : Matrix (Fin k) (Fin m) ℤ :=
  Matrix.of fun i j ↦ (B i j).num * ∏ j' ∈ Finset.univ.erase j, ((B i j').den : ℤ)

private lemma clearedIntMat_det_cast {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ) :
    ((clearedIntMat B).det : ℚ) = (∏ i : Fin k, (clearedRowDen B i : ℚ)) * B.det := by
  have hcast (i j : Fin k) :
      ((clearedIntMat B i j : ℤ) : ℚ) = (clearedRowDen B i : ℚ) * B i j := by
    unfold clearedIntMat clearedRowDen
    simp only [Matrix.of_apply, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun j' ↦ ((B i j').den : ℚ)) (Finset.mem_univ j)]
    have hdenQ : ((B i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (B i j).den_nz
    have hnum : ((B i j).num : ℚ) = ((B i j).den : ℚ) * B i j := by
      have h := (B i j).num_div_den; field_simp [hdenQ] at h ⊢; linarith
    rw [hnum]; ring
  have hmat : ((clearedIntMat B).map (Int.cast : ℤ → ℚ))ᵀ =
      Matrix.of fun j i ↦ (clearedRowDen B i : ℚ) * (Bᵀ) j i := by
    ext j i; simpa [Matrix.transpose_apply] using hcast i j
  have hdet : ((clearedIntMat B).det : ℚ) =
      (((clearedIntMat B).map (Int.cast : ℤ → ℚ))ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Int.castRingHom ℚ).map_det (clearedIntMat B)
  rw [hdet, hmat, ← Matrix.det_transpose B]
  simpa using Matrix.det_mul_row (fun i : Fin k ↦ (clearedRowDen B i : ℚ)) (Bᵀ)

private lemma clearedRowDen_le_two_pow {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) (i : Fin k) :
    clearedRowDen B i ≤ 2 ^ (∑ j : Fin m, bitSizeRat (B i j)) := by
  unfold clearedRowDen
  calc ∏ j : Fin m, (B i j).den
      ≤ ∏ j : Fin m, 2 ^ Nat.clog 2 ((B i j).den + 1) := by
        refine Finset.prod_le_prod fun j _ ↦ ?_
        have h := Nat.le_pow_clog (by norm_num : 1 < 2) ((B i j).den + 1); omega
    _ = 2 ^ (∑ j : Fin m, Nat.clog 2 ((B i j).den + 1)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (∑ j : Fin m, bitSizeRat (B i j)) := by
        refine Nat.pow_le_pow_right (by norm_num) (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [bitSizeRat_eq]; omega

private lemma clearedIntMat_row_l1_le {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) (i : Fin k) :
    ∑ j : Fin m, |((clearedIntMat B i j : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ (∑ j : Fin m, bitSizeRat (B i j)) := by
  let e := fun j' : Fin m ↦
    Nat.clog 2 ((B i j').num.natAbs + 1) + Nat.clog 2 ((B i j').den + 1)
  have hterm (j : Fin m) :
      |((clearedIntMat B i j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (∑ j' : Fin m, e j') := by
    have hnat : (clearedIntMat B i j).natAbs ≤ 2 ^ (∑ j' : Fin m, e j') := by
      unfold clearedIntMat
      simp only [Matrix.of_apply, Int.natAbs_mul]
      have hprod_abs : (∏ j' ∈ Finset.univ.erase j, ((B i j').den : ℤ)).natAbs =
          ∏ j' ∈ Finset.univ.erase j, (B i j').den := by
        induction Finset.univ.erase j using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih, Int.natAbs_natCast]
      rw [hprod_abs]
      have hnum : (B i j).num.natAbs ≤ 2 ^ Nat.clog 2 ((B i j).num.natAbs + 1) := by
        have h := Nat.le_pow_clog (by norm_num : 1 < 2) ((B i j).num.natAbs + 1); omega
      have hden : ∏ j' ∈ Finset.univ.erase j, (B i j').den ≤
          2 ^ (∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1)) := by
        calc ∏ j' ∈ Finset.univ.erase j, (B i j').den
            ≤ ∏ j' ∈ Finset.univ.erase j, 2 ^ Nat.clog 2 ((B i j').den + 1) := by
              refine Finset.prod_le_prod fun j' _ ↦ ?_
              have h := Nat.le_pow_clog (by norm_num : 1 < 2) ((B i j').den + 1); omega
          _ = 2 ^ (∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1)) :=
              Finset.prod_pow_eq_pow_sum _ _ _
      have hexp : Nat.clog 2 ((B i j).num.natAbs + 1) +
          ∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1) ≤ ∑ j' : Fin m, e j' := by
        have h1 : Nat.clog 2 ((B i j).num.natAbs + 1) ≤
            ∑ j' : Fin m, Nat.clog 2 ((B i j').num.natAbs + 1) :=
          Finset.single_le_sum (f := fun j' ↦ Nat.clog 2 ((B i j').num.natAbs + 1))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have h2 : ∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1) ≤
            ∑ j' : Fin m, Nat.clog 2 ((B i j').den + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ Nat.zero_le _)
        simp only [e, Finset.sum_add_distrib]; exact Nat.add_le_add h1 h2
      calc (B i j).num.natAbs * ∏ j' ∈ Finset.univ.erase j, (B i j').den
          ≤ 2 ^ Nat.clog 2 ((B i j).num.natAbs + 1) *
              2 ^ (∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1)) :=
            Nat.mul_le_mul hnum hden
        _ = 2 ^ (Nat.clog 2 ((B i j).num.natAbs + 1) +
              ∑ j' ∈ Finset.univ.erase j, Nat.clog 2 ((B i j').den + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (∑ j' : Fin m, e j') := Nat.pow_le_pow_right (by norm_num) hexp
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hnat
  have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  have hsum_bit : m + ∑ j' : Fin m, e j' = ∑ j' : Fin m, bitSizeRat (B i j') := by
    have hsplit : ∑ j' : Fin m, bitSizeRat (B i j') = ∑ j' : Fin m, (1 + e j') := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_; rw [bitSizeRat_eq]; dsimp [e]; omega
    rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  calc ∑ j : Fin m, |((clearedIntMat B i j : ℤ) : ℝ)|
      ≤ ∑ _j : Fin m, (2 : ℝ) ^ (∑ j' : Fin m, e j') := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (m : ℝ) * (2 : ℝ) ^ (∑ j' : Fin m, e j') := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (∑ j' : Fin m, e j') :=
        mul_le_mul_of_nonneg_right hm_pow (by positivity)
    _ = (2 : ℝ) ^ (m + ∑ j' : Fin m, e j') := (pow_add _ _ _).symm
    _ = (2 : ℝ) ^ (∑ j' : Fin m, bitSizeRat (B i j')) := by rw [← hsum_bit]

private lemma clearedIntMat_det_natAbs_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ) :
    (clearedIntMat B).det.natAbs ≤ 2 ^ (∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j)) := by
  let M : Matrix (Fin k) (Fin k) ℝ := (clearedIntMat B).map (Int.cast : ℤ → ℝ)
  have hdetM : M.det = (((clearedIntMat B).det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det (clearedIntMat B)).symm
  have hrow : ∏ i : Fin k, ∑ j : Fin k, |M i j| ≤
      ∏ i : Fin k, (2 : ℝ) ^ (∑ j : Fin k, bitSizeRat (B i j)) := by
    gcongr with i _; simpa [M] using clearedIntMat_row_l1_le B i
  have hR : (((clearedIntMat B).det.natAbs : ℕ) : ℝ) ≤
      ((2 ^ (∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j)) : ℕ) : ℝ) := by
    have habs : (((clearedIntMat B).det.natAbs : ℕ) : ℝ) = |M.det| := by
      rw [hdetM, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    calc |M.det| ≤ ∏ i : Fin k, ∑ j : Fin k, |M i j| := abs_det_le_prod_row_l1 M
      _ ≤ ∏ i : Fin k, (2 : ℝ) ^ (∑ j : Fin k, bitSizeRat (B i j)) := hrow
      _ = ((2 ^ (∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j)) : ℕ) : ℝ) := by
          simpa using Finset.prod_pow_eq_pow_sum Finset.univ _ _
  exact_mod_cast hR

theorem bitSizeRat_det_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ) :
    bitSizeRat B.det ≤ 2 * bitSizeMat B + 3 := by
  set S := ∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j)
  set Q : ℕ := ∏ i : Fin k, clearedRowDen B i
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ clearedRowDen_pos B i
  have hQ_le : Q ≤ 2 ^ S := by
    calc Q = ∏ i : Fin k, clearedRowDen B i := rfl
      _ ≤ ∏ i : Fin k, 2 ^ (∑ j : Fin k, bitSizeRat (B i j)) :=
          Finset.prod_le_prod fun i _ ↦ clearedRowDen_le_two_pow B i
      _ = 2 ^ S := Finset.prod_pow_eq_pow_sum _ _ _
  have hdet_eq : B.det = ((clearedIntMat B).det : ℚ) / ((Q : ℤ) : ℚ) := by
    have h := clearedIntMat_det_cast B
    have hQ_ne : ((Q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hQ_cast : (∏ i : Fin k, (clearedRowDen B i : ℚ)) = ((Q : ℤ) : ℚ) := by simp [Q]
    rw [hQ_cast] at h; field_simp [hQ_ne]; linarith
  have hdiv := bitSizeRat_div_int_le (clearedIntMat B).det (Q : ℤ) (by exact_mod_cast hQ_pos.ne')
  rw [← hdet_eq] at hdiv
  have hnum_le : (clearedIntMat B).det.natAbs + 1 ≤ 2 ^ (S + 1) := by
    have h1 : (clearedIntMat B).det.natAbs ≤ 2 ^ S := clearedIntMat_det_natAbs_le B
    have hpow : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hden_le : (Q : ℤ).natAbs + 1 ≤ 2 ^ (S + 1) := by
    rw [Int.natAbs_natCast]; have hpow : 1 ≤ 2 ^ S := Nat.one_le_two_pow; rw [pow_succ']; omega
  have hclog1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnum_le
  have hclog2 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hden_le
  have hS_le : S ≤ bitSizeMat B := by rw [bitSizeMat_eq]; omega
  omega

/-! ### Section 2: Lemma 28 Part 1 and `ℓ₁`-Ball Containment for Rational Polytopes -/

/-- Real cast commutes with matrix determinant for rational matrices. -/
theorem det_ratMat {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ) :
    (ratMat B).det = (B.det : ℝ) := by
  simp only [Matrix.det_apply', ratMat_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_prod]

private lemma cramer_ratMat {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ) (v : Fin k → ℚ) :
    (ratMat B).cramer (ratVec v) = ratVec (B.cramer v) := by
  ext j; rw [Matrix.cramer_apply, ratVec_apply]
  have hupd : (ratMat B).updateCol j (ratVec v) = ratMat (B.updateCol j v) := by
    ext a b; by_cases hb : b = j <;> simp [hb]
  rw [hupd, det_ratMat, ← Matrix.cramer_apply]

private lemma ray_eq_zero_of_isBounded {n : ℕ} {P : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded P) {x₀ v : Fin n → ℝ}
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ P) : v = 0 := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  ext j; by_contra hvj
  have hpos : 0 < |v j| := abs_pos.mpr hvj
  let t : ℝ := (max C 0 + 1) / |v j|
  have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have hmem : x₀ + t • v ∈ Metric.closedBall x₀ C := hC (hray t ht)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
  have hcoord : ‖(t • v) j‖ ≤ ‖t • v‖ := norm_le_pi_norm (t • v) j
  have heval : ‖(t • v) j‖ = max C 0 + 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, t]
    exact div_mul_cancel₀ _ hpos.ne'
  have _hle : max C 0 + 1 ≤ C := (heval ▸ hcoord).trans hmem
  linarith [le_max_left C 0]

/-- A family of vectors in `ℝⁿ` whose orthogonal complement is trivial spans `ℝⁿ`. -/
theorem span_eq_top_of_forall_dotProduct_eq_zero {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℝ) (hker : ∀ w : Fin n → ℝ, (∀ i, v i ⬝ᵥ w = 0) → w = 0) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  by_contra hlt
  obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
  let w : Fin n → ℝ := fun j ↦ φ (Pi.single j 1)
  have hdot (u : Fin n → ℝ) : u ⬝ᵥ w = φ u := by
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
  have hw_zero : w = 0 := hker w fun i ↦ by
    rw [hdot (v i)]
    exact (Submodule.mem_bot ℝ).mp
      (hφ_bot ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩))
  refine hφ_ne (LinearMap.ext fun u ↦ ?_)
  rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]

private lemma halfspacePolyhedron_nonempty_bounded_card_rows {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) (hn : 1 ≤ n) : n + 1 ≤ m := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hker : ∀ w : Fin n → ℝ, A *ᵥ w = 0 → w = 0 := fun w hw ↦
    ray_eq_zero_of_isBounded hbdd (x₀ := x₀) fun t _ i ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero]; exact hx₀ i
  have hlinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact hker
  have hle : n ≤ m := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hlinj
  by_contra hlt
  have hm_eq : m = n := by omega
  subst hm_eq
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hlinj) (fun _ : Fin m ↦ (-1 : ℝ))
  have hv0 : v = 0 := ray_eq_zero_of_isBounded hbdd (x₀ := x₀) fun t ht i ↦ by
    have hvi : (A *ᵥ v) i = -1 := congrFun hv i
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hvi]
    have hx₀i : (A *ᵥ x₀) i ≤ b i := hx₀ i; linarith
  have hbad : (A *ᵥ (0 : Fin m → ℝ)) ⟨0, hn⟩ = -1 := by
    rw [← hv0]; exact congrFun hv ⟨0, hn⟩
  rw [Matrix.mulVec_zero, Pi.zero_apply] at hbad; linarith

/-- A square real matrix with linearly independent rows has nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ M i)) : M.det ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_apply (k : Fin n) : b k = M k := by simp [b]
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k ↦ b.repr (Pi.single r 1) k
  have hCM : C * M = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply,
      Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, Matrix.of_apply, eq_comm] using hsum
  intro hdet0
  have h1 : (1 : ℝ) = C.det * M.det := by
    rw [← Matrix.det_one (n := Fin n), ← hCM, Matrix.det_mul]
  rw [hdet0, mul_zero] at h1; exact one_ne_zero h1

/-- Extend a linearly independent subset `J` by vectors from `I` to a basis of `ℝⁿ`. -/
theorem exists_linearIndepOn_complement_basis {ι : Type*} {n : ℕ} (v : ι → Fin n → ℝ)
    {J I : Set ι} (hJ : LinearIndepOn ℝ v J)
    (hspan : Submodule.span ℝ (v '' (I ∪ J)) = ⊤) :
    ∃ I' ⊆ I, Disjoint I' J ∧ LinearIndepOn ℝ v (I' ∪ J) ∧
      Submodule.span ℝ (v '' (I' ∪ J)) = ⊤ := by
  classical
  obtain ⟨B, hBsub, hJB, hBspan, hBli⟩ :=
    exists_linearIndepOn_extension hJ (Set.subset_union_right (s := I) (t := J))
  refine ⟨B \ J, fun x hx ↦ ((hBsub hx.1).resolve_right hx.2), disjoint_sdiff_self_left, ?_, ?_⟩
  · simpa [Set.sdiff_union_of_subset hJB] using hBli
  · rw [Set.sdiff_union_of_subset hJB, ← top_le_iff, ← hspan, Submodule.span_le]; exact hBspan

/-- Reindex a sum supported on `S : Finset (Fin m)` via an order isomorphism `Fin k ≃o S`. -/
theorem sum_sub_eq_sum {m k : ℕ} {γ : Type*} [AddCommMonoid γ]
    (S : Finset (Fin m)) (eS : Fin k ≃o S) (g : Fin m → γ) (hg : ∀ x ∉ S, g x = 0) :
    ∑ i : Fin k, g (eS i).1 = ∑ x : Fin m, g x := by
  have h1 : ∑ i : Fin k, g (eS i).1 = ∑ x : S, g x.1 :=
    Fintype.sum_equiv eS (fun i ↦ g (eS i).1) (fun x : S ↦ g x.1) fun _ ↦ rfl
  rw [h1, Finset.sum_coe_sort S]
  exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hg x hx

/-- Any submatrix of a rational matrix has bit-size at most that of the ambient matrix. -/
theorem bitSizeMat_submatrix_le {m n k l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (f : Fin k ↪ Fin m) (g : Fin l ↪ Fin n) :
    bitSizeMat (A.submatrix f g) ≤ bitSizeMat A := by
  rw [bitSizeMat_eq, bitSizeMat_eq]
  have hkl : k * l ≤ m * n := Nat.mul_le_mul
    (by simpa using Fintype.card_le_of_embedding f)
    (by simpa using Fintype.card_le_of_embedding g)
  have hsum : ∑ i : Fin k, ∑ j : Fin l, bitSizeRat (A (f i) (g j)) ≤
      ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j) := by
    have h1 (i : Fin k) : ∑ j : Fin l, bitSizeRat (A (f i) (g j)) ≤
        ∑ j : Fin n, bitSizeRat (A (f i) j) := by
      have hmap : ∑ j : Fin l, bitSizeRat (A (f i) (g j)) =
          ∑ j ∈ (Finset.univ : Finset (Fin l)).map g, bitSizeRat (A (f i) j) := by
        rw [Finset.sum_map]
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Nat.zero_le _)
    calc ∑ i : Fin k, ∑ j : Fin l, bitSizeRat (A (f i) (g j))
        ≤ ∑ i : Fin k, ∑ j : Fin n, bitSizeRat (A (f i) j) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = ∑ i ∈ (Finset.univ : Finset (Fin k)).map f, ∑ j : Fin n, bitSizeRat (A i j) := by
          rw [Finset.sum_map]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (A i j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Nat.zero_le _)
  exact Nat.add_le_add hkl hsum

private lemma cramer_dot_bitSize_le {k : ℕ} (B : Matrix (Fin k) (Fin k) ℚ)
    (hBdet : B.det ≠ 0) (u v : Fin k → ℚ) :
    let yStar : Fin k → ℚ := B.det⁻¹ • B.cramer u
    bitSizeRat (v ⬝ᵥ yStar) ≤
      2 * (∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j) +
        ∑ i : Fin k, bitSizeRat (u i) + ∑ j : Fin k, bitSizeRat (v j)) + 5 := by
  intro yStar
  have hBmul : B *ᵥ yStar = u := by
    have hcram : yStar = B.det⁻¹ • (B.adjugate *ᵥ u) := by
      simp [yStar, Matrix.cramer_eq_adjugate_mulVec]
    rw [hcram, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hBdet, one_smul]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun i j ↦ Fin.cases (Fin.cases 0 v j) (fun i' ↦ Fin.cases (u i') (B i') j) i
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (-yStar i') (fun j' ↦ if i' = j' then 1 else 0) j) i
  have hUdet : U.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h0 : U 0 0 = 1 := rfl
    have hsub : U.submatrix Fin.succ (0 : Fin (k + 1)).succAbove = 1 := by
      ext i' j'; simp [U, Matrix.one_apply]
    have hrest : ∀ j' : Fin k, U 0 (Fin.succ j') = 0 := fun _ ↦ rfl
    rw [Fin.succAbove_zero] at hsub; simp [h0, hsub, hrest]
  have hMU_00 : (M * U) 0 0 = -(v ⬝ᵥ yStar) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [M, U, dotProduct]
  have hMU_succ0 (i' : Fin k) : (M * U) (Fin.succ i') 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hi := congrFun hBmul i'
    simp only [Matrix.mulVec, dotProduct] at hi
    simp only [M, U, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_one, mul_neg,
      Finset.sum_neg_distrib]
    linarith
  have hMU_sub : (M * U).submatrix Fin.succ Fin.succ = B := by
    ext i' j'; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [M, U, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add]
    simp [Finset.sum_ite_eq']
  have hMdet : M.det = -(v ⬝ᵥ yStar) * B.det := by
    have h1 : M.det = (M * U).det := by rw [Matrix.det_mul, hUdet, mul_one]
    rw [h1, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [hMU_00, hMU_sub, hMU_succ0]
  let Qv : ℕ := ∏ j : Fin k, (v j).den
  let Qu : ℕ := ∏ i : Fin k, (u i).den
  let QB : ℕ := ∏ i : Fin k, clearedRowDen B i
  have hQv_pos : 0 < Qv := Finset.prod_pos fun j _ ↦ (v j).den_pos
  have hQu_pos : 0 < Qu := Finset.prod_pos fun i _ ↦ (u i).den_pos
  have hQB_pos : 0 < QB := Finset.prod_pos fun i _ ↦ clearedRowDen_pos B i
  have hQM_eq : (∏ i : Fin (k + 1), clearedRowDen M i) = Qv * Qu * QB := by
    have h0 : clearedRowDen M 0 = Qv := by
      unfold clearedRowDen; rw [Fin.prod_univ_succ]; simp [M, Qv]
    have hs (i' : Fin k) : clearedRowDen M (Fin.succ i') =
        (u i').den * clearedRowDen B i' := by
      unfold clearedRowDen; rw [Fin.prod_univ_succ]; simp [M]
    rw [Fin.prod_univ_succ, h0]; simp only [hs, Finset.prod_mul_distrib]
    change Qv * (Qu * QB) = Qv * Qu * QB; ring
  have hdetM_eq : (Qv * Qu * QB : ℚ) * M.det = ((clearedIntMat M).det : ℚ) := by
    have h := clearedIntMat_det_cast M
    have hcast : (∏ i : Fin (k + 1), (clearedRowDen M i : ℚ)) = ((Qv * Qu * QB : ℕ) : ℚ) := by
      rw [← hQM_eq]; simp
    rw [hcast] at h; simpa [Nat.cast_mul] using h.symm
  have hdetB_eq : (QB : ℚ) * B.det = ((clearedIntMat B).det : ℚ) := by
    have h := clearedIntMat_det_cast B
    have hcast : (∏ i : Fin k, (clearedRowDen B i : ℚ)) = (QB : ℚ) := by simp [QB]
    rw [hcast] at h; exact h.symm
  have hBint_ne : (clearedIntMat B).det ≠ 0 := fun h0 ↦ by
    have h1 : (QB : ℚ) * B.det = 0 := by rw [hdetB_eq, h0, Int.cast_zero]
    rcases mul_eq_zero.mp h1 with hq0 | hb0
    · exact (Nat.cast_ne_zero.mpr hQB_pos.ne') hq0
    · exact hBdet hb0
  have hden_ne : ((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.mul_pos hQv_pos hQu_pos).ne') hBint_ne
  have hcdot_eq : v ⬝ᵥ yStar = ((-(clearedIntMat M).det : ℤ) : ℚ) /
      ((((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det : ℤ) : ℚ) := by
    rw [eq_div_iff (Int.cast_ne_zero.mpr hden_ne)]
    have h1 : (v ⬝ᵥ yStar) * B.det = -M.det := by linarith [hMdet]
    calc (v ⬝ᵥ yStar) * ((((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det : ℤ) : ℚ)
        = (v ⬝ᵥ yStar) * ((Qv : ℚ) * (Qu : ℚ) * ((QB : ℚ) * B.det)) := by
          rw [hdetB_eq]; push_cast; ring
      _ = ((Qv : ℚ) * (Qu : ℚ) * (QB : ℚ)) * ((v ⬝ᵥ yStar) * B.det) := by ring
      _ = (Qv * Qu * QB : ℚ) * (-M.det) := by rw [h1]
      _ = -((Qv * Qu * QB : ℚ) * M.det) := by ring
      _ = ((-(clearedIntMat M).det : ℤ) : ℚ) := by rw [hdetM_eq]; push_cast; ring
  set Sv := ∑ j : Fin k, bitSizeRat (v j)
  set Su := ∑ i : Fin k, bitSizeRat (u i)
  set SB := ∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j)
  have hSM : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), bitSizeRat (M i j)) = 2 + Sv + Su + SB := by
    rw [Fin.sum_univ_succ]
    have hrow0 : ∑ j : Fin (k + 1), bitSizeRat (M 0 j) = 2 + Sv := by
      rw [Fin.sum_univ_succ]; simp [M, Sv]
    have hrows : ∑ i' : Fin k, ∑ j : Fin (k + 1), bitSizeRat (M (Fin.succ i') j) = Su + SB := by
      simp only [Fin.sum_univ_succ, M, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
        Finset.sum_add_distrib]; rfl
    rw [hrow0, hrows]; omega
  have hMnum_le : (-(clearedIntMat M).det).natAbs ≤ 2 ^ (2 + Sv + Su + SB) := by
    rw [Int.natAbs_neg]; simpa [hSM] using clearedIntMat_det_natAbs_le M
  have hQv_le : Qv ≤ 2 ^ Sv := by
    calc Qv ≤ ∏ j : Fin k, 2 ^ bitSizeRat (v j) := Finset.prod_le_prod fun j _ ↦ by
          have h := Nat.le_pow_clog (by norm_num : 1 < 2) ((v j).den + 1)
          have hv : Nat.clog 2 ((v j).den + 1) ≤ bitSizeRat (v j) := by rw [bitSizeRat_eq]; omega
          have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hv; omega
      _ = 2 ^ Sv := Finset.prod_pow_eq_pow_sum _ _ _
  have hQu_le : Qu ≤ 2 ^ Su := by
    calc Qu ≤ ∏ i : Fin k, 2 ^ bitSizeRat (u i) := Finset.prod_le_prod fun i _ ↦ by
          have h := Nat.le_pow_clog (by norm_num : 1 < 2) ((u i).den + 1)
          have hu : Nat.clog 2 ((u i).den + 1) ≤ bitSizeRat (u i) := by rw [bitSizeRat_eq]; omega
          have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu; omega
      _ = 2 ^ Su := Finset.prod_pow_eq_pow_sum _ _ _
  have hden_nat_le : (((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det).natAbs ≤
      2 ^ (Sv + Su + SB) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc Qv * Qu * (clearedIntMat B).det.natAbs ≤ 2 ^ Sv * 2 ^ Su * 2 ^ SB :=
          Nat.mul_le_mul (Nat.mul_le_mul hQv_le hQu_le) (clearedIntMat_det_natAbs_le B)
      _ = 2 ^ (Sv + Su + SB) := by rw [← pow_add, ← pow_add]
  have hdiv := bitSizeRat_div_int_le (-(clearedIntMat M).det)
    (((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det) hden_ne
  rw [← hcdot_eq] at hdiv
  have hclog1 : Nat.clog 2 ((-(clearedIntMat M).det).natAbs + 1) ≤ 3 + Sv + Su + SB := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have _hpow : 1 ≤ 2 ^ (2 + Sv + Su + SB) := Nat.one_le_two_pow
    rw [show 3 + Sv + Su + SB = (2 + Sv + Su + SB) + 1 by omega, pow_succ']; omega
  have hclog2 : Nat.clog 2 ((((Qv * Qu : ℕ) : ℤ) * (clearedIntMat B).det).natAbs + 1) ≤
      Sv + Su + SB + 1 := by
    refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
    have _hpow : 1 ≤ 2 ^ (Sv + Su + SB) := Nat.one_le_two_pow
    rw [pow_succ']; omega
  omega

private lemma lp_max_bitSize_le_raw {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) ℚ) (d : Fin m → ℚ) (c : Fin n → ℚ)
    (hne : ((ratMat C).halfspacePolyhedron (ratVec d)).Nonempty)
    (hbddAbove :
      BddAbove ((fun x ↦ ratVec c ⬝ᵥ x) '' ((ratMat C).halfspacePolyhedron (ratVec d)))) :
    ∃ xStar : Fin n → ℚ,
      ratVec xStar ∈ (ratMat C).halfspacePolyhedron (ratVec d) ∧
      (∀ x ∈ (ratMat C).halfspacePolyhedron (ratVec d),
        ratVec c ⬝ᵥ x ≤ ((c ⬝ᵥ xStar : ℚ) : ℝ)) ∧
      bitSizeRat (c ⬝ᵥ xStar) ≤
        2 * (∑ i : Fin m, ∑ j : Fin n, bitSizeRat (C i j) +
          ∑ i : Fin m, bitSizeRat (d i) + ∑ j : Fin n, bitSizeRat (c j)) + 5 := by
  classical
  let P : Set (Fin n → ℝ) := (ratMat C).halfspacePolyhedron (ratVec d)
  have hratP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P := by
    change TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n))
      ((C.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun i ↦ (d i : ℝ)))
    exact isRationalPolyhedron_rat_halfspacePolyhedron C d
  obtain ⟨V, R, hVne, hVrat, _, hPeq, _⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hratP hne
  obtain ⟨v₀, hv₀_mem, hv₀_Vmax⟩ :=
    Finset.exists_max_image V (fun v : Fin n → ℝ ↦ ratVec c ⬝ᵥ v) hVne
  have hv₀_P : v₀ ∈ P := by
    rw [hPeq]
    refine ⟨v₀, subset_convexHull ℝ (V : Set (Fin n → ℝ)) hv₀_mem, (0 : Fin n → ℝ),
      (PointedCone.hull ℝ (R : Set (Fin n → ℝ))).zero_mem, by simp⟩
  have hxStar_ex : ∃ xStar : Fin n → ℚ, ratVec xStar = v₀ := by
    have hv₀_rat := (mem_ratPoints_iff.mp (hVrat hv₀_mem))
    choose q hq using hv₀_rat
    exact ⟨q, funext hq⟩
  obtain ⟨xStar, hxStar_cast⟩ := hxStar_ex
  have hR_nonpos : ∀ r ∈ R, ratVec c ⬝ᵥ r ≤ 0 := by
    intro r hr
    by_contra hpos
    push Not at hpos
    obtain ⟨M_up, hM_up⟩ := hbddAbove
    let t : ℝ := max 0 ((M_up - ratVec c ⬝ᵥ v₀ + 1) / (ratVec c ⬝ᵥ r))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_mem : v₀ + t • r ∈ P := by
      rw [hPeq]
      refine ⟨v₀, subset_convexHull ℝ (V : Set (Fin n → ℝ)) hv₀_mem, t • r, ?_, rfl⟩
      exact PointedCone.smul_mem _ ht_nn (PointedCone.subset_hull hr)
    have hle_M : ratVec c ⬝ᵥ (v₀ + t • r) ≤ M_up := hM_up ⟨_, ht_mem, rfl⟩
    have ht_ge : (M_up - ratVec c ⬝ᵥ v₀ + 1) / (ratVec c ⬝ᵥ r) ≤ t := le_max_right _ _
    have hmul : M_up - ratVec c ⬝ᵥ v₀ + 1 ≤ t * (ratVec c ⬝ᵥ r) :=
      (div_le_iff₀ hpos).mp ht_ge
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle_M
    linarith
  have hcone_nonpos :
      ∀ z ∈ (PointedCone.hull ℝ (R : Set (Fin n → ℝ)) : Set (Fin n → ℝ)),
        ratVec c ⬝ᵥ z ≤ 0 := by
    intro z hz
    change z ∈ Submodule.span NNReal (R : Set (Fin n → ℝ)) at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro r hr; exact hR_nonpos r hr
    · simp
    · intro z₁ z₂ _ _ h₁ h₂; rw [dotProduct_add]; linarith
    · intro a z₀ _ h₀
      change ratVec c ⬝ᵥ ((a : ℝ) • z₀) ≤ 0
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos a.2 h₀
  have hconv_le :
      ∀ y ∈ convexHull ℝ (V : Set (Fin n → ℝ)), ratVec c ⬝ᵥ y ≤ ratVec c ⬝ᵥ v₀ := by
    have hconv_set : Convex ℝ {y : Fin n → ℝ | ratVec c ⬝ᵥ y ≤ ratVec c ⬝ᵥ v₀} := by
      intro x hx y hy a b ha hb hab
      change ratVec c ⬝ᵥ x ≤ ratVec c ⬝ᵥ v₀ at hx
      change ratVec c ⬝ᵥ y ≤ ratVec c ⬝ᵥ v₀ at hy
      change ratVec c ⬝ᵥ (a • x + b • y) ≤ ratVec c ⬝ᵥ v₀
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * (ratVec c ⬝ᵥ x) ≤ a * (ratVec c ⬝ᵥ v₀) := mul_le_mul_of_nonneg_left hx ha
      have h2 : b * (ratVec c ⬝ᵥ y) ≤ b * (ratVec c ⬝ᵥ v₀) := mul_le_mul_of_nonneg_left hy hb
      have h3 : a * (ratVec c ⬝ᵥ v₀) + b * (ratVec c ⬝ᵥ v₀) = ratVec c ⬝ᵥ v₀ := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact fun y hy ↦ convexHull_min (fun v hv ↦ hv₀_Vmax v hv) hconv_set hy
  have hv₀_max : ∀ x ∈ P, ratVec c ⬝ᵥ x ≤ ratVec c ⬝ᵥ v₀ := by
    intro x hx
    rw [hPeq] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    rw [dotProduct_add]
    linarith [hconv_le y hy, hcone_nonpos z hz]
  have hne_mul : ∃ x : Fin n → ℝ, ratMat C *ᵥ x ≤ ratVec d := hne
  obtain ⟨y₀, hy₀_nn, hy₀_eq, hy₀_le⟩ :=
    (Matrix.farkas_affine hne_mul (ratVec c) (ratVec c ⬝ᵥ v₀)).mp hv₀_max
  let Good : Finset (Fin m) → Prop := fun S ↦
    ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i ∉ S, y i = 0) ∧
      (ratMat C)ᵀ *ᵥ y = ratVec c ∧ y ⬝ᵥ ratVec d ≤ ratVec c ⬝ᵥ v₀
  let cands : Finset (Finset (Fin m)) := Finset.univ.powerset.filter Good
  have hcands_ne : cands.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), y₀, hy₀_nn,
        fun _ h ↦ False.elim (h (Finset.mem_univ _)), hy₀_eq, hy₀_le⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
  obtain ⟨y, hy_nn, hy_supp, hy_eq, hy_le⟩ := (Finset.mem_filter.mp hS₀_mem).2
  have hy_pos : ∀ i ∈ S₀, 0 < y i := fun i hi ↦ by
    refine lt_of_le_of_ne (hy_nn i) (Ne.symm fun h0 ↦ ?_)
    have hmem' : S₀.erase i ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), y, hy_nn, fun j hj ↦ by
        rcases eq_or_ne j i with rfl | hne_ji
        · exact h0
        · exact hy_supp j fun hjS ↦ hj (Finset.mem_erase.mpr ⟨hne_ji, hjS⟩), hy_eq, hy_le⟩
    have hcard := hS₀_min (S₀.erase i) hmem'
    have hlt := Finset.card_erase_lt_of_mem hi
    omega
  have hy_dot_eq : y ⬝ᵥ ratVec d = ratVec c ⬝ᵥ v₀ := by
    have hcv : ratVec c ⬝ᵥ v₀ = y ⬝ᵥ (ratMat C *ᵥ v₀) := by
      rw [← hy_eq, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    have hle' : y ⬝ᵥ (ratMat C *ᵥ v₀) ≤ y ⬝ᵥ ratVec d :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv₀_P i) (hy_nn i)
    linarith
  have hv₀_tight : ∀ i ∈ S₀, (ratMat C *ᵥ v₀) i = ratVec d i := by
    intro i hi
    by_contra hne_i
    have hlt_i : (ratMat C *ᵥ v₀) i < ratVec d i := lt_of_le_of_ne (hv₀_P i) hne_i
    have hlt_term : y i * (ratMat C *ᵥ v₀) i < y i * ratVec d i :=
      mul_lt_mul_of_pos_left hlt_i (hy_pos i hi)
    have hsum_lt : y ⬝ᵥ (ratMat C *ᵥ v₀) < y ⬝ᵥ ratVec d :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hv₀_P j) (hy_nn j))
        ⟨i, Finset.mem_univ i, hlt_term⟩
    have hcv : ratVec c ⬝ᵥ v₀ = y ⬝ᵥ (ratMat C *ᵥ v₀) := by
      rw [← hy_eq, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    linarith
  let k : ℕ := S₀.card
  let eS : Fin k ≃o S₀ := S₀.orderIsoOfFin rfl
  let f : Fin k ↪ Fin m := ⟨fun r ↦ (eS r).1, fun _ _ h ↦ eS.injective (Subtype.ext h)⟩
  have hli_rows : LinearIndependent ℝ (fun r : Fin k ↦ (ratMat C) (f r)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    by_contra hne_α
    push Not at hne_α
    obtain ⟨r₀, hr₀⟩ := hne_α
    have hex_pos : ∃ (β : Fin k → ℝ),
        (∑ r : Fin k, β r • (ratMat C) (f r) = 0) ∧ ∃ r₁ : Fin k, 0 < β r₁ := by
      rcases lt_or_gt_of_ne hr₀ with hlt | hgt
      · refine ⟨-α, ?_, r₀, neg_pos.mpr hlt⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hα, neg_zero]
      · exact ⟨α, hα, r₀, hgt⟩
    obtain ⟨β, hβ_sum, r₁, hr₁_pos⟩ := hex_pos
    let Pos : Finset (Fin k) := Finset.univ.filter fun r ↦ 0 < β r
    have hPos_ne : Pos.Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁_pos⟩⟩
    let t : ℝ := Pos.inf' hPos_ne fun r ↦ y (f r) / β r
    have ht_pos : 0 < t := by
      obtain ⟨r_min, hr_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hPos_ne fun r ↦ y (f r) / β r
      change 0 < Pos.inf' hPos_ne fun r ↦ y (f r) / β r
      rw [hmin_eq]
      exact div_pos (hy_pos (f r_min) (eS r_min).2) (Finset.mem_filter.mp hr_min).2
    obtain ⟨r_hit, hr_hit, hhit_eq⟩ := Finset.exists_mem_eq_inf' hPos_ne fun r ↦ y (f r) / β r
    have hβ_hit_pos : 0 < β r_hit := (Finset.mem_filter.mp hr_hit).2
    have hy_hit_zero : y (f r_hit) - t * β r_hit = 0 := by
      have ht_eq : t = y (f r_hit) / β r_hit := hhit_eq
      rw [ht_eq, div_mul_cancel₀ _ hβ_hit_pos.ne']
      ring
    let y' : Fin m → ℝ := fun i ↦
      if hi : i ∈ S₀ then y i - t * β (eS.symm ⟨i, hi⟩) else 0
    have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
      dsimp only [y']
      split_ifs with hi
      · set r := eS.symm ⟨i, hi⟩
        have hfr : f r = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
        rw [← hfr]
        by_cases hr : 0 < β r
        · have ht_le : t ≤ y (f r) / β r :=
            Finset.inf'_le (fun s ↦ y (f s) / β s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
          have hmul : t * β r ≤ y (f r) := (le_div_iff₀ hr).mp ht_le
          linarith
        · push Not at hr
          have hnn : 0 ≤ -(t * β r) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hr)
          linarith [hy_nn (f r)]
      · exact le_rfl
    have hy'_supp : ∀ i ∉ S₀.erase (f r_hit), y' i = 0 := fun i hi ↦ by
      dsimp only [y']
      split_ifs with hiS
      · have heq : i = f r_hit := by
          by_contra hne_i; exact hi (Finset.mem_erase.mpr ⟨hne_i, hiS⟩)
        have hr_eq : eS.symm ⟨i, hiS⟩ = r_hit := eS.symm_apply_eq.mpr (Subtype.ext heq)
        rw [hr_eq, heq]; exact hy_hit_zero
      · rfl
    have hsum_β_vec : ∀ j : Fin n, ∑ r : Fin k, β r * ratMat C (f r) j = 0 := fun j ↦ by
      have h := congrFun hβ_sum j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hy'_eq : (ratMat C)ᵀ *ᵥ y' = ratVec c := by
      ext j
      have hsub_sum :
          (∑ i : Fin m, ratMat C i j * y' i) =
            (∑ i : Fin m, ratMat C i j * y i) - t * ∑ r : Fin k, β r * ratMat C (f r) j := by
        have h1 : (∑ i : Fin m, ratMat C i j * y' i) =
            ∑ i ∈ S₀, ratMat C i j * y' i :=
          (Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ by
            simp [y', hi]).symm
        have h2 : (∑ i : Fin m, ratMat C i j * y i) =
            ∑ i ∈ S₀, ratMat C i j * y i :=
          (Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ by
            rw [hy_supp i hi, mul_zero]).symm
        have h3 : (∑ r : Fin k, β r * ratMat C (f r) j) =
            ∑ i ∈ S₀, (if hi : i ∈ S₀ then β (eS.symm ⟨i, hi⟩) * ratMat C i j else 0) := by
          rw [← Finset.sum_coe_sort S₀]
          refine Fintype.sum_equiv eS _ _ fun r ↦ ?_
          have hfr : f r = (eS r).1 := rfl
          rw [hfr]
          split_ifs with hi
          · congr 1; exact congrArg β (eS.symm_apply_apply r).symm
          · exact absurd (eS r).2 hi
        rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [y', hi, ↓reduceDIte]
        ring
      have hyj := congrFun hy_eq j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hyj ⊢
      rw [hsub_sum, hsum_β_vec j, mul_zero, sub_zero, hyj]
    have hsum_β_d : ∑ r : Fin k, β r * ratVec d (f r) = 0 := by
      have h1 : ∑ r : Fin k, β r * ratVec d (f r) =
          ∑ r : Fin k, β r * (ratMat C *ᵥ v₀) (f r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hv₀_tight (f r) (eS r).2]
      rw [h1]
      have h2 : (∑ r : Fin k, β r * (ratMat C *ᵥ v₀) (f r)) =
          (∑ r : Fin k, β r • (ratMat C) (f r)) ⬝ᵥ v₀ := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h2, hβ_sum, zero_dotProduct]
    have hy'_le : y' ⬝ᵥ ratVec d ≤ ratVec c ⬝ᵥ v₀ := by
      have hsub_d : y' ⬝ᵥ ratVec d = y ⬝ᵥ ratVec d - t * ∑ r : Fin k, β r * ratVec d (f r) := by
        have h1 : y' ⬝ᵥ ratVec d = ∑ i ∈ S₀, y' i * ratVec d i :=
          (Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ by simp [y', hi]).symm
        have h2 : y ⬝ᵥ ratVec d = ∑ i ∈ S₀, y i * ratVec d i :=
          (Finset.sum_subset (Finset.subset_univ S₀) fun i _ hi ↦ by
            rw [hy_supp i hi, zero_mul]).symm
        have h3 : (∑ r : Fin k, β r * ratVec d (f r)) =
            ∑ i ∈ S₀, (if hi : i ∈ S₀ then β (eS.symm ⟨i, hi⟩) * ratVec d i else 0) := by
          rw [← Finset.sum_coe_sort S₀]
          refine Fintype.sum_equiv eS _ _ fun r ↦ ?_
          have hfr : f r = (eS r).1 := rfl
          rw [hfr]
          split_ifs with hi
          · congr 1; exact congrArg β (eS.symm_apply_apply r).symm
          · exact absurd (eS r).2 hi
        rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [y', hi, ↓reduceDIte]
        ring
      rw [hsub_d, hsum_β_d, mul_zero, sub_zero]
      exact hy_le
    have hmem' : S₀.erase (f r_hit) ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), y', hy'_nn, hy'_supp, hy'_eq, hy'_le⟩
    have hcard := hS₀_min (S₀.erase (f r_hit)) hmem'
    have hlt : (S₀.erase (f r_hit)).card < S₀.card := Finset.card_erase_lt_of_mem (eS r_hit).2
    omega
  let colVec : Fin n → Fin k → ℝ := fun j r ↦ ratMat C (f r) j
  have hcol_span : Submodule.span ℝ (Set.range colVec) = ⊤ := by
    refine span_eq_top_of_forall_dotProduct_eq_zero colVec fun w hw ↦ ?_
    have hsum : ∑ r : Fin k, w r • (ratMat C) (f r) = 0 := by
      ext j
      have hwj := hw j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwj ⊢
      simpa [colVec, dotProduct, mul_comm] using hwj
    rw [Fintype.linearIndependent_iff] at hli_rows
    exact funext (hli_rows w hsum)
  have himg_col : Set.range colVec = colVec '' (Set.univ ∪ ∅) := by
    rw [Set.union_empty]; exact Set.image_univ.symm
  rw [himg_col] at hcol_span
  obtain ⟨J, _, _, hJli, hJspan⟩ :=
    exists_linearIndepOn_complement_basis colVec (linearIndepOn_empty ℝ colVec) hcol_span
  rw [Set.union_empty] at hJli hJspan
  let Jf : Finset (Fin n) := J.toFinset
  have hJli' : LinearIndependent ℝ (fun j : J ↦ colVec j.1) := hJli.linearIndependent
  have hJspan' : Submodule.span ℝ (Set.range (fun j : J ↦ colVec j.1)) = ⊤ := by
    have himgJ : Set.range (fun j : J ↦ colVec j.1) = colVec '' J := by
      ext y'; simp only [Set.mem_range, Subtype.exists, exists_prop]; rfl
    rwa [himgJ]
  let basJ : Module.Basis J ℝ (Fin k → ℝ) := Module.Basis.mk hJli' hJspan'.ge
  have hcardJ : Jf.card = k := by
    rw [Set.toFinset_card J, ← Module.finrank_eq_card_basis basJ, Module.finrank_fin_fun]
  let g₀ : Fin k ↪o Fin n := Jf.orderEmbOfFin hcardJ
  let g : Fin k ↪ Fin n := g₀.toEmbedding
  have hgrange : ∀ s : Fin k, g s ∈ J := fun s ↦
    (Set.mem_toFinset).mp (by change g₀ s ∈ Jf; exact Jf.orderEmbOfFin_mem hcardJ s)
  let B : Matrix (Fin k) (Fin k) ℚ := (C.submatrix f g)ᵀ
  have hBli : LinearIndependent ℝ (fun s : Fin k ↦ (ratMat B) s) := by
    have heq : (fun s : Fin k ↦ (ratMat B) s) =
        (fun j : J ↦ colVec j.1) ∘ (fun s : Fin k ↦ ⟨g s, hgrange s⟩) := by
      ext s r; simp [B, colVec, Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [heq]
    exact hJli'.comp _ fun _ _ hs ↦ g₀.injective (Subtype.mk.inj hs)
  have hBdetR : (ratMat B).det ≠ 0 := det_ne_zero_of_linearIndependent_rows (ratMat B) hBli
  have hBdet : B.det ≠ 0 := fun h0 ↦
    hBdetR (by rw [det_ratMat, h0, Rat.cast_zero])
  let yStar : Fin k → ℚ := B.det⁻¹ • B.cramer (c ∘ g)
  let yS : Fin k → ℝ := fun r ↦ y (f r)
  have hByS : ratMat B *ᵥ yS = ratVec (c ∘ g) := by
    ext s
    have hcs := congrFun hy_eq (g s)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ratVec_apply] at hcs ⊢
    have hsub_s : (∑ r : Fin k, ratMat B s r * yS r) = ∑ i : Fin m, ratMat C i (g s) * y i := by
      have heq_f : ∀ r : Fin k, ratMat B s r * yS r = ratMat C (f r) (g s) * y (f r) := fun r ↦ by
        simp [B, yS, Matrix.submatrix_apply]
      simp_rw [heq_f]
      exact sum_sub_eq_sum S₀ eS (fun i : Fin m ↦ ratMat C i (g s) * y i) fun i hi ↦ by
        rw [hy_supp i hi, mul_zero]
    exact hsub_s.trans hcs
  have hyStar_cast : ratVec yStar = yS := by
    have hByStar : ratMat B *ᵥ ratVec yStar = ratVec (c ∘ g) := by
      have hBmul : B *ᵥ yStar = c ∘ g := by
        have hcram : yStar = B.det⁻¹ • (B.adjugate *ᵥ (c ∘ g)) := by
          simp [yStar, Matrix.cramer_eq_adjugate_mulVec]
        rw [hcram, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hBdet, one_smul]
      ext s
      have hs := congrArg (Rat.cast : ℚ → ℝ) (congrFun hBmul s)
      simpa [Matrix.mulVec, dotProduct, ratMat_apply, ratVec_apply] using hs
    have hdiff : ratMat B *ᵥ (ratVec yStar - yS) = 0 := by
      rw [Matrix.mulVec_sub, hByStar, hByS, sub_self]
    have hker0 : ratVec yStar - yS = 0 := by
      have hmul_adj : (ratMat B).adjugate *ᵥ (ratMat B *ᵥ (ratVec yStar - yS)) = 0 := by
        rw [hdiff, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        at hmul_adj
      exact smul_eq_zero.mp hmul_adj |>.resolve_left hBdetR
    exact sub_eq_zero.mp hker0
  have hcdot_eq_y : ((c ⬝ᵥ xStar : ℚ) : ℝ) = (((d ∘ f) ⬝ᵥ yStar : ℚ) : ℝ) := by
    have h1 : ((c ⬝ᵥ xStar : ℚ) : ℝ) = ratVec c ⬝ᵥ v₀ := by
      rw [← hxStar_cast]; simp [dotProduct]
    have h2 : y ⬝ᵥ ratVec d = (((d ∘ f) ⬝ᵥ yStar : ℚ) : ℝ) := by
      have heq_f := sum_sub_eq_sum S₀ eS (fun i : Fin m ↦ y i * ratVec d i) fun i hi ↦ by
        rw [hy_supp i hi, zero_mul]
      rw [dotProduct, ← heq_f]
      simp only [dotProduct, Function.comp_apply, Rat.cast_sum, Rat.cast_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hyr := congrFun hyStar_cast r
      simp only [ratVec_apply, yS] at hyr
      change (yStar r : ℝ) = y ↑(eS r) at hyr
      rw [← hyr, mul_comm]; rfl
    linarith [hy_dot_eq]
  have hcdot_rat : c ⬝ᵥ xStar = (d ∘ f) ⬝ᵥ yStar := Rat.cast_injective hcdot_eq_y
  have hbit_cramer := cramer_dot_bitSize_le B hBdet (c ∘ g) (d ∘ f)
  have hSB_le : ∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j) ≤
      ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (C i j) := by
    have h1 : ∑ i : Fin k, ∑ j : Fin k, bitSizeRat (B i j) =
        ∑ r : Fin k, ∑ s : Fin k, bitSizeRat (C (f r) (g s)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ rfl
    rw [h1]
    calc ∑ r : Fin k, ∑ s : Fin k, bitSizeRat (C (f r) (g s))
        ≤ ∑ r : Fin k, ∑ j : Fin n, bitSizeRat (C (f r) j) := Finset.sum_le_sum fun r _ ↦ by
          rw [← Finset.sum_map (Finset.univ : Finset (Fin k)) g (fun j ↦ bitSizeRat (C (f r) j))]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Nat.zero_le _)
      _ = ∑ i ∈ (Finset.univ : Finset (Fin k)).map f, ∑ j : Fin n, bitSizeRat (C i j) := by
          rw [Finset.sum_map]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (C i j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  have hSu_le : ∑ s : Fin k, bitSizeRat ((c ∘ g) s) ≤ ∑ j : Fin n, bitSizeRat (c j) := by
    have hmap : ∑ s : Fin k, bitSizeRat (c (g s)) =
        ∑ j ∈ (Finset.univ : Finset (Fin k)).map g, bitSizeRat (c j) := by rw [Finset.sum_map]
    rw [show (∑ s : Fin k, bitSizeRat ((c ∘ g) s)) = ∑ s : Fin k, bitSizeRat (c (g s)) from rfl,
      hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  have hSv_le : ∑ r : Fin k, bitSizeRat ((d ∘ f) r) ≤ ∑ i : Fin m, bitSizeRat (d i) := by
    have hmap : ∑ r : Fin k, bitSizeRat (d (f r)) =
        ∑ i ∈ (Finset.univ : Finset (Fin k)).map f, bitSizeRat (d i) := by rw [Finset.sum_map]
    rw [show (∑ r : Fin k, bitSizeRat ((d ∘ f) r)) = ∑ r : Fin k, bitSizeRat (d (f r)) from rfl,
      hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  refine ⟨xStar, hxStar_cast.symm ▸ hv₀_P, fun x hx ↦ ?_, ?_⟩
  · calc ratVec c ⬝ᵥ x ≤ ratVec c ⬝ᵥ v₀ := hv₀_max x hx
      _ = ((c ⬝ᵥ xStar : ℚ) : ℝ) := by rw [← hxStar_cast]; simp [dotProduct]
  · rw [hcdot_rat]
    change bitSizeRat ((d ∘ f) ⬝ᵥ yStar) ≤ _ at hbit_cramer
    omega

/-- Lemma 28, part 1: For a nonempty rational polyhedron `Cx ≤ d` in `ℝⁿ` (`n ≥ 1`) where
`c · x` is bounded above, maximizing `c · x` attains its optimum at a rational point `x*` with
`⟨c · x*⟩ ≤ 4(⟨C, d⟩ + ⟨c⟩)`. -/
theorem lp_max_bitSize_le {m n : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin m) (Fin n) ℚ) (d : Fin m → ℚ) (c : Fin n → ℚ)
    (hne : ((ratMat C).halfspacePolyhedron (ratVec d)).Nonempty)
    (hbddAbove :
      BddAbove ((fun x ↦ ratVec c ⬝ᵥ x) '' ((ratMat C).halfspacePolyhedron (ratVec d)))) :
    ∃ xStar : Fin n → ℚ,
      ratVec xStar ∈ (ratMat C).halfspacePolyhedron (ratVec d) ∧
      (∀ x ∈ (ratMat C).halfspacePolyhedron (ratVec d),
        ratVec c ⬝ᵥ x ≤ ((c ⬝ᵥ xStar : ℚ) : ℝ)) ∧
      bitSizeRat (c ⬝ᵥ xStar) ≤ 4 * (bitSizeMat C + bitSizeVec d + bitSizeVec c) := by
  obtain ⟨xStar, hx_mem, hx_max, hx_bit⟩ := lp_max_bitSize_le_raw C d c hne hbddAbove
  have hC : ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (C i j) ≤ bitSizeMat C := by
    rw [bitSizeMat_eq]; omega
  have hd : ∑ i : Fin m, bitSizeRat (d i) ≤ bitSizeVec d := by rw [bitSizeVec_eq]; omega
  have hc : ∑ j : Fin n, bitSizeRat (c j) ≤ bitSizeVec c := by rw [bitSizeVec_eq]; omega
  have hbit_c : 3 ≤ bitSizeVec c := by
    rw [bitSizeVec_eq]
    have h0 : 2 ≤ bitSizeRat (c ⟨0, hn⟩) := bitSizeRat_ge_two _
    have hle : bitSizeRat (c ⟨0, hn⟩) ≤ ∑ j : Fin n, bitSizeRat (c j) :=
      Finset.single_le_sum (f := fun j ↦ bitSizeRat (c j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    omega
  exact ⟨xStar, hx_mem, hx_max, by omega⟩

/-- Corollary of Lemma 28 part 1: Every bounded rational polytope `K = {x : Cx ≤ d}` satisfies
`K ⊆ R • B₁ⁿ` for `R = 2 ^ (4 * (⟨C, d⟩ + 2n))`. -/
theorem rational_polytope_l1Ball_subset {m n : ℕ}
    (C : Matrix (Fin m) (Fin n) ℚ) (d : Fin m → ℚ)
    (hbdd : Bornology.IsBounded ((ratMat C).halfspacePolyhedron (ratVec d))) :
    (ratMat C).halfspacePolyhedron (ratVec d) ⊆
      l1Ball ((2 : ℝ) ^ (4 * (bitSizeMat C + bitSizeVec d + 2 * n))) := by
  intro x hx
  rw [mem_l1Ball_iff]
  rcases eq_or_ne n 0 with rfl | hn_ne
  · rw [l1Norm_eq]; simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
  have hne : ((ratMat C).halfspacePolyhedron (ratVec d)).Nonempty := ⟨x, hx⟩
  have hm : n + 1 ≤ m := halfspacePolyhedron_nonempty_bounded_card_rows hne hbdd hn
  let c : Fin n → ℚ := fun i ↦ if 0 ≤ x i then 1 else -1
  have hKc : IsCompact ((ratMat C).halfspacePolyhedron (ratVec d)) :=
    Metric.isCompact_of_isClosed_isBounded (Matrix.isClosed_halfspacePolyhedron _ _) hbdd
  have hcont_c : Continuous (fun y : Fin n → ℝ ↦ ratVec c ⬝ᵥ y) := by
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun y : Fin n → ℝ ↦ ∑ i ∈ s, ratVec c i * y i) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hfn : (fun y : Fin n → ℝ ↦ ∑ i ∈ insert a s, ratVec c i * y i) =
            fun y ↦ ratVec c a * y a + ∑ i ∈ s, ratVec c i * y i := by
          ext y; exact Finset.sum_insert ha
        rw [hfn]
        exact (continuous_const.mul (continuous_apply a)).add ih
    simpa [dotProduct] using hsum Finset.univ
  have hbddAbove :
      BddAbove ((fun y ↦ ratVec c ⬝ᵥ y) '' ((ratMat C).halfspacePolyhedron (ratVec d))) :=
    (hKc.image hcont_c).bddAbove
  obtain ⟨xStar, _, hx_max, hx_bit⟩ := lp_max_bitSize_le_raw C d c hne hbddAbove
  have hc_sum : ∑ j : Fin n, bitSizeRat (c j) = 3 * n := by
    have hterm (j : Fin n) : bitSizeRat (c j) = 3 := by dsimp [c]; split_ifs <;> simp
    simp [hterm]; ring
  have hmn_ge : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega : 2 ≤ m)
  have hS_C : ∑ i : Fin m, ∑ j : Fin n, bitSizeRat (C i j) + 2 * n ≤ bitSizeMat C := by
    rw [bitSizeMat_eq]; omega
  have hS_d : ∑ i : Fin m, bitSizeRat (d i) + 2 ≤ bitSizeVec d := by rw [bitSizeVec_eq]; omega
  have hbit_final : bitSizeRat (c ⬝ᵥ xStar) ≤ 4 * (bitSizeMat C + bitSizeVec d + 2 * n) := by
    rw [hc_sum] at hx_bit; omega
  have hl1_eq : l1Norm x = ratVec c ⬝ᵥ x := by
    rw [l1Norm_eq]; simp only [dotProduct, ratVec_apply, c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  calc l1Norm x = ratVec c ⬝ᵥ x := hl1_eq
    _ ≤ ((c ⬝ᵥ xStar : ℚ) : ℝ) := hx_max x hx
    _ ≤ |((c ⬝ᵥ xStar : ℚ) : ℝ)| := le_abs_self _
    _ ≤ (2 : ℝ) ^ bitSizeRat (c ⬝ᵥ xStar) := abs_rat_le_two_pow_bitSizeRat _
    _ ≤ (2 : ℝ) ^ (4 * (bitSizeMat C + bitSizeVec d + 2 * n)) :=
        pow_le_pow_right₀ (by norm_num) hbit_final


end

end Papers.lipics_ccc_2020_34
