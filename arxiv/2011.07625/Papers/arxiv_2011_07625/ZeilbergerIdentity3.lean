module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalosh B. Ekhad and Doron Zeilberger, "Two Quick Proofs of a Catalan Lemma Needed by Lisa
Sauermann and Yuval Wigderson", arXiv:2011.07625v1 (2020-11-15), https://arxiv.org/abs/2011.07625.
Original paper copyright (c) 2020 Shalosh B. Ekhad and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof 1 of Identity `(3)` via Ekhad's Zeilberger Recurrence

This module formalizes Shalosh B. Ekhad's Proof 1 of Identity `(3)` from Ekhad and Zeilberger,
*Two Quick Proofs of a Catalan Lemma Needed by Lisa Sauermann and Yuval Wigderson*
(`arXiv:2011.07625v1`, 2020-11-15):

1. Working symbolically in `RatFunc ℚ` with indeterminate `Polynomial.X` standing for `l`, the
   divided ratio `f(m) = sbeRatioRatFunc m` has a nonzero denominator
   (`ringChoose_poly_X_sub_ne_zero`).
2. Using an explicit Zeilberger creative-telescoping certificate (`sbeZCertRatFunc`),
   `sbeRatioRatFunc_rec` proves `-(m + 1) * f(m) + (m + 2) * f(m + 1) = 1` directly without
   appealing to generating functions.
3. Induction from `f(1) = 1` yields `sbeRatioRatFunc_eq_one_of_rec`, clearing denominators gives
   Identity `(3)` in `Polynomial ℚ` (`catalan_choose_identity3_poly_of_rec`), `ℤ`
   (`catalan_choose_identity3_int_of_rec`), and `ℕ` (`catalan_choose_identity3_nat_of_rec`), and
   specialization to integer `l` with nonvanishing denominator yields `sbeRatio_eq_one_of_ne_zero`
   and `sbeRatio_rec`.

## Main declarations

- `Papers.«arxiv-2011.07625».ringChoose_poly_X_sub_ne_zero`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_def`,
  `Papers.«arxiv-2011.07625».sbeSummandRatFunc`,
  `Papers.«arxiv-2011.07625».sbeZCertRatFunc`,
  `Papers.«arxiv-2011.07625».sbeZCertRatFunc_succ_sub`.
- `Papers.«arxiv-2011.07625».sbeRatioRatFunc_one`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_zero`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_rec`,
  `Papers.«arxiv-2011.07625».eq_one_of_sbe_rec`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_eq_one_of_rec`.
- `Papers.«arxiv-2011.07625».catalan_choose_identity3_poly_of_rec`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_int_of_rec`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_nat_of_rec`.
- `Papers.«arxiv-2011.07625».sbeRatio`, `Papers.«arxiv-2011.07625».sbeRatio_def`,
  `Papers.«arxiv-2011.07625».sbeRatio_eq_one_of_ne_zero`,
  `Papers.«arxiv-2011.07625».sbeRatio_self`,
  `Papers.«arxiv-2011.07625».sbeRatio_eq_one_of_two_mul_add_one_le`,
  `Papers.«arxiv-2011.07625».sbeRatio_rec`.

## Source correspondence

- `main.tex` lines 100–119 (Identity `(3)` and Proof 1 by SBE):
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc`,
  `Papers.«arxiv-2011.07625».sbeZCertRatFunc`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_one`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_rec`,
  `Papers.«arxiv-2011.07625».sbeRatioRatFunc_eq_one_of_rec`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_poly_of_rec`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_int_of_rec`,
  `Papers.«arxiv-2011.07625».catalan_choose_identity3_nat_of_rec`,
  `Papers.«arxiv-2011.07625».sbeRatio`,
  `Papers.«arxiv-2011.07625».sbeRatio_eq_one_of_ne_zero`,
  `Papers.«arxiv-2011.07625».sbeRatio_rec`.
-/

@[expose] public section

namespace Papers.arxiv_2011_07625

private lemma catalan_succ_mul_poly (i : ℕ) :
    ((i : Polynomial ℚ) + 2) * (catalan (i + 1) : Polynomial ℚ) =
      2 * (2 * (i : Polynomial ℚ) + 1) * (catalan i : Polynomial ℚ) := by
  have hnat : (i + 1) * ((i + 2) * catalan (i + 1)) =
      (i + 1) * (2 * (2 * i + 1) * catalan i) := by
    calc
      (i + 1) * ((i + 2) * catalan (i + 1))
          = (i + 1) * (i + 1).centralBinom := by
            rw [succ_mul_catalan_eq_centralBinom (i + 1)]
      _ = 2 * (2 * i + 1) * i.centralBinom := Nat.succ_mul_centralBinom_succ i
      _ = 2 * (2 * i + 1) * ((i + 1) * catalan i) := by
            rw [succ_mul_catalan_eq_centralBinom i]
      _ = (i + 1) * (2 * (2 * i + 1) * catalan i) := by ring
  have hcancel : (i + 2) * catalan (i + 1) = 2 * (2 * i + 1) * catalan i :=
    Nat.mul_left_cancel (Nat.succ_pos i) hnat
  exact_mod_cast hcancel

attribute [local instance] BinomialRing.toHasUniqueDiv in
private lemma natCast_succ_mul_ringChoose_succ {R : Type*} [CommRing R] [BinomialRing R]
    (a : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * Ring.choose a (n + 1) = (a - (n : R)) * Ring.choose a n := by
  apply (nsmul_right_inj (Nat.factorial_ne_zero n)).mp
  calc
    n.factorial • (((n + 1 : ℕ) : R) * Ring.choose a (n + 1))
        = (n.factorial * (n + 1)) • Ring.choose a (n + 1) := by
          rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    _ = (n + 1).factorial • Ring.choose a (n + 1) := by
          rw [Nat.factorial_succ, mul_comm]
    _ = (descPochhammer ℤ (n + 1)).smeval a :=
          (Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)).symm
    _ = (descPochhammer ℤ n).smeval a * (a - (n : R)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
            npow_one, npow_zero, nsmul_one]
    _ = (n.factorial • Ring.choose a n) * (a - (n : R)) := by
          rw [Ring.descPochhammer_eq_factorial_smul_choose]
    _ = n.factorial • ((a - (n : R)) * Ring.choose a n) := by
          rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc, mul_comm (Ring.choose a n) _]

private lemma natCast_succ_mul_ringChoose_add_one_succ {R : Type*} [CommRing R] [BinomialRing R]
    (a : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * Ring.choose (a + 1) (n + 1) = (a + 1) * Ring.choose a n := by
  calc
    ((n + 1 : ℕ) : R) * Ring.choose (a + 1) (n + 1)
        = ((n + 1 : ℕ) : R) * (Ring.choose a n + Ring.choose a (n + 1)) := by
          rw [Ring.choose_succ_succ]
    _ = ((n + 1 : ℕ) : R) * Ring.choose a n + ((n + 1 : ℕ) : R) * Ring.choose a (n + 1) := by
          ring
    _ = ((n + 1 : ℕ) : R) * Ring.choose a n + (a - (n : R)) * Ring.choose a n := by
          rw [natCast_succ_mul_ringChoose_succ a n]
    _ = (a + 1) * Ring.choose a n := by
          push_cast
          ring

private lemma sub_mul_ringChoose_add_one {R : Type*} [CommRing R] [BinomialRing R]
    (a : R) (n : ℕ) :
    (a + 1 - (n : R)) * Ring.choose (a + 1) n = (a + 1) * Ring.choose a n := by
  calc
    (a + 1 - (n : R)) * Ring.choose (a + 1) n
        = ((n + 1 : ℕ) : R) * Ring.choose (a + 1) (n + 1) :=
          (natCast_succ_mul_ringChoose_succ (a + 1) n).symm
    _ = (a + 1) * Ring.choose a n :=
          natCast_succ_mul_ringChoose_add_one_succ a n

/-- Nonvanishing of `Ring.choose (Polynomial.X - Polynomial.C r) m` in `Polynomial ℚ`. -/
theorem ringChoose_poly_X_sub_ne_zero (r : ℚ) (m : ℕ) :
    Ring.choose (Polynomial.X - Polynomial.C r) m ≠ 0 := by
  intro hzero
  have heval := congrArg (Polynomial.evalRingHom (r + m)) hzero
  rw [map_zero, Ring.map_choose, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one] at heval
  exact one_ne_zero heval

private lemma poly_X_sub_nat_ne_zero (m : ℕ) :
    Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m ≠ 0 := by
  have h := ringChoose_poly_X_sub_ne_zero ((m + 1 : ℕ) : ℚ) m
  have heq : Polynomial.X - (m : Polynomial ℚ) - 1 =
      Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring
  rwa [heq]

private lemma ratFunc_X_sub_C_ne_zero (r : ℚ) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - Polynomial.C r) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero r)

/-- Symbolic Ekhad–Zeilberger divided ratio `f(m)` in `RatFunc ℚ`, with indeterminate
`Polynomial.X` standing for `l`. -/
noncomputable def sbeRatioRatFunc (m : ℕ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (∑ k ∈ Finset.range (m + 1),
        (-1 : Polynomial ℚ) ^ k *
          Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
          (catalan k : Polynomial ℚ)) /
    algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m)

/-- Unfolding lemma for `sbeRatioRatFunc`. -/
theorem sbeRatioRatFunc_def (m : ℕ) :
    sbeRatioRatFunc m =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (∑ k ∈ Finset.range (m + 1),
            (-1 : Polynomial ℚ) ^ k *
              Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
              (catalan k : Polynomial ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m) :=
  rfl

/-- The `k`-th summand of `sbeRatioRatFunc m` in `RatFunc ℚ`, extended by `0` for `k > m`. -/
noncomputable def sbeSummandRatFunc (m k : ℕ) : RatFunc ℚ :=
  if k ≤ m then
    algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((-1 : Polynomial ℚ) ^ k *
          Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
          (catalan k : Polynomial ℚ)) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m)
  else 0

/-- Unfolding lemma for `sbeSummandRatFunc`. -/
theorem sbeSummandRatFunc_def (m k : ℕ) :
    sbeSummandRatFunc m k =
      if k ≤ m then
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
            ((-1 : Polynomial ℚ) ^ k *
              Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
              (catalan k : Polynomial ℚ)) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ)
            (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m)
      else 0 :=
  rfl

/-- Expressing `sbeRatioRatFunc m` as the finite sum of `sbeSummandRatFunc m k` over
`k ∈ Finset.range (m + 1)`. -/
theorem sbeRatioRatFunc_eq_sum (m : ℕ) :
    sbeRatioRatFunc m = ∑ k ∈ Finset.range (m + 1), sbeSummandRatFunc m k := by
  rw [sbeRatioRatFunc_def, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [sbeSummandRatFunc_def, ite_eq_left hkm, div_eq_mul_inv]

/-- Explicit Zeilberger creative-telescoping certificate for `sbeRatioRatFunc`:
`G(m, k) = -((k + 1)(X - 2m - 2 + k) / (X - m - 1)) * sbeSummandRatFunc (m + 1) k`. -/
noncomputable def sbeZCertRatFunc (m k : ℕ) : RatFunc ℚ :=
  if k ≤ m + 1 then
    -(algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (((k : Polynomial ℚ) + 1) *
            (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + (k : Polynomial ℚ))) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.X - (m : Polynomial ℚ) - 1)) *
      sbeSummandRatFunc (m + 1) k
  else 0

/-- Unfolding lemma for `sbeZCertRatFunc`. -/
theorem sbeZCertRatFunc_def (m k : ℕ) :
    sbeZCertRatFunc m k =
      if k ≤ m + 1 then
        -(algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (((k : Polynomial ℚ) + 1) *
                (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + (k : Polynomial ℚ))) /
            algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (Polynomial.X - (m : Polynomial ℚ) - 1)) *
          sbeSummandRatFunc (m + 1) k
      else 0 :=
  rfl

/-- Boundary value of the Zeilberger certificate at `k = 0`: `sbeZCertRatFunc m 0 = -1`. -/
@[simp]
theorem sbeZCertRatFunc_zero (m : ℕ) : sbeZCertRatFunc m 0 = -1 := by
  rw [sbeZCertRatFunc_def, ite_eq_left (Nat.zero_le (m + 1)), sbeSummandRatFunc_def,
    ite_eq_left (Nat.zero_le (m + 1))]
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have h1 : Ring.choose
      (Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ) + ((0 : ℕ) : Polynomial ℚ))
      (m + 1 - 0) =
      Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) (m + 1) := by
    congr 1; push_cast; ring
  have h2 : Ring.choose (Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ) - 1) (m + 1) =
      Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1) := by
    congr 1; push_cast; ring
  let D0 : Polynomial ℚ := Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) m
  have ha : ((m + 1 : ℕ) : Polynomial ℚ) *
      Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) (m + 1) =
      (Polynomial.X - (m : Polynomial ℚ) - 1) * D0 := by
    have h := natCast_succ_mul_ringChoose_add_one_succ (Polynomial.X - (m : Polynomial ℚ) - 2) m
    have hs1 : Polynomial.X - (m : Polynomial ℚ) - 2 + 1 =
        Polynomial.X - (m : Polynomial ℚ) - 1 := by ring
    rwa [hs1] at h
  have hb : ((m + 1 : ℕ) : Polynomial ℚ) *
      Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1) =
      (Polynomial.X - 2 * (m : Polynomial ℚ) - 2) * D0 := by
    have h := natCast_succ_mul_ringChoose_succ (Polynomial.X - (m : Polynomial ℚ) - 2) m
    have hs : Polynomial.X - (m : Polynomial ℚ) - 2 - (m : Polynomial ℚ) =
        Polynomial.X - 2 * (m : Polynomial ℚ) - 2 := by ring
    rwa [hs] at h
  have hxm1 : ι (Polynomial.X - (m : Polynomial ℚ) - 1) ≠ 0 := by
    rw [show Polynomial.X - (m : Polynomial ℚ) - 1 =
        Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℚ) by
      rw [Polynomial.C_eq_natCast]; push_cast; ring]
    exact ratFunc_X_sub_C_ne_zero _
  have hxm2 : ι (Polynomial.X - 2 * (m : Polynomial ℚ) - 2) ≠ 0 := by
    rw [show Polynomial.X - 2 * (m : Polynomial ℚ) - 2 =
        Polynomial.X - Polynomial.C (2 * (m : ℚ) + 2) by
      rw [map_add, map_mul, map_ofNat, Polynomial.C_eq_natCast]; ring]
    exact ratFunc_X_sub_C_ne_zero _
  have hm1 : ι ((m + 1 : ℕ) : Polynomial ℚ) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    exact_mod_cast Nat.succ_ne_zero m
  have ha' : ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) (m + 1)) =
      ι ((Polynomial.X - (m : Polynomial ℚ) - 1) * D0) /
        ι ((m + 1 : ℕ) : Polynomial ℚ) := by
    apply eq_div_of_mul_eq hm1
    rw [mul_comm, ← map_mul, ha]
  have hb' : ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1)) =
      ι ((Polynomial.X - 2 * (m : Polynomial ℚ) - 2) * D0) /
        ι ((m + 1 : ℕ) : Polynomial ℚ) := by
    apply eq_div_of_mul_eq hm1
    rw [mul_comm, ← map_mul, hb]
  have hD0 : ι D0 ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    dsimp only [D0]
    rw [show Polynomial.X - (m : Polynomial ℚ) - 2 =
        Polynomial.X - Polynomial.C ((m : ℚ) + 2) by
      rw [map_add, map_ofNat, Polynomial.C_eq_natCast]; ring]
    exact ringChoose_poly_X_sub_ne_zero _ m
  rw [h1, h2]
  simp only [pow_zero, one_mul, catalan_zero, Nat.cast_one, mul_one, Nat.cast_zero, zero_add,
    add_zero]
  change -(ι (Polynomial.X - 2 * (m : Polynomial ℚ) - 2) /
      ι (Polynomial.X - (m : Polynomial ℚ) - 1)) *
      (ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) (m + 1)) /
        ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1))) = -1
  rw [ha', hb', map_mul, map_mul]
  field_simp

/-- Vanishing of the Zeilberger certificate at `k = m + 2`. -/
@[simp]
theorem sbeZCertRatFunc_add_two (m : ℕ) : sbeZCertRatFunc m (m + 2) = 0 := by
  rw [sbeZCertRatFunc_def, ite_eq_right (by omega)]

/-- Telescoping step identity for `sbeZCertRatFunc` over `0 ≤ k ≤ m + 1`:
`G(m, k + 1) - G(m, k) = -(m + 1) * F(m, k) + (m + 2) * F(m + 1, k)`. -/
theorem sbeZCertRatFunc_succ_sub {m k : ℕ} (hk : k ≤ m + 1) :
    sbeZCertRatFunc m (k + 1) - sbeZCertRatFunc m k =
      -((m : RatFunc ℚ) + 1) * sbeSummandRatFunc m k +
        ((m : RatFunc ℚ) + 2) * sbeSummandRatFunc (m + 1) k := by
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [sbeZCertRatFunc_add_two, sbeZCertRatFunc_def, ite_eq_left le_rfl,
      sbeSummandRatFunc_def m (m + 1), ite_eq_right (Nat.not_succ_le_self m),
      mul_zero, zero_add, zero_sub]
    have hfac : (((m + 1 : ℕ) : Polynomial ℚ) + 1) *
        (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + ((m + 1 : ℕ) : Polynomial ℚ)) =
        ((m : Polynomial ℚ) + 2) * (Polynomial.X - (m : Polynomial ℚ) - 1) := by
      push_cast
      ring
    have hxm1 : ι (Polynomial.X - (m : Polynomial ℚ) - 1) ≠ 0 := by
      rw [show Polynomial.X - (m : Polynomial ℚ) - 1 =
          Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℚ) by
        rw [Polynomial.C_eq_natCast]; push_cast; ring]
      exact ratFunc_X_sub_C_ne_zero _
    change -(-(ι ((((m + 1 : ℕ) : Polynomial ℚ) + 1) *
          (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + ((m + 1 : ℕ) : Polynomial ℚ))) /
        ι (Polynomial.X - (m : Polynomial ℚ) - 1)) * sbeSummandRatFunc (m + 1) (m + 1)) =
      ((m : RatFunc ℚ) + 2) * sbeSummandRatFunc (m + 1) (m + 1)
    rw [hfac, map_mul, mul_div_cancel_right₀ _ hxm1]
    simp only [ι, map_add, map_natCast, map_ofNat]
    ring
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp hk_lt
    have hk1 : k + 1 ≤ m + 1 := hk_lt
    rw [sbeZCertRatFunc_def m (k + 1), ite_eq_left hk1, sbeZCertRatFunc_def m k,
      ite_eq_left hk, sbeSummandRatFunc_def (m + 1) (k + 1), ite_eq_left hk1,
      sbeSummandRatFunc_def (m + 1) k, ite_eq_left hk,
      sbeSummandRatFunc_def m k, ite_eq_left hkm]
    let A : Polynomial ℚ := Polynomial.X - (m : Polynomial ℚ) - 1 + (k : Polynomial ℚ)
    let B : Polynomial ℚ := Ring.choose A (m - k)
    let D : Polynomial ℚ := Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) m
    have hA1 : Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ) = A + 1 := by
      dsimp only [A]; ring
    have hA2 : Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ) =
        A + 1 := by
      dsimp only [A]; push_cast; ring
    have hA3 : Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ) + (k : Polynomial ℚ) = A := by
      dsimp only [A]; push_cast; ring
    have hsub1 : m + 1 - (k + 1) = m - k := by omega
    have hsub2 : m + 1 - k = (m - k) + 1 := by omega
    have hden_m1 : Polynomial.X - ((m + 1 : ℕ) : Polynomial ℚ) - 1 =
        Polynomial.X - (m : Polynomial ℚ) - 2 := by
      push_cast; ring
    have hB1 := sub_mul_ringChoose_add_one A (m - k)
    have hB2 := natCast_succ_mul_ringChoose_succ A (m - k)
    have hD1 : (Polynomial.X - 2 * (m : Polynomial ℚ) - 1) *
        Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m =
        (Polynomial.X - (m : Polynomial ℚ) - 1) * D := by
      have h := sub_mul_ringChoose_add_one (Polynomial.X - (m : Polynomial ℚ) - 2) m
      have hs1 : Polynomial.X - (m : Polynomial ℚ) - 2 + 1 =
          Polynomial.X - (m : Polynomial ℚ) - 1 := by ring
      have hs2 : Polynomial.X - (m : Polynomial ℚ) - 1 - (m : Polynomial ℚ) =
          Polynomial.X - 2 * (m : Polynomial ℚ) - 1 := by ring
      rw [hs1] at h
      rwa [hs2] at h
    have hD2 : ((m + 1 : ℕ) : Polynomial ℚ) *
        Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1) =
        (Polynomial.X - 2 * (m : Polynomial ℚ) - 2) * D := by
      have h := natCast_succ_mul_ringChoose_succ (Polynomial.X - (m : Polynomial ℚ) - 2) m
      have hs : Polynomial.X - (m : Polynomial ℚ) - 2 - (m : Polynomial ℚ) =
          Polynomial.X - 2 * (m : Polynomial ℚ) - 2 := by ring
      rwa [hs] at h
    have hcat := catalan_succ_mul_poly k
    have hmk_cast : ((m - k : ℕ) : Polynomial ℚ) = (m : Polynomial ℚ) - (k : Polynomial ℚ) := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast,
        ← map_sub, Nat.cast_sub hkm]
    have hnz_xm1 : ι (Polynomial.X - (m : Polynomial ℚ) - 1) ≠ 0 := by
      rw [show Polynomial.X - (m : Polynomial ℚ) - 1 =
          Polynomial.X - Polynomial.C ((m : ℚ) + 1) by
        rw [map_add, map_one, Polynomial.C_eq_natCast]; ring]
      exact ratFunc_X_sub_C_ne_zero _
    have hnz_lin1 : ι (A + 1 - ((m - k : ℕ) : Polynomial ℚ)) ≠ 0 := by
      have heq : A + 1 - ((m - k : ℕ) : Polynomial ℚ) =
          Polynomial.X - Polynomial.C (2 * (m : ℚ) - 2 * (k : ℚ)) := by
        dsimp only [A]
        rw [hmk_cast, map_sub, map_mul, map_mul, map_ofNat, Polynomial.C_eq_natCast,
          Polynomial.C_eq_natCast]
        ring
      rw [heq]
      exact ratFunc_X_sub_C_ne_zero _
    have hnz_x2m1 : ι (Polynomial.X - 2 * (m : Polynomial ℚ) - 1) ≠ 0 := by
      rw [show Polynomial.X - 2 * (m : Polynomial ℚ) - 1 =
          Polynomial.X - Polynomial.C (2 * (m : ℚ) + 1) by
        rw [map_add, map_mul, map_ofNat, map_one, Polynomial.C_eq_natCast]; ring]
      exact ratFunc_X_sub_C_ne_zero _
    have hnz_x2m2 : ι (Polynomial.X - 2 * (m : Polynomial ℚ) - 2) ≠ 0 := by
      rw [show Polynomial.X - 2 * (m : Polynomial ℚ) - 2 =
          Polynomial.X - Polynomial.C (2 * (m : ℚ) + 2) by
        rw [map_add, map_mul, map_ofNat, Polynomial.C_eq_natCast]; ring]
      exact ratFunc_X_sub_C_ne_zero _
    have hnz_mk1 : ι ((m - k + 1 : ℕ) : Polynomial ℚ) ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      exact_mod_cast Nat.succ_ne_zero (m - k)
    have hnz_m1 : ι ((m + 1 : ℕ) : Polynomial ℚ) ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      exact_mod_cast Nat.succ_ne_zero m
    have hnz_k2 : ι ((k : Polynomial ℚ) + 2) ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      exact_mod_cast Nat.succ_ne_zero (k + 1)
    have hnz_D : ι D ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      dsimp only [D]
      rw [show Polynomial.X - (m : Polynomial ℚ) - 2 =
          Polynomial.X - Polynomial.C ((m : ℚ) + 2) by
        rw [map_add, map_ofNat, Polynomial.C_eq_natCast]; ring]
      exact ringChoose_poly_X_sub_ne_zero _ m
    have hB1' : ι (Ring.choose (A + 1) (m - k)) =
        ι ((A + 1) * B) / ι (A + 1 - ((m - k : ℕ) : Polynomial ℚ)) :=
      eq_div_of_mul_eq hnz_lin1 (by rw [mul_comm, ← map_mul, hB1])
    have hB2' : ι (Ring.choose A (m - k + 1)) =
        ι ((A - ((m - k : ℕ) : Polynomial ℚ)) * B) / ι ((m - k + 1 : ℕ) : Polynomial ℚ) :=
      eq_div_of_mul_eq hnz_mk1 (by rw [mul_comm, ← map_mul, hB2])
    have hD1' : ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m) =
        ι ((Polynomial.X - (m : Polynomial ℚ) - 1) * D) /
          ι (Polynomial.X - 2 * (m : Polynomial ℚ) - 1) :=
      eq_div_of_mul_eq hnz_x2m1 (by rw [mul_comm, ← map_mul, hD1])
    have hD2' : ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1)) =
        ι ((Polynomial.X - 2 * (m : Polynomial ℚ) - 2) * D) /
          ι ((m + 1 : ℕ) : Polynomial ℚ) :=
      eq_div_of_mul_eq hnz_m1 (by rw [mul_comm, ← map_mul, hD2])
    have hcat' : ι (catalan (k + 1) : Polynomial ℚ) =
        ι (2 * (2 * (k : Polynomial ℚ) + 1) * (catalan k : Polynomial ℚ)) /
          ι ((k : Polynomial ℚ) + 2) :=
      eq_div_of_mul_eq hnz_k2 (by rw [mul_comm, ← map_mul, hcat])
    rw [hA1, hA2, hA3, hsub1, hsub2, hden_m1]
    change -(ι ((((k + 1 : ℕ) : Polynomial ℚ) + 1) *
          (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + ((k + 1 : ℕ) : Polynomial ℚ))) /
        ι (Polynomial.X - (m : Polynomial ℚ) - 1)) *
        (ι ((-1 : Polynomial ℚ) ^ (k + 1) * Ring.choose (A + 1) (m - k) *
          (catalan (k + 1) : Polynomial ℚ)) /
          ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1))) -
      -(ι (((k : Polynomial ℚ) + 1) *
          (Polynomial.X - 2 * (m : Polynomial ℚ) - 2 + (k : Polynomial ℚ))) /
        ι (Polynomial.X - (m : Polynomial ℚ) - 1)) *
        (ι ((-1 : Polynomial ℚ) ^ k * Ring.choose A (m - k + 1) *
          (catalan k : Polynomial ℚ)) /
          ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1))) =
      -((m : RatFunc ℚ) + 1) *
        (ι ((-1 : Polynomial ℚ) ^ k * Ring.choose (A + 1) (m - k) *
          (catalan k : Polynomial ℚ)) /
          ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m)) +
      ((m : RatFunc ℚ) + 2) *
        (ι ((-1 : Polynomial ℚ) ^ k * Ring.choose A (m - k + 1) *
          (catalan k : Polynomial ℚ)) /
          ι (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 2) (m + 1)))
    simp only [map_mul, map_neg, map_pow, map_one, pow_succ]
    rw [hB1', hB2', hD1', hD2', hcat', hmk_cast]
    simp only [ι, map_add, map_sub, map_mul, map_natCast, map_one, map_ofNat] at *
    have hA_val : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) A =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X -
          (m : RatFunc ℚ) - 1 + (k : RatFunc ℚ) := by
      dsimp only [A]
      simp only [map_add, map_sub, map_natCast, map_one]
    have hmk_rf : ((m - k : ℕ) : RatFunc ℚ) = (m : RatFunc ℚ) - (k : RatFunc ℚ) := by
      have : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := by rw [Nat.cast_sub hkm]
      exact_mod_cast this
    have hmk1_rf : ((m - k + 1 : ℕ) : RatFunc ℚ) = (m : RatFunc ℚ) - (k : RatFunc ℚ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, hmk_rf]
    rw [hA_val] at hnz_lin1 ⊢
    rw [hmk_rf] at hnz_lin1
    rw [hmk1_rf] at hnz_mk1 ⊢
    have hlin1_eq : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X - (m : RatFunc ℚ) - 1 +
        (k : RatFunc ℚ) + 1 - ((m : RatFunc ℚ) - (k : RatFunc ℚ)) =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X -
          2 * (m : RatFunc ℚ) + 2 * (k : RatFunc ℚ) := by ring
    have hnz_lin1' : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) Polynomial.X -
        2 * (m : RatFunc ℚ) + 2 * (k : RatFunc ℚ) ≠ 0 := by
      rwa [← hlin1_eq]
    rw [hlin1_eq]
    field_simp
    push_cast
    ring

/-- First-order Zeilberger recurrence satisfied by `sbeRatioRatFunc`, proved directly by
telescoping `sbeZCertRatFunc`: `-(m + 1) * f(m) + (m + 2) * f(m + 1) = 1`. -/
theorem sbeRatioRatFunc_rec (m : ℕ) :
    -((m : RatFunc ℚ) + 1) * sbeRatioRatFunc m +
      ((m : RatFunc ℚ) + 2) * sbeRatioRatFunc (m + 1) = 1 := by
  have htel :
      ∑ k ∈ Finset.range (m + 2),
          (-((m : RatFunc ℚ) + 1) * sbeSummandRatFunc m k +
            ((m : RatFunc ℚ) + 2) * sbeSummandRatFunc (m + 1) k) = 1 := by
    calc
      ∑ k ∈ Finset.range (m + 2),
          (-((m : RatFunc ℚ) + 1) * sbeSummandRatFunc m k +
            ((m : RatFunc ℚ) + 2) * sbeSummandRatFunc (m + 1) k)
          = ∑ k ∈ Finset.range (m + 2),
              (sbeZCertRatFunc m (k + 1) - sbeZCertRatFunc m k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact (sbeZCertRatFunc_succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
      _ = sbeZCertRatFunc m (m + 2) - sbeZCertRatFunc m 0 :=
            Finset.sum_range_sub (sbeZCertRatFunc m) (m + 2)
      _ = 1 := by rw [sbeZCertRatFunc_add_two, sbeZCertRatFunc_zero, zero_sub, neg_neg]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  have hsum_m : ∑ k ∈ Finset.range (m + 2), sbeSummandRatFunc m k = sbeRatioRatFunc m := by
    rw [Finset.sum_range_succ, sbeSummandRatFunc_def, ite_eq_right (by omega), add_zero,
      ← sbeRatioRatFunc_eq_sum]
  have hsum_m1 :
      ∑ k ∈ Finset.range (m + 2), sbeSummandRatFunc (m + 1) k = sbeRatioRatFunc (m + 1) := by
    rw [← sbeRatioRatFunc_eq_sum]
  rwa [hsum_m, hsum_m1] at htel

/-- Direct evaluation of the base case `sbeRatioRatFunc 1 = 1` at `k = 0, 1`. -/
theorem sbeRatioRatFunc_one : sbeRatioRatFunc 1 = 1 := by
  rw [sbeRatioRatFunc_def]
  have hnum : (∑ k ∈ Finset.range (1 + 1),
      (-1 : Polynomial ℚ) ^ k *
        Ring.choose (Polynomial.X - ((1 : ℕ) : Polynomial ℚ) + (k : Polynomial ℚ)) (1 - k) *
        (catalan k : Polynomial ℚ)) = Polynomial.X - 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, tsub_zero, Nat.cast_one,
      Ring.choose_one_right, catalan_zero, mul_one, pow_one, Nat.sub_self,
      Ring.choose_zero_right, catalan_one]
    ring
  have hden : Ring.choose (Polynomial.X - ((1 : ℕ) : Polynomial ℚ) - 1) 1 = Polynomial.X - 2 := by
    rw [Nat.cast_one, Ring.choose_one_right]
    ring
  have hne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - 2) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    rw [← hden]
    exact poly_X_sub_nat_ne_zero 1
  rw [hnum, hden, div_self hne]

/-- Direct evaluation of `sbeRatioRatFunc 0 = 1`. -/
theorem sbeRatioRatFunc_zero : sbeRatioRatFunc 0 = 1 := by
  rw [sbeRatioRatFunc_def]
  simp

/-- Inductive deduction of `f m = 1` over any characteristic-zero field from `f 1 = 1` and
`-(m + 1) * f m + (m + 2) * f (m + 1) = 1`. -/
theorem eq_one_of_sbe_rec {K : Type*} [Field K] [CharZero K] {f : ℕ → K}
    (h1 : f 1 = 1)
    (hrec : ∀ m : ℕ, -((m : K) + 1) * f m + ((m : K) + 2) * f (m + 1) = 1)
    (m : ℕ) : f m = 1 := by
  cases m with
  | zero =>
    have h0 := hrec 0
    simp only [Nat.cast_zero, zero_add, neg_one_mul, h1, mul_one] at h0
    linear_combination -h0
  | succ m =>
    induction m with
    | zero => exact h1
    | succ m ih =>
      have hm := hrec (m + 1)
      rw [ih] at hm
      have hne : ((m : K) + 3) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m + 2)
      apply mul_left_cancel₀ hne
      push_cast at hm
      linear_combination hm

/-- Ekhad's inductive proof of `sbeRatioRatFunc m = 1` from `sbeRatioRatFunc_one` and
`sbeRatioRatFunc_rec`. -/
theorem sbeRatioRatFunc_eq_one_of_rec (m : ℕ) : sbeRatioRatFunc m = 1 :=
  eq_one_of_sbe_rec sbeRatioRatFunc_one sbeRatioRatFunc_rec m

/-- Identity `(3)` in `Polynomial ℚ` deduced directly from `sbeRatioRatFunc_eq_one_of_rec` by
clearing the nonzero polynomial denominator `Ring.choose (X - m - 1) m`. -/
theorem catalan_choose_identity3_poly_of_rec (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : Polynomial ℚ) ^ k *
          Ring.choose (Polynomial.X - (m : Polynomial ℚ) + (k : Polynomial ℚ)) (m - k) *
          (catalan k : Polynomial ℚ) =
        Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m := by
  have h := sbeRatioRatFunc_eq_one_of_rec m
  rw [sbeRatioRatFunc_def] at h
  have hden : algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Ring.choose (Polynomial.X - (m : Polynomial ℚ) - 1) m) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (poly_X_sub_nat_ne_zero m)
  exact RatFunc.algebraMap_injective ℚ ((div_eq_one_iff_eq hden).mp h)

/-- Identity `(3)` over `ℤ` (`Ring.choose`) for all `l : ℤ` and `m : ℕ`, deduced from
`catalan_choose_identity3_poly_of_rec` by specialization at `l`. -/
theorem catalan_choose_identity3_int_of_rec (l : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : ℤ) =
        Ring.choose (l - m - 1) m := by
  have hpoly := congrArg (Polynomial.evalRingHom (l : ℚ))
    (catalan_choose_identity3_poly_of_rec m)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_add, map_sub, map_natCast,
    Ring.map_choose, Polynomial.coe_evalRingHom, Polynomial.eval_X] at hpoly
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hterm : ∀ k : ℕ,
      ((Ring.choose (l - m + k) (m - k) : ℤ) : ℚ) = Ring.choose ((l : ℚ) - m + k) (m - k) := by
    intro k
    change (Int.castRingHom ℚ) (Ring.choose (l - m + k) (m - k)) = _
    rw [Ring.map_choose]
    simp
  have hrhs : ((Ring.choose (l - m - 1) m : ℤ) : ℚ) = Ring.choose ((l : ℚ) - m - 1) m := by
    change (Int.castRingHom ℚ) (Ring.choose (l - m - 1) m) = _
    rw [Ring.map_choose]
    simp
  rw [hrhs, ← hpoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hterm k]

/-- Identity `(3)` over `ℕ` (`Nat.choose`) for `m + 1 ≤ l`, deduced from
`catalan_choose_identity3_int_of_rec`. -/
theorem catalan_choose_identity3_nat_of_rec {l m : ℕ} (hlm : m + 1 ≤ l) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * ((l - m + k).choose (m - k) : ℤ) * (catalan k : ℤ) =
        ((l - m - 1).choose m : ℤ) := by
  have h := catalan_choose_identity3_int_of_rec (l : ℤ) m
  have hrhs : Ring.choose ((l : ℤ) - m - 1) m = ((l - m - 1).choose m : ℤ) := by
    have heq : (l : ℤ) - m - 1 = ((l - m - 1 : ℕ) : ℤ) := by omega
    rw [heq, Ring.choose_natCast]
  rw [hrhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heq : (l : ℤ) - m + k = ((l - m + k : ℕ) : ℤ) := by omega
  rw [heq, Ring.choose_natCast]

/-- Integer-parameter Ekhad–Zeilberger divided ratio `f(m)` in `ℚ`. -/
def sbeRatio (l : ℤ) (m : ℕ) : ℚ :=
  ((∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : ℤ) : ℤ) : ℚ) /
    ((Ring.choose (l - m - 1 : ℤ) m : ℤ) : ℚ)

/-- Unfolding lemma for `sbeRatio`. -/
theorem sbeRatio_def (l : ℤ) (m : ℕ) :
    sbeRatio l m =
      ((∑ k ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ k * Ring.choose (l - m + k) (m - k) * (catalan k : ℤ) : ℤ) : ℚ) /
        ((Ring.choose (l - m - 1 : ℤ) m : ℤ) : ℚ) :=
  rfl

/-- `sbeRatio l m = 1` whenever the integer binomial denominator `Ring.choose (l - m - 1) m`
is nonzero. -/
theorem sbeRatio_eq_one_of_ne_zero {l : ℤ} {m : ℕ} (hlm : Ring.choose (l - m - 1 : ℤ) m ≠ 0) :
    sbeRatio l m = 1 := by
  rw [sbeRatio_def, catalan_choose_identity3_int_of_rec l m]
  exact div_self (Int.cast_ne_zero.mpr hlm)

/-- Diagonal case `l = m` of `sbeRatio`. -/
theorem sbeRatio_self (m : ℕ) : sbeRatio m m = 1 := by
  apply sbeRatio_eq_one_of_ne_zero
  have hneg : (m : ℤ) - m - 1 = -1 := by ring
  rw [hneg, Ring.choose_neg, show (1 : ℤ) + m - 1 = (m : ℤ) by ring, Ring.choose_natCast,
    Nat.choose_self]
  simp [Units.smul_def, Units.ne_zero]

/-- Range `2 * m + 1 ≤ l` where the denominator `Ring.choose (l - m - 1) m` is positive. -/
theorem sbeRatio_eq_one_of_two_mul_add_one_le {l : ℤ} {m : ℕ} (hlm : 2 * (m : ℤ) + 1 ≤ l) :
    sbeRatio l m = 1 := by
  apply sbeRatio_eq_one_of_ne_zero
  have hge : (m : ℤ) ≤ l - m - 1 := by omega
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg m) hge)
  rw [hn, Ring.choose_natCast]
  have hmn : m ≤ n := by omega
  exact Int.natCast_ne_zero.mpr (Nat.choose_pos hmn).ne'

/-- Zeilberger recurrence for `sbeRatio l` when both denominators at `m` and `m + 1` are
nonzero. -/
theorem sbeRatio_rec {l : ℤ} {m : ℕ}
    (hm : Ring.choose (l - m - 1 : ℤ) m ≠ 0)
    (hm1 : Ring.choose (l - (m + 1 : ℕ) - 1 : ℤ) (m + 1) ≠ 0) :
    -((m : ℚ) + 1) * sbeRatio l m + ((m : ℚ) + 2) * sbeRatio l (m + 1) = 1 := by
  rw [sbeRatio_eq_one_of_ne_zero hm, sbeRatio_eq_one_of_ne_zero hm1]
  ring

end Papers.arxiv_2011_07625
