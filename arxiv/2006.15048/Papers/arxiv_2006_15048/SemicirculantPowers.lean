module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "Arbitrary positive
   powers of semicirculant and r-circulant matrices", arXiv:2006.15048 (v1),
   https://arxiv.org/abs/2006.15048. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2006_15048.RecursivePolynomial
public import Papers.arxiv_2006_15048.Semicirculant

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-!
# Powers of Semicirculant Matrices and Recursive Entry Sequences

Formalization of Section 3 (together with the Section 1 unit-ring differential recurrence) of
Mohammed Moucouf, *Arbitrary positive powers of semicirculant and r-circulant matrices*,
`arXiv:2006.15048v1`.

Over an arbitrary commutative ring `R` with identity, this module develops:
- the binomial power convention `powChoose a k p = a ^ (k - p) * (Nat.choose k p : R)` matching
  `a^(k-p) \binom{k}{p} = \delta_{k,p}` for `k ≤ p`;
- the double sequences `semicirculantPowEntry` (`a_m^(k)`) and `semicirculantPowHat`
  (`\hat{a}_m^(k)`), together with their evaluation formulas via `recPoly` in both the
  `m ≤ k` regime and the unit-leading-entry regime;
- the explicit formula for arbitrary nonnegative integer powers of infinite and finite
  semicirculant matrices (`infSemicirculant_pow_eq`, `semicirculantSeq_pow_eq`,
  `semicirculant_pow_eq`);
- the auxiliary sequences `fSeq` (`f_{m,k}(x)`), `gSeq` (`g_{m,k}(x)`), the formal indeterminate
  polynomial sequence `formalPowPoly`, and the recursive formula for `a_{m+1}^(k)`
  (`semicirculantPowEntry_succ`, `semicirculantPowEntry_succ'`);
- matrix factorization (`infSemicirculant_pow_succ_eq_mul`), zero-row propagation, left-shift
  reduction (`semicirculantPowEntry_shift_left`), finite-support ceiling truncation and
  vanishing (`semicirculantPowEntry_eq_sum_ceil_of_vanish`,
  `semicirculantPowEntry_eq_zero_of_mul_lt`), the cleared-denominator Section 1 differential
  recurrence (`natCast_mul_semicirculantPowEntry_eq_sum`), and worked examples over `ZMod 8`.

## Main declarations

- `powChoose`, `powChoose_def`, `powChoose_zero_right`, `powChoose_of_lt`, `powChoose_self`,
  `powChoose_of_le`, `powChoose_of_gt`: binomial power convention.
- `semicirculantPowEntry`, `semicirculantPowEntry_def`, `semicirculantPowEntry_zero_left`,
  `semicirculantPowEntry_zero_right`, `semicirculantPowEntry_pos`,
  `semicirculantPowEntry_eq_eval_recPoly_of_le`,
  `semicirculantPowEntry_eq_eval_recPoly_of_isUnit`: power-entry double sequence `a_m^(k)`.
- `semicirculantPowHat`, `semicirculantPowHat_def`, `semicirculantPowHat_zero_left`,
  `semicirculantPowHat_zero_right`, `semicirculantPowHat_pos`: shifted double sequence
  `\hat{a}_m^(k)`.
- `infSemicirculant_pow_eq`, `infSemicirculant_pow_apply`, `semicirculantSeq_pow_eq`,
  `semicirculant_pow_eq`: powers of infinite and finite semicirculant matrices.
- `fSeq`, `gSeq`, `fSeq_def`, `gSeq_def`, `fSeq_zero_left`, `gSeq_zero_left`, `fSeq_pos`,
  `gSeq_pos`, `fSeq_self`, `gSeq_self`, `fSeq_eq_mul_eval_recPoly`,
  `gSeq_eq_mul_eval_shift_recPoly`, `fSeq_succ`, `formalPowPoly`, `formalPowPoly_eq`,
  `eval_formalPowPoly`, `eval_shiftOp_formalPowPoly`, `semicirculantPowEntry_succ`,
  `semicirculantPowEntry_succ'`: auxiliary sequences, formal polynomial sequence, and recursive
  computation of `a_m^(k)`.
- `infSemicirculant_pow_succ_eq_mul`, `bellPolyCoeff_eq_zero_of_forall_powEntry_eq_zero`,
  `recPoly_eq_zero_of_forall_powEntry_eq_zero`,
  `shiftOp_recPoly_eq_zero_of_forall_powEntry_eq_zero`,
  `semicirculantPowHat_eq_zero_of_forall_powEntry_eq_zero`, `semicirculantPowEntry_shift_left`,
  `semicirculantPowEntry_eq_sum_ceil_of_vanish`, `semicirculantPowEntry_eq_zero_of_mul_lt`,
  `natCast_mul_semicirculantPowEntry_eq_sum`: remarks and Section 1 recurrence.
- `example3_4_seq`, `example3_4_entry_zero`, `example3_4_hat_zero`, `example3_4_entry_one`,
  `example3_4_hat_one`, `example3_4_entry_two`, `example3_4_hat_two`, `example3_4_entry_three`,
  `example3_4_mat_pow`, `example3_5_seq`, `example3_5_entry_zero`, `example3_5_hat_zero`,
  `example3_5_entry_one`, `example3_5_hat_one`, `example3_5_entry_two`, `example3_5_hat_two`,
  `example3_5_entry_three`, `example3_5_hat_three`, `example3_5_entry_four`,
  `example3_5_mat_pow`: explicit computations over `ZMod 8`.

## Source correspondence

- `main.tex` (`arXiv:2006.15048v1`):
  - Section 1 (lines 155–160): unit-ring differential recurrence
    (`natCast_mul_semicirculantPowEntry_eq_sum`).
  - Section 3 (lines 369–399, Eqs. (3.1)–(3.2)): `semicirculantPowEntry`,
    `powChoose`, and Theorem 3.1 (`infSemicirculant_pow_eq`, `semicirculantSeq_pow_eq`,
    `semicirculant_pow_eq`).
  - Section 3 (lines 426–501, Eqs. (3.4), (3.6)):
    `semicirculantPowHat`, `fSeq`, `gSeq`, `fSeq_succ`, and Theorem 3.2
    (`semicirculantPowEntry_succ`, `semicirculantPowEntry_succ'`).
  - Section 3 (lines 502–520): Remarks 3.3(1)–(5) (`infSemicirculant_pow_succ_eq_mul`,
    `formalPowPoly`, `bellPolyCoeff_eq_zero_of_forall_powEntry_eq_zero`,
    `semicirculantPowEntry_shift_left`, `semicirculantPowEntry_eq_sum_ceil_of_vanish`,
    `semicirculantPowEntry_eq_zero_of_mul_lt`).
  - Section 3 (lines 522–554): Examples 3.4 and 3.5 over `ZMod 8`. (In Example 3.5, line 536
    displays `[b_0^(k), b_1^(k), b_2^(k), b_3^(k)]` in the prose before computing
    `b_4^(k)` in lines 549–552 for the `5 × 5` matrix `[0, 2, 1, 1, 0]`.)
-/

@[expose] public section

namespace Papers.arxiv_2006_15048

section PowChoose

variable {R : Type*} [CommRing R]

/-- The binomial power factor `a ^ (k - p) * (Nat.choose k p : R)`, which equals `δ_{k, p}`
whenever `k ≤ p` (matching Eq. `(3.2)` of the source paper). -/
def powChoose (a : R) (k p : ℕ) : R :=
  a ^ (k - p) * (Nat.choose k p : R)

/-- Definitional unfolding of `powChoose`. -/
lemma powChoose_def (a : R) (k p : ℕ) :
    powChoose a k p = a ^ (k - p) * (Nat.choose k p : R) :=
  rfl

@[simp]
lemma powChoose_zero_right (a : R) (k : ℕ) : powChoose a k 0 = a ^ k := by
  simp [powChoose_def]

/-- Evaluation of `powChoose` at `p = 1`. -/
lemma powChoose_one_right (a : R) (k : ℕ) : powChoose a k 1 = a ^ (k - 1) * (k : R) := by
  simp [powChoose_def]

/-- Vanishing of `powChoose a k p` when `k < p`. -/
lemma powChoose_of_lt {a : R} {k p : ℕ} (h : k < p) : powChoose a k p = 0 := by
  simp [powChoose_def, Nat.choose_eq_zero_of_lt h]

@[simp]
lemma powChoose_self (a : R) (k : ℕ) : powChoose a k k = 1 := by
  simp [powChoose_def]

/-- Eq. `(3.2)`: for `k ≤ p`, `powChoose a k p = if k = p then 1 else 0`. -/
lemma powChoose_of_le (a : R) {k p : ℕ} (h : k ≤ p) :
    powChoose a k p = if k = p then 1 else 0 := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · simp [powChoose_of_lt hlt, Nat.ne_of_lt hlt]

/-- Explicit form of `powChoose a k p` when `p < k`. -/
lemma powChoose_of_gt (a : R) {k p : ℕ} (_ : p < k) :
    powChoose a k p = a ^ (k - p) * (Nat.choose k p : R) :=
  rfl

@[simp]
lemma powChoose_zero_left (k p : ℕ) :
    powChoose (0 : R) k p = if k = p then 1 else 0 := by
  rcases le_or_gt k p with h | h
  · exact powChoose_of_le (0 : R) h
  · have hne : k ≠ p := Nat.ne_of_gt h
    have hpos : k - p ≠ 0 := by omega
    simp [powChoose_def, zero_pow hpos, hne]

end PowChoose

section DoubleSequences

variable {R : Type*} [CommRing R]

/-- The double sequence `a_m^(k)` giving the `m`-th superdiagonal entry of `[a_0, a_1, ...]^k`. -/
def semicirculantPowEntry (a : ℕ → R) (m k : ℕ) : R :=
  if m = 0 then a 0 ^ k * (Nat.choose k 0 : R)
  else ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k p

/-- Definitional unfolding of `semicirculantPowEntry`. -/
lemma semicirculantPowEntry_def (a : ℕ → R) (m k : ℕ) :
    semicirculantPowEntry a m k =
      if m = 0 then a 0 ^ k * (Nat.choose k 0 : R)
      else ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k p :=
  rfl

@[simp]
lemma semicirculantPowEntry_zero_left (a : ℕ → R) (k : ℕ) :
    semicirculantPowEntry a 0 k = a 0 ^ k := by
  simp [semicirculantPowEntry_def]

@[simp]
lemma semicirculantPowEntry_zero_right (a : ℕ → R) (m : ℕ) :
    semicirculantPowEntry a m 0 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [semicirculantPowEntry_def, ite_eq_right (Nat.succ_ne_zero m),
      ite_eq_right (Nat.succ_ne_zero m)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    rw [powChoose_of_lt hp.1, mul_zero]

/-- Explicit sum formula for `semicirculantPowEntry a m k` when `1 ≤ m`. -/
lemma semicirculantPowEntry_pos (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    semicirculantPowEntry a m k =
      ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k p := by
  rw [semicirculantPowEntry_def, ite_eq_right (Nat.ne_of_gt hm)]

/-- Evaluation formula `a_m^(k) = a_0 ^ (k - m) * a_m(\binom{k}{1}, ..., \binom{k}{m})` for
`1 ≤ m ≤ k` over an arbitrary commutative ring `R`. -/
theorem semicirculantPowEntry_eq_eval_recPoly_of_le (a : ℕ → R) {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    semicirculantPowEntry a m k =
      a 0 ^ (k - m) * MvPolynomial.eval (fun p ↦ (Nat.choose k p : R)) (recPoly a m) := by
  rw [semicirculantPowEntry_pos a hm k, recPoly_eq_sum a hm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  simp only [MvPolynomial.smul_eval, MvPolynomial.eval_X, powChoose_def]
  have hexp : (k - m) + (m - p) = k - p := by omega
  calc
    bellPolyCoeff a m p * (a 0 ^ (k - p) * (Nat.choose k p : R))
      = a 0 ^ (k - p) * bellPolyCoeff a m p * (Nat.choose k p : R) := by ring
    _ = (a 0 ^ (k - m) * a 0 ^ (m - p)) * bellPolyCoeff a m p * (Nat.choose k p : R) := by
      rw [← pow_add, hexp]
    _ = a 0 ^ (k - m) * (a 0 ^ (m - p) * bellPolyCoeff a m p * (Nat.choose k p : R)) := by ring

/-- Evaluation formula for `semicirculantPowEntry a m k` for all `m, k : ℕ` when `a 0` is a
unit in `R`. -/
theorem semicirculantPowEntry_eq_eval_recPoly_of_isUnit (a : ℕ → R) (m k : ℕ)
    (hu : IsUnit (a 0)) :
    semicirculantPowEntry a m k =
      ((hu.unit ^ ((k : ℤ) - m) : Rˣ) : R) *
        MvPolynomial.eval (fun p ↦ (Nat.choose k p : R)) (recPoly a m) := by
  cases m with
  | zero =>
    simp only [semicirculantPowEntry_zero_left, CharP.cast_eq_zero, sub_zero, zpow_natCast,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec, recPoly_zero, MvPolynomial.eval_X,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [semicirculantPowEntry_pos a hm k, recPoly_eq_sum a hm, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    simp only [MvPolynomial.smul_eval, MvPolynomial.eval_X]
    rcases le_or_gt p k with hpk | hkp
    · rw [powChoose_def]
      have hsub : ((m + 1 - p : ℕ) : ℤ) = (m : ℤ) + 1 - p := by omega
      have hsub2 : ((k - p : ℕ) : ℤ) = (k : ℤ) - p := Int.ofNat_sub hpk
      have hexp : (k : ℤ) - ((m : ℤ) + 1) + ((m : ℤ) + 1 - p) = (k : ℤ) - p := by
        ring
      have hzpow :
          ((hu.unit ^ ((k : ℤ) - (m + 1 : ℕ)) : Rˣ) : R) * a 0 ^ (m + 1 - p) =
            a 0 ^ (k - p) := by
        calc
          ((hu.unit ^ ((k : ℤ) - (m + 1 : ℕ)) : Rˣ) : R) * a 0 ^ (m + 1 - p)
            = ((hu.unit ^ ((k : ℤ) - (m + 1 : ℕ)) : Rˣ) : R) *
                ((hu.unit ^ ((m + 1 - p : ℕ) : ℤ) : Rˣ) : R) := by
              rw [zpow_natCast, Units.val_pow_eq_pow_val, hu.unit_spec]
          _ = ((hu.unit ^ (((k : ℤ) - (m + 1 : ℕ)) + ((m + 1 - p : ℕ) : ℤ)) : Rˣ) : R) := by
            rw [← Units.val_mul, ← zpow_add]
          _ = ((hu.unit ^ ((k - p : ℕ) : ℤ) : Rˣ) : R) := by
            rw [Nat.cast_add, Nat.cast_one, hsub, hsub2, hexp]
          _ = a 0 ^ (k - p) := by
            rw [zpow_natCast, Units.val_pow_eq_pow_val, hu.unit_spec]
      calc
        bellPolyCoeff a (m + 1) p * (a 0 ^ (k - p) * (Nat.choose k p : R))
          = (a 0 ^ (k - p) * bellPolyCoeff a (m + 1) p) * (Nat.choose k p : R) := by ring
        _ = (((hu.unit ^ ((k : ℤ) - (m + 1 : ℕ)) : Rˣ) : R) * a 0 ^ (m + 1 - p) *
              bellPolyCoeff a (m + 1) p) * (Nat.choose k p : R) := by rw [hzpow]
        _ = ((hu.unit ^ ((k : ℤ) - (m + 1 : ℕ)) : Rˣ) : R) *
              (a 0 ^ (m + 1 - p) * bellPolyCoeff a (m + 1) p * (Nat.choose k p : R)) := by ring
    · simp [powChoose_of_lt hkp, Nat.choose_eq_zero_of_lt hkp]

/-- The transformed double sequence `\hat{a}_m^(k)` obtained from `a_m^(k)` by replacing `p`
with `p + 1` in each `powChoose (a 0) k p` factor. -/
def semicirculantPowHat (a : ℕ → R) (m k : ℕ) : R :=
  if m = 0 then powChoose (a 0) k 1
  else ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k (p + 1)

/-- Definitional unfolding of `semicirculantPowHat`. -/
lemma semicirculantPowHat_def (a : ℕ → R) (m k : ℕ) :
    semicirculantPowHat a m k =
      if m = 0 then powChoose (a 0) k 1
      else ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k (p + 1) :=
  rfl

@[simp]
lemma semicirculantPowHat_zero_left (a : ℕ → R) (k : ℕ) :
    semicirculantPowHat a 0 k = powChoose (a 0) k 1 := by
  simp [semicirculantPowHat_def]

@[simp]
lemma semicirculantPowHat_zero_right (a : ℕ → R) (m : ℕ) :
    semicirculantPowHat a m 0 = 0 := by
  cases m with
  | zero => simp [powChoose_of_lt Nat.zero_lt_one]
  | succ m =>
    rw [semicirculantPowHat_def, ite_eq_right (Nat.succ_ne_zero m)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [powChoose_of_lt (Nat.succ_pos p), mul_zero]

/-- Explicit sum formula for `semicirculantPowHat a m k` when `1 ≤ m`. -/
lemma semicirculantPowHat_pos (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    semicirculantPowHat a m k =
      ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose (a 0) k (p + 1) := by
  rw [semicirculantPowHat_def, ite_eq_right (Nat.ne_of_gt hm)]

end DoubleSequences

section SemicirculantPow

variable {R : Type*} [CommRing R]

private lemma powerSeries_mk_eq_C_add_X_mul (a : ℕ → R) :
    PowerSeries.mk a =
      PowerSeries.C (a 0) + PowerSeries.X * PowerSeries.mk (fun j ↦ a (j + 1)) := by
  ext m
  cases m with
  | zero => simp
  | succ m => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_pow_mul_of_lt {n m : ℕ} (h : n < m)
    (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) = 0 := by
  induction n generalizing m f with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul]
    exact ih (Nat.succ_lt_succ_iff.mp h) f

private lemma coeff_X_pow_mul_of_le {n m : ℕ} (h : m ≤ n)
    (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) = PowerSeries.coeff (n - m) f := by
  have hadd : n = (n - m) + m := (Nat.sub_add_cancel h).symm
  conv_lhs => rw [hadd]
  exact PowerSeries.coeff_X_pow_mul f m (n - m)

private lemma coeff_pow_powerSeries_mk_shift (a : ℕ → R) {m p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    PowerSeries.coeff (m - p) ((PowerSeries.mk (fun j ↦ a (j + 1))) ^ p) =
      bellPolyCoeff a m p := by
  let P : Polynomial R :=
    ∑ j ∈ Finset.range m, Polynomial.C (a (j + 1)) * Polynomial.X ^ j
  let h : PowerSeries R := PowerSeries.mk (fun j ↦ a (m + j + 1))
  have hg : PowerSeries.mk (fun j ↦ a (j + 1)) = (P : PowerSeries R) + PowerSeries.X ^ m * h := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add, Polynomial.coeff_coe, P,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < m
    · rw [Finset.sum_eq_single n (fun b _ hb ↦ ite_eq_right hb.symm)
        (fun hnm ↦ absurd (Finset.mem_range.mpr hn) hnm), ite_eq_left rfl,
        coeff_X_pow_mul_of_lt hn, add_zero]
    · have hmn : m ≤ n := Nat.le_of_not_lt hn
      have hsum0 : ∑ x ∈ Finset.range m, (if n = x then a (x + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right ?_
        rintro rfl
        exact hn (Finset.mem_range.mp hx)
      rw [hsum0, zero_add, coeff_X_pow_mul_of_le hmn h, PowerSeries.coeff_mk]
      congr 1
      omega
  have hcoeff_ps :
      PowerSeries.coeff (m - p) ((PowerSeries.mk (fun j ↦ a (j + 1))) ^ p) =
        (P ^ p).coeff (m - p) := by
    rw [hg, add_comm (P : PowerSeries R), add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext q
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [map_sum, hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hrest :
        ∑ q ∈ Finset.Icc 1 p,
          PowerSeries.coeff (m - p)
            ((PowerSeries.X ^ m * h) ^ q * (P : PowerSeries R) ^ (p - q) *
              (Nat.choose p q : PowerSeries R)) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_Icc] at hq
      have hlt : m - p < m * q := by
        have h1 : m ≤ m * q := Nat.le_mul_of_pos_right m hq.1
        omega
      have hfac :
          (PowerSeries.X ^ m * h) ^ q * (P : PowerSeries R) ^ (p - q) *
            (Nat.choose p q : PowerSeries R) =
          PowerSeries.X ^ (m * q) *
            (h ^ q * (P : PowerSeries R) ^ (p - q) * (Nat.choose p q : PowerSeries R)) := by
        rw [mul_pow, ← pow_mul]
        ring
      rw [hfac, coeff_X_pow_mul_of_lt hlt]
    rw [hrest, add_zero, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [hcoeff_ps, ← coeff_pow_sum_X_mul a p (le_refl m)]
  have hXP : Polynomial.X * P = ∑ j ∈ Finset.Icc 1 m, Polynomial.C (a j) * Polynomial.X ^ j := by
    dsimp only [P]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      exact Nat.succ.inj h
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hb.1⟩
    · intro j _
      rw [pow_succ']
      ring
  rw [← hXP, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [hpm]

/-- **Theorem 3.1**: The `k`-th power of the infinite semicirculant matrix `[a_0, a_1, ...]` is
the infinite semicirculant matrix `[a_0^(k), a_1^(k), ...]`. -/
theorem infSemicirculant_pow_eq (a : ℕ → R) (k : ℕ) :
    (infSemicirculant a) ^ k = infSemicirculant (fun m ↦ semicirculantPowEntry a m k) := by
  have heq : (infSemicirculant a : ColFinite ℕ R) =
      (powerSeriesEquivInfSemicirculant R (PowerSeries.mk a) : ColFinite ℕ R) := by
    rw [powerSeriesEquivInfSemicirculant_apply]
    congr 1
    ext m
    simp
  have hpow :
      (infSemicirculant a : ColFinite ℕ R) ^ k =
        (powerSeriesEquivInfSemicirculant R ((PowerSeries.mk a) ^ k) :
          ColFinite ℕ R) := by
    rw [heq, map_pow]
    rfl
  rw [hpow, powerSeriesEquivInfSemicirculant_apply]
  congr 1
  ext m
  rw [powerSeries_mk_eq_C_add_X_mul, add_comm (PowerSeries.C (a 0)), add_pow, map_sum]
  have hterm : ∀ p ∈ Finset.range (k + 1),
      PowerSeries.coeff m
        ((PowerSeries.X * PowerSeries.mk (fun j ↦ a (j + 1))) ^ p *
          (PowerSeries.C (a 0)) ^ (k - p) *
          (Nat.choose k p : PowerSeries R)) =
      PowerSeries.coeff m
        (PowerSeries.X ^ p *
          (PowerSeries.C (powChoose (a 0) k p) *
            (PowerSeries.mk (fun j ↦ a (j + 1))) ^ p)) := by
    intro p _
    congr 1
    rw [← map_pow, mul_pow]
    simp only [powChoose_def, map_mul, map_natCast]
    ring
  rw [Finset.sum_congr rfl hterm]
  cases m with
  | zero =>
    rw [semicirculantPowEntry_zero_left]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro p _ hp
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos k)))
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [semicirculantPowEntry_pos a hm k]
    have hsub1 : Finset.Icc 1 (min k (m + 1)) ⊆ Finset.range (k + 1) := by
      intro p hp
      rw [Finset.mem_Icc] at hp
      exact Finset.mem_range.mpr (by omega)
    have hsub2 : Finset.Icc 1 (min k (m + 1)) ⊆ Finset.Icc 1 (m + 1) := by
      intro p hp
      rw [Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1, le_trans hp.2 (min_le_right k (m + 1))⟩
    have h1 :
        ∑ p ∈ Finset.range (k + 1),
          PowerSeries.coeff (m + 1)
            (PowerSeries.X ^ p *
              (PowerSeries.C (powChoose (a 0) k p) *
                (PowerSeries.mk (fun j ↦ a (j + 1))) ^ p)) =
        ∑ p ∈ Finset.Icc 1 (min k (m + 1)),
          PowerSeries.coeff (m + 1)
            (PowerSeries.X ^ p *
              (PowerSeries.C (powChoose (a 0) k p) *
                (PowerSeries.mk (fun j ↦ a (j + 1))) ^ p)) := by
      refine (Finset.sum_subset hsub1 fun p hp hnot ↦ ?_).symm
      rw [Finset.mem_range] at hp
      rw [Finset.mem_Icc] at hnot
      rcases eq_or_ne p 0 with rfl | hp0
      · simp only [pow_zero, powChoose_zero_right, mul_one, one_mul, PowerSeries.coeff_C,
          ite_eq_right (Nat.succ_ne_zero m)]
      · have hmp : m + 1 < p := by omega
        exact coeff_X_pow_mul_of_lt hmp _
    have h2 :
        ∑ p ∈ Finset.Icc 1 (m + 1), bellPolyCoeff a (m + 1) p * powChoose (a 0) k p =
          ∑ p ∈ Finset.Icc 1 (min k (m + 1)),
            bellPolyCoeff a (m + 1) p * powChoose (a 0) k p := by
      refine (Finset.sum_subset hsub2 fun p hp hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hp hnot
      have hkp : k < p := by omega
      rw [powChoose_of_lt hkp, mul_zero]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    have hpm : p ≤ m + 1 := le_trans hp.2 (min_le_right k (m + 1))
    rw [coeff_X_pow_mul_of_le hpm, PowerSeries.coeff_C_mul,
      coeff_pow_powerSeries_mk_shift a hp.1 hpm, mul_comm]

/-- Entrywise formula for the `k`-th power of an infinite semicirculant matrix. -/
theorem infSemicirculant_pow_apply (a : ℕ → R) (k i j : ℕ) :
    ((infSemicirculant a) ^ k) i j =
      if i ≤ j then semicirculantPowEntry a (j - i) k else 0 := by
  rw [infSemicirculant_pow_eq, infSemicirculant_apply]

/-- Explicit formula for the `k`-th power of a finite sequence-indexed semicirculant matrix. -/
theorem semicirculantSeq_pow_eq (n : ℕ) (a : ℕ → R) (k : ℕ) :
    (semicirculantSeq n a) ^ k =
      semicirculantSeq n (fun m ↦ semicirculantPowEntry a m k) :=
  semicirculantSeq_pow_eq_of_infSemicirculant_pow n k (infSemicirculant_pow_eq a k)

/-- Explicit formula for the `k`-th power of a finite `n × n` semicirculant matrix. -/
theorem semicirculant_pow_eq (n : ℕ) (a : Fin n → R) (k : ℕ) :
    (semicirculant n a) ^ k =
      semicirculantSeq n
        (fun m ↦ semicirculantPowEntry (fun i ↦ if h : i < n then a ⟨i, h⟩ else 0) m k) := by
  have hseq : semicirculant n a =
      semicirculantSeq n (fun i ↦ if h : i < n then a ⟨i, h⟩ else 0) := by
    ext i j
    rw [semicirculant_apply, semicirculantSeq_apply]
    split_ifs with hij hlt
    · rfl
    · omega
    · rfl
  rw [hseq, semicirculantSeq_pow_eq]

end SemicirculantPow

section AuxiliarySeqAndRecurrence

variable {R : Type*} [CommRing R]

/-- The auxiliary function `f_{m,k}(x)` obtained from `semicirculantPowEntry a m k` by
replacing `a 0` with `x`. -/
def fSeq (a : ℕ → R) (m k : ℕ) (x : R) : R :=
  semicirculantPowEntry (Function.update a 0 x) m k

/-- The auxiliary function `g_{m,k}(x)` obtained from `semicirculantPowHat a m k` by
replacing `a 0` with `x`. -/
def gSeq (a : ℕ → R) (m k : ℕ) (x : R) : R :=
  semicirculantPowHat (Function.update a 0 x) m k

/-- Definitional unfolding of `fSeq`. -/
lemma fSeq_def (a : ℕ → R) (m k : ℕ) (x : R) :
    fSeq a m k x = semicirculantPowEntry (Function.update a 0 x) m k :=
  rfl

/-- Definitional unfolding of `gSeq`. -/
lemma gSeq_def (a : ℕ → R) (m k : ℕ) (x : R) :
    gSeq a m k x = semicirculantPowHat (Function.update a 0 x) m k :=
  rfl

@[simp]
lemma fSeq_zero_left (a : ℕ → R) (k : ℕ) (x : R) : fSeq a 0 k x = x ^ k := by
  simp [fSeq_def]

@[simp]
lemma gSeq_zero_left (a : ℕ → R) (k : ℕ) (x : R) : gSeq a 0 k x = powChoose x k 1 := by
  simp [gSeq_def]

@[simp]
lemma fSeq_zero_right (a : ℕ → R) (m : ℕ) (x : R) :
    fSeq a m 0 x = if m = 0 then 1 else 0 := by
  simp [fSeq_def]

@[simp]
lemma gSeq_zero_right (a : ℕ → R) (m : ℕ) (x : R) : gSeq a m 0 x = 0 := by
  simp [gSeq_def]

private lemma bellPolyCoeff_update_zero (a : ℕ → R) (x : R) (m p : ℕ) :
    bellPolyCoeff (Function.update a 0 x) m p = bellPolyCoeff a m p := by
  rw [bellPolyCoeff_def, bellPolyCoeff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne (Nat.succ_ne_zero j.val)]]

/-- Explicit sum formula for `fSeq a m k x` when `1 ≤ m`. -/
theorem fSeq_pos (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (x : R) :
    fSeq a m k x = ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose x k p := by
  rw [fSeq_def, semicirculantPowEntry_pos _ hm k, Function.update_self]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bellPolyCoeff_update_zero]

/-- Explicit sum formula for `gSeq a m k x` when `1 ≤ m`. -/
theorem gSeq_pos (a : ℕ → R) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (x : R) :
    gSeq a m k x = ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p * powChoose x k (p + 1) := by
  rw [gSeq_def, semicirculantPowHat_pos _ hm k, Function.update_self]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bellPolyCoeff_update_zero]

@[simp]
theorem fSeq_self (a : ℕ → R) (m k : ℕ) :
    fSeq a m k (a 0) = semicirculantPowEntry a m k := by
  simp [fSeq_def]

@[simp]
theorem gSeq_self (a : ℕ → R) (m k : ℕ) :
    gSeq a m k (a 0) = semicirculantPowHat a m k := by
  simp [gSeq_def]

/-- Expression of `f_{m,k}(x)` via `recPoly` when `1 ≤ m ≤ k`. -/
theorem fSeq_eq_mul_eval_recPoly (a : ℕ → R) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (x : R) :
    fSeq a m k x =
      x ^ (k - m) *
        MvPolynomial.eval (fun p ↦ (Nat.choose k p : R))
          (recPoly (Function.update a 0 x) m) := by
  rw [fSeq_def, semicirculantPowEntry_eq_eval_recPoly_of_le _ hm hmk, Function.update_self]

/-- Expression of `g_{m,k}(x)` via `shiftOp R (recPoly ...)` when `1 ≤ m` and `m + 1 ≤ k`. -/
theorem gSeq_eq_mul_eval_shift_recPoly (a : ℕ → R) {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m + 1 ≤ k) (x : R) :
    gSeq a m k x =
      x ^ (k - m - 1) *
        MvPolynomial.eval (fun p ↦ (Nat.choose k p : R))
          (shiftOp R (recPoly (Function.update a 0 x) m)) := by
  rw [gSeq_pos a hm k x, recPoly_eq_sum (Function.update a 0 x) hm, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Icc] at hp
  simp only [Function.update_self, map_smul, shiftOp_X, MvPolynomial.smul_eval,
    MvPolynomial.eval_X, bellPolyCoeff_update_zero, powChoose_def]
  have hexp : (k - m - 1) + (m - p) = k - (p + 1) := by omega
  calc
    bellPolyCoeff a m p * (x ^ (k - (p + 1)) * (Nat.choose k (p + 1) : R))
      = x ^ (k - (p + 1)) * bellPolyCoeff a m p * (Nat.choose k (p + 1) : R) := by ring
    _ = (x ^ (k - m - 1) * x ^ (m - p)) * bellPolyCoeff a m p *
          (Nat.choose k (p + 1) : R) := by rw [← pow_add, hexp]
    _ = x ^ (k - m - 1) *
          (x ^ (m - p) * bellPolyCoeff a m p * (Nat.choose k (p + 1) : R)) := by ring

/-- Formal indeterminate polynomial sequence in `MvPolynomial ℕ R` representing `a_m^(k)`
when each block `a_0^(k-p) \binom{k}{p}` is treated as the indeterminate `X p`. -/
noncomputable def formalPowPoly (a : ℕ → R) : ℕ → MvPolynomial ℕ R
  | 0 => MvPolynomial.X 0
  | m + 1 => ∑ i ∈ Finset.range (m + 1), a (i + 1) • shiftOp R (formalPowPoly a (m - i))

@[simp]
lemma formalPowPoly_zero (a : ℕ → R) : formalPowPoly a 0 = MvPolynomial.X 0 :=
  formalPowPoly.eq_1 a

/-- One-step recurrence for `formalPowPoly`. -/
lemma formalPowPoly_succ (a : ℕ → R) (m : ℕ) :
    formalPowPoly a (m + 1) =
      ∑ i ∈ Finset.range (m + 1), a (i + 1) • shiftOp R (formalPowPoly a (m - i)) :=
  formalPowPoly.eq_2 a m

/-- Explicit multinomial expansion of `formalPowPoly a m`. -/
theorem formalPowPoly_eq (a : ℕ → R) (m : ℕ) :
    formalPowPoly a m =
      if m = 0 then MvPolynomial.X 0
      else ∑ p ∈ Finset.Icc 1 m, bellPolyCoeff a m p • MvPolynomial.X p := by
  have hrec : formalPowPoly a m = recPoly (Function.update a 0 1) m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [formalPowPoly_succ, recPoly_succ]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Function.update_self, one_pow, mul_one,
          Function.update_of_ne (Nat.succ_ne_zero i),
          ih (m - i) (Nat.lt_succ_of_le (Nat.sub_le m i))]
  rw [hrec]
  cases m with
  | zero => simp
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_right (Nat.succ_ne_zero m), recPoly_eq_sum _ hm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Function.update_self, one_pow, one_mul, bellPolyCoeff_update_zero]

/-- Restoring `X p ↦ powChoose (a 0) k p` in `formalPowPoly a m` yields `a_m^(k)`. -/
theorem eval_formalPowPoly (a : ℕ → R) (m k : ℕ) :
    MvPolynomial.eval (fun p ↦ powChoose (a 0) k p) (formalPowPoly a m) =
      semicirculantPowEntry a m k := by
  rw [formalPowPoly_eq]
  cases m with
  | zero => simp
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_right (Nat.succ_ne_zero m), semicirculantPowEntry_pos a hm k, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [MvPolynomial.smul_eval, MvPolynomial.eval_X]

/-- Restoring `X p ↦ powChoose (a 0) k p` in `shiftOp R (formalPowPoly a m)` yields
`\hat{a}_m^(k)`. -/
theorem eval_shiftOp_formalPowPoly (a : ℕ → R) (m k : ℕ) :
    MvPolynomial.eval (fun p ↦ powChoose (a 0) k p) (shiftOp R (formalPowPoly a m)) =
      semicirculantPowHat a m k := by
  rw [formalPowPoly_eq]
  cases m with
  | zero => simp
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_right (Nat.succ_ne_zero m), semicirculantPowHat_pos a hm k, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_smul, shiftOp_X, MvPolynomial.smul_eval, MvPolynomial.eval_X]

/-- Recurrence for the auxiliary functions:
`f_{m+1,k}(x) = ∑ i ∈ range (m + 1), a (i + 1) * g_{m-i,k}(x)`. -/
theorem fSeq_succ (a : ℕ → R) (m k : ℕ) (x : R) :
    fSeq a (m + 1) k x =
      ∑ i ∈ Finset.range (m + 1), a (i + 1) * gSeq a (m - i) k x := by
  have h := formalPowPoly_succ (Function.update a 0 x) m
  have heval := congrArg (MvPolynomial.eval (fun p ↦ powChoose x k p)) h
  have hlhs :
      MvPolynomial.eval (fun p ↦ powChoose x k p)
        (formalPowPoly (Function.update a 0 x) (m + 1)) = fSeq a (m + 1) k x := by
    rw [fSeq_def, ← eval_formalPowPoly (Function.update a 0 x) (m + 1) k, Function.update_self]
  rw [hlhs, map_sum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp only [MvPolynomial.smul_eval, Function.update_of_ne (Nat.succ_ne_zero i)]
  congr 1
  rw [gSeq_def, ← eval_shiftOp_formalPowPoly (Function.update a 0 x) (m - i) k,
    Function.update_self]

/-- **Theorem 3.2**: Recursive formula for the double sequence `a_m^(k)`:
`a_{m+1}^(k) = ∑ i ∈ range (m + 1), a (i + 1) * \hat{a}_{m-i}^(k)`. -/
theorem semicirculantPowEntry_succ (a : ℕ → R) (m k : ℕ) :
    semicirculantPowEntry a (m + 1) k =
      ∑ i ∈ Finset.range (m + 1), a (i + 1) * semicirculantPowHat a (m - i) k := by
  have h := fSeq_succ a m k (a 0)
  simpa using h

/-- Reindexed form of **Theorem 3.2**:
`a_{m+1}^(k) = ∑ i ∈ range (m + 1), a (m - i + 1) * \hat{a}_i^(k)`. -/
theorem semicirculantPowEntry_succ' (a : ℕ → R) (m k : ℕ) :
    semicirculantPowEntry a (m + 1) k =
      ∑ i ∈ Finset.range (m + 1), a (m - i + 1) * semicirculantPowHat a i k := by
  rw [semicirculantPowEntry_succ,
    ← Finset.sum_range_reflect (fun i ↦ a (m - i + 1) * semicirculantPowHat a i k) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have him : i ≤ m := Nat.lt_succ_iff.mp hi
  have hsub : m - (m - i) = i := Nat.sub_sub_self him
  simp only [Nat.add_sub_cancel, hsub]

end AuxiliarySeqAndRecurrence

section RemarksAndUnitRecurrence

variable {R : Type*} [CommRing R]

/-- **Remark 3.3(1)**: Infinite semicirculant matrix factorization of the shifted sequence
`[a_1^(k), a_2^(k), ...] = [a_1, a_2, ...] * [\hat{a}_0^(k), \hat{a}_1^(k), ...]`. -/
theorem infSemicirculant_pow_succ_eq_mul (a : ℕ → R) (k : ℕ) :
    infSemicirculant (fun m ↦ semicirculantPowEntry a (m + 1) k) =
      infSemicirculant (fun m ↦ a (m + 1)) *
        infSemicirculant (fun m ↦ semicirculantPowHat a m k) := by
  rw [infSemicirculant_mul]
  congr 1
  ext m
  exact semicirculantPowEntry_succ a m k

/-- **Remark 3.3(3) (part 1)**: If `a_m^(k) = 0` for all `k : ℕ`, then `L(m, p) = 0` for all `p`. -/
theorem bellPolyCoeff_eq_zero_of_forall_powEntry_eq_zero (a : ℕ → R) (m : ℕ)
    (h : ∀ k, semicirculantPowEntry a m k = 0) (p : ℕ) :
    bellPolyCoeff a m p = 0 := by
  cases m with
  | zero =>
    have h0 : (1 : R) = 0 := by simpa using h 0
    calc
      bellPolyCoeff a 0 p = bellPolyCoeff a 0 p * 1 := (mul_one _).symm
      _ = bellPolyCoeff a 0 p * 0 := by rw [h0]
      _ = 0 := mul_zero _
  | succ m =>
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      rcases eq_or_ne p 0 with rfl | hp0
      · exact bellPolyCoeff_succ_zero a m
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        rcases le_or_gt p (m + 1) with hpm | hmp
        · have hp_eq :
              ∑ q ∈ Finset.Icc 1 (m + 1),
                bellPolyCoeff a (m + 1) q * powChoose (a 0) p q = 0 := by
            simpa [semicirculantPowEntry_pos a (Nat.succ_pos m) p] using h p
          have hsingle :
              ∑ q ∈ Finset.Icc 1 (m + 1),
                bellPolyCoeff a (m + 1) q * powChoose (a 0) p q =
              bellPolyCoeff a (m + 1) p := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro q hq hqp
              rw [Finset.mem_Icc] at hq
              rcases lt_or_gt_of_ne hqp with hlt | hgt
              · rw [ih q hlt, zero_mul]
              · rw [powChoose_of_lt hgt, mul_zero]
            · intro hnot
              exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hp1, hpm⟩))
          rw [hsingle] at hp_eq
          exact hp_eq
        · exact bellPolyCoeff_eq_zero_of_lt a hmp

/-- **Remark 3.3(3) (part 2)**: If `a_m^(k) = 0` for all `k : ℕ`, then `recPoly a m = 0`. -/
theorem recPoly_eq_zero_of_forall_powEntry_eq_zero (a : ℕ → R) (m : ℕ)
    (h : ∀ k, semicirculantPowEntry a m k = 0) :
    recPoly a m = 0 := by
  cases m with
  | zero =>
    have h0 : (1 : R) = 0 := by simpa using h 0
    rw [recPoly_zero, ← one_smul R (MvPolynomial.X 0), h0, zero_smul]
  | succ m =>
    rw [recPoly_eq_sum a (Nat.succ_pos m)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [bellPolyCoeff_eq_zero_of_forall_powEntry_eq_zero a (m + 1) h p, mul_zero, zero_smul]

/-- **Remark 3.3(3) (part 3)**: If `a_m^(k) = 0` for all `k : ℕ`, then
`shiftOp R (recPoly a m) = 0`. -/
theorem shiftOp_recPoly_eq_zero_of_forall_powEntry_eq_zero (a : ℕ → R) (m : ℕ)
    (h : ∀ k, semicirculantPowEntry a m k = 0) :
    shiftOp R (recPoly a m) = 0 := by
  rw [recPoly_eq_zero_of_forall_powEntry_eq_zero a m h, map_zero]

/-- **Remark 3.3(3) (part 4)**: If `a_m^(k) = 0` for all `k : ℕ`, then `\hat{a}_m^(k) = 0`
for all `k : ℕ`. -/
theorem semicirculantPowHat_eq_zero_of_forall_powEntry_eq_zero (a : ℕ → R) (m : ℕ)
    (h : ∀ k, semicirculantPowEntry a m k = 0) (k : ℕ) :
    semicirculantPowHat a m k = 0 := by
  cases m with
  | zero =>
    have h0 : (1 : R) = 0 := by simpa using h 0
    calc
      semicirculantPowHat a 0 k = semicirculantPowHat a 0 k * 1 := (mul_one _).symm
      _ = semicirculantPowHat a 0 k * 0 := by rw [h0]
      _ = 0 := mul_zero _
  | succ m =>
    rw [semicirculantPowHat_pos a (Nat.succ_pos m) k]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [bellPolyCoeff_eq_zero_of_forall_powEntry_eq_zero a (m + 1) h p, zero_mul]

/-- **Remark 3.3(4)**: Left-shift reduction for powers of semicirculant matrices with `p` leading
zeros: if `c m = if m < p then 0 else a (m - p)`, then
`c_m^(k) = if m < k * p then 0 else a_{m - k * p}^(k)`. -/
theorem semicirculantPowEntry_shift_left (a : ℕ → R) (p m k : ℕ) :
    semicirculantPowEntry (fun m ↦ if m < p then 0 else a (m - p)) m k =
      if m < k * p then 0 else semicirculantPowEntry a (m - k * p) k := by
  have hshift :
      infSemicirculant (fun m ↦ if m < p then 0 else a (m - p)) =
        (infJordanShift : ColFinite ℕ R) ^ p * infSemicirculant a := by
    rw [infJordanShift_pow_mul_infSemicirculant]
    congr 1
    ext n
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · rfl
    · omega
  have hcomm :
      Commute ((infJordanShift : ColFinite ℕ R) ^ p) (infSemicirculant a) := by
    rw [Commute, SemiconjBy, infJordanShift_pow, infSemicirculant_comm]
  have hpow :
      (infSemicirculant (fun m ↦ if m < p then 0 else a (m - p))) ^ k =
        infSemicirculant
          (fun n ↦ if n < k * p then 0 else semicirculantPowEntry a (n - k * p) k) := by
    rw [hshift, hcomm.mul_pow, ← pow_mul, mul_comm p k, infSemicirculant_pow_eq,
      infJordanShift_pow_mul_infSemicirculant]
    congr 1
    ext n
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · rfl
    · omega
  rw [infSemicirculant_pow_eq] at hpow
  exact congrFun (infSemicirculant_injective hpow) m

/-- **Remark 3.3(5) (part 1)**: If `a n = 0` for all `n > p` (where `1 ≤ p`), the lower summation
limit in `a_m^(k)` tightens from `1` to `⌈m / p⌉ = (m + p - 1) / p`. -/
theorem semicirculantPowEntry_eq_sum_ceil_of_vanish (a : ℕ → R) {p : ℕ} (hp : 1 ≤ p)
    (ha : ∀ n, p < n → a n = 0) (m k : ℕ) :
    semicirculantPowEntry a m k =
      ∑ i ∈ Finset.Icc ((m + p - 1) / p) m, bellPolyCoeff a m i * powChoose (a 0) k i := by
  cases m with
  | zero =>
    have hdiv : (0 + p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton, bellPolyCoeff_zero_zero, one_mul,
      powChoose_zero_right, semicirculantPowEntry_zero_left]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    have hp0 : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
    rw [semicirculantPowEntry_pos a hm k]
    have hceil_ge : 1 ≤ (m + 1 + p - 1) / p := Nat.div_pos (by omega) hp0
    have hceil_le : (m + 1 + p - 1) / p ≤ m + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hp0]
      have hmul : m + 1 ≤ p * (m + 1) := Nat.le_mul_of_pos_left (m + 1) hp0
      have hp1 : 1 ≤ p := hp
      omega
    have hsub : Finset.Icc ((m + 1 + p - 1) / p) (m + 1) ⊆ Finset.Icc 1 (m + 1) := by
      intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      exact ⟨le_trans hceil_ge hi.1, hi.2⟩
    refine (Finset.sum_subset hsub fun i hi hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hi hnot
    have hilt : i < (m + 1 + p - 1) / p := by omega
    have hip : i * p < m + 1 := by
      rw [Nat.lt_div_iff_mul_lt hp0] at hilt
      have hmul_eq : (i + 1) * p = i * p + p := Nat.succ_mul i p
      omega
    have hbell : bellPolyCoeff a (m + 1) i = 0 := by
      rw [bellPolyCoeff_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [mem_deltaDiag] at ht
      have hex : ∃ j : Fin (m + 1), p ≤ j.val ∧ t j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hle : ∑ j : Fin (m + 1), (j.val + 1) * t j ≤ ∑ j : Fin (m + 1), p * t j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases eq_or_ne (t j) 0 with htj | htj
          · simp [htj]
          · have hjlt : j.val < p := Nat.lt_of_not_ge fun hpj ↦ htj (hnone j hpj)
            exact Nat.mul_le_mul_right (t j) hjlt
        rw [← Finset.mul_sum, ht.1, ht.2, mul_comm] at hle
        omega
      obtain ⟨j₀, hj₀p, hj₀t⟩ := hex
      have ha0 : a (j₀.val + 1) = 0 := ha (j₀.val + 1) (by omega)
      have hpow0 : a (j₀.val + 1) ^ t j₀ = 0 := by rw [ha0, zero_pow hj₀t]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hpow0, mul_zero]
    rw [hbell, zero_mul]

/-- **Remark 3.3(5) (part 2)**: If `a n = 0` for all `n > p`, then `a_m^(k) = 0` whenever
`k * p < m`. -/
theorem semicirculantPowEntry_eq_zero_of_mul_lt (a : ℕ → R) (p : ℕ)
    (ha : ∀ n, p < n → a n = 0) {m k : ℕ} (h : k * p < m) :
    semicirculantPowEntry a m k = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [semicirculantPowEntry_pos a (Nat.succ_pos m) k]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hbell : bellPolyCoeff a (m + 1) i = 0 := by
      rw [bellPolyCoeff_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [mem_deltaDiag] at ht
      have hex : ∃ j : Fin (m + 1), t j ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ j : Fin (m + 1), t j = 0 := Finset.sum_eq_zero fun j _ ↦ hnone j
        omega
      obtain ⟨j₀, hj₀t⟩ := hex
      have ha0 : a (j₀.val + 1) = 0 := ha (j₀.val + 1) (Nat.succ_pos j₀.val)
      have hpow0 : a (j₀.val + 1) ^ t j₀ = 0 := by rw [ha0, zero_pow hj₀t]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hpow0, mul_zero]
    rw [hbell, zero_mul]
  · have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
    rw [semicirculantPowEntry_eq_sum_ceil_of_vanish a hp ha m k]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hki : k < i := by
      have hlt : k < (m + p - 1) / p := by
        rw [Nat.lt_div_iff_mul_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)]
        omega
      exact lt_of_lt_of_le hlt hi.1
    rw [powChoose_of_lt hki, mul_zero]

/-- Cleared-denominator Section 1 differential recurrence for powers of semicirculant matrices
over an arbitrary commutative ring `R`:
`(m : R) * a 0 * a_m^(k) = ∑ i ∈ Icc 1 m, ((i * k - m + i : ℤ) : R) * a i * a_{m-i}^(k)`. -/
theorem natCast_mul_semicirculantPowEntry_eq_sum (a : ℕ → R) (m k : ℕ) :
    (m : R) * a 0 * semicirculantPowEntry a m k =
      ∑ i ∈ Finset.Icc 1 m,
        ((i * k - m + i : ℤ) : R) * a i * semicirculantPowEntry a (m - i) k := by
  cases m with
  | zero => simp
  | succ m =>
    let f : PowerSeries R := PowerSeries.mk a
    have hcoeff : ∀ n, PowerSeries.coeff n (f ^ k) = semicirculantPowEntry a n k := by
      intro n
      have hpow := infSemicirculant_pow_eq a k
      have heq : (infSemicirculant a : ColFinite ℕ R) =
          (powerSeriesEquivInfSemicirculant R f : ColFinite ℕ R) := by
        rw [powerSeriesEquivInfSemicirculant_apply]
        congr 1
        ext j
        simp [f]
      have hps :
          (powerSeriesEquivInfSemicirculant R (f ^ k) : ColFinite ℕ R) =
            infSemicirculant (fun j ↦ semicirculantPowEntry a j k) := by
        rw [map_pow, Subring.coe_pow, ← heq, hpow]
      rw [powerSeriesEquivInfSemicirculant_apply] at hps
      exact congrFun (infSemicirculant_injective hps) n
    have hderiv :
        f * PowerSeries.derivative (f ^ k) =
          (k : PowerSeries R) * (f ^ k * PowerSeries.derivative f) := by
      cases k with
      | zero => simp
      | succ k =>
        rw [PowerSeries.derivative_pow]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ']
        ring
    have hcm := congrArg (PowerSeries.coeff m) hderiv
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j (PowerSeries.derivative (f ^ k))),
      PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (f ^ k) * PowerSeries.coeff j (PowerSeries.derivative f))]
      at hcm
    have hlhs :
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (m - i) (PowerSeries.derivative (f ^ k)) =
        (m + 1 : R) * a 0 * semicirculantPowEntry a (m + 1) k +
          ∑ i ∈ Finset.Icc 1 (m + 1),
            ((m + 1 - i : ℕ) : R) * a i * semicirculantPowEntry a (m + 1 - i) k := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, PowerSeries.coeff_derivative, hcoeff, PowerSeries.coeff_mk, f]
      have hterm0 :
          a 0 * (semicirculantPowEntry a (m + 1) k * (m + 1 : R)) =
            (m + 1 : R) * a 0 * semicirculantPowEntry a (m + 1) k := by ring
      rw [hterm0, add_comm]
      congr 1
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ h
        exact Nat.succ.inj h
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hi.1⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hexp : m - (i + 1) + 1 = m + 1 - (i + 1) := by omega
        have hcast :
            ((m - (i + 1) : ℕ) : R) + 1 = ((m + 1 - (i + 1) : ℕ) : R) := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, hexp]
        rw [hexp, hcast]
        ring
    have hrhs :
        (k : R) * ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i (f ^ k) * PowerSeries.coeff (m - i) (PowerSeries.derivative f) =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          ((i * k : ℕ) : R) * a i * semicirculantPowEntry a (m + 1 - i) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_range] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨m + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : m + 1 - (m + 1 - j) = j := by omega
        have h2 : m - j + 1 = m + 1 - j := by omega
        have hcast : ((m - j : ℕ) : R) + 1 = ((m + 1 - j : ℕ) : R) := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, h2]
        rw [hcoeff, PowerSeries.coeff_derivative, PowerSeries.coeff_mk, h1, h2, hcast, Nat.cast_mul]
        ring
    rw [hlhs, hrhs] at hcm
    have hsub :
        (m + 1 : R) * a 0 * semicirculantPowEntry a (m + 1) k =
          (∑ i ∈ Finset.Icc 1 (m + 1),
            ((i * k : ℕ) : R) * a i * semicirculantPowEntry a (m + 1 - i) k) -
          (∑ i ∈ Finset.Icc 1 (m + 1),
            ((m + 1 - i : ℕ) : R) * a i * semicirculantPowEntry a (m + 1 - i) k) :=
      eq_sub_of_add_eq hcm
    rw [Nat.cast_add, Nat.cast_one, hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hz :
        (((i : ℤ) * k - ((m + 1 : ℕ) : ℤ) + i : ℤ) : R) =
          ((i * k : ℕ) : R) - ((m + 1 - i : ℕ) : R) := by
      have hz' :
          (i : ℤ) * k - ((m + 1 : ℕ) : ℤ) + i =
            ((i * k : ℕ) : ℤ) - ((m + 1 - i : ℕ) : ℤ) := by
        zify [hi.2]
        ring
      have hR := congrArg (Int.cast : ℤ → R) hz'
      simpa using hR
    rw [hz]
    ring

end RemarksAndUnitRecurrence

section Examples

private lemma four_mul_two_pow_sub_one (k : ℕ) :
    (4 : ZMod 8) * (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 1 : ZMod 8) := by
  cases k with
  | zero => simp
  | succ k =>
    have h4 : (4 : ZMod 8) = (2 : ZMod 8) ^ 2 := by decide
    rw [Nat.add_sub_cancel, h4, ← pow_add]
    ring

private lemma four_mul_powChoose_two (k : ℕ) :
    (4 : ZMod 8) * powChoose (2 : ZMod 8) k 2 =
      (2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [powChoose_of_lt hk, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, mul_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [powChoose_def, Nat.add_sub_cancel]
    have h4 : (4 : ZMod 8) = (2 : ZMod 8) ^ 2 := by decide
    rw [← mul_assoc, h4, ← pow_add]
    ring

private lemma sixteen_mul_powChoose_three (k : ℕ) :
    (16 : ZMod 8) * powChoose (2 : ZMod 8) k 3 =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 3 : ZMod 8) := by
  rcases lt_or_ge k 3 with hk | hk
  · rw [powChoose_of_lt hk, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, mul_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [powChoose_def, Nat.add_sub_cancel]
    have h16 : (16 : ZMod 8) = (2 : ZMod 8) ^ 4 := by decide
    rw [← mul_assoc, h16, ← pow_add]
    ring

private lemma two_mul_powChoose_two (k : ℕ) :
    (2 : ZMod 8) * powChoose (2 : ZMod 8) k 2 =
      (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 2 : ZMod 8) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [powChoose_of_lt hk, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero, mul_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [powChoose_def, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
    ring

/-- Generating sequence `[2, 4, 2, 3, 0, ...]` over `ZMod 8` for Example 3.4. -/
def example3_4_seq : ℕ → ZMod 8
  | 0 => 2
  | 1 => 4
  | 2 => 2
  | 3 => 3
  | _ + 4 => 0

/-- Example 3.4 (`a_0^(k)`): `a_0^(k) = 2^k \binom{k}{0}` over `ZMod 8`. -/
theorem example3_4_entry_zero (k : ℕ) :
    semicirculantPowEntry example3_4_seq 0 k =
      (2 : ZMod 8) ^ k * (Nat.choose k 0 : ZMod 8) := by
  simp [semicirculantPowEntry_def, example3_4_seq]

/-- Example 3.4 (`\hat{a}_0^(k)`): `\hat{a}_0^(k) = 2^{k-1} \binom{k}{1}` over `ZMod 8`. -/
theorem example3_4_hat_zero (k : ℕ) :
    semicirculantPowHat example3_4_seq 0 k =
      (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
  simp [semicirculantPowHat_def, powChoose_def, example3_4_seq]

/-- Example 3.4 (`a_1^(k)`): `a_1^(k) = 2^{k+1} \binom{k}{1}` over `ZMod 8`. -/
theorem example3_4_entry_one (k : ℕ) :
    semicirculantPowEntry example3_4_seq 1 k =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 1 : ZMod 8) := by
  rw [semicirculantPowEntry_succ example3_4_seq 0 k, Finset.sum_range_one]
  simp only [Nat.sub_zero, example3_4_seq, example3_4_hat_zero, ← mul_assoc]
  exact four_mul_two_pow_sub_one k

/-- Example 3.4 (`\hat{a}_1^(k)`): `\hat{a}_1^(k) = 2^k \binom{k}{2}` over `ZMod 8`. -/
theorem example3_4_hat_one (k : ℕ) :
    semicirculantPowHat example3_4_seq 1 k =
      (2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8) := by
  rw [semicirculantPowHat_pos example3_4_seq le_rfl k, Finset.Icc_self, Finset.sum_singleton,
    bellPolyCoeff_one example3_4_seq le_rfl]
  simpa [example3_4_seq] using four_mul_powChoose_two k

/-- Example 3.4 (`a_2^(k)`):
`a_2^(k) = 2^{k+2} \binom{k}{2} + 2^k \binom{k}{1}` over `ZMod 8`. -/
theorem example3_4_entry_two (k : ℕ) :
    semicirculantPowEntry example3_4_seq 2 k =
      (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) +
        (2 : ZMod 8) ^ k * (Nat.choose k 1 : ZMod 8) := by
  rw [semicirculantPowEntry_succ example3_4_seq 1 k, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, example3_4_seq, example3_4_hat_one, example3_4_hat_zero]
  have h4 : (4 : ZMod 8) * ((2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8)) =
      (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) := by
    have h4' : (4 : ZMod 8) = (2 : ZMod 8) ^ 2 := by decide
    rw [← mul_assoc, h4', ← pow_add]
    ring
  have h2 : (2 : ZMod 8) * ((2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8)) =
      (2 : ZMod 8) ^ k * (Nat.choose k 1 : ZMod 8) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ']
  rw [h4, h2]

/-- Example 3.4 (`\hat{a}_2^(k)`):
`\hat{a}_2^(k) = 2^{k+1} \binom{k}{3} + 2^{k-1} \binom{k}{2}` over `ZMod 8`. -/
theorem example3_4_hat_two (k : ℕ) :
    semicirculantPowHat example3_4_seq 2 k =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 3 : ZMod 8) +
        (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 2 : ZMod 8) := by
  rw [semicirculantPowHat_pos example3_4_seq (by decide) k]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), bellPolyCoeff_one example3_4_seq (by decide),
    bellPolyCoeff_self example3_4_seq 2]
  have ha1 : example3_4_seq 1 ^ 2 = (16 : ZMod 8) := by decide
  have ha2 : example3_4_seq 2 = 2 := rfl
  have ha0 : example3_4_seq 0 = 2 := rfl
  rw [ha0, ha1, ha2, two_mul_powChoose_two, sixteen_mul_powChoose_three, add_comm]

/-- Example 3.4 (`a_3^(k)`):
`a_3^(k) = 2^{k+3} \binom{k}{3} + 2^{k+2} \binom{k}{2} + 3 \cdot 2^{k-1} \binom{k}{1}`
over `ZMod 8`. -/
theorem example3_4_entry_three (k : ℕ) :
    semicirculantPowEntry example3_4_seq 3 k =
      (2 : ZMod 8) ^ (k + 3) * (Nat.choose k 3 : ZMod 8) +
        (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) +
        3 * (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
  rw [semicirculantPowEntry_succ example3_4_seq 2 k, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, show 2 - 1 = 1 by decide, Nat.sub_self, example3_4_seq,
    example3_4_hat_two, example3_4_hat_one, example3_4_hat_zero]
  have h43 : (4 : ZMod 8) * ((2 : ZMod 8) ^ (k + 1) * (Nat.choose k 3 : ZMod 8)) =
      (2 : ZMod 8) ^ (k + 3) * (Nat.choose k 3 : ZMod 8) := by
    have h4 : (4 : ZMod 8) = (2 : ZMod 8) ^ 2 := by decide
    rw [← mul_assoc, h4, ← pow_add]
    ring
  have h42 : (4 : ZMod 8) * ((2 : ZMod 8) ^ (k - 1) * (Nat.choose k 2 : ZMod 8)) =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) := by
    cases k with
    | zero => simp
    | succ k =>
      have h4 : (4 : ZMod 8) = (2 : ZMod 8) ^ 2 := by decide
      rw [Nat.add_sub_cancel, ← mul_assoc, h4, ← pow_add]
      ring
  have h22 : (2 : ZMod 8) * ((2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8)) =
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) := by
    rw [← mul_assoc, ← pow_succ']
  have hsum2 :
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) +
        (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) =
      (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) := by
    calc
      (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) +
          (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8)
        = 2 * (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 2 : ZMod 8) := by ring
      _ = (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) := by rw [← pow_succ']
  calc
    4 * ((2 : ZMod 8) ^ (k + 1) * (Nat.choose k 3 : ZMod 8) +
          (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 2 : ZMod 8)) +
        2 * ((2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8)) +
        3 * ((2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8))
      = 4 * ((2 : ZMod 8) ^ (k + 1) * (Nat.choose k 3 : ZMod 8)) +
          (4 * ((2 : ZMod 8) ^ (k - 1) * (Nat.choose k 2 : ZMod 8)) +
            2 * ((2 : ZMod 8) ^ k * (Nat.choose k 2 : ZMod 8))) +
          3 * (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by ring
    _ = (2 : ZMod 8) ^ (k + 3) * (Nat.choose k 3 : ZMod 8) +
          (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) +
          3 * (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
        rw [h43, h42, h22, hsum2]

/-- Matrix power identity for Example 3.4 (`A = [2, 4, 2, 3]` over `ZMod 8`). -/
theorem example3_4_mat_pow (k : ℕ) :
    (semicirculantSeq 4 example3_4_seq) ^ k =
      semicirculantSeq 4 fun m ↦ match m with
        | 0 => (2 : ZMod 8) ^ k * (Nat.choose k 0 : ZMod 8)
        | 1 => (2 : ZMod 8) ^ (k + 1) * (Nat.choose k 1 : ZMod 8)
        | 2 => (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) +
            (2 : ZMod 8) ^ k * (Nat.choose k 1 : ZMod 8)
        | 3 => (2 : ZMod 8) ^ (k + 3) * (Nat.choose k 3 : ZMod 8) +
            (2 : ZMod 8) ^ (k + 2) * (Nat.choose k 2 : ZMod 8) +
            3 * (2 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8)
        | _ + 4 => 0 := by
  rw [semicirculantSeq_pow_eq]
  ext i j
  rw [semicirculantSeq_apply, semicirculantSeq_apply]
  split_ifs with hij
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) - i = d := ⟨_, rfl⟩
    have hlt : d < 4 := by omega
    rw [hd]
    match d with
    | 0 => rw [example3_4_entry_zero]
    | 1 => rw [example3_4_entry_one]
    | 2 => rw [example3_4_entry_two]
    | 3 => rw [example3_4_entry_three]
    | _ + 4 => omega
  · rfl

/-- Generating sequence `[0, 2, 1, 1, 0, ...]` over `ZMod 8` for Example 3.5. -/
def example3_5_seq : ℕ → ZMod 8
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | _ + 4 => 0

/-- Example 3.5 (`b_0^(k)`): `b_0^(k) = 0^k \binom{k}{0}` over `ZMod 8`. -/
theorem example3_5_entry_zero (k : ℕ) :
    semicirculantPowEntry example3_5_seq 0 k =
      (0 : ZMod 8) ^ k * (Nat.choose k 0 : ZMod 8) := by
  simp [semicirculantPowEntry_def, example3_5_seq]

/-- Example 3.5 (`\hat{b}_0^(k)`): `\hat{b}_0^(k) = 0^{k-1} \binom{k}{1}` over `ZMod 8`. -/
theorem example3_5_hat_zero (k : ℕ) :
    semicirculantPowHat example3_5_seq 0 k =
      (0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
  simp [semicirculantPowHat_def, powChoose_def, example3_5_seq]

/-- Example 3.5 (`b_1^(k)`): `b_1^(k) = 2 \cdot 0^{k-1} \binom{k}{1}` over `ZMod 8`. -/
theorem example3_5_entry_one (k : ℕ) :
    semicirculantPowEntry example3_5_seq 1 k =
      2 * ((0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8)) := by
  rw [semicirculantPowEntry_succ example3_5_seq 0 k, Finset.sum_range_one, Nat.sub_zero,
    example3_5_seq, example3_5_hat_zero]

/-- Example 3.5 (`\hat{b}_1^(k)`): `\hat{b}_1^(k) = 2 \cdot 0^{k-2} \binom{k}{2}`
over `ZMod 8`. -/
theorem example3_5_hat_one (k : ℕ) :
    semicirculantPowHat example3_5_seq 1 k =
      2 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) := by
  rw [semicirculantPowHat_pos example3_5_seq le_rfl k, Finset.Icc_self, Finset.sum_singleton,
    bellPolyCoeff_one example3_5_seq le_rfl]
  simp [example3_5_seq, powChoose_def]

/-- Example 3.5 (`b_2^(k)`):
`b_2^(k) = 4 \cdot 0^{k-2} \binom{k}{2} + 0^{k-1} \binom{k}{1}` over `ZMod 8`. -/
theorem example3_5_entry_two (k : ℕ) :
    semicirculantPowEntry example3_5_seq 2 k =
      4 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) +
        (0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
  rw [semicirculantPowEntry_succ example3_5_seq 1 k, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, example3_5_seq, example3_5_hat_one, example3_5_hat_zero,
    one_mul, ← mul_assoc]
  norm_num

/-- Example 3.5 (`\hat{b}_2^(k)`):
`\hat{b}_2^(k) = 4 \cdot 0^{k-3} \binom{k}{3} + 0^{k-2} \binom{k}{2}` over `ZMod 8`. -/
theorem example3_5_hat_two (k : ℕ) :
    semicirculantPowHat example3_5_seq 2 k =
      4 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
        (0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8) := by
  rw [semicirculantPowHat_pos example3_5_seq (by decide) k]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), bellPolyCoeff_one example3_5_seq (by decide),
    bellPolyCoeff_self example3_5_seq 2]
  simp [example3_5_seq, powChoose_def, add_comm]
  norm_num

/-- Example 3.5 (`b_3^(k)`):
`b_3^(k) = 8 \cdot 0^{k-3} \binom{k}{3} + 4 \cdot 0^{k-2} \binom{k}{2} + 0^{k-1} \binom{k}{1}`
over `ZMod 8`. -/
theorem example3_5_entry_three (k : ℕ) :
    semicirculantPowEntry example3_5_seq 3 k =
      8 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
        4 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) +
        (0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8) := by
  rw [semicirculantPowEntry_succ example3_5_seq 2 k, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, show 2 - 1 = 1 by decide, Nat.sub_self, example3_5_seq,
    example3_5_hat_two, example3_5_hat_one, example3_5_hat_zero]
  ring

/-- Example 3.5 (`\hat{b}_3^(k)`):
`\hat{b}_3^(k) = 8 \cdot 0^{k-4} \binom{k}{4} + 4 \cdot 0^{k-3} \binom{k}{3} +
0^{k-2} \binom{k}{2}` over `ZMod 8`. -/
theorem example3_5_hat_three (k : ℕ) :
    semicirculantPowHat example3_5_seq 3 k =
      8 * ((0 : ZMod 8) ^ (k - 4) * (Nat.choose k 4 : ZMod 8)) +
        4 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
        (0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8) := by
  rw [semicirculantPowHat_pos example3_5_seq (by decide) k]
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hbell2 : bellPolyCoeff example3_5_seq 3 2 = 4 := by
    rw [bellPolyCoeff_succ_succ example3_5_seq le_rfl (by decide)]
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc12, Finset.sum_pair (by decide), bellPolyCoeff_one example3_5_seq (by decide),
      bellPolyCoeff_one example3_5_seq le_rfl]
    decide
  rw [hIcc13, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    bellPolyCoeff_one example3_5_seq (by decide), hbell2,
    bellPolyCoeff_self example3_5_seq 3]
  have ha1 : example3_5_seq 1 ^ 3 = (8 : ZMod 8) := by decide
  have ha3 : example3_5_seq 3 = 1 := rfl
  have ha0 : example3_5_seq 0 = 0 := rfl
  rw [ha0, ha1, ha3]
  simp only [powChoose_def, one_mul]
  ring

/-- Example 3.5 (`b_4^(k)`):
`b_4^(k) = 16 \cdot 0^{k-4} \binom{k}{4} + 12 \cdot 0^{k-3} \binom{k}{3} +
5 \cdot 0^{k-2} \binom{k}{2}` over `ZMod 8`. -/
theorem example3_5_entry_four (k : ℕ) :
    semicirculantPowEntry example3_5_seq 4 k =
      16 * ((0 : ZMod 8) ^ (k - 4) * (Nat.choose k 4 : ZMod 8)) +
        12 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
        5 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) := by
  rw [semicirculantPowEntry_succ example3_5_seq 3 k, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide, Nat.sub_self,
    example3_5_seq, example3_5_hat_three, example3_5_hat_two, example3_5_hat_one,
    example3_5_hat_zero]
  ring

/-- Matrix power identity for Example 3.5 (`B = [0, 2, 1, 1, 0]` over `ZMod 8`). -/
theorem example3_5_mat_pow (k : ℕ) :
    (semicirculantSeq 5 example3_5_seq) ^ k =
      semicirculantSeq 5 fun m ↦ match m with
        | 0 => (0 : ZMod 8) ^ k * (Nat.choose k 0 : ZMod 8)
        | 1 => 2 * ((0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8))
        | 2 => 4 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) +
            (0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8)
        | 3 => 8 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
            4 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8)) +
            (0 : ZMod 8) ^ (k - 1) * (Nat.choose k 1 : ZMod 8)
        | 4 => 16 * ((0 : ZMod 8) ^ (k - 4) * (Nat.choose k 4 : ZMod 8)) +
            12 * ((0 : ZMod 8) ^ (k - 3) * (Nat.choose k 3 : ZMod 8)) +
            5 * ((0 : ZMod 8) ^ (k - 2) * (Nat.choose k 2 : ZMod 8))
        | _ + 5 => 0 := by
  rw [semicirculantSeq_pow_eq]
  ext i j
  rw [semicirculantSeq_apply, semicirculantSeq_apply]
  split_ifs with hij
  · obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) - i = d := ⟨_, rfl⟩
    have hlt : d < 5 := by omega
    rw [hd]
    match d with
    | 0 => rw [example3_5_entry_zero]
    | 1 => rw [example3_5_entry_one]
    | 2 => rw [example3_5_entry_two]
    | 3 => rw [example3_5_entry_three]
    | 4 => rw [example3_5_entry_four]
    | _ + 5 => omega
  · rfl

end Examples

end Papers.arxiv_2006_15048
