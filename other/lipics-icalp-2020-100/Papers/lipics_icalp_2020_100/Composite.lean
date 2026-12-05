module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen
   Wu, Zhiyu Xia, and Yufan Zheng, "On the Degree of Boolean Functions as Polynomials over
   $\mathbb{Z}_{m}$", lipics-icalp-2020-100, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_100.PrimePower
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Sections 4.1–4.2: Lower Bound of `deg_m(f)` for Composite Moduli

This module formalizes Sections 4.1 and 4.2 of `lipics-icalp-2020-100`:

- Matrix `A_{p ^ t}` (`modMatrix`), Equation (4) (`sum_modMatrix_mul_choose`,
  `modMatrix_eq_mahlerCoeff_modIndicator`), and **Proposition 4.1** (`modMatrix_kronecker`,
  tensor-product factorization of `A_{p ^ t}`).
- **Proposition 4.3** (`isUnit_det_binomSubmatrix`), invertibility of the binomial submatrix
  `C(a_c, j + r)` over `ZMod p` via Stirling numbers and the Vandermonde determinant.
- **Lemma 4.2** (`exists_modMatrix_mulVec_ne_zero`), proved for all `1 ≤ n ≤ p - 1`.
- **Lemma 4.4** (`fine_wilf_periodicity`), the Fine–Wilf periodicity lemma.
- **Lemma 4.5** (`modDegree_prime_ge_min`), `deg_p(f) ≥ min { n / 2, (1 - 1 / p) * π_p(f) }`.
- **Theorem 1.5** (`theorem_1_5`), `deg_m(f) ≥ n / (2 + 1 / (p - 1) + 1 / (q - 1))` for
  composite `m` with distinct prime factors `p, q` and non-trivial symmetric `f`.
-/

open Cslib Cslib.BitString Finset Matrix
open scoped Kronecker

public section

namespace Papers.lipics_icalp_2020_100

/-! ### Section 4.1: The MOD Mahler Matrix `A_{p ^ t}`, Equation (4), and Proposition 4.1 -/

/-- The `p ^ t × p ^ t` matrix `A_{p ^ t}` over `ZMod p` with entries
`(A_{p ^ t})_{i, j} = C(p ^ t - 1 - j, p ^ t - 1 - i) mod p`. -/
@[expose] def modMatrix (p t : ℕ) : Matrix (Fin (p ^ t)) (Fin (p ^ t)) (ZMod p) :=
  fun i j => ((p ^ t - 1 - j.1).choose (p ^ t - 1 - i.1) : ZMod p)

lemma modMatrix_lowerTriangular (p t : ℕ) :
    Matrix.BlockTriangular (modMatrix p t) OrderDual.toDual := by
  intro i j hij
  have hlt : i.1 < j.1 := hij
  have hsub : p ^ t - 1 - j.1 < p ^ t - 1 - i.1 := by omega
  simp [modMatrix, Nat.choose_eq_zero_of_lt hsub]

lemma modMatrix_diag (p t : ℕ) (i : Fin (p ^ t)) : modMatrix p t i i = 1 := by
  simp [modMatrix]

lemma det_modMatrix (p t : ℕ) : (modMatrix p t).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (modMatrix p t) (modMatrix_lowerTriangular p t)]
  refine Finset.prod_eq_one fun i _ => modMatrix_diag p t i

lemma isUnit_det_modMatrix (p t : ℕ) : IsUnit (modMatrix p t).det := by
  rw [det_modMatrix]; exact isUnit_one

lemma modMatrix_mulVec_eq_zero_iff (p t : ℕ) (v : Fin (p ^ t) → ZMod p) :
    modMatrix p t *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hinv := Matrix.nonsing_inv_mul (modMatrix p t) (isUnit_det_modMatrix p t)
    have h := congrArg ((modMatrix p t)⁻¹ *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  · intro hv; rw [hv, Matrix.mulVec_zero]

/-- **Equation (4)**: Vandermonde convolution over `ZMod p`:
`∑_{i=0}^{p ^ t - 1} C(p ^ t - 1 - j, p ^ t - 1 - i) * C(x, i) = [x ≡ j (mod p ^ t)]`. -/
theorem sum_modMatrix_mul_choose {p t : ℕ} (hp : p.Prime)
    (j : Fin (p ^ t)) (x : ℕ) :
    ∑ i : Fin (p ^ t), modMatrix p t i j * (x.choose i.1 : ZMod p) =
      if x % p ^ t = j.1 then 1 else 0 := by
  have hpt_pos : 0 < p ^ t := Nat.pow_pos hp.pos
  have hvand : ∑ i : Fin (p ^ t),
      (p ^ t - 1 - j.1).choose (p ^ t - 1 - i.1) * x.choose i.1 =
      (p ^ t - 1 - j.1 + x).choose (p ^ t - 1) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (p ^ t - 1 - j.1).choose a * x.choose b)]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      (p ^ t - 1 - j.1).choose (p ^ t - 1 - i) * x.choose i)]
    have hsucc : p ^ t - 1 + 1 = p ^ t := Nat.sub_add_cancel hpt_pos
    rw [Nat.succ_eq_add_one, hsucc]
    refine Finset.sum_nbij (fun i => p ^ t - 1 - i)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h => by
        dsimp only at h
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun i hi => ⟨p ^ t - 1 - i,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
      (fun i hi => by
        have := Finset.mem_range.mp hi
        have heq : p ^ t - 1 - (p ^ t - 1 - i) = i := by omega
        rw [heq])
  have hcast : ∑ i : Fin (p ^ t), modMatrix p t i j * (x.choose i.1 : ZMod p) =
      (((p ^ t - 1 - j.1 + x).choose (p ^ t - 1) : ℕ) : ZMod p) := by
    simp only [modMatrix]
    rw [← hvand, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
  rw [hcast]
  have hmod := choose_modEq_of_mod_eq_prime_pow hp (t := t)
    (a := p ^ t - 1 - j.1 + x) (b := (p ^ t - 1 - j.1 + x) % p ^ t) (j := p ^ t - 1)
    (by omega) (by rw [Nat.mod_mod])
  have hzeq : (((p ^ t - 1 - j.1 + x).choose (p ^ t - 1) : ℕ) : ZMod p) =
      ((((p ^ t - 1 - j.1 + x) % p ^ t).choose (p ^ t - 1) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
  rw [hzeq]
  set r := (p ^ t - 1 - j.1 + x) % p ^ t
  have hr_lt : r < p ^ t := Nat.mod_lt _ hpt_pos
  by_cases hxj : x % p ^ t = j.1
  · simp only [hxj, ↓reduceIte]
    have hr_eq : r = p ^ t - 1 := by
      change (p ^ t - 1 - j.1 + x) % p ^ t = p ^ t - 1
      rw [Nat.add_mod, hxj, Nat.mod_eq_of_lt (show p ^ t - 1 - j.1 < p ^ t by omega)]
      have hsum : p ^ t - 1 - j.1 + j.1 = p ^ t - 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
    rw [hr_eq, Nat.choose_self, Nat.cast_one]
  · simp only [hxj, ↓reduceIte]
    have hr_ne : r ≠ p ^ t - 1 := by
      intro heq
      apply hxj
      have h1 : (p ^ t - 1 - j.1 + x % p ^ t) % p ^ t = p ^ t - 1 := by
        have h := heq
        change (p ^ t - 1 - j.1 + x) % p ^ t = p ^ t - 1 at h
        rwa [Nat.add_mod, Nat.mod_eq_of_lt (show p ^ t - 1 - j.1 < p ^ t by omega)] at h
      have hxlt : x % p ^ t < p ^ t := Nat.mod_lt _ hpt_pos
      by_cases hle : p ^ t - 1 - j.1 + x % p ^ t < p ^ t
      · rw [Nat.mod_eq_of_lt hle] at h1; omega
      · have hmod' : (p ^ t - 1 - j.1 + x % p ^ t) % p ^ t =
            p ^ t - 1 - j.1 + x % p ^ t - p ^ t := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod'] at h1; omega
    have hr_lt' : r < p ^ t - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hr_lt', Nat.cast_zero]

private lemma fwdDiff_iter_choose (m k a : ℕ) :
    fwdDiff^[m] (fun x => (x.choose k : ℤ)) a =
      if m ≤ k then (a.choose (k - m) : ℤ) else 0 := by
  induction m generalizing k a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff_apply, ih k (a + 1), ih k a]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      by_cases hm1 : m + 1 ≤ k
      · simp only [hm1, ↓reduceIte]
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ]
        push_cast; ring
      · simp only [hm1, ↓reduceIte]
        have hsub : k - m = 0 := by omega
        rw [hsub, Nat.choose_zero_right, Nat.choose_zero_right, sub_self]
    · have hm1 : ¬ m + 1 ≤ k := by omega
      simp only [hmk, hm1, ↓reduceIte, sub_self]

/-- The `(i, j)`-th entry of `A_{p ^ t}` equals the `i`-th Mahler coefficient of `MOD^{j, p ^ t}`
over `ZMod p`. -/
theorem modMatrix_eq_mahlerCoeff_modIndicator {p t : ℕ} (hp : p.Prime)
    (i j : Fin (p ^ t)) :
    ((fwdDiff^[i.1] (modIndicator j.1 (p ^ t)) 0 : ℤ) : ZMod p) = modMatrix p t i j := by
  rw [fwdDiff_iter_eq_sum]
  simp only [zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  have hval : ∀ r ∈ range (i.1 + 1),
      ((modIndicator j.1 (p ^ t) r : ℤ) : ZMod p) =
        ∑ k : Fin (p ^ t), modMatrix p t k j * (r.choose k.1 : ZMod p) := by
    intro r _
    rw [sum_modMatrix_mul_choose hp j r]
    simp only [modIndicator_apply, Nat.mod_eq_of_lt j.2]
    split_ifs <;> simp
  calc ∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
        ((modIndicator j.1 (p ^ t) r : ℤ) : ZMod p)
      = ∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
        ∑ k : Fin (p ^ t), modMatrix p t k j * (r.choose k.1 : ZMod p) :=
          Finset.sum_congr rfl fun r hr => by rw [hval r hr]
    _ = ∑ k : Fin (p ^ t), modMatrix p t k j *
        ∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
          (r.choose k.1 : ZMod p) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ k : Fin (p ^ t), modMatrix p t k j * (if i.1 = k.1 then (1 : ZMod p) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hZ := fwdDiff_iter_choose i.1 k.1 0
          rw [fwdDiff_iter_eq_sum] at hZ
          have hcast := congrArg (Int.cast : ℤ → ZMod p) hZ
          simp only [zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast] at hcast
          rw [hcast]
          by_cases hik : i.1 = k.1
          · simp [hik]
          · by_cases hle : i.1 ≤ k.1
            · simp only [hle, ↓reduceIte, hik]
              have hpos : 0 < k.1 - i.1 := by omega
              rw [Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero, Int.cast_zero]
            · simp [hle, hik]
    _ = modMatrix p t i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h

/-- **Equation (6)**: For any Boolean function `f` on `n` bits, the vector
`w_j = paddedUnivariate f j` (`0 ≤ j < p ^ t`) satisfies `(A_{p ^ t} w)_i = α_i` over `ZMod p`
for all `i < p ^ t`. -/
theorem modMatrix_mulVec_eq_mahlerCoeff {p t n : ℕ} (hp : p.Prime)
    (f : BooleanFunction n) (i : Fin (p ^ t)) :
    (modMatrix p t *ᵥ fun j : Fin (p ^ t) => (paddedUnivariate f j.1 : ZMod p)) i =
      mahlerCoeff p f i.1 := by
  rw [Matrix.mulVec, dotProduct]
  have hagree : ∀ x < p ^ t,
      (paddedUnivariate f x : ZMod p) =
        ∑ j : Fin (p ^ t), (paddedUnivariate f j.1 : ZMod p) *
          ((modIndicator j.1 (p ^ t) x : ℤ) : ZMod p) := by
    intro x hx
    rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin (p ^ t))]
    · simp [modIndicator_apply]
    · intro j _ hne
      have hmod : x % p ^ t ≠ j.1 % p ^ t := by
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt j.2]
        exact fun h => hne (Fin.ext h.symm)
      simp [modIndicator_apply, hmod]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [mahlerCoeff_eq, mahlerCoeffZ_eq, fwdDiff_iter_eq_sum]
  simp only [zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  calc ∑ j : Fin (p ^ t), modMatrix p t i j * (paddedUnivariate f j.1 : ZMod p)
      = ∑ j : Fin (p ^ t),
          ((fwdDiff^[i.1] (modIndicator j.1 (p ^ t)) 0 : ℤ) : ZMod p) *
            (paddedUnivariate f j.1 : ZMod p) :=
          Finset.sum_congr rfl fun j _ => by
            rw [modMatrix_eq_mahlerCoeff_modIndicator hp i j]
    _ = ∑ j : Fin (p ^ t),
          (∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
            ((modIndicator j.1 (p ^ t) r : ℤ) : ZMod p)) *
            (paddedUnivariate f j.1 : ZMod p) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [fwdDiff_iter_eq_sum]
          simp only [zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one, Int.cast_natCast]
    _ = ∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
          ∑ j : Fin (p ^ t), (paddedUnivariate f j.1 : ZMod p) *
            ((modIndicator j.1 (p ^ t) r : ℤ) : ZMod p) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r ∈ range (i.1 + 1), (-1 : ZMod p) ^ (i.1 - r) * (i.1.choose r : ZMod p) *
          (paddedUnivariate f r : ZMod p) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < p ^ t := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) i.2
          rw [hagree r hr_lt]

/-- Block index decomposition `Fin p × Fin (p ^ (t - 1)) ≃ Fin (p ^ t)` via
`(q, r) ↦ q * p ^ (t - 1) + r`. -/
@[expose] def blockIndex {p t : ℕ} (ht : 1 ≤ t) (q : Fin p) (r : Fin (p ^ (t - 1))) :
    Fin (p ^ t) :=
  ⟨q.1 * p ^ (t - 1) + r.1, by
    have hpt : p ^ t = p * p ^ (t - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
    rw [hpt]
    have hq : q.1 + 1 ≤ p := q.2
    calc q.1 * p ^ (t - 1) + r.1 < q.1 * p ^ (t - 1) + p ^ (t - 1) := by omega
      _ = (q.1 + 1) * p ^ (t - 1) := by ring
      _ ≤ p * p ^ (t - 1) := Nat.mul_le_mul_right _ hq⟩

/-- **Proposition 4.1**: Over `ZMod p`, `A_{p ^ t} = A_p ⊗ A_{p ^ (t - 1)}`, i.e., for all
`q₁, q₂ : Fin p` and `r₁, r₂ : Fin (p ^ (t - 1))`,
`(A_{p ^ t})_{q₁ p^{t-1} + r₁, q₂ p^{t-1} + r₂} = (A_p)_{q₁, q₂} * (A_{p^{t-1}})_{r₁, r₂}`. -/
theorem modMatrix_kronecker {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (q₁ q₂ : Fin p) (r₁ r₂ : Fin (p ^ (t - 1))) :
    modMatrix p t (blockIndex ht q₁ r₁) (blockIndex ht q₂ r₂) =
      modMatrix p 1 (Fin.cast (pow_one p).symm q₁) (Fin.cast (pow_one p).symm q₂) *
        modMatrix p (t - 1) r₁ r₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hpt : p ^ t = p * p ^ (t - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hpt1_pos : 0 < p ^ (t - 1) := Nat.pow_pos hp.pos
  have hsub_eq : ∀ (q : Fin p) (r : Fin (p ^ (t - 1))),
      p ^ t - 1 - (q.1 * p ^ (t - 1) + r.1) =
        (p - 1 - q.1) * p ^ (t - 1) + (p ^ (t - 1) - 1 - r.1) := by
    intro q r
    have hq : q.1 ≤ p - 1 := Nat.le_sub_one_of_lt q.2
    have hr : r.1 ≤ p ^ (t - 1) - 1 := Nat.le_sub_one_of_lt r.2
    have h1 : (p - 1 - q.1) * p ^ (t - 1) + q.1 * p ^ (t - 1) = (p - 1) * p ^ (t - 1) := by
      rw [← add_mul, Nat.sub_add_cancel hq]
    have h2 : (p - 1) * p ^ (t - 1) + p ^ (t - 1) = p ^ t := by
      rw [hpt]
      have hp1 : 1 ≤ p := hp.one_le
      calc (p - 1) * p ^ (t - 1) + p ^ (t - 1) = (p - 1 + 1) * p ^ (t - 1) := by ring
        _ = p * p ^ (t - 1) := by rw [Nat.sub_add_cancel hp1]
    omega
  simp only [modMatrix, blockIndex, pow_one, Fin.val_cast]
  rw [hsub_eq q₂ r₂, hsub_eq q₁ r₁]
  set A := (p - 1 - q₂.1) * p ^ (t - 1) + (p ^ (t - 1) - 1 - r₂.1)
  set B := (p - 1 - q₁.1) * p ^ (t - 1) + (p ^ (t - 1) - 1 - r₁.1)
  have hAdiv : A / p ^ (t - 1) = p - 1 - q₂.1 := by
    rw [show A = (p ^ (t - 1) - 1 - r₂.1) + p ^ (t - 1) * (p - 1 - q₂.1) by ring,
      Nat.add_mul_div_left _ _ hpt1_pos,
      Nat.div_eq_of_lt (show p ^ (t - 1) - 1 - r₂.1 < p ^ (t - 1) by omega), zero_add]
  have hBdiv : B / p ^ (t - 1) = p - 1 - q₁.1 := by
    rw [show B = (p ^ (t - 1) - 1 - r₁.1) + p ^ (t - 1) * (p - 1 - q₁.1) by ring,
      Nat.add_mul_div_left _ _ hpt1_pos,
      Nat.div_eq_of_lt (show p ^ (t - 1) - 1 - r₁.1 < p ^ (t - 1) by omega), zero_add]
  have hAmod : A % p ^ (t - 1) = p ^ (t - 1) - 1 - r₂.1 := by
    rw [show A = (p ^ (t - 1) - 1 - r₂.1) + p ^ (t - 1) * (p - 1 - q₂.1) by ring,
      Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p ^ (t - 1) - 1 - r₂.1 < p ^ (t - 1) by omega)]
  have hBmod : B % p ^ (t - 1) = p ^ (t - 1) - 1 - r₁.1 := by
    rw [show B = (p ^ (t - 1) - 1 - r₁.1) + p ^ (t - 1) * (p - 1 - q₁.1) by ring,
      Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p ^ (t - 1) - 1 - r₁.1 < p ^ (t - 1) by omega)]
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := A) (k := B) (t - 1)
  have h2 := Choose.choose_modEq_prod_range_choose_nat (p := p) (a := t - 1)
    (n := A % p ^ (t - 1)) (k := B % p ^ (t - 1))
    (Nat.mod_lt _ hpt1_pos) (Nat.mod_lt _ hpt1_pos)
  have hdig : ∀ x, ∀ i ∈ range (t - 1), x / p ^ i % p = (x % p ^ (t - 1)) / p ^ i % p := by
    intro x i hi
    have hit : i < t - 1 := Finset.mem_range.mp hi
    have hdiv_mod : x = (x / p ^ (t - 1)) * p ^ (t - 1) + x % p ^ (t - 1) :=
      (Nat.div_add_mod' x (p ^ (t - 1))).symm
    have hpow : p ^ (t - 1) = p ^ (t - 1 - i) * p ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hit)]
    have hpos : 0 < p ^ i := Nat.pow_pos hp.pos
    have hdiv_eq : x = p ^ i * ((x / p ^ (t - 1)) * p ^ (t - 1 - i)) + x % p ^ (t - 1) := by
      calc x = (x / p ^ (t - 1)) * p ^ (t - 1) + x % p ^ (t - 1) := hdiv_mod
        _ = (x / p ^ (t - 1)) * (p ^ (t - 1 - i) * p ^ i) + x % p ^ (t - 1) := by rw [hpow]
        _ = p ^ i * ((x / p ^ (t - 1)) * p ^ (t - 1 - i)) + x % p ^ (t - 1) := by ring
    have hdiv : x / p ^ i = (x / p ^ (t - 1)) * p ^ (t - 1 - i) + (x % p ^ (t - 1)) / p ^ i := by
      conv_lhs => rw [hdiv_eq]
      rw [Nat.mul_add_div hpos]
    rw [hdiv, Nat.add_mod]
    have hdvd_p : p ∣ p ^ (t - 1 - i) := dvd_pow_self p (by omega)
    have hzero : ((x / p ^ (t - 1)) * p ^ (t - 1 - i)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd_p _)
    rw [hzero, zero_add, Nat.mod_mod]
  have hprod_eq : ∏ i ∈ range (t - 1), (A / p ^ i % p).choose (B / p ^ i % p) =
      ∏ i ∈ range (t - 1), ((A % p ^ (t - 1)) / p ^ i % p).choose
        ((B % p ^ (t - 1)) / p ^ i % p) := by
    refine Finset.prod_congr rfl fun i hi => by rw [hdig A i hi, hdig B i hi]
  have h1' : (A.choose B : ZMod p) =
      ((A / p ^ (t - 1)).choose (B / p ^ (t - 1)) : ZMod p) *
        ((∏ i ∈ range (t - 1), (A / p ^ i % p).choose (B / p ^ i % p) : ℕ) : ZMod p) := by
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr h1
    simpa [Nat.cast_prod] using hz
  have h2' : ((A % p ^ (t - 1)).choose (B % p ^ (t - 1)) : ZMod p) =
      ((∏ i ∈ range (t - 1), ((A % p ^ (t - 1)) / p ^ i % p).choose
        ((B % p ^ (t - 1)) / p ^ i % p) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr h2
  rw [h1', hprod_eq, ← h2', hAdiv, hBdiv, hAmod, hBmod]

/-- **Proposition 4.1 (Kronecker product matrix form)**: Under the block-index equivalence
`Fin (p ^ 1) × Fin (p ^ (t - 1)) ≃ Fin (p ^ t)`, `A_{p ^ t}` coincides with
`A_p ⊗ₖ A_{p ^ (t - 1)}`. -/
theorem modMatrix_eq_kroneckerMap {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    (fun (x y : Fin (p ^ 1) × Fin (p ^ (t - 1))) =>
      modMatrix p t (blockIndex ht (Fin.cast (pow_one p) x.1) x.2)
        (blockIndex ht (Fin.cast (pow_one p) y.1) y.2)) =
      (modMatrix p 1 ⊗ₖ modMatrix p (t - 1)) := by
  ext ⟨q₁, r₁⟩ ⟨q₂, r₂⟩
  simpa [Matrix.kroneckerMap] using
    modMatrix_kronecker hp ht (Fin.cast (pow_one p) q₁) (Fin.cast (pow_one p) q₂) r₁ r₂

/-! ### Proposition 4.3 and Lemma 4.2 -/

private lemma descFactorial_mul_choose_eq {A j r : ℕ} :
    (j + r).descFactorial r * A.choose (j + r) = (A - j).descFactorial r * A.choose j := by
  have h1 : ∀ u v : ℕ, (u + v).descFactorial v * u.factorial = (u + v).factorial := by
    intro u v
    induction v with
    | zero => simp
    | succ v ih =>
      rw [show u + (v + 1) = (u + v) + 1 by omega, Nat.succ_descFactorial_succ,
        Nat.factorial_succ]
      calc (u + v + 1) * (u + v).descFactorial v * u.factorial
          = (u + v + 1) * ((u + v).descFactorial v * u.factorial) := by ring
        _ = (u + v + 1) * (u + v).factorial := by rw [ih]
  have hadd : ∀ n a b : ℕ,
      n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
    intro n a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
      ring
  have hmul : ((j + r).descFactorial r * A.choose (j + r)) * j.factorial =
      ((A - j).descFactorial r * A.choose j) * j.factorial := by
    calc ((j + r).descFactorial r * A.choose (j + r)) * j.factorial
        = ((j + r).descFactorial r * j.factorial) * A.choose (j + r) := by ring
      _ = (j + r).factorial * A.choose (j + r) := by rw [h1 j r]
      _ = A.descFactorial (j + r) := (Nat.descFactorial_eq_factorial_mul_choose A (j + r)).symm
      _ = A.descFactorial j * (A - j).descFactorial r := hadd A j r
      _ = (j.factorial * A.choose j) * (A - j).descFactorial r := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = ((A - j).descFactorial r * A.choose j) * j.factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j) hmul

/-- **Proposition 4.3**: For prime `p`, integers `j, k`, and distinct
`a₀, …, a_k ∈ {j, …, p - 1}`, the `(k + 1) × (k + 1)` matrix `M_{r, c} = C(a_c, j + r)`
is invertible over `ZMod p`. -/
theorem isUnit_det_binomSubmatrix {p j k : ℕ} (hp : p.Prime)
    {a : Fin (k + 1) → ℕ} (hge : ∀ c, j ≤ a c) (hlt : ∀ c, a c < p)
    (hinj : Function.Injective a) :
    IsUnit (Matrix.of (fun r c : Fin (k + 1) => ((a c).choose (j + r.1) : ZMod p))).det := by
  have : Fact p.Prime := ⟨hp⟩
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) :=
    Matrix.of fun r c => ((a c).choose (j + r.1) : ZMod p)
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) :=
    Matrix.of fun m r => (Nat.stirlingSecond m.1 r.1 : ZMod p)
  let Drow : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) :=
    Matrix.diagonal fun r => (((j + r.1).descFactorial r.1 : ℕ) : ZMod p)
  let Dcol : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) :=
    Matrix.diagonal fun c => (((a c).choose j : ℕ) : ZMod p)
  let v : Fin (k + 1) → ZMod p := fun c => ((a c - j : ℕ) : ZMod p)
  let V : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) := (Matrix.vandermonde v)ᵀ
  have hprod : (S * Drow) * M = V * Dcol := by
    ext m c
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [Matrix.mul_diagonal, V, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Drow, S, M, Matrix.of_apply]
    have hterm : ∀ r : Fin (k + 1),
        (Nat.stirlingSecond m.1 r.1 : ZMod p) * (((j + r.1).descFactorial r.1 : ℕ) : ZMod p) *
          ((a c).choose (j + r.1) : ZMod p) =
        ((Nat.stirlingSecond m.1 r.1 * (a c - j).descFactorial r.1 : ℕ) : ZMod p) *
          ((a c).choose j : ZMod p) := by
      intro r
      have hnat := descFactorial_mul_choose_eq (A := a c) (j := j) (r := r.1)
      have hcast : (((j + r.1).descFactorial r.1 : ℕ) : ZMod p) *
          ((a c).choose (j + r.1) : ZMod p) =
          (((a c - j).descFactorial r.1 : ℕ) : ZMod p) * ((a c).choose j : ZMod p) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod p)) hnat
      calc (Nat.stirlingSecond m.1 r.1 : ZMod p) *
            (((j + r.1).descFactorial r.1 : ℕ) : ZMod p) *
            ((a c).choose (j + r.1) : ZMod p)
          = (Nat.stirlingSecond m.1 r.1 : ZMod p) *
            ((((j + r.1).descFactorial r.1 : ℕ) : ZMod p) *
              ((a c).choose (j + r.1) : ZMod p)) := by ring
        _ = (Nat.stirlingSecond m.1 r.1 : ZMod p) *
            ((((a c - j).descFactorial r.1 : ℕ) : ZMod p) *
              ((a c).choose j : ZMod p)) := by rw [hcast]
        _ = ((Nat.stirlingSecond m.1 r.1 * (a c - j).descFactorial r.1 : ℕ) : ZMod p) *
            ((a c).choose j : ZMod p) := by push_cast; ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (a c - j) m.1
    have hsum_eq : ∑ r : Fin (k + 1),
          ((Nat.stirlingSecond m.1 r.1 * (a c - j).descFactorial r.1 : ℕ) : ZMod p) =
        ∑ r ∈ range (m.1 + 1),
          ((Nat.stirlingSecond m.1 r * (a c - j).descFactorial r : ℕ) : ZMod p) := by
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        ((Nat.stirlingSecond m.1 r * (a c - j).descFactorial r : ℕ) : ZMod p))]
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt m.2)) fun r _ hnr => ?_
      have hlt_r : m.1 < r := by rw [Finset.mem_range] at hnr; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hlt_r, zero_mul, Nat.cast_zero]
    rw [hsum_eq, ← Nat.cast_sum, ← hpow, Nat.cast_pow]
  have hdet_eq : (S * Drow).det * M.det = V.det * Dcol.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hprod]
  have hV_ne : V.det ≠ 0 := by
    rw [show V.det = (Matrix.vandermonde v).det from Matrix.det_transpose _,
      Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    rw [Finset.mem_Ioi] at hl
    intro hzero
    have hveq : v l = v i := sub_eq_zero.mp hzero
    have hmod : (a l - j) % p = (a i - j) % p := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hveq
    have hltl : a l - j < p := by have := hlt l; omega
    have hlti : a i - j < p := by have := hlt i; omega
    rw [Nat.mod_eq_of_lt hltl, Nat.mod_eq_of_lt hlti] at hmod
    have haeq : a l = a i := by have := hge l; have := hge i; omega
    exact ne_of_gt hl (hinj haeq)
  have hDcol_ne : Dcol.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro c _ hzero
    have hdvd : p ∣ (a c).choose j := (ZMod.natCast_eq_zero_iff _ p).mp hzero
    have hfac_dvd : p ∣ (a c).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (hge c)
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    exact (Nat.not_lt.mpr (hp.dvd_factorial.mp hfac_dvd)) (hlt c)
  have hM_ne : M.det ≠ 0 := by
    intro hM
    rw [hM, mul_zero] at hdet_eq
    exact mul_ne_zero hV_ne hDcol_ne hdet_eq.symm
  exact isUnit_iff_ne_zero.mpr hM_ne

private lemma sum_modMatrix_row_eq_zero {p ℓ : ℕ} (hp : p.Prime) (h1 : 1 ≤ ℓ) (hℓ : ℓ < p) :
    ∑ j ∈ range (ℓ + 1), ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
  have hnat : ∑ j ∈ range (ℓ + 1), (p - 1 - j).choose (p - 1 - ℓ) = p.choose (p - ℓ) := by
    have hreidx : ∑ j ∈ range (ℓ + 1), (p - 1 - j).choose (p - 1 - ℓ) =
        ∑ r ∈ range (ℓ + 1), (r + (p - 1 - ℓ)).choose (p - 1 - ℓ) := by
      refine Finset.sum_nbij (fun j => ℓ - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          dsimp only at h
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun r hr => ⟨ℓ - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
          by dsimp only; have := Finset.mem_range.mp hr; omega⟩)
        (fun j hj => by
          have := Finset.mem_range.mp hj
          congr 1; omega)
    rw [hreidx]
    have hhock := Nat.sum_range_add_choose ℓ (p - 1 - ℓ)
    have h1' : ℓ + (p - 1 - ℓ) + 1 = p := by omega
    have h2' : p - 1 - ℓ + 1 = p - ℓ := by omega
    simpa [h1', h2'] using hhock
  rw [← Nat.cast_sum, hnat]
  exact (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self (by omega) (by omega))

/-- **Lemma 4.2** (strengthened to all `1 ≤ n ≤ p - 1`): For prime `p`, `1 ≤ n < p`, and
`v : Fin p → Bool` not constant on `{0, …, n}`, there exists `ℓ ∈ [⌊n/2⌋ + 1, n]` such that
`(A_p v)_ℓ ≠ 0` in `ZMod p`. -/
theorem exists_modMatrix_mulVec_ne_zero {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n < p)
    (v : Fin p → Bool) (hnc : ∃ i j : Fin p, i.1 ≤ n ∧ j.1 ≤ n ∧ v i ≠ v j) :
    ∃ ℓ : Fin p, n / 2 + 1 ≤ ℓ.1 ∧ ℓ.1 ≤ n ∧
      (modMatrix p 1 *ᵥ fun j : Fin (p ^ 1) => bitVal (ZMod p) (v (Fin.cast (pow_one p) j)))
        (Fin.cast (pow_one p).symm ℓ) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcontra
  push Not at hcontra
  let S₁ : Finset ℕ := (range (n + 1)).filter fun j =>
    if hj : j < p then v ⟨j, hj⟩ = true else False
  let S₀ : Finset ℕ := (range (n + 1)).filter fun j =>
    if hj : j < p then v ⟨j, hj⟩ = false else False
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro j h1 h0
    have h1' := (Finset.mem_filter.mp h1).2
    have h0' := (Finset.mem_filter.mp h0).2
    have hjp : j < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp h1).1)) hnp
    simp only [hjp, ↓reduceDIte] at h1' h0'
    rw [h1'] at h0'
    cases h0'
  have hunion : S₁ ∪ S₀ = range (n + 1) := by
    ext j
    simp only [Finset.mem_union, S₁, S₀, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      have hjp : j < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnp
      cases hv : v ⟨j, hjp⟩
      · right; exact ⟨hj, by simp [hjp, hv]⟩
      · left; exact ⟨hj, by simp [hjp, hv]⟩
  have hcard_sum : #S₁ + #S₀ = n + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  obtain ⟨i₀, j₀, hi₀n, hj₀n, hij⟩ := hnc
  have hS₁_ne : S₁.Nonempty := by
    cases hvi : v i₀ <;> cases hvj : v j₀
    · exact absurd (hvi.trans hvj.symm) hij
    · exact ⟨j₀.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [j₀.2, hvj]⟩⟩
    · exact ⟨i₀.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [i₀.2, hvi]⟩⟩
    · exact absurd (hvi.trans hvj.symm) hij
  have hS₀_ne : S₀.Nonempty := by
    cases hvi : v i₀ <;> cases hvj : v j₀
    · exact absurd (hvi.trans hvj.symm) hij
    · exact ⟨i₀.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [i₀.2, hvi]⟩⟩
    · exact ⟨j₀.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [j₀.2, hvj]⟩⟩
    · exact absurd (hvi.trans hvj.symm) hij
  have hrow_S₁ : ∀ ℓ : ℕ, n / 2 + 1 ≤ ℓ → ℓ ≤ n →
      ∑ j ∈ S₁, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
    intro ℓ hℓlo hℓhi
    have hℓp : ℓ < p := lt_of_le_of_lt hℓhi hnp
    have h0 := hcontra ⟨ℓ, hℓp⟩ hℓlo hℓhi
    rw [Matrix.mulVec, dotProduct] at h0
    have hsum_eq : ∑ j : Fin (p ^ 1),
          modMatrix p 1 (Fin.cast (pow_one p).symm ⟨ℓ, hℓp⟩) j *
            bitVal (ZMod p) (v (Fin.cast (pow_one p) j)) =
        ∑ j ∈ S₁, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) := by
      have h1 : ∑ j : Fin (p ^ 1),
            modMatrix p 1 (Fin.cast (pow_one p).symm ⟨ℓ, hℓp⟩) j *
              bitVal (ZMod p) (v (Fin.cast (pow_one p) j)) =
          ∑ j ∈ range p, if hj : j < p then
            ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) * bitVal (ZMod p) (v ⟨j, hj⟩) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Fintype.sum_equiv (finCongr (pow_one p)) _ _ fun j => ?_
        have hj : j.1 < p := by simpa [pow_one] using j.2
        simp only [finCongr_apply, Fin.val_cast, hj, ↓reduceDIte, modMatrix, pow_one]
        rfl
      rw [h1]
      symm
      refine (Finset.sum_congr rfl fun j hj => ?_).trans
        (Finset.sum_subset (fun j hj => Finset.mem_range.mpr
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Finset.mem_filter.mp hj).1)) hnp)) fun j hj hnj => ?_)
      · have hjp : j < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp hj).1)) hnp
        have hvt : v ⟨j, hjp⟩ = true := by
          have := (Finset.mem_filter.mp hj).2
          simpa [hjp] using this
        simp [hjp, hvt, bitVal]
      · have hjp : j < p := Finset.mem_range.mp hj
        simp only [hjp, ↓reduceDIte]
        by_cases hjn : j ≤ n
        · have hvf : v ⟨j, hjp⟩ = false := by
            cases hv : v ⟨j, hjp⟩
            · rfl
            · exfalso; apply hnj
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hjp, hv]⟩
          simp [hvf, bitVal]
        · have hlt : p - 1 - j < p - 1 - ℓ := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [← hsum_eq]
    exact h0
  have hrow_all : ∀ ℓ : ℕ, n / 2 + 1 ≤ ℓ → ℓ ≤ n →
      ∑ j ∈ range (n + 1), ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
    intro ℓ hℓlo hℓhi
    have hsub : range (ℓ + 1) ⊆ range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · exact sum_modMatrix_row_eq_zero hp (by omega) (lt_of_le_of_lt hℓhi hnp)
    · intro j hj hnj
      have hgt : ℓ < j := by rw [Finset.mem_range] at hnj; omega
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlt : p - 1 - j < p - 1 - ℓ := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hrow_S₀ : ∀ ℓ : ℕ, n / 2 + 1 ≤ ℓ → ℓ ≤ n →
      ∑ j ∈ S₀, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
    intro ℓ hℓlo hℓhi
    have hadd : ∑ j ∈ S₁, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) +
        ∑ j ∈ S₀, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
      rw [← Finset.sum_union hdisj, hunion]
      exact hrow_all ℓ hℓlo hℓhi
    rw [hrow_S₁ ℓ hℓlo hℓhi, zero_add] at hadd
    exact hadd
  -- Choose `T` to be the smaller of `S₁` and `S₀`
  have hexT : ∃ T : Finset ℕ, T ⊆ range (n + 1) ∧ 1 ≤ #T ∧ #T ≤ (n + 1) / 2 ∧
      ∀ ℓ, n / 2 + 1 ≤ ℓ → ℓ ≤ n →
        ∑ j ∈ T, ((p - 1 - j).choose (p - 1 - ℓ) : ZMod p) = 0 := by
    by_cases hle : #S₁ ≤ #S₀
    · exact ⟨S₁, Finset.filter_subset _ _, Finset.Nonempty.card_pos hS₁_ne, by omega, hrow_S₁⟩
    · exact ⟨S₀, Finset.filter_subset _ _, Finset.Nonempty.card_pos hS₀_ne, by omega, hrow_S₀⟩
  obtain ⟨T, hTsub, hTpos, hTle, hTrow⟩ := hexT
  set k := #T - 1
  have hk1 : k + 1 = #T := Nat.sub_add_cancel hTpos
  let e : Fin (k + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hk1])).symm
  let a : Fin (k + 1) → ℕ := fun c => p - 1 - (e c).1
  have hT_le_n : ∀ c : Fin (k + 1), (e c).1 ≤ n := fun c =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hTsub (e c).2))
  have hge : ∀ c, p - 1 - n ≤ a c := fun c => by have := hT_le_n c; dsimp [a]; omega
  have hlt : ∀ c, a c < p := fun c => by dsimp [a]; omega
  have hinj : Function.Injective a := by
    intro c₁ c₂ h
    dsimp [a] at h
    have h1 := hT_le_n c₁; have h2 := hT_le_n c₂
    have heq : (e c₁).1 = (e c₂).1 := by omega
    exact e.injective (Subtype.ext heq)
  have hunit := isUnit_det_binomSubmatrix hp hge hlt hinj
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) :=
    Matrix.of fun r c => ((a c).choose ((p - 1 - n) + r.1) : ZMod p)
  have hM1 : M *ᵥ (fun _ => (1 : ZMod p)) = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct]
    simp only [M, Matrix.of_apply, mul_one, Pi.zero_apply]
    have hr_le : r.1 ≤ k := Nat.le_of_lt_succ r.2
    have hℓlo : n / 2 + 1 ≤ n - r.1 := by omega
    have hℓhi : n - r.1 ≤ n := Nat.sub_le n r.1
    have hrow := hTrow (n - r.1) hℓlo hℓhi
    have hsub_eq : p - 1 - (n - r.1) = (p - 1 - n) + r.1 := by omega
    rw [hsub_eq] at hrow
    rw [← hrow]
    calc ∑ c : Fin (k + 1), ((a c).choose (p - 1 - n + r.1) : ZMod p)
        = ∑ x : T, ((p - 1 - x.1).choose (p - 1 - n + r.1) : ZMod p) :=
            Fintype.sum_equiv e _ _ fun c => rfl
      _ = ∑ j ∈ T, ((p - 1 - j).choose (p - 1 - n + r.1) : ZMod p) :=
            Finset.sum_coe_sort T (fun j => ((p - 1 - j).choose (p - 1 - n + r.1) : ZMod p))
  have h10 : (fun _ : Fin (k + 1) => (1 : ZMod p)) = 0 := by
    have h := congrArg (M⁻¹ *ᵥ ·) hM1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hne : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact hne (congrFun h10 ⟨0, Nat.succ_pos k⟩)

/-! ### Section 4.2: Lemma 4.4 (Fine–Wilf), Lemma 4.5, and Theorem 1.5 -/

private lemma isPeriodicOn_iff_add (n d : ℕ) (hd : 1 ≤ d) (g : ℕ → Bool) :
    IsPeriodicOn n g d ↔ ∀ x, x + d ≤ n → g (x + d) = g x := by
  constructor
  · intro h x hx
    exact h (x + d) x hx (by omega) ⟨1, by omega⟩
  · intro h a b ha hb hdvd
    have hstep : ∀ k x, x + k * d ≤ n → g (x + k * d) = g x := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        have h1 : x + (k + 1) * d = (x + k * d) + d := by ring
        rw [h1, h (x + k * d) (by omega), ih x (by omega)]
    rcases le_total a b with hab | hba
    · obtain ⟨c, hc⟩ := hdvd
      have hc0 : (c : ℤ) ≤ 0 := by
        have : (a : ℤ) - (b : ℤ) ≤ 0 := by omega
        nlinarith
      set k := (-c).toNat
      have hk_eq : (k : ℤ) = -c := by omega
      have hba_eq : b = a + k * d := by
        have : (b : ℤ) = (a : ℤ) + (k : ℤ) * (d : ℤ) := by nlinarith
        exact_mod_cast this
      rw [hba_eq, hstep k a (by omega)]
    · obtain ⟨c, hc⟩ := hdvd
      have hc0 : 0 ≤ (c : ℤ) := by
        have : 0 ≤ (a : ℤ) - (b : ℤ) := by omega
        nlinarith
      set k := c.toNat
      have hk_eq : (k : ℤ) = c := by omega
      have hab_eq : a = b + k * d := by
        have : (a : ℤ) = (b : ℤ) + (k : ℤ) * (d : ℤ) := by nlinarith
        exact_mod_cast this
      rw [hab_eq, hstep k b (by omega)]

/-- **Lemma 4.4 (Fine–Wilf Periodicity Lemma)**: Any Boolean sequence `g` on `{0, …, n}` that is
both `a`-periodic and `b`-periodic with `gcd(a, b) = 1`, `a, b ≥ 1`, and `n ≥ a + b - 2` is
constant on `{0, …, n}`. -/
theorem fine_wilf_periodicity :
    ∀ {a b n : ℕ} {g : ℕ → Bool}, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b - 2 ≤ n →
      IsPeriodicOn n g a → IsPeriodicOn n g b →
      ∀ x ≤ n, ∀ y ≤ n, g x = g y := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    intro n g ha hb hcop hn hpa hpb
    -- WLOG `a ≤ b`
    suffices hle : ∀ a' b' n' (g' : ℕ → Bool), a' + b' = s → a' ≤ b' → 1 ≤ a' → 1 ≤ b' →
        Nat.Coprime a' b' → a' + b' - 2 ≤ n' →
        IsPeriodicOn n' g' a' → IsPeriodicOn n' g' b' →
        ∀ x ≤ n', ∀ y ≤ n', g' x = g' y by
      rcases le_total a b with hab | hba
      · exact hle a b n g hsum hab ha hb hcop (by omega) hpa hpb
      · exact hle b a n g (by omega) hba hb ha hcop.symm (by omega) hpb hpa
    clear hsum hn hpa hpb hcop ha hb a b n g
    intro a b n g hsum hab ha hb hcop hn hpa hpb
    by_cases ha1 : a = 1
    · subst ha1
      intro x hx y hy
      exact hpa x y hx hy (by simp)
    · have hlt : a < b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact h
        · exfalso; exact ha1 (by simpa [Nat.Coprime] using hcop)
      set b' := b - a
      have hb' : 1 ≤ b' := by omega
      have hcop' : Nat.Coprime a b' := by
        have h := (Nat.coprime_self_add_right (m := a) (n := b')).mp
        rw [Nat.add_sub_cancel' (le_of_lt hlt)] at h
        exact h hcop
      have hpa' : IsPeriodicOn (n - a) g a := fun x y hx hy hdvd =>
        hpa x y (by omega) (by omega) hdvd
      have hpb' : IsPeriodicOn (n - a) g b' := by
        rw [isPeriodicOn_iff_add (n - a) b' hb']
        intro x hx
        have hxb : x + b ≤ n := by omega
        have hxa : x + b' + a = x + b := by omega
        have h1 := (isPeriodicOn_iff_add n a ha g).mp hpa (x + b') (by omega)
        have h2 := (isPeriodicOn_iff_add n b hb g).mp hpb x hxb
        rw [hxa] at h1
        exact h1.symm.trans h2
      have hconst_small : ∀ x ≤ n - a, ∀ y ≤ n - a, g x = g y :=
        ih (a + b') (by omega) rfl ha hb' hcop' (by omega) hpa' hpb'
      have h0 : ∀ x ≤ n, g x = g 0 := by
        intro x hx
        have hmod_lt : x % a < a := Nat.mod_lt x (by omega)
        have hmod_le : x % a ≤ n - a := by omega
        have h1 : g x = g (x % a) := by
          refine hpa x (x % a) hx (by omega) ?_
          have hdm : a * (x / a) + x % a = x := Nat.div_add_mod x a
          refine ⟨(x / a : ℕ), ?_⟩
          omega
        exact h1.trans (hconst_small (x % a) hmod_le 0 (Nat.zero_le _))
      intro x hx y hy
      exact (h0 x hx).trans (h0 y hy).symm

/-- **Lemma 4.5**: For any prime `p` and any non-trivial symmetric `f : BooleanFunction n`,
`deg_p(f) ≥ min { n / 2, (1 - 1 / p) * π_p(f) }` (stated over `ℝ`). -/
theorem modDegree_prime_ge_min {p n : ℕ} (hp : p.Prime) {f : BooleanFunction n}
    (hfs : IsSymmetric f) (hnt : IsNonTrivial f) :
    min ((n : ℝ) / 2) ((1 - 1 / (p : ℝ)) * (basePeriod p f : ℝ)) ≤ (modDegree p f : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht_eq, hper, hmin⟩ := basePeriod_eq_pow hp.two_le f
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero] at hper
    obtain ⟨x, y, hxy⟩ := hnt
    apply hxy
    rw [hfs.apply_eq_univariate x, hfs.apply_eq_univariate y]
    exact hper (weight x) (weight y) (weight_le_length x) (weight_le_length y) (by simp)
  have hnot_prev : ¬ IsPeriodic f (p ^ (t - 1)) := hmin (t - 1) (by omega)
  have hpt : p ^ t = p * p ^ (t - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht_pos]
  have hpt1_pos : 0 < p ^ (t - 1) := Nat.pow_pos hp.pos
  let w : Fin (p ^ t) → ZMod p := fun j => (paddedUnivariate f j.1 : ZMod p)
  let α : Fin (p ^ t) → ZMod p := modMatrix p t *ᵥ w
  have hα_eq : ∀ i : Fin (p ^ t), α i = mahlerCoeff p f i.1 := fun i =>
    modMatrix_mulVec_eq_mahlerCoeff hp f i
  -- Block decomposition: `wBlock q r = w (q * p^(t-1) + r)`, `αBlock q r = α (q * p^(t-1) + r)`
  let wBlock : Fin p → Fin (p ^ (t - 1)) → ZMod p :=
    fun q r => w (blockIndex ht_pos q r)
  let αBlock : Fin p → Fin (p ^ (t - 1)) → ZMod p :=
    fun q r => α (blockIndex ht_pos q r)
  let βBlock : Fin p → Fin (p ^ (t - 1)) → ZMod p :=
    fun q r => ∑ q' : Fin p, modMatrix p 1 (Fin.cast (pow_one p).symm q)
      (Fin.cast (pow_one p).symm q') * wBlock q' r
  -- Equation (7) / (9): `αBlock q = A_{p^(t-1)} *ᵥ βBlock q`
  have hαBlock_eq : ∀ q : Fin p, αBlock q = modMatrix p (t - 1) *ᵥ βBlock q := by
    intro q
    ext r
    simp only [αBlock, α, Matrix.mulVec, dotProduct, βBlock]
    let heqiv : (Fin p × Fin (p ^ (t - 1))) ≃ Fin (p ^ t) :=
      { toFun := fun x => blockIndex ht_pos x.1 x.2
        invFun := fun i =>
          (⟨i.1 / p ^ (t - 1), by
            have hi2 : i.1 < p * p ^ (t - 1) := hpt ▸ i.2
            exact (Nat.div_lt_iff_lt_mul hpt1_pos).mpr (by linarith)⟩,
           ⟨i.1 % p ^ (t - 1), Nat.mod_lt _ hpt1_pos⟩)
        left_inv := fun ⟨q', r'⟩ => by
          ext
          · dsimp [blockIndex]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpt1_pos, Nat.div_eq_of_lt r'.2, zero_add]
          · dsimp [blockIndex]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r'.2]
        right_inv := fun i => by
          ext; dsimp [blockIndex]; exact Nat.div_add_mod' i.1 (p ^ (t - 1)) }
    rw [← Fintype.sum_equiv heqiv
      (fun x => modMatrix p t (blockIndex ht_pos q r) (blockIndex ht_pos x.1 x.2) *
        w (blockIndex ht_pos x.1 x.2))
      (fun j => modMatrix p t (blockIndex ht_pos q r) j * w j) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [modMatrix_kronecker hp ht_pos q _ r _, wBlock]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun q' _ => by ring
  -- Split Case I (`p ^ t ≤ n + 1`) vs Case II (`n + 1 < p ^ t`)
  by_cases hcase : p ^ t ≤ n + 1
  · -- Case I: `p ^ t ≤ n + 1` → `deg_p(f) ≥ (p - 1) * p ^ (t - 1) = (1 - 1 / p) * π_p(f)`
    refine le_trans (min_le_right _ _) ?_
    have hdeg_nat : (p - 1) * p ^ (t - 1) ≤ modDegree p f := by
      have hne : αBlock ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ ≠ 0 := by
        intro hzero
        rw [hαBlock_eq, modMatrix_mulVec_eq_zero_iff] at hzero
        have hsum_zero : ∀ r : Fin (p ^ (t - 1)), ∑ q' : Fin p, wBlock q' r = 0 := by
          intro r
          have hr := congrFun hzero r
          simp only [βBlock, Pi.zero_apply] at hr
          have hrow1 : ∀ q' : Fin p,
              modMatrix p 1 (Fin.cast (pow_one p).symm ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩)
                (Fin.cast (pow_one p).symm q') = 1 := by
            intro q'; simp [modMatrix]
          simp_rw [hrow1, one_mul] at hr
          exact hr
        -- For every `r`, `wBlock q' r ∈ {0, 1}` and their sum over `p` terms is `0 mod p`,
        -- so all `wBlock q' r` are equal!
        have hall_eq : ∀ (r : Fin (p ^ (t - 1))) (q₁ q₂ : Fin p),
            univariate f (blockIndex ht_pos q₁ r).1 = univariate f (blockIndex ht_pos q₂ r).1 := by
          intro r
          have hcnt : ∀ q' : Fin p,
              wBlock q' r = bitVal (ZMod p) (univariate f (blockIndex ht_pos q' r).1) := by
            intro q'
            have hle : (blockIndex ht_pos q' r).1 ≤ n := by
              have := (blockIndex ht_pos q' r).2; omega
            simp only [wBlock, w, paddedUnivariate_apply, hle, ↓reduceIte]
            cases univariate f (blockIndex ht_pos q' r).1 <;> simp [bitVal]
          set c := #{q' : Fin p | univariate f (blockIndex ht_pos q' r).1 = true}
          have hc_le : c ≤ p := (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
          have hsum_c : (c : ZMod p) = 0 := by
            rw [← hsum_zero r]
            simp_rw [hcnt]
            have : ∑ q' : Fin p, bitVal (ZMod p) (univariate f (blockIndex ht_pos q' r).1) =
                ∑ q' : Fin p, if univariate f (blockIndex ht_pos q' r).1 = true
                  then (1 : ZMod p) else 0 :=
              Finset.sum_congr rfl fun q' _ => by
                cases univariate f (blockIndex ht_pos q' r).1 <;> simp [bitVal]
            rw [this, Finset.sum_boole]
          have hdvd_c : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp hsum_c
          have hc_or : c = 0 ∨ c = p := by
            rcases Nat.eq_zero_or_pos c with h0 | hpos
            · left; exact h0
            · right; exact le_antisymm hc_le (Nat.le_of_dvd hpos hdvd_c)
          rcases hc_or with hc0 | hcp
          · have hallf : ∀ q' : Fin p, univariate f (blockIndex ht_pos q' r).1 = false := by
              intro q'
              cases hv : univariate f (blockIndex ht_pos q' r).1
              · rfl
              · exfalso
                have hpos : 0 < c := Finset.card_pos.mpr ⟨q', Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hv⟩⟩
                omega
            intro q₁ q₂; rw [hallf q₁, hallf q₂]
          · have hallt : ∀ q' : Fin p, univariate f (blockIndex ht_pos q' r).1 = true := by
              intro q'
              have hfull : Finset.univ.filter
                  (fun q' : Fin p => univariate f (blockIndex ht_pos q' r).1 = true) =
                  Finset.univ :=
                Finset.eq_univ_of_card _ (by simpa [c] using hcp)
              have hmem : q' ∈ Finset.univ.filter
                  (fun q' : Fin p => univariate f (blockIndex ht_pos q' r).1 = true) := by
                rw [hfull]; exact Finset.mem_univ q'
              exact (Finset.mem_filter.mp hmem).2
            intro q₁ q₂; rw [hallt q₁, hallt q₂]
        -- This makes `f` `p ^ (t - 1)`-periodic, contradicting `π_p(f) = p ^ t`!
        apply hnot_prev
        intro a b ha hb hdvd
        have ha' : a % p ^ t ≤ n := by have := Nat.mod_lt a (Nat.pow_pos (n := t) hp.pos); omega
        have hb' : b % p ^ t ≤ n := by have := Nat.mod_lt b (Nat.pow_pos (n := t) hp.pos); omega
        have hfa : univariate f a = univariate f (a % p ^ t) := by
          refine hper a (a % p ^ t) ha ha' ⟨(a / p ^ t : ℕ), ?_⟩
          have := Nat.div_add_mod a (p ^ t); omega
        have hfb : univariate f b = univariate f (b % p ^ t) := by
          refine hper b (b % p ^ t) hb hb' ⟨(b / p ^ t : ℕ), ?_⟩
          have := Nat.div_add_mod b (p ^ t); omega
        rw [hfa, hfb]
        set a' := a % p ^ t; set b' := b % p ^ t
        have ha'lt : a' < p ^ t := Nat.mod_lt a (Nat.pow_pos hp.pos)
        have hb'lt : b' < p ^ t := Nat.mod_lt b (Nat.pow_pos hp.pos)
        have hrem_eq : a' % p ^ (t - 1) = b' % p ^ (t - 1) := by
          have hd1 : a % p ^ (t - 1) = b % p ^ (t - 1) := by
            have hz : (b : ℤ) ≡ (a : ℤ) [ZMOD ((p ^ (t - 1) : ℕ) : ℤ)] :=
              Int.modEq_iff_dvd.mpr hdvd
            exact (Int.natCast_modEq_iff.mp hz).symm
          have hdiv_pow : p ^ (t - 1) ∣ p ^ t := Nat.pow_dvd_pow p (Nat.sub_le t 1)
          rw [Nat.mod_mod_of_dvd a hdiv_pow, Nat.mod_mod_of_dvd b hdiv_pow, hd1]
        let r : Fin (p ^ (t - 1)) := ⟨a' % p ^ (t - 1), Nat.mod_lt _ hpt1_pos⟩
        let q₁ : Fin p := ⟨a' / p ^ (t - 1), by
          rw [hpt] at ha'lt; exact (Nat.div_lt_iff_lt_mul hpt1_pos).mpr (by linarith)⟩
        let q₂ : Fin p := ⟨b' / p ^ (t - 1), by
          rw [hpt] at hb'lt; exact (Nat.div_lt_iff_lt_mul hpt1_pos).mpr (by linarith)⟩
        have ha_idx : (blockIndex ht_pos q₁ r).1 = a' := Nat.div_add_mod' a' (p ^ (t - 1))
        have hb_idx : (blockIndex ht_pos q₂ r).1 = b' := by
          dsimp [blockIndex, q₂, r]; rw [hrem_eq]; exact Nat.div_add_mod' b' (p ^ (t - 1))
        rw [← ha_idx, ← hb_idx]
        exact hall_eq r q₁ q₂
      have hex : ∃ r : Fin (p ^ (t - 1)),
          αBlock ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ r ≠ 0 := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨r, hr⟩ := hex
      set idx := blockIndex ht_pos ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ r
      have hidx_le : idx.1 ≤ n := by have := idx.2; omega
      have hm_ne : mahlerCoeff p f idx.1 ≠ 0 := by rwa [← hα_eq idx]
      have hle_deg := le_modDegree_of_mahlerCoeff_ne_zero hfs hidx_le hm_ne
      have hge_idx : (p - 1) * p ^ (t - 1) ≤ idx.1 := Nat.le_add_right _ _
      exact hge_idx.trans hle_deg
    rw [ht_eq]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : (1 - 1 / (p : ℝ)) * ((p ^ t : ℕ) : ℝ) = (((p - 1) * p ^ (t - 1) : ℕ) : ℝ) := by
      have hp1 : 1 ≤ p := hp.one_le
      rw [hpt]
      push_cast [Nat.cast_sub hp1]
      field_simp
    rw [h1]
    exact_mod_cast hdeg_nat
  · -- Case II: `n + 1 < p ^ t` → `deg_p(f) ≥ n / 2`
    refine le_trans (min_le_left _ _) ?_
    have hn_lt : n + 1 < p ^ t := by omega
    have hpt1_le_n : p ^ (t - 1) ≤ n := by
      by_contra hgt
      exact hnot_prev (isPeriodicOn_of_gt (by omega) _)
    set q := n / p ^ (t - 1)
    set m' := n % p ^ (t - 1)
    have hn_eq : q * p ^ (t - 1) + m' = n := Nat.div_add_mod' n (p ^ (t - 1))
    have hm'_lt : m' < p ^ (t - 1) := Nat.mod_lt n hpt1_pos
    have hq_ge1 : 1 ≤ q := (Nat.one_le_div_iff hpt1_pos).mpr hpt1_le_n
    have hq_lt_p : q < p := by
      rw [hpt] at hn_lt
      exact (Nat.div_lt_iff_lt_mul hpt1_pos).mpr (by linarith)
    -- Helper: Boolean stride vector `wBool ℓ j` padded with `false` above `n`
    let wBool : Fin (p ^ (t - 1)) → Fin p → Bool := fun ℓ j =>
      if (blockIndex ht_pos j ℓ).1 ≤ n then univariate f (blockIndex ht_pos j ℓ).1 else false
    have hw_eq_bool : ∀ (ℓ : Fin (p ^ (t - 1))) (j : Fin p),
        wBlock j ℓ = bitVal (ZMod p) (wBool ℓ j) := by
      intro ℓ j
      simp only [wBlock, w, paddedUnivariate_apply, wBool]
      split_ifs with h
      · cases univariate f (blockIndex ht_pos j ℓ).1 <;> simp [bitVal]
      · simp [bitVal]
    have hβ_eq_Ap : ∀ (ℓ : Fin (p ^ (t - 1))) (i : Fin p),
        βBlock i ℓ =
          (modMatrix p 1 *ᵥ fun j : Fin (p ^ 1) =>
            bitVal (ZMod p) (wBool ℓ (Fin.cast (pow_one p) j)))
            (Fin.cast (pow_one p).symm i) := by
      intro ℓ i
      simp only [βBlock, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (finCongr (pow_one p).symm) _ _ fun j => ?_
      simp only [finCongr_apply, hw_eq_bool]
      rfl
    -- Subcase II-1 vs Subcase II-2
    by_cases hsub1 : ∃ ℓ : Fin (p ^ (t - 1)), ℓ.1 ≤ m' ∧
        ∃ i j : Fin p, i.1 ≤ q ∧ j.1 ≤ q ∧ wBool ℓ i ≠ wBool ℓ j
    · -- Subcase II-1
      obtain ⟨ℓ₀, hℓ₀m', hnc⟩ := hsub1
      obtain ⟨i', hi'lo, hi'hi, hne⟩ := exists_modMatrix_mulVec_ne_zero hp hq_ge1 hq_lt_p
        (wBool ℓ₀) hnc
      have hβne : βBlock i' ℓ₀ ≠ 0 := by rwa [hβ_eq_Ap]
      by_cases hi'lt : i'.1 < q
      · -- `i' < q`: `αBlock i' ≠ 0`, so some `r` has `α (i' * p^(t-1) + r) ≠ 0`
        have hαne : αBlock i' ≠ 0 := by
          intro h0
          rw [hαBlock_eq, modMatrix_mulVec_eq_zero_iff] at h0
          exact hβne (congrFun h0 ℓ₀)
        have hex : ∃ r : Fin (p ^ (t - 1)), αBlock i' r ≠ 0 := by
          by_contra h; push Not at h; exact hαne (funext h)
        obtain ⟨r, hr⟩ := hex
        set idx := blockIndex ht_pos i' r
        have hidx_le : idx.1 ≤ n := by
          have : (i'.1 + 1) * p ^ (t - 1) ≤ q * p ^ (t - 1) :=
            Nat.mul_le_mul_right _ hi'lt
          have hi1 : (i'.1 + 1) * p ^ (t - 1) = i'.1 * p ^ (t - 1) + p ^ (t - 1) := by ring
          dsimp [idx, blockIndex]
          omega
        have hdeg_ge : idx.1 ≤ modDegree p f :=
          le_modDegree_of_mahlerCoeff_ne_zero hfs hidx_le (by rwa [← hα_eq idx])
        have h2 : n ≤ 2 * idx.1 := by
          have h2i : q + 1 ≤ 2 * i'.1 := by omega
          have hq1 : (q + 1) * p ^ (t - 1) = q * p ^ (t - 1) + p ^ (t - 1) := by ring
          have : (q + 1) * p ^ (t - 1) ≤ 2 * (i'.1 * p ^ (t - 1)) := by
            calc (q + 1) * p ^ (t - 1) ≤ (2 * i'.1) * p ^ (t - 1) := Nat.mul_le_mul_right _ h2i
              _ = 2 * (i'.1 * p ^ (t - 1)) := by ring
          dsimp [idx, blockIndex]
          omega
        have h2' : (n : ℝ) ≤ 2 * (modDegree p f : ℝ) := by exact_mod_cast h2.trans (by omega)
        linarith
      · -- `i' = q`: pick minimum `ℓ ≤ m'` with `βBlock i' ℓ ≠ 0`
        have hi'eq : i'.1 = q := by omega
        have hex_nat : ∃ ℓ : ℕ, ∃ hℓ : ℓ < p ^ (t - 1), βBlock i' ⟨ℓ, hℓ⟩ ≠ 0 :=
          ⟨ℓ₀.1, ℓ₀.2, hβne⟩
        set ℓmin := Nat.find hex_nat
        have hℓmin_spec := Nat.find_spec hex_nat
        obtain ⟨hℓmin_lt, hβmin⟩ := hℓmin_spec
        have hℓmin_le_ℓ₀ : ℓmin ≤ ℓ₀.1 := Nat.find_min' hex_nat ⟨ℓ₀.2, hβne⟩
        have hℓmin_le_m' : ℓmin ≤ m' := hℓmin_le_ℓ₀.trans hℓ₀m'
        have hβ_lt_zero : ∀ r : Fin (p ^ (t - 1)), r.1 < ℓmin → βBlock i' r = 0 := by
          intro r hr
          by_contra hne'
          exact Nat.find_min hex_nat hr ⟨r.2, hne'⟩
        have hα_min : αBlock i' ⟨ℓmin, hℓmin_lt⟩ = βBlock i' ⟨ℓmin, hℓmin_lt⟩ := by
          rw [hαBlock_eq, Matrix.mulVec, dotProduct,
            Finset.sum_eq_single (⟨ℓmin, hℓmin_lt⟩ : Fin (p ^ (t - 1)))]
          · rw [modMatrix_diag, one_mul]
          · intro r _ hne'
            rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
            · rw [hβ_lt_zero r hlt, mul_zero]
            · rw [modMatrix_lowerTriangular p (t - 1) hgt, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        set idx := blockIndex ht_pos i' ⟨ℓmin, hℓmin_lt⟩
        have hidx_le : idx.1 ≤ n := by
          dsimp [idx, blockIndex]; rw [hi'eq]; omega
        have hdeg_ge : idx.1 ≤ modDegree p f :=
          le_modDegree_of_mahlerCoeff_ne_zero hfs hidx_le (by
            rw [← hα_eq idx]
            change αBlock i' ⟨ℓmin, hℓmin_lt⟩ ≠ 0
            rw [hα_min]; exact hβmin)
        have h2 : n ≤ 2 * idx.1 := by
          have hq1 : (q + 1) * p ^ (t - 1) = q * p ^ (t - 1) + p ^ (t - 1) := by ring
          have : (q + 1) * p ^ (t - 1) ≤ 2 * (q * p ^ (t - 1)) := by
            have : q + 1 ≤ 2 * q := by omega
            calc (q + 1) * p ^ (t - 1) ≤ (2 * q) * p ^ (t - 1) := Nat.mul_le_mul_right _ this
              _ = 2 * (q * p ^ (t - 1)) := by ring
          dsimp [idx, blockIndex]; rw [hi'eq]; omega
        have h2' : (n : ℝ) ≤ 2 * (modDegree p f : ℝ) := by exact_mod_cast h2.trans (by omega)
        linarith
    · -- Subcase II-2: for every `ℓ ≤ m'`, `wBool ℓ` is constant on `{0, …, q}`
      push Not at hsub1
      -- Since `f` is not `p^(t-1)`-periodic, there exists some `ℓ > m'` where `wBool ℓ` is
      -- non-constant on `{0, …, q - 1}`!
      have hex_nc : ∃ ℓ : ℕ, ∃ hℓ : ℓ < p ^ (t - 1),
          ∃ i j : Fin p, i.1 ≤ q - 1 ∧ j.1 ≤ q - 1 ∧ wBool ⟨ℓ, hℓ⟩ i ≠ wBool ⟨ℓ, hℓ⟩ j := by
        by_contra hconst
        push Not at hconst
        apply hnot_prev
        intro a b ha hb hdvd
        have hrem_eq : a % p ^ (t - 1) = b % p ^ (t - 1) := by
          have hz : (b : ℤ) ≡ (a : ℤ) [ZMOD ((p ^ (t - 1) : ℕ) : ℤ)] :=
            Int.modEq_iff_dvd.mpr hdvd
          exact (Int.natCast_modEq_iff.mp hz).symm
        set ℓ := a % p ^ (t - 1)
        have hℓlt : ℓ < p ^ (t - 1) := Nat.mod_lt a hpt1_pos
        set qa := a / p ^ (t - 1); set qb := b / p ^ (t - 1)
        have ha_eq : qa * p ^ (t - 1) + ℓ = a := Nat.div_add_mod' a (p ^ (t - 1))
        have hb_eq : qb * p ^ (t - 1) + ℓ = b := by
          rw [hrem_eq]; exact Nat.div_add_mod' b (p ^ (t - 1))
        have hqa_le : qa ≤ q := Nat.div_le_div_right ha
        have hqb_le : qb ≤ q := Nat.div_le_div_right hb
        have hqa_p : qa < p := lt_of_le_of_lt hqa_le hq_lt_p
        have hqb_p : qb < p := lt_of_le_of_lt hqb_le hq_lt_p
        have hwa : wBool ⟨ℓ, hℓlt⟩ ⟨qa, hqa_p⟩ = univariate f a := by
          simp [wBool, blockIndex, ha_eq, ha]
        have hwb : wBool ⟨ℓ, hℓlt⟩ ⟨qb, hqb_p⟩ = univariate f b := by
          simp [wBool, blockIndex, hb_eq, hb]
        rw [← hwa, ← hwb]
        by_cases hℓm : ℓ ≤ m'
        · exact hsub1 ⟨ℓ, hℓlt⟩ hℓm ⟨qa, hqa_p⟩ ⟨qb, hqb_p⟩ hqa_le hqb_le
        · have hqa' : qa ≤ q - 1 := by
            by_contra h; have hqaeq : qa = q := by omega
            rw [hqaeq] at ha_eq; omega
          have hqb' : qb ≤ q - 1 := by
            by_contra h; have hqbeq : qb = q := by omega
            rw [hqbeq] at hb_eq; omega
          exact hconst ℓ hℓlt ⟨qa, hqa_p⟩ ⟨qb, hqb_p⟩ hqa' hqb'
      set ℓmin := Nat.find hex_nc
      obtain ⟨hℓmin_lt, hnc⟩ := Nat.find_spec hex_nc
      have hℓmin_gt_m' : m' < ℓmin := by
        by_contra hle
        obtain ⟨i, j, hi, hj, hne⟩ := hnc
        have hℓm' : (⟨ℓmin, hℓmin_lt⟩ : Fin (p ^ (t - 1))).1 ≤ m' := by dsimp; omega
        exact hne (hsub1 ⟨ℓmin, hℓmin_lt⟩ hℓm' i j (by omega) (by omega))
      have hq_ge2 : 2 ≤ q := by
        obtain ⟨i, j, hi, hj, hne⟩ := hnc
        by_contra h
        have hq1 : q = 1 := by omega
        have hi0 : i.1 = 0 := by omega
        have hj0 : j.1 = 0 := by omega
        exact hne (congrArg (wBool ⟨ℓmin, hℓmin_lt⟩) (Fin.ext (hi0.trans hj0.symm)))
      obtain ⟨i', hi'lo, hi'hi, hne⟩ := exists_modMatrix_mulVec_ne_zero hp
        (show 1 ≤ q - 1 by omega) (show q - 1 < p by omega) (wBool ⟨ℓmin, hℓmin_lt⟩) hnc
      have hβne : βBlock i' ⟨ℓmin, hℓmin_lt⟩ ≠ 0 := by rwa [hβ_eq_Ap]
      -- For every `r < ℓmin`, `wBool r` is constant on `{0, …, q - 1}` (hence on `{0, …, i'}`),
      -- so `βBlock i' r = 0`!
      have hβ_lt_zero : ∀ r : Fin (p ^ (t - 1)), r.1 < ℓmin → βBlock i' r = 0 := by
        intro r hr
        have hconst_r : ∀ j : Fin p, j.1 ≤ i'.1 → wBool r j = wBool r ⟨0, hp.pos⟩ := by
          intro j hj
          by_contra hne'
          exact Nat.find_min hex_nc hr ⟨r.2, j, ⟨0, hp.pos⟩, by omega, Nat.zero_le _, hne'⟩
        rw [hβ_eq_Ap, Matrix.mulVec, dotProduct]
        have hsum_eq : ∑ j : Fin (p ^ 1),
              modMatrix p 1 (Fin.cast (pow_one p).symm i') j *
                bitVal (ZMod p) (wBool r (Fin.cast (pow_one p) j)) =
            bitVal (ZMod p) (wBool r ⟨0, hp.pos⟩) *
              ∑ j ∈ range (i'.1 + 1), ((p - 1 - j).choose (p - 1 - i'.1) : ZMod p) := by
          have h1 : ∑ j : Fin (p ^ 1),
                modMatrix p 1 (Fin.cast (pow_one p).symm i') j *
                  bitVal (ZMod p) (wBool r (Fin.cast (pow_one p) j)) =
              ∑ j ∈ range p, if hj : j < p then
                ((p - 1 - j).choose (p - 1 - i'.1) : ZMod p) *
                  bitVal (ZMod p) (wBool r ⟨j, hj⟩) else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Fintype.sum_equiv (finCongr (pow_one p)) _ _ fun j => ?_
            have hj : j.1 < p := by simpa [pow_one] using j.2
            simp only [finCongr_apply, Fin.val_cast, hj, ↓reduceDIte, modMatrix, pow_one]
            rfl
          rw [h1, Finset.mul_sum]
          symm
          refine (Finset.sum_congr rfl fun j hj => ?_).trans
            (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i'.2)) fun j hj hnj => ?_)
          · have hji : j ≤ i'.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hjp : j < p := lt_of_le_of_lt hji i'.2
            simp only [hjp, ↓reduceDIte, hconst_r ⟨j, hjp⟩ hji]
            ring
          · have hjp : j < p := Finset.mem_range.mp hj
            have hgt : i'.1 < j := by rw [Finset.mem_range] at hnj; omega
            have hlt : p - 1 - j < p - 1 - i'.1 := by omega
            simp [hjp, Nat.choose_eq_zero_of_lt hlt]
        have hi'1 : 1 ≤ i'.1 := by omega
        have hrow0 := sum_modMatrix_row_eq_zero hp hi'1 i'.2
        calc ∑ j : Fin (p ^ 1),
              modMatrix p 1 (Fin.cast (pow_one p).symm i') j *
                bitVal (ZMod p) (wBool r (Fin.cast (pow_one p) j))
            = bitVal (ZMod p) (wBool r ⟨0, hp.pos⟩) *
                ∑ j ∈ range (i'.1 + 1), ((p - 1 - j).choose (p - 1 - i'.1) : ZMod p) := hsum_eq
          _ = 0 := by rw [hrow0, mul_zero]
      have hα_min : αBlock i' ⟨ℓmin, hℓmin_lt⟩ = βBlock i' ⟨ℓmin, hℓmin_lt⟩ := by
        rw [hαBlock_eq, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single (⟨ℓmin, hℓmin_lt⟩ : Fin (p ^ (t - 1)))]
        · rw [modMatrix_diag, one_mul]
        · intro r _ hne'
          rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
          · rw [hβ_lt_zero r hlt, mul_zero]
          · rw [modMatrix_lowerTriangular p (t - 1) hgt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      set idx := blockIndex ht_pos i' ⟨ℓmin, hℓmin_lt⟩
      have hidx_le : idx.1 ≤ n := by
        have h1 : (i'.1 + 1) * p ^ (t - 1) ≤ q * p ^ (t - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hlt_n : idx.1 < n + 1 := by
          calc idx.1 = i'.1 * p ^ (t - 1) + ℓmin := rfl
            _ < i'.1 * p ^ (t - 1) + p ^ (t - 1) := Nat.add_lt_add_left hℓmin_lt _
            _ = (i'.1 + 1) * p ^ (t - 1) := by ring
            _ ≤ q * p ^ (t - 1) := h1
            _ ≤ n := Nat.div_mul_le_self n (p ^ (t - 1))
            _ < n + 1 := Nat.lt_succ_self n
        omega
      have hdeg_ge : idx.1 ≤ modDegree p f :=
        le_modDegree_of_mahlerCoeff_ne_zero hfs hidx_le (by
          rw [← hα_eq idx]
          change αBlock i' ⟨ℓmin, hℓmin_lt⟩ ≠ 0
          rw [hα_min]; exact hβne)
      have h2 : n ≤ 2 * idx.1 := by
        have h2i : q ≤ 2 * i'.1 := by omega
        have : q * p ^ (t - 1) ≤ 2 * (i'.1 * p ^ (t - 1)) := by
          calc q * p ^ (t - 1) ≤ (2 * i'.1) * p ^ (t - 1) := Nat.mul_le_mul_right _ h2i
            _ = 2 * (i'.1 * p ^ (t - 1)) := by ring
        dsimp [idx, blockIndex]
        omega
      have h2' : (n : ℝ) ≤ 2 * (modDegree p f : ℝ) := by exact_mod_cast h2.trans (by omega)
      linarith

/-- **Theorem 1.5**: Let `m` be a composite integer with two distinct prime factors `p` and `q`.
Then for any non-trivial symmetric Boolean function `f : BooleanFunction n`,
`deg_m(f) ≥ n / (2 + 1 / (p - 1) + 1 / (q - 1))`. -/
theorem theorem_1_5 {m p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) {f : BooleanFunction n}
    (hfs : IsSymmetric f) (hnt : IsNonTrivial f) :
    (n : ℝ) / (2 + 1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) ≤ (modDegree m f : ℝ) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqm : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have hdeg_pq : modDegree (p * q) f ≤ modDegree m f := modDegree_le_of_dvd hpqm f
  have hdeg_max : modDegree (p * q) f = max (modDegree p f) (modDegree q f) :=
    modDegree_mul_of_coprime hcop f
  have hdeg_p : (modDegree p f : ℝ) ≤ (modDegree m f : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans (hdeg_max ▸ hdeg_pq)
  have hdeg_q : (modDegree q f : ℝ) ≤ (modDegree m f : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans (hdeg_max ▸ hdeg_pq)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    linarith
  have hden_pos : (0 : ℝ) < 2 + 1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1) := by positivity
  by_cases hhalf : (n : ℝ) / 2 ≤ max (modDegree p f : ℝ) (modDegree q f : ℝ)
  · have hmax_le : max (modDegree p f : ℝ) (modDegree q f : ℝ) ≤ (modDegree m f : ℝ) :=
      max_le hdeg_p hdeg_q
    have hfrac : (n : ℝ) / (2 + 1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1)) ≤ (n : ℝ) / 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden_ge : (2 : ℝ) ≤ 2 + 1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1) := by
        have : 0 < 1 / ((p : ℝ) - 1) + 1 / ((q : ℝ) - 1) := by positivity
        linarith
      exact div_le_div_of_nonneg_left hn0 (by norm_num) hden_ge
    exact hfrac.trans (hhalf.trans hmax_le)
  · push Not at hhalf
    have hp_lt : (modDegree p f : ℝ) < (n : ℝ) / 2 := lt_of_le_of_lt (le_max_left _ _) hhalf
    have hq_lt : (modDegree q f : ℝ) < (n : ℝ) / 2 := lt_of_le_of_lt (le_max_right _ _) hhalf
    have hbp := modDegree_prime_ge_min hp hfs hnt
    have hbq := modDegree_prime_ge_min hq hfs hnt
    have hdeg_pip : (1 - 1 / (p : ℝ)) * (basePeriod p f : ℝ) ≤ (modDegree m f : ℝ) := by
      have : (1 - 1 / (p : ℝ)) * (basePeriod p f : ℝ) ≤ (modDegree p f : ℝ) := by
        rcases min_cases ((n : ℝ) / 2) ((1 - 1 / (p : ℝ)) * (basePeriod p f : ℝ)) with
          ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      exact this.trans hdeg_p
    have hdeg_piq : (1 - 1 / (q : ℝ)) * (basePeriod q f : ℝ) ≤ (modDegree m f : ℝ) := by
      have : (1 - 1 / (q : ℝ)) * (basePeriod q f : ℝ) ≤ (modDegree q f : ℝ) := by
        rcases min_cases ((n : ℝ) / 2) ((1 - 1 / (q : ℝ)) * (basePeriod q f : ℝ)) with
          ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · linarith
      exact this.trans hdeg_q
    -- Apply Fine–Wilf (Lemma 4.4): `π_p(f) + π_q(f) > n + 2` (so `n ≤ π_p(f) + π_q(f)`)
    obtain ⟨tp, htp, hper_p, _⟩ := basePeriod_eq_pow hp.two_le f
    obtain ⟨tq, htq, hper_q, _⟩ := basePeriod_eq_pow hq.two_le f
    have hcop_pi : Nat.Coprime (basePeriod p f) (basePeriod q f) := by
      rw [htp, htq]
      exact hcop.pow tp tq
    have hpip_pos : 1 ≤ basePeriod p f := by rw [htp]; exact Nat.pow_pos hp.pos
    have hpiq_pos : 1 ≤ basePeriod q f := by rw [htq]; exact Nat.pow_pos hq.pos
    have hsum_gt : n < basePeriod p f + basePeriod q f := by
      by_contra hle
      have hn_ge : basePeriod p f + basePeriod q f - 2 ≤ n := by omega
      have hconst := fine_wilf_periodicity hpip_pos hpiq_pos hcop_pi hn_ge
        (htp ▸ hper_p) (htq ▸ hper_q)
      obtain ⟨x, y, hxy⟩ := hnt
      apply hxy
      rw [hfs.apply_eq_univariate x, hfs.apply_eq_univariate y]
      exact hconst (weight x) (weight_le_length x) (weight y) (weight_le_length y)
    have hsumR : (n : ℝ) ≤ (basePeriod p f : ℝ) + (basePeriod q f : ℝ) := by
      exact_mod_cast le_of_lt hsum_gt
    -- `π_p ≤ (p / (p - 1)) * deg_m(f) = (1 + 1 / (p - 1)) * deg_m(f)`
    have hcp : (1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
      have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hp1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1
      field_simp; ring
    have hcq : (1 - 1 / (q : ℝ)) * (1 + 1 / ((q : ℝ) - 1)) = 1 := by
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
      have hq1ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1
      field_simp; ring
    have hpip_le : (basePeriod p f : ℝ) ≤ (1 + 1 / ((p : ℝ) - 1)) * (modDegree m f : ℝ) := by
      have hpos : (0 : ℝ) < 1 + 1 / ((p : ℝ) - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdeg_pip hpos.le
      have hlhs : (1 + 1 / ((p : ℝ) - 1)) * ((1 - 1 / (p : ℝ)) * (basePeriod p f : ℝ)) =
          (basePeriod p f : ℝ) := by
        rw [← mul_assoc, mul_comm (1 + 1 / ((p : ℝ) - 1)), hcp, one_mul]
      linarith
    have hpiq_le : (basePeriod q f : ℝ) ≤ (1 + 1 / ((q : ℝ) - 1)) * (modDegree m f : ℝ) := by
      have hpos : (0 : ℝ) < 1 + 1 / ((q : ℝ) - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hdeg_piq hpos.le
      have hlhs : (1 + 1 / ((q : ℝ) - 1)) * ((1 - 1 / (q : ℝ)) * (basePeriod q f : ℝ)) =
          (basePeriod q f : ℝ) := by
        rw [← mul_assoc, mul_comm (1 + 1 / ((q : ℝ) - 1)), hcq, one_mul]
      linarith
    rw [div_le_iff₀ hden_pos]
    linarith

end Papers.lipics_icalp_2020_100

end
