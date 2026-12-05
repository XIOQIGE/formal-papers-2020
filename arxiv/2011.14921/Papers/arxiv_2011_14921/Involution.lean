module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiland Schmale, "A nice involution for
   multivariable polynomial rings", arXiv:2011.14921, https://arxiv.org/abs/2011.14921. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2011_14921.Recursions
public import Papers.arxiv_2011_14921.ToeplitzMatrix

import Mathlib.Tactic.Ring

/-!
# The Toeplitz Minor Involution on Multivariable Polynomial Rings

This module defines the `R`-algebra substitution endomorphism `toeplitzPhi n R` on
`MvPolynomial (Fin n) R` sending each variable `x_k` to the principal Toeplitz minor `m_k`, proves
that it is an involution, and constructs the bundled `R`-algebra automorphism `toeplitzPhiEquiv`,
formalized under standard Lean axioms.

## Main declarations

- `toeplitzPhi`, `toeplitzPhiRingHom`: the `R`-algebra and ring substitution endomorphisms sending
  `x_k` to `m_k`.
- `toeplitzPhi_varSeq`, `toeplitzPhi_minorPoly`: action of `toeplitzPhi` on `varSeq` and
  `minorPoly` for `k ≤ n`.
- `toeplitzPhi_comp_self`, `toeplitzPhiRingHom_comp_self`, `toeplitzPhi_involutive`,
  `toeplitzPhiEquiv`: the involution theorems and bundled `R`-algebra equivalence.
- `toeplitzPhi_eq_id_of_le_one`, `toeplitzPhi_ne_id_of_two_le`,
  `toeplitzPhi_minorPoly_one_two_ne`, `toeplitzPhi_concrete_three_int`,
  `toeplitzPhi_concrete_four_zmod`: nontriviality, bound sharpness, and concrete evaluation
  witnesses.

## Source correspondence

Corresponds to the definition of the substitution ring endomorphism sending `x_k` to `m_k`, the
involution statement, and the inductive proof via the mutual recursive formulas for `m_k` and
`x_k` in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14921

section Endomorphism

/-- The `R`-algebra endomorphism of `MvPolynomial (Fin n) R` sending each variable `x_k`
(`1 ≤ k ≤ n`) to the `k`-th principal Toeplitz minor `minorPoly n R k`. -/
noncomputable def toeplitzPhi (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i : Fin n ↦ minorPoly n R ((i : ℕ) + 1)

/-- Definitional equation for `toeplitzPhi`. -/
theorem toeplitzPhi_def (n : ℕ) (R : Type*) [CommRing R] :
    toeplitzPhi n R = MvPolynomial.aeval fun i : Fin n ↦ minorPoly n R ((i : ℕ) + 1) :=
  rfl

/-- Applying `toeplitzPhi n R` to `MvPolynomial.X i` yields `minorPoly n R ((i : ℕ) + 1)`. -/
@[simp, grind =]
theorem toeplitzPhi_X (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    toeplitzPhi n R (MvPolynomial.X i) = minorPoly n R ((i : ℕ) + 1) := by
  rw [toeplitzPhi_def, MvPolynomial.aeval_X]

/-- Applying `toeplitzPhi n R` fixes constant polynomials `MvPolynomial.C r`. -/
theorem toeplitzPhi_C (n : ℕ) (R : Type*) [CommRing R] (r : R) :
    toeplitzPhi n R (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [toeplitzPhi_def, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- The underlying ring endomorphism of `toeplitzPhi n R` on `MvPolynomial (Fin n) R`. -/
noncomputable def toeplitzPhiRingHom (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R :=
  (toeplitzPhi n R).toRingHom

/-- Definitional equation for `toeplitzPhiRingHom`. -/
theorem toeplitzPhiRingHom_def (n : ℕ) (R : Type*) [CommRing R] :
    toeplitzPhiRingHom n R = (toeplitzPhi n R).toRingHom :=
  rfl

/-- Applying `toeplitzPhiRingHom n R` agrees pointwise with `toeplitzPhi n R`. -/
@[simp, grind =]
theorem toeplitzPhiRingHom_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    toeplitzPhiRingHom n R p = toeplitzPhi n R p :=
  rfl

end Endomorphism

section Involution

/-- For `k ≤ n`, `toeplitzPhi n R` maps the padded variable `varSeq n R k` to `minorPoly n R k`.
-/
theorem toeplitzPhi_varSeq {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ n) :
    toeplitzPhi n R (varSeq n R k) = minorPoly n R k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [varSeq_zero, map_one, minorPoly_zero]
  · rw [varSeq_of_pos_le hk0 hk, toeplitzPhi_X]
    congr 1
    dsimp only
    omega

/-- For `k ≤ n`, `toeplitzPhi n R` maps the principal minor `minorPoly n R k` back to
`varSeq n R k`, proved by strong induction using the mutual recursive formulas. -/
theorem toeplitzPhi_minorPoly {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ n) :
    toeplitzPhi n R (minorPoly n R k) = varSeq n R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [minorPoly_zero, map_one, varSeq_zero]
    · rw [minorPoly_eq_sum hk0, map_sum, varSeq_eq_sum hk0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi1 : 1 ≤ i := hi.1
      have hik : i ≤ k := hi.2
      have hin : i ≤ n := hik.trans hk
      have hsublt : k - i < k := by omega
      have hsuble : k - i ≤ n := by omega
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
      rw [toeplitzPhi_varSeq hin, ih (k - i) hsublt hsuble]

/-- Applying `toeplitzPhi n R` twice fixes `varSeq n R k` for `k ≤ n`. -/
theorem toeplitzPhi_toeplitzPhi_varSeq {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ n) :
    toeplitzPhi n R (toeplitzPhi n R (varSeq n R k)) = varSeq n R k := by
  rw [toeplitzPhi_varSeq hk, toeplitzPhi_minorPoly hk]

/-- Applying `toeplitzPhi n R` twice fixes each variable `MvPolynomial.X i`. -/
theorem toeplitzPhi_toeplitzPhi_X (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    toeplitzPhi n R (toeplitzPhi n R (MvPolynomial.X i)) = MvPolynomial.X i := by
  rw [toeplitzPhi_X, toeplitzPhi_minorPoly i.isLt, varSeq_succ_fin]

/-- Composing `toeplitzPhi n R` with itself yields the identity `R`-algebra endomorphism on
`MvPolynomial (Fin n) R`. -/
theorem toeplitzPhi_comp_self (n : ℕ) (R : Type*) [CommRing R] :
    (toeplitzPhi n R).comp (toeplitzPhi n R) = AlgHom.id R (MvPolynomial (Fin n) R) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  exact toeplitzPhi_toeplitzPhi_X n R i

/-- Composing `toeplitzPhiRingHom n R` with itself yields the identity ring endomorphism on
`MvPolynomial (Fin n) R`. -/
theorem toeplitzPhiRingHom_comp_self (n : ℕ) (R : Type*) [CommRing R] :
    (toeplitzPhiRingHom n R).comp (toeplitzPhiRingHom n R) =
      RingHom.id (MvPolynomial (Fin n) R) := by
  rw [toeplitzPhiRingHom_def]
  exact congrArg AlgHom.toRingHom (toeplitzPhi_comp_self n R)

/-- `toeplitzPhi n R` is an involution on `MvPolynomial (Fin n) R`. -/
theorem toeplitzPhi_involutive (n : ℕ) (R : Type*) [CommRing R] :
    Function.Involutive (toeplitzPhi n R) := by
  intro p
  simpa using DFunLike.congr_fun (toeplitzPhi_comp_self n R) p

/-- Applying `toeplitzPhi n R` twice to any polynomial `p` returns `p`. -/
@[simp, grind =]
theorem toeplitzPhi_apply_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    toeplitzPhi n R (toeplitzPhi n R p) = p :=
  toeplitzPhi_involutive n R p

/-- The bundled `R`-algebra automorphism of `MvPolynomial (Fin n) R` induced by `toeplitzPhi n R`.
-/
noncomputable def toeplitzPhiEquiv (n : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (toeplitzPhi n R) (toeplitzPhi n R)
    (toeplitzPhi_comp_self n R) (toeplitzPhi_comp_self n R)

/-- Definitional equation for `toeplitzPhiEquiv`. -/
theorem toeplitzPhiEquiv_def (n : ℕ) (R : Type*) [CommRing R] :
    toeplitzPhiEquiv n R =
      AlgEquiv.ofAlgHom (toeplitzPhi n R) (toeplitzPhi n R)
        (toeplitzPhi_comp_self n R) (toeplitzPhi_comp_self n R) :=
  rfl

/-- Applying `toeplitzPhiEquiv n R` to `p` equals `toeplitzPhi n R p`. -/
@[simp, grind =]
theorem toeplitzPhiEquiv_apply (n : ℕ) (R : Type*) [CommRing R] (p : MvPolynomial (Fin n) R) :
    toeplitzPhiEquiv n R p = toeplitzPhi n R p :=
  rfl

/-- Applying the inverse of `toeplitzPhiEquiv n R` to `p` equals `toeplitzPhi n R p`. -/
@[simp, grind =]
theorem toeplitzPhiEquiv_symm_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : MvPolynomial (Fin n) R) :
    (toeplitzPhiEquiv n R).symm p = toeplitzPhi n R p :=
  rfl

/-- Coercing `toeplitzPhiEquiv n R` to an `R`-algebra endomorphism recovers `toeplitzPhi n R`. -/
theorem toeplitzPhiEquiv_toAlgHom (n : ℕ) (R : Type*) [CommRing R] :
    (toeplitzPhiEquiv n R).toAlgHom = toeplitzPhi n R :=
  rfl

/-- `toeplitzPhiEquiv n R` is self-inverse as an `R`-algebra equivalence. -/
theorem toeplitzPhiEquiv_symm (n : ℕ) (R : Type*) [CommRing R] :
    (toeplitzPhiEquiv n R).symm = toeplitzPhiEquiv n R :=
  rfl

end Involution

section Witnesses

/-- When `n ≤ 1`, `toeplitzPhi n R` coincides with the identity `R`-algebra endomorphism. -/
theorem toeplitzPhi_eq_id_of_le_one {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    toeplitzPhi n R = AlgHom.id R (MvPolynomial (Fin n) R) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  have hi : (i : ℕ) = 0 := by omega
  rw [AlgHom.id_apply, toeplitzPhi_X, hi, Nat.zero_add, minorPoly_one]
  rw [← varSeq_succ_fin i, hi]

/-- For `2 ≤ n` and any nontrivial commutative ring `R`, `toeplitzPhi n R` is not the identity
endomorphism. -/
theorem toeplitzPhi_ne_id_of_two_le {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    toeplitzPhi n R ≠ AlgHom.id R (MvPolynomial (Fin n) R) := by
  intro h
  have hx := DFunLike.congr_fun h (MvPolynomial.X ⟨1, hn⟩)
  rw [toeplitzPhi_X, AlgHom.id_apply] at hx
  have hidx : ((⟨1, hn⟩ : Fin n) : ℕ) + 1 = 2 := rfl
  rw [hidx, minorPoly_two_eq_X hn] at hx
  let v : Fin n → R := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  have hev := congrArg (MvPolynomial.eval v) hx
  simp only [map_sub, map_pow, MvPolynomial.eval_X, v] at hev
  simp at hev

/-- Sharpness witness for the bound `k ≤ n` in `toeplitzPhi_minorPoly`: at `n = 1` and `k = 2`,
`toeplitzPhi 1 ℤ (minorPoly 1 ℤ 2) ≠ varSeq 1 ℤ 2`. -/
theorem toeplitzPhi_minorPoly_one_two_ne :
    toeplitzPhi 1 ℤ (minorPoly 1 ℤ 2) ≠ varSeq 1 ℤ 2 := by
  intro h
  rw [minorPoly_two, varSeq_of_pos_le (by decide) (by decide), varSeq_of_gt (by decide)] at h
  rw [sub_zero, map_pow, toeplitzPhi_X] at h
  have hidx : ((⟨1 - 1, by decide⟩ : Fin 1) : ℕ) + 1 = 1 := rfl
  rw [hidx, minorPoly_one, varSeq_of_pos_le (by decide) (by decide)] at h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ))) h
  simp at hev

/-- Concrete verification on `MvPolynomial (Fin 3) ℤ` that `toeplitzPhi 3 ℤ` maps `m_3` back to
`x_3` and acts involutively on `x_1 x_3 + 3 x_2^2`. -/
theorem toeplitzPhi_concrete_three_int :
    toeplitzPhi 3 ℤ
        (MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) =
      MvPolynomial.X 2 ∧
      toeplitzPhi 3 ℤ
          (toeplitzPhi 3 ℤ (MvPolynomial.X 0 * MvPolynomial.X 2 + 3 * MvPolynomial.X 1 ^ 2)) =
        MvPolynomial.X 0 * MvPolynomial.X 2 + 3 * MvPolynomial.X 1 ^ 2 := by
  refine ⟨?_, toeplitzPhi_apply_apply 3 ℤ _⟩
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toeplitzPhi_X]
  change minorPoly 3 ℤ 1 ^ 3 - 2 * minorPoly 3 ℤ 1 * minorPoly 3 ℤ 2 + minorPoly 3 ℤ 3 =
    MvPolynomial.X 2
  rw [minorPoly_one_eq_X (by decide), minorPoly_two_eq_X (by decide),
    minorPoly_three_eq_X (by decide)]
  change MvPolynomial.X 0 ^ 3 -
      2 * MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) +
      (MvPolynomial.X 0 ^ 3 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) =
    MvPolynomial.X 2
  ring

/-- Concrete verification over `ZMod 5` in `4` variables that `toeplitzPhi 4 (ZMod 5)` maps
`minorPoly 4 (ZMod 5) 4` to `MvPolynomial.X 3` and squares to the identity. -/
theorem toeplitzPhi_concrete_four_zmod :
    toeplitzPhi 4 (ZMod 5) (minorPoly 4 (ZMod 5) 4) = MvPolynomial.X 3 ∧
      (toeplitzPhi 4 (ZMod 5)).comp (toeplitzPhi 4 (ZMod 5)) =
        AlgHom.id (ZMod 5) (MvPolynomial (Fin 4) (ZMod 5)) := by
  refine ⟨?_, toeplitzPhi_comp_self 4 (ZMod 5)⟩
  rw [toeplitzPhi_minorPoly (by decide), varSeq_of_pos_le (by decide) (by decide)]
  rfl

end Witnesses

end Papers.arxiv_2011_14921
