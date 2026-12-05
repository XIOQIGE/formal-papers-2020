module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor J. W. Guo, Ji-Cai Liu, Michael J.
   Schlosser, "An extension of a supercongruence of Long and Ramakrishna", arXiv:2012.13672,
   https://arxiv.org/abs/2012.13672v1, DOI: https://doi.org/10.1090/proc/16179. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_13672.Theorem2LHS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Prefactor Congruence and Rational Pochhammer Supercongruence (`arXiv:2012.13672v1`)

Second half of the local $5$th-cyclotomic congruences in $\mathbb{Z}_{(p)}[\zeta_5]$ and descent
to $\mathbb{Z}_{(p)}$ from Section 3 (, `\eqref{new-3}`–`\eqref{new-7}`) of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **Prefactor congruence modulo $p^5$ (`liu_seven_six_prefactor_mod_pow_five`)**: proves
   `\eqref{new-3}`–`\eqref{new-6}` via the $5$th-cyclotomic triple product identity
   (`NumberTheory.fifth_root_triple_prod`).
2. **Rational Pochhammer supercongruence (`theorem2_pochhammer_supercongruence`)**: combines the
   LHS, RHS, and prefactor congruences in $\mathbb{Z}_{(p)}[\zeta_5]$ and descends to
   $\mathbb{Z}_{(p)}$ via `NumberTheory.monicAdjoin_pow_dvd_of_dvd`, establishing `\eqref{new-7}`.

## Main declarations

- `Papers.arxiv_2012_13672.liu_seven_six_prefactor_mod_pow_five`
- `Papers.arxiv_2012_13672.theorem2_pochhammer_supercongruence`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{new-3}`–`\eqref{new-7}`):
  `liu_seven_six_prefactor_mod_pow_five`, `theorem2_pochhammer_supercongruence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-- **Prefactor congruence modulo $p^5$**: for an odd prime $p$ and integer $r \le 1$ with
$\gcd(r, 3) = 1$, $3 \mid p + r$, and $3 - r \le p$, the Pochhammer prefactor on the right-hand
side of Liu's specialization lifts to $\mathbb{Z}_{(p)}[\zeta_5]$ and is congruent modulo $p^5$ to
$\frac{(-1)^n 10 p^4}{81} \cdot \frac{(1 + r / 3)_{n - 1} (1 + 2 r / 3)_{(p - 2 r - 3) / 3}^3
(1)_{(p + r) / 3}^3}{(1)_n^4}$. -/
theorem liu_seven_six_prefactor_mod_pow_five {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let mIdx : ℕ := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx : ℕ := (((p : ℤ) + r) / 3).toNat
    let t : cyclo5Field := (r : cyclo5Field) / 3
    let a : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root / 3
    let b : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 2 / 3
    let c : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 3 / 3
    ∃ pref : cyclo5Local p,
      NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly pref =
        ((ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + t) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
            (a + b + 2 - liuUpperIndex r - t) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
            (a + c + 2 - liuUpperIndex r - t) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
            (b + c + 2 - liuUpperIndex r - t)) /
        ((ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + a) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + b) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval (1 + c) *
          (ascPochhammer cyclo5Field (liuTruncIndex r p)).eval
            (a + b + c + 1 - liuUpperIndex r - 2 * t)) ∧
      ∃ targR : Rat.pLocalSubring p,
        (targR : ℚ) = ((-1 : ℚ) ^ (liuTruncIndex r p) * 10 * (p : ℚ) ^ 4 / 81) *
          ((ascPochhammer ℚ (liuTruncIndex r p - 1)).eval (1 + (r : ℚ) / 3) *
            ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
            ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
            ((ascPochhammer ℚ (liuTruncIndex r p)).eval 1) ^ 4) ∧
        (p : Rat.pLocalSubring p) ^ 4 ∣ targR ∧
        (p : cyclo5Local p) ^ 5 ∣
          pref - AdjoinRoot.of _ targR := by
  intro mIdx kIdx t a b c
  let K := cyclo5Field; let R := Rat.pLocalSubring p; let S := cyclo5Local p
  let ζ : K := cyclo5Root; let ζS : S := AdjoinRoot.root _
  let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat; let m : ℕ := (1 - r).toNat
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly
  let ofS : R →+* S := AdjoinRoot.of _
  have hζS : 1 + ζS + ζS ^ 2 + ζS ^ 3 + ζS ^ 4 = 0 := NumberTheory.cyclo5Poly_root_sum R
  have hζK : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := NumberTheory.cyclo5Poly_root_sum ℚ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h3n, hm_eq, hn_pos, hn_lt, _, _, hp3⟩ := thm2_arith hr_le hr_coprime hp hp_mod hp_ge
  obtain ⟨h3mIdx, h3kIdx, hsplit_n⟩ := thm2_arith_odd hr_le hr_coprime hp hp2 hp_mod hp_ge
  have h3cop : (3 : ℕ).Coprime p := coprime_three_of_ne_three hp hp3
  let r3 : R := ⟨(r : ℚ) / 3, int_div_nat_mem_pLocalSubring r (by decide) h3cop⟩
  let r23 : R := ⟨(2 * (r : ℚ)) / 3, by
    have h := int_div_nat_mem_pLocalSubring (p := p) (d := 3) (2 * r) (by decide) h3cop
    simpa only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] using h⟩
  let c13 : R := ⟨(1 : ℚ) / 3, int_div_nat_mem_pLocalSubring 1 (by decide) h3cop⟩
  let c23 : R := ⟨(2 : ℚ) / 3, int_div_nat_mem_pLocalSubring 2 (by decide) h3cop⟩
  let c10_81 : R := ⟨(10 : ℚ) / 81, by
    have h81 : (81 : ℕ).Coprime p := by
      simpa only [show (81 : ℕ) = 3 ^ 4 by decide] using h3cop.pow_left 4
    exact int_div_nat_mem_pLocalSubring 10 (by decide) h81⟩
  have hφr3 : emb (ofS r3) = t := by
    simpa only [t, Nat.cast_ofNat] using
      monicAdjoinToRat_cyclo5_of_int_div_nat p 3 r (by decide) h3cop
  have hφr23 : emb (ofS r23) = 2 * (r : K) / 3 := by
    rw [monicAdjoinToRat_cyclo5_of_eq]; change ((2 * (r : ℚ) / 3 : ℚ) : K) = _; push_cast; rfl
  have hφc23 : emb (ofS c23) = (2 : K) / 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      monicAdjoinToRat_cyclo5_of_int_div_nat p 3 2 (by decide) h3cop
  have hφζ : emb ζS = ζ := NumberTheory.monicAdjoinToRat_root p NumberTheory.cyclo5Poly
  have h3nK : 3 * (n : K) = 2 * (p : K) - (r : K) := by exact_mod_cast h3n
  have hmK : (m : K) = 1 - (r : K) := by exact_mod_cast hm_eq
  have h1r3_split : (ascPochhammer R n).eval (1 + r3) =
      (p : R) * (c23 * (ascPochhammer R (n - 1)).eval (1 + r3)) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, ascPochhammer_succ_eval]
    have hlast : 1 + r3 + ((n - 1 : ℕ) : R) = (p : R) * c23 := by
      apply Subtype.ext
      change 1 + (r : ℚ) / 3 + ((n - 1 : ℕ) : ℚ) = (p : ℚ) * ((2 : ℚ) / 3)
      have hQ : 3 * (n : ℚ) = 2 * (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
      rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
    rw [hlast]; ring
  let splitFactor : S → S := fun w ↦
    (ascPochhammer S mIdx).eval (1 + ofS r23 + ofS c23 * w * (p : S)) *
      (ascPochhammer S kIdx).eval (1 + ofS c13 * (1 + 2 * w) * (p : S))
  have h3factor_split : ∀ w : S,
      (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w * (p : S)) =
        (p : S) * (ofS c13 * (1 + 2 * w)) * splitFactor w := fun w ↦ by
    have hn_eq : n = mIdx + (1 + kIdx) := by omega
    rw [hn_eq, ascPochhammer_eval_add_split, ascPochhammer_eval_add_split, ascPochhammer_one,
      Polynomial.eval_X]
    have hmid : 1 + ofS r23 + ofS c23 * w * (p : S) + (mIdx : S) =
        (p : S) * (ofS c13 * (1 + 2 * w)) := by
      have hmR : 1 + r23 + (mIdx : R) = (p : R) * c13 := by
        apply Subtype.ext
        change 1 + (2 * (r : ℚ)) / 3 + (mIdx : ℚ) = (p : ℚ) * ((1 : ℚ) / 3)
        have hQ : 3 * (mIdx : ℚ) = (p : ℚ) - 2 * (r : ℚ) - 3 := by exact_mod_cast h3mIdx
        linarith
      have hc2 : c23 = 2 * c13 := Subtype.ext (by change (2 : ℚ) / 3 = 2 * (1 / 3); ring)
      have h1 : 1 + ofS r23 + (mIdx : S) = (p : S) * ofS c13 := by
        simpa [map_add, map_one, map_natCast, map_mul] using congrArg ofS hmR
      rw [hc2, map_mul, map_ofNat]; linear_combination h1
    have htail : 1 + ofS r23 + ofS c23 * w * (p : S) + (mIdx : S) + (1 : ℕ) =
        1 + ofS c13 * (1 + 2 * w) * (p : S) := by rw [hmid, Nat.cast_one]; ring
    rw [htail, hmid]; dsimp only [splitFactor]; ring
  let w₁ : S := ζS + ζS ^ 2
  let w₂ : S := ζS + ζS ^ 3
  let w₃ : S := ζS ^ 2 + ζS ^ 3
  have htriple : (1 + 2 * w₁) * (1 + 2 * w₂) * (1 + 2 * w₃) = 5 := by
    have h := NumberTheory.fifth_root_triple_prod hζS
    dsimp only [w₁, w₂, w₃]; linear_combination h
  let numCoreS : S :=
    ofS ((ascPochhammer R (n - 1)).eval (1 + r3)) *
      (splitFactor w₁ * splitFactor w₂ * splitFactor w₃)
  let numCore0R : R :=
    (ascPochhammer R (n - 1)).eval (1 + r3) *
      ((ascPochhammer R mIdx).eval (1 + r23)) ^ 3 *
      ((ascPochhammer R kIdx).eval 1) ^ 3
  have hnum_eq :
      ofS ((ascPochhammer R n).eval (1 + r3)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₁ * (p : S)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₂ * (p : S)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₃ * (p : S)) =
        (p : S) ^ 4 * ofS c10_81 * numCoreS := by
    rw [h1r3_split, h3factor_split w₁, h3factor_split w₂, h3factor_split w₃]
    have hc_prod : c23 * c13 ^ 3 * 5 = c10_81 :=
      Subtype.ext (by change (2 : ℚ) / 3 * (1 / 3) ^ 3 * 5 = 10 / 81; ring)
    have hc_prodS : ofS c23 * ofS c13 ^ 3 * 5 = ofS c10_81 := by
      simpa only [map_mul, map_pow, map_ofNat] using congrArg ofS hc_prod
    dsimp only [numCoreS]; simp only [map_mul, map_natCast]
    calc (p : S) * (ofS c23 * ofS ((ascPochhammer R (n - 1)).eval (1 + r3))) *
            ((p : S) * (ofS c13 * (1 + 2 * w₁)) * splitFactor w₁) *
            ((p : S) * (ofS c13 * (1 + 2 * w₂)) * splitFactor w₂) *
            ((p : S) * (ofS c13 * (1 + 2 * w₃)) * splitFactor w₃)
        = (p : S) ^ 4 * (ofS c23 * ofS c13 ^ 3 *
            ((1 + 2 * w₁) * (1 + 2 * w₂) * (1 + 2 * w₃))) *
            (ofS ((ascPochhammer R (n - 1)).eval (1 + r3)) *
              (splitFactor w₁ * splitFactor w₂ * splitFactor w₃)) := by ring
      _ = (p : S) ^ 4 * ofS c10_81 *
            (ofS ((ascPochhammer R (n - 1)).eval (1 + r3)) *
              (splitFactor w₁ * splitFactor w₂ * splitFactor w₃)) := by rw [htriple, hc_prodS]
  have hnumCore_mod : (p : S) ∣ numCoreS - ofS numCore0R := by
    have hsf_mod : ∀ w : S, (p : S) ∣ splitFactor w -
        ofS ((ascPochhammer R mIdx).eval (1 + r23) * (ascPochhammer R kIdx).eval 1) := fun w ↦ by
      have h1 := dvd_ascPochhammer_sub mIdx (⟨ofS c23 * w, by ring⟩ :
        (p : S) ∣ (1 + ofS r23 + ofS c23 * w * (p : S)) - (1 + ofS r23))
      have h2 := dvd_ascPochhammer_sub kIdx (⟨ofS c13 * (1 + 2 * w), by ring⟩ :
        (p : S) ∣ (1 + ofS c13 * (1 + 2 * w) * (p : S)) - 1)
      have hEq : ofS ((ascPochhammer R mIdx).eval (1 + r23) * (ascPochhammer R kIdx).eval 1) =
          (ascPochhammer S mIdx).eval (1 + ofS r23) * (ascPochhammer S kIdx).eval 1 := by
        simp only [map_mul, map_add, map_one, map_ascPochhammer_eval]
      rw [hEq]; exact dvd_sub_mul h1 h2
    have hprod3 := dvd_sub_mul (dvd_sub_mul (hsf_mod w₁) (hsf_mod w₂)) (hsf_mod w₃)
    have hEq0 : ofS numCore0R = ofS ((ascPochhammer R (n - 1)).eval (1 + r3)) *
        (ofS ((ascPochhammer R mIdx).eval (1 + r23) * (ascPochhammer R kIdx).eval 1) *
          ofS ((ascPochhammer R mIdx).eval (1 + r23) * (ascPochhammer R kIdx).eval 1) *
          ofS ((ascPochhammer R mIdx).eval (1 + r23) * (ascPochhammer R kIdx).eval 1)) := by
      dsimp only [numCore0R]; simp only [map_mul, map_pow]; ring
    rw [hEq0]; dsimp only [numCoreS]; rw [← mul_sub]; exact dvd_mul_of_dvd_right hprod3 _
  let denCoreS : S :=
    (-1 : S) ^ n *
      ((ascPochhammer S n).eval (1 + ofS c23 * ζS * (p : S)) *
        (ascPochhammer S n).eval (1 + ofS c23 * ζS ^ 2 * (p : S)) *
        (ascPochhammer S n).eval (1 + ofS c23 * ζS ^ 3 * (p : S)) *
        (ascPochhammer S n).eval (1 + ofS c23 * ζS ^ 4 * (p : S)))
  let denCore0R : R := (-1 : R) ^ n * ((ascPochhammer R n).eval 1) ^ 4
  have hden0R_unit : IsUnit denCore0R := by
    have hfacU : IsUnit ((ascPochhammer R n).eval 1) := by
      rw [ascPochhammer_eval_one_eq_fac]; exact factorial_isUnit_pLocalSubring hn_lt
    exact (isUnit_neg_one.pow n).mul (hfacU.pow 4)
  have hdenCore_mod : (p : S) ∣ denCoreS - ofS denCore0R := by
    have hf : ∀ j : ℕ, (p : S) ∣ (ascPochhammer S n).eval (1 + ofS c23 * ζS ^ j * (p : S)) -
        (ascPochhammer S n).eval 1 := fun j ↦
      dvd_ascPochhammer_sub n ⟨ofS c23 * ζS ^ j, by ring⟩
    have h1 : (p : S) ∣ (ascPochhammer S n).eval (1 + ofS c23 * ζS * (p : S)) -
        (ascPochhammer S n).eval 1 := by simpa only [pow_one] using hf 1
    have hprod := dvd_sub_mul (dvd_sub_mul (dvd_sub_mul h1 (hf 2)) (hf 3)) (hf 4)
    have hEq0 : ofS denCore0R = (-1 : S) ^ n *
        ((ascPochhammer S n).eval 1 * (ascPochhammer S n).eval 1 *
          (ascPochhammer S n).eval 1 * (ascPochhammer S n).eval 1) := by
      dsimp only [denCore0R]
      simp only [map_mul, map_pow, map_neg, map_one, map_ascPochhammer_eval]; ring
    rw [hEq0]; dsimp only [denCoreS]; rw [← mul_sub]; exact dvd_mul_of_dvd_right hprod _
  have hdenCore_unit : IsUnit denCoreS :=
    NumberTheory.cyclo5Local_isUnit_of_dvd_sub hden0R_unit hdenCore_mod
  let pref : S := (p : S) ^ 4 * ofS c10_81 * udiv numCoreS denCoreS hdenCore_unit
  let targR : R := (p : R) ^ 4 * c10_81 * udiv numCore0R denCore0R hden0R_unit
  have htargR_val : (targR : ℚ) = ((-1 : ℚ) ^ n * 10 * (p : ℚ) ^ 4 / 81) *
      ((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
        ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
        ((ascPochhammer ℚ kIdx).eval 1) ^ 3 / ((ascPochhammer ℚ n).eval 1) ^ 4) := by
    change (Rat.pLocalSubring p).subtype targR = _
    dsimp only [targR, numCore0R, denCore0R]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_udiv]
    rw [map_ascPochhammer_eval, map_ascPochhammer_eval, map_ascPochhammer_eval,
      map_ascPochhammer_eval]
    simp only [map_add, map_one]
    change (p : ℚ) ^ 4 * ((10 : ℚ) / 81) *
        ((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
          ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
          ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
          ((-1 : ℚ) ^ n * ((ascPochhammer ℚ n).eval 1) ^ 4)) = _
    have hsgn : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsgn_ne : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hfac_ne : ((ascPochhammer ℚ n).eval 1) ^ 4 ≠ 0 := by
      rw [ascPochhammer_eval_one_eq_fac]
      exact pow_ne_zero 4 (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    field_simp [hsgn_ne, hfac_ne]
    rw [hsgn]; ring
  have hφpref : emb pref =
      ((ascPochhammer K n).eval (1 + t) * (ascPochhammer K n).eval (a + b + 2 - m - t) *
        (ascPochhammer K n).eval (a + c + 2 - m - t) *
        (ascPochhammer K n).eval (b + c + 2 - m - t)) /
      ((ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
        (ascPochhammer K n).eval (1 + c) *
        (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t)) := by
    have hpref_alt : pref = udiv ((p : S) ^ 4 * ofS c10_81 * numCoreS) denCoreS hdenCore_unit := by
      dsimp only [pref]; rw [udiv_def, udiv_def]; ring
    rw [hpref_alt, ← hnum_eq, map_udiv]
    have hnumK : emb (ofS ((ascPochhammer R n).eval (1 + r3)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₁ * (p : S)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₂ * (p : S)) *
          (ascPochhammer S n).eval (1 + ofS r23 + ofS c23 * w₃ * (p : S))) =
        (ascPochhammer K n).eval (1 + t) * (ascPochhammer K n).eval (a + b + 2 - m - t) *
          (ascPochhammer K n).eval (a + c + 2 - m - t) *
          (ascPochhammer K n).eval (b + c + 2 - m - t) := by
      have hw1K : 1 + 2 * (r : K) / 3 + (2 : K) / 3 * (ζ + ζ ^ 2) * (p : K) =
          a + b + 2 - m - t := by dsimp only [t, a, b]; linear_combination hmK
      have hw2K : 1 + 2 * (r : K) / 3 + (2 : K) / 3 * (ζ + ζ ^ 3) * (p : K) =
          a + c + 2 - m - t := by dsimp only [t, a, c]; linear_combination hmK
      have hw3K : 1 + 2 * (r : K) / 3 + (2 : K) / 3 * (ζ ^ 2 + ζ ^ 3) * (p : K) =
          b + c + 2 - m - t := by dsimp only [t, b, c]; linear_combination hmK
      dsimp only [w₁, w₂, w₃]
      simp only [map_mul, map_add, map_one, map_pow, map_natCast, map_ascPochhammer_eval,
        hφr3, hφr23, hφc23, hφζ]
      rw [hw1K, hw2K, hw3K]
    have hdenK : emb denCoreS =
        (ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
          (ascPochhammer K n).eval (1 + c) *
          (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t) := by
      have hrefl : (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t) =
          (-1 : K) ^ n * (ascPochhammer K n).eval (1 + 2 * (p : K) * ζ ^ 4 / 3) := by
        rw [show a + b + c + 1 - m - 2 * t = -(n : K) - 2 * (p : K) * ζ ^ 4 / 3 by
          dsimp only [t, a, b, c]
          linear_combination -hmK + h3nK / 3 + 2 * (p : K) / 3 * hζK]
        exact ascPochhammer_eval_neg_sub_eq n (2 * (p : K) * ζ ^ 4 / 3)
      dsimp only [denCoreS]
      simp only [map_mul, map_add, map_neg, map_one, map_pow, map_natCast,
        map_ascPochhammer_eval, hφc23, hφζ]
      rw [hrefl]
      have h1a : 1 + (2 : K) / 3 * ζ * (p : K) = 1 + a := by dsimp only [a]; ring
      have h1b : 1 + (2 : K) / 3 * ζ ^ 2 * (p : K) = 1 + b := by dsimp only [b]; ring
      have h1c : 1 + (2 : K) / 3 * ζ ^ 3 * (p : K) = 1 + c := by dsimp only [c]; ring
      have h1d : 1 + (2 : K) / 3 * ζ ^ 4 * (p : K) = 1 + 2 * (p : K) * ζ ^ 4 / 3 := by ring
      rw [h1a, h1b, h1c, h1d]; ring
    rw [hnumK, hdenK]
  refine ⟨pref, hφpref, targR, htargR_val,
    ⟨c10_81 * udiv numCore0R denCore0R hden0R_unit, by dsimp only [targR]; ring⟩, ?_⟩
  have hof_targ : ofS targR =
      (p : S) ^ 4 * ofS c10_81 * udiv (ofS numCore0R) (ofS denCore0R) (hden0R_unit.map ofS) := by
    apply NumberTheory.monicAdjoinToRat_injective NumberTheory.cyclo5Poly_monic
    change emb _ = emb _
    dsimp only [targR]
    simp only [map_mul, map_pow, map_natCast, map_udiv]
    change (p : K) ^ 4 * emb (ofS c10_81) * (emb.comp ofS) (udiv numCore0R denCore0R hden0R_unit) =
      (p : K) ^ 4 * emb (ofS c10_81) * (emb (ofS numCore0R) / emb (ofS denCore0R))
    rw [map_udiv]; rfl
  rw [hof_targ]
  dsimp only [pref]
  rw [show (p : S) ^ 4 * ofS c10_81 * udiv numCoreS denCoreS hdenCore_unit -
        (p : S) ^ 4 * ofS c10_81 * udiv (ofS numCore0R) (ofS denCore0R) (hden0R_unit.map ofS) =
      (p : S) ^ 4 * (ofS c10_81 *
        (udiv numCoreS denCoreS hdenCore_unit -
          udiv (ofS numCore0R) (ofS denCore0R) (hden0R_unit.map ofS))) by ring,
    show (p : S) ^ 5 = (p : S) ^ 4 * (p : S) by ring]
  have hdiv_core :=
    dvd_sub_udiv hdenCore_unit (hden0R_unit.map ofS) hnumCore_mod hdenCore_mod
  exact mul_dvd_mul_left ((p : S) ^ 4) (dvd_mul_of_dvd_right hdiv_core _)

/-- **Rational Pochhammer supercongruence modulo $p^5$**: for an odd prime $p$ and integer
$r \le 1$ with $\gcd(r, 3) = 1$, $3 \mid p + r$, and $3 - r \le p$,
$\mathrm{theorem2Sum}\ r\ p \equiv \frac{(-1)^n 80 r p^4}{81} \cdot
\frac{(1 + r / 3)_{n - 1} (1 + 2 r / 3)_{(p - 2 r - 3) / 3}^3 (1)_{(p + r) / 3}^3}{(1)_n^4} \cdot
\mathrm{theorem2RhsSum}\ r \pmod{p^5}$. -/
theorem theorem2_pochhammer_supercongruence {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1) (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat
    let mIdx : ℕ := (((p : ℤ) - 2 * r - 3) / 3).toNat
    let kIdx : ℕ := (((p : ℤ) + r) / 3).toNat
    Rat.QModEq (p ^ 5) (theorem2Sum r p)
      (((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) *
        ((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
          ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
          ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
          ((ascPochhammer ℚ n).eval 1) ^ 4) *
        theorem2RhsSum r) := by
  intro n mIdx kIdx
  let R := Rat.pLocalSubring p
  let S := AdjoinRoot (NumberTheory.cyclo5Poly.map (Int.castRingHom R))
  let ofS : R →+* S := AdjoinRoot.of _
  obtain ⟨_, _, _, _, _, _, hp3⟩ := thm2_arith hr_le hr_coprime hp hp_mod hp_ge
  let sumR : R := ⟨theorem2Sum r p, theorem2Sum_mem_pLocalSubring hp hp3⟩
  obtain ⟨lhs, hlhs_map, hlhs_mod⟩ :=
    liu_seven_six_lhs_mod_pow_five hr_le hr_coprime hp hp_mod hp_ge
  obtain ⟨rhs43, hrhs43_map, s4R, hs4R_val, hrhs43_mod⟩ :=
    liu_seven_six_rhs_four_three_mod_p hr_le hr_coprime hp hp_mod hp_ge
  obtain ⟨pref, hpref_map, targR, htargR_val, h4R, hpref_mod⟩ :=
    liu_seven_six_prefactor_mod_pow_five hr_le hr_coprime hp hp2 hp_mod hp_ge
  have hliu := liu_seven_six_specialization hr_le hr_coprime hp hp_mod hp_ge
  have hlhs_eq : lhs = pref * rhs43 := by
    apply NumberTheory.monicAdjoinToRat_injective NumberTheory.cyclo5Poly_monic
    rw [map_mul, hlhs_map, hpref_map, hrhs43_map, ← mul_assoc]
    exact hliu
  have hp4_targ : (p : S) ^ 4 ∣ ofS targR := by
    simpa only [map_pow, map_natCast] using map_dvd ofS h4R
  have hprod_mod : (p : S) ^ 5 ∣ pref * rhs43 - ofS (targR * ((8 : R) * s4R)) := by
    rw [map_mul, show pref * rhs43 - ofS targR * ofS ((8 : R) * s4R) =
        (pref - ofS targR) * rhs43 + ofS targR * (rhs43 - ofS ((8 : R) * s4R)) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hpref_mod rhs43) ?_
    rw [show (p : S) ^ 5 = (p : S) ^ 4 * (p : S) by ring]
    exact mul_dvd_mul hp4_targ hrhs43_mod
  have hsum_modS : (p : S) ^ 5 ∣ ofS (sumR - (r : R) * (targR * ((8 : R) * s4R))) := by
    have h1 := hlhs_mod sumR rfl
    have h2 : (p : S) ^ 5 ∣ ofS (r : R) * lhs - ofS ((r : R) * (targR * ((8 : R) * s4R))) := by
      rw [hlhs_eq, map_mul, ← mul_sub]; exact dvd_mul_of_dvd_right hprod_mod _
    have hsub := dvd_sub h2 h1
    rw [show ofS (r : R) * lhs - ofS ((r : R) * (targR * ((8 : R) * s4R))) -
          (ofS (r : R) * lhs - ofS sumR) =
        ofS (sumR - (r : R) * (targR * ((8 : R) * s4R))) by rw [map_sub]; ring] at hsub
    exact hsub
  have hsum_modR : (p : R) ^ 5 ∣ sumR - (r : R) * (targR * ((8 : R) * s4R)) :=
    NumberTheory.monicAdjoin_pow_dvd_of_dvd NumberTheory.cyclo5Poly_monic
      (by rw [NumberTheory.cyclo5Poly_natDegree]; omega) _ 5 hsum_modS
  have hq := (Rat.pLocalSubring_pow_dvd_iff (p := p) (m := 5)).mp hsum_modR
  have hrhs_eq : (((r : R) * (targR * ((8 : R) * s4R)) : R) : ℚ) =
      ((-1 : ℚ) ^ n * 80 * (r : ℚ) * (p : ℚ) ^ 4 / 81) *
        ((ascPochhammer ℚ (n - 1)).eval (1 + (r : ℚ) / 3) *
          ((ascPochhammer ℚ mIdx).eval (1 + 2 * (r : ℚ) / 3)) ^ 3 *
          ((ascPochhammer ℚ kIdx).eval 1) ^ 3 /
          ((ascPochhammer ℚ n).eval 1) ^ 4) *
        theorem2RhsSum r := by
    change (r : ℚ) * ((targR : ℚ) * (8 * (s4R : ℚ))) = _
    rw [htargR_val, hs4R_val]; ring
  simpa only [sumR, hrhs_eq] using hq

end Papers.arxiv_2012_13672
