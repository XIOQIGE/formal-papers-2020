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

public import Papers.arxiv_2012_13672.Theorem1Setup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Gaussian LHS and Prefactor Congruences for Theorem 1 (`arXiv:2012.13672v1`)

Section 2 local Gaussian congruences in $\mathbb{Z}_{(p)}[i]$ for Theorem 1 of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **LHS reduction modulo $p^4$ (`whipple_six_five_lhs_mod_pow_four`)**: lifts the Whipple `₆F₅`
   sum to $\mathbb{Z}_{(p)}[i]$, matches it modulo $p^4$ to $r^{-1}$ times the truncated sum up to
   $n = (3 p - r) / 5$ via `\eqref{eq:modp4}`, and shows the tail $n < k < p$ vanishes modulo
   $p^5$.
2. **Prefactor divisibility by $p^2$ (`whipple_six_five_prefactor_dvd_sq`)**: lifts the Whipple
   prefactor to $\mathbb{Z}_{(p)}[i]$ and proves divisibility by $p^2$ using
   `NumberTheory.ascPochhammer_mul_imag_mod` (repairing the intermediate denominator identity in
   `main.tex`, lines 314–321).

## Main declarations

- `Papers.arxiv_2012_13672.whipple_six_five_lhs_mod_pow_four`
- `Papers.arxiv_2012_13672.whipple_six_five_prefactor_dvd_sq`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{eq:modp4}`, lines 295–323):
  `whipple_six_five_lhs_mod_pow_four`, `whipple_six_five_prefactor_dvd_sq`.

## Formalization Notes

In `main.tex` (Section 2, lines 314–321), the intermediate prefactor
denominator equality $(1 - 3 i p / 5)_n (1 + 3 i p / 5)_n = (1 + 9 p^2 / 25)_n$ does not hold for
$n \ge 2$; `whipple_six_five_prefactor_dvd_sq` proves the valid modulo-$p^2$ conclusion directly
via `NumberTheory.ascPochhammer_mul_imag_mod` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-- **LHS reduction modulo $p^4$**: if $r \le 1$ is odd with $\gcd(r, 5) = 1$ and $p$ is a prime
satisfying $5 \mid 2 p + r$ and $5 - r \le 2 p$, then the `₆F₅` sum on the left-hand side of the
Whipple specialization lifts to $\mathbb{Z}_{(p)}[i]$ and satisfies
$p^4 \mid r \cdot \mathrm{lhs} - \mathrm{theorem1Sum}\ r\ p$ in $\mathbb{Z}_{(p)}[i]$. -/
theorem whipple_six_five_lhs_mod_pow_four {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_odd : Odd r) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) :
    let n : ℕ := ((3 * (p : ℤ) - r) / 5).toNat
    let K := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))
    let iK : K := AdjoinRoot.root _
    ∃ lhs : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p))),
      NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly lhs =
        Hypergeometric.terminatingGeneralized n
          ![(r : K) / 5, 1 + (r : K) / 10, ((r : K) + 3 * (p : K)) / 5,
            ((r : K) + 3 * iK * (p : K)) / 5, ((r : K) - 3 * iK * (p : K)) / 5,
            ((r : K) - 3 * (p : K)) / 5]
          ![(r : K) / 10, 1 - 3 * (p : K) / 5, 1 - 3 * iK * (p : K) / 5,
            1 + 3 * iK * (p : K) / 5, 1 + 3 * (p : K) / 5] 1 ∧
      ∀ s : Rat.pLocalSubring p, (s : ℚ) = theorem1Sum r p →
        (p : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)))) ^ 4 ∣
          AdjoinRoot.of _ (r : Rat.pLocalSubring p) * lhs - AdjoinRoot.of _ s := by
  intro n K iK
  let R := Rat.pLocalSubring p
  let S := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom R))
  let : Fact p.Prime := ⟨hp⟩
  let iS : S := AdjoinRoot.root _
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly
  let ofS : R →+* S := AdjoinRoot.of _
  have hiS : iS ^ 2 = -1 := NumberTheory.gaussPoly_root_sq R
  have hp5 : p ≠ 5 := prime_ne_five_of_dvd hr_coprime hp_mod
  have h5cop : (5 : ℕ).Coprime p := coprime_five_of_prime_ne_five hp hp5
  have hnr : ¬ (p : ℤ) ∣ r := prime_not_dvd_r hr_le hr_odd hr_coprime hp hp_mod hp_ge
  have hn_pos_lt := n_pos_and_lt_prime hr_le hp hp_mod hp_ge
  have hn_lt : n < p := hn_pos_lt.2
  have hn_eq_Z : 5 * (n : ℤ) = 3 * (p : ℤ) - r := five_mul_n_eq hr_le hp hp_mod
  let r5 : R := ⟨(r : ℚ) / 5, int_div_nat_mem_pLocalSubring r (by decide) h5cop⟩
  let c35 : R := ⟨(3 : ℚ) / 5, int_div_nat_mem_pLocalSubring 3 (by decide) h5cop⟩
  have hr_unit : IsUnit (r : R) := by
    have hu := int_div_nat_isUnit_pLocalSubring (p := p) (d := 1) (a := r)
      one_ne_zero (Nat.coprime_one_left p) hnr
    convert hu using 1
    apply Subtype.ext
    simp
  let num65 : ℕ → S := fun k ↦
    (10 * (k : S) + ofS (r : R)) * (ascPochhammer S k).eval (ofS r5) *
      ((ascPochhammer S k).eval (ofS r5 + ofS c35 * (p : S)) *
        (ascPochhammer S k).eval (ofS r5 - ofS c35 * (p : S)) *
        (ascPochhammer S k).eval (ofS r5 + ofS c35 * iS * (p : S)) *
        (ascPochhammer S k).eval (ofS r5 - ofS c35 * iS * (p : S)))
  let den65_prod : ℕ → S := fun k ↦
    (ascPochhammer S k).eval (1 + ofS c35 * (p : S)) *
      (ascPochhammer S k).eval (1 - ofS c35 * (p : S)) *
      (ascPochhammer S k).eval (1 + ofS c35 * iS * (p : S)) *
      (ascPochhammer S k).eval (1 - ofS c35 * iS * (p : S))
  let den65 : ℕ → S := fun k ↦ ofS (r : R) * (k.factorial : S) * den65_prod k
  have hden65_mod : ∀ k, (p : S) ^ 4 ∣ den65_prod k - ofS ((k.factorial : R) ^ 4) := fun k ↦ by
    have h4 := NumberTheory.ascPochhammer_prod_fourth_roots_mod hiS (1 : S) (ofS c35) (p : S) k
    rw [ascPochhammer_eval_one_eq_fac] at h4
    simpa only [den65_prod, map_pow, map_natCast] using h4
  have hden65_unit : ∀ k ∈ Finset.range (n + 1), IsUnit (den65 k) := fun k hk ↦ by
    have hkp : k < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn_lt
    have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
    have hprodU : IsUnit (den65_prod k) := by
      refine NumberTheory.gaussLocal_isUnit_of_dvd_sub (hfacU.pow 4) ?_
      exact dvd_trans (dvd_pow_self (p : S) (by decide : 4 ≠ 0)) (hden65_mod k)
    exact ((hr_unit.map ofS).mul (by simpa only [map_natCast] using hfacU.map ofS)).mul hprodU
  let termS : ℕ → S := fun k ↦
    if hk : k ∈ Finset.range (n + 1) then udiv (num65 k) (den65 k) (hden65_unit k hk) else 0
  let lhs : S := ∑ k ∈ Finset.range (n + 1), termS k
  refine ⟨lhs, ?_, ?_⟩
  · rw [Hypergeometric.terminatingGeneralized_def, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [termS, dite_eq_left_of_eq_true (eq_true hk), map_udiv]
    have hφr5 : emb (ofS r5) = (r : K) / 5 := by
      simpa only [Nat.cast_ofNat] using
        monicAdjoinToRat_gauss_of_int_div_nat p 5 r (by decide) h5cop
    have hφc35 : emb (ofS c35) = 3 / 5 := by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
        monicAdjoinToRat_gauss_of_int_div_nat p 5 3 (by decide) h5cop
    have hφr : emb (ofS (r : R)) = (r : K) := by
      rw [monicAdjoinToRat_gauss_of_eq_ratCast]
      simp
    have hφi : emb iS = iK := NumberTheory.monicAdjoinToRat_root p NumberTheory.gaussPoly
    have hφnum : emb (num65 k) =
        (10 * (k : K) + (r : K)) * (ascPochhammer K k).eval ((r : K) / 5) *
          ((ascPochhammer K k).eval (((r : K) + 3 * (p : K)) / 5) *
            (ascPochhammer K k).eval (((r : K) - 3 * (p : K)) / 5) *
            (ascPochhammer K k).eval (((r : K) + 3 * iK * (p : K)) / 5) *
            (ascPochhammer K k).eval (((r : K) - 3 * iK * (p : K)) / 5)) := by
      dsimp only [num65]
      simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_ascPochhammer_eval,
        hφr5, hφc35, hφr, hφi]
      congr 1
      congr 1
      · congr 1
        · congr 1
          · congr 1; ring
          · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hφden : emb (den65 k) =
        (r : K) * (k.factorial : K) *
          ((ascPochhammer K k).eval (1 + 3 * (p : K) / 5) *
            (ascPochhammer K k).eval (1 - 3 * (p : K) / 5) *
            (ascPochhammer K k).eval (1 + 3 * iK * (p : K) / 5) *
            (ascPochhammer K k).eval (1 - 3 * iK * (p : K) / 5)) := by
      dsimp only [den65, den65_prod]
      simp only [map_mul, map_add, map_sub, map_one, map_natCast, map_ascPochhammer_eval,
        hφc35, hφr, hφi]
      congr 1
      congr 1
      · congr 1
        · congr 1
          · congr 1; ring
          · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hr10_ne : (r : K) / 10 ≠ 0 := by
      have hr0 : r ≠ 0 := fun h0 ↦ hnr (by rw [h0]; exact dvd_zero _)
      have : (r : K) ≠ 0 := Int.cast_ne_zero.mpr hr0
      exact div_ne_zero this (by norm_num)
    have hr10_poch_ne : (ascPochhammer K k).eval ((r : K) / 10) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
        have hQ : ((r : ℚ) + 10 * (j : ℚ) : K) = 0 := by
          push_cast
          linear_combination 10 * h0
        have hZ : r + 10 * (j : ℤ) = 0 := by exact_mod_cast hQ
        obtain ⟨t, ht⟩ := hr_odd
        omega
    have hcancel := ascPochhammer_eval_one_add_div_field ((r : K) / 10) k hr10_ne hr10_poch_ne
    have hratio :
        ((r : K) / 10 + (k : K)) / ((r : K) / 10) = (10 * (k : K) + (r : K)) / (r : K) := by
      have hr0 : (r : K) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hnr (by rw [h0]; exact dvd_zero _)
      field_simp [hr0]
      ring
    rw [hratio] at hcancel
    have hφden_ne : emb (den65 k) ≠ 0 := ((hden65_unit k hk).map emb).ne_zero
    rw [hφnum, hφden, Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, one_pow, mul_one]
    have hrK_ne : (r : K) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hnr (by rw [h0]; exact dvd_zero _)
    have h1r10 : (ascPochhammer K k).eval (1 + (r : K) / 10) =
        (10 * (k : K) + (r : K)) / (r : K) * (ascPochhammer K k).eval ((r : K) / 10) :=
      (div_eq_iff hr10_poch_ne).mp hcancel
    rw [h1r10]
    have hden_parts :
        (k.factorial : K) ≠ 0 ∧
        (ascPochhammer K k).eval (1 - 3 * (p : K) / 5) ≠ 0 ∧
        (ascPochhammer K k).eval (1 - 3 * iK * (p : K) / 5) ≠ 0 ∧
        (ascPochhammer K k).eval (1 + 3 * iK * (p : K) / 5) ≠ 0 ∧
        (ascPochhammer K k).eval (1 + 3 * (p : K) / 5) ≠ 0 := by
      rw [hφden] at hφden_ne
      have hR := right_ne_zero_of_mul hφden_ne
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hφden_ne)
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hR))
      · exact right_ne_zero_of_mul hR
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hR)
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hR))
    obtain ⟨hkf, h1, h2, h3, h4⟩ := hden_parts
    set U0 := (ascPochhammer K k).eval ((r : K) / 5)
    set U1 := (ascPochhammer K k).eval (((r : K) + 3 * (p : K)) / 5)
    set U2 := (ascPochhammer K k).eval (((r : K) + 3 * iK * (p : K)) / 5)
    set U3 := (ascPochhammer K k).eval (((r : K) - 3 * iK * (p : K)) / 5)
    set U4 := (ascPochhammer K k).eval (((r : K) - 3 * (p : K)) / 5)
    set D0 := (ascPochhammer K k).eval ((r : K) / 10)
    set D1 := (ascPochhammer K k).eval (1 - 3 * (p : K) / 5)
    set D2 := (ascPochhammer K k).eval (1 - 3 * iK * (p : K) / 5)
    set D3 := (ascPochhammer K k).eval (1 + 3 * iK * (p : K) / 5)
    set D4 := (ascPochhammer K k).eval (1 + 3 * (p : K) / 5)
    have hD_L : (r : K) * (k.factorial : K) * (D4 * D1 * D3 * D2) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hrK_ne hkf)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h1) h3) h2)
    have hD_R : (k.factorial : K) * (D0 * (D1 * (D2 * (D3 * D4)))) ≠ 0 :=
      mul_ne_zero hkf
        (mul_ne_zero hr10_poch_ne (mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero h3 h4))))
    rw [div_eq_div_iff hD_L hD_R]
    field_simp [hrK_ne]
  · intro s hs
    have htermR_mem : ∀ k ∈ Finset.range p,
        ((10 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5) ∈ R := fun k hk ↦ by
      have hkp : k < p := Finset.mem_range.mp hk
      have hpoch : (ascPochhammer ℚ k).eval ((r : ℚ) / 5) ∈ R := by
        rw [ascPochhammer_eval_eq_prod_range]
        exact Subring.prod_mem _ fun j _ ↦
          Subring.add_mem _ r5.2 (Rat.mem_pLocalSubring_iff.mpr (Rat.isModIntegral_natCast p j))
      have hfac_cop : k.factorial.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp hkp)).symm
      rw [Rat.mem_pLocalSubring_iff]
      exact (((Rat.isModIntegral_natCast p 10).mul (Rat.isModIntegral_natCast p k)).add
        (Rat.isModIntegral_intCast p r)).mul
        (((Rat.mem_pLocalSubring_iff.mp hpoch).div_natCast k.factorial_ne_zero hfac_cop).pow 5)
    let fR : ℕ → R := fun k ↦
      if hk : k ∈ Finset.range p then
        ⟨(10 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5, htermR_mem k hk⟩
      else 0
    have hs_eq : s = ∑ k ∈ Finset.range p, fR k := by
      apply Subtype.ext
      rw [hs, theorem1Sum_def]
      change _ = (Rat.pLocalSubring p).subtype (∑ k ∈ Finset.range p, fR k)
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change _ = (fR k : ℚ)
      simp only [fR, dite_eq_left_of_eq_true (eq_true hk)]
    have hsplit : ∑ k ∈ Finset.range p, fR k =
        (∑ k ∈ Finset.range (n + 1), fR k) + ∑ k ∈ Finset.Ico (n + 1) p, fR k := by
      rw [Finset.sum_range_add_sum_Ico fR hn_lt]
    have hmain_term : ∀ k ∈ Finset.range (n + 1),
        (p : S) ^ 4 ∣ ofS (r : R) * termS k - ofS (fR k) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkp : k < p := lt_of_le_of_lt hkn hn_lt
      have hk_p : k ∈ Finset.range p := Finset.mem_range.mpr hkp
      have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
      have hden0_unit : IsUnit (ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 4)) :=
        ((hr_unit.map ofS).mul (by simpa only [map_natCast] using hfacU.map ofS)).mul
          ((hfacU.pow 4).map ofS)
      have hnum_mod : (p : S) ^ 4 ∣
          num65 k - (10 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r5)) ^ 5 := by
        have h4 := NumberTheory.ascPochhammer_prod_fourth_roots_mod hiS (ofS r5) (ofS c35) (p : S) k
        have hEq : num65 k -
            (10 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r5)) ^ 5 =
            ((10 * (k : S) + ofS (r : R)) * (ascPochhammer S k).eval (ofS r5)) *
              ((ascPochhammer S k).eval (ofS r5 + ofS c35 * (p : S)) *
                (ascPochhammer S k).eval (ofS r5 - ofS c35 * (p : S)) *
                (ascPochhammer S k).eval (ofS r5 + ofS c35 * iS * (p : S)) *
                (ascPochhammer S k).eval (ofS r5 - ofS c35 * iS * (p : S)) -
                ((ascPochhammer S k).eval (ofS r5)) ^ 4) := by
          dsimp only [num65]; ring
        rw [hEq]
        exact dvd_mul_of_dvd_right h4 _
      have hden_mod : (p : S) ^ 4 ∣
          den65 k - ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 4) := by
        have hEq : den65 k - ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 4) =
            (ofS (r : R) * (k.factorial : S)) * (den65_prod k - ofS ((k.factorial : R) ^ 4)) := by
          dsimp only [den65]; ring
        rw [hEq]
        exact dvd_mul_of_dvd_right (hden65_mod k) _
      have hdiv_mod := dvd_sub_udiv (hden65_unit k hk) hden0_unit hnum_mod hden_mod
      have hmul_r : (p : S) ^ 4 ∣
          ofS (r : R) * termS k -
            ofS (r : R) *
              udiv ((10 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r5)) ^ 5)
                (ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 4)) hden0_unit := by
        simp only [termS, dite_eq_left_of_eq_true (eq_true hk), ← mul_sub]
        exact dvd_mul_of_dvd_right hdiv_mod _
      have htarget_eq :
          ofS (r : R) *
              udiv ((10 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r5)) ^ 5)
                (ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 4)) hden0_unit =
            ofS (fR k) := by
        apply NumberTheory.monicAdjoinToRat_injective NumberTheory.gaussPoly_monic
        change emb _ = emb _
        rw [map_mul, map_udiv, monicAdjoinToRat_gauss_of_eq_ratCast]
        have hφr : emb (ofS (r : R)) = (r : K) := by
          rw [monicAdjoinToRat_gauss_of_eq_ratCast]; simp
        have hφr5 : emb (ofS r5) = (r : K) / 5 := by
          simpa only [Nat.cast_ofNat] using
            monicAdjoinToRat_gauss_of_int_div_nat p 5 r (by decide) h5cop
        have hφfR : emb (ofS (fR k)) =
            (10 * (k : K) + (r : K)) *
              ((ascPochhammer K k).eval ((r : K) / 5) / (k.factorial : K)) ^ 5 := by
          rw [monicAdjoinToRat_gauss_of_eq_ratCast]
          have hfRk : (fR k : ℚ) =
              (10 * (k : ℚ) + (r : ℚ)) *
                ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5 := by
            simp only [fR, dite_eq_left_of_eq_true (eq_true hk_p)]
          have hPochQ : (((ascPochhammer ℚ k).eval ((r : ℚ) / 5) : ℚ) : K) =
              (ascPochhammer K k).eval ((r : K) / 5) := by
            have hm := map_ascPochhammer_eval (Rat.castHom K) k ((r : ℚ) / 5)
            simpa only [Rat.coe_castHom, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using hm
          rw [hfRk]
          push_cast
          rw [hPochQ]
        rw [hφfR]
        simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_ascPochhammer_eval,
          hφr, hφr5]
        have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hrK : (r : K) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hnr (by rw [h0]; exact dvd_zero _)
        change (r : K) *
            ((10 * (k : K) + (r : K)) * (ascPochhammer K k).eval ((r : K) / 5) ^ 5 /
              ((r : K) * (k.factorial : K) * ((k.factorial : ℚ) ^ 4 : K))) = _
        push_cast
        field_simp [hkf, hrK]
      rwa [htarget_eq] at hmul_r
    have htail_term : ∀ k ∈ Finset.Ico (n + 1) p, (p : R) ^ 4 ∣ fR k := fun k hk ↦ by
      have hk_lo : n < k := Nat.succ_le_iff.mp (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hk_p : k ∈ Finset.range p := Finset.mem_range.mpr hkp
      have hpoch_dvd : (p : R) ∣ (ascPochhammer R k).eval r5 := by
        refine dvd_ascPochhammer_eval_of_exists ⟨n, hk_lo, ?_⟩
        have hEq : r5 + (n : R) =
            ⟨(((3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ) : ℚ),
              int_div_nat_mem_pLocalSubring (3 * (p : ℤ)) (by decide) h5cop⟩ := by
          apply Subtype.ext
          change (r : ℚ) / 5 + (n : ℚ) = ((3 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)
          have hQ : 5 * (n : ℚ) = 3 * (p : ℚ) - (r : ℚ) := by exact_mod_cast hn_eq_Z
          push_cast
          linarith
        rw [hEq]
        exact pLocalSubring_dvd_int_div_nat (by decide) h5cop (dvd_mul_left (p : ℤ) 3)
      have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
      have hquot_eq : fR k =
          (10 * (k : R) + (r : R)) *
            (udiv ((ascPochhammer R k).eval r5) (k.factorial : R) hfacU) ^ 5 := by
        apply Subtype.ext
        have hval := map_udiv (Rat.pLocalSubring p).subtype
          ((ascPochhammer R k).eval r5) (k.factorial : R) hfacU
        have hpoch_val : (((ascPochhammer R k).eval r5 : R) : ℚ) =
            (ascPochhammer ℚ k).eval ((r : ℚ) / 5) := by
          simpa using map_ascPochhammer_eval (Rat.pLocalSubring p).subtype k r5
        have hfRk : (fR k : ℚ) =
            (10 * (k : ℚ) + (r : ℚ)) *
              ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5 := by
          simp only [fR, dite_eq_left_of_eq_true (eq_true hk_p)]
        rw [hfRk]
        change _ = (Rat.pLocalSubring p).subtype
          ((10 * (k : R) + (r : R)) *
            (udiv ((ascPochhammer R k).eval r5) (k.factorial : R) hfacU) ^ 5)
        simp only [map_mul, map_add, map_pow, map_natCast, map_intCast, map_ofNat, hval]
        change _ = (10 * (k : ℚ) + (r : ℚ)) *
          ((((ascPochhammer R k).eval r5 : R) : ℚ) / (k.factorial : ℚ)) ^ 5
        rw [hpoch_val]
      rw [hquot_eq]
      have hpow5 : (p : R) ^ 5 ∣ (udiv ((ascPochhammer R k).eval r5) (k.factorial : R) hfacU) ^ 5 :=
        pow_dvd_pow_of_dvd (dvd_udiv hfacU hpoch_dvd) 5
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : R) (by decide : 4 ≤ 5)) hpow5) _
    have hsum_main : (p : S) ^ 4 ∣
        ofS (r : R) * lhs - ofS (∑ k ∈ Finset.range (n + 1), fR k) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum hmain_term
    have hsum_tail : (p : S) ^ 4 ∣ ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k) := by
      have hR : (p : R) ^ 4 ∣ ∑ k ∈ Finset.Ico (n + 1) p, fR k := Finset.dvd_sum htail_term
      simpa only [map_pow, map_natCast] using map_dvd ofS hR
    rw [hs_eq, hsplit, map_add,
      show ofS (r : R) * lhs - (ofS (∑ k ∈ Finset.range (n + 1), fR k) +
          ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k)) =
        (ofS (r : R) * lhs - ofS (∑ k ∈ Finset.range (n + 1), fR k)) -
          ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k) by ring]
    exact dvd_sub hsum_main hsum_tail

/-- **Prefactor divisibility by $p^2$**: if $r \le 1$ satisfies $\gcd(r, 5) = 1$ and $p$ is a
prime with $5 \mid 2 p + r$ and $5 - r \le 2 p$, then the Whipple prefactor
$\frac{(1 + r / 5)_n (1 - r / 5)_n}{(1 - 3 i p / 5)_n (1 + 3 i p / 5)_n}$
lifts to $\mathbb{Z}_{(p)}[i]$ and is divisible by $p^2$ in $\mathbb{Z}_{(p)}[i]$. -/
theorem whipple_six_five_prefactor_dvd_sq {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) :
    let n : ℕ := ((3 * (p : ℤ) - r) / 5).toNat
    let K := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))
    let iK : K := AdjoinRoot.root _
    ∃ pref : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p))),
      NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly pref =
        ((ascPochhammer K n).eval (1 + (r : K) / 5) *
          (ascPochhammer K n).eval (1 - (r : K) / 5)) /
        ((ascPochhammer K n).eval (1 - 3 * iK * (p : K) / 5) *
          (ascPochhammer K n).eval (1 + 3 * iK * (p : K) / 5)) ∧
      (p : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom (Rat.pLocalSubring p)))) ^ 2 ∣
        pref := by
  intro n K iK
  let R := Rat.pLocalSubring p
  let S := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom R))
  let : Fact p.Prime := ⟨hp⟩
  have hp5 : p ≠ 5 := prime_ne_five_of_dvd hr_coprime hp_mod
  have h5cop : (5 : ℕ).Coprime p := coprime_five_of_prime_ne_five hp hp5
  have hn_pos_lt := n_pos_and_lt_prime hr_le hp hp_mod hp_ge
  have hn_pos : 0 < n := hn_pos_lt.1
  have hn_lt : n < p := hn_pos_lt.2
  have hn_eq_Z : 5 * (n : ℤ) = 3 * (p : ℤ) - r := five_mul_n_eq hr_le hp hp_mod
  let iS : S := AdjoinRoot.root _
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly
  let ofS : R →+* S := AdjoinRoot.of _
  let r5 : R := ⟨(r : ℚ) / 5, int_div_nat_mem_pLocalSubring r (by decide) h5cop⟩
  let c35 : R := ⟨(3 : ℚ) / 5, int_div_nat_mem_pLocalSubring 3 (by decide) h5cop⟩
  have hdvd1 : (p : R) ∣ (ascPochhammer R n).eval (1 + r5) := by
    refine dvd_ascPochhammer_eval_of_exists ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one, ?_⟩
    have hEq : (1 + r5) + ((n - 1 : ℕ) : R) =
        ⟨(((3 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ) : ℚ),
          int_div_nat_mem_pLocalSubring (3 * (p : ℤ)) (by decide) h5cop⟩ := by
      apply Subtype.ext
      change 1 + (r : ℚ) / 5 + ((n - 1 : ℕ) : ℚ) = ((3 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)
      have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
      have hQ : 5 * (n : ℚ) = 3 * (p : ℚ) - (r : ℚ) := by exact_mod_cast hn_eq_Z
      rw [hsub]
      push_cast
      linarith
    rw [hEq]
    exact pLocalSubring_dvd_int_div_nat (by decide) h5cop (dvd_mul_left (p : ℤ) 3)
  have hdvd2 : (p : R) ∣ (ascPochhammer R n).eval (1 - r5) := by
    obtain ⟨t, ht⟩ := hp_mod
    have ht_pos : 1 ≤ t := by omega
    let j₂ : ℕ := (t - 1).toNat
    have hj₂_eq : (j₂ : ℤ) + 1 = t := by
      dsimp only [j₂]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hj₂_lt : j₂ < n := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    refine dvd_ascPochhammer_eval_of_exists ⟨j₂, hj₂_lt, ?_⟩
    have hEq : (1 - r5) + (j₂ : R) =
        ⟨(((2 * (p : ℤ) : ℤ) : ℚ) / (5 : ℕ) : ℚ),
          int_div_nat_mem_pLocalSubring (2 * (p : ℤ)) (by decide) h5cop⟩ := by
      apply Subtype.ext
      change 1 - (r : ℚ) / 5 + (j₂ : ℚ) = ((2 * (p : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)
      have hQ1 : (j₂ : ℚ) + 1 = (t : ℚ) := by exact_mod_cast hj₂_eq
      have hQ2 : 2 * (p : ℚ) + (r : ℚ) = 5 * (t : ℚ) := by exact_mod_cast ht
      push_cast
      linarith
    rw [hEq]
    exact pLocalSubring_dvd_int_div_nat (by decide) h5cop (dvd_mul_left (p : ℤ) 2)
  let denPref : S :=
    (ascPochhammer S n).eval (1 - ofS c35 * iS * (p : S)) *
      (ascPochhammer S n).eval (1 + ofS c35 * iS * (p : S))
  have hden_mod : (p : S) ^ 2 ∣ denPref - ofS ((n.factorial : R) ^ 2) := by
    have h2 := NumberTheory.ascPochhammer_mul_imag_mod (1 : S) (ofS c35) iS (p : S) n
    rw [ascPochhammer_eval_one_eq_fac, mul_comm] at h2
    simpa only [denPref, map_pow, map_natCast] using h2
  have hden_unit : IsUnit denPref := by
    have hfacU : IsUnit (n.factorial : R) := factorial_isUnit_pLocalSubring hn_lt
    refine NumberTheory.gaussLocal_isUnit_of_dvd_sub (hfacU.pow 2) ?_
    exact dvd_trans (dvd_pow_self (p : S) (by decide : 2 ≠ 0)) hden_mod
  let numPrefR : R := (ascPochhammer R n).eval (1 + r5) * (ascPochhammer R n).eval (1 - r5)
  let pref : S := udiv (ofS numPrefR) denPref hden_unit
  refine ⟨pref, ?_, ?_⟩
  · change emb pref = _
    dsimp only [pref, numPrefR, denPref]
    have hφr5 : emb (ofS r5) = (r : K) / 5 := by
      simpa only [Nat.cast_ofNat] using
        monicAdjoinToRat_gauss_of_int_div_nat p 5 r (by decide) h5cop
    have hφc35 : emb (ofS c35) = 3 / 5 := by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
        monicAdjoinToRat_gauss_of_int_div_nat p 5 3 (by decide) h5cop
    have hφi : emb iS = iK := NumberTheory.monicAdjoinToRat_root p NumberTheory.gaussPoly
    rw [map_udiv]
    simp only [map_mul, map_add, map_sub, map_one, map_natCast, map_ascPochhammer_eval,
      hφr5, hφc35, hφi]
    congr 1
    congr 1
    · congr 1; ring
    · congr 1; ring
  · refine dvd_udiv hden_unit ?_
    have hsqR : (p : R) ^ 2 ∣ numPrefR := by
      rw [sq]
      exact mul_dvd_mul hdvd1 hdvd2
    simpa only [map_pow, map_natCast] using map_dvd ofS hsqR

end Papers.arxiv_2012_13672
