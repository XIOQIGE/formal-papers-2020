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

public import Papers.arxiv_2012_13672.Theorem2Setup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Fifth-Cyclotomic LHS and RHS `₄F₃` Congruences (`arXiv:2012.13672v1`)

First half of the local $5$th-cyclotomic congruences in $\mathbb{Z}_{(p)}[\zeta_5]$ from
Section 3 (, `\eqref{new-1}` and `\eqref{new-2}`) of Victor J. W. Guo, Ji-Cai
Liu, and Michael J. Schlosser, *An extension of a supercongruence of Long and Ramakrishna*
(`arXiv:2012.13672v1`):

1. **LHS reduction modulo $p^5$ (`liu_seven_six_lhs_mod_pow_five`)**: lifts Liu's `₇F₆` sum to
   $\mathbb{Z}_{(p)}[\zeta_5]$ and proves $p^5 \mid r \cdot \mathrm{lhs} -
   \mathrm{theorem2Sum}\ r\ p$.
2. **RHS `₄F₃` reduction modulo $p$ (`liu_seven_six_rhs_four_three_mod_p`)**: lifts the rational
   ratio and terminating `₄F₃` factor on the right-hand side of Liu's specialization to
   $\mathbb{Z}_{(p)}[\zeta_5]$ and proves congruence modulo $p$ to
   $8 \cdot \mathrm{theorem2RhsSum}\ r$.

## Main declarations

- `Papers.arxiv_2012_13672.liu_seven_six_lhs_mod_pow_five`
- `Papers.arxiv_2012_13672.liu_seven_six_rhs_four_three_mod_p`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{new-1}`, `\eqref{new-2}`):
  `liu_seven_six_lhs_mod_pow_five`, `liu_seven_six_rhs_four_three_mod_p`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

private lemma liu_seven_six_lhs_term_eq {K : Type*} [Field K] {r : ℤ} {t a b c : K} {n m k : ℕ}
    (hr_ne : (r : K) ≠ 0) (hkf : (k.factorial : K) ≠ 0)
    (ht2_ne : (ascPochhammer K k).eval (t / 2) ≠ 0)
    (h1t2 : (ascPochhammer K k).eval (1 + t / 2) =
      (6 * (k : K) + (r : K)) / (r : K) * (ascPochhammer K k).eval (t / 2))
    (hD1 : (ascPochhammer K k).eval (1 + t + n) ≠ 0)
    (hD2 : (ascPochhammer K k).eval (1 + a) ≠ 0)
    (hD3 : (ascPochhammer K k).eval (1 + b) ≠ 0)
    (hD4 : (ascPochhammer K k).eval (1 + c) ≠ 0) :
    ((6 * (k : K) + (r : K)) * (ascPochhammer K k).eval t *
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (t - a) *
          (ascPochhammer K k).eval (t - b) * (ascPochhammer K k).eval (t - c) *
          (ascPochhammer K k).eval (1 - t - m + n + a + b + c))) /
      ((r : K) * (k.factorial : K) *
        ((ascPochhammer K k).eval (1 + t + n) * (ascPochhammer K k).eval (1 + a) *
          (ascPochhammer K k).eval (1 + b) * (ascPochhammer K k).eval (1 + c) *
          (ascPochhammer K k).eval (2 * t + m - n - a - b - c))) =
      Hypergeometric.generalizedCoeff
        ![t, 1 + t / 2, -(n : K), t - a, t - b, t - c, 1 - t - m + n + a + b + c]
        ![t / 2, 1 + t + n, 1 + a, 1 + b, 1 + c, 2 * t + m - n - a - b - c] 1 k := by
  rw [Hypergeometric.generalizedCoeff_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, one_pow, mul_one]
  rw [h1t2]
  field_simp [hr_ne, hkf, ht2_ne, hD1, hD2, hD3, hD4]

private lemma liu_seven_six_lhs_target_eq {p k : ℕ} {r : ℤ} {S : Type*} [CommRing S]
    (ofS : Rat.pLocalSubring p →+* S) (r3 fRk : Rat.pLocalSubring p)
    (hr3 : (r3 : ℚ) = (r : ℚ) / 3)
    (hfRk : (fRk : ℚ) = (6 * (k : ℚ) + (r : ℚ)) *
      ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6)
    (hden0_unit : IsUnit
      (ofS (r : Rat.pLocalSubring p) * (k.factorial : S) *
        ofS ((k.factorial : Rat.pLocalSubring p) ^ 5))) :
    ofS (r : Rat.pLocalSubring p) *
        udiv ((6 * (k : S) + ofS (r : Rat.pLocalSubring p)) *
            ((ascPochhammer S k).eval (ofS r3)) ^ 6)
          (ofS (r : Rat.pLocalSubring p) * (k.factorial : S) *
            ofS ((k.factorial : Rat.pLocalSubring p) ^ 5)) hden0_unit =
      ofS fRk := by
  apply hden0_unit.mul_right_cancel
  rw [mul_assoc, udiv_mul_cancel]
  have hEqR : (r : Rat.pLocalSubring p) *
        ((6 * (k : Rat.pLocalSubring p) + (r : Rat.pLocalSubring p)) *
          ((ascPochhammer (Rat.pLocalSubring p) k).eval r3) ^ 6) =
      fRk * ((r : Rat.pLocalSubring p) * (k.factorial : Rat.pLocalSubring p) *
        (k.factorial : Rat.pLocalSubring p) ^ 5) := by
    apply Subtype.ext
    have hpochQ : (((ascPochhammer (Rat.pLocalSubring p) k).eval r3 : Rat.pLocalSubring p) : ℚ) =
        (ascPochhammer ℚ k).eval ((r : ℚ) / 3) := by
      rw [← hr3]; simpa using map_ascPochhammer_eval (Rat.pLocalSubring p).subtype k r3
    change (r : ℚ) * ((6 * (k : ℚ) + (r : ℚ)) *
        (((ascPochhammer (Rat.pLocalSubring p) k).eval r3 : Rat.pLocalSubring p) : ℚ) ^ 6) =
      (fRk : ℚ) * ((r : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) ^ 5)
    rw [hpochQ, hfRk, div_pow]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hkf]
  have hEqS := congrArg ofS hEqR
  have hL : ofS ((r : Rat.pLocalSubring p) *
        ((6 * (k : Rat.pLocalSubring p) + (r : Rat.pLocalSubring p)) *
          ((ascPochhammer (Rat.pLocalSubring p) k).eval r3) ^ 6)) =
      ofS (r : Rat.pLocalSubring p) *
        ((6 * (k : S) + ofS (r : Rat.pLocalSubring p)) *
          ((ascPochhammer S k).eval (ofS r3)) ^ 6) := by
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat]
    rw [map_ascPochhammer_eval]
  have hR : ofS (fRk * ((r : Rat.pLocalSubring p) * (k.factorial : Rat.pLocalSubring p) *
        (k.factorial : Rat.pLocalSubring p) ^ 5)) =
      ofS fRk * (ofS (r : Rat.pLocalSubring p) * (k.factorial : S) *
        ofS ((k.factorial : Rat.pLocalSubring p) ^ 5)) := by
    rw [map_mul, map_mul, map_mul, map_natCast]
  rw [← hL, ← hR, hEqS]

/-- **LHS reduction modulo $p^5$**: for a prime $p$ and integer $r \le 1$ with $\gcd(r, 3) = 1$,
$3 \mid p + r$, and $3 - r \le p$, the ${}_7F_6$ sum on the left-hand side of Liu's specialization
lifts to $\mathbb{Z}_{(p)}[\zeta_5]$ and satisfies
$p^5 \mid r \cdot \mathrm{lhs} - \mathrm{theorem2Sum}\ r\ p$ in $\mathbb{Z}_{(p)}[\zeta_5]$. -/
theorem liu_seven_six_lhs_mod_pow_five {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1) (hp : p.Prime)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let t : cyclo5Field := (r : cyclo5Field) / 3
    let a : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root / 3
    let b : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 2 / 3
    let c : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 3 / 3
    ∃ lhs : cyclo5Local p,
      NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly lhs =
        Hypergeometric.terminatingGeneralized (liuTruncIndex r p)
          ![t, 1 + t / 2, -(liuTruncIndex r p : cyclo5Field), t - a, t - b, t - c,
            1 - t - liuUpperIndex r + liuTruncIndex r p + a + b + c]
          ![t / 2, 1 + t + liuTruncIndex r p, 1 + a, 1 + b, 1 + c,
            2 * t + liuUpperIndex r - liuTruncIndex r p - a - b - c] 1 ∧
      ∀ s : Rat.pLocalSubring p, (s : ℚ) = theorem2Sum r p →
        (p : cyclo5Local p) ^ 5 ∣
          AdjoinRoot.of _ (r : Rat.pLocalSubring p) * lhs - AdjoinRoot.of _ s := by
  intro t a b c
  let K := cyclo5Field; let R := Rat.pLocalSubring p; let S := cyclo5Local p
  let ζ : K := cyclo5Root; let ζS : S := AdjoinRoot.root _
  let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat; let m : ℕ := (1 - r).toNat
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly
  let ofS : R →+* S := AdjoinRoot.of _
  have hζS : 1 + ζS + ζS ^ 2 + ζS ^ 3 + ζS ^ 4 = 0 := NumberTheory.cyclo5Poly_root_sum R
  have hζK : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := NumberTheory.cyclo5Poly_root_sum ℚ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h3n, hm_eq, _, hn_lt, _, hpnr, hp3⟩ := thm2_arith hr_le hr_coprime hp hp_mod hp_ge
  have h3cop : (3 : ℕ).Coprime p := coprime_three_of_ne_three hp hp3
  have h3nr : ¬ (3 : ℤ) ∣ r := three_not_dvd_of_gcd hr_coprime
  let r3 : R := ⟨(r : ℚ) / 3, int_div_nat_mem_pLocalSubring r (by decide) h3cop⟩
  let c23 : R := ⟨(2 : ℚ) / 3, int_div_nat_mem_pLocalSubring 2 (by decide) h3cop⟩
  have hr_unit : IsUnit (r : R) := by
    have hu := int_div_nat_isUnit_pLocalSubring (p := p) (d := 1) (a := r)
      one_ne_zero (Nat.coprime_one_left p) hpnr
    convert hu using 1; exact Subtype.ext (by simp)
  let num76 : ℕ → S := fun k ↦
    (6 * (k : S) + ofS (r : R)) * (ascPochhammer S k).eval (ofS r3) *
      ((ascPochhammer S k).eval (ofS r3 + (-ofS c23) * (p : S)) *
        (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS * (p : S)) *
        (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 2 * (p : S)) *
        (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 3 * (p : S)) *
        (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 4 * (p : S)))
  let den76_prod : ℕ → S := fun k ↦
    (ascPochhammer S k).eval (1 + ofS c23 * (p : S)) *
      (ascPochhammer S k).eval (1 + ofS c23 * ζS * (p : S)) *
      (ascPochhammer S k).eval (1 + ofS c23 * ζS ^ 2 * (p : S)) *
      (ascPochhammer S k).eval (1 + ofS c23 * ζS ^ 3 * (p : S)) *
      (ascPochhammer S k).eval (1 + ofS c23 * ζS ^ 4 * (p : S))
  let den76 : ℕ → S := fun k ↦ ofS (r : R) * (k.factorial : S) * den76_prod k
  have hden76_mod : ∀ k, (p : S) ^ 5 ∣ den76_prod k - ofS ((k.factorial : R) ^ 5) := fun k ↦ by
    have h5 := NumberTheory.ascPochhammer_prod_fifth_roots_mod hζS (1 : S) (ofS c23) (p : S) k
    rw [ascPochhammer_eval_one_eq_fac] at h5
    simpa only [den76_prod, map_pow, map_natCast] using h5
  have hden76_unit : ∀ k ∈ Finset.range (n + 1), IsUnit (den76 k) := fun k hk ↦ by
    have hkp : k < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn_lt
    have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
    have hprodU : IsUnit (den76_prod k) := NumberTheory.cyclo5Local_isUnit_of_dvd_sub (hfacU.pow 5)
      (dvd_trans (dvd_pow_self (p : S) (by decide : 5 ≠ 0)) (hden76_mod k))
    exact ((hr_unit.map ofS).mul (by simpa only [map_natCast] using hfacU.map ofS)).mul hprodU
  let termS : ℕ → S := fun k ↦
    if hk : k ∈ Finset.range (n + 1) then udiv (num76 k) (den76 k) (hden76_unit k hk) else 0
  let lhs : S := ∑ k ∈ Finset.range (n + 1), termS k
  have hφr3 : emb (ofS r3) = t := by
    simpa only [t, Nat.cast_ofNat] using
      monicAdjoinToRat_cyclo5_of_int_div_nat p 3 r (by decide) h3cop
  have hφc23 : emb (ofS c23) = (2 : K) / 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      monicAdjoinToRat_cyclo5_of_int_div_nat p 3 2 (by decide) h3cop
  have hφr : emb (ofS (r : R)) = (r : K) := by rw [monicAdjoinToRat_cyclo5_of_eq]; simp
  have hφζ : emb ζS = ζ := NumberTheory.monicAdjoinToRat_root p NumberTheory.cyclo5Poly
  have hrK_ne : (r : K) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hpnr (h0 ▸ dvd_zero _)
  refine ⟨lhs, ?_, ?_⟩
  · have h3nK : 3 * (n : K) = 2 * (p : K) - (r : K) := by exact_mod_cast h3n
    have hmK : (m : K) = 1 - (r : K) := by exact_mod_cast hm_eq
    have ha0 : t + -((2 : K) / 3) * (p : K) = -(n : K) := by
      dsimp only [t]; linear_combination h3nK / 3
    have ha1 : t + -((2 : K) / 3) * ζ * (p : K) = t - a := by dsimp only [a]; ring
    have ha2 : t + -((2 : K) / 3) * ζ ^ 2 * (p : K) = t - b := by dsimp only [b]; ring
    have ha3 : t + -((2 : K) / 3) * ζ ^ 3 * (p : K) = t - c := by dsimp only [c]; ring
    have ha4 : t + -((2 : K) / 3) * ζ ^ 4 * (p : K) = 1 - t - m + n + a + b + c := by
      dsimp only [t, a, b, c]; linear_combination hmK - h3nK / 3 - 2 * (p : K) / 3 * hζK
    have hb0 : 1 + (2 : K) / 3 * (p : K) = 1 + t + n := by
      dsimp only [t]; linear_combination -h3nK / 3
    have hb1 : 1 + (2 : K) / 3 * ζ * (p : K) = 1 + a := by dsimp only [a]; ring
    have hb2 : 1 + (2 : K) / 3 * ζ ^ 2 * (p : K) = 1 + b := by dsimp only [b]; ring
    have hb3 : 1 + (2 : K) / 3 * ζ ^ 3 * (p : K) = 1 + c := by dsimp only [c]; ring
    have hb4 : 1 + (2 : K) / 3 * ζ ^ 4 * (p : K) = 2 * t + m - n - a - b - c := by
      dsimp only [t, a, b, c]; linear_combination -hmK + h3nK / 3 + 2 * (p : K) / 3 * hζK
    rw [Hypergeometric.terminatingGeneralized_def, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    change emb (termS k) = _
    change k ∈ Finset.range (n + 1) at hk
    simp only [termS, dite_eq_left_of_eq_true (eq_true hk), map_udiv]
    have hφnum : emb (num76 k) = (6 * (k : K) + (r : K)) * (ascPochhammer K k).eval t *
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval (t - a) *
          (ascPochhammer K k).eval (t - b) * (ascPochhammer K k).eval (t - c) *
          (ascPochhammer K k).eval (1 - t - m + n + a + b + c)) := by
      dsimp only [num76]
      simp only [map_mul, map_add, map_neg, map_pow, map_natCast, map_ofNat,
        map_ascPochhammer_eval, hφr3, hφc23, hφr, hφζ]
      rw [ha0, ha1, ha2, ha3, ha4]
    have hφden : emb (den76 k) = (r : K) * (k.factorial : K) *
        ((ascPochhammer K k).eval (1 + t + n) * (ascPochhammer K k).eval (1 + a) *
          (ascPochhammer K k).eval (1 + b) * (ascPochhammer K k).eval (1 + c) *
          (ascPochhammer K k).eval (2 * t + m - n - a - b - c)) := by
      dsimp only [den76, den76_prod]
      simp only [map_mul, map_add, map_one, map_pow, map_natCast, map_ascPochhammer_eval,
        hφc23, hφr, hφζ]
      rw [hb0, hb1, hb2, hb3, hb4]
    have ht2_poch_ne : (ascPochhammer K k).eval (t / 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
        have hQ : ((r + 6 * (j : ℤ) : ℤ) : K) = 0 := by
          dsimp only [t] at h0; push_cast; linear_combination 6 * h0
        have hZ : r + 6 * (j : ℤ) = 0 := by exact_mod_cast hQ
        exact h3nr ⟨-2 * (j : ℤ), by omega⟩
    have hcancel := ascPochhammer_eval_one_add_div_field (t / 2) k
      (div_ne_zero (div_ne_zero hrK_ne (by norm_num)) (by norm_num)) ht2_poch_ne
    have hratio : (t / 2 + (k : K)) / (t / 2) = (6 * (k : K) + (r : K)) / (r : K) := by
      dsimp only [t]; field_simp [hrK_ne]; ring
    rw [hratio] at hcancel
    have h1t2 : (ascPochhammer K k).eval (1 + t / 2) =
        (6 * (k : K) + (r : K)) / (r : K) * (ascPochhammer K k).eval (t / 2) :=
      (div_eq_iff ht2_poch_ne).mp hcancel
    have hφden_ne : emb (den76 k) ≠ 0 := ((hden76_unit k hk).map emb).ne_zero
    rw [hφden] at hφden_ne
    have hR := right_ne_zero_of_mul hφden_ne
    rw [hφnum, hφden]
    exact liu_seven_six_lhs_term_eq hrK_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hφden_ne))
      ht2_poch_ne h1t2
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hR))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hR))))
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hR)))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hR))
  · intro s hs
    have htermR_mem : ∀ k ∈ Finset.range p,
        ((6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6) ∈ R := fun k hk ↦ by
      have hkp : k < p := Finset.mem_range.mp hk
      have hpoch : (ascPochhammer ℚ k).eval ((r : ℚ) / 3) ∈ R := by
        rw [ascPochhammer_eval_eq_prod_range]
        exact Subring.prod_mem _ fun j _ ↦
          Subring.add_mem _ r3.2 (Rat.mem_pLocalSubring_iff.mpr (Rat.isModIntegral_natCast p j))
      have hfac_cop : k.factorial.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp hkp)).symm
      rw [Rat.mem_pLocalSubring_iff]
      exact (((Rat.isModIntegral_natCast p 6).mul (Rat.isModIntegral_natCast p k)).add
        (Rat.isModIntegral_intCast p r)).mul
        (((Rat.mem_pLocalSubring_iff.mp hpoch).div_natCast k.factorial_ne_zero hfac_cop).pow 6)
    let fR : ℕ → R := fun k ↦
      if hk : k ∈ Finset.range p then
        ⟨(6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6, htermR_mem k hk⟩
      else 0
    have hs_eq : s = ∑ k ∈ Finset.range p, fR k := by
      apply Subtype.ext; rw [hs, theorem2Sum_def]
      change _ = (Rat.pLocalSubring p).subtype (∑ k ∈ Finset.range p, fR k)
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change _ = (fR k : ℚ); simp only [fR, dite_eq_left_of_eq_true (eq_true hk)]
    have hsplit : ∑ k ∈ Finset.range p, fR k =
        (∑ k ∈ Finset.range (n + 1), fR k) + ∑ k ∈ Finset.Ico (n + 1) p, fR k := by
      rw [Finset.sum_range_add_sum_Ico fR hn_lt]
    have hmain_term : ∀ k ∈ Finset.range (n + 1),
        (p : S) ^ 5 ∣ ofS (r : R) * termS k - ofS (fR k) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkp : k < p := lt_of_le_of_lt hkn hn_lt
      have hk_p : k ∈ Finset.range p := Finset.mem_range.mpr hkp
      have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
      have hden0_unit : IsUnit (ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 5)) :=
        ((hr_unit.map ofS).mul (by simpa only [map_natCast] using hfacU.map ofS)).mul
          ((hfacU.pow 5).map ofS)
      have hnum_mod : (p : S) ^ 5 ∣
          num76 k - (6 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r3)) ^ 6 := by
        have h5 := NumberTheory.ascPochhammer_prod_fifth_roots_mod hζS (ofS r3) (-ofS c23) (p : S) k
        have hEq : num76 k - (6 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r3)) ^ 6 =
            ((6 * (k : S) + ofS (r : R)) * (ascPochhammer S k).eval (ofS r3)) *
              ((ascPochhammer S k).eval (ofS r3 + (-ofS c23) * (p : S)) *
                (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS * (p : S)) *
                (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 2 * (p : S)) *
                (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 3 * (p : S)) *
                (ascPochhammer S k).eval (ofS r3 + (-ofS c23) * ζS ^ 4 * (p : S)) -
                ((ascPochhammer S k).eval (ofS r3)) ^ 5) := by dsimp only [num76]; ring
        rw [hEq]; exact dvd_mul_of_dvd_right h5 _
      have hden_mod : (p : S) ^ 5 ∣
          den76 k - ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 5) := by
        rw [show den76 k - ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 5) =
            (ofS (r : R) * (k.factorial : S)) * (den76_prod k - ofS ((k.factorial : R) ^ 5)) by
          dsimp only [den76]; ring]
        exact dvd_mul_of_dvd_right (hden76_mod k) _
      have hdiv_mod := dvd_sub_udiv (hden76_unit k hk) hden0_unit hnum_mod hden_mod
      have hmul_r : (p : S) ^ 5 ∣
          ofS (r : R) * termS k -
            ofS (r : R) *
              udiv ((6 * (k : S) + ofS (r : R)) * ((ascPochhammer S k).eval (ofS r3)) ^ 6)
                (ofS (r : R) * (k.factorial : S) * ofS ((k.factorial : R) ^ 5)) hden0_unit := by
        simp only [termS, dite_eq_left_of_eq_true (eq_true hk), ← mul_sub]
        exact dvd_mul_of_dvd_right hdiv_mod _
      have hfRk : (fR k : ℚ) = (6 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 := by
        simp only [fR, dite_eq_left_of_eq_true (eq_true hk_p)]
      have htarget_eq := liu_seven_six_lhs_target_eq ofS r3 (fR k) rfl hfRk hden0_unit
      rwa [htarget_eq] at hmul_r
    have htail_term : ∀ k ∈ Finset.Ico (n + 1) p, (p : R) ^ 5 ∣ fR k := fun k hk ↦ by
      have hk_lo : n < k := Nat.succ_le_iff.mp (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      have hk_p : k ∈ Finset.range p := Finset.mem_range.mpr hkp
      have hpoch_dvd : (p : R) ∣ (ascPochhammer R k).eval r3 := by
        refine dvd_ascPochhammer_eval_of_exists ⟨n, hk_lo, ?_⟩
        have hEq : r3 + (n : R) =
            ⟨(((2 * (p : ℤ) : ℤ) : ℚ) / (3 : ℕ) : ℚ),
              int_div_nat_mem_pLocalSubring (2 * (p : ℤ)) (by decide) h3cop⟩ := by
          apply Subtype.ext
          change (r : ℚ) / 3 + (n : ℚ) = ((2 * (p : ℤ) : ℤ) : ℚ) / ((3 : ℕ) : ℚ)
          have hQ : 3 * (n : ℚ) = 2 * (p : ℚ) - (r : ℚ) := by exact_mod_cast h3n
          push_cast; linarith
        rw [hEq]; exact pLocalSubring_dvd_int_div_nat (by decide) h3cop (dvd_mul_left (p : ℤ) 2)
      have hfacU : IsUnit (k.factorial : R) := factorial_isUnit_pLocalSubring hkp
      have hquot_eq : fR k = (6 * (k : R) + (r : R)) *
          (udiv ((ascPochhammer R k).eval r3) (k.factorial : R) hfacU) ^ 6 := by
        apply Subtype.ext
        have hval := map_udiv (Rat.pLocalSubring p).subtype
          ((ascPochhammer R k).eval r3) (k.factorial : R) hfacU
        have hpoch_val : (((ascPochhammer R k).eval r3 : R) : ℚ) =
            (ascPochhammer ℚ k).eval ((r : ℚ) / 3) := by
          simpa using map_ascPochhammer_eval (Rat.pLocalSubring p).subtype k r3
        have hfRk : (fR k : ℚ) = (6 * (k : ℚ) + (r : ℚ)) *
            ((ascPochhammer ℚ k).eval ((r : ℚ) / 3) / (k.factorial : ℚ)) ^ 6 := by
          simp only [fR, dite_eq_left_of_eq_true (eq_true hk_p)]
        rw [hfRk]
        change _ = (Rat.pLocalSubring p).subtype
          ((6 * (k : R) + (r : R)) *
            (udiv ((ascPochhammer R k).eval r3) (k.factorial : R) hfacU) ^ 6)
        simp only [map_mul, map_add, map_pow, map_natCast, map_intCast, map_ofNat, hval]
        change _ = (6 * (k : ℚ) + (r : ℚ)) *
          ((((ascPochhammer R k).eval r3 : R) : ℚ) / (k.factorial : ℚ)) ^ 6
        rw [hpoch_val]
      rw [hquot_eq]
      have hpow6 : (p : R) ^ 6 ∣ (udiv ((ascPochhammer R k).eval r3) (k.factorial : R) hfacU) ^ 6 :=
        pow_dvd_pow_of_dvd (dvd_udiv hfacU hpoch_dvd) 6
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : R) (by decide : 5 ≤ 6)) hpow6) _
    have hsum_main : (p : S) ^ 5 ∣
        ofS (r : R) * lhs - ofS (∑ k ∈ Finset.range (n + 1), fR k) := by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum hmain_term
    have hsum_tail : (p : S) ^ 5 ∣ ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k) := by
      simpa only [map_pow, map_natCast] using map_dvd ofS (Finset.dvd_sum htail_term)
    rw [hs_eq, hsplit, map_add,
      show ofS (r : R) * lhs - (ofS (∑ k ∈ Finset.range (n + 1), fR k) +
          ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k)) =
        (ofS (r : R) * lhs - ofS (∑ k ∈ Finset.range (n + 1), fR k)) -
          ofS (∑ k ∈ Finset.Ico (n + 1) p, fR k) by ring]
    exact dvd_sub hsum_main hsum_tail

/-- **RHS ${}_4F_3$ factor modulo $p$**: for a prime $p$ and integer $r \le 1$ with
$\gcd(r, 3) = 1$, $3 \mid p + r$, and $3 - r \le p$, the product of the rational ratio and
terminating ${}_4F_3$ on the right-hand side of Liu's specialization lifts to
$\mathbb{Z}_{(p)}[\zeta_5]$ and is congruent modulo $p$ to $8 \cdot \mathrm{theorem2RhsSum}\ r$. -/
theorem liu_seven_six_rhs_four_three_mod_p {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_coprime : Int.gcd r 3 = 1) (hp : p.Prime)
    (hp_mod : (3 : ℤ) ∣ (p : ℤ) + r) (hp_ge : 3 - r ≤ (p : ℤ)) :
    let t : cyclo5Field := (r : cyclo5Field) / 3
    let a : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root / 3
    let b : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 2 / 3
    let c : cyclo5Field := 2 * (p : cyclo5Field) * cyclo5Root ^ 3 / 3
    ∃ rhs43 : cyclo5Local p,
      NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly rhs43 =
        (((a + b + 1 - liuUpperIndex r - t) * (a + c + 1 - liuUpperIndex r - t) *
            (b + c + 1 - liuUpperIndex r - t)) /
          ((a + b + liuTruncIndex r p + 1 - liuUpperIndex r - t) *
            (a + c + liuTruncIndex r p + 1 - liuUpperIndex r - t) *
            (b + c + liuTruncIndex r p + 1 - liuUpperIndex r - t))) *
        Hypergeometric.terminatingGeneralized (liuUpperIndex r)
          ![-(liuUpperIndex r : cyclo5Field), -(liuTruncIndex r p : cyclo5Field),
            a + b + c + 1 - liuUpperIndex r - 2 * t,
            a + b + c + 1 + liuTruncIndex r p - liuUpperIndex r - t]
          ![a + b + 1 - liuUpperIndex r - t, a + c + 1 - liuUpperIndex r - t,
            b + c + 1 - liuUpperIndex r - t] 1 ∧
      ∃ s4R : Rat.pLocalSubring p, (s4R : ℚ) = theorem2RhsSum r ∧
        (p : cyclo5Local p) ∣
          rhs43 - AdjoinRoot.of _ ((8 : Rat.pLocalSubring p) * s4R) := by
  intro t a b c
  let K := cyclo5Field; let R := Rat.pLocalSubring p; let S := cyclo5Local p
  let ζ : K := cyclo5Root; let ζS : S := AdjoinRoot.root _
  let n : ℕ := ((2 * (p : ℤ) - r) / 3).toNat; let m : ℕ := (1 - r).toNat
  let emb : S →+* K := NumberTheory.monicAdjoinToRat p NumberTheory.cyclo5Poly
  let ofS : R →+* S := AdjoinRoot.of _
  have : Fact p.Prime := ⟨hp⟩
  have hζK : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := NumberTheory.cyclo5Poly_root_sum ℚ
  obtain ⟨h3n, hm_eq, _, hn_lt, hm_lt_n, hpnr, hp3⟩ := thm2_arith hr_le hr_coprime hp hp_mod hp_ge
  have hm_lt_p : m < p := lt_trans hm_lt_n hn_lt
  have h3cop : (3 : ℕ).Coprime p := coprime_three_of_ne_three hp hp3
  let r3 : R := ⟨(r : ℚ) / 3, int_div_nat_mem_pLocalSubring r (by decide) h3cop⟩
  let r23 : R := ⟨(2 * (r : ℚ)) / 3, by
    have h := int_div_nat_mem_pLocalSubring (p := p) (d := 3) (2 * r) (by decide) h3cop
    simpa only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] using h⟩
  let c23 : R := ⟨(2 : ℚ) / 3, int_div_nat_mem_pLocalSubring 2 (by decide) h3cop⟩
  have hr3_unit : IsUnit r3 := int_div_nat_isUnit_pLocalSubring (by decide) h3cop hpnr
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
  let α₁ : S := ofS r23 + ofS c23 * (ζS + ζS ^ 2) * (p : S)
  let α₂ : S := ofS r23 + ofS c23 * (ζS + ζS ^ 3) * (p : S)
  let α₃ : S := ofS r23 + ofS c23 * (ζS ^ 2 + ζS ^ 3) * (p : S)
  let β₁ : S := ofS r3 + ofS c23 * (1 + ζS + ζS ^ 2) * (p : S)
  let β₂ : S := ofS r3 + ofS c23 * (1 + ζS + ζS ^ 3) * (p : S)
  let β₃ : S := ofS r3 + ofS c23 * (1 + ζS ^ 2 + ζS ^ 3) * (p : S)
  have hβ_unit : IsUnit (β₁ * β₂ * β₃) := by
    have hu : ∀ w : S, IsUnit (ofS r3 + w * (p : S)) := fun w ↦
      NumberTheory.cyclo5Local_isUnit_of_dvd_sub hr3_unit ⟨w, by ring⟩
    exact ((hu _).mul (hu _)).mul (hu _)
  let ratFactorS : S := udiv (α₁ * α₂ * α₃) (β₁ * β₂ * β₃) hβ_unit
  have hrat_mod : (p : S) ∣ ratFactorS - ofS (8 : R) := by
    have hα_mod : (p : S) ∣ α₁ * α₂ * α₃ - ofS (r23 ^ 3) := by
      rw [show r23 ^ 3 = r23 * r23 * r23 by ring, map_mul, map_mul]
      exact dvd_sub_mul (dvd_sub_mul ⟨ofS c23 * (ζS + ζS ^ 2), by dsimp [α₁]; ring⟩
        ⟨ofS c23 * (ζS + ζS ^ 3), by dsimp [α₂]; ring⟩)
        ⟨ofS c23 * (ζS ^ 2 + ζS ^ 3), by dsimp [α₃]; ring⟩
    have hβ_mod : (p : S) ∣ β₁ * β₂ * β₃ - ofS (r3 ^ 3) := by
      rw [show r3 ^ 3 = r3 * r3 * r3 by ring, map_mul, map_mul]
      exact dvd_sub_mul (dvd_sub_mul ⟨ofS c23 * (1 + ζS + ζS ^ 2), by dsimp [β₁]; ring⟩
        ⟨ofS c23 * (1 + ζS + ζS ^ 3), by dsimp [β₂]; ring⟩)
        ⟨ofS c23 * (1 + ζS ^ 2 + ζS ^ 3), by dsimp [β₃]; ring⟩
    have h8eq :
        ofS (8 : R) = udiv (ofS (r23 ^ 3)) (ofS (r3 ^ 3)) ((hr3_unit.pow 3).map ofS) := by
      apply NumberTheory.monicAdjoinToRat_injective NumberTheory.cyclo5Poly_monic
      change emb _ = emb _
      rw [map_udiv, map_pow, map_pow, map_pow, map_pow, hφr23, hφr3, monicAdjoinToRat_cyclo5_of_eq]
      have hrK_ne : (r : K) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hpnr (h0 ▸ dvd_zero _)
      have ht_ne : t ≠ 0 := div_ne_zero hrK_ne (by norm_num)
      change ((8 : ℚ) : K) = (2 * (r : K) / 3) ^ 3 / t ^ 3
      dsimp only [t] at ht_ne ⊢; push_cast; field_simp [ht_ne, hrK_ne]; ring
    rw [h8eq]; exact dvd_sub_udiv hβ_unit ((hr3_unit.pow 3).map ofS) hα_mod hβ_mod
  have h2r3_unit : ∀ k ≤ m, IsUnit ((ascPochhammer R k).eval r23) := fun k hkm ↦ by
    refine isUnit_ascPochhammer_eval fun j hj ↦ ?_
    have hEq : r23 + (j : R) =
        ⟨((2 * r + 3 * (j : ℤ) : ℤ) : ℚ) / (3 : ℕ),
          int_div_nat_mem_pLocalSubring (2 * r + 3 * (j : ℤ)) (by decide) h3cop⟩ := by
      apply Subtype.ext; change (2 * (r : ℚ)) / 3 + (j : ℚ) = _; push_cast; ring
    rw [hEq]
    exact int_div_nat_isUnit_pLocalSubring (by decide) h3cop
      (thm2_not_dvd_two_r_add_three_mul hr_coprime hp_mod hp_ge (by omega))
  let u2S : S := ofS r3 - ofS c23 * (p : S)
  let u3S : S := ofS r3 - ofS c23 * (1 + ζS ^ 4) * (p : S)
  let u4S : S := ofS r3 - ofS c23 * ζS ^ 4 * (p : S)
  let num43 : ℕ → S := fun k ↦
    (ascPochhammer S k).eval (ofS ((r - 1 : ℤ) : R)) *
      (ascPochhammer S k).eval u2S * (ascPochhammer S k).eval u3S * (ascPochhammer S k).eval u4S
  let den43 : ℕ → S := fun k ↦
    (k.factorial : S) *
      ((ascPochhammer S k).eval α₁ * (ascPochhammer S k).eval α₂ * (ascPochhammer S k).eval α₃)
  let num0R : ℕ → R := fun k ↦
    (ascPochhammer R k).eval ((r - 1 : ℤ) : R) * ((ascPochhammer R k).eval r3) ^ 3
  let den0R : ℕ → R := fun k ↦
    (k.factorial : R) * ((ascPochhammer R k).eval r23) ^ 3
  have hden0R_unit : ∀ k ∈ Finset.range (m + 1), IsUnit (den0R k) := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (factorial_isUnit_pLocalSubring (lt_of_le_of_lt hkm hm_lt_p)).mul
      ((h2r3_unit k hkm).pow 3)
  have hden43_mod : ∀ k, (p : S) ∣ den43 k - ofS (den0R k) := fun k ↦ by
    have h1 := dvd_ascPochhammer_sub k (⟨ofS c23 * (ζS + ζS ^ 2), by dsimp [α₁]; ring⟩ :
      (p : S) ∣ α₁ - ofS r23)
    have h2 := dvd_ascPochhammer_sub k (⟨ofS c23 * (ζS + ζS ^ 3), by dsimp [α₂]; ring⟩ :
      (p : S) ∣ α₂ - ofS r23)
    have h3 := dvd_ascPochhammer_sub k (⟨ofS c23 * (ζS ^ 2 + ζS ^ 3), by dsimp [α₃]; ring⟩ :
      (p : S) ∣ α₃ - ofS r23)
    have hprod := dvd_sub_mul (dvd_sub_mul h1 h2) h3
    rw [show ofS (den0R k) = (k.factorial : S) *
        ((ascPochhammer S k).eval (ofS r23) * (ascPochhammer S k).eval (ofS r23) *
          (ascPochhammer S k).eval (ofS r23)) by
      dsimp only [den0R]; simp only [map_mul, map_natCast, map_pow, map_ascPochhammer_eval]; ring]
    dsimp only [den43]; rw [← mul_sub]; exact dvd_mul_of_dvd_right hprod _
  have hden43_unit : ∀ k ∈ Finset.range (m + 1), IsUnit (den43 k) := fun k hk ↦
    NumberTheory.cyclo5Local_isUnit_of_dvd_sub (hden0R_unit k hk) (hden43_mod k)
  let term43S : ℕ → S := fun k ↦
    if hk : k ∈ Finset.range (m + 1) then udiv (num43 k) (den43 k) (hden43_unit k hk) else 0
  let term0R : ℕ → R := fun k ↦
    if hk : k ∈ Finset.range (m + 1) then udiv (num0R k) (den0R k) (hden0R_unit k hk) else 0
  let s4S : S := ∑ k ∈ Finset.range (m + 1), term43S k
  let s4R : R := ∑ k ∈ Finset.range (m + 1), term0R k
  have hs4R_val : (s4R : ℚ) = theorem2RhsSum r := by
    rw [theorem2RhsSum_def]
    change (Rat.pLocalSubring p).subtype (∑ k ∈ Finset.range (m + 1), term0R k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [term0R]; rw [dite_eq_left_of_eq_true (eq_true hk), map_udiv]
    dsimp only [num0R, den0R]
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast,
      map_ascPochhammer_eval, map_ascPochhammer_eval, map_ascPochhammer_eval,
      ascPochhammer_eval_one_eq_fac]
    change (ascPochhammer ℚ k).eval ((r - 1 : ℤ) : ℚ) *
        ((ascPochhammer ℚ k).eval ((r : ℚ) / 3)) ^ 3 /
      ((k.factorial : ℚ) * ((ascPochhammer ℚ k).eval (2 * (r : ℚ) / 3)) ^ 3) = _
    push_cast; rfl
  have hs4_mod : (p : S) ∣ s4S - ofS s4R := by
    dsimp only [s4S, s4R]; rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk ↦ ?_
    simp only [term43S, term0R, dite_eq_left_of_eq_true (eq_true hk)]
    have hof_udiv : ofS (udiv (num0R k) (den0R k) (hden0R_unit k hk)) =
        udiv (ofS (num0R k)) (ofS (den0R k)) ((hden0R_unit k hk).map ofS) := by
      apply NumberTheory.monicAdjoinToRat_injective NumberTheory.cyclo5Poly_monic
      change emb _ = emb _
      rw [map_udiv, ← RingHom.comp_apply, map_udiv]; rfl
    rw [hof_udiv]
    refine dvd_sub_udiv (hden43_unit k hk) ((hden0R_unit k hk).map ofS) ?_ (hden43_mod k)
    have h2 := dvd_ascPochhammer_sub k (⟨-ofS c23, by dsimp [u2S]; ring⟩ : (p : S) ∣ u2S - ofS r3)
    have h3 := dvd_ascPochhammer_sub k (⟨-ofS c23 * (1 + ζS ^ 4), by dsimp [u3S]; ring⟩ :
      (p : S) ∣ u3S - ofS r3)
    have h4 := dvd_ascPochhammer_sub k (⟨-ofS c23 * ζS ^ 4, by dsimp [u4S]; ring⟩ :
      (p : S) ∣ u4S - ofS r3)
    have hprod := dvd_sub_mul (dvd_sub_mul h2 h3) h4
    rw [show ofS (num0R k) = (ascPochhammer S k).eval (ofS ((r - 1 : ℤ) : R)) *
        ((ascPochhammer S k).eval (ofS r3) * (ascPochhammer S k).eval (ofS r3) *
          (ascPochhammer S k).eval (ofS r3)) by
      dsimp only [num0R]; simp only [map_mul, map_pow, map_ascPochhammer_eval]; ring]
    rw [show num43 k - _ = (ascPochhammer S k).eval (ofS ((r - 1 : ℤ) : R)) *
        ((ascPochhammer S k).eval u2S * (ascPochhammer S k).eval u3S *
            (ascPochhammer S k).eval u4S -
          (ascPochhammer S k).eval (ofS r3) * (ascPochhammer S k).eval (ofS r3) *
            (ascPochhammer S k).eval (ofS r3)) by dsimp only [num43]; ring]
    exact dvd_mul_of_dvd_right hprod _
  have hφα₁ : emb α₁ = a + b + 1 - m - t := by
    dsimp only [α₁]; simp only [map_add, map_mul, map_pow, map_natCast, hφr23, hφc23, hφζ]
    dsimp only [t, a, b]; linear_combination hmK
  have hφα₂ : emb α₂ = a + c + 1 - m - t := by
    dsimp only [α₂]; simp only [map_add, map_mul, map_pow, map_natCast, hφr23, hφc23, hφζ]
    dsimp only [t, a, c]; linear_combination hmK
  have hφα₃ : emb α₃ = b + c + 1 - m - t := by
    dsimp only [α₃]; simp only [map_add, map_mul, map_pow, map_natCast, hφr23, hφc23, hφζ]
    dsimp only [t, b, c]; linear_combination hmK
  have hφβ₁ : emb β₁ = a + b + n + 1 - m - t := by
    dsimp only [β₁]; simp only [map_add, map_mul, map_one, map_pow, map_natCast, hφr3, hφc23, hφζ]
    dsimp only [t, a, b]; linear_combination hmK - h3nK / 3
  have hφβ₂ : emb β₂ = a + c + n + 1 - m - t := by
    dsimp only [β₂]; simp only [map_add, map_mul, map_one, map_pow, map_natCast, hφr3, hφc23, hφζ]
    dsimp only [t, a, c]; linear_combination hmK - h3nK / 3
  have hφβ₃ : emb β₃ = b + c + n + 1 - m - t := by
    dsimp only [β₃]; simp only [map_add, map_mul, map_one, map_pow, map_natCast, hφr3, hφc23, hφζ]
    dsimp only [t, b, c]; linear_combination hmK - h3nK / 3
  have hφu2 : emb u2S = -(n : K) := by
    dsimp only [u2S]; simp only [map_sub, map_mul, map_natCast, hφr3, hφc23]
    dsimp only [t]; linear_combination h3nK / 3
  have hφu3 : emb u3S = a + b + c + 1 - m - 2 * t := by
    dsimp only [u3S]
    simp only [map_sub, map_add, map_mul, map_one, map_pow, map_natCast, hφr3, hφc23, hφζ]
    dsimp only [t, a, b, c]; linear_combination hmK - 2 * (p : K) / 3 * hζK
  have hφu4 : emb u4S = a + b + c + 1 + n - m - t := by
    dsimp only [u4S]; simp only [map_sub, map_mul, map_pow, map_natCast, hφr3, hφc23, hφζ]
    dsimp only [t, a, b, c]; linear_combination hmK - h3nK / 3 - 2 * (p : K) / 3 * hζK
  have hφrm1 : emb (ofS ((r - 1 : ℤ) : R)) = -(m : K) := by
    rw [monicAdjoinToRat_cyclo5_of_eq]; simp; linear_combination hmK
  refine ⟨ratFactorS * s4S, ?_, s4R, hs4R_val, ?_⟩
  · change emb (ratFactorS * s4S) = _
    rw [map_mul]
    congr 1
    · dsimp only [ratFactorS]
      rw [map_udiv]; simp only [map_mul, hφα₁, hφα₂, hφα₃, hφβ₁, hφβ₂, hφβ₃]; rfl
    · rw [Hypergeometric.terminatingGeneralized_def, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      change k ∈ Finset.range (m + 1) at hk
      dsimp only [term43S]; rw [dite_eq_left_of_eq_true (eq_true hk), map_udiv]
      dsimp only [num43, den43]
      simp only [map_mul, map_natCast, map_ascPochhammer_eval, hφrm1, hφu2, hφu3, hφu4,
        hφα₁, hφα₂, hφα₃]
      rw [Hypergeometric.generalizedCoeff_def]
      dsimp only [K]
      simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        one_pow, mul_one, mul_assoc]
      rfl
  · rw [map_mul]; exact dvd_sub_mul hrat_mod hs4_mod

end Papers.arxiv_2012_13672
