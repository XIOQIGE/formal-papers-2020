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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WellPoised
public import Papers.arxiv_2012_13672.Arithmetic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1 Sum, Arithmetic, and Whipple `₆F₅` Specialization (`arXiv:2012.13672v1`)

Setup and Section 2 specialization for Theorem 1 (, `\eqref{eq:thm1}`) of
Victor J. W. Guo, Ji-Cai Liu, and Michael J. Schlosser, *An extension of a supercongruence of
Long and Ramakrishna* (`arXiv:2012.13672v1`):

1. **Truncated hypergeometric sum (`theorem1Sum`)**: defines
   $\sum_{k = 0}^{p - 1} (10 k + r) \left(\frac{(r / 5)_k}{k!}\right)^5$ and proves its
   $p^4$-integrality (`theorem1Sum_isModIntegral`) for every prime $p \ne 5$.
2. **Base-5 and Gaussian field helpers**: proves index bounds for $n = (3 p - r) / 5$ and
   lifting lemmas for $\mathbb{Z}_{(p)}[i] \hookrightarrow \mathbb{Q}(i)$.
3. **Whipple `₆F₅` specialization (`whipple_six_five_specialization`)**: specializes
   `Hypergeometric.terminatingGeneralized_whipple_seven_six` in $\mathbb{Q}(i)$ to obtain
   `\eqref{eq:6f5}`.

## Main declarations

- `Papers.arxiv_2012_13672.theorem1Sum`, `Papers.arxiv_2012_13672.theorem1Sum_def`,
  `Papers.arxiv_2012_13672.theorem1Sum_isModIntegral`
- `Papers.arxiv_2012_13672.whipple_six_five_specialization`

## Source correspondence

- `main.tex` (`arXiv:2012.13672v1`, ,
  `\eqref{eq:thm1}`, , `\eqref{eq:6f5}`):
  `theorem1Sum`, `theorem1Sum_isModIntegral`, `whipple_six_five_specialization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13672

open Finset Polynomial
open scoped Nat

/-! ### 1. Truncated Hypergeometric Sum and Base-5 Arithmetic -/

/-- The truncated hypergeometric sum
$\sum_{k = 0}^{p - 1} (10 k + r) \left(\frac{(r / 5)_k}{k!}\right)^5$. -/
noncomputable def theorem1Sum (r : ℤ) (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range p,
    (10 * (k : ℚ) + (r : ℚ)) * ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5

/-- Definitional unfolding of `theorem1Sum`. -/
theorem theorem1Sum_def (r : ℤ) (p : ℕ) :
    theorem1Sum r p =
      ∑ k ∈ Finset.range p,
        (10 * (k : ℚ) + (r : ℚ)) *
          ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) ^ 5 :=
  rfl

/-- Coprimality of `5` and a prime `p ≠ 5`. -/
lemma coprime_five_of_prime_ne_five {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    (5 : ℕ).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd ↦
    hp5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left hp.ne_one)).symm

/-- Coprimality of `10` and a prime `p ≠ 2, 5`. -/
lemma coprime_ten_of_odd_prime_ne_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (10 : ℕ).Coprime p := by
  have h2 : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)).symm
  have h5 := coprime_five_of_prime_ne_five hp hp5
  simpa only [show (10 : ℕ) = 2 * 5 by decide] using h2.mul_left h5

/-- If $\gcd(r, 5) = 1$ and $5 \mid 2 p + r$, then $5 \nmid p$. -/
lemma prime_not_dvd_five_of_dvd {r : ℤ} {p : ℕ}
    (hr_coprime : Int.gcd r 5 = 1) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r) :
    ¬ (5 : ℤ) ∣ (p : ℤ) := by
  intro h5p
  have h5r : (5 : ℤ) ∣ r := by
    simpa only [add_sub_cancel_left] using dvd_sub hp_mod (dvd_mul_of_dvd_right h5p 2)
  have h5gcd : 5 ∣ Int.gcd r 5 := Nat.dvd_gcd (Int.natCast_dvd.mp h5r) (dvd_refl 5)
  rw [hr_coprime] at h5gcd; omega

/-- If $\gcd(r, 5) = 1$ and $5 \mid 2 p + r$, then $p \ne 5$. -/
lemma prime_ne_five_of_dvd {r : ℤ} {p : ℕ}
    (hr_coprime : Int.gcd r 5 = 1) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r) : p ≠ 5 :=
  fun h ↦ prime_not_dvd_five_of_dvd hr_coprime hp_mod (h ▸ dvd_refl 5)

/-- If $r \le 1$ is odd with $\gcd(r, 5) = 1$ and $p$ is a prime satisfying $5 \mid 2 p + r$ and
$5 - r \le 2 p$, then $p \nmid r$. -/
lemma prime_not_dvd_r {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_odd : Odd r) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) : ¬ (p : ℤ) ∣ r := by
  rintro ⟨q, hq⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨t, ht⟩ := hr_odd
  have hq_eq : q = -1 := by
    have : q ≤ 0 := by nlinarith
    have : -2 < q := by nlinarith
    have : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; omega
    omega
  have hr_eq : r = -(p : ℤ) := by rw [hq, hq_eq]; ring
  have h5p : (5 : ℤ) ∣ (p : ℤ) := by
    rw [hr_eq] at hp_mod
    simpa [show 2 * (p : ℤ) + -(p : ℤ) = (p : ℤ) by ring] using hp_mod
  exact prime_not_dvd_five_of_dvd hr_coprime hp_mod h5p

private lemma five_dvd_three_mul_sub {r : ℤ} {p : ℕ}
    (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r) :
    (5 : ℤ) ∣ 3 * (p : ℤ) - r := by
  have h5p : (5 : ℤ) ∣ 5 * (p : ℤ) := dvd_mul_right 5 (p : ℤ)
  have hsub := dvd_sub h5p hp_mod
  simpa [show 5 * (p : ℤ) - (2 * (p : ℤ) + r) = 3 * (p : ℤ) - r by ring] using hsub

/-- Equation `5 * ((3p - r) / 5).toNat = 3p - r`. -/
lemma five_mul_n_eq {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r) :
    5 * (((3 * (p : ℤ) - r) / 5).toNat : ℤ) = 3 * (p : ℤ) - r := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨t, ht⟩ := five_dvd_three_mul_sub hp_mod
  have ht_nonneg : 0 ≤ t := by omega
  have hdiv : (3 * (p : ℤ) - r) / 5 = t := by
    rw [ht]
    exact Int.mul_ediv_cancel_left t (by decide)
  rw [hdiv, Int.toNat_of_nonneg ht_nonneg, ht]

/-- Bounds `0 < n < p` for `n = ((3p - r) / 5).toNat`. -/
lemma n_pos_and_lt_prime {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r)
    (hp_ge : (5 - r : ℤ) ≤ 2 * (p : ℤ)) :
    0 < ((3 * (p : ℤ) - r) / 5).toNat ∧ ((3 * (p : ℤ) - r) / 5).toNat < p := by
  have hn := five_mul_n_eq hr_le hp hp_mod
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Membership of `theorem1Sum r p` in `Rat.pLocalSubring p` for `p ≠ 5`. -/
lemma theorem1Sum_mem_pLocalSubring {r : ℤ} {p : ℕ}
    (hp : p.Prime) (hp5 : p ≠ 5) :
    theorem1Sum r p ∈ Rat.pLocalSubring p := by
  have h5cop := coprime_five_of_prime_ne_five hp hp5
  have hr5 : (r : ℚ) / 5 ∈ Rat.pLocalSubring p := by
    rw [Rat.mem_pLocalSubring_iff]
    exact (Rat.isModIntegral_intCast p r).div_natCast (by decide) h5cop
  rw [theorem1Sum_def, Rat.mem_pLocalSubring_iff]
  refine Rat.isModIntegral_sum (Finset.range p) _ fun k hk ↦ ?_
  have hkp : k < p := Finset.mem_range.mp hk
  have hpoch : (ascPochhammer ℚ k).eval ((r : ℚ) / 5) ∈ Rat.pLocalSubring p := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Subring.prod_mem _ fun j _ ↦
      Subring.add_mem _ hr5 (Rat.mem_pLocalSubring_iff.mpr (Rat.isModIntegral_natCast p j))
  have hfac_cop : k.factorial.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp hkp)).symm
  have hterm1 : Rat.IsModIntegral p (10 * (k : ℚ) + (r : ℚ)) :=
    ((Rat.isModIntegral_natCast p 10).mul (Rat.isModIntegral_natCast p k)).add
      (Rat.isModIntegral_intCast p r)
  have hterm2 : Rat.IsModIntegral p ((ascPochhammer ℚ k).eval ((r : ℚ) / 5) / (k.factorial : ℚ)) :=
    (Rat.mem_pLocalSubring_iff.mp hpoch).div_natCast k.factorial_ne_zero hfac_cop
  exact hterm1.mul (hterm2.pow 5)

/-- For every integer `r` and every prime `p ≠ 5`, the truncated hypergeometric sum
`theorem1Sum r p` is $p^4$-integral (`Rat.IsModIntegral (p ^ 4)`). -/
theorem theorem1Sum_isModIntegral {r : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    Rat.IsModIntegral (p ^ 4) (theorem1Sum r p) := by
  have h := Rat.mem_pLocalSubring_iff.mp (theorem1Sum_mem_pLocalSubring (r := r) hp hp5)
  exact Rat.isModIntegral_iff.mpr (h.pow_right 4)

/-! ### 2. Gaussian Extension Casts and Whipple's `₆F₅` Specialization -/

private lemma ratCast_eq_adjoinRoot_of (q : ℚ) :
    (q : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) =
      AdjoinRoot.of (NumberTheory.gaussPoly.map (Int.castRingHom ℚ)) q := by
  simp

private lemma rat_ne_zero_in_gaussRat {q : ℚ} (hq : q ≠ 0) :
    (q : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) ≠ 0 := by
  exact_mod_cast hq

private lemma gaussRat_add_mul_root_ne_zero {a b : ℚ} (hb : b ≠ 0) :
    (a : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) +
      (b : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) *
        AdjoinRoot.root (NumberTheory.gaussPoly.map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [ratCast_eq_adjoinRoot_of a, ratCast_eq_adjoinRoot_of b]
  exact NumberTheory.gaussRat_of_add_mul_root_ne_zero hb

/-- Image of a scalar element under `NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly`. -/
lemma monicAdjoinToRat_gauss_of_eq_ratCast (p : ℕ) (x : Rat.pLocalSubring p) :
    NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly (AdjoinRoot.of _ x) =
      ((x : ℚ) : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) := by
  rw [NumberTheory.monicAdjoinToRat_of, ratCast_eq_adjoinRoot_of]

/-- Image of `(a : ℚ) / (d : ℚ)` under `NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly`. -/
lemma monicAdjoinToRat_gauss_of_int_div_nat (p d : ℕ) (a : ℤ)
    (hd0 : d ≠ 0) (hd : d.Coprime p) :
    NumberTheory.monicAdjoinToRat p NumberTheory.gaussPoly
        (AdjoinRoot.of _ (⟨(a : ℚ) / (d : ℚ), int_div_nat_mem_pLocalSubring a hd0 hd⟩ :
          Rat.pLocalSubring p)) =
      (a : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) /
        (d : AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))) := by
  rw [monicAdjoinToRat_gauss_of_eq_ratCast]
  push_cast
  rfl

/-- Specialization of Whipple's well-poised `₇F₆(1)` transformation in $\mathbb{Q}(i)$
yielding the `₆F₅` to `₄F₃` identity at truncation index $n = (3 p - r) / 5$. -/
theorem whipple_six_five_specialization {r : ℤ} {p : ℕ}
    (hr_le : r ≤ 1) (hr_odd : Odd r) (hr_coprime : Int.gcd r 5 = 1)
    (hp : p.Prime) (hp_mod : (5 : ℤ) ∣ 2 * (p : ℤ) + r) :
    let K := AdjoinRoot (NumberTheory.gaussPoly.map (Int.castRingHom ℚ))
    let iK : K := AdjoinRoot.root _
    let n : ℕ := ((3 * (p : ℤ) - r) / 5).toNat
    Hypergeometric.terminatingGeneralized n
        ![(r : K) / 5, 1 + (r : K) / 10, ((r : K) + 3 * (p : K)) / 5,
          ((r : K) + 3 * iK * (p : K)) / 5, ((r : K) - 3 * iK * (p : K)) / 5,
          ((r : K) - 3 * (p : K)) / 5]
        ![(r : K) / 10, 1 - 3 * (p : K) / 5, 1 - 3 * iK * (p : K) / 5,
          1 + 3 * iK * (p : K) / 5, 1 + 3 * (p : K) / 5] 1 =
      ((ascPochhammer K n).eval (1 + (r : K) / 5) *
        (ascPochhammer K n).eval (1 - (r : K) / 5)) /
      ((ascPochhammer K n).eval (1 - 3 * iK * (p : K) / 5) *
        (ascPochhammer K n).eval (1 + 3 * iK * (p : K) / 5)) *
      Hypergeometric.terminatingGeneralized n
        ![(5 - (r : K) - 6 * (p : K)) / 10, ((r : K) + 3 * iK * (p : K)) / 5,
          ((r : K) - 3 * iK * (p : K)) / 5, ((r : K) - 3 * (p : K)) / 5]
        ![(2 * (r : K) - 3 * (p : K)) / 5, ((r : K) + 5) / 10, (5 - 3 * (p : K)) / 5] 1 := by
  intro K iK n
  have hn_eq : (n : K) = (3 * (p : K) - (r : K)) / 5 := by
    have hZ := five_mul_n_eq hr_le hp hp_mod
    have hK : (5 : K) * (n : K) = 3 * (p : K) - (r : K) := by exact_mod_cast hZ
    linear_combination hK / 5
  have h5p : ¬ (5 : ℤ) ∣ (p : ℤ) := prime_not_dvd_five_of_dvd hr_coprime hp_mod
  have h5r : ¬ (5 : ℤ) ∣ r := fun h ↦ by
    have h5gcd : 5 ∣ Int.gcd r 5 := Nat.dvd_gcd (Int.natCast_dvd.mp h) (dvd_refl 5)
    rw [hr_coprime] at h5gcd
    omega
  let a : K := (r : K) / 5
  let b : K := ((r : K) + 5) / 10
  let c : K := ((r : K) + 3 * (p : K)) / 5
  let d : K := ((r : K) + 3 * iK * (p : K)) / 5
  let e : K := ((r : K) - 3 * iK * (p : K)) / 5
  have ha2 : (ascPochhammer K n).eval (a / 2) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((r : ℚ) + 10 * (j : ℚ) : K) = 0 := by
        dsimp only [a] at h0
        push_cast
        linear_combination 10 * h0
      have hZ : r + 10 * (j : ℤ) = 0 := by exact_mod_cast hQ
      obtain ⟨t, ht⟩ := hr_odd
      omega
  have hab : (ascPochhammer K n).eval (1 + a - b) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((r : ℚ) + 5 + 10 * (j : ℚ) : K) = 0 := by
        dsimp only [a, b] at h0
        push_cast
        linear_combination 10 * h0
      have hZ : r + 5 + 10 * (j : ℤ) = 0 := by exact_mod_cast hQ
      exact h5r ⟨-(1 + 2 * (j : ℤ)), by omega⟩
  have hac : (ascPochhammer K n).eval (1 + a - c) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : (5 * ((j : ℚ) + 1) - 3 * (p : ℚ) : K) = 0 := by
        dsimp only [a, c] at h0
        push_cast
        linear_combination 5 * h0
      have hZ : 5 * ((j : ℤ) + 1) - 3 * (p : ℤ) = 0 := by exact_mod_cast hQ
      have h53p : (5 : ℤ) ∣ 3 * (p : ℤ) := ⟨(j : ℤ) + 1, by omega⟩
      have h5p' : (5 : ℤ) ∣ (p : ℤ) := by omega
      exact h5p h5p'
  have hp_pos_Q : (3 * (p : ℚ) / 5 : ℚ) ≠ 0 := by
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    positivity
  have had : (ascPochhammer K n).eval (1 + a - d) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 1 + a - d + (j : K) =
          (((1 + (j : ℚ) : ℚ) : K) + ((-(3 * (p : ℚ) / 5) : ℚ) : K) * iK) := by
        dsimp only [a, d]
        push_cast
        ring
      rw [hEq]
      exact gaussRat_add_mul_root_ne_zero (neg_ne_zero.mpr hp_pos_Q)
  have hae : (ascPochhammer K n).eval (1 + a - e) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ ↦ by
      have hEq : 1 + a - e + (j : K) =
          (((1 + (j : ℚ) : ℚ) : K) + ((3 * (p : ℚ) / 5 : ℚ) : K) * iK) := by
        dsimp only [a, e]
        push_cast
        ring
      rw [hEq]
      exact gaussRat_add_mul_root_ne_zero hp_pos_Q
  have han : (ascPochhammer K n).eval (1 + a + n) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : ((1 + 3 * (p : ℚ) / 5 + (j : ℚ) : ℚ) : K) = 0 := by
        dsimp only [a] at h0
        rw [hn_eq] at h0
        push_cast
        linear_combination h0
      have hpos : (0 : ℚ) < 1 + 3 * (p : ℚ) / 5 + (j : ℚ) := by positivity
      exact rat_ne_zero_in_gaussRat hpos.ne' hQ
  have hade : (ascPochhammer K n).eval (a - d - e + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun j _ h0 ↦ by
      have hQ : (5 * ((j : ℚ) + 1) - (r : ℚ) : K) = 0 := by
        dsimp only [a, d, e] at h0
        push_cast
        linear_combination 5 * h0
      have hZ : 5 * ((j : ℤ) + 1) - r = 0 := by exact_mod_cast hQ
      exact h5r ⟨(j : ℤ) + 1, by omega⟩
  have hwhip := Hypergeometric.terminatingGeneralized_whipple_seven_six n a b c d e
    ha2 hab hac had hae han hade
  have h1ab : 1 + a - b = b := by dsimp only [a, b]; ring
  have h_lhs_cancel :
      Hypergeometric.terminatingGeneralized n
          ![a, 1 + a / 2, b, c, d, e, -(n : K)]
          ![a / 2, 1 + a - b, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n] 1 =
        Hypergeometric.terminatingGeneralized n
          ![a, 1 + a / 2, c, d, e, -(n : K)]
          ![a / 2, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n] 1 := by
    rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbk : (ascPochhammer K k).eval b ≠ 0 := by
      rw [← h1ab]
      exact Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hab
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, h1ab]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, one_pow, mul_one]
    have hfac :
        ((ascPochhammer K k).eval a *
          ((ascPochhammer K k).eval (1 + a / 2) *
            ((ascPochhammer K k).eval b *
              ((ascPochhammer K k).eval c *
                ((ascPochhammer K k).eval d *
                  ((ascPochhammer K k).eval e * (ascPochhammer K k).eval (-(n : K)))))))) /
          ((k.factorial : K) *
            ((ascPochhammer K k).eval (a / 2) *
              ((ascPochhammer K k).eval b *
                ((ascPochhammer K k).eval (1 + a - c) *
                  ((ascPochhammer K k).eval (1 + a - d) *
                    ((ascPochhammer K k).eval (1 + a - e) *
                      (ascPochhammer K k).eval (1 + a + (n : K)))))))) =
        ((ascPochhammer K k).eval b *
          ((ascPochhammer K k).eval a *
            ((ascPochhammer K k).eval (1 + a / 2) *
              ((ascPochhammer K k).eval c *
                ((ascPochhammer K k).eval d *
                  ((ascPochhammer K k).eval e * (ascPochhammer K k).eval (-(n : K)))))))) /
          ((ascPochhammer K k).eval b *
            ((k.factorial : K) *
              ((ascPochhammer K k).eval (a / 2) *
                ((ascPochhammer K k).eval (1 + a - c) *
                  ((ascPochhammer K k).eval (1 + a - d) *
                    ((ascPochhammer K k).eval (1 + a - e) *
                      (ascPochhammer K k).eval (1 + a + (n : K)))))))) := by
      ring
    rw [hfac, mul_div_mul_left _ _ hbk]
  rw [h_lhs_cancel] at hwhip
  have hu6 :
      (![a, 1 + a / 2, c, d, e, -(n : K)] : Fin 6 → K) =
        ![(r : K) / 5, 1 + (r : K) / 10, ((r : K) + 3 * (p : K)) / 5,
          ((r : K) + 3 * iK * (p : K)) / 5, ((r : K) - 3 * iK * (p : K)) / 5,
          ((r : K) - 3 * (p : K)) / 5] := by
    funext j
    fin_cases j
    · dsimp only [a]; rfl
    · dsimp only [a]; change 1 + (r : K) / 5 / 2 = 1 + (r : K) / 10; ring
    · dsimp only [c]; rfl
    · dsimp only [d]; rfl
    · dsimp only [e]; rfl
    · change -(n : K) = ((r : K) - 3 * (p : K)) / 5; rw [hn_eq]; ring
  have hl5 :
      (![a / 2, 1 + a - c, 1 + a - d, 1 + a - e, 1 + a + n] : Fin 5 → K) =
        ![(r : K) / 10, 1 - 3 * (p : K) / 5, 1 - 3 * iK * (p : K) / 5,
          1 + 3 * iK * (p : K) / 5, 1 + 3 * (p : K) / 5] := by
    funext j
    fin_cases j
    · change a / 2 = (r : K) / 10; dsimp only [a]; ring
    · change 1 + a - c = 1 - 3 * (p : K) / 5; dsimp only [a, c]; ring
    · change 1 + a - d = 1 - 3 * iK * (p : K) / 5; dsimp only [a, d]; ring
    · change 1 + a - e = 1 + 3 * iK * (p : K) / 5; dsimp only [a, e]; ring
    · change 1 + a + (n : K) = 1 + 3 * (p : K) / 5; dsimp only [a]; rw [hn_eq]; ring
  have hu4 :
      (![1 + a - b - c, d, e, -(n : K)] : Fin 4 → K) =
        ![(5 - (r : K) - 6 * (p : K)) / 10, ((r : K) + 3 * iK * (p : K)) / 5,
          ((r : K) - 3 * iK * (p : K)) / 5, ((r : K) - 3 * (p : K)) / 5] := by
    funext j
    fin_cases j
    · change 1 + a - b - c = (5 - (r : K) - 6 * (p : K)) / 10; dsimp only [a, b, c]; ring
    · dsimp only [d]; rfl
    · dsimp only [e]; rfl
    · change -(n : K) = ((r : K) - 3 * (p : K)) / 5; rw [hn_eq]; ring
  have hl3 :
      (![d + e - a - n, 1 + a - b, 1 + a - c] : Fin 3 → K) =
        ![(2 * (r : K) - 3 * (p : K)) / 5, ((r : K) + 5) / 10, (5 - 3 * (p : K)) / 5] := by
    funext j
    fin_cases j
    · change d + e - a - (n : K) = (2 * (r : K) - 3 * (p : K)) / 5
      dsimp only [a, d, e]; rw [hn_eq]; ring
    · change 1 + a - b = ((r : K) + 5) / 10; dsimp only [a, b]; ring
    · change 1 + a - c = (5 - 3 * (p : K)) / 5; dsimp only [a, c]; ring
  have hp1 : a + 1 = 1 + (r : K) / 5 := by dsimp only [a]; ring
  have hp2 : a - d - e + 1 = 1 - (r : K) / 5 := by dsimp only [a, d, e]; ring
  have hp3 : a - d + 1 = 1 - 3 * iK * (p : K) / 5 := by dsimp only [a, d]; ring
  have hp4 : a - e + 1 = 1 + 3 * iK * (p : K) / 5 := by dsimp only [a, e]; ring
  rw [hu6, hl5, hu4, hl3, hp1, hp2, hp3, hp4] at hwhip
  exact hwhip

end Papers.arxiv_2012_13672
