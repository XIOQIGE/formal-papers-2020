module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Mahmoud Chems-Eddin, "The rank of
   the 2-class group of some fields with large degree", arXiv:2001.00865 (v1),
   https://arxiv.org/abs/2001.00865, DOI: https://doi.org/10.1142/S1005386722000141. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00865.Defs

import PaperLib.NumberTheory.ClassFieldTheory.QuadraticAmbiguousIdeals
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Prime Decomposition, Ramification Locus, and Local Norms for `arXiv:2001.00865v1`

Formalizes the two-power `ZMod` multiplicative order computations, Proposition 1, Remark 2,
Proposition 2, Lemma 4 (ramified primes of `L_{n,d}/K_n`), `ramifiedPlaceCount` formulas, and
Remark 1 (local-global unit norm criterion via Hilbert symbols) in Chems-Eddin
(`arXiv:2001.00865v1`).

- Main declarations: `prop1_primesOver_eq_four_iff`, `remark2_primesOver_K3_K4_of_mod16_nine`,
  `remark2_primesOver_K3_K4_of_mod16_seven`, `prop2_primesOver_eq_two_iff`,
  `lemma4_isRamified_LField_iff`, `ramifiedPlaceCount_LField_eq_sum`,
  `remark1_mem_normUnitsSubgroup_iff`.
- Source correspondence (`main.tex`): Remark 1 (`main.tex:205-207`), Lemma 4 (`main.tex:244-247`),
  Proposition 1 (`main.tex:249-251`), Remark 2 (`main.tex:292-297`), Proposition 2
  (`main.tex:303-305`).
- Formalization notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial TauCeti
open scoped NumberField Papers.arxiv_2001_00865

/-! ### 1. Two-Power `ZMod` Multiplicative Order Lemmas -/

/-- Lifting the exponent for `a ≡ 1 (mod 2 ^ k)` (`k ≥ 2`): `a ^ (2 ^ r) ≡ 1 (mod 2 ^ (k + r))`.
-/
theorem twoPow_pow_twoPow_mod_eq_one {a k : ℕ} (hk : 2 ≤ k) (ha : a % 2 ^ k = 1) (r : ℕ) :
    a ^ 2 ^ r % 2 ^ (k + r) = 1 := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    set m := 2 ^ (k + r)
    set q := a ^ 2 ^ r / m
    have hdiv : a ^ 2 ^ r = m * q + 1 := by
      rw [← ih]; exact (Nat.div_add_mod (a ^ 2 ^ r) m).symm
    obtain ⟨t, ht⟩ := pow_dvd_pow 2 (by omega : 1 ≤ k + r)
    rw [pow_one] at ht
    have h2m : 2 ^ (k + (r + 1)) = 2 * m := by
      rw [show k + (r + 1) = k + r + 1 by omega, pow_succ']
    have hlt : 1 < 2 * m := h2m ▸ Nat.one_lt_pow (by omega) (by decide)
    have hsq : a ^ 2 ^ (r + 1) = (2 * m) * (q + t * q ^ 2) + 1 := by
      rw [pow_succ, pow_mul, hdiv]
      calc (m * q + 1) ^ 2 = m * (m * q ^ 2 + 2 * q) + 1 := by ring
        _ = m * ((2 * t) * q ^ 2 + 2 * q) + 1 := by rw [← ht]
        _ = (2 * m) * (q + t * q ^ 2) + 1 := by ring
    rw [h2m, hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Exact lifting the exponent for `a ≡ 1 + 2 ^ k (mod 2 ^ (k + 1))` (`k ≥ 2`):
`a ^ (2 ^ r) ≡ 1 + 2 ^ (k + r) (mod 2 ^ (k + r + 1))`. -/
theorem twoPow_pow_twoPow_mod_eq_one_add {a k : ℕ} (hk : 2 ≤ k)
    (ha : a % 2 ^ (k + 1) = 1 + 2 ^ k) (r : ℕ) :
    a ^ 2 ^ r % 2 ^ (k + r + 1) = 1 + 2 ^ (k + r) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    set m := 2 ^ (k + r)
    have h2m : 2 ^ (k + r + 1) = 2 * m := pow_succ' 2 (k + r)
    have h4m : 2 ^ (k + (r + 1) + 1) = 4 * m := by
      rw [show k + (r + 1) + 1 = (k + r) + 2 by omega, pow_add]; ring
    have h2kr : 2 ^ (k + (r + 1)) = 2 * m := by
      rw [show k + (r + 1) = k + r + 1 by omega, pow_succ']
    set q := a ^ 2 ^ r / 2 ^ (k + r + 1)
    have hdiv : a ^ 2 ^ r = (2 * m) * q + (1 + m) := by
      rw [← h2m, ← ih]; exact (Nat.div_add_mod (a ^ 2 ^ r) (2 ^ (k + r + 1))).symm
    obtain ⟨t, ht⟩ := pow_dvd_pow 2 (by omega : 2 ≤ k + r)
    rw [show (2 ^ 2 : ℕ) = 4 by decide] at ht
    have hlt : 1 + 2 * m < 4 * m := by
      have hm1 : 1 < m := Nat.one_lt_pow (by omega) (by decide)
      omega
    have hsq : a ^ 2 ^ (r + 1) = (4 * m) * (t * (2 * q + 1) ^ 2 + q) + (1 + 2 * m) := by
      rw [pow_succ, pow_mul, hdiv]
      calc ((2 * m) * q + (1 + m)) ^ 2
          = m ^ 2 * (2 * q + 1) ^ 2 + 2 * m * (2 * q + 1) + 1 := by ring
        _ = m * (4 * t) * (2 * q + 1) ^ 2 + 2 * m * (2 * q + 1) + 1 := by rw [← ht]; ring
        _ = (4 * m) * (t * (2 * q + 1) ^ 2 + q) + (1 + 2 * m) := by ring
    rw [h4m, h2kr, hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma one_add_two_pow_mul_pow_two_pow_eq_one {k r : ℕ} (hk : 2 ≤ k)
    (x : ZMod (2 ^ (r + k))) :
    (1 + (2 : ZMod (2 ^ (r + k))) ^ k * x) ^ 2 ^ r = 1 := by
  set v := x.val
  have ha : (1 + 2 ^ k * v) % 2 ^ k = 1 := by
    have hlt : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have _ : NeZero (2 ^ (r + k)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hmod : (1 + 2 ^ k * v) ^ 2 ^ r % 2 ^ (r + k) = 1 := by
    rw [add_comm r k]; exact twoPow_pow_twoPow_mod_eq_one hk ha r
  calc (1 + (2 : ZMod (2 ^ (r + k))) ^ k * x) ^ 2 ^ r
      = (((1 + 2 ^ k * v) ^ 2 ^ r : ℕ) : ZMod (2 ^ (r + k))) := by push_cast; simp [v]
    _ = (((1 + 2 ^ k * v) ^ 2 ^ r % 2 ^ (r + k) : ℕ) : ZMod (2 ^ (r + k))) :=
        (ZMod.natCast_mod _ _).symm
    _ = 1 := by rw [hmod]; simp

private lemma pow_twoPow_eq_one_of_sq_mod {a k r : ℕ} (hk : 2 ≤ k)
    (ha : a ^ 2 % 2 ^ (k + 1) = 1) :
    (a : ZMod (2 ^ (r + (k + 1)))) ^ 2 ^ (r + 1) = 1 := by
  rw [pow_succ' 2 r, pow_mul]
  have hdiv : a ^ 2 = 1 + 2 ^ (k + 1) * (a ^ 2 / 2 ^ (k + 1)) := by
    have := Nat.div_add_mod (a ^ 2) (2 ^ (k + 1)); omega
  have hcast : (a : ZMod (2 ^ (r + (k + 1)))) ^ 2 =
      1 + (2 : ZMod (2 ^ (r + (k + 1)))) ^ (k + 1) *
        ((a ^ 2 / 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (r + (k + 1)))) := by
    conv_lhs => rw [← Nat.cast_pow, hdiv]
    push_cast; ring
  rw [hcast]
  exact one_add_two_pow_mul_pow_two_pow_eq_one (by omega) _

private lemma orderOf_zmod_twoPow_eq_of_sq {G : Type*} [Monoid G] {x : G} {r : ℕ}
    (hord_sq : orderOf (x ^ 2) = 2 ^ r) (hne1 : r = 0 → x ≠ 1) :
    orderOf x = 2 ^ (r + 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : x ^ 2 ^ (r + 1) = 1 := by
    rw [pow_succ' 2 r, pow_mul, ← hord_sq, pow_orderOf_eq_one]
  refine orderOf_eq_prime_pow (fun h1 ↦ ?_) hfin
  rcases r with _ | r'
  · exact hne1 rfl (by simpa using h1)
  · rw [pow_succ' 2 r', pow_mul] at h1
    have hle := Nat.le_of_dvd (Nat.two_pow_pos _) (orderOf_dvd_iff_pow_eq_one.mpr h1)
    rw [hord_sq] at hle
    exact (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : r' < r' + 1)).not_ge hle

/-- If `a % 16 = 9` and `3 ≤ n`, then `(a : ZMod (2 ^ n))` has order `2 ^ (n - 3)`. -/
theorem orderOf_zmod_twoPow_eq_of_mod16_nine {a n : ℕ} (hn : 3 ≤ n) (ha : a % 16 = 9) :
    orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - 3) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have hdiv : (a : ℤ) = 1 + ((2 : ℕ) : ℤ) ^ 3 * ((2 * (a / 16) + 1 : ℕ) : ℤ) := by
    have := Nat.div_add_mod a 16; omega
  have hcast : (a : ZMod (2 ^ (r + 3))) =
      1 + ((2 : ℕ) : ZMod (2 ^ (r + 3))) ^ 3 * ((2 * (a / 16) + 1 : ℕ) : ℤ) := by
    rw [← Int.cast_natCast a, hdiv]; push_cast; norm_num
  have hodd : ¬ (2 : ℤ) ∣ ((2 * (a / 16) + 1 : ℕ) : ℤ) := by omega
  rw [hcast, Nat.add_sub_cancel]
  exact ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by decide) _ hodd r

/-- If `a % 8 = 3 ∨ a % 8 = 5` and `3 ≤ n`, then `(a : ZMod (2 ^ n))` has order `2 ^ (n - 2)`. -/
theorem orderOf_zmod_twoPow_eq_of_mod8_three_five {a n : ℕ} (hn : 3 ≤ n)
    (ha : a % 8 = 3 ∨ a % 8 = 5) :
    orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - 2) := by
  have ha2 : a ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    have h16 : a % 16 = 3 ∨ a % 16 = 5 ∨ a % 16 = 11 ∨ a % 16 = 13 := by omega
    rcases h16 with h | h | h | h <;> rw [h]
  have hord_sq : orderOf ((a : ZMod (2 ^ n)) ^ 2) = 2 ^ (n - 3) := by
    rw [← Nat.cast_pow]; exact orderOf_zmod_twoPow_eq_of_mod16_nine hn ha2
  rw [orderOf_zmod_twoPow_eq_of_sq hord_sq fun hr h1 ↦ ?_, show n - 3 + 1 = n - 2 by omega]
  have hn3 : n = 3 := by omega
  subst hn3
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a 1 8).mp (by simpa using h1)
  omega

/-- If `a % 16 = 7` and `4 ≤ n`, then `(a : ZMod (2 ^ n))` has order `2 ^ (n - 3)`. -/
theorem orderOf_zmod_twoPow_eq_of_mod16_seven {a n : ℕ} (hn : 4 ≤ n) (ha : a % 16 = 7) :
    orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - 3) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
  have hdiv := Nat.div_add_mod a 16
  set q := a / 16
  have ha2 : a ^ 2 = 1 + 2 ^ 4 * (16 * q ^ 2 + 14 * q + 3) := by
    calc a ^ 2 = (16 * q + 7) ^ 2 := by rw [← ha, hdiv]
      _ = 1 + 2 ^ 4 * (16 * q ^ 2 + 14 * q + 3) := by ring
  have hcast : ((a : ZMod (2 ^ (r + 4))) ^ 2) =
      1 + (2 : ℕ) ^ 4 * ((16 * q ^ 2 + 14 * q + 3 : ℕ) : ℤ) := by
    rw [← Nat.cast_pow, ha2]; push_cast; norm_num
  have hodd : ¬ (2 : ℤ) ∣ ((16 * q ^ 2 + 14 * q + 3 : ℕ) : ℤ) := by omega
  have hord_sq : orderOf ((a : ZMod (2 ^ (r + 4))) ^ 2) = 2 ^ r := by
    rw [hcast]
    exact ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 4 (by decide) _ hodd r
  rw [orderOf_zmod_twoPow_eq_of_sq hord_sq fun hr h1 ↦ ?_, show r + 4 - 3 = r + 1 by omega]
  subst hr
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a 1 16).mp (by simpa using h1)
  omega

/-- Converse helper for `n ≥ 5`: if `a` is odd and `orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - 3)`,
then `a % 16 = 7 ∨ a % 16 = 9`. -/
theorem mod16_eq_seven_or_nine_of_orderOf_zmod_twoPow {a n : ℕ} (hn : 5 ≤ n) (ha : Odd a)
    (hord : orderOf (a : ZMod (2 ^ n)) = 2 ^ (n - 3)) :
    a % 16 = 7 ∨ a % 16 = 9 := by
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hcases : (a % 16 = 1 ∨ a % 16 = 15) ∨ (a % 16 = 7 ∨ a % 16 = 9) ∨
      (a % 8 = 3 ∨ a % 8 = 5) := by omega
  rcases hcases with h1_15 | h79 | h35
  · exfalso
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 5 := ⟨n - 5, by omega⟩
    have hsq32 : a ^ 2 % 2 ^ (4 + 1) = 1 := by
      rw [show (2 ^ (4 + 1) : ℕ) = 32 by decide, Nat.pow_mod]
      have h32 : a % 32 = 1 ∨ a % 32 = 15 ∨ a % 32 = 17 ∨ a % 32 = 31 := by omega
      rcases h32 with h | h | h | h <;> rw [h]
    have hpow := pow_twoPow_eq_one_of_sq_mod (r := r) (by decide) hsq32
    have hle := Nat.le_of_dvd (Nat.two_pow_pos _) (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    rw [hord, show r + (4 + 1) - 3 = r + 2 by omega] at hle
    exact (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : r + 1 < r + 2)).not_ge hle
  · exact h79
  · exfalso
    rw [orderOf_zmod_twoPow_eq_of_mod8_three_five (by omega) h35] at hord
    exact (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : n - 3 < n - 2)).ne hord.symm

/-- Converse helper for `m ≥ 4`: if `a` is odd and `orderOf (a : ZMod (2 ^ m)) = 2 ^ (m - 2)`,
then `a % 8 = 3 ∨ a % 8 = 5`. -/
theorem mod8_eq_three_or_five_of_orderOf_zmod_twoPow {a m : ℕ} (hm : 4 ≤ m) (ha : Odd a)
    (hord : orderOf (a : ZMod (2 ^ m)) = 2 ^ (m - 2)) :
    a % 8 = 3 ∨ a % 8 = 5 := by
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
  have hcases : (a % 8 = 1 ∨ a % 8 = 7) ∨ (a % 8 = 3 ∨ a % 8 = 5) := by omega
  rcases hcases with h17 | h35
  · exfalso
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 4 := ⟨m - 4, by omega⟩
    have hsq16 : a ^ 2 % 2 ^ (3 + 1) = 1 := by
      rw [show (2 ^ (3 + 1) : ℕ) = 16 by decide, Nat.pow_mod]
      have h16 : a % 16 = 1 ∨ a % 16 = 7 ∨ a % 16 = 9 ∨ a % 16 = 15 := by omega
      rcases h16 with h | h | h | h <;> rw [h]
    have hpow := pow_twoPow_eq_one_of_sq_mod (r := r) (by decide) hsq16
    have hle := Nat.le_of_dvd (Nat.two_pow_pos _) (orderOf_dvd_iff_pow_eq_one.mpr hpow)
    rw [hord, show r + (3 + 1) - 2 = r + 2 by omega] at hle
    exact (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : r + 1 < r + 2)).not_ge hle
  · exact h35

/-! ### 2. Cyclotomic Prime-Counting, Proposition 1, Remark 2, and Proposition 2 -/

/-- For an odd prime `p` and `1 ≤ n`, the number of primes of `KField n` above `p` times the
multiplicative order of `p` modulo `2 ^ n` equals `[KField n : ℚ] = 2 ^ (n - 1)`. -/
theorem ncard_primesOver_KField_mul_orderOf {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard *
      orderOf (p : ZMod (2 ^ n)) = 2 ^ (n - 1) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsGalois ℚ (KField n) := IsCyclotomicExtension.isGalois {2 ^ n} ℚ (KField n)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ1, hQ2⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KField n))))
  have _ : Q.IsPrime := hQ1
  have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ2
  have hp_ndvd : ¬ p ∣ 2 ^ n := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hram : Q.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField n) Q hp_ndvd
  have _ : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := Ideal.ramificationIdx_eq_one_iff.mp hram
  have hmul := Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt (p := p) Q
  rwa [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (KField n) Q hp_ndvd,
    finrank_twoPowCyclotomic n hn] at hmul

private lemma ncard_primesOver_KField_two {n : ℕ} (hn : 1 ≤ n) :
    (Ideal.primesOver (Ideal.span {((2 : ℕ) : ℤ)}) (𝓞 (KField n))).ncard = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclotomicExtension {2 ^ (n - 1 + 1)} ℚ (KField n) := by
    rw [Nat.sub_add_cancel hn]; exact inferInstance
  exact IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 2 (n - 1) (KField n)

private lemma two_pow_sub_one_eq_four_mul {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega

private lemma ncard_primesOver_eq_four_of_order {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hord : orderOf (p : ZMod (2 ^ n)) = 2 ^ (n - 3)) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard = 4 := by
  have hmul := ncard_primesOver_KField_mul_orderOf (n := n) (by omega) hp hp2
  rw [hord, two_pow_sub_one_eq_four_mul hn] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul

/-- If `p` is a prime with `p % 16 = 9` and `3 ≤ n`, then `p` splits into `4` primes in `K_n`. -/
theorem ncard_primesOver_KField_eq_four_of_mod16_nine {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp16 : p % 16 = 9) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard = 4 :=
  ncard_primesOver_eq_four_of_order hn hp (by omega) (orderOf_zmod_twoPow_eq_of_mod16_nine hn hp16)

/-- If `p` is a prime with `p % 16 = 7 ∨ p % 16 = 9` and `4 ≤ n`, then `p` splits into `4` primes
in `K_n`. -/
theorem ncard_primesOver_KField_eq_four_of_mod16 {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hp16 : p % 16 = 7 ∨ p % 16 = 9) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard = 4 := by
  rcases hp16 with h7 | h9
  · exact ncard_primesOver_eq_four_of_order (by omega) hp (by omega)
      (orderOf_zmod_twoPow_eq_of_mod16_seven hn h7)
  · exact ncard_primesOver_KField_eq_four_of_mod16_nine (by omega) hp h9

/-- **Proposition 1 (`main.tex:249-284`)**: for `n ≥ 5` and a rational prime `p`, `p` decomposes
into `4` prime ideals in `K_n` if and only if `p ≡ 7` or `9 (mod 16)`. -/
theorem prop1_primesOver_eq_four_iff {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard = 4 ↔
      p % 16 = 7 ∨ p % 16 = 9 := by
  refine ⟨fun hg ↦ ?_, ncard_primesOver_KField_eq_four_of_mod16 (by omega) hp⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [ncard_primesOver_KField_two (by omega)] at hg; omega
  · have hmul := ncard_primesOver_KField_mul_orderOf (n := n) (by omega) hp hp2
    rw [hg, two_pow_sub_one_eq_four_mul (by omega)] at hmul
    have hord := Nat.eq_of_mul_eq_mul_left (by decide) hmul
    exact mod16_eq_seven_or_nine_of_orderOf_zmod_twoPow hn (hp.odd_of_ne_two hp2) hord

/-- **Remark 2 (`main.tex:292-297`)**: prime decomposition in `K_3` and `K_4` for primes
congruent to `9 (mod 16)`. -/
theorem remark2_primesOver_K3_K4_of_mod16_nine {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 9) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard = 4 ∧
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 4))).ncard = 4 :=
  ⟨ncard_primesOver_KField_eq_four_of_mod16_nine le_rfl hp hp16,
    ncard_primesOver_KField_eq_four_of_mod16_nine (by decide) hp hp16⟩

/-- **Remark 2 (`main.tex:292-297`)**: prime decomposition in `K_3` and `K_4` for primes
congruent to `7 (mod 16)`. -/
theorem remark2_primesOver_K3_K4_of_mod16_seven {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 3))).ncard = 2 ∧
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 4))).ncard = 4 := by
  refine ⟨?_, ncard_primesOver_KField_eq_four_of_mod16 le_rfl hp (Or.inl hp16)⟩
  have hmul := ncard_primesOver_KField_mul_orderOf (n := 3) (by decide) hp (by omega)
  have hp8 : (p : ZMod (2 ^ 3)) = 7 := by
    have hdiv : p = 8 * (p / 8) + 7 := by have := Nat.div_add_mod p 8; omega
    have h8 : ((8 : ℕ) : ZMod (2 ^ 3)) = 0 := by decide
    rw [hdiv, Nat.cast_add, Nat.cast_mul, h8, zero_mul, zero_add]; norm_num
  have hord : orderOf (p : ZMod (2 ^ 3)) = 2 := by
    rw [hp8]; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [hord] at hmul; omega

/-- If `p` is a prime with `p % 8 = 3 ∨ p % 8 = 5` and `3 ≤ m`, then `p` splits into `2` primes
in `K_m`. -/
theorem ncard_primesOver_KField_eq_two_of_mod8 {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField m))).ncard = 2 := by
  have hmul := ncard_primesOver_KField_mul_orderOf (n := m) (by omega) hp (by omega)
  rw [orderOf_zmod_twoPow_eq_of_mod8_three_five hm hp8,
    show 2 ^ (m - 1) = 2 * 2 ^ (m - 2) by rw [← pow_succ']; congr 1; omega] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul

/-- **Proposition 2 (`main.tex:303-305`)**: for `m ≥ 4` and a rational prime `p`, `p` decomposes
into `2` prime ideals in `K_m` if and only if `p ≡ 3` or `5 (mod 8)`. -/
theorem prop2_primesOver_eq_two_iff {m p : ℕ} (hm : 4 ≤ m) (hp : p.Prime) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField m))).ncard = 2 ↔
      p % 8 = 3 ∨ p % 8 = 5 := by
  refine ⟨fun hg ↦ ?_, ncard_primesOver_KField_eq_two_of_mod8 (by omega) hp⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [ncard_primesOver_KField_two (by omega)] at hg; omega
  · have hmul := ncard_primesOver_KField_mul_orderOf (n := m) (by omega) hp hp2
    rw [hg, show 2 ^ (m - 1) = 2 * 2 ^ (m - 2) by
      rw [← pow_succ']; congr 1; omega] at hmul
    have hord := Nat.eq_of_mul_eq_mul_left (by decide) hmul
    exact mod8_eq_three_or_five_of_orderOf_zmod_twoPow hm (hp.odd_of_ne_two hp2) hord

/-! ### 3. Ramified Primes of `L_{n,d} / K_n` (Lemma 4) and `ramifiedPlaceCount` -/

private lemma exists_prime_liesOver_heightOneSpectrum {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hne : v.asIdeal.under ℤ ≠ ⊥ := by
    intro hbot
    have hnorm0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have hmem : ((v.asIdeal.absNorm : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
      simpa [Ideal.mem_comap] using Ideal.absNorm_mem v.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem
    exact hnorm0 (Int.natCast_eq_zero.mp hmem)
  let g : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)
  have hspan : v.asIdeal.under ℤ = Ideal.span {(g.natAbs : ℤ)} := by
    rw [← Ideal.span_singleton_generator (v.asIdeal.under ℤ)]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
  have hprime_span : (Ideal.span {(g.natAbs : ℤ)}).IsPrime := by rw [← hspan]; infer_instance
  have hne0 : (g.natAbs : ℤ) ≠ 0 := fun h0 ↦
    hne (by rw [hspan, h0, Ideal.span_singleton_zero])
  exact ⟨g.natAbs, Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hne0).mp hprime_span),
    ⟨hspan.symm⟩⟩

private lemma two_le_ramificationIdx_of_sq_eq_intCast {M : Type*} [Field M] [NumberField M]
    {d : ℤ} (hd_sf : Squarefree d) {p : ℕ} (hp : p.Prime) (hp_dvd : (p : ℤ) ∣ d)
    {θO : 𝓞 M} (hθO : θO ^ 2 = (d : 𝓞 M))
    (Q : Ideal (𝓞 M)) [hQ_prime : Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ Q.ramificationIdx ℤ := by
  have hp_span_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_span_ne_bot Q
  obtain ⟨q, hq⟩ := hp_dvd
  have hq_ndvd : ¬ (p : ℤ) ∣ q := by
    rintro ⟨r, rfl⟩
    rcases Int.isUnit_iff.mp (hd_sf (p : ℤ) ⟨r, by rw [hq]; ring⟩) with h1 | h1 <;>
      exact hp.ne_one (by omega)
  have hq_notMem : (q : 𝓞 M) ∉ Q := fun hmem ↦ by
    have hmem_Z : q ∈ Q.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← Q.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hmem_Z
    exact hq_ndvd hmem_Z
  have hp_mem : (p : 𝓞 M) ∈ Q := by
    have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [Q.over_def (Ideal.span {(p : ℤ)})] at hmem; simpa [Ideal.mem_comap] using hmem
  have hθ_mem : θO ∈ Q := hQ_prime.mem_of_pow_mem 2 (by
    rw [hθO, hq, Int.cast_mul, Int.cast_natCast]; exact Q.mul_mem_right _ hp_mem)
  have hsup : Q ⊔ Ideal.span {(q : 𝓞 M)} = ⊤ := by
    by_contra hne
    have heq := (hQ_prime.isMaximal hQ_ne_bot).eq_of_le hne le_sup_left
    exact hq_notMem (heq ▸ (le_sup_right : Ideal.span {(q : 𝓞 M)} ≤ _) (Ideal.subset_span rfl))
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Submodule.mem_sup.mp (hsup ▸ (Submodule.mem_top : (1 : 𝓞 M) ∈ ⊤))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have h_id : (p : 𝓞 M) = (p : 𝓞 M) * y ^ 2 + (2 * y * r + (q : 𝓞 M) * r ^ 2) * θO ^ 2 := by
    rw [hθO, hq, Int.cast_mul, Int.cast_natCast]
    linear_combination -(p : 𝓞 M) * (y + (q : 𝓞 M) * r + 1) * hyz
  have hp_in_Q2 : (p : 𝓞 M) ∈ Q ^ 2 := by
    rw [h_id]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hy 2))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hθ_mem 2))
  have hp_map_ne_bot : Ideal.map (algebraMap ℤ (𝓞 M)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast, Ne,
      Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_le : Ideal.map (algebraMap ℤ (𝓞 M)) (Ideal.span {(p : ℤ)}) ≤ Q ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast,
      Ideal.span_singleton_le_iff_mem]; exact hp_in_Q2
  have hdvd_nf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero 2 hQ_ne_bot) hp_map_ne_bot).mp (Ideal.dvd_iff_le.mpr hp_le)
  have hcount := Multiset.le_iff_count.mp hdvd_nf Q
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span {(p : ℤ)}) Q hp_map_ne_bot, UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hQ_ne_bot hQ_prime).irreducible,
    Multiset.count_nsmul, normalize_eq, Multiset.count_singleton_self] at hcount
  omega

private lemma isUnramifiedAt_over_two_of_LField {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd_odd : Odd d) (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (v : HeightOneSpectrum (𝓞 (KField n))) (h2 : (2 : 𝓞 (KField n)) ∈ v.asIdeal)
    (Q : Ideal (𝓞 (LField n d))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 (KField n)) Q := by
  by_contra hQ_nram
  have hv_over2 : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
    have hle : Ideal.span {(2 : ℤ)} ≤ v.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, eq_intCast]; simpa using h2
    exact ⟨(Int.ideal_span_isMaximal_of_prime 2).eq_of_le Ideal.IsPrime.ne_top' hle⟩
  have _ : Q.LiesOver (Ideal.span {(2 : ℤ)}) := Ideal.LiesOver.trans Q v.asIdeal _
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclotomicExtension {2 ^ (n - 1 + 1)} ℚ (KField n) := by
    rw [Nat.sub_add_cancel (by omega)]; exact inferInstance
  have hv_ram : v.asIdeal.ramificationIdx ℤ = 2 ^ (n - 1) := by
    simpa using IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow 2 (n - 1) (KField n)
      v.asIdeal
  have hQ_ram_ge2 : 2 ≤ Q.ramificationIdx (𝓞 (KField n)) := by
    have hpos := Ideal.ramificationIdx_pos (𝓞 (KField n)) Q
    have hne1 := mt Ideal.ramificationIdx_eq_one_iff.mp hQ_nram
    omega
  have hQ_ram_ge : 2 ^ n ≤ Q.ramificationIdx ℤ := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal Q, hv_ram]
    calc 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      _ ≤ 2 ^ (n - 1) * Q.ramificationIdx (𝓞 (KField n)) := Nat.mul_le_mul_left _ hQ_ram_ge2
  let d' : ℤ := if d % 4 = 1 then d else -d
  have hd'_mod : d' % 4 = 1 := by
    dsimp [d']
    split_ifs with h
    · exact h
    · obtain ⟨k, rfl⟩ := hd_odd; omega
  have hd'_sf : Squarefree d' := by
    dsimp [d']
    split_ifs
    · exact hd_sf
    · exact hd_sf.neg
  have hd'_gt : 1 < d'.natAbs := by dsimp [d']; split_ifs <;> simpa using hd_gt
  have hd'_nsq : ¬ IsSquare ((d' : ℤ) : ℚ) := by
    rintro ⟨q, hq⟩
    obtain ⟨b, hb⟩ := Rat.isSquare_intCast_iff.mp ⟨q, hq⟩
    rcases Int.isUnit_iff.mp (hd'_sf b ⟨1, by rw [hb, mul_one]⟩) with rfl | rfl <;>
      exact absurd (by rw [hb]; decide : d'.natAbs = 1) hd'_gt.ne'
  obtain ⟨θ, hθ2⟩ := exists_sq_eq_intCast_LField n d
  obtain ⟨θ', hθ'2⟩ : ∃ θ' : LField n d, θ' ^ 2 = algebraMap ℤ (LField n d) d' := by
    dsimp [d']; split_ifs with h
    · exact ⟨θ, by rw [hθ2, IsScalarTower.algebraMap_apply ℤ (KField n) (LField n d), eq_intCast]⟩
    · let iL : LField n d := algebraMap (KField n) (LField n d) (twoPowZeta n ^ (2 ^ (n - 2)))
      have hiL2 : iL ^ 2 = -1 := by
        have hi2 : (twoPowZeta n ^ (2 ^ (n - 2))) ^ 2 = -1 := by
          rw [← pow_mul, show 2 ^ (n - 2) * 2 = 2 ^ (n - 1) by
            rw [← pow_succ]; congr 1; omega, twoPowZeta_pow_half n (by omega)]
        rw [show iL ^ 2 = algebraMap (KField n) (LField n d) ((twoPowZeta n ^ (2 ^ (n - 2))) ^ 2)
          by rw [map_pow], hi2, map_neg, map_one]
      refine ⟨iL * θ, ?_⟩
      calc (iL * θ) ^ 2 = iL ^ 2 * θ ^ 2 := mul_pow iL θ 2
        _ = -(algebraMap (KField n) (LField n d) ((d : ℤ) : KField n)) := by
            rw [hiL2, hθ2, neg_one_mul]
        _ = algebraMap ℤ (LField n d) (-d) := by
            rw [IsScalarTower.algebraMap_apply ℤ (KField n) (LField n d)]
            simp only [eq_intCast, map_neg]
  let F := IntermediateField.adjoin ℚ ({θ'} : Set (LField n d))
  have hθ'_int : IsIntegral ℚ θ' := IsIntegral.of_pow (n := 2) (by decide) (by
    rw [hθ'2, IsScalarTower.algebraMap_apply ℤ ℚ (LField n d)]; exact isIntegral_algebraMap)
  have _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hθ'_int
  have _ : NumberField F := NumberField.of_intermediateField F
  have h2_nmem_ram : (2 : ℕ) ∉ _root_.NumberField.ramifiedPrimes F := by
    rw [TauCeti.Multiquadratic.mem_ramifiedPrimes_adjoin_iff_dvd_fundamentalDiscriminant
      hd'_sf hθ'2 Nat.prime_two,
      TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd'_mod]
    omega
  have h2_unram : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(2 : ℤ)}) :=
    not_not.mp (not_and.mp ((NumberField.mem_ramifiedPrimes_iff (K := F) (p := 2)).not.mp
      h2_nmem_ram) Nat.prime_two)
  let PF : Ideal (𝓞 F) := Q.under (𝓞 F)
  have _ : PF.IsPrime := Ideal.IsPrime.under (𝓞 F) Q
  have hPF_over : PF.LiesOver (Ideal.span {(2 : ℤ)}) :=
    ⟨(Q.over_def (Ideal.span {(2 : ℤ)})).trans (Ideal.under_under (A := ℤ) (B := 𝓞 F) Q).symm⟩
  have hPF_ram : PF.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one h2_unram hPF_over
  have _ : Q.LiesOver PF := ⟨rfl⟩
  have hQ_le_finrank : Q.ramificationIdx ℤ ≤ Module.finrank F (LField n d) := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) PF Q, hPF_ram, one_mul]
    exact Ideal.ramificationIdx_le_finrank_of_numberField (K := F) (F := LField n d) Q
  have hF_ge2 : 2 ≤ Module.finrank ℚ F := by
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have hne1 : Module.finrank ℚ F ≠ 1 := by
      intro h1
      have hmem : θ' ∈ (⊥ : IntermediateField ℚ (LField n d)) :=
        IntermediateField.finrank_eq_one_iff.mp h1 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ'
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
      exact hd'_nsq ⟨q, (algebraMap ℚ (LField n d)).injective (by
        rw [map_mul, hq, ← sq, hθ'2, IsScalarTower.algebraMap_apply ℤ ℚ (LField n d), eq_intCast])⟩
    omega
  have hmul_rank : Module.finrank ℚ F * Module.finrank F (LField n d) = 2 ^ n := by
    rw [Module.finrank_mul_finrank ℚ F (LField n d),
      ← Module.finrank_mul_finrank ℚ (KField n) (LField n d),
      finrank_twoPowCyclotomic n (by omega),
      finrank_LField_eq_two n hd_odd hd_sf hd_gt, mul_comm, ← pow_succ']
    congr 1; omega
  have hpos_F : 0 < Module.finrank F (LField n d) := Module.finrank_pos
  have h2_le : 2 * Module.finrank F (LField n d) ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ hF_ge2).trans_eq hmul_rank
  omega

private lemma exists_sq_notMem_range_LField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) :
    ∃ θ : LField n d,
      θ ^ 2 = algebraMap (KField n) (LField n d) ((d : ℤ) : KField n) ∧
        θ ∉ Set.range (algebraMap (KField n) (LField n d)) := by
  obtain ⟨θ, hθ2⟩ := exists_sq_eq_intCast_LField n d
  refine ⟨θ, hθ2, fun ⟨c, hc⟩ ↦ not_isSquare_intCast_KField n hd_odd hd_sf hd_gt
    ⟨c, (algebraMap (KField n) (LField n d)).injective (by rw [map_mul, hc, ← sq, hθ2])⟩⟩

/-- **Lemma 4 (`main.tex:244-247`)**: for `n ≥ 2` and odd square-free `d` with `1 < |d|`, a
prime ideal `v` of `𝓞 (K_n)` ramifies in `L_{n,d} / K_n` if and only if `d ∈ v.asIdeal`. -/
theorem lemma4_isRamified_LField_iff {n : ℕ} (hn : 2 ≤ n) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) (v : HeightOneSpectrum (𝓞 (KField n))) :
    v ∈ NumberField.Chebotarev.ramifiedPrimes (KField n) (LField n d) ↔
      (d : 𝓞 (KField n)) ∈ v.asIdeal := by
  have _ : IsGalois (KField n) (LField n d) := isGalois_LField n hd_odd hd_sf hd_gt
  have _ : Algebra.IsQuadraticExtension (KField n) (LField n d) :=
    ⟨finrank_LField_eq_two n hd_odd hd_sf hd_gt⟩
  obtain ⟨θ, hθ2, hθ_nmem⟩ := exists_sq_notMem_range_LField n hd_odd hd_sf hd_gt
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    calc θ ^ 2 - algebraMap ℤ (LField n d) d
        = algebraMap (KField n) (LField n d) ((d : ℤ) : KField n) -
            algebraMap ℤ (LField n d) d := by rw [hθ2]
      _ = 0 := by
          rw [IsScalarTower.algebraMap_apply ℤ (KField n) (LField n d), eq_intCast, sub_self]
  let θO : 𝓞 (LField n d) := ⟨θ, hθ_int⟩
  have hθO_sq : θO ^ 2 = (d : 𝓞 (LField n d)) := RingOfIntegers.coe_injective (by
    calc algebraMap (𝓞 (LField n d)) (LField n d) (θO ^ 2) = θ ^ 2 := map_pow _ θO 2
      _ = (d : LField n d) := by rw [hθ2, map_intCast]
      _ = algebraMap (𝓞 (LField n d)) (LField n d) (d : 𝓞 (LField n d)) := (map_intCast _ d).symm)
  constructor
  · intro hv
    by_contra hd_nmem
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff] at hv
    apply hv
    intro Q hQ_prime hQ_over
    by_cases h2 : (2 : 𝓞 (KField n)) ∈ v.asIdeal
    · exact isUnramifiedAt_over_two_of_LField hn hd_odd hd_sf hd_gt v h2 Q
    · by_contra hQ_nram
      have hbot : Q.inertia (LField n d ≃ₐ[KField n] LField n d) ≠ ⊥ :=
        fun hbot ↦ hQ_nram ((Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).mpr hbot)
      obtain ⟨⟨σ, hσ_mem⟩, hσ_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
      have hσ1 : σ ≠ 1 := fun h ↦ hσ_ne (Subtype.ext h)
      have htr : Algebra.trace (KField n) (LField n d) θ = 0 :=
        Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ_nmem hθ2
      have hadd := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add (K := KField n)
        (L := LField n d) hσ1 θ
      rw [htr, map_zero] at hadd
      have hστ : σ θ = -θ := eq_neg_of_add_eq_zero_right hadd.symm
      have hσθO : σ • θO = -θO := RingOfIntegers.coe_injective (by
        rw [algebraMap.smul', map_neg]; exact hστ)
      have hmem_Q : σ • θO - θO ∈ Q := Ideal.mem_inertia.mp hσ_mem θO
      rw [hσθO] at hmem_Q
      have h2θ_mem : 2 * θO ∈ Q := by
        have hneg : -(2 * θO) ∈ Q := by convert hmem_Q using 1; ring
        simpa using Q.neg_mem hneg
      have h4d_mem_Q : ((4 * d : ℤ) : 𝓞 (LField n d)) ∈ Q := by
        have hsq : (2 * θO) * (2 * θO) ∈ Q := Q.mul_mem_left _ h2θ_mem
        have h4d_eq : ((4 * d : ℤ) : 𝓞 (LField n d)) = (2 * θO) * (2 * θO) := by
          calc ((4 * d : ℤ) : 𝓞 (LField n d)) = 4 * (d : 𝓞 (LField n d)) := by push_cast; ring
            _ = 4 * θO ^ 2 := by rw [hθO_sq]
            _ = (2 * θO) * (2 * θO) := by ring
        rwa [h4d_eq]
      have h4d_mem_v : ((4 * d : ℤ) : 𝓞 (KField n)) ∈ v.asIdeal := by
        rw [Q.over_def v.asIdeal, Ideal.mem_comap]
        convert h4d_mem_Q using 1; exact map_intCast _ (4 * d)
      have hmul_mem : (2 : 𝓞 (KField n)) * ((2 : 𝓞 (KField n)) * (d : 𝓞 (KField n))) ∈
          v.asIdeal := by convert h4d_mem_v using 1; push_cast; ring
      rcases v.isPrime.mem_or_mem hmul_mem with h2v | h2dv
      · exact h2 h2v
      · rcases v.isPrime.mem_or_mem h2dv with h2v | hdv
        · exact h2 h2v
        · exact hd_nmem hdv
  · intro hd_mem
    obtain ⟨p, hp, hp_over⟩ := exists_prime_liesOver_heightOneSpectrum v
    have _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hp_over
    have hp_dvd : (p : ℤ) ∣ d := by
      have hd_Z : d ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hd_mem
      rwa [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hd_Z
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, rfl⟩ := hd_odd; omega
    have _ : Fact p.Prime := ⟨hp⟩
    have hp_ndvd : ¬ p ∣ 2 ^ n := fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hv_ram : v.asIdeal.ramificationIdx ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField n) v.asIdeal hp_ndvd
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff]
    intro hv_unram
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨Q, hQ_prime, hQ_over⟩ :=
      (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (LField n d))))
    have _ : Q.IsPrime := hQ_prime
    have _ : Q.LiesOver v.asIdeal := hQ_over
    have _ : Algebra.IsUnramifiedAt (𝓞 (KField n)) Q := hv_unram Q
    have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q v.asIdeal _
    have hQ_abs : Q.ramificationIdx ℤ = 1 := by
      rw [Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal Q, hv_ram,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, mul_one]
    have hge2 := two_le_ramificationIdx_of_sq_eq_intCast hd_sf hp hp_dvd hθO_sq Q
    omega

/-- **Ramification index form of Lemma 4**: `v` ramifies in `L_{n,d}/K_n` if and only if there
exists a prime `Q` of `𝓞 (L_{n,d})` lying over `v` with `Q.ramificationIdx (𝓞 (K_n)) = 2`. -/
theorem lemma4_ramifiedPrimes_iff_exists_ramificationIdx_eq_two {n : ℕ} {d : ℤ}
    (hd_odd : Odd d) (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (v : HeightOneSpectrum (𝓞 (KField n))) :
    v ∈ NumberField.Chebotarev.ramifiedPrimes (KField n) (LField n d) ↔
      ∃ (Q : Ideal (𝓞 (LField n d))) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal),
        Q.ramificationIdx (𝓞 (KField n)) = 2 := by
  rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff]
  push Not
  constructor
  · rintro ⟨Q, hQ_prime, hQ_over, hQ_nram⟩
    have hpos : 0 < Q.ramificationIdx (𝓞 (KField n)) :=
      Ideal.ramificationIdx_pos (𝓞 (KField n)) Q
    have hne1 : Q.ramificationIdx (𝓞 (KField n)) ≠ 1 :=
      mt Ideal.ramificationIdx_eq_one_iff.mp hQ_nram
    have hle2 : Q.ramificationIdx (𝓞 (KField n)) ≤ 2 := by
      simpa [finrank_LField_eq_two n hd_odd hd_sf hd_gt] using
        Ideal.ramificationIdx_le_finrank_of_numberField (K := KField n) (F := LField n d) Q
    exact ⟨Q, hQ_prime, hQ_over, by omega⟩
  · rintro ⟨Q, hQ_prime, hQ_over, hram⟩
    exact ⟨Q, hQ_prime, hQ_over, fun hU ↦ by
      rw [Ideal.ramificationIdx_eq_one_iff.mpr hU] at hram; omega⟩

/-- **Ramified place count of `L_{n,d} / K_n`**: for `n ≥ 2` and odd square-free `d` with
`1 < |d|`, the number of places of `K_n` ramified in `L_{n,d}` is
`∑ p ∈ d.natAbs.primeFactors, (primesOver (span {p}) (𝓞 K_n)).ncard`. -/
theorem ramifiedPlaceCount_LField_eq_sum {n : ℕ} (hn : 2 ≤ n) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) :
    NumberField.ramifiedPlaceCount (KField n) (LField n d) =
      ∑ p ∈ d.natAbs.primeFactors,
        (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
  classical
  have hinf : (Finset.univ.filter fun w : InfinitePlace (KField n) ↦
      ¬ w.IsUnramifiedIn (LField n d)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun w _ ↦ not_not.mpr fun v hv ↦
      InfinitePlace.isUnramified_iff.mpr (Or.inr (hv ▸ isComplex_infinitePlace_KField hn w))
  rw [NumberField.ramifiedPlaceCount_def, hinf, Finset.card_empty, add_zero]
  let T := d.natAbs.primeFactors
  have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  rw [← TauCeti.NumberField.card_biUnion_primesOverFinset (K := KField n) hT]
  refine Finset.card_bij (fun v _ ↦ v.asIdeal) ?_ (fun _ _ _ _ h ↦
    HeightOneSpectrum.asIdeal_injective h) ?_
  · intro v hv
    have hd_mem := (lemma4_isRamified_LField_iff hn hd_odd hd_sf hd_gt v).mp hv
    obtain ⟨p, hp, hp_over⟩ := exists_prime_liesOver_heightOneSpectrum v
    have _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hp_over
    have hp_dvd_int : (p : ℤ) ∣ d := by
      have hd_Z : d ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hd_mem
      rwa [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hd_Z
    have hp_mem : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hp_dvd_int, by omega⟩
    exact (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mpr
      ⟨p, hp_mem, v.isPrime, hp_over⟩
  · intro P hP
    obtain ⟨p, hp_mem, hP_prime, hP_over⟩ :=
      (TauCeti.NumberField.mem_biUnion_primesOverFinset_iff hT).mp hP
    have hp_span_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (hT p hp_mem).ne_zero)
    let v : HeightOneSpectrum (𝓞 (KField n)) :=
      ⟨P, hP_prime, Ideal.ne_bot_of_liesOver_of_ne_bot hp_span_ne_bot P⟩
    refine ⟨v, ?_, rfl⟩
    rw [lemma4_isRamified_LField_iff hn hd_odd hd_sf hd_gt v]
    have hp_mem_P : (p : 𝓞 (KField n)) ∈ P := by
      have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
      rw [P.over_def (Ideal.span {(p : ℤ)})] at hmem; simpa [Ideal.mem_comap] using hmem
    obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp hp_mem).2.1
    change (d : 𝓞 (KField n)) ∈ P
    rw [hq, Int.cast_mul, Int.cast_natCast]; exact P.mul_mem_right _ hp_mem_P

/-! ### 4. Local-Global Norm Criterion via Hilbert Symbols (Remark 1) -/

private lemma isFiniteLocalNorm_LField_iff_hilbertSym_eq_one (n : ℕ) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) (v : HeightOneSpectrum (𝓞 (KField n)))
    (a : (KField n)ˣ) :
    TauCeti.GlobalNumberFields.IsFiniteLocalNorm (KField n) (LField n d) v a ↔
      hilbertSym v a
        (intUnitKField n (Int.natAbs_ne_zero.mp (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hd_gt)))) =
        1 := by
  have _ : Algebra.IsQuadraticExtension (KField n) (LField n d) :=
    ⟨finrank_LField_eq_two n hd_odd hd_sf hd_gt⟩
  obtain ⟨θ, hθ2, hθ_nmem⟩ := exists_sq_notMem_range_LField n hd_odd hd_sf hd_gt
  have hua : Units.map (algebraMap (KField n) (v.adicCompletion (KField n))).toMonoidHom a =
      v.unitAtFinitePlace a := Units.ext (v.unitAtFinitePlace_apply a).symm
  rw [TauCeti.GlobalNumberFields.isFiniteLocalNorm_def, hua,
    TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq
      (v.adicCompletion (KField n)) hθ_nmem hθ2,
    hilbertSym_comm, hilbertSym_def, TauCeti.hilbertSymbol_eq_one_iff]
  simp only [IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace_apply, coe_intUnitKField]

/-- At any finite place `v` of `K_n` not dividing `d`, every integral unit `u` satisfies
`hilbertSym v (unitToKField u) (intUnitKField n _) = 1`. -/
theorem hilbertSym_unitToKField_intUnitKField_eq_one_of_notMem {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd_odd : Odd d) (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (u : (𝓞 (KField n))ˣ) (v : HeightOneSpectrum (𝓞 (KField n)))
    (hv : (d : 𝓞 (KField n)) ∉ v.asIdeal) :
    hilbertSym v (unitToKField u)
      (intUnitKField n (Int.natAbs_ne_zero.mp (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hd_gt)))) =
      1 := by
  rw [← isFiniteLocalNorm_LField_iff_hilbertSym_eq_one n hd_odd hd_sf hd_gt v (unitToKField u),
    TauCeti.GlobalNumberFields.isFiniteLocalNorm_def,
    show Units.map (algebraMap (KField n) (v.adicCompletion (KField n))).toMonoidHom
      (unitToKField u) = v.unitAtFinitePlace (unitToKField u) from
      Units.ext (v.unitAtFinitePlace_apply _).symm,
    TauCeti.mem_range_normUnits_adicCompletion_iff]
  have hv_nmem : v ∉ NumberField.Chebotarev.ramifiedPrimes (KField n) (LField n d) :=
    mt (lemma4_isRamified_LField_iff hn hd_odd hd_sf hd_gt v).mp hv
  rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at hv_nmem
  obtain ⟨w, hw⟩ := NumberField.exists_heightOne_over (K := LField n d) v
  have hw_over : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  have ha_val :
      Valued.v (v.unitAtFinitePlace (unitToKField u) : v.adicCompletion (KField n)) = 1 := by
    rw [v.valued_unitAtFinitePlace, coe_unitToKField,
      IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun hmem ↦ v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hmem u.isUnit)
  obtain ⟨f, hf, _⟩ := TauCeti.exists_unit_preimages_of_isUnramifiedAt (K := KField n)
    (L := LField n d) v (v.unitAtFinitePlace (unitToKField u)) ha_val ⟨⟨w, hw_over⟩, hv_nmem _⟩
  exact ⟨f, hf⟩

/-- **Remark 1 (`main.tex:205-207`, ramified-primes form)**: a unit `u` of `𝓞 (K_n)` is a norm
from `L_{n,d}` if and only if `(u, d / v) = 1` for every prime `v` of `K_n` ramified in `L_{n,d}`.
-/
theorem remark1_mem_normUnitsSubgroup_iff_ramifiedPrimes {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd_odd : Odd d) (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) (u : (𝓞 (KField n))ˣ) :
    u ∈ NumberField.normUnitsSubgroup (KField n) (LField n d) ↔
      ∀ v ∈ NumberField.Chebotarev.ramifiedPrimes (KField n) (LField n d),
        hilbertSym v (unitToKField u)
          (intUnitKField n
            (Int.natAbs_ne_zero.mp (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hd_gt)))) = 1 := by
  have _ : IsGalois (KField n) (LField n d) := isGalois_LField n hd_odd hd_sf hd_gt
  have _ : IsCyclic Gal(LField n d / KField n) := isCyclic_LField n hd_odd hd_sf hd_gt
  have hmem : u ∈ NumberField.normUnitsSubgroup (KField n) (LField n d) ↔
      unitToKField u ∈ TauCeti.normGroup (KField n) (LField n d) := by
    rw [NumberField.mem_normUnitsSubgroup_iff, TauCeti.mem_normGroup_iff]; simp [coe_unitToKField]
  rw [hmem, TauCeti.ClassFieldTheory.isGlobalNorm_iff_isLocalNormEverywhere,
    TauCeti.GlobalNumberFields.isLocalNormEverywhere_def]
  constructor
  · rintro ⟨hfin, -⟩ v _
    exact (isFiniteLocalNorm_LField_iff_hilbertSym_eq_one n hd_odd hd_sf hd_gt v
      (unitToKField u)).mp (hfin v)
  · intro hv
    refine ⟨fun v ↦ ?_, fun w ↦
      TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isComplex
        (isComplex_infinitePlace_KField hn w) _⟩
    rw [isFiniteLocalNorm_LField_iff_hilbertSym_eq_one n hd_odd hd_sf hd_gt v (unitToKField u)]
    by_cases hram : v ∈ NumberField.Chebotarev.ramifiedPrimes (KField n) (LField n d)
    · exact hv v hram
    · have hndvd : (d : 𝓞 (KField n)) ∉ v.asIdeal :=
        mt (lemma4_isRamified_LField_iff hn hd_odd hd_sf hd_gt v).mpr hram
      exact hilbertSym_unitToKField_intUnitKField_eq_one_of_notMem hn hd_odd hd_sf hd_gt u v hndvd

/-- **Remark 1 (`main.tex:205-207`)**: a unit `u` of `𝓞 (K_n)` is a norm from `L_{n,d}` if and
only if `(u, d / v) = 1` for every finite prime `v` of `K_n` dividing `d`. -/
theorem remark1_mem_normUnitsSubgroup_iff {n : ℕ} (hn : 2 ≤ n) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) (u : (𝓞 (KField n))ˣ) :
    u ∈ NumberField.normUnitsSubgroup (KField n) (LField n d) ↔
      ∀ v : HeightOneSpectrum (𝓞 (KField n)), (d : 𝓞 (KField n)) ∈ v.asIdeal →
        hilbertSym v (unitToKField u)
          (intUnitKField n
            (Int.natAbs_ne_zero.mp (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hd_gt)))) = 1 := by
  rw [remark1_mem_normUnitsSubgroup_iff_ramifiedPrimes hn hd_odd hd_sf hd_gt u]
  simp only [lemma4_isRamified_LField_iff hn hd_odd hd_sf hd_gt]

end Papers.arxiv_2001_00865

end
