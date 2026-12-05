module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Acciaro, Diana Savin, Mohammed
   Taous, Abdelkader Zekhnini, "On quaternion algebras over some extensions of quadratic number
   fields", arXiv:2004.01040, https://arxiv.org/abs/2004.01040v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_01040.Preliminaries
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Prime-Pair Discriminant Evaluations for Rational Quaternion Algebras

This module formalizes the rational reduced discriminant computations of Lemma 2.5 and the
prime-pair splitting/ramification evaluations in Section 2 of Vincenzo Acciaro, Diana Savin,
Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some extensions of quadratic
number fields"* (`arXiv:2004.01040v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2004_01040.isSplitQuaternion_rat_two_two`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_two_two`: splitting and discriminant `1` for
  `ℍ[ℚ, 2, 2]`.
* `Papers.arxiv_2004_01040.ratReducedDiscr_prime_two_of_mod_eight_eq_three`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_prime_two_of_mod_eight_eq_five`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_prime_two_of_mod_eight_eq_one_or_seven`:
  reduced discriminant evaluations for `ℍ[ℚ, p, 2]` according to `p (mod 8)`.
* `Papers.arxiv_2004_01040.ratReducedDiscr_prime_self_of_mod_four_eq_one`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_primes_of_mod_four_eq_three`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_primes_of_mod_four_eq_three_of_legendreSym_eq_one`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_primes_of_mod_four_eq_one`,
  `Papers.arxiv_2004_01040.isSmallRamifiedRatQuat_primes_of_mod_four_eq_one`,
  `Papers.arxiv_2004_01040.ratReducedDiscr_primes_eq_one_of_mod_four_eq_one`:
  complete reduced-discriminant evaluation for `ℍ[ℚ, p, q]` across odd primes `p, q`.

## Source correspondence

* Section 2, Lemma 2.5 (, `main.tex`, lines 347–358), items (i)–(iii), and
  accompanying prime-pair cases for `ℍ[ℚ, p, q]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2004_01040

section PrimePairDiscriminants

private lemma hilbertSymbol_intCast_prime_padic {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {m : ℤ} (hm0 : (m : ℚ_[ℓ]) ≠ 0) (hmdvd : ¬ (ℓ : ℤ) ∣ m) :
    ((TauCeti.hilbertSymbol (Units.mk0 (m : ℚ_[ℓ]) hm0)
        (Units.mk0 (ℓ : ℚ_[ℓ]) (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)) : ℤˣ) : ℤ) =
      legendreSym ℓ m := by
  have h := TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym hℓ2 hmdvd
  simpa using h

private lemma ratReducedDiscr_eq_prod_of_dvd_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset ℕ) (hS_prime : ∀ r ∈ S, r.Prime)
    (hiff : ∀ r : ℕ, r.Prime → (r ∣ ratReducedDiscr a b ↔ r ∈ S)) :
    ratReducedDiscr a b = ∏ r ∈ S, r := by
  have hsq : Squarefree (ratReducedDiscr a b) := squarefree_ratReducedDiscr ha hb
  have hpf : (ratReducedDiscr a b).primeFactors = S := by
    ext r
    rw [Nat.mem_primeFactors_of_ne_zero hsq.ne_zero]
    exact ⟨fun ⟨hr, hdvd⟩ ↦ (hiff r hr).mp hdvd,
      fun hr ↦ ⟨hS_prime r hr, (hiff r (hS_prime r hr)).mpr hr⟩⟩
  rw [← hpf, Nat.prod_primeFactors_of_squarefree hsq]

private lemma prime_mem_two_or_left_or_right {r p q : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hq : q.Prime) (hdvd : r ∣ ratReducedDiscr (p : ℚ) (q : ℚ)) :
    r = 2 ∨ r = p ∨ r = q := by
  have hdvdZ := dvd_two_mul_of_prime_dvd_ratReducedDiscr
    (Int.natCast_ne_zero.mpr hp.ne_zero) (Int.natCast_ne_zero.mpr hq.ne_zero) hr
    (by simpa using hdvd)
  have hdvdN : r ∣ 2 * p * q := by exact_mod_cast hdvdZ
  rcases hr.dvd_mul.mp hdvdN with h2p | hq'
  · rcases hr.dvd_mul.mp h2p with h2 | hp'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp hp'))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hq'))

private lemma units_map_rat_natCast_padic (r n : ℕ) [Fact r.Prime] (hn : n ≠ 0) :
    Units.map (algebraMap ℚ ℚ_[r]).toMonoidHom (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)) =
      Units.mk0 (n : ℚ_[r]) (Nat.cast_ne_zero.mpr hn) := by
  ext
  simp

/-- The quaternion algebra `ℍ[ℚ, 2, 2]` splits over `ℚ`. -/
theorem isSplitQuaternion_rat_two_two : IsSplitQuaternion ℚ 2 2 := by
  have hchar : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  rw [isSplitQuaternion_iff_exists_mul_sq_add_mul_sq_eq_one hchar (by norm_num) (by norm_num)]
  exact ⟨1 / 2, 1 / 2, by norm_num⟩

/-- The rational reduced discriminant of `ℍ[ℚ, 2, 2]` equals `1`. -/
@[simp]
theorem ratReducedDiscr_two_two : ratReducedDiscr 2 2 = 1 :=
  (isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one (by norm_num) (by norm_num)).mp
    isSplitQuaternion_rat_two_two

private lemma hilbertSymbol_prime_two_padicTwo {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((TauCeti.hilbertSymbol
        (Units.mk0 (p : ℚ_[2]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        (Units.mk0 (2 : ℚ_[2]) two_ne_zero) : ℤˣ) : ℤ) = ZMod.χ₈ p := by
  have hp_odd : Odd p := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2
  rw [TauCeti.hilbertSymbol_comm]
  exact TauCeti.coe_hilbertSymbol_two_natCast_padicTwo hp_odd

private lemma hilbertSymbol_prime_two_padicSelf {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((TauCeti.hilbertSymbol
        (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        (Units.mk0 (2 : ℚ_[p]) two_ne_zero) : ℤˣ) : ℤ) = ZMod.χ₈ p := by
  have hndvd : ¬ (p : ℤ) ∣ 2 := by
    intro hdvd
    have hdvdN : p ∣ 2 := by exact_mod_cast hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvdN)
  rw [TauCeti.hilbertSymbol_comm]
  have h := hilbertSymbol_intCast_prime_padic (ℓ := p) hp2 (m := 2) (by norm_num) hndvd
  simpa [legendreSym.at_two hp2] using h

private lemma chi8_of_mod_eight {p : ℕ} (h : p % 8 = 3 ∨ p % 8 = 5) :
    ZMod.χ₈ p = -1 := by
  have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
  rw [hcast]
  rcases h with h3 | h5
  · rw [h3]; decide
  · rw [h5]; decide

private lemma chi8_of_mod_eight_eq_one {p : ℕ} (h : p % 8 = 1 ∨ p % 8 = 7) :
    ZMod.χ₈ p = 1 := by
  have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
  rw [hcast]
  rcases h with h1 | h7
  · rw [h1]; decide
  · rw [h7]; decide

private lemma ratReducedDiscr_prime_two_of_chi8_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hchi : ZMod.χ₈ p = -1) : ratReducedDiscr (p : ℚ) 2 = 2 * p := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2_dvd : 2 ∣ ratReducedDiscr (p : ℚ) 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ two_ne_zero,
      units_map_rat_natCast_padic 2 p hp.ne_zero]
    have h2map : Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) =
        Units.mk0 (2 : ℚ_[2]) two_ne_zero := by ext; simp
    rw [h2map]
    exact Units.ext (by rw [hilbertSymbol_prime_two_padicTwo hp2, hchi]; rfl)
  have hp_dvd : p ∣ ratReducedDiscr (p : ℚ) 2 := by
    rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ two_ne_zero,
      units_map_rat_natCast_padic p p hp.ne_zero]
    have h2map : Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) =
        Units.mk0 (2 : ℚ_[p]) two_ne_zero := by ext; simp
    rw [h2map]
    exact Units.ext (by rw [hilbertSymbol_prime_two_padicSelf hp2, hchi]; rfl)
  rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ two_ne_zero {2, p}
    (fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Nat.prime_two
      · rw [Finset.mem_singleton.mp hr']; exact hp)
    (fun r hr ↦ ⟨fun hdvd ↦ by
      rcases prime_mem_two_or_left_or_right hr hp Nat.prime_two (by simpa using hdvd) with
        rfl | rfl | rfl <;> simp,
      fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hr'
        · exact h2_dvd
        · rw [Finset.mem_singleton.mp hr']; exact hp_dvd⟩)]
  exact Finset.prod_pair hp2.symm

/-- If `q = 2` and `p` is a prime with `p ≡ 3 (mod 8)`, then the rational reduced discriminant of
`ℍ[ℚ, p, q]` equals `p * q = 2 * p`. -/
theorem ratReducedDiscr_prime_two_of_mod_eight_eq_three {p q : ℕ} [Fact p.Prime]
    (hq : q = 2) (hp : p % 8 = 3) :
    ratReducedDiscr (p : ℚ) (q : ℚ) = p * q ∧ ratReducedDiscr (p : ℚ) (q : ℚ) = 2 * p := by
  subst hq
  have hp2 : p ≠ 2 := by omega
  have h := ratReducedDiscr_prime_two_of_chi8_eq_neg_one hp2 (chi8_of_mod_eight (Or.inl hp))
  exact ⟨by simpa [mul_comm] using h, by simpa using h⟩

/-- If `p` is a prime with `p ≡ 5 (mod 8)`, then `ratReducedDiscr p 2 = 2 * p`. -/
theorem ratReducedDiscr_prime_two_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 5) : ratReducedDiscr (p : ℚ) 2 = 2 * p :=
  ratReducedDiscr_prime_two_of_chi8_eq_neg_one (by omega) (chi8_of_mod_eight (Or.inr hp))

/-- If `p` is a prime with `p ≡ 1 (mod 8)` or `p ≡ 7 (mod 8)`, then `ratReducedDiscr p 2 = 1` and
`ℍ[ℚ, p, 2]` splits over `ℚ`. -/
theorem ratReducedDiscr_prime_two_of_mod_eight_eq_one_or_seven {p : ℕ} [Fact p.Prime]
    (hp : p % 8 = 1 ∨ p % 8 = 7) :
    ratReducedDiscr (p : ℚ) 2 = 1 ∧ IsSplitQuaternion ℚ (p : ℚ) 2 := by
  have hpr : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by rcases hp with h1 | h7 <;> omega
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  have hchi := chi8_of_mod_eight_eq_one hp
  have h1 : ratReducedDiscr (p : ℚ) 2 = 1 := by
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ two_ne_zero ∅ (by simp) fun r hr ↦ ?_]
    · rfl
    · simp only [Finset.notMem_empty, iff_false]
      intro hdvd
      rcases prime_mem_two_or_left_or_right hr hpr Nat.prime_two (by simpa using hdvd) with
        rfl | rfl | rfl
      · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ two_ne_zero,
          units_map_rat_natCast_padic 2 p hpr.ne_zero] at hdvd
        have h2map : Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) =
            Units.mk0 (2 : ℚ_[2]) two_ne_zero := by ext; simp
        rw [h2map] at hdvd
        have hc := congrArg Units.val hdvd
        rw [hilbertSymbol_prime_two_padicTwo hp2, hchi] at hc
        norm_num at hc
      · rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ two_ne_zero,
          units_map_rat_natCast_padic r r hr.ne_zero] at hdvd
        have h2map : Units.map (algebraMap ℚ ℚ_[r]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) =
            Units.mk0 (2 : ℚ_[r]) two_ne_zero := by ext; simp
        rw [h2map] at hdvd
        have hc := congrArg Units.val hdvd
        rw [hilbertSymbol_prime_two_padicSelf hp2, hchi] at hc
        norm_num at hc
      · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ two_ne_zero,
          units_map_rat_natCast_padic 2 p hpr.ne_zero] at hdvd
        have h2map : Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero) =
            Units.mk0 (2 : ℚ_[2]) two_ne_zero := by ext; simp
        rw [h2map] at hdvd
        have hc := congrArg Units.val hdvd
        rw [hilbertSymbol_prime_two_padicTwo hp2, hchi] at hc
        norm_num at hc
  exact ⟨h1, (isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one hpQ two_ne_zero).mpr h1⟩

/-- If `p` is a prime with `p ≡ 1 (mod 4)`, then `ratReducedDiscr p p = 1` and `ℍ[ℚ, p, p]` splits
over `ℚ`. -/
theorem ratReducedDiscr_prime_self_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ratReducedDiscr (p : ℚ) (p : ℚ) = 1 ∧ IsSplitQuaternion ℚ (p : ℚ) (p : ℚ) := by
  have hpr : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  have h1 : ratReducedDiscr (p : ℚ) (p : ℚ) = 1 := by
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ hpQ ∅ (by simp) fun r hr ↦ ?_]
    · rfl
    · simp only [Finset.notMem_empty, iff_false]
      intro hdvd
      rcases prime_mem_two_or_left_or_right hr hpr hpr hdvd with rfl | rfl | rfl
      · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hpQ,
          units_map_rat_natCast_padic 2 p hpr.ne_zero,
          TauCeti.hilbertSymbol_natCast_natCast_padicTwo hp_odd hp_odd] at hdvd
        obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
        have hdiv : p / 2 = 2 * k := by omega
        have hp_div : (-1 : ℤˣ) ^ (p / 2) = 1 := by
          rw [hdiv, pow_mul]
          norm_num
        rw [pow_mul, hp_div, one_pow] at hdvd
        exact absurd hdvd (by decide)
      all_goals
        rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hpQ,
          units_map_rat_natCast_padic r r hr.ne_zero] at hdvd
        have _ : Invertible (2 : ℚ_[r]) := invertibleOfNonzero two_ne_zero
        rw [TauCeti.hilbertSymbol_self, TauCeti.hilbertSymbol_comm] at hdvd
        have hndvd : ¬ (r : ℤ) ∣ -1 := fun h ↦
          hr.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg r) (dvd_neg.mp h))
        have hc := congrArg Units.val hdvd
        have hneg : (-1 : ℚ_[r]ˣ) = Units.mk0 ((-1 : ℤ) : ℚ_[r]) (by norm_num) := by ext; simp
        rw [hneg, hilbertSymbol_intCast_prime_padic hp2 (by norm_num) hndvd,
          legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp] at hc
        norm_num at hc
  exact ⟨h1, (isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one hpQ hpQ).mpr h1⟩

/-- If `p` and `q` are primes with `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q ≠ 1` (covering both
`p = q`, where `legendreSym p p = 0`, and `p ≠ q`, where `legendreSym p q = -1`), then
`ratReducedDiscr p q = 2 * p`. -/
theorem ratReducedDiscr_primes_of_mod_four_eq_three {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 3) (hq : q % 4 = 3) (hleg : legendreSym p (q : ℤ) ≠ 1) :
    ratReducedDiscr (p : ℚ) (q : ℚ) = 2 * p := by
  have hpr : p.Prime := Fact.out
  have hqr : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqr.ne_zero
  have h2_dvd : 2 ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
      units_map_rat_natCast_padic 2 p hpr.ne_zero,
      units_map_rat_natCast_padic 2 q hqr.ne_zero,
      TauCeti.hilbertSymbol_natCast_natCast_padicTwo hp_odd hq_odd]
    obtain ⟨kp, hkp⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    have hdivp : p / 2 = 2 * kp + 1 := by omega
    obtain ⟨kq, hkq⟩ : ∃ k, q = 4 * k + 3 := ⟨q / 4, by omega⟩
    have hdivq : q / 2 = 2 * kq + 1 := by omega
    have hp_div : (-1 : ℤˣ) ^ (p / 2) = -1 := by
      rw [hdivp, pow_add, pow_mul]
      norm_num
    have hq_div : (-1 : ℤˣ) ^ (q / 2) = -1 := by
      rw [hdivq, pow_add, pow_mul]
      norm_num
    rw [pow_mul, hp_div, hq_div]
  rcases eq_or_ne p q with rfl | hpq
  · have hp_dvd : p ∣ ratReducedDiscr (p : ℚ) (p : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hpQ,
        units_map_rat_natCast_padic p p hpr.ne_zero]
      have _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
      rw [TauCeti.hilbertSymbol_self, TauCeti.hilbertSymbol_comm]
      have hndvd : ¬ (p : ℤ) ∣ -1 := fun h ↦
        hpr.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) (dvd_neg.mp h))
      have hneg : (-1 : ℚ_[p]ˣ) = Units.mk0 ((-1 : ℤ) : ℚ_[p]) (by norm_num) := by ext; simp
      apply Units.ext
      rw [hneg, hilbertSymbol_intCast_prime_padic hp2 (by norm_num) hndvd,
        legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
      rfl
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ hpQ {2, p}
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.prime_two
        · rw [Finset.mem_singleton.mp hr']; exact hpr)
      (fun r hr ↦ ⟨fun hdvd ↦ by
        rcases prime_mem_two_or_left_or_right hr hpr hpr hdvd with rfl | rfl | rfl <;> simp,
        fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hr'
          · exact h2_dvd
          · rw [Finset.mem_singleton.mp hr']; exact hp_dvd⟩)]
    exact Finset.prod_pair hp2.symm
  · have hqp_ndvd : ¬ (p : ℤ) ∣ (q : ℤ) := fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp (Int.ofNat_dvd.mp h))
    have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h ↦
      hpq.symm ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp (Int.ofNat_dvd.mp h))
    have hq_zmod : ((q : ℤ) : ZMod p) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp hqp_ndvd
    have hleg_neg : legendreSym p (q : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff_not_one p hq_zmod).mpr hleg
    have hleg_q : legendreSym q (p : ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_three_mod_four hp hq, hleg_neg, neg_neg]
    have hp_dvd : p ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
        units_map_rat_natCast_padic p p hpr.ne_zero,
        units_map_rat_natCast_padic p q hqr.ne_zero]
      have _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
      rw [TauCeti.hilbertSymbol_comm]
      apply Units.ext
      have h := hilbertSymbol_intCast_prime_padic (ℓ := p) hp2 (m := (q : ℤ))
        (by exact_mod_cast Nat.cast_ne_zero.mpr hqr.ne_zero) hqp_ndvd
      simpa [hleg_neg] using h
    have hq_not_dvd : ¬ q ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
        units_map_rat_natCast_padic q p hpr.ne_zero,
        units_map_rat_natCast_padic q q hqr.ne_zero]
      intro hdvd
      have hc := congrArg Units.val hdvd
      have h := hilbertSymbol_intCast_prime_padic (ℓ := q) hq2 (m := (p : ℤ))
        (by exact_mod_cast Nat.cast_ne_zero.mpr hpr.ne_zero) hpq_ndvd
      have hc' : (1 : ℤ) = -1 := by simpa [hleg_q] using h.symm.trans hc
      norm_num at hc'
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ hqQ {2, p}
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact Nat.prime_two
        · rw [Finset.mem_singleton.mp hr']; exact hpr)
      (fun r hr ↦ ⟨fun hdvd ↦ by
        rcases prime_mem_two_or_left_or_right hr hpr hqr hdvd with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hdvd hq_not_dvd,
        fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hr'
          · exact h2_dvd
          · rw [Finset.mem_singleton.mp hr']; exact hp_dvd⟩)]
    exact Finset.prod_pair hp2.symm

/-- Symmetric companion to `ratReducedDiscr_primes_of_mod_four_eq_three`: if `p, q` are distinct
primes with `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q = 1`, then `ratReducedDiscr p q = 2 * q`. -/
theorem ratReducedDiscr_primes_of_mod_four_eq_three_of_legendreSym_eq_one
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p % 4 = 3) (hq : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) = 1) :
    ratReducedDiscr (p : ℚ) (q : ℚ) = 2 * q := by
  have hleg_q : legendreSym q (p : ℤ) ≠ 1 := by
    rw [legendreSym.quadratic_reciprocity_three_mod_four hp hq, hleg]
    decide
  rw [ratReducedDiscr_comm]
  exact ratReducedDiscr_primes_of_mod_four_eq_three hq hp hleg_q

/-- If `p` and `q` are distinct primes with `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)` and
`legendreSym q p = -1`, then `ratReducedDiscr p q = p * q`, so `ℍ[ℚ, p, q]` is a small-ramified
rational quaternion algebra. -/
theorem ratReducedDiscr_primes_of_mod_four_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hpq : p ≠ q) (hleg : legendreSym q (p : ℤ) = -1) :
    ratReducedDiscr (p : ℚ) (q : ℚ) = p * q := by
  have hpr : p.Prime := Fact.out
  have hqr : q.Prime := Fact.out
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hrc2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
    by_cases hp0 : ((p : ℤ) : ZMod 2) = 0
    · rw [(legendreSym.eq_zero_iff 2 (p : ℤ)).mpr hp0] at hleg
      norm_num at hleg
    · rw [legendreSym, quadraticChar_eq_one_of_char_two hrc2 hp0] at hleg
      norm_num at hleg
  by_cases hp2 : p = 2
  · subst hp2
    have hq4 : q % 4 = 1 := hmod.resolve_left (by decide)
    have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
    have hleg2 : legendreSym q 2 = -1 := by simpa using hleg
    rw [legendreSym.at_two hq2] at hleg2
    rcases hq8 with hq1 | hq5
    · rw [chi8_of_mod_eight_eq_one (Or.inl hq1)] at hleg2
      norm_num at hleg2
    · rw [ratReducedDiscr_comm]
      exact ratReducedDiscr_prime_two_of_mod_eight_eq_five hq5
  · have hp_odd : Odd p := hpr.eq_two_or_odd'.resolve_left hp2
    have hq_odd : Odd q := hqr.eq_two_or_odd'.resolve_left hq2
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqr.ne_zero
    have hqp_ndvd : ¬ (p : ℤ) ∣ (q : ℤ) := fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp (Int.ofNat_dvd.mp h))
    have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h ↦
      hpq.symm ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp (Int.ofNat_dvd.mp h))
    have hleg_p : legendreSym p (q : ℤ) = -1 := by
      rcases hmod with hp4 | hq4
      · rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2, hleg]
      · rw [legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2, hleg]
    have h2_not_dvd : ¬ 2 ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
        units_map_rat_natCast_padic 2 p hpr.ne_zero,
        units_map_rat_natCast_padic 2 q hqr.ne_zero,
        TauCeti.hilbertSymbol_natCast_natCast_padicTwo hp_odd hq_odd]
      have hpow : (-1 : ℤˣ) ^ (p / 2 * (q / 2)) = 1 := by
        rcases hmod with hp4 | hq4
        · obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
          have hdiv : p / 2 = 2 * k := by omega
          rw [hdiv, mul_assoc, pow_mul]
          norm_num
        · obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
          have hdiv : q / 2 = 2 * k := by omega
          rw [hdiv, mul_comm (p / 2), mul_assoc, pow_mul]
          norm_num
      rw [hpow]
      decide
    have hp_dvd : p ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
        units_map_rat_natCast_padic p p hpr.ne_zero,
        units_map_rat_natCast_padic p q hqr.ne_zero]
      have _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
      rw [TauCeti.hilbertSymbol_comm]
      apply Units.ext
      have h := hilbertSymbol_intCast_prime_padic (ℓ := p) hp2 (m := (q : ℤ))
        (by exact_mod_cast Nat.cast_ne_zero.mpr hqr.ne_zero) hqp_ndvd
      simpa [hleg_p] using h
    have hq_dvd : q ∣ ratReducedDiscr (p : ℚ) (q : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
        units_map_rat_natCast_padic q p hpr.ne_zero,
        units_map_rat_natCast_padic q q hqr.ne_zero]
      apply Units.ext
      have h := hilbertSymbol_intCast_prime_padic (ℓ := q) hq2 (m := (p : ℤ))
        (by exact_mod_cast Nat.cast_ne_zero.mpr hpr.ne_zero) hpq_ndvd
      simpa [hleg] using h
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ hqQ {p, q}
      (fun r hr ↦ by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hpr
        · rw [Finset.mem_singleton.mp hr']; exact hqr)
      (fun r hr ↦ ⟨fun hdvd ↦ by
        rcases prime_mem_two_or_left_or_right hr hpr hqr hdvd with rfl | rfl | rfl
        · exact absurd hdvd h2_not_dvd
        · simp
        · simp,
        fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with rfl | hr'
          · exact hp_dvd
          · rw [Finset.mem_singleton.mp hr']; exact hq_dvd⟩)]
    exact Finset.prod_pair hpq

/-- Under the hypotheses of `ratReducedDiscr_primes_of_mod_four_eq_one`, `ℍ[ℚ, p, q]` is a
small-ramified rational quaternion algebra. -/
theorem isSmallRamifiedRatQuat_primes_of_mod_four_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hpq : p ≠ q) (hleg : legendreSym q (p : ℤ) = -1) :
    IsSmallRamifiedRatQuat (p : ℚ) (q : ℚ) :=
  ⟨p, q, Fact.out, Fact.out, hpq, ratReducedDiscr_primes_of_mod_four_eq_one hmod hpq hleg⟩

/-- If `p` and `q` are distinct odd primes with `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)` and
`legendreSym q p = 1`, then `ratReducedDiscr p q = 1` and `ℍ[ℚ, p, q]` splits over `ℚ`. -/
theorem ratReducedDiscr_primes_eq_one_of_mod_four_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hmod : p % 4 = 1 ∨ q % 4 = 1)
    (hleg : legendreSym q (p : ℤ) = 1) :
    ratReducedDiscr (p : ℚ) (q : ℚ) = 1 ∧ IsSplitQuaternion ℚ (p : ℚ) (q : ℚ) := by
  have hpr : p.Prime := Fact.out
  have hqr : q.Prime := Fact.out
  have hp_odd : Odd p := hpr.eq_two_or_odd'.resolve_left hp2
  have hq_odd : Odd q := hqr.eq_two_or_odd'.resolve_left hq2
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqr.ne_zero
  have hqp_ndvd : ¬ (p : ℤ) ∣ (q : ℤ) := fun h ↦
    hpq ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp (Int.ofNat_dvd.mp h))
  have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h ↦
    hpq.symm ((Nat.prime_dvd_prime_iff_eq hqr hpr).mp (Int.ofNat_dvd.mp h))
  have hleg_p : legendreSym p (q : ℤ) = 1 := by
    rcases hmod with hp4 | hq4
    · rw [← legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2, hleg]
    · rw [legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2, hleg]
  have h1 : ratReducedDiscr (p : ℚ) (q : ℚ) = 1 := by
    rw [ratReducedDiscr_eq_prod_of_dvd_iff hpQ hqQ ∅ (by simp) fun r hr ↦ ?_]
    · rfl
    · simp only [Finset.notMem_empty, iff_false]
      intro hdvd
      rcases prime_mem_two_or_left_or_right hr hpr hqr hdvd with rfl | rfl | rfl
      · let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
          units_map_rat_natCast_padic 2 p hpr.ne_zero,
          units_map_rat_natCast_padic 2 q hqr.ne_zero,
          TauCeti.hilbertSymbol_natCast_natCast_padicTwo hp_odd hq_odd] at hdvd
        have hpow : (-1 : ℤˣ) ^ (p / 2 * (q / 2)) = 1 := by
          rcases hmod with hp4 | hq4
          · obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
            have hdiv : p / 2 = 2 * k := by omega
            rw [hdiv, mul_assoc, pow_mul]
            norm_num
          · obtain ⟨k, hk⟩ : ∃ k, q = 4 * k + 1 := ⟨q / 4, by omega⟩
            have hdiv : q / 2 = 2 * k := by omega
            rw [hdiv, mul_comm (p / 2), mul_assoc, pow_mul]
            norm_num
        rw [hpow] at hdvd
        exact absurd hdvd (by decide)
      · rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
          units_map_rat_natCast_padic r r hr.ne_zero,
          units_map_rat_natCast_padic r q hqr.ne_zero] at hdvd
        have _ : Invertible (2 : ℚ_[r]) := invertibleOfNonzero two_ne_zero
        rw [TauCeti.hilbertSymbol_comm] at hdvd
        have hc := congrArg Units.val hdvd
        have h := hilbertSymbol_intCast_prime_padic (ℓ := r) hp2 (m := (q : ℤ))
          (by exact_mod_cast Nat.cast_ne_zero.mpr hqr.ne_zero) hqp_ndvd
        have hc' : (1 : ℤ) = -1 := by simpa [hleg_p] using h.symm.trans hc
        norm_num at hc'
      · rw [prime_dvd_ratReducedDiscr_iff_hilbertSymbol hpQ hqQ,
          units_map_rat_natCast_padic r p hpr.ne_zero,
          units_map_rat_natCast_padic r r hr.ne_zero] at hdvd
        have hc := congrArg Units.val hdvd
        have h := hilbertSymbol_intCast_prime_padic (ℓ := r) hq2 (m := (p : ℤ))
          (by exact_mod_cast Nat.cast_ne_zero.mpr hpr.ne_zero) hpq_ndvd
        have hc' : (1 : ℤ) = -1 := by simpa [hleg] using h.symm.trans hc
        norm_num at hc'
  exact ⟨h1, (isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one hpQ hqQ).mpr h1⟩

end PrimePairDiscriminants

end Papers.arxiv_2004_01040
