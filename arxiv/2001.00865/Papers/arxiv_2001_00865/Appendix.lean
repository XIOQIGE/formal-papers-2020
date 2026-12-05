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

public import Papers.arxiv_2001_00865.Symbols

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Papers.arxiv_2001_00865.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Appendix: Hilbert Symbols for $p \equiv 7 \pmod{16}$ and Stabilization (`arXiv:2001.00865v1`)

Formalizes the Appendix of Chems-Eddin, *"The rank of the 2-class group of some fields with large
degree"* (`arXiv:2001.00865v1`):

- Main declarations: `lemma7_hilbertSym_mod16_seven_repaired`, `lemma7_k9_counterexample`,
  `thm_appendix`.
- Source correspondence (`main.tex`): Lemma 7 (`main.tex:485-516`), Theorem 3 (Appendix Theorem,
  `main.tex:552-556`).
- Formalization notes: `main.tex:501` states $(\xi_{k,n}, p / \mathfrak{p}_{K_n}) = 1$ for
  $k \equiv 9 \pmod{16}$, whereas the true value is $-1$ (`lemma7_k9_counterexample` at
  $n = 5, p = 7, k = 9$). `lemma7_hilbertSym_mod16_seven_repaired` proves the sharp values
  together with $\varepsilon_1 = \varepsilon_2 = \varepsilon_3 = -1$,
  $(\xi_{7,4}, p / \mathfrak{p}_{K_4}) = -1$, and
  $(\xi_{3,4}, p / \mathfrak{p}_{K_4})(\xi_{5,4}, p / \mathfrak{p}_{K_4}) = -1$; `thm_appendix`
  remains valid. See `Papers/arxiv-2001.00865/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial TauCeti
open scoped NumberField Papers.arxiv_2001_00865

/-! ### 1. Residue-Field and Arithmetic Helpers -/

private lemma charP_quotient_of_liesOver {K : Type*} [Field K] {p : ℕ} (P : Ideal (𝓞 K))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : CharP (𝓞 K ⧸ P) p := ⟨fun k ↦ by
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  have hmem : (k : 𝓞 K) ∈ P ↔ (k : ℤ) ∈ P.under ℤ := by simp [Ideal.mem_comap]
  rw [hmem, ← P.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton]
  exact Int.natCast_dvd_natCast⟩

private lemma quot_two_ne_zero_of_charP {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : p ≠ 2) : (2 : R) ≠ 0 := fun h ↦ hp2 <|
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((CharP.cast_eq_zero_iff R p 2).mp (by simpa))

private lemma quot_one_ne_neg_one_of_charP {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : p ≠ 2) : (1 : R) ≠ -1 := fun h ↦ quot_two_ne_zero_of_charP hp hp2
  (by rw [show (2 : R) = 1 + 1 by norm_num]; nth_rw 2 [h]; exact add_neg_cancel 1)

private lemma units_int_eq_of_cast_eq {R : Type*} [Ring R] (hne : (1 : R) ≠ -1)
    {u v : ℤˣ} (h : ((u : ℤ) : R) = ((v : ℤ) : R)) : u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | rfl | exact absurd (by simpa using h) hne | exact absurd (by simpa using h.symm) hne

private lemma units_neg_eq_of_mul_eq_neg_one {a b : ℤˣ} (h : a * b = -1) : -a = b ∧ -b = a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> revert h <;> decide

private lemma sq_sub_one_div_two_eq {p : ℕ} (hp_odd : Odd p) :
    (p ^ 2 - 1) / 2 = (p + 1) * ((p - 1) / 2) := by
  obtain ⟨t, rfl⟩ := hp_odd
  rw [show (2 * t + 1) ^ 2 = 2 * ((2 * t + 2) * t) + 1 by ring, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide), show 2 * t + 1 + 1 = 2 * t + 2 by ring,
    show 2 * t + 1 - 1 = 2 * t by omega, Nat.mul_div_cancel_left _ (by decide)]

private lemma absNorm_KField_four_of_mod16_seven {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7)
    (v : HeightOneSpectrum (𝓞 (KField 4))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm v.asIdeal = p ^ 2 := by
  have _ : Fact p.Prime := ⟨hp⟩; have _ : v.asIdeal.IsMaximal := v.isMaximal
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp_ndvd : ¬ p ∣ 2 ^ 4 := fun h ↦
    (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp_card : (Ideal.span {(p : ℤ)}).cardQuot = p := by
    rw [Submodule.cardQuot_apply]
    simpa [← v.asIdeal.over_def (Ideal.span {(p : ℤ)})] using
      Ideal.natCard_quotient_under_of_liesOver (n := p) v.asIdeal
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, ← Ideal.cardQuot_pow_inertiaDeg (R := ℤ)
      (S := 𝓞 (KField 4)) (Ideal.span {(p : ℤ)}) v.asIdeal, hp_card,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (KField 4) v.asIdeal hp_ndvd,
    orderOf_zmod_twoPow_eq_of_mod16_seven le_rfl hp16, pow_two]; ring

private lemma two_pow_half_sub_one_eq_one_of_mod8_seven {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] (hp : p.Prime) (hp8 : p % 8 = 7) : (2 : R) ^ ((p - 1) / 2) = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩; have hp2 : p ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
  have hr0 : r ≠ 0 := fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by rw [h0, mul_zero] at hr; exact hr)))
  have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hr, ← sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hr0
  simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.castHom (dvd_refl p) R) hpow

/-! ### 2. Level-4 Hilbert Symbols for `p ≡ 7 (mod 16)` and Repaired Lemma 7 -/

private lemma level4_zeta_pow_props {p : ℕ} (hp16 : p % 16 = 7)
    (v : HeightOneSpectrum (𝓞 (KField 4))) :
    let _ := Ideal.Quotient.field v.asIdeal
    let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
    w ^ 8 = -1 ∧ w ^ 16 = 1 ∧ w ≠ 0 ∧ w ^ p = -w⁻¹ ∧ (w ^ 2) ^ p = (w ^ 2)⁻¹ ∧
      (w ^ 4)⁻¹ = -w ^ 4 ∧ (w ^ 4) ^ p = -w ^ 4 := by
  let _ := Ideal.Quotient.field v.asIdeal
  let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
  have hw8 : w ^ 8 = -1 := by
    simpa [w, map_pow] using
      congrArg (Ideal.Quotient.mk v.asIdeal) (twoPowZetaInt_pow_half 4 (by decide))
  have hw16 : w ^ 16 = 1 := by rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, hw8, neg_one_sq]
  have hw_ne : w ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [← hw16, h0, zero_pow (by decide)] : (1 : 𝓞 (KField 4) ⧸ v.asIdeal) = 0)
  have hwp : w ^ p = -w⁻¹ := by
    rw [show p = 16 * (p / 16) + 7 by omega, pow_add, pow_mul, hw16, one_pow, one_mul]
    exact mul_left_cancel₀ hw_ne (by rw [← pow_succ', hw8, mul_neg, mul_inv_cancel₀ hw_ne])
  have hw4_inv : (w ^ 4)⁻¹ = -w ^ 4 :=
    inv_eq_of_mul_eq_one_right <| by rw [mul_neg, ← pow_add, show 4 + 4 = 8 by decide, hw8, neg_neg]
  exact ⟨hw8, hw16, hw_ne, hwp, by rw [← pow_mul, mul_comm 2 p, pow_mul, hwp, neg_sq, inv_pow],
    hw4_inv, by rw [← pow_mul, mul_comm 4 p, pow_mul, hwp, (by decide : Even 4).neg_pow, inv_pow,
      hw4_inv]⟩

private lemma level4_two_sub_s2_pow {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7)
    (v : HeightOneSpectrum (𝓞 (KField 4))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let _ := Ideal.Quotient.field v.asIdeal
    let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
    2 - (w ^ 2 + (w ^ 2)⁻¹) ≠ 0 ∧ (2 - (w ^ 2 + (w ^ 2)⁻¹)) ^ ((p - 1) / 2) = -1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (𝓞 (KField 4) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
  let s₂ := w ^ 2 + (w ^ 2)⁻¹
  obtain ⟨-, -, hw_ne, hwp, -, hw4_inv, -⟩ := level4_zeta_pow_props hp16 v
  have hs2_sq : s₂ ^ 2 = 2 := by
    have hinv2 : ((w ^ 2)⁻¹) ^ 2 = -w ^ 4 := by rw [inv_pow (w ^ 2) 2, ← pow_mul, hw4_inv]
    dsimp [s₂]; linear_combination hinv2 + 2 * (mul_inv_cancel₀ (pow_ne_zero 2 hw_ne))
  have hprod : (2 + s₂) * (2 - s₂) = 2 := by linear_combination -hs2_sq
  have h2ne : (2 : 𝓞 (KField 4) ⧸ v.asIdeal) ≠ 0 := quot_two_ne_zero_of_charP hp (by omega)
  let α : 𝓞 (KField 4) ⧸ v.asIdeal := w + w⁻¹
  have hα_sq : α ^ 2 = 2 + s₂ := by
    dsimp [α, s₂]; rw [add_sq, inv_pow]; linear_combination 2 * (mul_inv_cancel₀ hw_ne)
  have hα_ne : α ≠ 0 := fun h0 ↦ h2ne (by rw [← hprod, ← hα_sq, h0]; ring)
  have hα_pm1 : α ^ (p - 1) = -1 := mul_right_cancel₀ hα_ne
    (by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
        dsimp [α]; rw [add_pow_char w w⁻¹ p, hwp, inv_pow, hwp, inv_neg, inv_inv]; ring)
  have hmul : (2 + s₂) ^ ((p - 1) / 2) * (2 - s₂) ^ ((p - 1) / 2) = 1 := by
    rw [← mul_pow, hprod, two_pow_half_sub_one_eq_one_of_mod8_seven hp (by omega)]
  rw [← hα_sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega, hα_pm1] at hmul
  exact ⟨fun h0 ↦ h2ne (by rw [← hprod, h0, mul_zero]), by linear_combination -hmul⟩

private lemma hilbertSym_twoPowZeta_four_mod16_seven {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7)
    (v : HeightOneSpectrum (𝓞 (KField 4))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (twoPowZetaUnit 4))
        (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 := by
  have _ : CharP (𝓞 (KField 4) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  have hp2 : p ≠ 2 := by omega
  have hz0 : ((twoPowZetaUnit 4 : 𝓞 (KField 4)) : KField 4) ≠ 0 := by
    rw [val_twoPowZetaUnit, coe_twoPowZetaInt]; exact twoPowZeta_ne_zero 4
  have hres := hilbertSym_unit_coe_residue hp hp2 v
    (fun h ↦ v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h (twoPowZetaUnit 4).isUnit)) hz0
  obtain ⟨hw8, -⟩ := level4_zeta_pow_props hp16 v
  let q := p / 16
  have hexp : (p ^ 2 - 1) / 2 = 8 * (16 * q ^ 2 + 14 * q + 3) := by
    rw [show p = 16 * q + 7 by omega, show (16 * q + 7) ^ 2 =
      2 * (8 * (16 * q ^ 2 + 14 * q + 3)) + 1 by ring, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [absNorm_KField_four_of_mod16_seven hp hp16 v, hexp, pow_mul] at hres
  change _ = (Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4) ^ 8) ^ _ at hres
  rw [hw8, Odd.neg_one_pow ⟨8 * q ^ 2 + 7 * q + 1, by ring⟩] at hres
  rw [show Units.mk0 ((twoPowZetaUnit 4 : 𝓞 (KField 4)) : KField 4) hz0 = unitToKField
      (twoPowZetaUnit 4) from Units.ext (by rw [Units.val_mk0, coe_unitToKField])] at hres
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) (hres.trans (by simp))

private lemma hilbertSym_one_sub_zetaPow_four_mod16_seven {p m : ℕ} (hp : p.Prime)
    (hp16 : p % 16 = 7) (v : HeightOneSpectrum (𝓞 (KField 4)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hne : (1 : KField 4) - twoPowZeta 4 ^ m ≠ 0) {c : ℤˣ}
    (hmul : let _ := Ideal.Quotient.field v.asIdeal
      let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
      ∃ r : 𝓞 (KField 4) ⧸ v.asIdeal, r ≠ 0 ∧ (1 - w ^ m) * (1 - w ^ m) ^ p = r ∧
        r ^ ((p - 1) / 2) = ((c : ℤ) : 𝓞 (KField 4) ⧸ v.asIdeal)) :
    hilbertSym v (Units.mk0 ((1 : KField 4) - twoPowZeta 4 ^ m) hne)
        (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) = c := by
  have _ : CharP (𝓞 (KField 4) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal; have hp2 : p ≠ 2 := by omega
  let αO : 𝓞 (KField 4) := 1 - twoPowZetaInt 4 ^ m
  let mk := Ideal.Quotient.mk v.asIdeal
  have hαO_coe : (αO : KField 4) = 1 - twoPowZeta 4 ^ m := by simp [αO]
  have hmk_α : mk αO = 1 - mk (twoPowZetaInt 4) ^ m := by simp [αO, mk]
  obtain ⟨r, hr_ne, hmul_p, hr_pow⟩ := hmul
  have hα0 : (αO : KField 4) ≠ 0 := hαO_coe ▸ hne
  have hres := hilbertSym_unit_coe_residue hp hp2 v (fun hmem ↦ by
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [show Ideal.Quotient.mk v.asIdeal αO = mk αO from rfl, hmk_α] at h0
    rw [h0, zero_mul] at hmul_p; exact hr_ne hmul_p.symm) hα0
  rw [absNorm_KField_four_of_mod16_seven hp hp16 v, sq_sub_one_div_two_eq (hp.odd_of_ne_two hp2),
    show Ideal.Quotient.mk v.asIdeal αO = mk αO from rfl, hmk_α, pow_mul,
    show (1 - mk (twoPowZetaInt 4) ^ m) ^ (p + 1) =
      (1 - mk (twoPowZetaInt 4) ^ m) * (1 - mk (twoPowZetaInt 4) ^ m) ^ p by ring,
    hmul_p, hr_pow] at hres
  rw [← show Units.mk0 (αO : KField 4) hα0 = Units.mk0 _ hne from Units.ext hαO_coe]
  exact units_int_eq_of_cast_eq (quot_one_ne_neg_one_of_charP hp hp2) hres

private lemma xiUnit_four_symm :
    xiUnit 4 1 = 1 ∧ xiUnit 4 15 = 1 ∧ xiUnit 4 9 = xiUnit 4 7 ∧
      xiUnit 4 11 = xiUnit 4 5 ∧ xiUnit 4 13 = xiUnit 4 3 := by
  have hneg {a b : ℕ} (ha : Odd a) (hb : Odd b) (ha16 : a < 16) (hb16 : b < 16)
      (hab : ZMod.unitOfCoprime a (Nat.Coprime.pow_right 4 ha.coprime_two_right) =
        -(ZMod.unitOfCoprime b (Nat.Coprime.pow_right 4 hb.coprime_two_right))) :
      xiUnit 4 a = xiUnit 4 b := by
    rw [xiUnit_of_lt (by decide) ha ha16, xiUnit_of_lt (by decide) hb hb16, hab,
      realCyclotomicUnitTwoPow_neg]
  have h1 : xiUnit 4 1 = 1 := by
    rw [xiUnit_of_lt (by decide) (by decide) (by decide),
      show ZMod.unitOfCoprime 1 (Nat.Coprime.pow_right 4 (by decide : Nat.Coprime 1 2)) = 1 by
        ext; decide, realCyclotomicUnitTwoPow_one, map_one]
  exact ⟨h1, by rw [hneg (a := 15) (b := 1) (by decide) (by decide) (by decide) (by decide)
      (by ext; decide), h1],
    hneg (by decide) (by decide) (by decide) (by decide) (by ext; decide),
    hneg (by decide) (by decide) (by decide) (by decide) (by ext; decide),
    hneg (by decide) (by decide) (by decide) (by decide) (by ext; decide)⟩

private lemma one_sub_twoPowZeta_four_pow_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hk16 : k < 16) :
    (1 : KField 4) - twoPowZeta 4 ^ k ≠ 0 := fun h0 ↦ by
  have hle := Nat.le_of_dvd (by omega)
    (((twoPowZeta_spec 4).pow_eq_one_iff_dvd (l := k)).mp (sub_eq_zero.mp h0).symm)
  norm_num at hle; omega

private lemma twoPowZeta_four_alg :
    twoPowZeta 4 ≠ 0 ∧ twoPowZeta 4 ^ 8 = -1 ∧ (1 : KField 4) - twoPowZeta 4 ≠ 0 ∧
      twoPowZeta 4 ^ 7 = -(twoPowZeta 4)⁻¹ :=
  ⟨twoPowZeta_ne_zero 4, twoPowZeta_pow_half 4 (by decide),
    by simpa using one_sub_twoPowZeta_four_pow_ne_zero (k := 1) (by decide) (by decide),
    mul_left_cancel₀ (twoPowZeta_ne_zero 4) (by
      rw [← pow_succ', show (7 + 1 : ℕ) = 2 ^ (4 - 1) by decide,
        twoPowZeta_pow_half 4 (by decide), mul_neg, mul_inv_cancel₀ (twoPowZeta_ne_zero 4)])⟩

private lemma hilbertSym_xiUnit_four_seven_mod16_seven {p : ℕ} (hp : p.Prime)
    (hp16 : p % 16 = 7) (v : HeightOneSpectrum (𝓞 (KField 4)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (xiUnit 4 7))
        (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 := by
  have _ : Fact p.Prime := ⟨hp⟩; let _ := Ideal.Quotient.field v.asIdeal
  have _ : CharP (𝓞 (KField 4) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  obtain ⟨hz, -, h1z, hz7⟩ := twoPowZeta_four_alg
  have h1z2 := one_sub_twoPowZeta_four_pow_ne_zero (k := 2) (by decide) (by decide)
  have hmul := xiUnit_mul_one_sub_zeta (n := 4) (k := 7) (by decide) (by decide)
  rw [show (1 - ((7 : ℕ) : ℤ)) / 2 = -((3 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast] at hmul
  have halg : ((xiUnit 4 7 : 𝓞 (KField 4)) : KField 4) * (1 - twoPowZeta 4) ^ 2 =
      ((twoPowZeta 4 ^ 2)⁻¹) ^ 2 * (1 - twoPowZeta 4 ^ 2) := by
    rw [sq, ← mul_assoc, hmul, hz7]; field_simp [hz]; ring
  have hsym := congrArg (hilbertSym v · (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)))
    (Units.ext (by simpa [coe_unitToKField] using halg) :
      unitToKField (xiUnit 4 7) * (Units.mk0 (1 - twoPowZeta 4) h1z) ^ 2 =
        (Units.mk0 ((twoPowZeta 4 ^ 2)⁻¹) (inv_ne_zero (pow_ne_zero 2 hz))) ^ 2 *
          Units.mk0 (1 - twoPowZeta 4 ^ 2) h1z2)
  simp only [hilbertSym_mul_left, hilbertSym_sq_left, mul_one, one_mul] at hsym
  refine hsym.trans (hilbertSym_one_sub_zetaPow_four_mod16_seven hp hp16 v h1z2 ?_)
  obtain ⟨-, -, hw_ne, -, hw2p, -, -⟩ := level4_zeta_pow_props hp16 v
  obtain ⟨h2sub_ne, h2sub_pow⟩ := level4_two_sub_s2_pow hp hp16 v
  let w : 𝓞 (KField 4) ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal (twoPowZetaInt 4)
  refine ⟨2 - (w ^ 2 + (w ^ 2)⁻¹), h2sub_ne, ?_, by simpa using h2sub_pow⟩
  rw [sub_eq_add_neg, add_pow_char 1 (-(w ^ 2)) p, one_pow,
    (hp.odd_of_ne_two (by omega)).neg_pow, hw2p, ← sub_eq_add_neg]
  linear_combination mul_inv_cancel₀ (pow_ne_zero 2 hw_ne)

private lemma hilbertSym_xiUnit_four_three_mul_five_mod16_seven {p : ℕ} (hp : p.Prime)
    (hp16 : p % 16 = 7) (v : HeightOneSpectrum (𝓞 (KField 4)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField (xiUnit 4 3))
        (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) *
      hilbertSym v (unitToKField (xiUnit 4 5))
        (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) = -1 := by
  have _ : Fact p.Prime := ⟨hp⟩; let _ := Ideal.Quotient.field v.asIdeal
  have _ : CharP (𝓞 (KField 4) ⧸ v.asIdeal) p := charP_quotient_of_liesOver v.asIdeal
  obtain ⟨hz, hz8, h1z, hz7⟩ := twoPowZeta_four_alg
  have h1z4 := one_sub_twoPowZeta_four_pow_ne_zero (k := 4) (by decide) (by decide)
  have hz5 : twoPowZeta 4 ^ 5 = -(twoPowZeta 4 ^ 3)⁻¹ := mul_left_cancel₀ (pow_ne_zero 3 hz)
    (by rw [← pow_add, hz8, mul_neg, mul_inv_cancel₀ (pow_ne_zero 3 hz)])
  have h3 := xiUnit_mul_one_sub_zeta (n := 4) (k := 3) (by decide) (by decide)
  have h5 := xiUnit_mul_one_sub_zeta (n := 4) (k := 5) (by decide) (by decide)
  have h7 := xiUnit_mul_one_sub_zeta (n := 4) (k := 7) (by decide) (by decide)
  rw [show (1 - ((3 : ℕ) : ℤ)) / 2 = (-1 : ℤ) by decide, zpow_neg_one] at h3
  rw [show (1 - ((5 : ℕ) : ℤ)) / 2 = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast] at h5
  rw [show (1 - ((7 : ℕ) : ℤ)) / 2 = -((3 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast] at h7
  have halg : (xiUnit 4 3 : KField 4) * (xiUnit 4 5 : KField 4) * (xiUnit 4 7 : KField 4) *
      ((1 - twoPowZeta 4) ^ 2) ^ 2 = ((twoPowZeta 4 ^ 6)⁻¹) ^ 2 * (1 - twoPowZeta 4 ^ 4) := by
    rw [show (xiUnit 4 3 : KField 4) * xiUnit 4 5 * xiUnit 4 7 * ((1 - twoPowZeta 4) ^ 2) ^ 2 =
      ((xiUnit 4 3 : KField 4) * (1 - twoPowZeta 4)) * (xiUnit 4 5 * (1 - twoPowZeta 4)) *
      (xiUnit 4 7 * (1 - twoPowZeta 4)) * (1 - twoPowZeta 4) by ring, h3, h5, h7, hz5, hz7]
    field_simp [hz]; linear_combination -(1 - twoPowZeta 4 ^ 2) * hz8
  have hsym := congrArg (hilbertSym v · (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)))
    (Units.ext (by simpa [coe_unitToKField] using halg) :
      unitToKField (xiUnit 4 3) * unitToKField (xiUnit 4 5) * unitToKField (xiUnit 4 7) *
          ((Units.mk0 (1 - twoPowZeta 4) h1z) ^ 2) ^ 2 =
        (Units.mk0 ((twoPowZeta 4 ^ 6)⁻¹) (inv_ne_zero (pow_ne_zero 6 hz))) ^ 2 *
          Units.mk0 (1 - twoPowZeta 4 ^ 4) h1z4)
  simp only [hilbertSym_mul_left, hilbertSym_sq_left, mul_one, one_mul] at hsym
  have h4 : hilbertSym v (Units.mk0 (1 - twoPowZeta 4 ^ 4) h1z4)
      (intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)) = 1 :=
    hilbertSym_one_sub_zetaPow_four_mod16_seven hp hp16 v h1z4 (by
      obtain ⟨hw8, -, -, -, -, -, hw4p⟩ := level4_zeta_pow_props hp16 v
      refine ⟨2, quot_two_ne_zero_of_charP hp (by omega), ?_,
        by simpa using two_pow_half_sub_one_eq_one_of_mod8_seven hp (by omega)⟩
      rw [sub_eq_add_neg, add_pow_char 1 _ p, one_pow, (hp.odd_of_ne_two (by omega)).neg_pow,
        hw4p, neg_neg, ← sub_eq_add_neg]; linear_combination -hw8)
  rw [h4, hilbertSym_xiUnit_four_seven_mod16_seven hp hp16 v] at hsym
  simpa [mul_assoc] using congrArg (· * (-1 : ℤˣ)) hsym

/-- **Repaired Lemma 7 (`main.tex:485-516`)**: Hilbert symbols of `ζ_{2^n}` and `ξ_{k,n}` with `p`
at primes `v` of `K_n` lying over a prime `p ≡ 7 (mod 16)` (`n ≥ 4`, `Odd k`). Explicitly
determines `ε₁ = ε₂ = ε₃ = -1`, proves the level-4 relations `(ξ_{7,4}, p / v₄) = -1` and
`(ξ_{3,4}, p / v₄) * (ξ_{5,4}, p / v₄) = -1`, and repairs `main.tex:501` (`k ≡ 9 (mod 16)` gives
`-1`, not `1`). -/
theorem lemma7_hilbertSym_mod16_seven_repaired {n p k : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hp16 : p % 16 = 7) (hk : Odd k) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let v₄ := twoPowUnder 4 n hn v
    let pₙ := intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)
    let p₄ := intUnitKField 4 (Int.natCast_ne_zero.mpr hp.ne_zero)
    hilbertSym v (unitToKField (twoPowZetaUnit n)) pₙ =
      hilbertSym v₄ (unitToKField (twoPowZetaUnit 4)) p₄ ∧
    hilbertSym v₄ (unitToKField (twoPowZetaUnit 4)) p₄ = -1 ∧
    hilbertSym v₄ (unitToKField (xiUnit 4 7)) p₄ = -1 ∧
    hilbertSym v₄ (unitToKField (xiUnit 4 3)) p₄ *
      hilbertSym v₄ (unitToKField (xiUnit 4 5)) p₄ = -1 ∧
    hilbertSym v (unitToKField (xiUnit n k)) pₙ =
      if k % 16 = 1 then 1
      else if k % 16 = 3 then hilbertSym v₄ (unitToKField (xiUnit 4 3)) p₄
      else if k % 16 = 5 then hilbertSym v₄ (unitToKField (xiUnit 4 5)) p₄
      else if k % 16 = 7 then hilbertSym v₄ (unitToKField (xiUnit 4 7)) p₄
      else if k % 16 = 9 then -1
      else if k % 16 = 11 then -hilbertSym v₄ (unitToKField (xiUnit 4 3)) p₄
      else if k % 16 = 13 then -hilbertSym v₄ (unitToKField (xiUnit 4 5)) p₄
      else -hilbertSym v₄ (unitToKField (xiUnit 4 7)) p₄ := by
  dsimp only; have hp2 : p ≠ 2 := by omega
  have hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 4))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard := by
    rw [ncard_primesOver_KField_eq_four_of_mod16 le_rfl hp (Or.inl hp16),
      ncard_primesOver_KField_eq_four_of_mod16 hn hp (Or.inl hp16)]
  let v₄ := twoPowUnder 4 n hn v
  have _ : v₄.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := twoPowUnder_liesOver_span hn v
  have h7 := hilbertSym_xiUnit_four_seven_mod16_seven hp hp16 v₄
  have h35 := hilbertSym_xiUnit_four_three_mul_five_mod16_seven hp hp16 v₄
  refine ⟨hilbertSym_twoPowZeta_eq_of_inert (by decide) hn hp hp2 v hncard,
    hilbertSym_twoPowZeta_four_mod16_seven hp hp16 v₄, h7, h35, ?_⟩
  rw [hilbertSym_xiUnit_eq_of_inert (by decide) hn hp hp2 hk v hncard,
    hilbertSym_xiUnit_mod_twoPow (by decide) hk,
    show xiUnit 4 (k % 2 ^ 4) = xiUnit 4 (k % 16) from rfl]
  have hmod : k % 16 = 1 ∨ k % 16 = 3 ∨ k % 16 = 5 ∨ k % 16 = 7 ∨
      k % 16 = 9 ∨ k % 16 = 11 ∨ k % 16 = 13 ∨ k % 16 = 15 := by
    have := Nat.odd_iff.mp hk; omega
  obtain ⟨h1, h15, h9, h11, h13⟩ := xiUnit_four_symm
  dsimp only [v₄] at h7 h35
  rcases hmod with h | h | h | h | h | h | h | h <;> rw [h] <;> (try rw [h1]) <;>
    simp [h9, h11, h13, h15, h7, (units_neg_eq_of_mul_eq_neg_one h35).1,
      (units_neg_eq_of_mul_eq_neg_one h35).2]

/-- **Compiling Counterexample to `main.tex:501`**: At `n = 5`, `p = 7`, `k = 9`, all standing
hypotheses of Lemma 7 hold and there exists a prime ideal `v` of `𝓞 (KField 5)` lying over `(7)`
such that `(ξ_{9,5}, 7 / v) = -1 ≠ 1`. -/
theorem lemma7_k9_counterexample :
    ∃ v : HeightOneSpectrum (𝓞 (KField 5)),
      v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) ∧
        hilbertSym v (unitToKField (xiUnit 5 9))
          (intUnitKField 5 (by decide : (7 : ℤ) ≠ 0)) = -1 ∧
        hilbertSym v (unitToKField (xiUnit 5 9))
          (intUnitKField 5 (by decide : (7 : ℤ) ≠ 0)) ≠ 1 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have _ : (Ideal.span {(7 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 7
  obtain ⟨P, hP_prime, hP_over⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 (KField 5))))
  let v : HeightOneSpectrum (𝓞 (KField 5)) := ⟨P, hP_prime, Ideal.ne_bot_of_liesOver_of_ne_bot
    (mt Ideal.span_singleton_eq_bot.mp (by decide) : Ideal.span {(7 : ℤ)} ≠ ⊥) P⟩
  have _ : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := hP_over
  have h9 : hilbertSym v (unitToKField (xiUnit 5 9))
      (intUnitKField 5 (by decide : (7 : ℤ) ≠ 0)) = -1 := by
    simpa using (lemma7_hilbertSym_mod16_seven_repaired (by decide : 4 ≤ 5)
      (by decide) (by decide) (by decide : Odd 9) v).2.2.2.2
  exact ⟨v, hP_over, h9, by rw [h9]; decide⟩

/-! ### 3. Prime-Lifting Bijection and Appendix Theorem (`main.tex:552-556`) -/

private lemma odd_of_primeFactors_cond {d : ℤ} (hd_sf : Squarefree d)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors,
      p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9) : Odd d := by
  by_contra hodd
  rcases hd_primes 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      Int.natCast_dvd.mp (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hodd)),
      fun h0 ↦ hd_sf.ne_zero (Int.natAbs_eq_zero.mp h0)⟩) with h | h | h | h <;> omega

private lemma exists_prime_liesOver_heightOneSpectrum {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hne : v.asIdeal.under ℤ ≠ ⊥ := fun hbot ↦ v.ne_bot <| Ideal.absNorm_eq_zero_iff.mp <|
    Int.natCast_eq_zero.mp <| Ideal.mem_bot.mp <| hbot ▸ Ideal.mem_comap.mpr (by
      simpa using Ideal.absNorm_mem v.asIdeal)
  let g : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)
  have hspan : v.asIdeal.under ℤ = Ideal.span {(g.natAbs : ℤ)} :=
    (Ideal.span_singleton_generator _).symm.trans
      (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g))
  have _ : (Ideal.span {(g.natAbs : ℤ)}).IsPrime := hspan ▸ v.isPrime.comap _
  exact ⟨g.natAbs, Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime
    fun h0 ↦ hne (by rw [hspan, h0, Ideal.span_singleton_zero])).mp inferInstance), ⟨hspan.symm⟩⟩

private lemma prime_mem_primeFactors_of_liesOver {n p : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hd_mem : (d : 𝓞 (KField n)) ∈ v.asIdeal) : p ∈ d.natAbs.primeFactors := by
  have hd_Z : d ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hd_mem
  rw [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hd_Z
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd_Z, Int.natAbs_ne_zero.mpr hd0⟩

private lemma ncard_primesOver_K4_eq_K5 {p : ℕ} (hp : p.Prime)
    (hp_cond : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 4))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 5))).ncard := by
  rcases hp_cond with h3 | h5 | h7 | h9
  · rw [ncard_primesOver_KField_eq_two_of_mod8 (by decide) hp (Or.inl h3),
      ncard_primesOver_KField_eq_two_of_mod8 (by decide) hp (Or.inl h3)]
  · rw [ncard_primesOver_KField_eq_two_of_mod8 (by decide) hp (Or.inr h5),
      ncard_primesOver_KField_eq_two_of_mod8 (by decide) hp (Or.inr h5)]
  · rw [ncard_primesOver_KField_eq_four_of_mod16 le_rfl hp (Or.inl h7),
      ncard_primesOver_KField_eq_four_of_mod16 (by decide) hp (Or.inl h7)]
  · rw [ncard_primesOver_KField_eq_four_of_mod16_nine (by decide) hp h9,
      ncard_primesOver_KField_eq_four_of_mod16_nine (by decide) hp h9]

private lemma twoPowRingHom_comp_int {m n : ℕ} (hmn : m ≤ n) :
    (twoPowRingHom m n hmn).comp (algebraMap ℤ (𝓞 (KField m))) = algebraMap ℤ (𝓞 (KField n)) :=
  RingHom.ext_int _ _

private lemma liesOver_span_of_comap {p : ℕ} {P : Ideal (𝓞 (KField 5))}
    {P₄ : Ideal (𝓞 (KField 4))} (hP₄ : P₄.LiesOver (Ideal.span {(p : ℤ)}))
    (hcomap : P.comap (twoPowRingHom 4 5 (by decide)) = P₄) :
    P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
  rw [hP₄.over, ← hcomap, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
  exact congrArg (P.comap ·) (twoPowRingHom_comp_int (m := 4) (n := 5) (by decide))⟩

private lemma twoPowUnder_primesOver_bijective {p : ℕ} (hp : p.Prime)
    (hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 4))).ncard =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField 5))).ncard) :
    Function.Bijective (fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (KField 5)) ↦
      (⟨P.1.comap (twoPowRingHom 4 5 (by decide)), P.2.1.comap _, ⟨by
        rw [Ideal.under_def, Ideal.comap_comap, twoPowRingHom_comp_int (m := 4) (n := 5)
          (by decide)]
        exact P.2.2.over⟩⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (KField 4)))) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have _ : Fact p.Prime := ⟨hp⟩; have _ : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let _ : Fintype (I.primesOver (𝓞 (KField 4))) := Fintype.ofFinite _
  let _ : Fintype (I.primesOver (𝓞 (KField 5))) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun ⟨P₄, hP₄p, hP₄o⟩ ↦ ?_, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]; exact hncard.symm⟩
  have _ : P₄.IsPrime := hP₄p
  have _ : P₄.IsMaximal := hP₄p.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot
    (by simp [I, hp.ne_zero] : I ≠ ⊥) P₄)
  let _ := (twoPowCyclotomicHom 4 5 (by decide)).toAlgebra
  obtain ⟨Q, hQp, hQo⟩ := (inferInstance : Nonempty (P₄.primesOver (𝓞 (KField 5))))
  have hQc : Q.comap (twoPowRingHom 4 5 (by decide)) = P₄ := by
    rw [← show algebraMap (𝓞 (KField 4)) (𝓞 (KField 5)) = twoPowRingHom 4 5 (by decide) from
      RingHom.ext fun x ↦ RingOfIntegers.ext (by rw [coe_twoPowRingHom]; rfl)]
    exact hQo.over.symm
  exact ⟨⟨Q, hQp, liesOver_span_of_comap hP₄o hQc⟩, Subtype.ext hQc⟩

private lemma exists_lift_equiv_of_primeFactors {d : ℤ}
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors,
      p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9) (hd0 : d ≠ 0) :
    ∃ e : {v : HeightOneSpectrum (𝓞 (KField 4)) // (d : 𝓞 (KField 4)) ∈ v.asIdeal} ≃
        {w : HeightOneSpectrum (𝓞 (KField 5)) // (d : 𝓞 (KField 5)) ∈ w.asIdeal},
      ∀ v, twoPowUnder 4 5 (by decide) (e v).1 = v.1 := by
  let S₄ := {v : HeightOneSpectrum (𝓞 (KField 4)) // (d : 𝓞 (KField 4)) ∈ v.asIdeal}
  let S₅ := {w : HeightOneSpectrum (𝓞 (KField 5)) // (d : 𝓞 (KField 5)) ∈ w.asIdeal}
  let proj : S₅ → S₄ := fun w ↦ ⟨twoPowUnder 4 5 (by decide) w.1, by
    rw [twoPowUnder_asIdeal, Ideal.mem_comap, map_intCast]; exact w.2⟩
  have hinj : Function.Injective proj := fun w₁ w₂ heq ↦ by
    have hv_eq := congrArg Subtype.val heq
    let v := twoPowUnder 4 5 (by decide) w₁.1
    obtain ⟨p, hp, hv_over⟩ := exists_prime_liesOver_heightOneSpectrum v
    have hv_mem : (d : 𝓞 (KField 4)) ∈ v.asIdeal := by
      rw [twoPowUnder_asIdeal, Ideal.mem_comap, map_intCast]; exact w₁.2
    have hbij := (twoPowUnder_primesOver_bijective hp (ncard_primesOver_K4_eq_K5 hp
      (hd_primes p (prime_mem_primeFactors_of_liesOver hd0 hp v hv_mem)))).1
    have h1 := liesOver_span_of_comap hv_over (twoPowUnder_asIdeal 4 5 (by decide) w₁.1).symm
    have h2 := liesOver_span_of_comap hv_over ((twoPowUnder_asIdeal 4 5 (by decide) w₂.1).symm.trans
      (congrArg HeightOneSpectrum.asIdeal hv_eq.symm))
    exact Subtype.ext (HeightOneSpectrum.asIdeal_injective (congrArg Subtype.val
      (@hbij ⟨w₁.1.asIdeal, w₁.1.isPrime, h1⟩ ⟨w₂.1.asIdeal, w₂.1.isPrime, h2⟩ (Subtype.ext (by
        change w₁.1.asIdeal.comap _ = w₂.1.asIdeal.comap _
        rw [← twoPowUnder_asIdeal, ← twoPowUnder_asIdeal]
        exact congrArg HeightOneSpectrum.asIdeal hv_eq)))))
  have hsurj : Function.Surjective proj := fun ⟨v, hv⟩ ↦ by
    obtain ⟨p, hp, hv_over⟩ := exists_prime_liesOver_heightOneSpectrum v
    obtain ⟨⟨Q, hQp, hQo⟩, hQ_eq⟩ := (twoPowUnder_primesOver_bijective hp (ncard_primesOver_K4_eq_K5
      hp (hd_primes p (prime_mem_primeFactors_of_liesOver hd0 hp v hv)))).2
        ⟨v.asIdeal, v.isPrime, hv_over⟩
    have _ : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQo
    let w : HeightOneSpectrum (𝓞 (KField 5)) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot
      (by simp [hp.ne_zero] : Ideal.span {(p : ℤ)} ≠ ⊥) Q⟩
    have hw_u : twoPowUnder 4 5 (by decide) w = v := HeightOneSpectrum.asIdeal_injective
      (by rw [twoPowUnder_asIdeal]; exact congrArg Subtype.val hQ_eq)
    exact ⟨⟨w, by rwa [← hw_u, twoPowUnder_asIdeal, Ideal.mem_comap, map_intCast] at hv⟩,
      Subtype.ext hw_u⟩
  let eqv : S₅ ≃ S₄ := Equiv.ofBijective proj ⟨hinj, hsurj⟩
  exact ⟨eqv.symm, fun v ↦ congrArg Subtype.val (eqv.right_inv v)⟩

private lemma hilbertSym_intUnit_eq_prime_of_squarefree {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (v : HeightOneSpectrum (𝓞 (KField n))) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {d : ℤ} (hd_sf : Squarefree d) (hd0 : d ≠ 0) (hd_mem : (d : 𝓞 (KField n)) ∈ v.asIdeal)
    (u : (𝓞 (KField n))ˣ) :
    hilbertSym v (unitToKField u) (intUnitKField n hd0) =
      hilbertSym v (unitToKField u) (intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero)) := by
  have hunder {z : ℤ} : (z : 𝓞 (KField n)) ∈ v.asIdeal ↔ (p : ℤ) ∣ z := by
    rw [← Ideal.mem_span_singleton, v.asIdeal.over_def (Ideal.span {(p : ℤ)})]
    simp [Ideal.mem_comap]
  obtain ⟨q, hq⟩ := hunder.mp hd_mem
  have hq0 : q ≠ 0 := fun h0 ↦ hd0 (by rw [hq, h0, mul_zero])
  have hq_nmem : (q : 𝓞 (KField n)) ∉ v.asIdeal := fun hmem ↦ by
    obtain ⟨r, rfl⟩ := hunder.mp hmem
    rcases Int.isUnit_iff.mp (hd_sf (p : ℤ) ⟨r, by rw [hq]; ring⟩) with h1 | h1 <;>
      exact hp.ne_one (by omega)
  have hv2 : v.valuation (KField n) 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 (KField n)) (KField n)) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff]
    exact fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (Int.natCast_dvd.mp ((hunder (z := 2)).mp (by exact_mod_cast h2))))
  have hu_val : Valued.v
      (v.unitAtFinitePlace (unitToKField u) : v.adicCompletion (KField n)) = 1 := by
    rw [v.valued_unitAtFinitePlace, coe_unitToKField, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun hmem ↦ v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hmem u.isUnit)
  have hq_val : Valued.v
      (v.unitAtFinitePlace (intUnitKField n hq0) : v.adicCompletion (KField n)) = 1 := by
    rw [v.valued_unitAtFinitePlace, coe_intUnitKField,
      ← map_intCast (algebraMap (𝓞 (KField n)) (KField n)) q,
      v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hq_nmem
  rw [show intUnitKField n hd0 =
      intUnitKField n (Int.natCast_ne_zero.mpr hp.ne_zero) * intUnitKField n hq0 from
    Units.ext (by simp [coe_intUnitKField, hq]), hilbertSym_mul_right,
    (hilbertSym_def _ _ _).trans (TauCeti.hilbertSymbol_eq_one_of_valued_eq_one hv2 hu_val hq_val),
    mul_one]

/-- **Appendix Theorem (`main.tex:552-556`)**: If `d` is a square-free integer whose prime
divisors are all congruent to `±3 (mod 8)` or `±7 (mod 16)`, then for every `n ≥ 4`,
`rk_2(Cl(L_{n,d})) = rk_2(Cl(L_{4,d}))`. -/
theorem thm_appendix {d : ℤ} (hd_sf : Squarefree d)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors,
      p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9)
    {n : ℕ} (hn : 4 ≤ n) :
    ClassGroup.twoRank (𝓞 (LField n d)) =
      ClassGroup.twoRank (𝓞 (LField 4 d)) := by
  have hd_odd : Odd d := odd_of_primeFactors_cond hd_sf hd_primes
  have hd0 : d ≠ 0 := hd_sf.ne_zero
  by_cases hd1 : d.natAbs = 1
  · have hd_pm : d = 1 ∨ d = -1 := Int.natAbs_eq_iff.mp (by simpa using hd1)
    rw [twoRank_LField_eq_zero_of_abs_eq_one (by omega) hd_pm,
      twoRank_LField_eq_zero_of_abs_eq_one (by decide) hd_pm]
  · have hd_gt : 1 < d.natAbs := by have := Int.natAbs_ne_zero.mpr hd0; omega
    let hp0 {p : ℕ} (hp : p.Prime) : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    obtain ⟨e45, he45⟩ := exists_lift_equiv_of_primeFactors hd_primes hd0
    let S₄ := {v : HeightOneSpectrum (𝓞 (KField 4)) // (d : 𝓞 (KField 4)) ∈ v.asIdeal}
    let Φ₄ : (𝓞 (KField 4))ˣ →* (S₄ → ℤˣ) :=
      { toFun := fun u v ↦ hilbertSym v.1 (unitToKField u) (intUnitKField 4 hd0)
        map_one' := funext fun _ ↦ by simp, map_mul' := fun _ _ ↦ funext fun _ ↦ by simp }
    let Φ₅ : (𝓞 (KField 5))ˣ →* (S₄ → ℤˣ) :=
      { toFun := fun u v ↦ hilbertSym (e45 v).1 (unitToKField u) (intUnitKField 5 hd0)
        map_one' := funext fun _ ↦ by simp, map_mul' := fun _ _ ↦ funext fun _ ↦ by simp }
    have hker4 : Φ₄.ker = NumberField.normUnitsSubgroup (KField 4) (LField 4 d) := by
      ext u; simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, Φ₄, MonoidHom.coe_mk,
        OneHom.coe_mk, remark1_mem_normUnitsSubgroup_iff (by decide : 2 ≤ 4) hd_odd hd_sf hd_gt]
      exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h v ↦ h v.1 v.2⟩
    have hker5 : Φ₅.ker = NumberField.normUnitsSubgroup (KField 5) (LField 5 d) := by
      ext u; rw [remark1_mem_normUnitsSubgroup_iff (by decide : 2 ≤ 5) hd_odd hd_sf hd_gt]
      simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, Φ₅, MonoidHom.coe_mk, OneHom.coe_mk]
      exact ⟨fun h w hw ↦ by simpa only [Equiv.apply_symm_apply] using h (e45.symm ⟨w, hw⟩),
        fun h v ↦ h (e45 v).1 (e45 v).2⟩
    have hpt (u₄ : (𝓞 (KField 4))ˣ) (u₅ : (𝓞 (KField 5))ˣ)
        (hagree : ∀ (p : ℕ) (hp : p.Prime), p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 7 ∨ p % 16 = 9 →
          ∀ (v : HeightOneSpectrum (𝓞 (KField 4))) (w : HeightOneSpectrum (𝓞 (KField 5)))
            [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})],
            twoPowUnder 4 5 (by decide) w = v →
            hilbertSym w (unitToKField u₅) (intUnitKField 5 (hp0 hp)) =
              hilbertSym v (unitToKField u₄) (intUnitKField 4 (hp0 hp))) : Φ₅ u₅ = Φ₄ u₄ := by
      funext v; obtain ⟨p, hp, hv_over⟩ := exists_prime_liesOver_heightOneSpectrum v.1
      have _ : v.1.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv_over
      have hp_cond := hd_primes p (prime_mem_primeFactors_of_liesOver hd0 hp v.1 v.2)
      have hp2 : p ≠ 2 := by rcases hp_cond with h | h | h | h <;> omega
      have _ : (e45 v).1.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        liesOver_span_of_comap hv_over (by rw [← twoPowUnder_asIdeal, he45 v])
      dsimp only [Φ₅, Φ₄, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hilbertSym_intUnit_eq_prime_of_squarefree hp hp2 (e45 v).1 hd_sf hd0 (e45 v).2 u₅,
        hilbertSym_intUnit_eq_prime_of_squarefree hp hp2 v.1 hd_sf hd0 v.2 u₄]
      exact hagree p hp hp_cond v.1 (e45 v).1 (he45 v)
    have hzeta_eq : Φ₅ (twoPowZetaUnit 5) = Φ₄ (twoPowZetaUnit 4) :=
      hpt _ _ fun p hp hp_cond v w _ _ hwv ↦ by
        rcases hp_cond with h3 | h5 | h7 | h9
        · rw [(lemma5_hilbertSym_mod8 (by decide) hp w).2 h3 |>.1,
            (lemma5_hilbertSym_mod8 (by decide) hp v).2 h3 |>.1]
        · rw [(lemma5_hilbertSym_mod8 (by decide) hp w).1 h5 |>.1,
            (lemma5_hilbertSym_mod8 (by decide) hp v).1 h5 |>.1]
        · simpa only [hwv] using
            (lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 odd_one w).1
        · rw [(lemma6_hilbertSym_mod16_nine (by decide) hp h9 odd_one w).1,
            (lemma6_hilbertSym_mod16_nine (by decide) hp h9 odd_one v).1]
    have hxi_match {k j : ℕ} (hk : Odd k) (hj : Odd j)
        (h8 : (k % 8 = 3 ∨ k % 8 = 5) ↔ (j % 8 = 3 ∨ j % 8 = 5))
        (h7_eq : ∀ (p : ℕ) (hp : p.Prime), p % 16 = 7 →
          ∀ (v : HeightOneSpectrum (𝓞 (KField 4))) (w : HeightOneSpectrum (𝓞 (KField 5)))
            [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})],
            twoPowUnder 4 5 (by decide) w = v →
            hilbertSym w (unitToKField (xiUnit 5 k)) (intUnitKField 5 (hp0 hp)) =
              hilbertSym v (unitToKField (xiUnit 4 j)) (intUnitKField 4 (hp0 hp))) :
        Φ₅ (xiUnit 5 k) = Φ₄ (xiUnit 4 j) :=
      hpt _ _ fun p hp hp_cond v w _ _ hwv ↦ by
        rcases hp_cond with h3 | h5 | h7 | h9
        · rw [(lemma5_hilbertSym_mod8 (by decide) hp w).2 h3 |>.2 hk,
            (lemma5_hilbertSym_mod8 (by decide) hp v).2 h3 |>.2 hj]; simp only [h8]
        · rw [(lemma5_hilbertSym_mod8 (by decide) hp w).1 h5 |>.2 hk,
            (lemma5_hilbertSym_mod8 (by decide) hp v).1 h5 |>.2 hj]
        · exact h7_eq p hp h7 v w hwv
        · rw [(lemma6_hilbertSym_mod16_nine (by decide) hp h9 hk w).2,
            (lemma6_hilbertSym_mod16_nine (by decide) hp h9 hj v).2]; simp only [h8]
    have hxi_same {k : ℕ} (hk : Odd k) : Φ₅ (xiUnit 5 k) = Φ₄ (xiUnit 4 k) :=
      hxi_match hk hk Iff.rfl fun p hp h7 v w _ _ hwv ↦ by
        have hw7 := (lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 hk w).2.2.2.2
        have hv7 := (lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 hk v).2.2.2.2
        simp only [twoPowUnder_self, hwv] at hw7 hv7; rw [hw7, hv7]
    have hxi15 : Φ₅ (xiUnit 5 15) = 1 := by
      rw [← map_one Φ₄]; refine hpt _ _ fun p hp hp_cond v w _ _ hwv ↦ ?_
      rw [map_one, hilbertSym_one_left]
      rcases hp_cond with h3 | h5 | h7 | h9
      · simp [(lemma5_hilbertSym_mod8 (by decide) hp w).2 h3 |>.2 (k := 15) (by decide)]
      · exact (lemma5_hilbertSym_mod8 (by decide) hp w).1 h5 |>.2 (by decide)
      · have hw := lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 (by decide : Odd 15) w
        simpa [hw.2.2.1] using hw.2.2.2.2
      · simp [(lemma6_hilbertSym_mod16_nine (by decide) hp h9 (by decide : Odd 15) w).2]
    have hgen_le {m : ℕ} (hm3 : 3 ≤ m) (hm5 : m ≤ 5) (S : Subgroup (𝓞 (KField m))ˣ)
        (hz : twoPowZetaUnit m ∈ S) (hxi : ∀ k, Odd k → 1 < k → k < 2 ^ (m - 1) → xiUnit m k ∈ S)
        (u : (𝓞 (KField m))ˣ) : u ∈ S :=
      (sup_le (by rw [Subgroup.zpowers_le]; exact hz) (by
        rw [Subgroup.closure_le]; rintro _ ⟨k, hk, hk1, hkl, rfl⟩; exact hxi k hk hk1 hkl) :
          Subgroup.zpowers (twoPowZetaUnit m) ⊔ Subgroup.closure
            {g | ∃ k : ℕ, Odd k ∧ 1 < k ∧ k < 2 ^ (m - 1) ∧ g = xiUnit m k} ≤ S)
        (by rw [← unitGroup_KField_eq_closure_of_le_five hm3 hm5]; trivial)
    have hrange45 : Φ₄.range ≤ Φ₅.range := fun _ ⟨u, hu⟩ ↦ hu ▸
      hgen_le (by decide) (by decide) (Φ₅.range.comap Φ₄) ⟨twoPowZetaUnit 5, hzeta_eq⟩
        (fun k hk _ _ ↦ by
          have : k = 3 ∨ k = 5 ∨ k = 7 := by have := Nat.odd_iff.mp hk; omega
          rcases this with rfl | rfl | rfl <;> exact ⟨xiUnit 5 _, hxi_same (by decide)⟩) u
    have hrange54 : Φ₅.range ≤ Φ₄.range := fun _ ⟨u, hu⟩ ↦ hu ▸ by
      refine hgen_le (by decide) (by decide) (Φ₄.range.comap Φ₅) ⟨twoPowZetaUnit 4, hzeta_eq.symm⟩
        (fun k hk _ _ ↦ ?_) u
      have : (k = 3 ∨ k = 5 ∨ k = 7) ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 := by
        have := Nat.odd_iff.mp hk; omega
      rcases this with h357 | rfl | rfl | rfl | rfl
      · rcases h357 with rfl | rfl | rfl <;> exact ⟨xiUnit 4 _, (hxi_same (by decide)).symm⟩
      · refine ⟨xiUnit 4 7, (hxi_match hk (by decide) (by decide) fun p hp h7 v w _ _ hwv ↦
          by have hw := lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 hk w
             have h74 := hwv ▸ hw.2.2.1; simpa [hwv, h74] using hw.2.2.2.2).symm⟩
      · refine ⟨xiUnit 4 5, (hxi_match hk (by decide) (by decide) fun p hp h7 v w _ _ hwv ↦
          by have hw := lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 hk w
             have h35 := hwv ▸ hw.2.2.2.1
             simpa [hwv, (units_neg_eq_of_mul_eq_neg_one h35).1] using hw.2.2.2.2).symm⟩
      · refine ⟨xiUnit 4 3, (hxi_match hk (by decide) (by decide) fun p hp h7 v w _ _ hwv ↦
          by have hw := lemma7_hilbertSym_mod16_seven_repaired (by decide) hp h7 hk w
             have h35 := hwv ▸ hw.2.2.2.1
             simpa [hwv, (units_neg_eq_of_mul_eq_neg_one h35).2] using hw.2.2.2.2).symm⟩
      · exact ⟨1, by rw [hxi15, map_one]⟩
    have hindex_eq : (NumberField.normUnitsSubgroup (KField 5) (LField 5 d)).index =
        (NumberField.normUnitsSubgroup (KField 4) (LField 4 d)).index := by
      rw [← hker5, ← hker4, Subgroup.index_eq_card, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ₅).toEquiv,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ₄).toEquiv,
        le_antisymm hrange54 hrange45]
    obtain ⟨e, he4⟩ := exists_normUnitsSubgroup_index_eq_two_pow 4 hd_odd hd_sf hd_gt
    have hram : NumberField.ramifiedPlaceCount (KField 5) (LField 5 d) =
        NumberField.ramifiedPlaceCount (KField 4) (LField 4 d) := by
      rw [ramifiedPlaceCount_LField_eq_sum (by decide) hd_odd hd_sf hd_gt,
        ramifiedPlaceCount_LField_eq_sum (by decide) hd_odd hd_sf hd_gt]
      exact Finset.sum_congr rfl fun p hp_mem ↦
        (ncard_primesOver_K4_eq_K5 (Nat.prime_of_mem_primeFactors hp_mem) (hd_primes p hp_mem)).symm
    exact lemma1_fukuda_LField hd_odd hd_sf (by decide : 2 ≤ 4) (by
      rw [lemma3_twoRank_LField 4 hd_odd hd_sf hd_gt he4,
        lemma3_twoRank_LField 5 hd_odd hd_sf hd_gt (hindex_eq.trans he4), hram]) hn

end Papers.arxiv_2001_00865

end
