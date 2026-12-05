module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelam Saikia, "Zeros of hypergeometric
   functions in the $p$-adic setting", arXiv:2012.11173, https://arxiv.org/abs/2012.11173, DOI:
   https://doi.org/10.1007/s11139-022-00646-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Papers.arxiv_2012_11173.Preliminaries

/-!
# Family `{_nG_n}(t)` for `arXiv:2012.11173`

Formalizes Sections 2 and 5 (`{_nG_n}(t)` and `B_n(t)`) of Neelam Saikia, *Zeros of hypergeometric
functions in the $p$-adic setting* (`arXiv:2012.11173v1`) under standard Lean axioms:
Prop 5.1 (`\label{proposition-1}`, `charSumB_eq_*`), Prop 5.2 (`\label{proposition-2}`,
`charSumB_eq_mul_padicG`), Thm 2.1 (`\label{special-value-1}`, `padicG_eq_*`), Cor 2.2
(`\label{cor-8}`, `padicG_mem_Icc`), Thm 2.3 (`\label{analogue-1}`, `padicG_three_*`),
Cor 2.4 (`\label{cor-1}`, `padicG_three_one`), Cor 2.5, Cor 2.6, Cor 2.7, Cor 2.8, and Cor 2.9
(`\label{cor-3}`, `padicG_prime_sub_one_eq`).
-/

namespace Papers.arxiv_2012_11173

public section

open PaperLib

section CharSumBProps

open PadicInt (moritaGamma)
open PadicInt.GrossKoblitz (ofRat not_dvd_den_fract not_dvd_den_sub not_dvd_den_add
  not_dvd_den_neg not_dvd_den_mul not_dvd_den_natCast not_dvd_den_div_natCast
  not_dvd_den_div_prime_sub_one)

private lemma quadCharC_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) ≠ 1 := by
  intro h0; have hpR : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hpR
  have hfa := congrArg (fun f : MulChar (ZMod p) ℂ_[p] ↦ f (a : ZMod p)) h0
  simp only [MulChar.ringHomComp_apply, eq_intCast, ha, Int.cast_neg, Int.cast_one,
    MulChar.one_apply a.isUnit] at hfa
  exact two_ne_zero (by linear_combination -hfa : (2 : ℂ_[p]) = 0)

private lemma charSumB_eq_ite_of_pos {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hp2 : p ≠ 2)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0) :
    charSumB n p ζ t = if ∃ y : ZMod p, y ^ n = t then
        ((p : ℂ_[p]) - 1) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
            (AddChar.zmodChar p hζ.pow_eq_one) *
          ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
            quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℂ_[p])
      else 0 := by
  classical
  let _ := hasEnoughRootsOfUnity_padicComplex p
  let _ : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  set φ : MulChar (ZMod p) ℂ_[p] := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p])
  set ψ : AddChar (ZMod p) ℂ_[p] := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := PadicComplex.isPrimitive_zmodChar hζ
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set ut : (ZMod p)ˣ := Units.mk0 t ht
  have hterm (χ : MulChar (ZMod p) ℂ_[p]) :
      gaussSum (φ * χ ^ n) ψ * gaussSum (χ⁻¹ ^ n) ψ * χ⁻¹ ((-1 : ZMod p) ^ n * t) =
        gaussSum φ ψ * φ (-1) *
          ∑ y : ZMod p, φ y * φ (1 - y) * χ (y ^ n * (ut⁻¹ : (ZMod p)ˣ)) := by
    have hj := jacobiSum_eq_gaussSum_div_add hp_ne (φ * χ ^ n) (χ⁻¹ ^ n) hψ
    rw [show (φ * χ ^ n) * χ⁻¹ ^ n = φ by rw [inv_pow, mul_assoc, mul_inv_cancel, mul_one],
      deltaIndicator_of_ne_one (quadCharC_ne_one hp2), mul_zero, add_zero] at hj
    have hgprod : gaussSum (φ * χ ^ n) ψ * gaussSum (χ⁻¹ ^ n) ψ =
        gaussSum φ ψ * jacobiSum (φ * χ ^ n) (χ⁻¹ ^ n) := by
      rw [hj, mul_div_cancel₀ _ (gaussSum_ne_zero hp_ne φ hψ)]
    have hbin := congrArg ((p : ℂ_[p]) * ·) (greeneBinom_eq_self_mul_inv (φ * χ ^ n) φ)
    rw [show (φ * χ ^ n) * φ⁻¹ = χ ^ n by rw [mul_comm φ _, mul_assoc, mul_inv_cancel, mul_one],
      greeneBinom_def, greeneBinom_def, ZMod.card p,
      ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ_[p])).inv, ← mul_assoc,
      mul_div_cancel₀ _ hp_ne, ← mul_assoc, mul_div_cancel₀ _ hp_ne, ← inv_pow] at hbin
    have hchi_neg : χ⁻¹ ((-1 : ZMod p) ^ n * t) = (χ ^ n) (-1) * χ (ut⁻¹ : (ZMod p)ˣ) := by
      rw [show (-1 : ZMod p) ^ n * t = (((-1 : (ZMod p)ˣ) ^ n * ut : (ZMod p)ˣ) : ZMod p) by
        simp [ut], MulChar.inv_apply_unit, mul_inv_rev, ← inv_pow, inv_neg, inv_one,
        Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow,
        ← MulChar.pow_apply_coe χ n (-1), Units.val_neg, Units.val_one, mul_comm]
    have hsum_y : jacobiSum (φ * χ ^ n) φ * χ (ut⁻¹ : (ZMod p)ˣ) =
        ∑ y : ZMod p, φ y * φ (1 - y) * χ (y ^ n * (ut⁻¹ : (ZMod p)ˣ)) := by
      rw [jacobiSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y = 0
      · subst hy; simp only [MulChar.map_zero, zero_mul, zero_pow hn.ne']
      · rw [MulChar.mul_apply, MulChar.pow_apply' _ hn.ne', ← map_pow, mul_assoc, mul_assoc,
          mul_left_comm (χ (y ^ n)), ← map_mul, mul_comm (φ (1 - y))]; ring
    rw [hgprod, mul_assoc, hchi_neg, ← mul_assoc _ ((χ ^ n) (-1)),
      mul_comm (jacobiSum _ _) ((χ ^ n) (-1)), hbin.symm, mul_assoc, hsum_y]; ring
  rw [charSumB_def hζ, Finset.sum_congr rfl fun χ _ ↦ hterm χ, ← Finset.mul_sum, Finset.sum_comm]
  have hinner (y : ZMod p) :
      (∑ χ : MulChar (ZMod p) ℂ_[p], φ y * φ (1 - y) * χ (y ^ n * (ut⁻¹ : (ZMod p)ˣ))) =
        if y ^ n = t then ((p : ℂ_[p]) - 1) * (φ y * φ (1 - y)) else 0 := by
    have heq : y ^ n * ((ut⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 ↔ y ^ n = t := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]; exact mul_inv_eq_one₀ ht
    rw [← Finset.mul_sum, sum_mulChar_eq_ite]
    by_cases hy : y ^ n = t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (heq.mpr hy) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (heq.mp h) hy,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy, mul_zero]
  simp_rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  have hcast_sum : φ (-1) * ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
      φ a * φ (1 - a) = ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
        quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℂ_[p]) := by
    rw [Finset.mul_sum, Int.cast_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (1 - a : ZMod p) = (-1) * (a - 1) by ring, map_mul, mul_left_comm (φ (-1)) (φ a),
      ← mul_assoc (φ (-1)), MulChar.apply_neg_one_mul_self φ, one_mul]; simp [φ]
  rw [mul_left_comm (gaussSum φ ψ * φ (-1)), mul_assoc (gaussSum φ ψ),
    ← mul_assoc ((p : ℂ_[p]) - 1), hcast_sum]
  split_ifs with hex <;> [rfl; simp [Finset.filter_eq_empty_iff.mpr fun a _ ha ↦ hex ⟨a, ha⟩]]
/-- **Proposition 5.1**: evaluation of `charSumB n p ζ t` when `t` is
an `n`-th power residue modulo `p` (holds without requiring `¬ p ∣ n`). -/
theorem charSumB_eq_of_exists_pow {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0)
    (hex : ∃ y : ZMod p, y ^ n = t) : charSumB n p ζ t = ((p : ℂ_[p]) - 1) *
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
        (AddChar.zmodChar p hζ.pow_eq_one) *
      ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
        quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℂ_[p]) := by
  rw [charSumB_eq_ite_of_pos (by omega) hp2 hζ ht, ite_eq_left_iff.mpr fun h ↦ absurd hex h]
/-- **Proposition 5.1**: vanishing of `charSumB n p ζ t` when `t` is
not an `n`-th power residue modulo `p` (holds without requiring `¬ p ∣ n`). -/
theorem charSumB_eq_zero_of_not_exists_pow {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0)
    (hnox : ¬ ∃ y : ZMod p, y ^ n = t) : charSumB n p ζ t = 0 := by
  rw [charSumB_eq_ite_of_pos (by omega) hp2 hζ ht, ite_eq_right_iff.mpr fun h ↦ absurd h hnox]
/-- Combined `if`-form of Proposition 5.1. -/
theorem charSumB_eq_ite {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0) :
    charSumB n p ζ t = if ∃ y : ZMod p, y ^ n = t then
        ((p : ℂ_[p]) - 1) * gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
            (AddChar.zmodChar p hζ.pow_eq_one) *
          ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
            quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℂ_[p])
      else 0 := charSumB_eq_ite_of_pos (by omega) hp2 hζ ht
private lemma not_dvd_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
private lemma not_dvd_den_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ¬ p ∣ (1 / 2 : ℚ).den := by
  simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 1) (not_dvd_two hp2)
private lemma not_dvd_den_div_n {n p : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ n) (k : ℕ) :
    ¬ p ∣ ((k : ℚ) / (n : ℚ)).den := not_dvd_den_div_natCast (not_dvd_den_natCast k) hndvd
private lemma not_dvd_den_a0 {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n)
    (k : ℕ) : ¬ p ∣ ((1 + 2 * (k : ℚ)) / (2 * (n : ℚ))).den := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using not_dvd_den_div_natCast
    (not_dvd_den_natCast (1 + 2 * k)) (fun hd ↦ (hp.out.dvd_mul.mp hd).elim (not_dvd_two hp2) hndvd)
private lemma not_dvd_den_a_sh {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n) (k j : ℕ) :
    ¬ p ∣ (Int.fract ((1 + 2 * (k : ℚ)) / (2 * (n : ℚ)) - (j : ℚ) / ((p : ℚ) - 1))).den :=
  not_dvd_den_fract (not_dvd_den_sub (not_dvd_den_a0 hp2 hndvd k)
    (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))
private lemma not_dvd_den_b_sh {n p : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ n) (h j : ℕ) :
    ¬ p ∣ (Int.fract ((h : ℚ) / (n : ℚ) + (j : ℚ) / ((p : ℚ) - 1))).den :=
  not_dvd_den_fract (not_dvd_den_add (not_dvd_den_div_n hndvd h)
    (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))
private lemma not_dvd_den_half_sub_nj {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) :
    ¬ p ∣ (Int.fract ((1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1))).den :=
  not_dvd_den_fract (not_dvd_den_sub (not_dvd_den_half hp2) (not_dvd_den_div_prime_sub_one
    (not_dvd_den_mul (not_dvd_den_natCast n) (not_dvd_den_natCast j))))

private noncomputable def gammaC (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) : ℂ_[p] :=
  PadicInt.toPadicComplex p (moritaGamma (ofRat q hq))
private lemma map_moritaGamma_ofRat {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    algebraMap ℚ_[p] ℂ_[p] ((moritaGamma (ofRat q hq) : ℤ_[p]) : ℚ_[p]) = gammaC p q hq :=
  (PadicInt.toPadicComplex_apply (moritaGamma (ofRat q hq))).symm
private lemma moritaGamma_ofRat_congr' {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    {h₁ : ¬ p ∣ q₁.den} {h₂ : ¬ p ∣ q₂.den} (hq : q₁ = q₂) :
    moritaGamma (ofRat q₁ h₁) = moritaGamma (ofRat q₂ h₂) :=
  congrArg moritaGamma (PadicInt.GrossKoblitz.ofRat_inj.mpr hq)
private lemma gammaC_congr {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ} {h₁ : ¬ p ∣ q₁.den}
    {h₂ : ¬ p ∣ q₂.den} (hq : q₁ = q₂) : gammaC p q₁ h₁ = gammaC p q₂ h₂ :=
  congrArg (PadicInt.toPadicComplex p) (moritaGamma_ofRat_congr' hq)
private lemma gammaC_ne_zero {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : ¬ p ∣ q.den) :
    gammaC p q hq ≠ 0 := fun h0 ↦ (PadicInt.isUnit_moritaGamma _).ne_zero
  (PadicInt.toPadicComplex_injective (p := p) (h0.trans (map_zero _).symm))

private lemma half_sub_one_div_prime_sub_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (((p - 1) / 2 : ℕ) : ℚ) / ((p : ℚ) - 1) = 1 / 2 := by
  have hs2 : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one))
  have h2s : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hs2
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
  rw [← h2s]; field_simp [Nat.cast_ne_zero.mpr (by have := hp.out.two_le; omega : (p - 1) / 2 ≠ 0)]
private lemma natFloor_prime_sub_one_mul_fract {p : ℕ} [hp : Fact p.Prime] {a : ℤ} {q : ℚ}
    (hq : ((p : ℚ) - 1) * Int.fract q = ((a - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ : ℤ) : ℚ)) :
    (Nat.floor (((p : ℚ) - 1) * Int.fract q) : ℤ) = a - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  have hz : 0 ≤ a - ((p - 1 : ℕ) : ℤ) * ⌊q⌋ := by
    exact_mod_cast hq ▸ mul_nonneg hp1.le (Int.fract_nonneg _)
  rw [hq, ← Int.toNat_of_nonneg hz, Int.cast_natCast, Nat.floor_natCast]
private lemma prod_zpow_fin {α R : Type*} [CommGroupWithZero R] (s : Finset α) {x : R}
    (hx : x ≠ 0) (f : α → ℤ) : ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
private lemma teichmullerMulChar_inv_pow_neg_one_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n j : ℕ) (u : (ZMod p)ˣ) :
    ((PadicComplex.teichmullerMulChar p ^ j)⁻¹) ((-1 : ZMod p) ^ n * (u : ZMod p)) =
      (-1 : ℂ_[p]) ^ (j * n) *
        PadicInt.toPadicComplex p (((PadicInt.teichmullerMulChar p)⁻¹ ^ j) (u : ZMod p)) := by
  set ω := PadicComplex.teichmullerMulChar p
  have h1 : (ω⁻¹ ^ j) (-1 : ZMod p) = (-1 : ℂ_[p]) ^ j := by
    rw [show (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) by simp, MulChar.pow_apply_coe,
      MulChar.inv_apply_unit, inv_neg, inv_one, Units.val_neg, Units.val_one,
      PadicComplex.teichmullerMulChar_neg_one hp2]
  rw [← inv_pow, map_mul, map_pow, h1, MulChar.pow_apply_coe, MulChar.pow_apply_coe,
    MulChar.inv_apply_unit, MulChar.inv_apply_unit, PadicComplex.teichmullerMulChar_apply,
    map_pow, ← pow_mul, mul_comm j n]
private lemma padicComplex_teichmullerMulChar_pow_half_mul_pow {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (n j : ℕ) : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) *
        (PadicComplex.teichmullerMulChar p ^ j) ^ n =
      (PadicComplex.teichmullerMulChar p)⁻¹ ^ ((((p - 1) / 2 : ℕ) : ℤ) - (n * j : ℤ)) := by
  set ω := PadicComplex.teichmullerMulChar p; set s : ℕ := (p - 1) / 2
  have hs2 : s + s = p - 1 := by
    have := Nat.mul_div_cancel'
      (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one))
    omega
  have hωs_inv : ω ^ s = ω⁻¹ ^ (s : ℤ) := by
    rw [zpow_natCast, inv_pow, eq_inv_iff_mul_eq_one, ← pow_add, hs2,
      ← PadicComplex.orderOf_teichmullerMulChar p, pow_orderOf_eq_one]
  have hωnj : (ω ^ j) ^ n = ω⁻¹ ^ (-(n * j : ℤ)) := by
    rw [← pow_mul, mul_comm j n, zpow_neg, inv_zpow, inv_inv, ← Nat.cast_mul, zpow_natCast]
  rw [← PadicComplex.teichmullerMulChar_pow_half hp2, hωs_inv, hωnj, ← zpow_add, sub_eq_add_neg]

private lemma prod_moritaGamma_a_shift {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (j : ℕ) :
    (∏ k ∈ Finset.range n, moritaGamma (ofRat
        (Int.fract ((1 + 2 * (k : ℚ)) / (2 * (n : ℚ)) - (j : ℚ) / ((p : ℚ) - 1)))
        (not_dvd_den_a_sh hp2 hndvd k j))) =
      (PadicInt.teichmullerMulChar p n) ^
          (((((p - 1) / 2 : ℕ) : ℤ) - (n : ℤ) * (j : ℤ)) % ((p - 1 : ℕ) : ℤ)).toNat *
        moritaGamma (ofRat (Int.fract ((1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)))
          (not_dvd_den_half_sub_nj hp2 j)) *
        ∏ h ∈ Finset.Ico 1 n,
          moritaGamma (ofRat ((h : ℚ) / (n : ℚ)) (not_dvd_den_div_n hndvd h)) := by
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hn_z_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.out.two_le; omega
  set z : ℤ := (((p - 1) / 2 : ℕ) : ℤ) - (n : ℤ) * (j : ℤ)
  set r : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat; set q0 : ℤ := z / ((p - 1 : ℕ) : ℤ)
  have hr_cast : (r : ℤ) = z % ((p - 1 : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z hm1_pos.ne')
  have hr_lt : r < p - 1 := by have := Int.emod_lt_of_pos z hm1_pos; omega
  have hp1_nat : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.out.one_lt.le]; simp
  have hq0_decomp :
      (1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1) = (q0 : ℚ) + (r : ℚ) / ((p : ℚ) - 1) := by
    have hz_q : (z : ℚ) = ((p : ℚ) - 1) * (q0 : ℚ) + (r : ℚ) := by
      rw [← hp1_nat]; exact_mod_cast (by
        rw [hr_cast]; exact (Int.mul_ediv_add_emod z _).symm : z = ((p - 1 : ℕ) : ℤ) * q0 + r)
    rw [show (1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1) = (z : ℚ) / ((p : ℚ) - 1) by
      rw [← half_sub_one_div_prime_sub_one hp2]; dsimp only [z]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring, hz_q]
    field_simp [hp1_q_pos.ne']
  have hr_lt1 : (r : ℚ) / ((p : ℚ) - 1) < 1 := (div_lt_one hp1_q_pos).mpr
    (hp1_nat ▸ (by exact_mod_cast hr_lt : (r : ℚ) < ((p - 1 : ℕ) : ℚ)))
  set m0 : ℤ := ⌊(1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)⌋
  have hm0_eq : m0 = q0 := by dsimp only [m0]; rw [hq0_decomp, Int.floor_eq_iff]; exact
    ⟨by linarith [div_nonneg (Nat.cast_nonneg r) hp1_q_pos.le], by linarith⟩
  have hfr_eq : Int.fract ((1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)) = (r : ℚ) / ((p : ℚ) - 1) :=
    by rw [Int.fract, show ⌊(1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)⌋ = q0 from hm0_eq, hq0_decomp]
       ring
  have hr_den := not_dvd_den_div_prime_sub_one (p := p) (not_dvd_den_natCast r)
  have hmult := PadicInt.prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow (p := p)
    hn hndvd hr_lt.le hr_den (fun h ↦ not_dvd_den_div_natCast
      (not_dvd_den_add hr_den (not_dvd_den_natCast h)) hndvd) (not_dvd_den_div_n hndvd)
  rw [moritaGamma_ofRat_congr' (h₂ := not_dvd_den_half_sub_nj hp2 j) hfr_eq.symm] at hmult
  rw [← hmult]
  let g : ℕ → ℕ := fun k ↦ (((k : ℤ) + m0) % (n : ℤ)).toNat
  have hmod_lt : ∀ x : ℤ, (x % (n : ℤ)).toNat < n := fun x ↦ by
    have := Int.emod_nonneg x hn_z_pos.ne'; have := Int.emod_lt_of_pos x hn_z_pos; omega
  have hfk : ∀ k < n, (((g k : ℤ) - m0) % (n : ℤ)) = (k : ℤ) := fun k hk ↦ by
    dsimp only [g]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn_z_pos.ne'), Int.sub_emod,
      Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)]
  refine Finset.prod_bij' (fun k _ ↦ g k) (fun h _ ↦ (((h : ℤ) - m0) % (n : ℤ)).toNat)
    (fun _ _ ↦ Finset.mem_range.mpr (hmod_lt _)) (fun _ _ ↦ Finset.mem_range.mpr (hmod_lt _))
    (fun k hk ↦ by rw [hfk k (Finset.mem_range.mp hk), Int.toNat_natCast])
    (fun h hh ↦ by
      dsimp only [g]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn_z_pos.ne'), Int.add_emod,
        Int.emod_emod, ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt (Int.natCast_nonneg h)
          (Int.ofNat_lt.mpr (Finset.mem_range.mp hh)), Int.toNat_natCast])
    fun k hk ↦ moritaGamma_ofRat_congr' ?_
  rw [Finset.mem_range] at hk; set h : ℕ := g k; set d : ℤ := ((h : ℤ) - m0) / (n : ℤ)
  have hh_eq : (h : ℚ) = (k : ℚ) + (m0 : ℚ) + (n : ℚ) * (d : ℚ) := by
    have hdiv := Int.mul_ediv_add_emod ((h : ℤ) - m0) (n : ℤ); rw [hfk k hk] at hdiv
    linarith [(by exact_mod_cast hdiv.symm : (h : ℚ) - (m0 : ℚ) = (n : ℚ) * (d : ℚ) + (k : ℚ))]
  have hfr_sub : (r : ℚ) / ((p : ℚ) - 1) =
      (1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1) - (m0 : ℚ) := by rw [← hfr_eq, Int.fract]
  have harg_eq : (1 + 2 * (k : ℚ)) / (2 * (n : ℚ)) - (j : ℚ) / ((p : ℚ) - 1) =
      ((r : ℚ) / ((p : ℚ) - 1) + (h : ℚ)) / (n : ℚ) + (-d : ℤ) := by
    rw [hfr_sub, hh_eq, Int.cast_neg]; field_simp [hn_q_pos.ne', hp1_q_pos.ne']; ring
  rw [harg_eq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity, by
    rw [div_lt_one hn_q_pos]; have hhq : ((h + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hmod_lt _
    push_cast at hhq; linarith⟩]
private lemma prod_moritaGamma_a_zero {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) : (∏ k ∈ Finset.range n, moritaGamma (ofRat ((1 + 2 * (k : ℚ)) /
      (2 * (n : ℚ))) (not_dvd_den_a0 hp2 hndvd k))) = (quadraticChar (ZMod p) n : ℤ_[p]) *
      moritaGamma (ofRat (1 / 2 : ℚ) (not_dvd_den_half hp2)) *
      ∏ h ∈ Finset.Ico 1 n,
        moritaGamma (ofRat ((h : ℚ) / (n : ℚ)) (not_dvd_den_div_n hndvd h)) := by
  set s : ℕ := (p - 1) / 2
  have hs_pos : 0 < s := by have := hp.out.two_le; dsimp only [s]; omega
  have hs_div : (s : ℚ) / ((p : ℚ) - 1) = 1 / 2 := half_sub_one_div_prime_sub_one hp2
  have hs_den := not_dvd_den_div_prime_sub_one (p := p) (not_dvd_den_natCast s)
  have hmult := PadicInt.prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow (p := p) hn hndvd
    (Nat.div_le_self _ _) hs_den (fun k ↦ not_dvd_den_div_natCast (not_dvd_den_add hs_den
      (not_dvd_den_natCast k)) hndvd) (not_dvd_den_div_n hndvd)
  rw [← MulChar.pow_apply' _ hs_pos.ne', PadicInt.teichmullerMulChar_pow_half hp2 n,
    moritaGamma_ofRat_congr' (h₂ := not_dvd_den_half hp2) hs_div] at hmult
  rw [← hmult]; exact Finset.prod_congr rfl fun k _ ↦ moritaGamma_ofRat_congr'
    (by rw [hs_div]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
private lemma teichmullerMulChar_pow_add_mul_eq_half {n p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (j : ℕ) : (PadicInt.teichmullerMulChar p n) ^
        (((((p - 1) / 2 : ℕ) : ℤ) - (n : ℤ) * (j : ℤ)) % ((p - 1 : ℕ) : ℤ)).toNat *
      (PadicInt.teichmullerMulChar p n) ^ (n * j) = (quadraticChar (ZMod p) n : ℤ_[p]) := by
  have hn_zmod : (n : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
  set ωu : ℤ_[p]ˣ := PadicInt.teichmullerUnits p (Units.mk0 (n : ZMod p) hn_zmod)
  have hωn : PadicInt.teichmullerMulChar p n = (ωu : ℤ_[p]) :=
    PadicInt.teichmullerMulChar_of_ne_zero hn_zmod
  set s : ℕ := (p - 1) / 2; set m1 : ℤ := ((p - 1 : ℕ) : ℤ); set z : ℤ := (s : ℤ) - n * j
  have hm1_pos : 0 < m1 := Int.natCast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt)
  set r : ℕ := (z % m1).toNat
  have hexp : (r : ℤ) + (n * j : ℤ) = (s : ℤ) - m1 * (z / m1) := by
    have hz_id : m1 * (z / m1) + (r : ℤ) = z := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg z hm1_pos.ne')]; exact Int.mul_ediv_add_emod z m1
    dsimp only [z] at hz_id; linarith
  have hu_eq : ωu ^ r * ωu ^ (n * j) = ωu ^ s := by
    rw [← pow_add, ← zpow_natCast, Nat.cast_add, Nat.cast_mul, hexp, zpow_sub, zpow_mul,
      show ωu ^ m1 = 1 by dsimp only [m1]; rw [zpow_natCast, PadicInt.teichmullerUnits_pow_sub_one],
      one_zpow, inv_one, mul_one, zpow_natCast]
  have hs_pos : 0 < s := by have := hp.out.two_le; dsimp only [s]; omega
  rw [hωn, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu_eq,
    Units.val_pow_eq_pow_val, ← hωn, ← MulChar.pow_apply' _ hs_pos.ne',
    PadicInt.teichmullerMulChar_pow_half hp2 n]
private lemma fin_neg_rat_div_eq {n : ℕ} [NeZero n] (k : Fin n) :
    Int.fract (-((k : ℚ) / (n : ℚ))) = ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) ∧
      ∃ c : ℤ, -((k : ℚ) / (n : ℚ)) = ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) + (c : ℚ) := by
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · obtain rfl : k = 0 := Fin.ext hk0; exact ⟨by simp, 0, by simp⟩
  · have hc : -((k : ℚ) / (n : ℚ)) = ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ)) + ((-1 : ℤ) : ℚ) := by
      rw [show ((-k : Fin n) : ℕ) = n - (k : ℕ) by rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)],
        Nat.cast_sub k.isLt.le]; field_simp [hn_q_pos.ne']; ring
    exact ⟨by rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by positivity,
      (div_lt_one hn_q_pos).mpr (by exact_mod_cast (-k).isLt)⟩], -1, hc⟩
private noncomputable def gTermProd (n p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (j : ℕ) : ℚ_[p] :=
  let hnot := padicG_not_dvd_den (n := n) (p := p) hp2 hndvd
  ∏ k : Fin n, (-(p : ℚ_[p])) ^ (-(⌊Int.fract ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))) -
        (j : ℚ) / ((p : ℚ) - 1)⌋ +
      ⌊Int.fract (-((k : ℚ) / (n : ℚ))) + (j : ℚ) / ((p : ℚ) - 1)⌋)) *
    ((moritaGamma (ofRat (Int.fract ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ)) -
        (j : ℚ) / ((p : ℚ) - 1))) (not_dvd_den_fract (not_dvd_den_sub (hnot.1 k)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))))) : ℤ_[p]) : ℚ_[p]) /
      ((moritaGamma (ofRat (Int.fract ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))))
        (not_dvd_den_fract (hnot.1 k))) : ℤ_[p]) : ℚ_[p]) *
    (((moritaGamma (ofRat (Int.fract (-((k : ℚ) / (n : ℚ)) + (j : ℚ) / ((p : ℚ) - 1)))
        (not_dvd_den_fract (not_dvd_den_add (not_dvd_den_neg (hnot.2 k))
          (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j))))) : ℤ_[p]) : ℚ_[p]) /
      ((moritaGamma (ofRat (Int.fract (-((k : ℚ) / (n : ℚ))))
        (not_dvd_den_fract (not_dvd_den_neg (hnot.2 k)))) : ℤ_[p]) : ℚ_[p]))
private lemma padicG_eq_sum {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n) (t : ZMod p) :
    padicG n p t = (-1 : ℚ_[p]) / ((p : ℚ_[p]) - 1) * ∑ j ∈ Finset.range (p - 1),
      (-1 : ℚ_[p]) ^ (j * n) * ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
        gTermProd n p hp2 hndvd j := by
  have hnot := padicG_not_dvd_den (n := n) (p := p) hp2 hndvd
  rw [padicG_def, padicHypergeom_eq_of_not_dvd hnot.1 hnot.2]; rfl

private lemma padicG_term_eq_gaussSum_mul {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {j : ℕ} (hj : j < p - 1) :
    PadicComplex.dworkUniformizer hζ ^ ((p - 1) / 2) *
        gammaC p (1 / 2 : ℚ) (not_dvd_den_half hp2) *
        algebraMap ℚ_[p] ℂ_[p] (gTermProd n p hp2 hndvd j) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) *
          (PadicComplex.teichmullerMulChar p ^ j) ^ n) (AddChar.zmodChar p hζ.pow_eq_one) *
        gaussSum ((PadicComplex.teichmullerMulChar p ^ j)⁻¹ ^ n)
          (AddChar.zmodChar p hζ.pow_eq_one) := by
  have : NeZero n := ⟨hn.ne'⟩; set s : ℕ := (p - 1) / 2
  set π := PadicComplex.dworkUniformizer hζ; set ω := PadicComplex.teichmullerMulChar p
  set φ : MulChar (ZMod p) ℂ_[p] := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p])
  set ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hπ_ne : π ≠ 0 := PadicComplex.dworkUniformizer_ne_zero hζ
  have hp1_q_pos : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  have hhalf := half_sub_one_div_prime_sub_one hp2
  have h2s_q : ((p : ℚ) - 1) * (1 / 2 : ℚ) = (s : ℚ) := by
    dsimp only [s]; rw [← hhalf]; field_simp [hp1_q_pos.ne']
  have ha_fr (k : Fin n) : Int.fract ((2 * (k : ℕ) + 1 : ℚ) / (2 * (n : ℚ))) =
      (1 + 2 * ((k : ℕ) : ℚ)) / (2 * (n : ℚ)) := by
    rw [add_comm (2 * ((k : ℕ) : ℚ)) 1]
    exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr
      (by norm_cast; have := k.isLt; omega)⟩
  set Pden := ∏ h ∈ Finset.Ico 1 n, gammaC p ((h : ℚ) / (n : ℚ)) (not_dvd_den_div_n hndvd h)
  set Pa := ∏ k ∈ Finset.range n, gammaC p (Int.fract ((1 + 2 * (k : ℚ)) / (2 * (n : ℚ)) -
    (j : ℚ) / ((p : ℚ) - 1))) (not_dvd_den_a_sh hp2 hndvd k j)
  set Pa0 := ∏ k ∈ Finset.range n,
    gammaC p ((1 + 2 * (k : ℚ)) / (2 * (n : ℚ))) (not_dvd_den_a0 hp2 hndvd k)
  set Pb := ∏ h ∈ Finset.range n, gammaC p (Int.fract ((h : ℚ) / (n : ℚ) +
    (j : ℚ) / ((p : ℚ) - 1))) (not_dvd_den_b_sh hndvd h j)
  set Γhalf := gammaC p (1 / 2 : ℚ) (not_dvd_den_half hp2)
  set Γ1 := gammaC p (Int.fract ((1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)))
    (not_dvd_den_half_sub_nj hp2 j)
  set Γ2 := gammaC p (Int.fract ((n * j : ℚ) / ((p : ℚ) - 1))) <| not_dvd_den_fract <|
    not_dvd_den_div_prime_sub_one (not_dvd_den_mul (not_dvd_den_natCast n)
      (not_dvd_den_natCast j))
  have hprod_split : algebraMap ℚ_[p] ℂ_[p] (gTermProd n p hp2 hndvd j) =
      (-(p : ℂ_[p])) ^ (-(⌊(1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)⌋ +
          ⌊(n * j : ℚ) / ((p : ℚ) - 1)⌋)) * (Pa / Pa0 * (Pb / Pden)) := by
    dsimp only [gTermProd]; rw [map_prod]
    conv_lhs => simp only [map_mul, map_div₀, map_zpow₀, map_neg, map_natCast,
      map_moritaGamma_ofRat, mul_div_assoc, mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_div_distrib]; congr 1
    · rw [prod_zpow_fin _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
        Finset.sum_neg_distrib, Finset.sum_add_distrib, floor_half_sub_mul_div_sub_one hn j,
        floor_mul_div_sub_one hn j, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine congrArg (fun z : ℤ ↦ (-(p : ℂ_[p])) ^ (-z)) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ ↦ by rw [ha_fr k])
        ((Finset.sum_congr rfl fun k _ ↦ by rw [(fin_neg_rat_div_eq k).1]).trans
          (Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ by simp [Equiv.neg_apply])))
    · refine congrArg₂ (· * ·) (congrArg₂ (· / ·) ?_ ?_) (congrArg₂ (· / ·) ?_ ?_)
      · dsimp only [Pa]; rw [← Fin.prod_univ_eq_prod_range _ n]
        exact Finset.prod_congr rfl fun k _ ↦ gammaC_congr (congrArg Int.fract (by ring))
      · dsimp only [Pa0]; rw [← Fin.prod_univ_eq_prod_range _ n]
        exact Finset.prod_congr rfl fun k _ ↦ gammaC_congr (ha_fr k)
      · dsimp only [Pb]; rw [← Fin.prod_univ_eq_prod_range _ n]
        refine (Finset.prod_congr rfl fun k _ ↦ ?_).trans (Fintype.prod_equiv (Equiv.neg (Fin n))
          (fun k : Fin n ↦ gammaC p (Int.fract ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ) +
            (j : ℚ) / ((p : ℚ) - 1))) (not_dvd_den_b_sh hndvd (-k : Fin n) j))
          (fun k : Fin n ↦ gammaC p (Int.fract (((k : ℕ) : ℚ) / (n : ℚ) + (j : ℚ) /
            ((p : ℚ) - 1))) (not_dvd_den_b_sh hndvd k j)) fun _ ↦ by simp [Equiv.neg_apply])
        obtain ⟨c, hc⟩ := (fin_neg_rat_div_eq k).2
        exact gammaC_congr (by rw [show -((k : ℚ) / (n : ℚ)) + (j : ℚ) / ((p : ℚ) - 1) =
            (((-k : Fin n) : ℕ) : ℚ) / (n : ℚ) + (j : ℚ) / ((p : ℚ) - 1) + (c : ℤ) by
          linarith, Int.fract_add_intCast])
      · have hz0 : gammaC p ((0 : ℕ) / (n : ℚ)) (not_dvd_den_div_n hndvd 0) = 1 := by
          rw [gammaC_congr (q₂ := 0) (h₂ := by simpa using hp.out.not_dvd_one) (by simp), gammaC,
            PadicInt.GrossKoblitz.ofRat_zero, PadicInt.moritaGamma_zero, map_one]
        calc _ = ∏ k : Fin n, gammaC p ((((-k : Fin n) : ℕ) : ℚ) / (n : ℚ))
              (not_dvd_den_div_n hndvd (-k : Fin n)) :=
            Finset.prod_congr rfl fun k _ ↦ gammaC_congr (fin_neg_rat_div_eq k).1
          _ = ∏ k : Fin n, gammaC p (((k : ℕ) : ℚ) / (n : ℚ)) (not_dvd_den_div_n hndvd k) :=
            Fintype.prod_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ by simp [Equiv.neg_apply]
          _ = Pden := by
            rw [Fin.prod_univ_eq_prod_range (fun h ↦ gammaC p ((h : ℚ) / (n : ℚ))
              (not_dvd_den_div_n hndvd h)) n, show Finset.range n = insert 0 (Finset.Ico 1 n) by
                ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
              Finset.prod_insert (by simp), hz0, one_mul]
  rw [hprod_split]
  set e1 := Nat.floor (((p : ℚ) - 1) * Int.fract ((1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)))
  set e2 := Nat.floor (((p : ℚ) - 1) * Int.fract ((n * j : ℚ) / ((p : ℚ) - 1)))
  have hp1_nat : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp.out.one_lt.le]; simp
  have hpi_pow : π ^ s * (-(p : ℂ_[p])) ^ (-(⌊(1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)⌋ +
      ⌊(n * j : ℚ) / ((p : ℚ) - 1)⌋)) = π ^ e1 * π ^ e2 := by
    have he1_z := natFloor_prime_sub_one_mul_fract (p := p) (a := (s : ℤ) - (n * j : ℤ))
      (q := (1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)) (by
        rw [Int.fract, mul_sub, mul_sub, mul_div_cancel₀ _ hp1_q_pos.ne', h2s_q]
        push_cast; rw [hp1_nat])
    have he2_z := natFloor_prime_sub_one_mul_fract (p := p) (a := (n * j : ℤ))
      (q := (n * j : ℚ) / ((p : ℚ) - 1)) (by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ hp1_q_pos.ne']; push_cast; rw [hp1_nat])
    rw [← PadicComplex.dworkUniformizer_pow_sub_one hζ]
    change π ^ s * (π ^ (p - 1)) ^ _ = π ^ e1 * π ^ e2
    rw [← zpow_natCast π s, ← zpow_natCast π (p - 1), ← zpow_mul, ← zpow_add₀ hπ_ne,
      ← show (e1 : ℤ) + (e2 : ℤ) = (s : ℤ) + ((p - 1 : ℕ) : ℤ) *
        (-(⌊(1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1)⌋ + ⌊(n * j : ℚ) / ((p : ℚ) - 1)⌋)) by
        rw [he1_z, he2_z]; ring,
      zpow_add₀ hπ_ne, zpow_natCast, zpow_natCast]
  have ha_sh_c := congrArg (PadicInt.toPadicComplex p) (prod_moritaGamma_a_shift hn hp2 hndvd j)
  have ha0_c := congrArg (PadicInt.toPadicComplex p) (prod_moritaGamma_a_zero hn hp2 hndvd)
  have hb_c := congrArg (PadicInt.toPadicComplex p)
    (moritaGamma_fract_pos_mul (p := p) hn hndvd (by omega : j ≤ p - 2))
  have hωn_c := congrArg (PadicInt.toPadicComplex p)
    (teichmullerMulChar_pow_add_mul_eq_half hp2 hndvd j)
  simp only [map_mul, map_prod, map_intCast] at ha_sh_c ha0_c hb_c hωn_c
  have hPden_ne : Pden ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ gammaC_ne_zero _ _
  have hφn_ne : (quadraticChar (ZMod p) n : ℂ_[p]) ≠ 0 := by
    rw [ne_eq, Int.cast_eq_zero, quadraticChar_eq_zero_iff]
    exact fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
  set t1 := PadicInt.toPadicComplex p ((PadicInt.teichmullerMulChar p n) ^
    (((((p - 1) / 2 : ℕ) : ℤ) - (n : ℤ) * (j : ℤ)) % ((p - 1 : ℕ) : ℤ)).toNat)
  set t2 := PadicInt.toPadicComplex p ((PadicInt.teichmullerMulChar p n) ^ (n * j))
  have hgamma_cancel : Γhalf * (Pa / Pa0 * (Pb / Pden)) = Γ1 * Γ2 := by
    have hΓhalf_ne : Γhalf ≠ 0 := gammaC_ne_zero (1 / 2 : ℚ) _
    rw [show Pa = t1 * Γ1 * Pden from ha_sh_c,
      show Pa0 = (quadraticChar (ZMod p) n : ℂ_[p]) * Γhalf * Pden from ha0_c,
      show Pb = t2 * Γ2 * Pden from hb_c.symm]
    calc Γhalf * ((t1 * Γ1 * Pden) / ((quadraticChar (ZMod p) n : ℂ_[p]) * Γhalf * Pden) *
          ((t2 * Γ2 * Pden) / Pden))
        = (t1 * t2) / (quadraticChar (ZMod p) n : ℂ_[p]) * (Γ1 * Γ2) *
          (Γhalf / Γhalf) * (Pden / Pden) * (Pden / Pden) := by ring
      _ = Γ1 * Γ2 := by
          rw [div_self hΓhalf_ne, div_self hPden_ne, hωn_c, div_self hφn_ne]
          simp only [one_mul, mul_one]
  have hgk1 : gaussSum (φ * (ω ^ j) ^ n) ψ = -π ^ e1 * Γ1 := by
    have hq_eq : (((((p - 1) / 2 : ℕ) : ℤ) - (n * j : ℤ) : ℤ) : ℚ) / ((p : ℚ) - 1) =
        (1 / 2 : ℚ) - (n * j : ℚ) / ((p : ℚ) - 1) := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div, hhalf]
    rw [padicComplex_teichmullerMulChar_pow_half_mul_pow hp2 n j]
    dsimp only [π, ω, ψ, e1, Γ1, gammaC]
    simpa only [hq_eq] using grossKoblitz_gaussSum hζ ((((p - 1) / 2 : ℕ) : ℤ) - (n * j : ℤ))
  have hgk2 : gaussSum ((ω ^ j)⁻¹ ^ n) ψ = -π ^ e2 * Γ2 := by
    rw [show (ω ^ j)⁻¹ ^ n = ω⁻¹ ^ ((n * j : ℕ) : ℤ) by
      rw [← inv_pow, ← pow_mul, mul_comm j n, zpow_natCast]]
    dsimp only [π, ω, ψ, e2, Γ2, gammaC]
    simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using
      grossKoblitz_gaussSum hζ ((n * j : ℕ) : ℤ)
  rw [hgk1, hgk2, mul_assoc (π ^ s), mul_left_comm Γhalf, ← mul_assoc (π ^ s), hpi_pow,
    hgamma_cancel]; ring

private lemma charSumB_eq_mul_padicG_of_pos {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p}
    (ht : t ≠ 0) : charSumB n p ζ t = ((p : ℂ_[p]) - 1) *
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
        (AddChar.zmodChar p hζ.pow_eq_one) * algebraMap ℚ_[p] ℂ_[p] (padicG n p t) := by
  classical
  let _ : Fintype (MulChar (ZMod p) ℂ_[p]) := Fintype.ofFinite _
  rw [padicG_eq_sum hp2 hndvd t, map_mul, map_div₀, map_neg, map_one, map_sub, map_natCast,
    map_one, map_sum]
  have hpre : ((p : ℂ_[p]) - 1) * gaussSum ((quadraticChar (ZMod p)).ringHomComp
          (Int.castRingHom ℂ_[p])) (AddChar.zmodChar p hζ.pow_eq_one) *
        (-(1 : ℂ_[p]) / ((p : ℂ_[p]) - 1)) =
      PadicComplex.dworkUniformizer hζ ^ ((p - 1) / 2) *
        gammaC p (1 / 2 : ℚ) (not_dvd_den_half hp2) := by
    have hp1_ne : (p : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.out.one_lt.ne')
    rw [grossKoblitz_quadraticChar hp2 hζ, gammaC]; field_simp [hp1_ne]
  rw [← mul_assoc, hpre, Finset.mul_sum, charSumB_def hζ,
    PadicComplex.sum_univ_mulChar_eq_sum_range_teichmuller_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hchar := teichmullerMulChar_inv_pow_neg_one_pow (p := p) hp2 n j (Units.mk0 t ht)
  rw [Units.val_mk0] at hchar
  rw [show algebraMap ℚ_[p] ℂ_[p] ((-1 : ℚ_[p]) ^ (j * n) *
          ((((PadicInt.teichmullerMulChar p)⁻¹ ^ j) t : ℤ_[p]) : ℚ_[p]) *
          gTermProd n p hp2 hndvd j) =
        ((PadicComplex.teichmullerMulChar p ^ j)⁻¹) ((-1 : ZMod p) ^ n * t) *
          algebraMap ℚ_[p] ℂ_[p] (gTermProd n p hp2 hndvd j) by
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ← PadicInt.toPadicComplex_apply, ← hchar],
    mul_left_comm _ (((PadicComplex.teichmullerMulChar p ^ j)⁻¹) _),
    padicG_term_eq_gaussSum_mul hn hp2 hndvd hζ (Finset.mem_range.mp hj)]; ring

/-- **Proposition 5.2**: identity relating `charSumB n p ζ t` and
`padicG n p t` via Gross--Koblitz and Morita's multiplication formula. -/
theorem charSumB_eq_mul_padicG {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) {t : ZMod p} (ht : t ≠ 0) :
    charSumB n p ζ t = ((p : ℂ_[p]) - 1) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
          (AddChar.zmodChar p hζ.pow_eq_one) * algebraMap ℚ_[p] ℂ_[p] (padicG n p t) :=
  charSumB_eq_mul_padicG_of_pos (by omega) hp2 hndvd hζ ht

end CharSumBProps

section MainFamilyG

private lemma ne_zero_of_pow_div_gcd_eq_one {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {t : ZMod p} (hpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1) : t ≠ 0 := by
  rintro rfl; rw [zero_pow (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hn)).ne'] at hpow
  exact zero_ne_one hpow
private lemma padicG_eq_ite_of_pos {n p : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (t : ZMod p) :
    padicG n p t = if t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1 then
        ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
          quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℚ_[p])
      else 0 := by
  by_cases ht0 : t = 0
  · subst ht0; rw [padicG_zero_right, ite_eq_right_iff.mpr fun h ↦
      absurd (ne_zero_of_pow_div_gcd_eq_one hn h) (not_not.mpr rfl)]
  · obtain ⟨ζ, hζ⟩ := PadicComplex.exists_isPrimitiveRoot_prime p
    have hpre_ne := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.out.one_lt.ne'))
      (gaussSum_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]))
        (PadicComplex.isPrimitive_zmodChar hζ))
    have h12 := (charSumB_eq_mul_padicG_of_pos hn hp2 hndvd hζ ht0).symm.trans
      (charSumB_eq_ite_of_pos hn hp2 hζ ht0)
    by_cases hpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((pow_div_gcd_eq_one_iff_exists_pow_eq hn ht0).mp
        hpow) h] at h12
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpow h]
      exact (algebraMap ℚ_[p] ℂ_[p]).injective (by
        simpa only [map_intCast] using mul_left_cancel₀ hpre_ne h12)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((pow_div_gcd_eq_one_iff_exists_pow_eq hn ht0).mpr
        h) hpow] at h12
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpow]
      exact (algebraMap ℚ_[p] ℂ_[p]).injective (by
        rw [map_zero]; exact (mul_eq_zero.mp h12).resolve_left hpre_ne)
/-- **Theorem 2.1, part 1**: finite-field character sum evaluation for
`padicG n p t` when `t ^ ((p - 1) / gcd n (p - 1)) = 1`. -/
theorem padicG_eq_sum_of_pow_div_gcd {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) {t : ZMod p} (htpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1) :
    padicG n p t = ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
        quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℚ_[p]) := by
  rw [padicG_eq_ite_of_pos (by omega) hp2 hndvd, ite_eq_left_iff.mpr fun h ↦ absurd htpow h]
/-- **Theorem 2.1, part 2**: vanishing of `padicG n p t` when
`t ^ ((p - 1) / gcd n (p - 1)) ≠ 1`. -/
theorem padicG_eq_zero_of_pow_div_gcd_ne_one {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) {t : ZMod p} (htpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) ≠ 1) :
    padicG n p t = 0 := by
  rw [padicG_eq_ite_of_pos (by omega) hp2 hndvd, ite_eq_right_iff.mpr fun h ↦ absurd h htpow]
/-- **Corollary 2.2**: integrality and sharp bound `-d ≤ padicG n p t ≤ d`. -/
theorem padicG_mem_Icc {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n)
    (t : ZMod p) : ∃ z : ℤ, padicG n p t = (z : ℚ_[p]) ∧
      -(Nat.gcd n (p - 1) : ℤ) ≤ z ∧ z ≤ (Nat.gcd n (p - 1) : ℤ) := by
  by_cases hpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1
  · have hcard_z : ((Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t)).card : ℤ) =
        (Nat.gcd n (p - 1) : ℤ) := Int.ofNat_inj.mpr (card_filter_pow_eq_zmod_of_pow_eq_one
      (by omega) (ne_zero_of_pow_div_gcd_eq_one (by omega) hpow) hpow)
    have hprod_le (a : ZMod p) : -1 ≤ quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1)
        ∧ quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) ≤ 1 := by
      have hq (x : ZMod p) : -1 ≤ quadraticChar (ZMod p) x ∧ quadraticChar (ZMod p) x ≤ 1 := by
        by_cases hx : x = 0 <;>
          [simp [hx]; rcases quadraticChar_dichotomy hx with h | h <;> omega]
      rcases hq a with ⟨_, _⟩; rcases hq (a - 1) with ⟨_, _⟩; exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd hpow,
      (by simp [hcard_z] : -(Nat.gcd n (p - 1) : ℤ) =
        ∑ _a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t), (-1 : ℤ)).trans_le
        (Finset.sum_le_sum fun a _ ↦ (hprod_le a).1),
      (Finset.sum_le_sum fun a _ ↦ (hprod_le a).2).trans_eq (by simp [hcard_z])⟩
  · exact ⟨0, padicG_eq_zero_of_pow_div_gcd_ne_one hn hp2 hndvd hpow, by omega, by omega⟩
private lemma odd_sum_ne_zero {α : Type*} {s : Finset α} (hs : Odd s.card)
    {f : α → ℤ} (hf : ∀ a ∈ s, Odd (f a)) : ∑ a ∈ s, f a ≠ 0 := by
  intro h0; have hz := congrArg (Int.cast (R := ZMod 2)) h0; obtain ⟨m, hm⟩ := hs
  have h1 : ∀ a ∈ s, (f a : ZMod 2) = 1 := fun a ha ↦ by
    obtain ⟨k, hk⟩ := hf a ha; rw [hk]; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [Int.cast_sum, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hm] at hz
  simp [show (2 : ZMod 2) = 0 from rfl] at hz
private lemma quadraticChar_mul_sub_one_odd {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha0 : a ≠ 0)
    (ha1 : a ≠ 1) : Odd (quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1)) := by
  rcases quadraticChar_dichotomy ha0 with h1 | h1 <;>
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr ha1) with h2 | h2 <;> rw [h1, h2] <;> decide
private lemma prime_ne_two_of_ne_zero_one {p : ℕ} [Fact p.Prime] {t : ZMod p}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) : p ≠ 2 := by rintro rfl; fin_cases t <;> contradiction
private lemma not_dvd_three_of_gt {p : ℕ} (hp3 : 3 < p) : ¬ p ∣ 3 :=
  fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
private lemma ne_zero_of_pow_eq {n p : ℕ} (hn : 0 < n) {a t : ZMod p} (ht : t ≠ 0)
    (ha : a ^ n = t) : a ≠ 0 := fun h0 ↦ ht (by rw [h0, zero_pow hn.ne'] at ha; exact ha.symm)
private lemma ne_one_of_pow_eq {n p : ℕ} {a t : ZMod p} (ht : t ≠ 1) (ha : a ^ n = t) : a ≠ 1 :=
  fun h1 ↦ ht (by rw [h1, one_pow] at ha; exact ha.symm)
private lemma orderOf_zmod_unit_eq_sub_one {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hg ▸ Subgroup.mem_top x),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
private lemma padicG_eq_quadraticChar_of_gcd_one {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (hp2 : p ≠ 2) (hndvd : ¬ p ∣ n) (hd : Nat.gcd n (p - 1) = 1) {t : ZMod p} (ht0 : t ≠ 0) :
    ∃ a : ZMod p, a ^ n = t ∧ (∀ b : ZMod p, b ^ n = t → b = a) ∧
      padicG n p t = ((quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) : ℤ) : ℚ_[p]) := by
  have hpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1 := by
    rw [hd, Nat.div_one]; exact ZMod.pow_card_sub_one_eq_one ht0
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
    simpa only [hd] using card_filter_pow_eq_zmod_of_pow_eq_one (by omega) ht0 hpow :
    (Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t)).card = 1)
  have ha_mem : a ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ n = t) :=
    ha.symm ▸ Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2,
    fun b hb ↦ Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
    by rw [padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd hpow, ha, Finset.sum_singleton]⟩
private lemma padicG_three_one_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp1 : p % 3 = 1) : ∃ a : ZMod p, a ≠ 0 ∧ a ≠ 1 ∧ a ^ 3 = 1 ∧
      padicG 3 p 1 = (((1 + quadraticChar (ZMod p) (-1)) *
        quadraticChar (ZMod p) (a - 1) : ℤ) : ℚ_[p]) := by
  have hd : Nat.gcd 3 (p - 1) = 3 := Nat.gcd_eq_left (by omega : 3 ∣ p - 1)
  set S := Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 1)
  have h1S : (1 : ZMod p) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow 3⟩
  have hS_card : S.card = 3 := by simpa only [hd] using
    card_filter_pow_eq_zmod_of_pow_eq_one (p := p) (n := 3) (by omega) one_ne_zero (one_pow _)
  have hcard_er : (S.erase 1).card = 2 := by rw [Finset.card_erase_of_mem h1S, hS_card]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase 1).card)
  obtain ⟨ha1, ha_mem⟩ := Finset.mem_erase.mp ha
  have ha3 : a ^ 3 = 1 := (Finset.mem_filter.mp ha_mem).2
  have ha0 : a ≠ 0 := ne_zero_of_pow_eq (by omega) one_ne_zero ha3
  have ha2_ne1 : a ^ 2 ≠ 1 := fun h2 ↦ by
    have hpoly : (a - 1) * (a ^ 2 + a + 1) = a ^ 3 - 1 := by ring
    rw [ha3, sub_self, mul_eq_zero, sub_eq_zero] at hpoly
    rw [show a = -2 by linear_combination (hpoly.resolve_left ha1) - h2] at h2
    exact not_dvd_three_of_gt hp3 ((ZMod.natCast_eq_zero_iff 3 p).mp (by linear_combination h2))
  have ha2_ne_a : a ^ 2 ≠ a := fun h2 ↦ ha1 (mul_left_cancel₀ ha0 (by simpa [sq] using h2))
  have hpair_eq : S.erase 1 = {a, a ^ 2} := (Finset.eq_of_subset_of_card_le (fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ha) fun hx ↦ Finset.mem_singleton.mp hx ▸
      Finset.mem_erase.mpr ⟨ha2_ne1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← pow_mul, mul_comm, pow_mul, ha3, one_pow]⟩⟩)
    (by rw [Finset.card_pair ha2_ne_a.symm, hcard_er])).symm
  have ha_sq : quadraticChar (ZMod p) a = 1 := by
    rw [show a = (a ^ 2) ^ 2 by rw [show (a ^ 2) ^ 2 = a ^ 3 * a by ring, ha3, one_mul]]
    exact quadraticChar_sq_one' (pow_ne_zero 2 ha0)
  have ha2_sub : a ^ 2 - 1 = (-1 : ZMod p) * a ^ 2 * (a - 1) := by
    rw [show a ^ 2 - 1 = a ^ 2 - a ^ 3 by rw [ha3]]; ring
  refine ⟨a, ha0, ha1, ha3, ?_⟩
  rw [padicG_eq_sum_of_pow_div_gcd (n := 3) (p := p) le_rfl (by omega) (not_dvd_three_of_gt hp3)
    (one_pow _), ← Finset.add_sum_erase S _ h1S, sub_self, quadraticChar_zero, mul_zero, zero_add,
    hpair_eq, Finset.sum_pair ha2_ne_a.symm, ha_sq, quadraticChar_sq_one' ha0, one_mul, one_mul,
    ha2_sub, map_mul, map_mul, quadraticChar_sq_one' ha0, mul_one]
  congr 1; ring
private lemma zpowers_unit_eq_nat_pow {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) {t : ZMod p} (ht : t ≠ 0) : ∃ i : ℕ, t = (g : ZMod p) ^ i := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (Units.mk0 t ht))
  set i : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
  have hk_eq : g ^ k = g ^ i := by
    conv_lhs => rw [show k = ((p - 1 : ℕ) : ℤ) * (k / ((p - 1 : ℕ) : ℤ)) + (i : ℤ) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr
        (Nat.sub_pos_of_lt hp.out.one_lt).ne'))]
      exact (Int.mul_ediv_add_emod k _).symm, zpow_add, zpow_mul, zpow_natCast,
      ← orderOf_zmod_unit_eq_sub_one hg, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
  exact ⟨i, by rw [← Units.val_pow_eq_pow_val, ← hk_eq, hk, Units.val_mk0]⟩
/-- **Theorem 2.3, part 1**: zeros of `padicG 3 p t`
for `p > 3` and `p ≡ 1 [MOD 3]`. -/
theorem padicG_three_eq_zero_iff_of_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp1 : p % 3 = 1) {g : (ZMod p)ˣ} (hg : Subgroup.zpowers g = ⊤) {t : ZMod p} (ht : t ≠ 0) :
    (t ≠ 1 → (padicG 3 p t = 0 ↔ ∃ i : ℕ, t = (g : ZMod p) ^ i ∧ Nat.Coprime i 3)) ∧
      (t = 1 → (padicG 3 p t = 0 ↔ p % 12 = 7)) := by
  have hd : Nat.gcd 3 (p - 1) = 3 := Nat.gcd_eq_left (by omega)
  have hpow_g (i : ℕ) : ((g : ZMod p) ^ i) ^ ((p - 1) / 3) = 1 ↔ 3 ∣ i := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, Units.val_eq_one,
      ← orderOf_dvd_iff_pow_eq_one, orderOf_zmod_unit_eq_sub_one hg]
    conv_lhs => lhs; rw [← Nat.mul_div_cancel' (by omega : 3 ∣ p - 1)]
    exact Nat.mul_dvd_mul_iff_right (Nat.div_pos (by omega) (by omega))
  refine ⟨fun ht1 ↦ ⟨fun hG0 ↦ ?_, ?_⟩, ?_⟩
  · obtain ⟨i, ht_eq⟩ := zpowers_unit_eq_nat_pow hg ht
    refine ⟨i, ht_eq, Nat.coprime_comm.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd3 ↦ ?_)⟩
    have hpow := (hpow_g i).mpr hd3; rw [← ht_eq, ← hd] at hpow
    have hsum := padicG_eq_sum_of_pow_div_gcd (n := 3) (p := p) le_rfl (by omega)
      (not_dvd_three_of_gt hp3) hpow
    rw [hG0, eq_comm, Int.cast_eq_zero] at hsum
    refine odd_sum_ne_zero (by
      rw [card_filter_pow_eq_zmod_of_pow_eq_one (by omega) ht hpow, hd]; decide)
      (fun a ha ↦ ?_) hsum
    have ha3 := (Finset.mem_filter.mp ha).2
    exact quadraticChar_mul_sub_one_odd
      (ne_zero_of_pow_eq (by omega) ht ha3) (ne_one_of_pow_eq ht1 ha3)
  · rintro ⟨i, rfl, hcop⟩
    exact padicG_eq_zero_of_pow_div_gcd_ne_one (n := 3) (p := p) le_rfl (by omega)
      (not_dvd_three_of_gt hp3)
      (by rw [hd]; exact mt (hpow_g i).mp (Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm))
  · rintro rfl; obtain ⟨a, _, ha1, _, hG⟩ := padicG_three_one_mod_three_eq_one hp3 hp1
    rw [hG, Int.cast_eq_zero, mul_eq_zero,
      or_iff_left (mt quadraticChar_eq_zero_iff.mp (sub_ne_zero.mpr ha1))]
    have hmod4 : quadraticChar (ZMod p) (-1) = -1 ↔ p % 4 = 3 := by rw [
      quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card p,
      not_ne_iff]
    omega
/-- Direct power-exponent form of Theorem 2.3(1) when `t = (g : ZMod p) ^ i ≠ 1`. -/
theorem padicG_three_pow_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp1 : p % 3 = 1)
    {g : (ZMod p)ˣ} (hg : Subgroup.zpowers g = ⊤) (i : ℕ) (ht1 : (g : ZMod p) ^ i ≠ 1) :
    padicG 3 p ((g : ZMod p) ^ i) = 0 ↔ Nat.Coprime i 3 := by
  have ht0 : (g : ZMod p) ^ i ≠ 0 := Units.val_pow_eq_pow_val g i ▸ (g ^ i).ne_zero
  have h := (padicG_three_eq_zero_iff_of_mod_three_eq_one hp3 hp1 hg ht0).1 ht1
  refine ⟨fun hG ↦ ?_, fun hcop ↦ h.mpr ⟨i, rfl, hcop⟩⟩
  obtain ⟨j, hj, hcop⟩ := h.mp hG
  have h1 : g ^ ((j : ℤ) - (i : ℤ)) = 1 := by
    rw [zpow_sub, zpow_natCast, zpow_natCast,
      (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hj.symm) : g ^ j = g ^ i),
      mul_inv_cancel]
  have h3_dvd : (3 : ℤ) ∣ (j : ℤ) - (i : ℤ) := Int.dvd_trans
    (Int.natCast_dvd_natCast.mpr (by omega : 3 ∣ p - 1))
    (by simpa [orderOf_zmod_unit_eq_sub_one hg] using orderOf_dvd_iff_zpow_eq_one.mpr h1)
  have hdvd : 3 ∣ j ↔ 3 ∣ i := ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  exact Nat.coprime_comm.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr
    (mt hdvd.mpr (Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm)))
/-- **Theorem 2.3, part 2**: zeros of `padicG 3 p t` (`p > 3`, `p ≢ 1 [3]`,
generalizing `t ≠ 0`). -/
theorem padicG_three_eq_zero_iff_of_mod_three_ne_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    (hp1 : p % 3 ≠ 1) (t : ZMod p) : padicG 3 p t = 0 ↔ t = 0 ∨ t = 1 := by
  have : p % 3 ≠ 0 := fun h0 ↦ not_dvd_three_of_gt hp3 (hp.out.eq_one_or_self_of_dvd 3
    (Nat.dvd_of_mod_eq_zero h0) |>.elim (fun _ ↦ by omega) (fun _ ↦ by omega))
  have hd : Nat.gcd 3 (p - 1) = 1 :=
    Nat.Coprime.gcd_eq_one (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · obtain ⟨a, ha3, ha_uniq, hG⟩ := padicG_eq_quadraticChar_of_gcd_one (n := 3) le_rfl (by omega)
      (not_dvd_three_of_gt hp3) hd ht0
    rw [hG, Int.cast_eq_zero, mul_eq_zero, quadraticChar_eq_zero_iff, quadraticChar_eq_zero_iff,
      sub_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 (ne_zero_of_pow_eq (by omega) ht0 ha3))
        fun h1 ↦ .inr (by rw [← ha3, h1, one_pow]),
      fun h ↦ h.elim (fun h0 ↦ absurd h0 ht0) fun h1 ↦ .inr (ha_uniq 1 (by rw [one_pow, h1])).symm⟩
/-- Non-vanishing of `padicG 3 p t` when `p > 3`, `p ≢ 1 [MOD 3]`, and `t ≠ 0, 1`. -/
theorem padicG_three_ne_zero_of_mod_three_ne_one {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp1 : p % 3 ≠ 1) {t : ZMod p} (ht0 : t ≠ 0) (ht1 : t ≠ 1) : padicG 3 p t ≠ 0 :=
  mt (padicG_three_eq_zero_iff_of_mod_three_ne_one hp3 hp1 t).mp (not_or.mpr ⟨ht0, ht1⟩)
/-- **Corollary 2.4**: evaluation of `padicG 3 p 1` for every prime `p > 3`. -/
theorem padicG_three_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    (p % 12 = 1 → padicG 3 p 1 = 2 ∨ padicG 3 p 1 = -2) ∧ (p % 12 ≠ 1 → padicG 3 p 1 = 0) := by
  have hodd : p % 2 = 1 := hp.out.eq_two_or_odd'.resolve_left (by omega) |> Nat.odd_iff.mp
  refine ⟨fun h12 ↦ ?_, fun h12 ↦ ?_⟩
  · obtain ⟨a, _, ha1, _, hG⟩ := padicG_three_one_mod_three_eq_one hp3 (by omega)
    rw [hG, (by rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card p]; omega : quadraticChar (ZMod p) (-1) = 1)]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr ha1) with h | h <;>
      rw [h] <;> [left; right] <;> norm_num
  · by_cases hp1 : p % 3 = 1
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      exact ((padicG_three_eq_zero_iff_of_mod_three_eq_one hp3 hp1 ((Subgroup.eq_top_iff' _).mpr hg)
        (one_ne_zero' (ZMod p))).2 rfl).mpr (by omega)
    · exact (padicG_three_eq_zero_iff_of_mod_three_ne_one hp3 hp1 1).mpr (.inr rfl)
/-- **Corollary 2.5, part 1**: values of `padicG 3 p t` when `p ≡ 1 [MOD 3]`. -/
theorem padicG_three_of_mod_three_eq_one {p : ℕ} [hp : Fact p.Prime] (hp1 : p % 3 = 1)
    (t : ZMod p) : (t ^ ((p - 1) / 3) = 1 → padicG 3 p t =
        ((∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ 3 = t),
          quadraticChar (ZMod p) (a * (a - 1)) : ℤ) : ℚ_[p])) ∧
      (t ^ ((p - 1) / 3) ≠ 1 → padicG 3 p t = 0) := by
  have := hp.out.two_le; have hd : Nat.gcd 3 (p - 1) = 3 := Nat.gcd_eq_left (by omega : 3 ∣ p - 1)
  refine ⟨fun hpow ↦ ?_, fun hpow ↦ padicG_eq_zero_of_pow_div_gcd_ne_one le_rfl (by omega)
    (not_dvd_three_of_gt (by omega)) (by rw [hd]; exact hpow)⟩
  rw [padicG_eq_sum_of_pow_div_gcd le_rfl (by omega) (not_dvd_three_of_gt (by omega))
    (by rw [hd]; exact hpow)]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ (map_mul (quadraticChar (ZMod p)) a (a - 1)).symm
/-- **Corollary 2.5, part 2**: value of `padicG 3 p t` for `p ≡ 2 [MOD 3]`. -/
theorem padicG_three_of_mod_three_eq_two {p : ℕ} [hp : Fact p.Prime] (hp2_mod : p % 3 = 2)
    {t : ZMod p} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    padicG 3 p t = ((quadraticChar (ZMod p) (t ^ ((2 * p - 1) / 3)) *
      quadraticChar (ZMod p) (t ^ ((2 * p - 1) / 3) - 1) : ℤ) : ℚ_[p]) := by
  have := hp.out.two_le; have hp2 : p ≠ 2 := prime_ne_two_of_ne_zero_one ht0 ht1
  have hd : Nat.gcd 3 (p - 1) = 1 :=
    Nat.Coprime.gcd_eq_one (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
  obtain ⟨a, _, ha_uniq, hG⟩ := padicG_eq_quadraticChar_of_gcd_one (n := 3) le_rfl hp2
    (not_dvd_three_of_gt (by omega)) hd ht0
  rw [ha_uniq (t ^ ((2 * p - 1) / 3)) (by
    rw [← pow_mul, Nat.div_mul_cancel (by omega : 3 ∣ 2 * p - 1),
      show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_add, mul_comm 2 (p - 1), pow_mul,
      ZMod.pow_card_sub_one_eq_one ht0, one_pow, one_mul, pow_one])]
  exact hG
/-- **Corollary 2.6, part 1 (`t ≠ 1`)**: vanishing when the sum vanishes. -/
theorem padicG_eq_zero_of_even_ne_one {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) {t : ZMod p} (htpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1)
    (hsum : ∑ a ∈ Finset.univ.filter (fun a : ZMod p ↦ a ^ n = t),
      quadraticChar (ZMod p) (a * (a - 1)) = 0) : padicG n p t = 0 := by
  rw [padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd htpow]
  simpa only [← map_mul (quadraticChar (ZMod p)), Int.cast_eq_zero] using hsum
/-- **Corollary 2.6, part 1 (`t = 1`)**: `padicG n p 1 ≠ 0` when `n` is even. -/
theorem padicG_one_ne_zero_of_even {n p : ℕ} [hp : Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (hneven : Even n) : padicG n p 1 ≠ 0 := by
  rw [padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd (one_pow _)]
  set S := Finset.univ.filter (fun a : ZMod p ↦ a ^ n = 1)
  have h1S : (1 : ZMod p) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow n⟩
  rcases even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp hneven)
    (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one))) with ⟨k, hk⟩
  have := Nat.gcd_pos_of_pos_left (p - 1) (by omega : 0 < n)
  rw [← Finset.add_sum_erase S _ h1S, sub_self, quadraticChar_zero, mul_zero, zero_add,
    Int.cast_ne_zero]
  refine odd_sum_ne_zero (by
    rw [Finset.card_erase_of_mem h1S, card_filter_pow_eq_zmod_of_pow_eq_one (by omega) one_ne_zero
      (one_pow _)]; exact ⟨k - 1, by omega⟩) fun a ha ↦ ?_
  have ha_mem := Finset.mem_erase.mp ha
  exact quadraticChar_mul_sub_one_odd
    (ne_zero_of_pow_eq (by omega) one_ne_zero (Finset.mem_filter.mp ha_mem.2).2) ha_mem.1
/-- **Corollary 2.6, part 2 (`t ≠ 1`)**: `padicG n p t ≠ 0` when `n` is odd. -/
theorem padicG_ne_zero_of_odd_ne_one {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (hnodd : Odd n) {t : ZMod p} (ht1 : t ≠ 1)
    (htpow : t ^ ((p - 1) / Nat.gcd n (p - 1)) = 1) : padicG n p t ≠ 0 := by
  have ht0 := ne_zero_of_pow_div_gcd_eq_one (by omega) htpow
  rw [padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd htpow, Int.cast_ne_zero]
  refine odd_sum_ne_zero (by
    rw [card_filter_pow_eq_zmod_of_pow_eq_one (by omega) ht0 htpow]
    exact hnodd.of_dvd_nat (Nat.gcd_dvd_left n (p - 1))) fun a ha ↦ ?_
  have ha_pow := (Finset.mem_filter.mp ha).2
  exact quadraticChar_mul_sub_one_odd
    (ne_zero_of_pow_eq (by omega) ht0 ha_pow) (ne_one_of_pow_eq ht1 ha_pow)
/-- **Corollary 2.6, part 2 (`t = 1`)**: vanishing when the erased sum is `0`. -/
theorem padicG_one_eq_zero_of_odd {n p : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hp2 : p ≠ 2)
    (hndvd : ¬ p ∣ n) (hsum : ∑ a ∈ (Finset.univ.filter (fun a : ZMod p ↦ a ^ n = 1)).erase 1,
      quadraticChar (ZMod p) (a * (a - 1)) = 0) : padicG n p 1 = 0 := by
  rw [padicG_eq_sum_of_pow_div_gcd hn hp2 hndvd (one_pow _),
    ← Finset.add_sum_erase (Finset.univ.filter (fun a : ZMod p ↦ a ^ n = 1)) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow n⟩),
    sub_self, quadraticChar_zero, mul_zero, zero_add,
    Finset.sum_congr rfl fun a _ ↦ (map_mul (quadraticChar (ZMod p)) a (a - 1)).symm,
    hsum, Int.cast_zero]
/-- **Corollary 2.7, part 1**: for odd `n ≥ 3`, infinitely many primes `p > 2`
satisfy `Nat.Coprime n (p * (p - 1))` and `padicG n p 1 = 0`. -/
theorem infinite_primes_padicG_one_eq_zero_of_odd {n : ℕ} (hn : 3 ≤ n) (hnodd : Odd n) :
    {p : ℕ | p.Prime ∧ 2 < p ∧ Nat.Coprime n (p * (p - 1)) ∧
      ∀ [Fact p.Prime], padicG n p 1 = 0}.Infinite := by
  have hcop : Nat.Coprime (n + 2) (2 * n) := (Nat.coprime_two_right.mpr
    (hnodd.add_even even_two)).mul_right (by
      rw [Nat.Coprime, Nat.add_comm, Nat.gcd_add_self_left, Nat.gcd_comm]
      exact Nat.coprime_two_right.mpr hnodd)
  refine (Nat.infinite_setOfPred_prime_and_modEq (q := 2 * n) (a := n + 2) (by omega) hcop).mono
    (by
      rintro p ⟨hp, hmod⟩
      have hp_odd : p % 2 = 1 :=
        Eq.trans (hmod.of_dvd (dvd_mul_right 2 n)) (Nat.odd_iff.mp (hnodd.add_even even_two))
      have hpm : p % n = 2 := by
        rw [hmod.of_dvd (dvd_mul_left n 2), Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hcop_np : Nat.Coprime n p := by
        rw [Nat.Coprime, Nat.gcd_rec, hpm]; exact (Nat.coprime_two_right.mpr hnodd).symm
      have hcop_np1 : Nat.Coprime n (p - 1) := by
        have : p = n * (p / n) + 2 := by conv_lhs => rw [← Nat.div_add_mod p n, hpm]
        rw [Nat.Coprime, Nat.gcd_comm, show p - 1 = n * (p / n) + 1 by omega,
          Nat.gcd_mul_left_add_left]; simp
      refine ⟨hp, by have := hp.two_le; omega, hcop_np.mul_right hcop_np1, fun [Fact p.Prime] ↦ ?_⟩
      obtain ⟨_, _, ha_uniq, hG⟩ := padicG_eq_quadraticChar_of_gcd_one hn (by omega : p ≠ 2)
        (fun hd ↦ hp.ne_one (Nat.dvd_one.mp (hcop_np.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)))
        hcop_np1.gcd_eq_one (one_ne_zero' (ZMod p))
      rw [hG, ← ha_uniq 1 (one_pow n), sub_self, quadraticChar_zero, mul_zero, Int.cast_zero])
/-- **Corollary 2.7, part 2**: single-term evaluation of `padicG n p t` when
`n ≥ 3` and `Nat.Coprime n (p * (p - 1))` (`Odd n` follows from `p ≠ 2` and `hcop`). -/
theorem padicG_of_odd_coprime {n p : ℕ} [hp : Fact p.Prime] (hn : 3 ≤ n)
    (hcop : Nat.Coprime n (p * (p - 1))) {t : ZMod p} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ∃ a : ZMod p, a ^ n = t ∧ (∀ b : ZMod p, b ^ n = t → b = a) ∧
      padicG n p t = (quadraticChar (ZMod p) (a / (a - 1)) : ℚ_[p]) ∧ padicG n p t ≠ 0 := by
  have hndvd : ¬ p ∣ n := fun hd ↦ hp.out.ne_one (Nat.dvd_one.mp
    ((hcop.coprime_dvd_right (dvd_mul_right p (p - 1))).gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl))
  obtain ⟨a, ha_pow, ha_uniq, hG⟩ := padicG_eq_quadraticChar_of_gcd_one hn
    (prime_ne_two_of_ne_zero_one ht0 ht1) hndvd
    (hcop.coprime_dvd_right (dvd_mul_left (p - 1) p)).gcd_eq_one ht0
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_pow_eq ht1 ha_pow)
  have hdiv_char : quadraticChar (ZMod p) (a / (a - 1)) =
      quadraticChar (ZMod p) a * quadraticChar (ZMod p) (a - 1) := by
    rw [show a / (a - 1) = a * (a - 1) * ((a - 1)⁻¹ ^ 2) by field_simp [ha1'], map_mul, map_mul,
      quadraticChar_sq_one' (inv_ne_zero ha1'), mul_one]
  rw [← hdiv_char] at hG; refine ⟨a, ha_pow, ha_uniq, hG, ?_⟩
  rw [hG, ne_eq, Int.cast_eq_zero, quadraticChar_eq_zero_iff]
  exact div_ne_zero (ne_zero_of_pow_eq (by omega) ht0 ha_pow) ha1'
/-- **Corollary 2.8**: for even `n ≥ 4`, infinitely many primes `p ≡ 3 [MOD 4]`
with `¬ p ∣ n` satisfy `padicG n p (-1) = 0`. -/
theorem infinite_primes_padicG_neg_one_eq_zero_of_even {n : ℕ} (hn : 4 ≤ n) (hneven : Even n) :
    {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ n ∧ ∀ [Fact p.Prime], padicG n p (-1) = 0}.Infinite := by
  refine ((Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)).sdiff
    (Set.finite_le_nat n)).mono (by
    rintro p ⟨⟨hp, hp4_mod⟩, hnle⟩
    have hp4 : p % 4 = 3 := hp4_mod
    have hndvd : ¬ p ∣ n := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; have := Nat.lt_of_not_ge hnle; omega
    refine ⟨hp, hp4, hndvd, fun [Fact p.Prime] ↦ ?_⟩
    have hq_odd : Odd ((p - 1) / Nat.gcd n (p - 1)) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; intro hq2
      obtain ⟨m, hm⟩ : 4 ∣ p - 1 := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right n (p - 1))]
        exact mul_dvd_mul (Nat.dvd_gcd (even_iff_two_dvd.mp hneven) ⟨(p - 1) / 2, by omega⟩) hq2
      omega
    exact padicG_eq_zero_of_pow_div_gcd_ne_one (by omega) (by omega) hndvd (by
      rw [hq_odd.neg_one_pow]; exact fun h1 ↦ by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp
          (by linear_combination -h1)); omega))
/-- **Corollary 2.9**: complete evaluation of `padicG (p - 1) p t` (`p ≥ 3`). -/
theorem padicG_prime_sub_one_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    (∀ t : ZMod p, t ≠ 1 → padicG (p - 1) p t = 0) ∧ padicG (p - 1) p 1 = -1 := by
  have hn_pos : 0 < p - 1 := by omega
  have hndvd : ¬ p ∣ p - 1 := fun hd ↦ by have := Nat.le_of_dvd hn_pos hd; omega
  refine ⟨fun t ht1 ↦ ?_, ?_⟩
  · rw [padicG_eq_ite_of_pos hn_pos (by omega) hndvd, Nat.gcd_self, Nat.div_self hn_pos, pow_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht1]
  · have hsum := padicG_eq_ite_of_pos hn_pos (by omega) hndvd 1
    rw [one_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hsum
    set φ : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
    have hsub : Finset.univ.filter (fun a : ZMod p ↦ a ^ (p - 1) = 1) = Finset.univ.erase 0 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun ha ↦ ⟨fun h0' ↦ by rw [h0', zero_pow hn_pos.ne'] at ha; exact zero_ne_one ha,
        trivial⟩, fun ⟨ha, _⟩ ↦ ZMod.pow_card_sub_one_eq_one ha⟩
    have hjac : ∑ a ∈ Finset.univ.erase (0 : ZMod p), φ a * φ (a - 1) = φ (-1) * jacobiSum φ φ := by
      rw [← zero_add (∑ a ∈ Finset.univ.erase 0, φ a * φ (a - 1)),
        ← show φ 0 * φ (0 - 1) = 0 by simp [φ],
        Finset.add_sum_erase Finset.univ (fun a : ZMod p ↦ φ a * φ (a - 1)) (Finset.mem_univ 0),
        jacobiSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show a - 1 = (-1 : ZMod p) * (1 - a) by ring, map_mul]; ring
    have hφ_sq : φ * φ = 1 := by ext u; rw [MulChar.mul_apply, ← sq,
      quadraticChar_sq_one u.ne_zero, MulChar.one_apply u.isUnit]
    rw [hsum, hsub, hjac, MulChar.jacobiSum_of_mul_eq_one hφ_sq (quadraticChar_ne_one
      (by simpa [ZMod.ringChar_zmod_n] using (by omega : p ≠ 2))), mul_neg,
      MulChar.apply_neg_one_mul_self φ, Int.cast_neg, Int.cast_one]
end MainFamilyG
section NonVacuity
/-- Joint non-vacuity witness instantiating the main `padicG` theorems (`p = 3, 5, 7, 13`). -/
theorem nonVacuity_padicG_witnesses :
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩;
      padicG 3 7 1 = 0 ∧ padicG (7 - 1) 7 1 = -1 ∧ padicG 4 7 (-1) = 0) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; padicG 3 5 1 = 0 ∧ padicG 3 5 2 = 1) ∧
    (let _ : Fact (Nat.Prime 13) := ⟨by decide⟩; padicG 3 13 1 = 2 ∨ padicG 3 13 1 = -2) ∧
    (let _ : Fact (Nat.Prime 3) := ⟨by decide⟩;
      padicG (3 - 1) 3 1 = -1 ∧ padicG (3 - 1) 3 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨(padicG_three_one (p := 7) (by decide)).2 (by decide),
      (padicG_prime_sub_one_eq (p := 7) (by decide)).2,
      padicG_eq_zero_of_pow_div_gcd_ne_one (n := 4) (p := 7) (by decide) (by decide)
        (by decide) (by decide)⟩
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5 := padicG_three_of_mod_three_eq_two (p := 5) (by decide) (t := 2) (by decide)
      (by decide)
    rw [show quadraticChar (ZMod 5) ((2 : ZMod 5) ^ ((2 * 5 - 1) / 3)) *
        quadraticChar (ZMod 5) ((2 : ZMod 5) ^ ((2 * 5 - 1) / 3) - 1) = 1 by decide,
      Int.cast_one] at h5
    exact ⟨(padicG_three_one (p := 5) (by decide)).2 (by decide), h5⟩
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩; exact (padicG_three_one (p := 13) (by decide)).1
      (by decide)
  · let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact ⟨(padicG_prime_sub_one_eq (p := 3) (by decide)).2,
      (padicG_prime_sub_one_eq (p := 3) (by decide)).1 2 (by decide)⟩
end NonVacuity
end
end Papers.arxiv_2012_11173
