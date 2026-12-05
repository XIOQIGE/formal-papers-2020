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

public import PaperLib.NumberTheory.ClassFieldTheory.AmbiguousClassFormula
public import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic
public import PaperLib.NumberTheory.TwoPowerCyclotomic.SinnottIndex
public import PaperLib.NumberTheory.TwoPowerCyclotomic.SmallClassNumber
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

import PaperLib.NumberTheory.TwoPowerCyclotomic.CircularUnits
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.NumberTheory.NumberField.ClassGroupElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Definitions and Preliminary Cyclotomic/Class-Field Setup for `arXiv:2001.00865v1`

Establishes the shared canonical carriers, cyclotomic units $\xi_{k,n}$, Hilbert norm residue
symbols, quartic residue symbols $(2/p)_4$, Washington's unit generation (Lemma 2), and Gras's
ambiguous class number formula (Lemma 3) for Chems-Eddin, *"The rank of the 2-class group of some
fields with large degree"* (`arXiv:2001.00865v1`).

- Main declarations: `KField`, `KPlus`, `LField`, `xiUnit`, `hilbertSym`, `quarticResidueTwo`,
  `lemma2_cyclotomicUnits`, `unitGroup_KField_eq_closure_of_le_five`, `lemma3_twoRank_LField`.
- Source correspondence (`main.tex`): Notations (`main.tex:102-128`), Lemma 2 (`main.tex:148-156`),
  Lemma 3 (`main.tex:168-171`).
- Formalization notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial TauCeti
open scoped NumberField

/-! ### 1. Cyclotomic and Relative Quadratic Fields -/

/-- The `2 ^ n`-th cyclotomic field `K_n = ℚ(ζ_{2^n})`. -/
abbrev KField (n : ℕ) : Type := CyclotomicField (2 ^ n) ℚ

/-- The maximal real subfield `K_n^+ = ℚ(ζ_{2^n})^+`. -/
abbrev KPlus (n : ℕ) : IntermediateField ℚ (KField n) := realCyclotomicFieldTwoPow n

/-- The extension `L_{n,d} = K_n(√d)`, defined as the splitting field of `X ^ 2 - d` over
`KField n`. -/
abbrev LField (n : ℕ) (d : ℤ) : Type :=
  Polynomial.SplittingField (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n))

/-- `LField n d` is a number field for every `n : ℕ` and `d : ℤ`. -/
theorem numberField_LField (n : ℕ) (d : ℤ) : NumberField (LField n d) := by
  have _ : CharZero (LField n d) :=
    charZero_of_injective_algebraMap (algebraMap (KField n) (LField n d)).injective
  have _ : IsScalarTower ℚ (KField n) (LField n d) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : FiniteDimensional (KField n) (LField n d) :=
    Polynomial.IsSplittingField.finiteDimensional (LField n d)
      (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n))
  have _ : FiniteDimensional ℚ (LField n d) := Module.Finite.trans (KField n) (LField n d)
  exact ⟨⟩

scoped instance instNumberField_LField (n : ℕ) (d : ℤ) : NumberField (LField n d) :=
  numberField_LField n d

/-- `KField n` is totally complex for `n ≥ 2`. -/
theorem isTotallyComplex_KField {n : ℕ} (hn : 2 ≤ n) : NumberField.IsTotallyComplex (KField n) :=
  have hlt : 2 < 2 ^ n :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  IsCyclotomicExtension.Rat.isTotallyComplex (K := KField n) (n := 2 ^ n) hlt

/-- `KField n` has no real infinite places for `n ≥ 2`. -/
theorem nrRealPlaces_KField {n : ℕ} (hn : 2 ≤ n) :
    NumberField.InfinitePlace.nrRealPlaces (KField n) = 0 := by
  let _ : NumberField.IsTotallyComplex (KField n) := isTotallyComplex_KField hn
  exact NumberField.IsTotallyComplex.nrRealPlaces_eq_zero (KField n)

/-- Every infinite place of `KField n` (`n ≥ 2`) is complex. -/
theorem isComplex_infinitePlace_KField {n : ℕ} (hn : 2 ≤ n) (w : InfinitePlace (KField n)) :
    w.IsComplex := by
  let _ : NumberField.IsTotallyComplex (KField n) := isTotallyComplex_KField hn
  exact NumberField.IsTotallyComplex.isComplex w

/-- The class number of `K_n` is odd for every `n : ℕ` (Lemma 2 prerequisite). -/
theorem odd_classNumber_KField (n : ℕ) : Odd (NumberField.classNumber (KField n)) :=
  odd_classNumber_twoPowCyclotomic n

/-- The 2-rank of `Cl(K_n)` is zero for every `n : ℕ`. -/
theorem twoRank_KField_eq_zero (n : ℕ) : ClassGroup.twoRank (𝓞 (KField n)) = 0 := by
  have hdvd : 2 ^ ClassGroup.twoRank (𝓞 (KField n)) ∣
      NumberField.classNumber (KField n) :=
    NumberField.two_pow_classGroupTwoRank_dvd_classNumber (K := KField n)
  have hodd := odd_classNumber_KField n
  by_contra hne
  have h2dvd : 2 ∣ NumberField.classNumber (KField n) :=
    dvd_trans (dvd_pow_self 2 hne) hdvd
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2dvd)) hodd

/-! ### 2. Unit Embeddings, Cyclotomic Units `ξ_{k,n}`, Hilbert Symbol, and `(2/p)_4` -/

/-- Canonical embedding of an integral unit `u : (𝓞 (KField n))ˣ` into `(KField n)ˣ`. -/
def unitToKField {n : ℕ} : (𝓞 (KField n))ˣ →* (KField n)ˣ :=
  Units.map (algebraMap (𝓞 (KField n)) (KField n) : 𝓞 (KField n) →* KField n)

@[simp] theorem coe_unitToKField {n : ℕ} (u : (𝓞 (KField n))ˣ) :
    (unitToKField u : KField n) = (u : 𝓞 (KField n)) := by
  rw [unitToKField]; rfl

lemma unitToKField_def {n : ℕ} :
    unitToKField (n := n) =
      Units.map (algebraMap (𝓞 (KField n)) (KField n) : 𝓞 (KField n) →* KField n) := by
  rw [unitToKField]

/-- Canonical embedding of a nonzero integer `d` into `(KField n)ˣ`. -/
def intUnitKField (n : ℕ) {d : ℤ} (hd : d ≠ 0) : (KField n)ˣ :=
  Units.mk0 ((d : ℤ) : KField n) (Int.cast_ne_zero.mpr hd)

@[simp] theorem coe_intUnitKField (n : ℕ) {d : ℤ} (hd : d ≠ 0) :
    (intUnitKField n hd : KField n) = (d : ℤ) := by
  rw [intUnitKField]; rfl

lemma intUnitKField_def (n : ℕ) {d : ℤ} (hd : d ≠ 0) :
    intUnitKField n hd = Units.mk0 ((d : ℤ) : KField n) (Int.cast_ne_zero.mpr hd) := by
  rw [intUnitKField]

/-- The cyclotomic unit
`ξ_{k,n} = ζ_{2^n}^((1 - k) / 2) * (1 - ζ_{2^n}^k) / (1 - ζ_{2^n})`
as a unit of `𝓞 (KField n)` for `1 ≤ n` and `Odd k` (and `1` otherwise). -/
def xiUnit (n k : ℕ) : (𝓞 (KField n))ˣ :=
  if h : 1 ≤ n ∧ Odd k then
    let hk : Nat.Coprime k (2 ^ n) := Nat.Coprime.pow_right n h.2.coprime_two_right
    (-1) ^ (k / 2 ^ n) *
      Units.map (realRingOfIntegersMapTwoPow n).toMonoidHom
        (realCyclotomicUnitTwoPow n (ZMod.unitOfCoprime k hk))
  else 1

lemma xiUnit_def (n k : ℕ) :
    xiUnit n k =
      if h : 1 ≤ n ∧ Odd k then
        let hk : Nat.Coprime k (2 ^ n) := Nat.Coprime.pow_right n h.2.coprime_two_right
        (-1) ^ (k / 2 ^ n) *
          Units.map (realRingOfIntegersMapTwoPow n).toMonoidHom
            (realCyclotomicUnitTwoPow n (ZMod.unitOfCoprime k hk))
      else 1 := by
  rw [xiUnit]

@[simp] theorem xiUnit_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk_odd : Odd k) (hk_lt : k < 2 ^ n) :
    xiUnit n k =
      Units.map (realRingOfIntegersMapTwoPow n).toMonoidHom
        (realCyclotomicUnitTwoPow n
          (ZMod.unitOfCoprime k (Nat.Coprime.pow_right n hk_odd.coprime_two_right))) := by
  simp only [xiUnit, hn, hk_odd, and_self, ↓reduceDIte, Nat.div_eq_of_lt hk_lt, pow_zero, one_mul]

/-- Defining algebraic relation for `ξ_{k,n}`:
`ξ_{k,n} * (1 - ζ_{2^n}) = ζ_{2^n}^((1 - k) / 2) * (1 - ζ_{2^n}^k)`. -/
theorem xiUnit_mul_one_sub_zeta {n k : ℕ} (hn : 1 ≤ n) (hk_odd : Odd k) :
    ((xiUnit n k : 𝓞 (KField n)) : KField n) * (1 - twoPowZeta n) =
      twoPowZeta n ^ ((1 - (k : ℤ)) / 2) * (1 - twoPowZeta n ^ k) := by
  have hk : Nat.Coprime k (2 ^ n) := Nat.Coprime.pow_right n hk_odd.coprime_two_right
  have h1 : xiUnit n k = (-1) ^ (k / 2 ^ n) *
      Units.map (realRingOfIntegersMapTwoPow n).toMonoidHom
        (realCyclotomicUnitTwoPow n (ZMod.unitOfCoprime k hk)) := by
    simp only [xiUnit, hn, hk_odd, and_self, ↓reduceDIte]
  rw [h1]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_pow, map_neg, map_one,
    coe_realRingOfIntegersMapTwoPow]
  rw [mul_assoc, realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta hn (ZMod.unitOfCoprime k hk)]
  have ha_val : ((ZMod.unitOfCoprime k hk : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)).val = k % 2 ^ n := by
    have _ : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  rw [ha_val]
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hq_def : 2 * ((k / 2 ^ n) * 2 ^ (n - 1)) + k % 2 ^ n = k := by
    calc 2 * ((k / 2 ^ n) * 2 ^ (n - 1)) + k % 2 ^ n
        = 2 ^ n * (k / 2 ^ n) + k % 2 ^ n := by rw [hpow2]; ring
      _ = k := Nat.div_add_mod k (2 ^ n)
  have hdiv2 : k / 2 = (k / 2 ^ n) * 2 ^ (n - 1) + (k % 2 ^ n) / 2 := by
    conv_lhs => rw [← hq_def]
    exact Nat.mul_add_div (by decide) ((k / 2 ^ n) * 2 ^ (n - 1)) (k % 2 ^ n)
  have hpow_z : twoPowZeta n ^ k = twoPowZeta n ^ (k % 2 ^ n) := by
    conv_lhs => rw [← Nat.div_add_mod k (2 ^ n)]
    rw [pow_add, pow_mul, twoPowZeta_pow_two_pow, one_pow, one_mul]
  have hz_half : (twoPowZeta n)⁻¹ ^ (2 ^ (n - 1)) = -1 := by
    rw [inv_pow, twoPowZeta_pow_half n hn, inv_neg, inv_one]
  have hhalf_zpow : twoPowZeta n ^ ((1 - (k : ℤ)) / 2) = (twoPowZeta n)⁻¹ ^ (k / 2) := by
    obtain ⟨m, rfl⟩ := hk_odd
    have h1m : (1 - ((2 * m + 1 : ℕ) : ℤ)) / 2 = -(m : ℤ) := by push_cast; omega
    have hkm : (2 * m + 1) / 2 = m := by omega
    rw [h1m, hkm, zpow_neg, zpow_natCast, inv_pow]
  rw [hhalf_zpow, hpow_z, hdiv2, pow_add, mul_comm (k / 2 ^ n) (2 ^ (n - 1)), pow_mul, hz_half,
    mul_assoc]

/-- Quadratic Hilbert norm residue symbol `(α, β / v)` at a finite prime `v` of `K`. -/
def hilbertSym {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β : Kˣ) : ℤˣ :=
  TauCeti.hilbertSymbol (v.unitAtFinitePlace α) (v.unitAtFinitePlace β)

lemma hilbertSym_def {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β : Kˣ) :
    hilbertSym v α β = TauCeti.hilbertSymbol (v.unitAtFinitePlace α) (v.unitAtFinitePlace β) := by
  rw [hilbertSym]

theorem hilbertSym_comm {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β : Kˣ) :
    hilbertSym v α β = hilbertSym v β α := by
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [hilbertSym, hilbertSym, TauCeti.hilbertSymbol_comm]

@[simp] theorem hilbertSym_mul_left {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α α' β : Kˣ) :
    hilbertSym v (α * α') β = hilbertSym v α β * hilbertSym v α' β := by
  rw [hilbertSym, hilbertSym, hilbertSym, map_mul, TauCeti.hilbertSymbol_mul_left_adicCompletion]

@[simp] theorem hilbertSym_mul_right {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β β' : Kˣ) :
    hilbertSym v α (β * β') = hilbertSym v α β * hilbertSym v α β' := by
  rw [hilbertSym_comm, hilbertSym_mul_left, hilbertSym_comm v β α, hilbertSym_comm v β' α]

@[simp] theorem hilbertSym_one_left {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (β : Kˣ) : hilbertSym v 1 β = 1 := by
  have _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  rw [hilbertSym, map_one]
  exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left IsSquare.one _

@[simp] theorem hilbertSym_one_right {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α : Kˣ) : hilbertSym v α 1 = 1 := by
  rw [hilbertSym_comm, hilbertSym_one_left]

@[simp] theorem hilbertSym_sq_left {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β : Kˣ) : hilbertSym v (α ^ 2) β = 1 := by
  rw [sq, hilbertSym_mul_left, Int.units_mul_self]

@[simp] theorem hilbertSym_sq_right {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (α β : Kˣ) : hilbertSym v α (β ^ 2) = 1 := by
  rw [hilbertSym_comm, hilbertSym_sq_left]

/-- Quartic residue symbol `(2 / p)_4` for primes `p ≡ 1 (mod 8)`, taking values in `ℤˣ`. -/
def quarticResidueTwo (p : ℕ) : ℤˣ :=
  @ite _ (∃ x : ZMod p, x ^ 4 = 2) (Classical.propDecidable _) 1 (-1)

lemma quarticResidueTwo_def (p : ℕ) :
    quarticResidueTwo p =
      @ite _ (∃ x : ZMod p, x ^ 4 = 2) (Classical.propDecidable _) 1 (-1) := by
  rw [quarticResidueTwo]

@[simp] theorem quarticResidueTwo_eq_one_iff (p : ℕ) :
    quarticResidueTwo p = 1 ↔ ∃ x : ZMod p, x ^ 4 = 2 := by
  rw [quarticResidueTwo]
  split_ifs with h <;> simp [h]

@[simp] theorem quarticResidueTwo_eq_neg_one_iff (p : ℕ) :
    quarticResidueTwo p = -1 ↔ ¬ ∃ x : ZMod p, x ^ 4 = 2 := by
  rw [quarticResidueTwo]
  split_ifs with h <;> simp [h]

/-- For a prime `p ≡ 1 (mod 8)`, `((quarticResidueTwo p : ℤ) : ZMod p) = (2 : ZMod p)^((p - 1)/4)`.
-/
theorem cast_quarticResidueTwo_eq_pow {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ((quarticResidueTwo p : ℤ) : ZMod p) = (2 : ZMod p) ^ ((p - 1) / 4) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    omega
  have hdvd4 : 4 ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_zmod]
    omega
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl hp8)
  have hpow2 : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact h2ne hr
    rw [hr, ← sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hr0
  have hpow4_sq : ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega, hpow2]
  have heuler := TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
    (F := ZMod p) (n := 4) hdvd4 h2ne
  rw [Nat.card_zmod] at heuler
  by_cases h4 : ∃ x : ZMod p, x ^ 4 = 2
  · rw [(quarticResidueTwo_eq_one_iff p).mpr h4, Units.val_one, Int.cast_one,
      (heuler.mp h4).symm]
  · have hne1 : (2 : ZMod p) ^ ((p - 1) / 4) ≠ 1 := mt heuler.mpr h4
    have hneg : (2 : ZMod p) ^ ((p - 1) / 4) = -1 := (sq_eq_one_iff.mp hpow4_sq).resolve_left hne1
    rw [(quarticResidueTwo_eq_neg_one_iff p).mpr h4, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, hneg]

theorem quarticResidueTwo_eq_one_iff_pow {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    quarticResidueTwo p = 1 ↔ (2 : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [← cast_quarticResidueTwo_eq_pow hp hp8]
  rcases Int.units_eq_one_or (quarticResidueTwo p) with h | h
  · rw [h]; simp only [Units.val_one, Int.cast_one]
  · rw [h]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    constructor
    · intro h0; exfalso; exact absurd h0 (by decide)
    · intro hneg
      have h2 : (2 : ZMod p) = 0 := by linear_combination -hneg
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
      omega

/-! ### 3. Lemma 2 (Cyclotomic Units) and Lemma 3 (Ambiguous Class Number Formula) -/

/-- **Lemma 2 (`main.tex:148-156`)**: Washington's cyclotomic unit generators for `K_n^+` and `K_n`
(`n ≥ 3`), and Hasse's unit index `Q(K_n) = 1`. -/
theorem lemma2_cyclotomicUnits {n : ℕ} (hn : 3 ≤ n) :
    realCyclotomicUnitSubgroup n =
      Subgroup.zpowers (-1 : (𝓞 (KPlus n))ˣ) ⊔
        Subgroup.closure
          {u | ∃ (k : ℕ) (hk : Nat.Coprime k (2 ^ n)),
            Odd k ∧ 1 < k ∧ k < 2 ^ (n - 1) ∧
              u = realCyclotomicUnitTwoPow n (ZMod.unitOfCoprime k hk)} ∧
    twoPowCircularUnitSubgroup n =
      Subgroup.zpowers (twoPowZetaUnit n) ⊔
        Subgroup.closure
          {u | ∃ k : ℕ, Odd k ∧ 1 < k ∧ k < 2 ^ (n - 1) ∧ u = xiUnit n k} ∧
    (Subgroup.zpowers (twoPowZetaUnit n) ⊔
      Subgroup.map (Units.map (realRingOfIntegersMapTwoPow n).toMonoidHom) ⊤ :
        Subgroup (𝓞 (KField n))ˣ) = ⊤ := by
  refine ⟨realCyclotomicUnitSubgroup_eq_zpowers_neg_one_sup_closure_odd_lt hn, ?_,
    hasseUnitIndex_twoPowCyclotomic_eq_one n⟩
  rw [twoPowCircularUnitSubgroup_eq_zpowers_sup_closure_odd_lt hn]
  refine congrArg (Subgroup.zpowers (twoPowZetaUnit n) ⊔ Subgroup.closure ·) ?_
  ext u
  constructor
  · rintro ⟨k, hk, hodd, hk1, hk_lt, rfl⟩
    have hk_lt_full : k < 2 ^ n :=
      lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨k, hodd, hk1, hk_lt, (xiUnit_of_lt (by omega) hodd hk_lt_full).symm⟩
  · rintro ⟨k, hodd, hk1, hk_lt, rfl⟩
    have hk_lt_full : k < 2 ^ n :=
      lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hk : Nat.Coprime k (2 ^ n) := Nat.Coprime.pow_right n hodd.coprime_two_right
    exact ⟨k, hk, hodd, hk1, hk_lt, xiUnit_of_lt (by omega) hodd hk_lt_full⟩

/-- For `n ∈ {3, 4, 5}`, `(𝓞 (KField n))ˣ` is generated by `twoPowZetaUnit n` and `xiUnit n k`
for odd `1 < k < 2 ^ (n - 1)` (Masley–Montgomery + Lemma 2, `main.tex:400-402`). -/
theorem unitGroup_KField_eq_closure_of_le_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    (⊤ : Subgroup (𝓞 (KField n))ˣ) =
      Subgroup.zpowers (twoPowZetaUnit n) ⊔
        Subgroup.closure
          {u | ∃ k : ℕ, Odd k ∧ 1 < k ∧ k < 2 ^ (n - 1) ∧ u = xiUnit n k} := by
  rw [← (lemma2_cyclotomicUnits hn3).2.1,
    twoPowCircularUnitSubgroup_eq_top_of_le_five (by omega) hn5]

/-- For an odd square-free integer `d` with `1 < |d|`, `d` is not a square in `KField n`. -/
theorem not_isSquare_intCast_KField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) : ¬ IsSquare ((d : ℤ) : KField n) := by
  rintro ⟨a, ha⟩
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hd_gt.ne'
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hd_even : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd
    obtain ⟨k, hk⟩ := hd_odd
    omega
  have ha_int : IsIntegral ℤ a := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℤ),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      eq_intCast, sq, ← ha, sub_self]
  let aO : 𝓞 (KField n) := ⟨a, ha_int⟩
  have haO_sq : aO ^ 2 = (d : 𝓞 (KField n)) := RingOfIntegers.coe_injective (by
    rw [map_pow, map_intCast]
    change a ^ 2 = (d : KField n)
    rw [sq, ← ha])
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hP_prime, hP_over⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KField n))))
  have _ : P.IsPrime := hP_prime
  have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_over
  have hp_span_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_span_ne_bot P
  have hp_ndvd_2n : ¬ p ∣ 2 ^ n := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hram : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p (KField n) P hp_ndvd_2n
  obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hp_dvd
  have hq_ndvd : ¬ (p : ℤ) ∣ q := by
    intro h
    have hsq_dvd : ((p : ℤ) * (p : ℤ)) ∣ d := by
      obtain ⟨r, rfl⟩ := h
      exact ⟨r, by rw [hq]; ring⟩
    have hunit : IsUnit (p : ℤ) := hd_sf (p : ℤ) hsq_dvd
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> exact hp.ne_one (by omega)
  have hq_notMem : (q : 𝓞 (KField n)) ∉ P := by
    intro hmem
    have hmem_Z : q ∈ P.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← P.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hmem_Z
    exact hq_ndvd hmem_Z
  have hp_mem : (p : 𝓞 (KField n)) ∈ P := by
    have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [P.over_def (Ideal.span {(p : ℤ)})] at hmem
    simpa [Ideal.mem_comap] using hmem
  have ha_mem : aO ∈ P := by
    refine hP_prime.mem_of_pow_mem 2 ?_
    rw [haO_sq, hq, Int.cast_mul, Int.cast_natCast]
    exact P.mul_mem_right _ hp_mem
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  have hsup : P ⊔ Ideal.span {(q : 𝓞 (KField n))} = ⊤ := by
    by_contra hne
    have heq := hP_max.eq_of_le hne le_sup_left
    exact hq_notMem (heq ▸ (le_sup_right : Ideal.span {(q : 𝓞 (KField n))} ≤ _)
      (Ideal.subset_span rfl))
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Submodule.mem_sup.mp (hsup ▸ (Submodule.mem_top : (1 : 𝓞 (KField n)) ∈ ⊤))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have h_id : (p : 𝓞 (KField n)) =
      (p : 𝓞 (KField n)) * y ^ 2 + (2 * y * r + (q : 𝓞 (KField n)) * r ^ 2) * aO ^ 2 := by
    rw [haO_sq, hq, Int.cast_mul, Int.cast_natCast]
    linear_combination -(p : 𝓞 (KField n)) * (y + (q : 𝓞 (KField n)) * r + 1) * hyz
  have hp_in_P2 : (p : 𝓞 (KField n)) ∈ P ^ 2 := by
    rw [h_id]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hy 2))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ha_mem 2))
  have hp_map_ne_bot :
      Ideal.map (algebraMap ℤ (𝓞 (KField n))) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast, Ne,
      Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_le : Ideal.map (algebraMap ℤ (𝓞 (KField n))) (Ideal.span {(p : ℤ)}) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, eq_intCast, Int.cast_natCast,
      Ideal.span_singleton_le_iff_mem]
    exact hp_in_P2
  have hdvd_nf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero 2 hP_ne_bot) hp_map_ne_bot).mp (Ideal.dvd_iff_le.mpr hp_le)
  have hcount := Multiset.le_iff_count.mp hdvd_nf P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span {(p : ℤ)}) P hp_map_ne_bot, hram,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hP_ne_bot hP_prime).irreducible,
    Multiset.count_nsmul, normalize_eq, Multiset.count_singleton_self] at hcount
  omega

/-- Irreducibility of `X ^ 2 - d` over `K_n` when `d` is odd square-free with `1 < |d|`. -/
theorem irreducible_X_sq_sub_KField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n)) := by
  have hnsq := not_isSquare_intCast_KField n hd_odd hd_sf hd_gt
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
  · have hdeg : (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n)).natDegree = 2 := by
      compute_degree!
    rw [hdeg]
    decide
  · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hnsq ⟨r, by simpa [sq] using hr.symm⟩

private lemma neg_one_primitiveRoot_two (n : ℕ) :
    (primitiveRoots 2 (KField n)).Nonempty := by
  refine ⟨-1, (mem_primitiveRoots (by decide)).mpr ((IsPrimitiveRoot.iff_def (-1) 2).mpr ?_)⟩
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have hpow : (-1 : KField n) ^ l = -1 := by
      rw [← Nat.div_add_mod l 2, h1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hl] at hpow
    exact (by norm_num : (1 : KField n) ≠ -1) hpow

/-- For odd square-free `d` with `1 < |d|`, `[L_{n,d} : K_n] = 2`, `L_{n,d}/K_n` is Galois,
and `Gal(L_{n,d}/K_n)` is cyclic. -/
theorem finrank_LField_eq_two (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) : Module.finrank (KField n) (LField n d) = 2 :=
  _root_.finrank_of_isSplittingField_X_pow_sub_C (neg_one_primitiveRoot_two n)
    (irreducible_X_sq_sub_KField n hd_odd hd_sf hd_gt) (LField n d)

theorem isGalois_LField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) : IsGalois (KField n) (LField n d) :=
  _root_.isGalois_of_isSplittingField_X_pow_sub_C (neg_one_primitiveRoot_two n)
    (irreducible_X_sq_sub_KField n hd_odd hd_sf hd_gt) (LField n d)

theorem isCyclic_LField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) :
    let _ : IsGalois (KField n) (LField n d) := isGalois_LField n hd_odd hd_sf hd_gt
    IsCyclic Gal(LField n d / KField n) :=
  _root_.isCyclic_of_isSplittingField_X_pow_sub_C (neg_one_primitiveRoot_two n)
    (irreducible_X_sq_sub_KField n hd_odd hd_sf hd_gt) (LField n d)

/-- `LField n d` contains a square root `θ` of `d`. -/
theorem exists_sq_eq_intCast_LField (n : ℕ) (d : ℤ) :
    ∃ θ : LField n d, θ ^ 2 = algebraMap (KField n) (LField n d) ((d : ℤ) : KField n) := by
  have hsp := Polynomial.IsSplittingField.splits (LField n d)
    (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n))
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n)).natDegree = 2 := by
    compute_degree!
  have hdeg_ne :
      ((Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n)).map
        (algebraMap (KField n) (LField n d))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (KField n) (LField n d)).injective,
      Polynomial.degree_eq_natDegree (fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hdeg
        exact absurd hdeg (by decide)),
      hdeg]
    decide
  refine ⟨Polynomial.rootOfSplits hsp hdeg_ne, ?_⟩
  have hev := Polynomial.eval_rootOfSplits hsp hdeg_ne
  simpa only [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] using hev

/-- When `n ≥ 2` and `d = 1` or `d = -1`, `X ^ 2 - d` splits over `K_n`, so
`[L_{n,d} : K_n] = 1` and `twoRank (𝓞 (L_{n,d})) = 0`. -/
theorem twoRank_LField_eq_zero_of_abs_eq_one {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd : d = 1 ∨ d = -1) : ClassGroup.twoRank (𝓞 (LField n d)) = 0 := by
  have htop_bot : (⊤ : Subalgebra (KField n) (LField n d)) = ⊥ := by
    rw [eq_bot_iff, ← Polynomial.SplittingField.adjoin_rootSet (f :=
      Polynomial.X ^ 2 - Polynomial.C ((d : ℤ) : KField n))]
    rw [Algebra.adjoin_le_iff]
    intro x hx
    rw [Polynomial.mem_rootSet] at hx
    have hx2 : x ^ 2 = algebraMap (KField n) (LField n d) ((d : ℤ) : KField n) := by
      simpa [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C,
        sub_eq_zero] using hx.2
    rcases hd with h1 | hm1
    · have hx1 : x = 1 ∨ x = -1 := sq_eq_one_iff.mp (by simpa [h1] using hx2)
      rcases hx1 with rfl | rfl
      · exact one_mem _
      · exact neg_mem (one_mem _)
    · let i : KField n := twoPowZeta n ^ (2 ^ (n - 2))
      have hi2 : i ^ 2 = -1 := by
        have hmul : 2 ^ (n - 2) * 2 = 2 ^ (n - 1) := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        rw [← pow_mul, hmul, twoPowZeta_pow_half n (by omega)]
      have hdiff : (x - algebraMap (KField n) (LField n d) i) *
          (x + algebraMap (KField n) (LField n d) i) = 0 := by
        have h1 : algebraMap (KField n) (LField n d) i ^ 2 = -1 := by
          rw [← map_pow, hi2, map_neg, map_one]
        have h2 : x ^ 2 = -1 := by simpa [hm1] using hx2
        linear_combination h2 - h1
      rcases mul_eq_zero.mp hdiff with h | h
      · rw [sub_eq_zero.mp h]; exact Subalgebra.algebraMap_mem _ i
      · rw [eq_neg_of_add_eq_zero_left h]
        exact neg_mem (Subalgebra.algebraMap_mem _ i)
  have hsurj : Function.Surjective (algebraMap (KField n) (LField n d)) := fun x ↦ by
    have hx : x ∈ (⊥ : Subalgebra (KField n) (LField n d)) := htop_bot ▸ (trivial : x ∈ (⊤ : _))
    exact Algebra.mem_bot.mp hx
  have e : KField n ≃ₐ[KField n] LField n d :=
    AlgEquiv.ofBijective (Algebra.ofId (KField n) (LField n d)) ⟨RingHom.injective _, hsurj⟩
  have heq := ClassGroup.twoRank_eq_of_mulEquiv
    (R := 𝓞 (KField n)) (S := 𝓞 (LField n d))
    (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv))
  rw [← heq, twoRank_KField_eq_zero]

/-- **Lemma 3 (`main.tex:168-171`)**: Ambiguous class number formula specialized to
`L_{n,d} / K_n` (`d` odd square-free, `1 < |d|`). -/
theorem lemma3_twoRank_LField (n : ℕ) {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd_gt : 1 < d.natAbs) {e : ℕ}
    (he : (NumberField.normUnitsSubgroup (KField n) (LField n d)).index = 2 ^ e) :
    ClassGroup.twoRank (𝓞 (LField n d)) =
      NumberField.ramifiedPlaceCount (KField n) (LField n d) - 1 - e :=
  NumberField.twoRank_eq_sub_one_sub_of_quadratic
    (finrank_LField_eq_two n hd_odd hd_sf hd_gt) (odd_classNumber_KField n) he

/-- The index `(E_{K_n} : E_{K_n} ∩ N(L_{n,d}^*))` is a power of `2` for odd square-free
`d` with `1 < |d|`. -/
theorem exists_normUnitsSubgroup_index_eq_two_pow (n : ℕ) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs) :
    ∃ e : ℕ, (NumberField.normUnitsSubgroup (KField n) (LField n d)).index = 2 ^ e := by
  have hmul := NumberField.two_pow_twoRank_mul_index_normUnits_eq_two_pow_of_quadratic
    (finrank_LField_eq_two n hd_odd hd_sf hd_gt) (odd_classNumber_KField n)
  have hdvd : (NumberField.normUnitsSubgroup (KField n) (LField n d)).index ∣
      2 ^ (NumberField.ramifiedPlaceCount (KField n) (LField n d) - 1) :=
    ⟨_, by rw [mul_comm, hmul]⟩
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨e, he⟩

end Papers.arxiv_2001_00865

end
