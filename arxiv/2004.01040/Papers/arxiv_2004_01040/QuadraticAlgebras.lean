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

public import Papers.arxiv_2004_01040.DihedralExistence
public import Papers.arxiv_2004_01040.Preliminaries
public import Papers.arxiv_2004_01040.RatDiscriminants

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# Division and Splitting Criteria for Quaternion Algebras over Quadratic Number Fields

This module formalizes Propositions 2.6, 2.7, and 2.8 and the complete prime-pair classification
of `ℍ[K, p, q]` over quadratic number fields `K = ℚ(√d)` from Section 2 of Vincenzo Acciaro, Diana
Savin, Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some extensions of
quadratic number fields"* (`arXiv:2004.01040v1`), under standard Lean axioms.

## Main declarations

* **Rational-to-quadratic local-global bridge**:
  `isDivisionQuaternion_quadratic_natCast_iff_exists_prime_dvd_ratReducedDiscr`,
  `isSplitQuaternion_quadratic_natCast_iff_forall_prime_dvd_ratReducedDiscr`,
  `isDivisionQuaternion_quadratic_natCast_iff_of_ratReducedDiscr_eq_mul`.
* **Quadratic prime-splitting dictionary**:
  `ncard_primesOver_eq_two_iff_legendreSym_discr`,
  `ncard_primesOver_two_eq_two_iff_discr_mod_eight`,
  `discr_mod_eight_eq_one_iff_mod_eight_eq_one`,
  `ncard_primesOver_two_eq_two_iff_mod_eight_eq_one`.
* **Quadratic division/splitting criteria and complete classifications**:
  `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff`,
  `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff`,
  `ratReducedDiscr_prime_self_of_mod_four_eq_three`,
  `isDivisionQuaternion_quadratic_odd_primes_iff`,
  `isDivisionQuaternion_quadratic_primes_iff`, and their direct specializations to
  `QuadraticAlgebra ℚ (d : ℚ) 0`.

## Source correspondence

* Section 2, Proposition 2.6 (, `main.tex`, lines 398–402):
  `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff`,
  `isSplitQuaternion_quadratic_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_one_iff`.
* Section 2, Proposition 2.7 (, `main.tex`, lines 411–415) and the
  `p ≡ 5 (mod 8)` companion: `isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff`,
  `isDivisionQuaternion_quadraticAlgebra_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_quadraticAlgebra_prime_two_of_mod_eight_eq_five_iff`.
* Section 2, Proposition 2.8 (, `main.tex`, lines 424–429):
  `isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff`,
  `isSplitQuaternion_quadratic_primes_of_mod_four_eq_three_iff`,
  `isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_three_iff`.

## Formalization Notes

None (the standard quadratic-field normalization that `d ≠ 1` is squarefree is stated explicitly
in Propositions 2.7 and 2.8 via `Squarefree d` and `d ≠ 1`).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdicCompletionExtension

namespace Papers.arxiv_2004_01040

/-! ### 1. Rational-to-Quadratic Local-Global Division Criterion -/

section LocalGlobalQuadratic

private lemma exists_not_two_dvd_iff_card_eq_two {α : Type*} [Fintype α] {f : α → ℕ}
    (hpos : ∀ x : α, 1 ≤ f x) (hsum : ∑ x : α, f x = 2) :
    (∃ x : α, ¬ 2 ∣ f x) ↔ Fintype.card α = 2 := by
  have hle : Fintype.card α ≤ 2 := hsum ▸ by
    simpa using (Finset.sum_le_sum fun x _ ↦ hpos x : ∑ _x : α, 1 ≤ ∑ x : α, f x)
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · have hfx_le : f x ≤ 2 :=
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have hfx_eq : f x = 1 := by have := hpos x; omega
    have hpos_card : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
    have hne1 : Fintype.card α ≠ 1 := fun h1 ↦ by
      have _ : Unique α := (Fintype.card_eq_one_iff_nonempty_unique.mp h1).some
      have hs : ∑ y : α, f y = f x := Finset.sum_eq_single x
        (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
        (fun hx' ↦ absurd (Finset.mem_univ x) hx')
      omega
    omega
  · have hall : ∀ y : α, f y = 1 := fun y ↦
      (((Finset.sum_eq_sum_iff_of_le fun z _ ↦ hpos z).mp
        (by simp [hcard, hsum])) y (Finset.mem_univ y)).symm
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    exact ⟨x, by rw [hall x]; decide⟩

private lemma natCard_liesOver_eq_ncard_primesOver_span {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} =
      (Ideal.primesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) (𝓞 K)).ncard := by
  let e := HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v
  have hfin : (v.asIdeal.primesOver (𝓞 K)).Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  have hcard : Nat.card {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} =
      (v.asIdeal.primesOver (𝓞 K)).ncard := by
    let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := hfin.fintype
    rw [Nat.card_congr e, Nat.card_eq_fintype_card,
      Set.ncard_eq_toFinset_card' _, Set.toFinset_card]
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) v
  have hlo1 : w.asIdeal.LiesOver v.asIdeal := hw ▸ HeightOneSpectrum.liesOver_under (𝓞 ℚ) (𝓞 K) w
  have hlo2 : w.asIdeal.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
    @Rat.HeightOneSpectrum.liesOver_span_absNorm v (𝓞 K) _ _ w.asIdeal hlo1
  have hunder : w.asIdeal.under (𝓞 ℚ) = v.asIdeal := by
    rw [← HeightOneSpectrum.under_asIdeal (𝓞 ℚ) w, hw]
  have hset : v.asIdeal.primesOver (𝓞 K) =
      (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 K) :=
    hunder ▸ @Ideal.primesOver_under_ringOfIntegers_rat_eq (𝓞 K) _ _ (𝓞 K) _ _
      (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) w.asIdeal hlo2
  rw [hcard, hset]

private lemma exists_liesOver_not_two_dvd_finrank_iff {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (∃ (w : HeightOneSpectrum (𝓞 K)) (_ : w.asIdeal.LiesOver v.asIdeal),
      ¬ 2 ∣ Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K)) ↔
      (Ideal.primesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 := by
  let _ : Fintype {w' : HeightOneSpectrum (𝓞 K) // w'.asIdeal.LiesOver v.asIdeal} :=
    Fintype.ofFinite _
  have hsum : ∑ w' : {w' : HeightOneSpectrum (𝓞 K) // w'.asIdeal.LiesOver v.asIdeal},
      Module.finrank (v.adicCompletion ℚ) (w'.1.adicCompletion K) = 2 := by
    rw [v.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K) (L := K), hK]
  rw [← natCard_liesOver_eq_ncard_primesOver_span v, Nat.card_eq_fintype_card,
    ← exists_not_two_dvd_iff_card_eq_two (fun _ ↦ Nat.one_le_of_lt Module.finrank_pos) hsum]
  exact ⟨fun ⟨w, hw, hndvd⟩ ↦ ⟨⟨w, hw⟩, hndvd⟩, fun ⟨⟨w, hw⟩, hndvd⟩ ↦ ⟨w, hw, hndvd⟩⟩

private lemma isRamifiedAtFinitePlace_quadratic_iff {K : Type} [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] :
    IsRamifiedAtFinitePlace K (m : K) (n : K) w ↔
      IsRamifiedAtFinitePlace ℚ (m : ℚ) (n : ℚ) v ∧
        ¬ 2 ∣ Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have _ : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have _ : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
  let _ : Invertible (2 : v.adicCompletion ℚ) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : w.adicCompletion K) := invertibleOfNonzero two_ne_zero
  let av : (v.adicCompletion ℚ)ˣ := Units.mk0 (m : v.adicCompletion ℚ) (Nat.cast_ne_zero.mpr hm)
  let bv : (v.adicCompletion ℚ)ˣ := Units.mk0 (n : v.adicCompletion ℚ) (Nat.cast_ne_zero.mpr hn)
  let aw : (w.adicCompletion K)ˣ := Units.mk0 (m : w.adicCompletion K) (Nat.cast_ne_zero.mpr hm)
  let bw : (w.adicCompletion K)ˣ := Units.mk0 (n : w.adicCompletion K) (Nat.cast_ne_zero.mpr hn)
  have hbc : TauCeti.BrauerGroup.baseChange (v.adicCompletion ℚ) (w.adicCompletion K)
      (TauCeti.BrauerGroup.quaternionClass av bv) = TauCeti.BrauerGroup.quaternionClass aw bw := by
    rw [TauCeti.BrauerGroup.baseChange_quaternionClass]
    congr 1 <;> ext <;> simp [av, bv, aw, bw]
  have hw_ram : IsRamifiedAtFinitePlace K (m : K) (n : K) w ↔
      TauCeti.BrauerGroup.quaternionClass aw bw ≠ 1 := by
    rw [isRamifiedAtFinitePlace_iff_not_isSplitQuaternion hmK hnK w, isSplitQuaternion_iff,
      ne_eq, TauCeti.BrauerGroup.quaternionClass_eq_one_iff, map_natCast, map_natCast]
    rfl
  have hv_ram : IsRamifiedAtFinitePlace ℚ (m : ℚ) (n : ℚ) v ↔
      TauCeti.BrauerGroup.quaternionClass av bv ≠ 1 := by
    rw [isRamifiedAtFinitePlace_iff_not_isSplitQuaternion hmQ hnQ v, isSplitQuaternion_iff,
      ne_eq, TauCeti.BrauerGroup.quaternionClass_eq_one_iff, map_natCast, map_natCast]
    rfl
  rw [hw_ram, hv_ram, ← hbc, ne_eq,
    TauCeti.BrauerGroup.baseChange_eq_one_iff_index_dvd_finrank
      (v.adicCompletion ℚ) (w.adicCompletion K)]
  by_cases hx : TauCeti.BrauerGroup.quaternionClass av bv = 1
  · rw [TauCeti.BrauerGroup.index_eq_orderOf_of_isNonarchimedeanLocalField, hx, orderOf_one]
    simp
  · have hord : _root_.orderOf (TauCeti.BrauerGroup.quaternionClass av bv) = 2 :=
      orderOf_eq_prime (TauCeti.BrauerGroup.quaternionClass_sq av bv) hx
    rw [TauCeti.BrauerGroup.index_eq_orderOf_of_isNonarchimedeanLocalField, hord]
    simp [hx]

private lemma isDivisionQuaternion_quadratic_natCast_iff_zero {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsDivisionQuaternion K (m : K) (n : K) ↔
      ∃ r : ℕ, r.Prime ∧ r ∣ ratReducedDiscr (m : ℚ) (n : ℚ) ∧
        (Ideal.primesOver (Ideal.span {(r : ℤ)}) (𝓞 K)).ncard = 2 := by
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [isDivisionQuaternion_iff_not_isSplitQuaternion hchar hmK hnK,
    isSplitQuaternion_natCast_iff_reducedDiscrIdeal_eq_one hm hn,
    reducedDiscrIdeal_eq_one_iff hmK hnK, not_forall]
  simp only [not_not]
  let eqv := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  constructor
  · rintro ⟨w, hw⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    have _ : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.liesOver_under (𝓞 ℚ) (𝓞 K) w
    obtain ⟨hv_ram, hndvd⟩ := (isRamifiedAtFinitePlace_quadratic_iff hm hn v w).mp hw
    let r : ℕ := Ideal.absNorm v.asIdeal
    have hr : r.Prime := by
      simpa [r, Rat.HeightOneSpectrum.absNorm_asIdeal] using
        Rat.HeightOneSpectrum.prime_natGenerator v
    let rp : Nat.Primes := ⟨r, hr⟩
    have hv_eq : eqv.symm rp = v := eqv.injective
      ((eqv.apply_symm_apply rp).trans (Subtype.ext (Rat.HeightOneSpectrum.absNorm_asIdeal v)))
    have hdvd : r ∣ ratReducedDiscr (m : ℚ) (n : ℚ) := by
      rw [prime_dvd_ratReducedDiscr_iff_isRamified hmQ hnQ hr, hv_eq]; exact hv_ram
    exact ⟨r, hr, hdvd, (exists_liesOver_not_two_dvd_finrank_iff hK v).mp ⟨w, inferInstance, hndvd⟩⟩
  · rintro ⟨r, hr, hdvd, hncard⟩
    let rp : Nat.Primes := ⟨r, hr⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := eqv.symm rp
    have hv_ram : IsRamifiedAtFinitePlace ℚ (m : ℚ) (n : ℚ) v :=
      (prime_dvd_ratReducedDiscr_iff_isRamified hmQ hnQ hr).mp hdvd
    have hnorm : Ideal.absNorm v.asIdeal = r :=
      (Rat.HeightOneSpectrum.absNorm_asIdeal v).trans
        (congrArg Subtype.val (eqv.apply_symm_apply rp))
    obtain ⟨w, hw_lies, hndvd⟩ :=
      (exists_liesOver_not_two_dvd_finrank_iff hK v).mpr (hnorm ▸ hncard)
    have _ : w.asIdeal.LiesOver v.asIdeal := hw_lies
    exact ⟨w, (isRamifiedAtFinitePlace_quadratic_iff hm hn v w).mpr ⟨hv_ram, hndvd⟩⟩

private lemma isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion
    {K : Type*} [Field K] [NumberField K] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsSplitQuaternion K (m : K) (n : K) ↔ ¬ IsDivisionQuaternion K (m : K) (n : K) := by
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq_zero]; decide
  exact isSplitQuaternion_iff_not_isDivisionQuaternion hchar
    (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)

/-- **Rational-to-quadratic local-global division criterion.** For any quadratic number field `K`
(`[K : ℚ] = 2`) and nonzero natural numbers `m, n : ℕ`, the quaternion algebra `ℍ[K, m, n]` is a
division algebra if and only if some rational prime `r` dividing `ratReducedDiscr m n` splits
completely in `K`. -/
theorem isDivisionQuaternion_quadratic_natCast_iff_exists_prime_dvd_ratReducedDiscr
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsDivisionQuaternion K (m : K) (n : K) ↔
      ∃ r : ℕ, r.Prime ∧ r ∣ ratReducedDiscr (m : ℚ) (n : ℚ) ∧
        (Ideal.primesOver (Ideal.span {(r : ℤ)}) (𝓞 K)).ncard = 2 := by
  have _ : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have _ : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  let eAlg : Shrink.{0} K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := e) fun q ↦ by simp
  have hK₀ : Module.finrank ℚ (Shrink.{0} K) = 2 := by rw [eAlg.toLinearEquiv.finrank_eq, hK]
  have hdiv_iff : IsDivisionQuaternion K (m : K) (n : K) ↔
      IsDivisionQuaternion (Shrink.{0} K) (m : Shrink.{0} K) (n : Shrink.{0} K) := by
    rw [← not_iff_not, ← isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion hm hn,
      ← isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion hm hn]
    exact ⟨fun h ↦ by simpa only [map_natCast] using h.map e.symm.toRingHom,
      fun h ↦ by simpa only [map_natCast] using h.map e.toRingHom⟩
  have hdiscr : NumberField.discr (Shrink.{0} K) = NumberField.discr K :=
    NumberField.discr_eq_discr_of_algEquiv (Shrink.{0} K) eAlg
  rw [hdiv_iff, isDivisionQuaternion_quadratic_natCast_iff_zero hK₀ hm hn]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
  have _ : Fact r.Prime := ⟨hr⟩
  rw [← TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK₀ r,
    ← TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK r]
  have hval :
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr (Shrink.{0} K))
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK₀) (r : ℤ) =
        TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK) (r : ℤ) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast, hdiscr]
  simpa using Iff.of_eq (congrArg (· = (1 : ℤ)) hval)

/-- Splitting companion to
`isDivisionQuaternion_quadratic_natCast_iff_exists_prime_dvd_ratReducedDiscr`: for a quadratic
number field `K` and nonzero `m, n : ℕ`, `ℍ[K, m, n]` splits if and only if no prime dividing
`ratReducedDiscr m n` splits completely in `K`. -/
theorem isSplitQuaternion_quadratic_natCast_iff_forall_prime_dvd_ratReducedDiscr
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsSplitQuaternion K (m : K) (n : K) ↔
      ∀ r : ℕ, r.Prime → r ∣ ratReducedDiscr (m : ℚ) (n : ℚ) →
        (Ideal.primesOver (Ideal.span {(r : ℤ)}) (𝓞 K)).ncard ≠ 2 := by
  rw [isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion hm hn,
    isDivisionQuaternion_quadratic_natCast_iff_exists_prime_dvd_ratReducedDiscr hK hm hn]
  push Not
  rfl

/-- When `ratReducedDiscr m n = p * q` for two primes `p, q`, `ℍ[K, m, n]` is a division algebra
over a quadratic number field `K` if and only if either `p` or `q` splits completely in `K`. -/
theorem isDivisionQuaternion_quadratic_natCast_iff_of_ratReducedDiscr_eq_mul
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hdiscr : ratReducedDiscr (m : ℚ) (n : ℚ) = p * q) :
    IsDivisionQuaternion K (m : K) (n : K) ↔
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = 2 ∨
        (Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K)).ncard = 2 := by
  rw [isDivisionQuaternion_quadratic_natCast_iff_exists_prime_dvd_ratReducedDiscr hK hm hn, hdiscr]
  refine ⟨fun ⟨r, hr, hdvd, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hr.dvd_mul.mp hdvd with hrp | hrq
    · exact Or.inl (((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp) ▸ hcard)
    · exact Or.inr (((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq) ▸ hcard)
  · exact h.elim (fun hc ↦ ⟨p, hp, dvd_mul_right p q, hc⟩)
      (fun hc ↦ ⟨q, hq, dvd_mul_left q p, hc⟩)

end LocalGlobalQuadratic

/-! ### 2. Prime-Splitting Dictionary for Quadratic Number Fields -/

section QuadraticSplittingDictionary

/-- In any quadratic number field `K`, an odd rational prime `r` splits completely if and only if
`legendreSym r (NumberField.discr K) = 1`. -/
theorem ncard_primesOver_eq_two_iff_legendreSym_discr
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    (Ideal.primesOver (Ideal.span {(r : ℤ)}) (𝓞 K)).ncard = 2 ↔
      legendreSym r (NumberField.discr K) = 1 := by
  rw [← TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK r]
  have hchar := TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_legendreSym
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK) hr2
  simpa using Iff.of_eq (congrArg (· = (1 : ℤ)) hchar)

/-- In any quadratic number field `K`, the rational prime `2` splits completely if and only if
`NumberField.discr K % 8 = 1`. -/
theorem ncard_primesOver_two_eq_two_iff_discr_mod_eight
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) :
    (Ideal.primesOver (Ideal.span {((2 : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 ↔
      NumberField.discr K % 8 = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hK 2]
  simpa using TauCeti.Multiquadratic.fundamentalDiscriminantChar_two_eq_one_iff
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)

/-- For a quadratic number field `K` with squarefree radicand `d ≠ 1`, its discriminant satisfies
`NumberField.discr K % 8 = 1` if and only if `d % 8 = 1`. -/
theorem discr_mod_eight_eq_one_iff_mod_eight_eq_one
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K) :
    NumberField.discr K % 8 = 1 ↔ d % 8 = 1 := by
  rw [discr_eq_of_isQuadraticFieldWithRadicand hd hd1 K hK]
  split_ifs with hd4 <;> omega

/-- For a quadratic number field `K` with squarefree radicand `d ≠ 1`, the rational prime `2`
splits completely in `K` if and only if `d % 8 = 1`. -/
theorem ncard_primesOver_two_eq_two_iff_mod_eight_eq_one
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K) :
    (Ideal.primesOver (Ideal.span {((2 : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 ↔ d % 8 = 1 :=
  (ncard_primesOver_two_eq_two_iff_discr_mod_eight (isQuadraticFieldWithRadicand_iff.mp hK).1).trans
    (discr_mod_eight_eq_one_iff_mod_eight_eq_one hd hd1 hK)

end QuadraticSplittingDictionary

/-! ### 3. Propositions 2.6, 2.7 (+ `p ≡ 5 (mod 8)`), and 2.8 -/

section Propositions26To28

private lemma legendreSym_self_ne_one (p : ℕ) [Fact p.Prime] : legendreSym p (p : ℤ) ≠ 1 := by
  rw [(legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)]; decide

/-- If `p` is a prime with `p ≡ 3 (mod 4)`, then `ratReducedDiscr p p = 2 * p`. -/
theorem ratReducedDiscr_prime_self_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ratReducedDiscr (p : ℚ) (p : ℚ) = 2 * p :=
  ratReducedDiscr_primes_of_mod_four_eq_three hp hp (legendreSym_self_ne_one p)

/-- Let `p, q` be distinct odd primes with `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)` and
`legendreSym q p = -1`, and let `K` be any quadratic number field (`[K : ℚ] = 2`). Then `ℍ[K, p, q]`
is a division algebra if and only if `legendreSym p (NumberField.discr K) = 1` or
`legendreSym q (NumberField.discr K) = 1`. -/
theorem isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hleg : legendreSym q (p : ℤ) = -1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr K) = 1 ∨ legendreSym q (NumberField.discr K) = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  rw [isDivisionQuaternion_quadratic_natCast_iff_of_ratReducedDiscr_eq_mul hK hp.ne_zero hq.ne_zero
        hp hq (ratReducedDiscr_primes_of_mod_four_eq_one hmod hpq hleg),
    ncard_primesOver_eq_two_iff_legendreSym_discr hK hp2,
    ncard_primesOver_eq_two_iff_legendreSym_discr hK hq2]

/-- Split-algebra criterion over a quadratic number field `K` (`[K : ℚ] = 2`) for distinct odd
primes `p, q` with `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)` and `legendreSym q p = -1`. -/
theorem isSplitQuaternion_quadratic_primes_of_mod_four_eq_one_iff
    {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hleg : legendreSym q (p : ℤ) = -1) :
    IsSplitQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr K) ≠ 1 ∧ legendreSym q (NumberField.discr K) ≠ 1 := by
  rw [isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero,
    isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff hK hp2 hq2 hpq hmod hleg, not_or]

private lemma isDivisionQuaternion_quadratic_prime_two_of_ratReducedDiscr
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hdiscr : ratReducedDiscr (p : ℚ) ((2 : ℕ) : ℚ) = 2 * p) :
    IsDivisionQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1 := by
  have hp : p.Prime := Fact.out
  have hfin : Module.finrank ℚ K = 2 := (isQuadraticFieldWithRadicand_iff.mp hK).1
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  rw [← h2K, isDivisionQuaternion_quadratic_natCast_iff_of_ratReducedDiscr_eq_mul hfin hp.ne_zero
        (by decide : (2 : ℕ) ≠ 0) Nat.prime_two hp hdiscr,
    ncard_primesOver_two_eq_two_iff_mod_eight_eq_one hd hd1 hK,
    ncard_primesOver_eq_two_iff_legendreSym_discr hfin hp2, or_comm]

/-- For a prime `p ≡ 3 (mod 8)` and a quadratic number field `K` with squarefree radicand `d ≠ 1`,
`ℍ[K, p, 2]` is a division algebra if and only if `legendreSym p (NumberField.discr K) = 1` or
`d % 8 = 1`. -/
theorem isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    IsDivisionQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_prime_two_of_ratReducedDiscr hd hd1 hK (by omega)
    (by simpa using (ratReducedDiscr_prime_two_of_mod_eight_eq_three rfl hp8).2)

/-- Split-algebra criterion for `ℍ[K, p, 2]` with `p ≡ 3 (mod 8)` over a quadratic number field `K`
with squarefree radicand `d ≠ 1`. -/
theorem isSplitQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    IsSplitQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr K) ≠ 1 ∧ d % 8 ≠ 1 := by
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  rw [← h2K, isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion
        (Fact.out : p.Prime).ne_zero (by decide : (2 : ℕ) ≠ 0), h2K,
    isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff hd hd1 hK hp8, not_or]

/-- For a prime `p ≡ 5 (mod 8)` and a quadratic number field `K` with squarefree radicand `d ≠ 1`,
`ℍ[K, p, 2]` is a division algebra if and only if `legendreSym p (NumberField.discr K) = 1` or
`d % 8 = 1`. -/
theorem isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    IsDivisionQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_prime_two_of_ratReducedDiscr hd hd1 hK (by omega)
    (by simpa using ratReducedDiscr_prime_two_of_mod_eight_eq_five hp8)

/-- Split-algebra criterion for `ℍ[K, p, 2]` with `p ≡ 5 (mod 8)`. -/
theorem isSplitQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    IsSplitQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr K) ≠ 1 ∧ d % 8 ≠ 1 := by
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  rw [← h2K, isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion
        (Fact.out : p.Prime).ne_zero (by decide : (2 : ℕ) ≠ 0), h2K,
    isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff hd hd1 hK hp8, not_or]

/-- Let `p, q` be odd primes (possibly equal) with `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q ≠ 1`,
and let `K` be a quadratic number field with squarefree radicand `d ≠ 1`. Then `ℍ[K, p, q]` is a
division algebra if and only if `legendreSym p (NumberField.discr K) = 1` or `d % 8 = 1`. -/
theorem isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) ≠ 1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hfin : Module.finrank ℚ K = 2 := (isQuadraticFieldWithRadicand_iff.mp hK).1
  rw [isDivisionQuaternion_quadratic_natCast_iff_of_ratReducedDiscr_eq_mul hfin hp.ne_zero
        hq.ne_zero Nat.prime_two hp (ratReducedDiscr_primes_of_mod_four_eq_three hp4 hq4 hleg),
    ncard_primesOver_two_eq_two_iff_mod_eight_eq_one hd hd1 hK,
    ncard_primesOver_eq_two_iff_legendreSym_discr hfin (by omega), or_comm]

/-- Split-algebra criterion for `ℍ[K, p, q]` with `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q ≠ 1`
over a quadratic number field `K` with squarefree radicand `d ≠ 1`. -/
theorem isSplitQuaternion_quadratic_primes_of_mod_four_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) ≠ 1) :
    IsSplitQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr K) ≠ 1 ∧ d % 8 ≠ 1 := by
  rw [isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero,
    isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd hd1 hK hp4 hq4 hleg, not_or]

/-- Symmetric division-algebra criterion over a quadratic number field `K` with squarefree radicand
`d ≠ 1` when `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q = 1`. -/
theorem isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_of_legendreSym_eq_one_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) = 1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym q (NumberField.discr K) = 1 ∨ d % 8 = 1 := by
  have hleg_q : legendreSym q (p : ℤ) ≠ 1 := by
    rw [legendreSym.quadratic_reciprocity_three_mod_four hp4 hq4, hleg]; decide
  rw [isDivisionQuaternion_comm]
  exact isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd hd1 hK hq4 hp4 hleg_q

/-- Diagonal specialization for `ℍ[K, p, p]` when `p ≡ 3 (mod 4)` and `K` has squarefree radicand
`d ≠ 1`. -/
theorem isDivisionQuaternion_quadratic_prime_self_of_mod_four_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    IsDivisionQuaternion K (p : K) (p : K) ↔
      legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd hd1 hK hp4 hp4
    (legendreSym_self_ne_one p)

end Propositions26To28

/-! ### 4. Complete Prime-Pair Classification over Quadratic Number Fields -/

section CompleteClassification

private lemma not_isDivisionQuaternion_of_isSplitQuaternion_rat_natCast
    {K : Type*} [Field K] [NumberField K] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hsplit : IsSplitQuaternion ℚ (m : ℚ) (n : ℚ)) :
    ¬ IsDivisionQuaternion K (m : K) (n : K) := by
  rw [← isSplitQuaternion_quadratic_natCast_iff_not_isDivisionQuaternion hm hn]
  simpa only [map_natCast] using hsplit.baseChange K

private lemma odd_prime_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2); omega

private lemma legendreSym_eq_one_or_neg_one_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) : legendreSym q (p : ℤ) = 1 ∨ legendreSym q (p : ℤ) = -1 := by
  have hndvd : ¬ (q : ℤ) ∣ (p : ℤ) := fun h ↦
    hpq.symm ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp (Int.ofNat_dvd.mp h))
  have hz : ((p : ℤ) : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) q).mp hndvd
  by_cases h1 : legendreSym q (p : ℤ) = 1
  · exact Or.inl h1
  · exact Or.inr ((legendreSym.eq_neg_one_iff_not_one q hz).mpr h1)

private lemma isDivisionQuaternion_quadratic_odd_primes_of_mod_four_eq_one_aux
    {K : Type*} [Field K] [NumberField K] (hfin : Module.finrank ℚ K = 2)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr K) = 1 ∨ legendreSym q (NumberField.discr K) = 1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  rcases legendreSym_eq_one_or_neg_one_of_ne hpq with hleg | hleg
  · have hnot := not_isDivisionQuaternion_of_isSplitQuaternion_rat_natCast (K := K) hp.ne_zero
      hq.ne_zero (ratReducedDiscr_primes_eq_one_of_mod_four_eq_one hp2 hq2 hpq hmod hleg).2
    exact iff_of_false hnot (by simp [hleg])
  · rw [isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff hfin hp2 hq2 hpq hmod hleg]
    simp [hleg]

/-- **Complete classification for distinct odd primes over a quadratic number field.** For any
quadratic number field `K` with squarefree radicand `d ≠ 1` and distinct odd primes `p ≠ q`,
`ℍ[K, p, q]` is a division algebra if and only if either `p` or `q` is `1 (mod 4)` with
`legendreSym q p = -1` and one of `p, q` splitting in `K`, or `p ≡ q ≡ 3 (mod 4)` and the
non-residue prime or `2` splits in `K`. -/
theorem isDivisionQuaternion_quadratic_odd_primes_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      ((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr K) = 1 ∨
          legendreSym q (NumberField.discr K) = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr K) = 1 ∨ d % 8 = 1)))) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hfin : Module.finrank ℚ K = 2 := (isQuadraticFieldWithRadicand_iff.mp hK).1
  by_cases hmod : p % 4 = 1 ∨ q % 4 = 1
  · rw [isDivisionQuaternion_quadratic_odd_primes_of_mod_four_eq_one_aux hfin hp2 hq2 hpq hmod]
    rcases hmod with hp4 | hq4
    · simp [hp4]
    · simp [hq4]
  · have hp4 : p % 4 = 3 := (odd_prime_mod_four hp hp2).resolve_left fun h ↦ hmod (Or.inl h)
    have hq4 : q % 4 = 3 := (odd_prime_mod_four hq hq2).resolve_left fun h ↦ hmod (Or.inr h)
    rcases legendreSym_eq_one_or_neg_one_of_ne hpq.symm with hleg | hleg
    · have hleg_q : legendreSym q (p : ℤ) = -1 := by
        rw [legendreSym.quadratic_reciprocity_three_mod_four hp4 hq4, hleg]
      rw [isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_of_legendreSym_eq_one_iff
        hd hd1 hK hp4 hq4 hleg]
      simp [hp4, hq4, hleg, hleg_q]
    · have hleg_q : legendreSym q (p : ℤ) = 1 := by
        rw [legendreSym.quadratic_reciprocity_three_mod_four hp4 hq4, hleg, neg_neg]
      rw [isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd hd1 hK hp4 hq4
        (by rw [hleg]; decide)]
      simp [hp4, hq4, hleg, hleg_q]

private lemma isDivisionQuaternion_quadratic_odd_prime_two_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsDivisionQuaternion K (p : K) ((2 : ℕ) : K) ↔
      (p % 8 = 3 ∨ p % 8 = 5) ∧ (legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1) := by
  have hp : p.Prime := Fact.out
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  have hmod8 : (p % 8 = 1 ∨ p % 8 = 7) ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
  rcases hmod8 with hp17 | hp3 | hp5
  · have hsplit : IsSplitQuaternion ℚ (p : ℚ) ((2 : ℕ) : ℚ) := by
      simpa using (ratReducedDiscr_prime_two_of_mod_eight_eq_one_or_seven hp17).2
    refine iff_of_false
      (not_isDivisionQuaternion_of_isSplitQuaternion_rat_natCast hp.ne_zero (by decide) hsplit) ?_
    rcases hp17 with hp1 | hp7 <;> omega
  · rw [h2K, isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff hd hd1 hK hp3]
    simp [hp3]
  · rw [h2K, isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff hd hd1 hK hp5]
    simp [hp5]

/-- **Complete prime-pair classification over quadratic number fields.** For any quadratic number
field `K` with squarefree radicand `d ≠ 1` and arbitrary primes `p, q` (distinct or equal, even or
odd), `ℍ[K, p, q]` is a division algebra if and only if one of the four explicit arithmetic
conditions holds. -/
theorem isDivisionQuaternion_quadratic_primes_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {K : Type*} [Field K] [NumberField K] (hK : IsQuadraticFieldWithRadicand d K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      (p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ (p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr K) = 1 ∨
          legendreSym q (NumberField.discr K) = 1)) ∨
      (q = 2 ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧
        (legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1)) ∨
      (p = 2 ∧ (q % 8 = 3 ∨ q % 8 = 5) ∧
        (legendreSym q (NumberField.discr K) = 1 ∨ d % 8 = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr K) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr K) = 1 ∨ d % 8 = 1)))) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hq2 : q = 2
    · subst hq2
      have hnot := not_isDivisionQuaternion_of_isSplitQuaternion_rat_natCast (K := K)
        (by decide : (2 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0)
        (by simpa using isSplitQuaternion_rat_two_two)
      exact iff_of_false hnot (by simp)
    · rw [isDivisionQuaternion_comm, isDivisionQuaternion_quadratic_odd_prime_two_iff hd hd1 hK hq2]
      simp [hq2]
  · by_cases hq2 : q = 2
    · subst hq2
      rw [isDivisionQuaternion_quadratic_odd_prime_two_iff hd hd1 hK hp2]
      simp [hp2]
    · by_cases hpq : p = q
      · subst hpq
        rcases odd_prime_mod_four hp hp2 with hp4 | hp4
        · have hnot := not_isDivisionQuaternion_of_isSplitQuaternion_rat_natCast (K := K)
            hp.ne_zero hp.ne_zero (ratReducedDiscr_prime_self_of_mod_four_eq_one hp4).2
          exact iff_of_false hnot (by simp [hp2, hp4])
        · rw [isDivisionQuaternion_quadratic_prime_self_of_mod_four_eq_three_iff hd hd1 hK hp4]
          simp [hp2, hp4, legendreSym_self_ne_one p]
      · rw [isDivisionQuaternion_quadratic_odd_primes_iff hd hd1 hK hp2 hq2 hpq]
        simp [hp2, hq2, hpq]

end CompleteClassification

/-! ### 5. Direct Specializations to the Model `QuadraticAlgebra ℚ (d : ℚ) 0` -/

section QuadraticAlgebraSpecializations

private lemma ne_one_of_fact_not_isSquare {d : ℤ} [Fact (¬ IsSquare d)] : d ≠ 1 :=
  fun h ↦ (Fact.out : ¬ IsSquare d) (h ▸ IsSquare.one)

private lemma isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : Squarefree d) :
    IsQuadraticFieldWithRadicand d (QuadraticAlgebra ℚ (d : ℚ) 0) :=
  isQuadraticFieldWithRadicand_quadraticAlgebra hd ne_one_of_fact_not_isSquare

/-- Division-algebra criterion on `QuadraticAlgebra ℚ (d : ℚ) 0` for distinct odd primes `p, q`
with `p ≡ 1 (mod 4)` or `q ≡ 1 (mod 4)` and `legendreSym q p = -1`. -/
theorem isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_one_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hleg : legendreSym q (p : ℤ) = -1) :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0)
        (q : QuadraticAlgebra ℚ (d : ℚ) 0) ↔
      legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨
        legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 :=
  isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff
    (isQuadraticFieldWithRadicand_iff.mp
      (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd)).1 hp2 hq2 hpq hmod hleg

/-- Division-algebra criterion on `QuadraticAlgebra ℚ (d : ℚ) 0` for `ℍ[_, p, 2]` with
`p ≡ 3 (mod 8)`. -/
theorem isDivisionQuaternion_quadraticAlgebra_prime_two_of_mod_eight_eq_three_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d) {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0) 2 ↔
      legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff hd
    ne_one_of_fact_not_isSquare (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd) hp8

/-- Division-algebra criterion on `QuadraticAlgebra ℚ (d : ℚ) 0` for `ℍ[_, p, 2]` with
`p ≡ 5 (mod 8)`. -/
theorem isDivisionQuaternion_quadraticAlgebra_prime_two_of_mod_eight_eq_five_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d) {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0) 2 ↔
      legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff hd
    ne_one_of_fact_not_isSquare (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd) hp8

/-- Division-algebra criterion on `QuadraticAlgebra ℚ (d : ℚ) 0` for odd primes `p ≡ q ≡ 3 (mod 4)`
with `legendreSym p q ≠ 1`. -/
theorem isDivisionQuaternion_quadraticAlgebra_primes_of_mod_four_eq_three_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) ≠ 1) :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0)
        (q : QuadraticAlgebra ℚ (d : ℚ) 0) ↔
      legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1 :=
  isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd
    ne_one_of_fact_not_isSquare (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd) hp4
    hq4 hleg

/-- Specialization of the complete distinct-odd-primes classification to
`QuadraticAlgebra ℚ (d : ℚ) 0`. -/
theorem isDivisionQuaternion_quadraticAlgebra_odd_primes_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0)
        (q : QuadraticAlgebra ℚ (d : ℚ) 0) ↔
      ((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨
          legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨
              d % 8 = 1)))) :=
  isDivisionQuaternion_quadratic_odd_primes_iff hd ne_one_of_fact_not_isSquare
    (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd) hp2 hq2 hpq

/-- Specialization of the complete arbitrary-primes classification to
`QuadraticAlgebra ℚ (d : ℚ) 0`. -/
theorem isDivisionQuaternion_quadraticAlgebra_primes_iff
    {d : ℤ} [Fact (¬ IsSquare d)] (hd : Squarefree d) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    IsDivisionQuaternion (QuadraticAlgebra ℚ (d : ℚ) 0) (p : QuadraticAlgebra ℚ (d : ℚ) 0)
        (q : QuadraticAlgebra ℚ (d : ℚ) 0) ↔
      (p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ (p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨
          legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1)) ∨
      (q = 2 ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧
        (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1)) ∨
      (p = 2 ∧ (q % 8 = 3 ∨ q % 8 = 5) ∧
        (legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)) = 1 ∨
              d % 8 = 1)))) :=
  isDivisionQuaternion_quadratic_primes_iff hd ne_one_of_fact_not_isSquare
    (isQuadraticFieldWithRadicand_quadraticAlgebra_of_fact hd)

end QuadraticAlgebraSpecializations

end Papers.arxiv_2004_01040
