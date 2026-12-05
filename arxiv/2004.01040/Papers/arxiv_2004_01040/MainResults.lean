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
public import Papers.arxiv_2004_01040.RatDiscriminants
public import Papers.arxiv_2004_01040.DihedralExistence
public import Papers.arxiv_2004_01040.DihedralInfiniteFamily
public import Papers.arxiv_2004_01040.QuadraticAlgebras

import PaperLib.NumberTheory.HilbertSymbol.RealClosed
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.PolynomialGaloisGroup
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.Kummer.Capelli
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Quaternion Algebras over Odd-Degree Extensions of Quadratic Number Fields

This module formalizes the odd-degree scalar-extension splitting invariance, the cubic Kummer
`S₃ ≃ DihedralGroup 3` division criteria, the dihedral and unramified abelian `ℓ`-extension
division criteria, and the complete prime-pair classification of `ℍ[K, p, q]` from Section 3 of
Vincenzo Acciaro, Diana Savin, Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras
over some extensions of quadratic number fields"* (`arXiv:2004.01040v1`), together with compiling
counterexamples for statement discrepancies and concrete joint non-vacuity witnesses, all proved
under standard Lean axioms.

## Main declarations

* **Odd-degree scalar-extension invariance**:
  `isSplitQuaternion_baseChange_iff_of_odd_finrank`,
  `isDivisionQuaternion_baseChange_iff_of_odd_finrank`,
  `isDivisionQuaternion_natCast_iff_of_odd_finrank`.
* **Cubic Kummer `S₃` structure and division criteria over `ℚ(ε, ∛α)`**:
  `adjoin_cubeRoot_galois_dihedralThree_of_cubefree`,
  `counterexample_adjoin_cubeRoot_neg_one`,
  `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_adjoin_cubeRoot_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_three_iff`.
* **Division criteria over dihedral and unramified abelian `ℓ`-extensions of quadratic fields**:
  `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_five_iff`,
  `counterexample_prop_3_7_unbound_q`,
  `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_three_iff`.
* **Complete prime-pair classifications, counterexamples, and joint witnesses**:
  `isDivisionQuaternion_targetExtension_odd_primes_iff`,
  `isDivisionQuaternion_targetExtension_primes_iff`,
  `LiteralOddPrimeDisjunction`,
  `counterexample_thm_3_9_case2_odd_primes`,
  `counterexample_thm_3_9_case3_asymmetric`,
  `witness_main_theorem_dihedral_branch`,
  `witness_main_theorem_unramified_abelian_branch`.

## Source correspondence

* Section 3, Remark 3.1 (, `main.tex`, lines 941–944):
  `isSplitQuaternion_baseChange_iff_of_odd_finrank`,
  `isDivisionQuaternion_baseChange_iff_of_odd_finrank`,
  `isDivisionQuaternion_natCast_iff_of_odd_finrank`.
* Section 3, Propositions 3.2, 3.3, and 3.4 (–, `main.tex`,
  lines 947–981): `adjoin_cubeRoot_galois_dihedralThree_of_cubefree`,
  `counterexample_adjoin_cubeRoot_neg_one`,
  `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_adjoin_cubeRoot_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_three_iff`.
* Section 3, Propositions 3.6, 3.7, and 3.8 (–, `main.tex`,
  lines 995–1020): `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_one_iff`,
  `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff`,
  `isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_five_iff`,
  `counterexample_prop_3_7_unbound_q`,
  `isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_three_iff`.
* Section 3, Theorem 3.9 (, `main.tex`, lines 1023–1042):
  `isDivisionQuaternion_targetExtension_odd_primes_iff`,
  `isDivisionQuaternion_targetExtension_primes_iff`,
  `LiteralOddPrimeDisjunction`,
  `counterexample_thm_3_9_case2_odd_primes`,
  `counterexample_thm_3_9_case3_asymmetric`,
  `witness_main_theorem_dihedral_branch`,
  `witness_main_theorem_unramified_abelian_branch`.

## Formalization Notes

* Proof of Propositions 3.2–3.4 (`main.tex`, lines 949–957): `α = -1` is a cubefree integer in
  `ℤ \ {0, 1}` whose cube root `-1` already lies in `ℚ(ε)`, giving `[K : F] = 1` rather than
  `[K : F] = 3` and `Gal(K / ℚ) ≃* S₃` (`counterexample_adjoin_cubeRoot_neg_one`); adding `α ≠ -1`
  repairs the `S₃` Galois structure (`adjoin_cubeRoot_galois_dihedralThree_of_cubefree`), while the
  quaternion division criteria themselves remain valid for all `α : ℤ` since `[K : F]` is still odd.
* Proposition 3.7 (, `main.tex`, line 1006): writes `H_K(p, q)` with an
  unbound `q` instead of `H_K(p, 2)`; `counterexample_prop_3_7_unbound_q` exhibits `(p, q) = (19,
  17)` over `ℚ(ε, ∛2)` where the criterion holds yet `ℍ[K, 19, 17]` splits.
* Theorem 3.9 (, `main.tex`, lines 1025–1041): Condition 2 omits the `q = 2`
  restriction (disproved for odd primes at `(19, 17)` in `counterexample_thm_3_9_case2_odd_primes`)
  and Condition 3 omits the symmetric `(p / q) ≠ 1` subcase (disproved at `(3, 7)` in
  `counterexample_thm_3_9_case3_asymmetric`). Both repaired classifications are proved in
  `isDivisionQuaternion_targetExtension_odd_primes_iff` and
  `isDivisionQuaternion_targetExtension_primes_iff`.
-/

public section

open IntermediateField NumberField Polynomial
open scoped Quaternion

namespace Papers.arxiv_2004_01040

/-! ### 1. Odd-Degree Scalar-Extension Invariance -/

section OddDegreeInvariance

private lemma two_ne_zero_of_ringChar_ne_two' {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦
  ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (by simpa using h2))).elim
    (CharP.char_ne_one F (ringChar F)) hchar

private lemma ringChar_ne_two_of_algebra {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hchar : ringChar F ≠ 2) : ringChar K ≠ 2 := fun h2 ↦ by
  have h2K : (2 : K) = 0 := by
    simpa [h2] using (ringChar.Nat.cast_ringChar : (ringChar K : K) = 0)
  exact two_ne_zero_of_ringChar_ne_two' hchar <|
    (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp
      (by simpa [map_ofNat] using h2K)

private lemma mul_comm_quaternion_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {a b : R} (x y : ℍ[R,a,b]) : x * y = y * x := by
  ext
  · simp only [QuaternionAlgebra.re_mul]; ring
  · simp only [QuaternionAlgebra.imI_mul]
    linear_combination (b * x.imK * y.imJ - b * x.imJ * y.imK) * h2
  · simp only [QuaternionAlgebra.imJ_mul]
    linear_combination (a * x.imI * y.imK - a * x.imK * y.imI) * h2
  · simp only [QuaternionAlgebra.imK_mul]
    linear_combination (x.imI * y.imJ - x.imJ * y.imI) * h2

private lemma not_isSplitQuaternion_of_two_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : (2 : R) = 0) (a b : R) : ¬ IsSplitQuaternion R a b := by
  rintro ⟨e⟩
  let m₁ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let m₂ : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hcomm : m₁ * m₂ = m₂ * m₁ := by
    calc m₁ * m₂ = e (e.symm m₁ * e.symm m₂) := by simp
      _ = e (e.symm m₂ * e.symm m₁) := by rw [mul_comm_quaternion_of_two_eq_zero h2]
      _ = m₂ * m₁ := by simp
  have h00 : (m₁ * m₂) 0 0 = (m₂ * m₁) 0 0 := congrArg (fun M ↦ M 0 0) hcomm
  simp [m₁, m₂, Matrix.mul_apply] at h00

/-- **Odd-degree scalar-extension invariance of quaternion splitting.** For any field extension
`K / F` of odd finite degree `[K : F]` and any nonzero `a, b ∈ F` (in any characteristic),
`ℍ[K, a, b]` splits over `K` if and only if `ℍ[F, a, b]` splits over `F`. -/
theorem isSplitQuaternion_baseChange_iff_of_odd_finrank
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hodd : Odd (Module.finrank F K)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K (algebraMap F K a) (algebraMap F K b) ↔ IsSplitQuaternion F a b := by
  by_cases hchar : ringChar F = 2
  · have h2F : (2 : F) = 0 := by
      simpa [hchar] using (ringChar.Nat.cast_ringChar : (ringChar F : F) = 0)
    have h2K : (2 : K) = 0 := by simpa [map_ofNat] using congrArg (algebraMap F K) h2F
    exact iff_of_false (not_isSplitQuaternion_of_two_eq_zero h2K _ _)
      (not_isSplitQuaternion_of_two_eq_zero h2F _ _)
  · have _ : FiniteDimensional F K := Module.finite_of_finrank_pos hodd.pos
    let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two' hchar)
    have haK : algebraMap F K a ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr ha
    have hbK : algebraMap F K b ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hb
    rw [isSplitQuaternion_iff_hilbertSymbol_eq_one (ringChar_ne_two_of_algebra hchar) haK hbK,
      isSplitQuaternion_iff_hilbertSymbol_eq_one hchar ha hb,
      show Units.mk0 (algebraMap F K a) haK = Units.map (algebraMap F K).toMonoidHom
        (Units.mk0 a ha) from Units.ext rfl,
      show Units.mk0 (algebraMap F K b) hbK = Units.map (algebraMap F K).toMonoidHom
        (Units.mk0 b hb) from Units.ext rfl,
      TauCeti.hilbertSymbol_units_map_algebraMap_of_odd_finrank hodd (Units.mk0 a ha)
        (Units.mk0 b hb)]

/-- **Odd-degree scalar-extension invariance of division quaternion algebras.** For a field
extension `K / F` of odd finite degree with `ringChar F ≠ 2` and nonzero `a, b ∈ F`,
`ℍ[K, a, b]` is a division algebra if and only if `ℍ[F, a, b]` is a division algebra. -/
theorem isDivisionQuaternion_baseChange_iff_of_odd_finrank
    {F K : Type*} [Field F] [Field K] [Algebra F K] (hchar : ringChar F ≠ 2)
    (hodd : Odd (Module.finrank F K)) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDivisionQuaternion K (algebraMap F K a) (algebraMap F K b) ↔ IsDivisionQuaternion F a b := by
  have haK : algebraMap F K a ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr ha
  have hbK : algebraMap F K b ≠ 0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr hb
  rw [isDivisionQuaternion_iff_not_isSplitQuaternion (ringChar_ne_two_of_algebra hchar) haK hbK,
    isDivisionQuaternion_iff_not_isSplitQuaternion hchar ha hb,
    isSplitQuaternion_baseChange_iff_of_odd_finrank hodd ha hb]

/-- Natural-number specialization of odd-degree division invariance: for any characteristic-zero
field `F`, odd-degree extension `K / F`, and nonzero `m, n : ℕ`, `ℍ[K, m, n]` is a division
algebra if and only if `ℍ[F, m, n]` is a division algebra. -/
theorem isDivisionQuaternion_natCast_iff_of_odd_finrank
    {F K : Type*} [Field F] [Field K] [CharZero F] [Algebra F K]
    (hodd : Odd (Module.finrank F K)) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsDivisionQuaternion K (m : K) (n : K) ↔ IsDivisionQuaternion F (m : F) (n : F) := by
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; decide
  simpa only [map_natCast] using
    isDivisionQuaternion_baseChange_iff_of_odd_finrank (F := F) (K := K) hchar hodd
      (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)

end OddDegreeInvariance

/-! ### 2. Cubic Kummer `S₃` Extensions and Division Criteria over `ℚ(ε, ∛α)` -/

section CubicKummerExtensions

private lemma finrank_adjoin_primRootThree {E : Type*} [Field E] [CharZero E]
    {ε : E} (hε : IsPrimitiveRoot ε 3) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ε} : Set E)) = 2 := by
  have hMod : (@Algebra.toModule ℚ (IntermediateField.adjoin ℚ ({ε} : Set E)) _ _
      DivisionRing.toRatAlgebra) =
      (@Algebra.toModule ℚ (IntermediateField.adjoin ℚ ({ε} : Set E)) _ _
        (IntermediateField.adjoin ℚ ({ε} : Set E)).toSubalgebra.algebra) :=
    congrArg (@Algebra.toModule ℚ _ _ _) (Subsingleton.elim _ _)
  have h := (isQuadraticFieldWithRadicand_iff.mp
    (isQuadraticFieldWithRadicand_adjoin_primRootThree hε)).1
  rwa [hMod] at h

private lemma odd_finrank_adjoin_cubeRoot {E : Type*} [Field E] [CharZero E]
    {ε : E} (hε : IsPrimitiveRoot ε 3) {α : ℤ} {β : E} (hβ : β ^ 3 = (α : E)) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    Odd (Module.finrank F K) :=
  (finiteDimensional_and_odd_finrank_adjoin_cubeRoot hε hβ).2.2

private lemma irreducible_X_pow_three_sub_intCast_rat {α : ℤ} (hα_cf : IsCubefreeInt α)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hα_neg1 : α ≠ -1) :
    Irreducible (X ^ 3 - C (α : ℚ)) := by
  refine _root_.irreducible_X_pow_sub_C_of_prime Nat.prime_three fun q hq ↦ ?_
  have hnat0 : α.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hα0
  have hnat1 : α.natAbs ≠ 1 := fun h1 ↦ by
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · exact hα1 h
    · exact hα_neg1 h
  obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd hnat1
  have hnot_r3 : ¬ r ^ 3 ∣ α.natAbs := fun hdvd ↦ by
    have hdvdZ : (r : ℤ) ^ 3 ∣ α := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd
    exact (isCubefreeInt_iff.mp hα_cf) r hr hdvdZ
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_eq_rat : (q.num : ℚ) ^ 3 = (α : ℚ) * (q.den : ℚ) ^ 3 := by
    have hq' := q.num_div_den
    have hpow : (q.num : ℚ) ^ 3 / (q.den : ℚ) ^ 3 = (α : ℚ) := by
      rw [← div_pow, hq', hq]
    exact (div_eq_iff (pow_ne_zero 3 hden0)).mp hpow
  have hnum_eq_int : q.num ^ 3 = α * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hnum_eq_rat
  have hnum_eq_nat : q.num.natAbs ^ 3 = α.natAbs * q.den ^ 3 := by
    have h := congrArg Int.natAbs hnum_eq_int
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have hval_ge : 1 ≤ α.natAbs.factorization r :=
    Nat.Prime.factorization_pos_of_dvd hr hnat0 hr_dvd
  have hval_lt : α.natAbs.factorization r < 3 := by
    by_contra hge
    have h3le : 3 ≤ α.natAbs.factorization r := Nat.le_of_not_lt hge
    exact hnot_r3 (dvd_trans (Nat.pow_dvd_pow r h3le) (Nat.ordProj_dvd α.natAbs r))
  have hval_eq := congrArg (fun n : ℕ ↦ n.factorization r) hnum_eq_nat
  rw [Nat.factorization_pow, Nat.factorization_mul hnat0 (pow_ne_zero 3 q.den_nz),
    Nat.factorization_pow, Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hval_eq
  omega

private lemma discr_X_pow_three_sub_C_rat (a : ℚ) :
    (X ^ 3 - C a : ℚ[X]).discr = -27 * a ^ 2 := by
  have hdeg : (X ^ 3 - C a : ℚ[X]).degree = 3 := degree_X_pow_sub_C (by decide) a
  rw [Polynomial.discr_of_degree_eq_three hdeg]
  simp only [coeff_sub, coeff_X_pow, coeff_C]
  norm_num

private noncomputable def permFinThreeMulEquivDihedralThree :
    Equiv.Perm (Fin 3) ≃* DihedralGroup 3 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hord : orderOf (s * t) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hgen : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hinj := TauCeti.dihedralHom_injective hs ht hs1 ht1 hord
    have hcard : Nat.card (TauCeti.dihedralHom hs ht (hord ▸ pow_orderOf_eq_one (s * t))).range =
        Nat.card (DihedralGroup 3) :=
      Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm
    rw [TauCeti.range_dihedralHom, DihedralGroup.nat_card] at hcard
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm

/-- **Cubic Kummer `S₃ ≃ DihedralGroup 3` Galois structure.** In any characteristic-zero field `E`,
given a primitive cube root of unity `ε ∈ E`, a cubefree integer `α ∉ {0, 1, -1}`, and a cube root
`β ∈ E` with `β ^ 3 = α`, setting `F = ℚ(ε)` and `K = F(β)` yields `[K : F] = 3`, `[K : ℚ] = 6`,
`IsGalois ℚ K`, and `Gal(K / ℚ) ≃* DihedralGroup 3`. -/
theorem adjoin_cubeRoot_galois_dihedralThree_of_cubefree {E : Type*} [Field E] [CharZero E]
    {ε : E} (hε : IsPrimitiveRoot ε 3) {α : ℤ} (hα_cf : IsCubefreeInt α)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hα_neg1 : α ≠ -1) {β : E} (hβ : β ^ 3 = (α : E)) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    let Kℚ := K.restrictScalars ℚ
    Module.finrank F K = 3 ∧ Module.finrank ℚ Kℚ = 6 ∧ IsGalois ℚ Kℚ ∧
      Nonempty ((Kℚ ≃ₐ[ℚ] Kℚ) ≃* DihedralGroup 3) := by
  intro F K Kℚ
  let p : ℚ[X] := X ^ 3 - C (α : ℚ)
  have hp_deg : p.natDegree = 3 := natDegree_X_pow_sub_C (α : ℚ)
  have hp_irr : Irreducible p := irreducible_X_pow_three_sub_intCast_rat hα_cf hα0 hα1 hα_neg1
  have hp_sep : p.Separable := hp_irr.separable
  have hαQ0 : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα0
  have hdiscr_not_sq : ¬ IsSquare p.discr := by
    rw [discr_X_pow_three_sub_C_rat (α : ℚ)]
    rintro ⟨r, hr⟩
    have hpos : (0 : ℚ) < (α : ℚ) ^ 2 := sq_pos_of_ne_zero hαQ0
    nlinarith [mul_self_nonneg r]
  have hlabel : TauCeti.HasGaloisLabel p (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3) :=
    (TauCeti.hasGaloisLabel_three_one_iff (by simp)).mpr ⟨hp_irr, hp_deg, hdiscr_not_sq⟩
  have hcard_gal : Nat.card p.Gal = 6 := by
    rw [hlabel.natCard_gal, TauCeti.natCard_referenceSubgroup_three_one]
  have hsum : 1 + ε + ε ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hε.geom_sum_eq_zero (by decide : 1 < 3)
  have hfac : p.map (algebraMap ℚ E) =
      (X - C β) * (X - C (ε * β)) * (X - C (ε ^ 2 * β)) := by
    have hpoly : (X - C β) * (X - C (ε * β)) * (X - C (ε ^ 2 * β)) =
        X ^ 3 - C (β * (1 + ε + ε ^ 2)) * X ^ 2 + C (β ^ 2 * ε * (1 + ε + ε ^ 2)) * X -
          C (ε ^ 3 * β ^ 3) := by
      simp only [map_add, map_mul, map_pow, map_one]
      ring
    rw [hpoly, hsum, hε.pow_eq_one, mul_zero, mul_zero, one_mul, map_zero, zero_mul, sub_zero,
      zero_mul, add_zero, hβ]
    simp [p]
  have hp_splits : (p.map (algebraMap ℚ E)).Splits := by
    rw [hfac]
    exact Splits.mul (Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _)) (Splits.X_sub_C _)
  have hβ0 : β ≠ 0 := fun h0 ↦
    (Int.cast_ne_zero.mpr hα0 : (α : E) ≠ 0) (by rw [← hβ, h0, zero_pow (by decide)])
  have hroot_mem (k : ℕ) : ε ^ k * β ∈ p.rootSet E := by
    rw [mem_rootSet_of_ne hp_irr.ne_zero, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, map_intCast,
      mul_pow, ← pow_mul, mul_comm k 3, pow_mul, hε.pow_eq_one, one_pow, one_mul, hβ, sub_self]
  have hβ_mem_Kℚ : β ∈ Kℚ := subset_adjoin F ({β} : Set E) (Set.mem_singleton β)
  have hε_mem_Kℚ : ε ∈ Kℚ :=
    K.algebraMap_mem ⟨ε, subset_adjoin ℚ ({ε} : Set E) (Set.mem_singleton ε)⟩
  have hF_le_Kℚ : F ≤ Kℚ := adjoin_simple_le_iff.mpr hε_mem_Kℚ
  have hKℚ_eq : Kℚ = IntermediateField.adjoin ℚ (p.rootSet E) := by
    apply le_antisymm
    · change (IntermediateField.adjoin F ({β} : Set E)).restrictScalars ℚ ≤
        IntermediateField.adjoin ℚ (p.rootSet E)
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      refine sup_le ?_ ?_
      · rw [adjoin_simple_le_iff]
        have hεβ : ε * β ∈ IntermediateField.adjoin ℚ (p.rootSet E) :=
          subset_adjoin ℚ _ (by simpa using hroot_mem 1)
        have hβ' : β ∈ IntermediateField.adjoin ℚ (p.rootSet E) :=
          subset_adjoin ℚ _ (by simpa using hroot_mem 0)
        rw [show ε = ε * β / β by rw [mul_div_cancel_right₀ _ hβ0]]
        exact div_mem hεβ hβ'
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin ℚ _ (by simpa using hroot_mem 0)
    · rw [adjoin_le_iff]
      intro x hx
      rw [mem_rootSet_of_ne hp_irr.ne_zero, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C,
        map_intCast, sub_eq_zero] at hx
      have hdiv : (x / β) ^ 3 = 1 := by
        rw [div_pow, hx, hβ, div_self (Int.cast_ne_zero.mpr hα0)]
      obtain ⟨k, -, hk⟩ := hε.eq_pow_of_pow_eq_one hdiv
      rw [show x = ε ^ k * β by rw [hk, div_mul_cancel₀ _ hβ0]]
      exact mul_mem (pow_mem hε_mem_Kℚ k) hβ_mem_Kℚ
  have hSF : p.IsSplittingField ℚ Kℚ := by
    rw [hKℚ_eq]
    exact IntermediateField.adjoin_rootSet_isSplittingField hp_splits
  have _ : FiniteDimensional ℚ Kℚ := by
    let _ := hSF
    exact Polynomial.IsSplittingField.finiteDimensional Kℚ p
  have hGal : IsGalois ℚ Kℚ := by
    let _ := hSF
    exact IsGalois.of_separable_splitting_field hp_sep
  let eSF : Kℚ ≃ₐ[ℚ] p.SplittingField := by
    let _ := hSF
    exact Polynomial.IsSplittingField.algEquiv Kℚ p
  have hfin_Kℚ : Module.finrank ℚ Kℚ = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ Kℚ, Nat.card_congr (AlgEquiv.autCongr eSF).toEquiv]
    exact hcard_gal
  have hfin_FK : Module.finrank F K = 3 := by
    let _ : Algebra F Kℚ := RingHom.toAlgebra (IntermediateField.inclusion hF_le_Kℚ)
    let _ : IsScalarTower ℚ F Kℚ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Module.Finite F Kℚ := Module.Finite.of_restrictScalars_finite ℚ F Kℚ
    have hmul := Module.finrank_mul_finrank ℚ F Kℚ
    let e : K ≃ₗ[F] Kℚ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [finrank_adjoin_primRootThree hε, hfin_Kℚ, ← e.finrank_eq] at hmul
    omega
  refine ⟨hfin_FK, hfin_Kℚ, hGal, ?_⟩
  let _ : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hinj_act : Function.Injective (Gal.galActionHom p p.SplittingField) :=
    Gal.galActionHom_injective p p.SplittingField
  obtain ⟨enum⟩ := Polynomial.nonempty_rootSet_equiv_fin hp_sep (SplittingField.splits p)
  let enum3 : p.rootSet p.SplittingField ≃ Fin 3 := enum.trans (finCongr hp_deg)
  let φ : p.Gal →* Equiv.Perm (Fin 3) :=
    enum3.permCongrHom.toMonoidHom.comp (Gal.galActionHom p p.SplittingField)
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨enum3.permCongrHom.injective.comp hinj_act, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard_gal, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact ⟨(AlgEquiv.autCongr eSF).trans
    ((MulEquiv.ofBijective φ hφ_bij).trans permFinThreeMulEquivDihedralThree)⟩

/-- Counterexample showing that `α ≠ -1` cannot be omitted from the cubic Kummer `S₃` Galois
structure: `-1` is a cubefree integer distinct from `0` and `1` with `(-1) ^ 3 = -1`, yet
adjoining `β = -1` to `F = ℚ(ε)` gives `[K : F] = 1`, `[K : ℚ] = 2`, and no isomorphism
`Gal(K / ℚ) ≃* DihedralGroup 3`. -/
theorem counterexample_adjoin_cubeRoot_neg_one {E : Type*} [Field E] [CharZero E]
    {ε : E} (hε : IsPrimitiveRoot ε 3) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({(-1 : E)} : Set E)
    let Kℚ := K.restrictScalars ℚ
    IsCubefreeInt (-1) ∧ (-1 : ℤ) ≠ 0 ∧ (-1 : ℤ) ≠ 1 ∧ (-1 : E) ^ 3 = ((-1 : ℤ) : E) ∧
      Module.finrank F K = 1 ∧ Module.finrank ℚ Kℚ = 2 ∧
      IsEmpty ((Kℚ ≃ₐ[ℚ] Kℚ) ≃* DihedralGroup 3) := by
  intro F K Kℚ
  have hcf : IsCubefreeInt (-1) := by
    rw [isCubefreeInt_iff]
    intro p hp hdvd
    have hnat : p ^ 3 ∣ 1 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
    have hp8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    have hle1 : p ^ 3 ≤ 1 := Nat.le_of_dvd one_pos hnat
    omega
  have hKbot : K = (⊥ : IntermediateField F E) := by
    rw [eq_bot_iff, adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact neg_mem (one_mem _)
  have hfin_FK : Module.finrank F K = 1 := by
    rw [hKbot, IntermediateField.finrank_bot]
  have hKℚ_eq_F : Kℚ = F := by
    ext x
    change x ∈ K ↔ x ∈ F
    rw [hKbot, IntermediateField.mem_bot]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hfin_Kℚ : Module.finrank ℚ Kℚ = 2 := by
    rw [hKℚ_eq_F]
    exact finrank_adjoin_primRootThree hε
  have _ : IsCyclotomicExtension {3} ℚ F := hε.isCyclotomicExtension_adjoin_singleton
  have _ : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {3} ℚ F
  have _ : IsGalois ℚ F := IsCyclotomicExtension.isGalois {3} ℚ F
  have _ : FiniteDimensional ℚ Kℚ := by rwa [hKℚ_eq_F]
  have _ : IsGalois ℚ Kℚ := by rwa [hKℚ_eq_F]
  have hempty : IsEmpty ((Kℚ ≃ₐ[ℚ] Kℚ) ≃* DihedralGroup 3) := ⟨fun e ↦ by
    have hcard := Nat.card_congr e.toEquiv
    rw [IsGalois.card_aut_eq_finrank ℚ Kℚ, hfin_Kℚ, DihedralGroup.nat_card] at hcard
    omega⟩
  exact ⟨hcf, by decide, by decide, by norm_num, hfin_FK, hfin_Kℚ, hempty⟩

/-- For a primitive cube root of unity `ε` in a characteristic-zero field `E`, `F = ℚ(ε)`,
`K = F(β)` with `β ^ 3 = α` (`α : ℤ`), and distinct odd primes `p, q` with `p ≡ 1 (mod 4)` or
`q ≡ 1 (mod 4)` and `legendreSym q p = -1`, the quaternion algebra `ℍ[K, p, q]` is a division
algebra if and only if `legendreSym p (-3) = 1` or `legendreSym q (-3) = 1`. -/
theorem isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_one_iff
    {E : Type*} [Field E] [CharZero E] {ε : E} (hε : IsPrimitiveRoot ε 3)
    {α : ℤ} {β : E} (hβ : β ^ 3 = (α : E))
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hleg : legendreSym q (p : ℤ) = -1) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym p (-3 : ℤ) = 1 ∨ legendreSym q (-3 : ℤ) = 1 := by
  intro F K
  let _ : NumberField F := numberField_adjoin_primRootThree hε
  have hodd : Odd (Module.finrank F K) := odd_finrank_adjoin_cubeRoot hε hβ
  have hdiscr : NumberField.discr F = -3 := discr_adjoin_primRootThree hε
  have hF2 : Module.finrank ℚ F = 2 :=
    (isQuadraticFieldWithRadicand_iff.mp (isQuadraticFieldWithRadicand_adjoin_primRootThree hε)).1
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank hodd
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero,
    isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff hF2 hp2 hq2 hpq hmod hleg, hdiscr]

/-- For a primitive cube root of unity `ε` in a characteristic-zero field `E`, `F = ℚ(ε)`,
`K = F(β)` with `β ^ 3 = α` (`α : ℤ`), and a prime `p ≡ 3 (mod 8)`, the quaternion algebra
`ℍ[K, p, 2]` is a division algebra if and only if `legendreSym p (-3) = 1`. -/
theorem isDivisionQuaternion_adjoin_cubeRoot_prime_two_of_mod_eight_eq_three_iff
    {E : Type*} [Field E] [CharZero E] {ε : E} (hε : IsPrimitiveRoot ε 3)
    {α : ℤ} {β : E} (hβ : β ^ 3 = (α : E))
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    IsDivisionQuaternion K (p : K) 2 ↔ legendreSym p (-3 : ℤ) = 1 := by
  intro F K
  let _ : NumberField F := numberField_adjoin_primRootThree hε
  have hodd : Odd (Module.finrank F K) := odd_finrank_adjoin_cubeRoot hε hβ
  have hsf : Squarefree (-3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.squarefree
  have hdiscr : NumberField.discr F = -3 := discr_adjoin_primRootThree hε
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  have h2F : ((2 : ℕ) : F) = (2 : F) := by norm_num
  rw [← h2K, isDivisionQuaternion_natCast_iff_of_odd_finrank hodd
        (Fact.out : p.Prime).ne_zero (by decide : (2 : ℕ) ≠ 0), h2F,
    isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff hsf (by decide)
      (isQuadraticFieldWithRadicand_adjoin_primRootThree hε) hp8, hdiscr]
  simp

/-- For a primitive cube root of unity `ε` in a characteristic-zero field `E`, `F = ℚ(ε)`,
`K = F(β)` with `β ^ 3 = α` (`α : ℤ`), and primes `p, q` with `p ≡ q ≡ 3 (mod 4)` and
`legendreSym p q ≠ 1`, the quaternion algebra `ℍ[K, p, q]` is a division algebra if and only if
`legendreSym p (-3) = 1`. -/
theorem isDivisionQuaternion_adjoin_cubeRoot_primes_of_mod_four_eq_three_iff
    {E : Type*} [Field E] [CharZero E] {ε : E} (hε : IsPrimitiveRoot ε 3)
    {α : ℤ} {β : E} (hβ : β ^ 3 = (α : E))
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) ≠ 1) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    IsDivisionQuaternion K (p : K) (q : K) ↔ legendreSym p (-3 : ℤ) = 1 := by
  intro F K
  let _ : NumberField F := numberField_adjoin_primRootThree hε
  have hodd : Odd (Module.finrank F K) := odd_finrank_adjoin_cubeRoot hε hβ
  have hsf : Squarefree (-3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.squarefree
  have hdiscr : NumberField.discr F = -3 := discr_adjoin_primRootThree hε
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank hodd
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero,
    isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hsf (by decide)
      (isQuadraticFieldWithRadicand_adjoin_primRootThree hε) hp4 hq4 hleg, hdiscr]
  simp

end CubicKummerExtensions

/-! ### 3. Division Criteria over Target Extensions of Quadratic Number Fields -/

section TargetExtensionCriteria

/-- For an odd integer `ℓ`, a quadratic number field `F`, a target extension `K / F`
(`IsTargetQuadraticExtension ℓ F K`), and distinct odd primes `p, q` with `p ≡ 1 (mod 4)` or
`q ≡ 1 (mod 4)` and `legendreSym q p = -1`, the quaternion algebra `ℍ[K, p, q]` is a division
algebra if and only if `legendreSym p (NumberField.discr F) = 1` or
`legendreSym q (NumberField.discr F) = 1`. -/
theorem isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_one_iff
    {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod : p % 4 = 1 ∨ q % 4 = 1) (hleg : legendreSym q (p : ℤ) = -1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr F) = 1 ∨ legendreSym q (NumberField.discr F) = 1 := by
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]
  exact isDivisionQuaternion_quadratic_primes_of_mod_four_eq_one_iff hF hp2 hq2 hpq hmod hleg

/-- For an odd integer `ℓ`, a squarefree integer `d ≠ 1`, a quadratic number field `F` with
radicand `d`, a target extension `K / F` (`IsTargetQuadraticExtension ℓ F K`), and a prime
`p ≡ 3 (mod 8)`, the quaternion algebra `ℍ[K, p, 2]` is a division algebra if and only if
`legendreSym p (NumberField.discr F) = 1` or `d % 8 = 1`. -/
theorem isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    IsDivisionQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1 := by
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  have h2F : ((2 : ℕ) : F) = (2 : F) := by norm_num
  rw [← h2K, isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (by decide : (2 : ℕ) ≠ 0), h2F]
  exact isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_three_iff hd hd1 hF hp8

/-- Companion dyadic division criterion for `ℍ[K, p, 2]` when `p ≡ 5 (mod 8)` over a target
extension `K / F` of a quadratic number field `F` with squarefree radicand `d ≠ 1`. -/
theorem isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_five_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    IsDivisionQuaternion K (p : K) 2 ↔
      legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1 := by
  have h2K : ((2 : ℕ) : K) = (2 : K) := by norm_num
  have h2F : ((2 : ℕ) : F) = (2 : F) := by norm_num
  rw [← h2K, isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (by decide : (2 : ℕ) ≠ 0), h2F]
  exact isDivisionQuaternion_quadratic_prime_two_of_mod_eight_eq_five_iff hd hd1 hF hp8

/-- For an odd integer `ℓ`, a squarefree integer `d ≠ 1`, a quadratic number field `F` with
radicand `d`, a target extension `K / F` (`IsTargetQuadraticExtension ℓ F K`), and primes `p, q`
with `p ≡ q ≡ 3 (mod 4)` and `legendreSym p q ≠ 1`, the quaternion algebra `ℍ[K, p, q]` is a
division algebra if and only if `legendreSym p (NumberField.discr F) = 1` or `d % 8 = 1`. -/
theorem isDivisionQuaternion_targetExtension_primes_of_mod_four_eq_three_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hleg : legendreSym p (q : ℤ) ≠ 1) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1 := by
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]
  exact isDivisionQuaternion_quadratic_primes_of_mod_four_eq_three_iff hd hd1 hF hp4 hq4 hleg

end TargetExtensionCriteria

/-! ### 4. Complete Prime-Pair Classification over Target Extensions -/

section MainTheoremClassification

/-- **Complete classification for distinct odd primes over target extensions.** For an odd integer
`ℓ`, a squarefree integer `d ≠ 1`, a quadratic number field `F` with radicand `d`, a target
extension `K / F` (`IsTargetQuadraticExtension ℓ F K`), and distinct odd primes `p ≠ q`,
`ℍ[K, p, q]` is a division algebra if and only if either `p` or `q` is `1 (mod 4)` with
`legendreSym q p = -1` and at least one of `p, q` splitting in `F`, or `p ≡ q ≡ 3 (mod 4)` and the
non-residue prime (with `legendreSym p q ≠ 1` or `legendreSym q p ≠ 1`) or `2` splits in `F`. -/
theorem isDivisionQuaternion_targetExtension_odd_primes_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      ((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr F) = 1 ∨
          legendreSym q (NumberField.discr F) = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr F) = 1 ∨ d % 8 = 1)))) := by
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]
  exact isDivisionQuaternion_quadratic_odd_primes_iff hd hd1 hF hp2 hq2 hpq

/-- **Complete classification for all positive primes over target extensions.** For an odd integer
`ℓ`, a squarefree integer `d ≠ 1`, a quadratic number field `F` with radicand `d`, a target
extension `K / F` (`IsTargetQuadraticExtension ℓ F K`), and arbitrary primes `p, q` (distinct or
equal, even or odd), `ℍ[K, p, q]` is a division algebra if and only if one of the four explicit
arithmetic conditions holds. -/
theorem isDivisionQuaternion_targetExtension_primes_iff
    {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) {ℓ : ℕ} (hℓ : Odd ℓ)
    {F : Type*} [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra F K]
    (hK : IsTargetQuadraticExtension ℓ F K)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    IsDivisionQuaternion K (p : K) (q : K) ↔
      (p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ (p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
        (legendreSym p (NumberField.discr F) = 1 ∨
          legendreSym q (NumberField.discr F) = 1)) ∨
      (q = 2 ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧
        (legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1)) ∨
      (p = 2 ∧ (q % 8 = 3 ∨ q % 8 = 5) ∧
        (legendreSym q (NumberField.discr F) = 1 ∨ d % 8 = 1)) ∨
      (p % 4 = 3 ∧ q % 4 = 3 ∧
        ((legendreSym p (q : ℤ) ≠ 1 ∧
            (legendreSym p (NumberField.discr F) = 1 ∨ d % 8 = 1)) ∨
         (legendreSym q (p : ℤ) ≠ 1 ∧
            (legendreSym q (NumberField.discr F) = 1 ∨ d % 8 = 1)))) := by
  rw [isDivisionQuaternion_natCast_iff_of_odd_finrank
        (odd_finrank_of_isTargetQuadraticExtension hℓ hK)
        (Fact.out : p.Prime).ne_zero (Fact.out : q.Prime).ne_zero]
  exact isDivisionQuaternion_quadratic_primes_iff hd hd1 hF

end MainTheoremClassification

/-! ### 5. Statement-Discrepancy Counterexamples and Joint Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

/-- The literal three-case odd-prime disjunction tested by the counterexamples below. -/
def LiteralOddPrimeDisjunction (d discrF : ℤ) (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
      (legendreSym p discrF = 1 ∨ legendreSym q discrF = 1)) ∨
    (p % 8 = 3 ∧ (legendreSym p discrF = 1 ∨ d % 8 = 1)) ∨
    (p % 4 = 3 ∧ q % 4 = 3 ∧ legendreSym p (q : ℤ) ≠ 1 ∧
      (legendreSym p discrF = 1 ∨ d % 8 = 1))

/-- Definitional unfolding of `LiteralOddPrimeDisjunction`. -/
theorem literalOddPrimeDisjunction_def (d discrF : ℤ) (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    LiteralOddPrimeDisjunction d discrF p q =
      (((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
          (legendreSym p discrF = 1 ∨ legendreSym q discrF = 1)) ∨
        (p % 8 = 3 ∧ (legendreSym p discrF = 1 ∨ d % 8 = 1)) ∨
        (p % 4 = 3 ∧ q % 4 = 3 ∧ legendreSym p (q : ℤ) ≠ 1 ∧
          (legendreSym p discrF = 1 ∨ d % 8 = 1))) := by
  rfl

@[simp]
theorem literalOddPrimeDisjunction_iff {d discrF : ℤ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    LiteralOddPrimeDisjunction d discrF p q ↔
      ((p % 4 = 1 ∨ q % 4 = 1) ∧ legendreSym q (p : ℤ) = -1 ∧
          (legendreSym p discrF = 1 ∨ legendreSym q discrF = 1)) ∨
        (p % 8 = 3 ∧ (legendreSym p discrF = 1 ∨ d % 8 = 1)) ∨
        (p % 4 = 3 ∧ q % 4 = 3 ∧ legendreSym p (q : ℤ) ≠ 1 ∧
          (legendreSym p discrF = 1 ∨ d % 8 = 1)) := by
  rfl

private lemma exists_concrete_cubic_dihedral_sepClosure :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ))
      (K : IntermediateField F (SeparableClosure ℚ))
      (_ : NumberField F) (_ : NumberField K),
      IsQuadraticFieldWithRadicand (-3) F ∧
        NumberField.discr F = -3 ∧
        IsDihedralPrimeExtension 3 F K ∧
        IsTargetQuadraticExtension 3 F K := by
  obtain ⟨ε, β, hε, hβ, hfin_FK, -, hGal_Kℚ, ⟨eDih_Kℚ⟩⟩ :=
    exists_cubic_dihedral_three_witness (SeparableClosure ℚ)
  let F : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ ({ε} : Set (SeparableClosure ℚ))
  let K : IntermediateField F (SeparableClosure ℚ) :=
    IntermediateField.adjoin F ({β} : Set (SeparableClosure ℚ))
  let Kℚ : IntermediateField ℚ (SeparableClosure ℚ) := K.restrictScalars ℚ
  let hNF_F : NumberField F := numberField_adjoin_primRootThree hε
  obtain ⟨-, hNF_K, -⟩ := finiteDimensional_and_odd_finrank_adjoin_cubeRoot hε hβ
  have hF_rad : IsQuadraticFieldWithRadicand (-3) F :=
    isQuadraticFieldWithRadicand_adjoin_primRootThree hε
  have hF_discr : NumberField.discr F = -3 := discr_adjoin_primRootThree hε
  have _ : IsGalois ℚ Kℚ := hGal_Kℚ
  let e : K ≃ₐ[ℚ] Kℚ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun q ↦ by
        apply Subtype.ext
        exact (map_ratCast K.val q).trans (map_ratCast Kℚ.val q).symm }
  have _ : Normal ℚ K := Normal.of_algEquiv e.symm
  have hGal_K : IsGalois ℚ K := ⟨⟩
  have hDih_K : IsDihedralPrimeExtension 3 F K :=
    isDihedralPrimeExtension_iff.mpr
      ⟨hGal_K, ⟨(AlgEquiv.autCongr e).trans eDih_Kℚ⟩, hfin_FK⟩
  exact ⟨F, K, hNF_F, hNF_K, hF_rad, hF_discr, hDih_K,
    isTargetQuadraticExtension_iff.mpr (Or.inl hDih_K)⟩

private lemma legendreSym_nineteen_neg_three :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    legendreSym 19 (-3 : ℤ) = 1 := by
  intro _
  exact (legendreSym.eq_one_iff 19 (by decide)).mpr ⟨4, by decide⟩

private lemma legendreSym_seventeen_nineteen :
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    legendreSym 17 (19 : ℤ) = 1 := by
  intro _
  exact (legendreSym.eq_one_iff 17 (by decide)).mpr ⟨6, by decide⟩

private lemma legendreSym_three_seven :
    legendreSym 3 (7 : ℤ) = 1 :=
  (legendreSym.eq_one_iff 3 (by decide)).mpr ⟨1, by decide⟩

private lemma legendreSym_seven_neg_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 (-3 : ℤ) = 1 := by
  intro _
  exact (legendreSym.eq_one_iff 7 (by decide)).mpr ⟨2, by decide⟩

private lemma legendreSym_seven_three :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 (3 : ℤ) = -1 := by
  intro _
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := 7)
    (by decide) (by decide)
  rw [show ((7 : ℕ) : ℤ) = (7 : ℤ) from rfl, legendreSym_three_seven] at hrec
  exact hrec

private lemma legendreSym_three_neg_three :
    legendreSym 3 (-3 : ℤ) = 0 :=
  (legendreSym.eq_zero_iff 3 (-3 : ℤ)).mpr (by decide)

private lemma legendreSym_thirteen_three :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    legendreSym 13 (3 : ℤ) = 1 := by
  intro _
  exact (legendreSym.eq_one_iff 13 (by decide)).mpr ⟨4, by decide⟩

private lemma isSplitQuaternion_rat_nineteen_seventeen :
    IsSplitQuaternion ℚ (19 : ℚ) (17 : ℚ) := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact (ratReducedDiscr_primes_eq_one_of_mod_four_eq_one (p := 19) (q := 17)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) legendreSym_seventeen_nineteen).2

private lemma isSplitQuaternion_rat_three_thirteen :
    IsSplitQuaternion ℚ (3 : ℚ) (13 : ℚ) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact (ratReducedDiscr_primes_eq_one_of_mod_four_eq_one (p := 3) (q := 13)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) legendreSym_thirteen_three).2

/-- Counterexample showing that the dyadic criterion `legendreSym p (discr F) = 1 ∨ d % 8 = 1`
for a prime `p ≡ 3 (mod 8)` fails when the second parameter `2` is replaced by an arbitrary odd
prime `q`: over the degree-`6` dihedral extension `K = ℚ(ε, ∛2)` of `F = ℚ(√-3)` with `(p, q) =
(19, 17)`, `19 ≡ 3 (mod 8)` and `legendreSym 19 (NumberField.discr F) = 1`, yet `ℍ[K, 19, 17]`
splits and is not a division algebra. -/
theorem counterexample_prop_3_7_unbound_q :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ))
      (K : IntermediateField F (SeparableClosure ℚ))
      (_ : NumberField F) (_ : NumberField K),
      Squarefree (-3 : ℤ) ∧ (-3 : ℤ) ≠ 1 ∧ Nat.Prime 3 ∧ Odd 3 ∧
        IsQuadraticFieldWithRadicand (-3) F ∧ IsTargetQuadraticExtension 3 F K ∧
        Nat.Prime 19 ∧ Nat.Prime 17 ∧ 19 % 8 = 3 ∧
        (legendreSym 19 (NumberField.discr F) = 1 ∨ (-3 : ℤ) % 8 = 1) ∧
        ¬ IsDivisionQuaternion K (19 : K) (17 : K) := by
  intro _
  obtain ⟨F, K, hNF_F, hNF_K, hF_rad, hF_discr, -, hK_tgt⟩ :=
    exists_concrete_cubic_dihedral_sepClosure
  have hcharK : ringChar K ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hsplitK : IsSplitQuaternion K (19 : K) (17 : K) := by
    simpa only [map_ofNat] using isSplitQuaternion_rat_nineteen_seventeen.baseChange K
  have hnot_div : ¬ IsDivisionQuaternion K (19 : K) (17 : K) :=
    (isSplitQuaternion_iff_not_isDivisionQuaternion hcharK (by norm_num) (by norm_num)).mp hsplitK
  refine ⟨F, K, hNF_F, hNF_K, Int.squarefree_natAbs.mp Nat.prime_three.squarefree, by decide,
    Nat.prime_three, by decide, hF_rad, hK_tgt, by decide, by decide, by decide,
    Or.inl (hF_discr ▸ legendreSym_nineteen_neg_three), hnot_div⟩

/-- Counterexample to the unguarded second branch of the literal three-case odd-prime disjunction:
for the degree-`6` dihedral extension `K = ℚ(ε, ∛2)` of `F = ℚ(√-3)` and distinct odd primes
`(p, q) = (19, 17)`, `LiteralOddPrimeDisjunction (-3) (NumberField.discr F) 19 17` holds while
`ℍ[K, 19, 17]` splits. -/
theorem counterexample_thm_3_9_case2_odd_primes :
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ))
      (K : IntermediateField F (SeparableClosure ℚ))
      (_ : NumberField F) (_ : NumberField K),
      IsQuadraticFieldWithRadicand (-3) F ∧ IsTargetQuadraticExtension 3 F K ∧
        LiteralOddPrimeDisjunction (-3) (NumberField.discr F) 19 17 ∧
        ¬ IsDivisionQuaternion K (19 : K) (17 : K) := by
  intro _ _
  obtain ⟨F, K, hNF_F, hNF_K, -, -, -, -, hF_rad, hK_tgt, -, -, h19_8, hcond, hnot_div⟩ :=
    counterexample_prop_3_7_unbound_q
  exact ⟨F, K, hNF_F, hNF_K, hF_rad, hK_tgt,
    literalOddPrimeDisjunction_iff.mpr (Or.inr (Or.inl ⟨h19_8, hcond⟩)), hnot_div⟩

/-- Counterexample to the asymmetric third branch of the literal three-case odd-prime disjunction:
for the degree-`6` dihedral extension `K = ℚ(ε, ∛2)` of `F = ℚ(√-3)` and distinct odd primes
`(p, q) = (3, 7)`, `LiteralOddPrimeDisjunction (-3) (NumberField.discr F) 3 7` is false while
`ℍ[K, 3, 7]` is a division algebra. -/
theorem counterexample_thm_3_9_case3_asymmetric :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ))
      (K : IntermediateField F (SeparableClosure ℚ))
      (_ : NumberField F) (_ : NumberField K),
      IsQuadraticFieldWithRadicand (-3) F ∧ IsTargetQuadraticExtension 3 F K ∧
        IsDivisionQuaternion K (3 : K) (7 : K) ∧
        ¬ LiteralOddPrimeDisjunction (-3) (NumberField.discr F) 3 7 := by
  intro _
  obtain ⟨F, K, hNF_F, hNF_K, hF_rad, hF_discr, -, hK_tgt⟩ :=
    exists_concrete_cubic_dihedral_sepClosure
  have hsf : Squarefree (-3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.squarefree
  have hleg73 : legendreSym 7 ((3 : ℕ) : ℤ) ≠ 1 := by
    rw [show ((3 : ℕ) : ℤ) = (3 : ℤ) from rfl, legendreSym_seven_three]; decide
  have hdiv : IsDivisionQuaternion K (3 : K) (7 : K) := by
    have h := (isDivisionQuaternion_targetExtension_odd_primes_iff (d := -3) hsf (by decide)
      (by decide : Odd 3) hF_rad hK_tgt (p := 3) (q := 7) (by decide) (by decide) (by decide)).mpr
      (Or.inr ⟨by decide, by decide,
        Or.inr ⟨hleg73, Or.inl (hF_discr ▸ legendreSym_seven_neg_three)⟩⟩)
    simpa only [Nat.cast_ofNat] using h
  have hnot_lit : ¬ LiteralOddPrimeDisjunction (-3) (NumberField.discr F) 3 7 := by
    rw [literalOddPrimeDisjunction_iff, hF_discr, legendreSym_three_neg_three,
      show ((7 : ℕ) : ℤ) = (7 : ℤ) from rfl, legendreSym_three_seven]
    decide
  exact ⟨F, K, hNF_F, hNF_K, hF_rad, hK_tgt, hdiv, hnot_lit⟩

/-- Joint intended-domain non-vacuity witness for the dihedral branch: inside `SeparableClosure ℚ`,
there exist a quadratic field `F` with radicand `-3` and a degree-`3` dihedral extension `K / F`
(`IsDihedralPrimeExtension 3 F K`, hence `IsTargetQuadraticExtension 3 F K`) such that
`ℍ[K, 7, 3]` is a division algebra and `ℍ[K, 19, 17]` splits. -/
theorem witness_main_theorem_dihedral_branch :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ))
      (K : IntermediateField F (SeparableClosure ℚ))
      (_ : NumberField F) (_ : NumberField K),
      IsQuadraticFieldWithRadicand (-3) F ∧
        IsDihedralPrimeExtension 3 F K ∧
        IsTargetQuadraticExtension 3 F K ∧
        IsDivisionQuaternion K (7 : K) (3 : K) ∧
        IsSplitQuaternion K (19 : K) (17 : K) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨F, K, hNF_F, hNF_K, hF_rad, hF_discr, hDih, hTgt⟩ :=
    exists_concrete_cubic_dihedral_sepClosure
  have hsf : Squarefree (-3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.squarefree
  have hleg73 : legendreSym 7 ((3 : ℕ) : ℤ) ≠ 1 := by
    rw [show ((3 : ℕ) : ℤ) = (3 : ℤ) from rfl, legendreSym_seven_three]; decide
  have hdiv : IsDivisionQuaternion K (7 : K) (3 : K) := by
    have h := (isDivisionQuaternion_targetExtension_odd_primes_iff (d := -3) hsf (by decide)
      (by decide : Odd 3) hF_rad hTgt (p := 7) (q := 3) (by decide) (by decide) (by decide)).mpr
      (Or.inr ⟨by decide, by decide,
        Or.inl ⟨hleg73, Or.inl (hF_discr ▸ legendreSym_seven_neg_three)⟩⟩)
    simpa only [Nat.cast_ofNat] using h
  have hsplit : IsSplitQuaternion K (19 : K) (17 : K) := by
    simpa only [map_ofNat] using isSplitQuaternion_rat_nineteen_seventeen.baseChange K
  exact ⟨F, K, hNF_F, hNF_K, hF_rad, hDih, hTgt, hdiv, hsplit⟩

/-- Joint intended-domain non-vacuity witness for the unramified abelian branch: over
`F = ℚ(√-23)` (`QuadraticAlgebra ℚ (-23) 0`), there exists a degree-`3` everywhere-unramified
abelian extension `K / F` (`IsUnramifiedAbelianEllExtension 3 F K`, hence
`IsTargetQuadraticExtension 3 F K`) such that `ℍ[K, 3, 2]` is a division algebra and
`ℍ[K, 3, 13]` splits. -/
theorem witness_main_theorem_unramified_abelian_branch :
    let hsf : Squarefree (-((23 : ℕ) : ℤ)) :=
      Int.squarefree_natAbs.mp (by decide : Nat.Prime 23).squarefree
    let _ : Fact (¬ IsSquare (-((23 : ℕ) : ℤ))) :=
      ⟨not_isSquare_of_squarefree_ne_one hsf (by decide)⟩
    let _ : Fact (¬ IsSquare ((-((23 : ℕ) : ℤ) : ℚ))) :=
      ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hsf (by decide))⟩
    ∃ (K : IntermediateField (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0)
        (SeparableClosure (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0)))
      (_ : NumberField K),
      IsQuadraticFieldWithRadicand (-((23 : ℕ) : ℤ))
          (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) ∧
        IsUnramifiedAbelianEllExtension 3 (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) K ∧
        IsTargetQuadraticExtension 3 (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) K ∧
        IsDivisionQuaternion K (3 : K) (2 : K) ∧
        IsSplitQuaternion K (3 : K) (13 : K) := by
  intro hsf _ _
  have hF_rad : IsQuadraticFieldWithRadicand (-((23 : ℕ) : ℤ))
      (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) :=
    isQuadraticFieldWithRadicand_quadraticAlgebra hsf (by decide)
  obtain ⟨K, hNF_K, hUnr, -⟩ := exists_isUnramifiedAbelianThreeExtension_sqrt_neg_23
  have hTgt : IsTargetQuadraticExtension 3
      (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) K :=
    isTargetQuadraticExtension_iff.mpr (Or.inr hUnr)
  have hdiv : IsDivisionQuaternion K (3 : K) (2 : K) := by
    have h := (isDivisionQuaternion_targetExtension_prime_two_of_mod_eight_eq_three_iff hsf
      (by decide) (by decide : Odd 3) hF_rad hTgt (p := 3) (by decide)).mpr (Or.inr (by decide))
    simpa only [Nat.cast_ofNat] using h
  have hsplit : IsSplitQuaternion K (3 : K) (13 : K) := by
    simpa only [map_ofNat] using isSplitQuaternion_rat_three_thirteen.baseChange K
  exact ⟨K, hNF_K, hF_rad, hUnr, hTgt, hdiv, hsplit⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2004_01040
