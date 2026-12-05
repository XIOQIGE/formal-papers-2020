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

public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import Mathlib.Algebra.QuadraticAlgebra.Rat
import Mathlib.FieldTheory.PolynomialGaloisGroup
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.UnramifiedTower
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.GroupTheory.FiniteAbelian.Quotient

/-!
# Quadratic Field Extensions, Cubic Kummer Extensions, and Target Extension Predicates

This file formalizes the field-extension infrastructure of Section 3 of Vincenzo Acciaro, Diana
Savin, Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some extensions of
quadratic number fields"* (`arXiv:2004.01040v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2004_01040.IsCubefreeInt`: cubefree integers `α : ℤ`, meaning no prime cube
  `p ^ 3` divides `α`.
* `Papers.arxiv_2004_01040.IsQuadraticFieldWithRadicand`: quadratic extensions of `ℚ` presented
  by a square root of `d : ℤ`, together with model equivalence and discriminant formulas.
* `Papers.arxiv_2004_01040.finiteDimensional_and_odd_finrank_adjoin_cubeRoot`: for a primitive
  cube root of unity `ε` and an integer `α`, adjoining a cube root of `α` to `ℚ(ε)` yields an
  odd-degree number field extension, accompanied by a concrete degree-`6` `S₃ ≃ DihedralGroup 3`
  witness for `α = 2` (`exists_cubic_dihedral_three_witness`).
* `Papers.arxiv_2004_01040.IsDihedralPrimeExtension`,
  `Papers.arxiv_2004_01040.IsUnramifiedAbelianEllExtension`, and
  `Papers.arxiv_2004_01040.IsTargetQuadraticExtension`: the two target classes of odd-degree
  extensions of quadratic fields, together with Hilbert class field witnesses and the explicit
  class-number-divisibility witness on `ℚ(√-23)` at `ℓ = 3`.

## Source correspondence

* Section 3, Propositions 3.2–3.4: `IsCubefreeInt`, `IsQuadraticFieldWithRadicand`, and cubic Kummer
  extensions over `ℚ(ε)`.
* Section 3, Propositions 3.6–3.8 and Theorem 3.9 (–):
  `IsDihedralPrimeExtension`, `IsUnramifiedAbelianEllExtension`, and `IsTargetQuadraticExtension`.

## Formalization Notes

None in this module (see `MainResults.lean` and `README.md#formalization-notes` for the `α = -1`
cubic Kummer note).
-/

public section

open Polynomial IntermediateField NumberField IsDedekindDomain
open scoped QuadraticAlgebra nonZeroDivisors Pointwise

namespace Papers.arxiv_2004_01040

/-! ### Part 1: Cubefree integers, quadratic radicands, and cubic Kummer extensions over `ℚ(ε)` -/

/-- An integer `α` is cubefree if no prime cube `p ^ 3` divides `α`. -/
def IsCubefreeInt (α : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ α

theorem isCubefreeInt_def (α : ℤ) :
    IsCubefreeInt α ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ α :=
  Iff.rfl

@[simp, grind =]
theorem isCubefreeInt_iff {α : ℤ} :
    IsCubefreeInt α ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 3 ∣ α :=
  Iff.rfl

/-- `2` is cubefree as an integer. -/
theorem isCubefreeInt_two : IsCubefreeInt 2 := by
  rw [isCubefreeInt_iff]
  intro p hp hdvd
  have hp2 : p ^ 3 ≤ 2 := by
    have hnat : p ^ 3 ∣ 2 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
    exact Nat.le_of_dvd (by decide) hnat
  have hp_ge := hp.two_le
  have : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp_ge 3
  omega

/-- A characteristic-zero field `F` is a quadratic field with radicand `d : ℤ` if `[F : ℚ] = 2`
and `F` contains a square root of `d`. -/
def IsQuadraticFieldWithRadicand (d : ℤ) (F : Type*) [Field F] [CharZero F] : Prop :=
  Module.finrank ℚ F = 2 ∧ ∃ θ : F, θ ^ 2 = (d : F)

theorem isQuadraticFieldWithRadicand_def (d : ℤ) (F : Type*) [Field F] [CharZero F] :
    IsQuadraticFieldWithRadicand d F ↔ Module.finrank ℚ F = 2 ∧ ∃ θ : F, θ ^ 2 = (d : F) :=
  Iff.rfl

@[simp]
theorem isQuadraticFieldWithRadicand_iff {d : ℤ} {F : Type*} [Field F] [CharZero F] :
    IsQuadraticFieldWithRadicand d F ↔ Module.finrank ℚ F = 2 ∧ ∃ θ : F, θ ^ 2 = (d : F) :=
  Iff.rfl

/-- A squarefree integer distinct from `1` is not a square in `ℤ`. -/
theorem not_isSquare_of_squarefree_ne_one {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    ¬ IsSquare d := by
  rintro ⟨m, rfl⟩
  rcases Int.isUnit_iff.mp (hd m dvd_rfl) with rfl | rfl <;> exact hd1 (by norm_num)

/-- For a squarefree integer `d ≠ 1`, the rational quadratic algebra `QuadraticAlgebra ℚ d 0`
satisfies `IsQuadraticFieldWithRadicand d`. -/
theorem isQuadraticFieldWithRadicand_quadraticAlgebra {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    let _ : Fact (¬ IsSquare (d : ℚ)) :=
      ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hd hd1)⟩
    IsQuadraticFieldWithRadicand d (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hd hd1⟩
  let _ : Fact (¬ IsSquare (d : ℚ)) :=
    ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hd hd1)⟩
  have hMod : (@Algebra.toModule ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) _ _ DivisionRing.toRatAlgebra) =
      (@Algebra.toModule ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) _ _ QuadraticAlgebra.instAlgebra) :=
    congrArg (@Algebra.toModule ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) _ _) (Subsingleton.elim _ _)
  rw [isQuadraticFieldWithRadicand_iff]
  refine ⟨?_, QuadraticAlgebra.omega, ?_⟩
  · rw [hMod]
    exact QuadraticAlgebra.finrank_eq_two (d : ℚ) 0
  · simpa using QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := d)

private theorem not_mem_rat_of_sq_eq_intCast {d : ℤ} {F : Type*} [Field F] [CharZero F]
    (hd : Squarefree d) (hd1 : d ≠ 1) {θ : F} (hθ : θ ^ 2 = (d : F)) :
    θ ∉ Set.range (algebraMap ℚ F) := by
  rintro ⟨q, rfl⟩
  have hq : (d : ℚ) = q * q := by
    rw [← sq]
    exact (algebraMap ℚ F).injective (by simpa [map_pow] using hθ.symm)
  exact (Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hd hd1)) ⟨q, hq⟩

/-- Every number field `F` satisfying `IsQuadraticFieldWithRadicand d F` for squarefree `d ≠ 1` is
`ℚ`-isomorphic to `QuadraticAlgebra ℚ d 0`. -/
theorem nonempty_algEquiv_quadraticAlgebra_of_isQuadraticFieldWithRadicand {d : ℤ}
    (hd : Squarefree d) (hd1 : d ≠ 1) (F : Type*) [Field F] [NumberField F]
    (hF : IsQuadraticFieldWithRadicand d F) :
    Nonempty (F ≃ₐ[ℚ] QuadraticAlgebra ℚ (d : ℚ) 0) := by
  rw [isQuadraticFieldWithRadicand_iff] at hF
  obtain ⟨hfin, θ, hθ⟩ := hF
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hfin⟩
  obtain ⟨η, hmin, -⟩ :=
    NumberField.exists_gen_of_sq_eq_intCast hθ (not_mem_rat_of_sq_eq_intCast hd hd1 hθ)
  exact NumberField.nonempty_algEquiv_quadraticAlgebra hfin hmin

/-- The discriminant of any number field `F` with `IsQuadraticFieldWithRadicand d F` (`d`
squarefree, `d ≠ 1`) is `d` when `d ≡ 1 (mod 4)` and `4 * d` otherwise. -/
theorem discr_eq_of_isQuadraticFieldWithRadicand {d : ℤ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (F : Type*) [Field F] [NumberField F] (hF : IsQuadraticFieldWithRadicand d F) :
    NumberField.discr F = if d % 4 = 1 then d else 4 * d := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_ne_one hd hd1⟩
  obtain ⟨e⟩ := nonempty_algEquiv_quadraticAlgebra_of_isQuadraticFieldWithRadicand hd hd1 F hF
  rw [NumberField.discr_eq_discr_of_algEquiv F e]
  split_ifs with hd4
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hd hd4
  · exact QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hd hd4

/-! #### Cubic Kummer extensions over `ℚ(ε)` -/

section PrimRootThree

variable {E : Type*} [Field E] [CharZero E]

omit [CharZero E] in
/-- In any field `E`, if `ε` is a primitive cube root of unity, then `(2 * ε + 1) ^ 2 = -3`. -/
theorem sq_two_mul_add_one_of_isPrimitiveRoot_three {ε : E} (hε : IsPrimitiveRoot ε 3) :
    (2 * ε + 1) ^ 2 = (-3 : E) := by
  have hsum : 1 + ε + ε ^ 2 = 0 := by
    have h := hε.geom_sum_eq_zero (by decide : 1 < 3)
    simpa [Finset.sum_range_succ] using h
  linear_combination 4 * hsum

/-- The subfield `ℚ(ε)` generated by a primitive cube root of unity `ε` in `E` is a number field. -/
theorem numberField_adjoin_primRootThree {ε : E} (hε : IsPrimitiveRoot ε 3) :
    NumberField (IntermediateField.adjoin ℚ ({ε} : Set E)) := by
  have : IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ ({ε} : Set E)) :=
    hε.isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({ε} : Set E)) :=
    IsCyclotomicExtension.finiteDimensional {3} ℚ (IntermediateField.adjoin ℚ ({ε} : Set E))
  exact NumberField.of_module_finite ℚ (IntermediateField.adjoin ℚ ({ε} : Set E))

/-- The subfield `ℚ(ε)` generated by a primitive cube root of unity `ε` is a quadratic field with
radicand `-3`. -/
theorem isQuadraticFieldWithRadicand_adjoin_primRootThree {ε : E} (hε : IsPrimitiveRoot ε 3) :
    IsQuadraticFieldWithRadicand (-3) (IntermediateField.adjoin ℚ ({ε} : Set E)) := by
  let F := IntermediateField.adjoin ℚ ({ε} : Set E)
  have hcyc : IsCyclotomicExtension {3} ℚ F := hε.isCyclotomicExtension_adjoin_singleton
  have hMod : (@Algebra.toModule ℚ F _ _ DivisionRing.toRatAlgebra) =
      (@Algebra.toModule ℚ F _ _ F.toSubalgebra.algebra) :=
    congrArg (@Algebra.toModule ℚ F _ _) (Subsingleton.elim _ _)
  have hfin : @Module.finrank ℚ F _ _ DivisionRing.toRatAlgebra.toModule = 2 := by
    rw [hMod]
    change Module.finrank ℚ F = 2
    rw [IsCyclotomicExtension.finrank (n := 3) F
      (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))]
    decide
  rw [isQuadraticFieldWithRadicand_iff]
  refine ⟨hfin, 2 * ⟨ε, subset_adjoin ℚ ({ε} : Set E) (Set.mem_singleton ε)⟩ + 1, ?_⟩
  apply Subtype.ext
  push_cast
  exact sq_two_mul_add_one_of_isPrimitiveRoot_three hε

private theorem squarefree_neg_three : Squarefree (-3 : ℤ) :=
  Int.squarefree_natAbs.mp Nat.prime_three.squarefree

/-- The subfield `ℚ(ε)` is `ℚ`-isomorphic to `QuadraticAlgebra ℚ (-3) 0`. -/
theorem nonempty_algEquiv_adjoin_primRootThree {ε : E} (hε : IsPrimitiveRoot ε 3) :
    Nonempty (IntermediateField.adjoin ℚ ({ε} : Set E) ≃ₐ[ℚ] QuadraticAlgebra ℚ (-3 : ℚ) 0) := by
  let _ : NumberField (IntermediateField.adjoin ℚ ({ε} : Set E)) :=
    numberField_adjoin_primRootThree hε
  exact nonempty_algEquiv_quadraticAlgebra_of_isQuadraticFieldWithRadicand squarefree_neg_three
    (by decide) _ (isQuadraticFieldWithRadicand_adjoin_primRootThree hε)

/-- The discriminant of `ℚ(ε)` is `-3`. -/
theorem discr_adjoin_primRootThree {ε : E} (hε : IsPrimitiveRoot ε 3) :
    let _ : NumberField (IntermediateField.adjoin ℚ ({ε} : Set E)) :=
      numberField_adjoin_primRootThree hε
    NumberField.discr (IntermediateField.adjoin ℚ ({ε} : Set E)) = -3 := by
  intro instNF
  rw [discr_eq_of_isQuadraticFieldWithRadicand squarefree_neg_three (by decide) _
    (isQuadraticFieldWithRadicand_adjoin_primRootThree hε)]
  decide

/-- Adjoining a cube root `β` of an integer `α` to `F = ℚ(ε)` produces a finite extension `K / F`
which is a number field of odd relative degree `[K : F]` (namely `1` or `3`). -/
theorem finiteDimensional_and_odd_finrank_adjoin_cubeRoot {ε : E} (hε : IsPrimitiveRoot ε 3)
    {α : ℤ} {β : E} (hβ : β ^ 3 = (α : E)) :
    let F := IntermediateField.adjoin ℚ ({ε} : Set E)
    let K := IntermediateField.adjoin F ({β} : Set E)
    FiniteDimensional F K ∧ NumberField K ∧ Odd (Module.finrank F K) := by
  intro F K
  let _ : NumberField F := numberField_adjoin_primRootThree hε
  have hβ_int : IsIntegral F β := by
    refine ⟨X ^ 3 - C (α : F), monic_X_pow_sub_C (α : F) (by decide), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_intCast, hβ, sub_self]
  have hFD : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional hβ_int
  have hNF : NumberField K := NumberField.of_module_finite F K
  refine ⟨hFD, hNF, ?_⟩
  let εF : F := ⟨ε, subset_adjoin ℚ ({ε} : Set E) (Set.mem_singleton ε)⟩
  have hεF : IsPrimitiveRoot εF 3 :=
    IsPrimitiveRoot.of_map_of_injective hε F.val.injective
  let βK : K := ⟨β, subset_adjoin F ({β} : Set E) (Set.mem_singleton β)⟩
  have hβK : βK ^ 3 = algebraMap F K (α : F) := by
    ext
    simpa using hβ
  have hgen : F⟮βK⟯ = (⊤ : IntermediateField F K) := by
    apply IntermediateField.lift_injective
    ext x
    simp [K, βK]
  obtain ⟨_, _, hdvd, -⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hεF hβK hgen
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · rw [h1]; exact odd_one
  · rw [h3]; decide

end PrimRootThree

/-- `Equiv.Perm (Fin 3)` is isomorphic as a group to `DihedralGroup 3`. -/
private noncomputable def permFinThreeMulEquivDihedralThree :
    Equiv.Perm (Fin 3) ≃* DihedralGroup 3 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hord : orderOf (s * t) = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · decide
    · decide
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

/-- Concrete degree-`6` `S₃ ≃ DihedralGroup 3` Kummer witness over `ℚ(ε)`: in any algebraically
closed characteristic-zero field `E`, there exist a primitive cube root of unity `ε ∈ E` and a
cube root `β ∈ E` of the cubefree integer `2` such that `F = ℚ(ε)` and `K = F(β)` satisfy
`[K : F] = 3`, `[K : ℚ] = 6`, `IsGalois ℚ K`, and `Gal(K / ℚ) ≃* DihedralGroup 3`. -/
theorem exists_cubic_dihedral_three_witness (E : Type*) [Field E] [CharZero E] [IsAlgClosed E] :
    ∃ (ε β : E), IsPrimitiveRoot ε 3 ∧ β ^ 3 = ((2 : ℤ) : E) ∧
      let F := IntermediateField.adjoin ℚ ({ε} : Set E)
      let K := IntermediateField.adjoin F ({β} : Set E)
      let Kℚ := K.restrictScalars ℚ
      Module.finrank F K = 3 ∧ Module.finrank ℚ Kℚ = 6 ∧ IsGalois ℚ Kℚ ∧
        Nonempty ((Kℚ ≃ₐ[ℚ] Kℚ) ≃* DihedralGroup 3) := by
  have : NeZero (3 : E) := ⟨by norm_num⟩
  obtain ⟨ε, hε⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 3
  let p : ℚ[X] := X ^ 3 - 2
  have hp_deg : p.natDegree = 3 := by
    change (X ^ 3 - 2 : ℚ[X]).natDegree = 3
    compute_degree!
  have hp_irr : Irreducible p := TauCeti.irreducible_X_pow_three_sub_two
  have hp_sep : p.Separable := hp_irr.separable
  have hp_splits : (p.map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  obtain ⟨β, hβ_eval⟩ := hp_splits.exists_eval_eq_zero
    (by rw [degree_map_eq_of_injective (algebraMap ℚ E).injective]; exact hp_irr.degree_pos.ne')
  have hβ2 : β ^ 3 = (2 : E) := by
    rw [eval_map, eval₂_sub, eval₂_X_pow, eval₂_ofNat] at hβ_eval
    exact sub_eq_zero.mp hβ_eval
  have hβ : β ^ 3 = ((2 : ℤ) : E) := by simpa using hβ2
  refine ⟨ε, β, hε, hβ, ?_⟩
  intro F K Kℚ
  let _ : NumberField F := numberField_adjoin_primRootThree hε
  obtain ⟨hFD, hNF, -⟩ := finiteDimensional_and_odd_finrank_adjoin_cubeRoot hε hβ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    norm_num at hβ2
  have hroot_mem (k : ℕ) : ε ^ k * β ∈ p.rootSet E := by
    rw [mem_rootSet_of_ne hp_irr.ne_zero, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_ofNat,
      mul_pow, ← pow_mul, mul_comm k 3, pow_mul, hε.pow_eq_one, one_pow, one_mul, hβ2, sub_self]
  have hβ_mem_Kℚ : β ∈ Kℚ := subset_adjoin F ({β} : Set E) (Set.mem_singleton β)
  have hε_mem_Kℚ : ε ∈ Kℚ :=
    K.algebraMap_mem ⟨ε, subset_adjoin ℚ ({ε} : Set E) (Set.mem_singleton ε)⟩
  have hF_le_Kℚ : F ≤ Kℚ := by
    rw [adjoin_simple_le_iff]
    exact hε_mem_Kℚ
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
        have : ε = ε * β / β := by rw [mul_div_cancel_right₀ _ hβ0]
        rw [this]
        exact div_mem hεβ hβ'
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin ℚ _ (by simpa using hroot_mem 0)
    · rw [adjoin_le_iff]
      intro x hx
      rw [mem_rootSet_of_ne hp_irr.ne_zero, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_ofNat,
        sub_eq_zero] at hx
      have hdiv : (x / β) ^ 3 = 1 := by
        rw [div_pow, hx, hβ2, div_self (by norm_num)]
      obtain ⟨k, -, hk⟩ := hε.eq_pow_of_pow_eq_one hdiv
      have hx_eq : x = ε ^ k * β := by rw [hk, div_mul_cancel₀ _ hβ0]
      rw [hx_eq]
      exact mul_mem (pow_mem hε_mem_Kℚ k) hβ_mem_Kℚ
  have hSF : p.IsSplittingField ℚ Kℚ := by
    rw [hKℚ_eq]
    exact IntermediateField.adjoin_rootSet_isSplittingField hp_splits
  have hFD_Kℚ : FiniteDimensional ℚ Kℚ := by
    let _ := hSF
    exact Polynomial.IsSplittingField.finiteDimensional Kℚ p
  have hGal : IsGalois ℚ Kℚ := by
    let _ := hSF
    exact IsGalois.of_separable_splitting_field hp_sep
  let eSF : Kℚ ≃ₐ[ℚ] p.SplittingField := by
    let _ := hSF
    exact Polynomial.IsSplittingField.algEquiv Kℚ p
  have hcard_gal : Nat.card p.Gal = 6 := TauCeti.natCard_gal_X_pow_three_sub_two
  have hfin_Kℚ : Module.finrank ℚ Kℚ = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ Kℚ,
      Nat.card_congr (AlgEquiv.autCongr eSF).toEquiv]
    exact hcard_gal
  have hfin_FK : Module.finrank F K = 3 := by
    let _ : Algebra F Kℚ := RingHom.toAlgebra (IntermediateField.inclusion hF_le_Kℚ)
    let _ : IsScalarTower ℚ F Kℚ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite F Kℚ := Module.Finite.of_restrictScalars_finite ℚ F Kℚ
    have hmul := Module.finrank_mul_finrank ℚ F Kℚ
    have hF2 : Module.finrank ℚ F = 2 := by
      have hMod : (@Algebra.toModule ℚ F _ _ DivisionRing.toRatAlgebra) =
          (@Algebra.toModule ℚ F _ _ F.toSubalgebra.algebra) :=
        congrArg (@Algebra.toModule ℚ F _ _) (Subsingleton.elim _ _)
      have h := (isQuadraticFieldWithRadicand_adjoin_primRootThree hε).1
      rwa [hMod] at h
    let e : K ≃ₗ[F] Kℚ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heq : Module.finrank F K = Module.finrank F Kℚ := e.finrank_eq
    rw [hF2, hfin_Kℚ, ← heq] at hmul
    omega
  refine ⟨hfin_FK, hfin_Kℚ, hGal, ?_⟩
  let _ : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hinj_act : Function.Injective (Gal.galActionHom p p.SplittingField) :=
    Gal.galActionHom_injective p p.SplittingField
  obtain ⟨enum⟩ := Polynomial.nonempty_rootSet_equiv_fin hp_sep (SplittingField.splits p)
  let enum3 : p.rootSet p.SplittingField ≃ Fin 3 := enum.trans (finCongr hp_deg)
  let φ : p.Gal →* Equiv.Perm (Fin 3) :=
    enum3.permCongrHom.toMonoidHom.comp (Gal.galActionHom p p.SplittingField)
  have hφ_inj : Function.Injective φ := enum3.permCongrHom.injective.comp hinj_act
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard_gal, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact ⟨(AlgEquiv.autCongr eSF).trans
    ((MulEquiv.ofBijective φ hφ_bij).trans permFinThreeMulEquivDihedralThree)⟩

/-! ### Part 2: Target extensions of quadratic fields and Hilbert class field witnesses -/

/-- `K` is a dihedral extension of `ℚ` of prime degree `ℓ` over `F` if `K / ℚ` is Galois with
`Gal(K / ℚ) ≃* DihedralGroup ℓ` and `[K : F] = ℓ`. -/
def IsDihedralPrimeExtension (ℓ : ℕ) (F K : Type*) [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] : Prop :=
  IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ) ∧ Module.finrank F K = ℓ

theorem isDihedralPrimeExtension_def (ℓ : ℕ) (F K : Type*) [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] :
    IsDihedralPrimeExtension ℓ F K ↔
      IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ) ∧ Module.finrank F K = ℓ :=
  Iff.rfl

@[simp]
theorem isDihedralPrimeExtension_iff {ℓ : ℕ} {F K : Type*} [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] :
    IsDihedralPrimeExtension ℓ F K ↔
      IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* DihedralGroup ℓ) ∧ Module.finrank F K = ℓ :=
  Iff.rfl

/-- `K` is an everywhere-unramified abelian `ℓ`-extension of a field `F` when `ℓ` divides the
class number of `𝓞 F`, `K / F` is abelian Galois, unramified at all finite and infinite places,
and `[K : F] = ℓ ^ n` for some `n ≥ 1`. -/
def IsUnramifiedAbelianEllExtension (ℓ : ℕ) (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Prop :=
  (ℓ ∣ Nat.card (ClassGroup (𝓞 F))) ∧ IsAbelianGalois F K ∧
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) ∧
    IsUnramifiedAtInfinitePlaces F K ∧ ∃ n : ℕ, 1 ≤ n ∧ Module.finrank F K = ℓ ^ n

theorem isUnramifiedAbelianEllExtension_def (ℓ : ℕ) (F K : Type*) [Field F] [Field K]
    [Algebra F K] :
    IsUnramifiedAbelianEllExtension ℓ F K ↔
      (ℓ ∣ Nat.card (ClassGroup (𝓞 F))) ∧ IsAbelianGalois F K ∧
        (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces F K ∧ ∃ n : ℕ, 1 ≤ n ∧ Module.finrank F K = ℓ ^ n :=
  Iff.rfl

@[simp]
theorem isUnramifiedAbelianEllExtension_iff {ℓ : ℕ} {F K : Type*} [Field F] [Field K]
    [Algebra F K] :
    IsUnramifiedAbelianEllExtension ℓ F K ↔
      (ℓ ∣ Nat.card (ClassGroup (𝓞 F))) ∧ IsAbelianGalois F K ∧
        (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces F K ∧ ∃ n : ℕ, 1 ≤ n ∧ Module.finrank F K = ℓ ^ n :=
  Iff.rfl

/-- Any Galois extension `K / F` whose degree is a power of an odd integer `ℓ` is automatically
unramified at all infinite places. -/
theorem isUnramifiedAtInfinitePlaces_of_odd_ell_pow {ℓ : ℕ} (hℓ : Odd ℓ) (F K : Type*)
    [Field F] [Field K] [Algebra F K] [IsGalois F K]
    (hdeg : ∃ n : ℕ, Module.finrank F K = ℓ ^ n) :
    IsUnramifiedAtInfinitePlaces F K := by
  obtain ⟨n, hn⟩ := hdeg
  apply IsUnramifiedAtInfinitePlaces_of_odd_finrank
  rw [hn]
  exact hℓ.pow

/-- `IsTargetQuadraticExtension ℓ F K` holds when `K` is either a dihedral prime-`ℓ` extension
(`IsDihedralPrimeExtension ℓ F K`) or an everywhere-unramified abelian `ℓ`-extension
(`IsUnramifiedAbelianEllExtension ℓ F K`). -/
def IsTargetQuadraticExtension (ℓ : ℕ) (F K : Type*) [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] : Prop :=
  IsDihedralPrimeExtension ℓ F K ∨ IsUnramifiedAbelianEllExtension ℓ F K

theorem isTargetQuadraticExtension_def (ℓ : ℕ) (F K : Type*) [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] :
    IsTargetQuadraticExtension ℓ F K ↔
      IsDihedralPrimeExtension ℓ F K ∨ IsUnramifiedAbelianEllExtension ℓ F K :=
  Iff.rfl

@[simp]
theorem isTargetQuadraticExtension_iff {ℓ : ℕ} {F K : Type*} [Field F] [Field K] [Algebra ℚ K]
    [Algebra F K] :
    IsTargetQuadraticExtension ℓ F K ↔
      IsDihedralPrimeExtension ℓ F K ∨ IsUnramifiedAbelianEllExtension ℓ F K :=
  Iff.rfl

/-- Every target extension `K / F` attached to an odd integer `ℓ` has odd relative degree
`[K : F]`. -/
theorem odd_finrank_of_isTargetQuadraticExtension {ℓ : ℕ} (hℓ : Odd ℓ) {F K : Type*}
    [Field F] [Field K] [Algebra ℚ K] [Algebra F K] (h : IsTargetQuadraticExtension ℓ F K) :
    Odd (Module.finrank F K) := by
  rcases h with ⟨-, -, hdeg⟩ | ⟨-, -, -, -, n, -, hdeg⟩
  · rwa [hdeg]
  · rw [hdeg]
    exact hℓ.pow

/-- Every finite abelian group whose cardinality is divisible by a prime `ℓ` has a subgroup of
index `ℓ`. -/
private theorem exists_subgroup_index_eq_prime {G : Type*} [CommGroup G] [Finite G] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card G) :
    ∃ H : Subgroup G, H.index = ℓ := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : Fintype G := Fintype.ofFinite G
  have hdvd' : ℓ ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card ℓ hdvd'
  have hnotle : ¬ Subgroup.zpowers g ≤ (⊥ : Subgroup G) := by
    intro hle
    have hg1 : g = 1 := Subgroup.mem_bot.mp (hle (Subgroup.mem_zpowers g))
    rw [hg1, orderOf_one] at hg
    exact hℓ.ne_one hg.symm
  obtain ⟨N, _, hnotN, hcyc⟩ := TauCeti.exists_isCyclic_quotient_of_not_le hnotle
  let qg : G ⧸ N := QuotientGroup.mk g
  have hqg_ne : qg ≠ 1 := by
    intro h1
    exact hnotN (Subgroup.zpowers_le.mpr ((QuotientGroup.eq_one_iff g).mp h1))
  have hqg_pow : qg ^ ℓ = 1 := by
    rw [← QuotientGroup.mk_pow, ← hg, pow_orderOf_eq_one, QuotientGroup.mk_one]
  have hqg_ord : orderOf qg = ℓ := orderOf_eq_prime hqg_pow hqg_ne
  have hℓ_dvd_quot : ℓ ∣ Nat.card (G ⧸ N) := hqg_ord ▸ orderOf_dvd_natCard qg
  let φ : (G ⧸ N) →* (G ⧸ N) := powMonoidHom ℓ
  have hker_card : Nat.card φ.ker = ℓ := by
    obtain ⟨gen, hgen⟩ := hcyc.exists_generator
    have hgen_ord : orderOf gen = Nat.card (G ⧸ N) := orderOf_eq_card_of_forall_mem_zpowers hgen
    obtain ⟨k, hk⟩ := hℓ_dvd_quot
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hk
        exact absurd hk Nat.card_pos.ne'
      · exact hpos
    have hrange_eq : φ.range = Subgroup.zpowers (gen ^ ℓ) := by
      ext x
      simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨m, rfl⟩ := hgen y
        refine ⟨m, ?_⟩
        change (gen ^ ℓ) ^ m = (gen ^ m) ^ ℓ
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      · rintro ⟨m, rfl⟩
        refine ⟨gen ^ m, ?_⟩
        change (gen ^ m) ^ ℓ = (gen ^ ℓ) ^ m
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hord_pow : orderOf (gen ^ ℓ) = k := by
      rw [orderOf_pow' gen hℓ.ne_zero, hgen_ord, hk, Nat.gcd_mul_right_left,
        Nat.mul_div_cancel_left _ hℓ.pos]
    have hrange_card : Nat.card φ.range = k := by
      rw [hrange_eq, Nat.card_zpowers, hord_pow]
    have hmul := Subgroup.card_mul_index φ.ker
    have hidx : φ.ker.index = Nat.card φ.range := Subgroup.index_ker φ
    rw [hidx, hrange_card, hk, mul_comm ℓ k] at hmul
    exact Nat.eq_of_mul_eq_mul_right hk_pos (hmul.trans (mul_comm k ℓ))
  have hrange_index : φ.range.index = ℓ := by
    have hmul1 := Subgroup.card_mul_index φ.range
    have hmul2 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_ker, hker_card, mul_comm] at hmul2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul1.trans hmul2.symm)
  refine ⟨φ.range.comap (QuotientGroup.mk' N), ?_⟩
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  exact hrange_index

/-- **Class-field existence witness for the second target branch**: for every number field `F` and
every prime `ℓ` dividing `#ClassGroup (𝓞 F)`, there exists an intermediate field `K` of the
separable closure of `F` (contained in the Hilbert class field of `F`) satisfying
`IsUnramifiedAbelianEllExtension ℓ F K` with `[K : F] = ℓ`. -/
theorem exists_isUnramifiedAbelianEllExtension_of_dvd_classGroup (F : Type) [Field F]
    [NumberField F] {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Nat.card (ClassGroup (𝓞 F))) :
    ∃ (K : IntermediateField F (SeparableClosure F)) (_ : NumberField K),
      K ≤ TauCeti.ClassFieldTheory.hilbertClassField F ∧
        IsUnramifiedAbelianEllExtension ℓ F K ∧ Module.finrank F K = ℓ := by
  let HCF := TauCeti.ClassFieldTheory.hilbertClassField F
  have hGal_card : ℓ ∣ Nat.card Gal(HCF/F) := by
    rwa [← Nat.card_congr (TauCeti.ClassFieldTheory.hilbertClassArtinEquiv F).toEquiv]
  let _ : CommGroup Gal(HCF/F) :=
    { (inferInstance : Group Gal(HCF/F)) with
      mul_comm := fun a b => (TauCeti.algEquiv_commute_of_isAbelianGalois a b).eq }
  obtain ⟨H, hH_idx⟩ := exists_subgroup_index_eq_prime (G := Gal(HCF/F)) hℓ hGal_card
  let K₀ : IntermediateField F HCF := IntermediateField.fixedField H
  let K : IntermediateField F (SeparableClosure F) := K₀.map HCF.val
  have hK_le : K ≤ HCF := by
    rintro x ⟨y, -, rfl⟩
    exact y.2
  let eK : K₀ ≃ₐ[F] K := K₀.equivMap HCF.val
  have : FiniteDimensional F K₀ := inferInstance
  have : FiniteDimensional F K := eK.toLinearEquiv.finiteDimensional
  let hNF_K : NumberField K := NumberField.of_module_finite F K
  have hfin_K₀ : Module.finrank F K₀ = ℓ := by
    have hmul := Module.finrank_mul_finrank F K₀ HCF
    rw [IntermediateField.finrank_fixedField_eq_card H,
      ← IsGalois.card_aut_eq_finrank F HCF, ← Subgroup.card_mul_index H, hH_idx] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans (mul_comm (Nat.card H) ℓ))
  have hfin_K : Module.finrank F K = ℓ := by
    rw [← eK.toLinearEquiv.finrank_eq, hfin_K₀]
  have hAb_K₀ : IsAbelianGalois F K₀ := inferInstance
  have hAb_K : IsAbelianGalois F K := IsAbelianGalois.of_algHom eK.symm.toAlgHom
  obtain ⟨hfin_unram, hinf⟩ :=
    (TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff K.val).mp
      (by simpa [IntermediateField.fieldRange_val] using hK_le)
  refine ⟨K, hNF_K, hK_le, ?_, hfin_K⟩
  rw [isUnramifiedAbelianEllExtension_iff]
  exact ⟨hdvd, hAb_K, hfin_unram, hinf, ⟨1, le_rfl, by rw [pow_one, hfin_K]⟩⟩

/-- Concrete class-number witness: `3` divides `#ClassGroup (𝓞 (QuadraticAlgebra ℚ (-23) 0))`. -/
theorem three_dvd_card_classGroup_sqrt_neg_23 :
    let hsf : Squarefree (-((23 : ℕ) : ℤ)) :=
      Int.squarefree_natAbs.mp (by decide : Nat.Prime 23).squarefree
    let _ : Fact (¬ IsSquare (-((23 : ℕ) : ℤ))) :=
      ⟨not_isSquare_of_squarefree_ne_one hsf (by decide)⟩
    let _ : Fact (¬ IsSquare ((-((23 : ℕ) : ℤ) : ℚ))) :=
      ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hsf (by decide))⟩
    3 ∣ Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0))) := by
  intro hsf _ _
  let d : ℤ := -((23 : ℕ) : ℤ)
  have hd4 : d % 4 = 1 := by decide
  let F := QuadraticAlgebra ℚ (d : ℚ) 0
  let η : 𝓞 F := halfGen QuadraticAlgebra.minpoly_integralSqrt_omega hd4
  have hr2 : (2 : ℤ) ∣ (0 : ℤ) ^ 2 - 0 - (d - 1) / 4 := by decide
  let P : Ideal (𝓞 F) := Ideal.span {(2 : 𝓞 F), η - (0 : ℤ)}
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP_max : P.IsMaximal :=
    QuadraticAlgebra.isMaximal_span_natCast_halfGen_sub hsf hd4 hr2
  have hP_norm : Ideal.absNorm P = 2 :=
    QuadraticAlgebra.absNorm_span_natCast_halfGen_sub hsf hd4 hr2
  have hP_ne_bot : P ≠ ⊥ := hP_max.ne_bot_of_isIntegral_int
  have hP_not_prin : ¬ P.IsPrincipal := by
    rintro ⟨⟨x, hx⟩⟩
    have hnorm := hP_norm
    rw [hx, Ideal.absNorm_span_singleton] at hnorm
    let e := QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4
    have hx_eq : x = e.symm (e x) := (e.symm_apply_apply x).symm
    set u : ℤ := (e x).re
    set v : ℤ := (e x).im
    have hN : Algebra.norm ℤ x = u ^ 2 + u * v + 6 * v ^ 2 := by
      have hN' := QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm hsf hd4 (e x)
      rw [← hx_eq] at hN'
      have hc : (d - 1) / 4 = -6 := by decide
      rw [hN']
      change u ^ 2 + u * v - (d - 1) / 4 * v ^ 2 = u ^ 2 + u * v + 6 * v ^ 2
      rw [hc]
      ring
    have h4N : (2 * u + v) ^ 2 + 23 * v ^ 2 = 4 * Algebra.norm ℤ x := by
      rw [hN]; ring
    have habs : (Algebra.norm ℤ x).natAbs = 2 := hnorm
    rcases Int.natAbs_eq_iff.mp habs with hpos | hneg
    · have hpos' : Algebra.norm ℤ x = 2 := hpos
      rw [hpos'] at h4N
      have hv2_0 : v ^ 2 = 0 := by nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
      have hv0 : v = 0 := sq_eq_zero_iff.mp hv2_0
      rw [hv0] at h4N
      have hu2 : u ^ 2 = 2 := by linarith
      have : u ≤ 1 ∧ -1 ≤ u := ⟨by nlinarith, by nlinarith⟩
      have : u ^ 2 ≤ 1 := by nlinarith
      linarith
    · have hneg' : Algebra.norm ℤ x = -2 := hneg
      rw [hneg'] at h4N
      nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
  let e := QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4
  let R0 := QuadraticAlgebra ℤ ((d - 1) / 4) 1
  let z0 : R0 := ⟨2, -1⟩
  let P0 : Ideal R0 := Ideal.span {(2 : R0), (QuadraticAlgebra.omega : R0) - (0 : R0)}
  have hP_map : P0.map e.symm = P :=
    QuadraticAlgebra.map_ringOfIntegersEquivHalf_symm_span hsf hd4 0
  have hP0_cubed : P0 ^ 3 = Ideal.span {z0} := by
    apply le_antisymm
    · have hspan : P0 ^ 3 = Ideal.span
          (({(2 : R0), (QuadraticAlgebra.omega : R0) - (0 : R0)} : Set R0) *
            (({(2 : R0), (QuadraticAlgebra.omega : R0) - (0 : R0)} : Set R0) *
              ({(2 : R0), (QuadraticAlgebra.omega : R0) - (0 : R0)} : Set R0))) := by
        rw [pow_three, Ideal.span_mul_span, Ideal.span_mul_span]
      rw [hspan, Ideal.span_le]
      intro x hx
      rcases hx with ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_zero] at hu hv hw
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · refine ⟨⟨1, 1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, 1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, 1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, -1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, 1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, -1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨-3, -1⟩, ?_⟩; ext <;> decide
      · refine ⟨⟨3, -2⟩, ?_⟩; ext <;> decide
    · rw [Ideal.span_singleton_le_iff_mem]
      have h2 : (2 : R0) ∈ P0 := Ideal.subset_span (Set.mem_insert _ _)
      have hω : (QuadraticAlgebra.omega : R0) ∈ P0 := by
        have hω0 : (QuadraticAlgebra.omega : R0) - (0 : R0) ∈ P0 :=
          Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        simpa using hω0
      have hz0_eq : z0 = (QuadraticAlgebra.omega : R0) ^ 3 +
          (2 : R0) * (2 * QuadraticAlgebra.omega) + (2 : R0) ^ 3 := by
        ext <;> decide
      rw [hz0_eq, pow_three]
      have hω3 : (QuadraticAlgebra.omega : R0) ^ 3 ∈ P0 * (P0 * P0) := by
        rw [pow_three]
        exact Ideal.mul_mem_mul hω (Ideal.mul_mem_mul hω hω)
      have h4ω : (2 : R0) * (2 * QuadraticAlgebra.omega) ∈ P0 * (P0 * P0) :=
        Ideal.mul_mem_mul h2 (Ideal.mul_mem_mul h2 hω)
      have h8 : (2 : R0) ^ 3 ∈ P0 * (P0 * P0) := by
        rw [pow_three]
        exact Ideal.mul_mem_mul h2 (Ideal.mul_mem_mul h2 h2)
      exact add_mem (add_mem hω3 h4ω) h8
  have hP_cubed : P ^ 3 = Ideal.span {e.symm z0} := by
    rw [← hP_map, ← Ideal.map_pow, hP0_cubed, Ideal.map_span, Set.image_singleton]
  have hP3_prin : (P ^ 3).IsPrincipal := ⟨⟨e.symm z0, hP_cubed⟩⟩
  let cP : ClassGroup (𝓞 F) := ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP_ne_bot⟩
  have hcP_ne : cP ≠ 1 := by
    rwa [ne_eq, ClassGroup.mk0_eq_one_iff]
  have hcP_pow : cP ^ 3 = 1 := by
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff]
    exact hP3_prin
  have hcP_ord : orderOf cP = 3 := orderOf_eq_prime hcP_pow hcP_ne
  exact hcP_ord ▸ orderOf_dvd_natCard cP

/-- Concrete non-vacuity corollary: `QuadraticAlgebra ℚ (-23) 0` admits a degree-`3` everywhere
unramified abelian extension inside its separable closure. -/
theorem exists_isUnramifiedAbelianThreeExtension_sqrt_neg_23 :
    let hsf : Squarefree (-((23 : ℕ) : ℤ)) :=
      Int.squarefree_natAbs.mp (by decide : Nat.Prime 23).squarefree
    let _ : Fact (¬ IsSquare (-((23 : ℕ) : ℤ))) :=
      ⟨not_isSquare_of_squarefree_ne_one hsf (by decide)⟩
    let _ : Fact (¬ IsSquare ((-((23 : ℕ) : ℤ) : ℚ))) :=
      ⟨Rat.isSquare_intCast_iff.not.mpr (not_isSquare_of_squarefree_ne_one hsf (by decide))⟩
    ∃ (K : IntermediateField (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0)
        (SeparableClosure (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0))) (_ : NumberField K),
      IsUnramifiedAbelianEllExtension 3 (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) K ∧
        Module.finrank (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) K = 3 := by
  intro _ _ _
  obtain ⟨K, hNF, -, hK, hdeg⟩ := exists_isUnramifiedAbelianEllExtension_of_dvd_classGroup
    (QuadraticAlgebra ℚ ((-((23 : ℕ) : ℤ)) : ℚ) 0) Nat.prime_three
    three_dvd_card_classGroup_sqrt_neg_23
  exact ⟨K, hNF, hK, hdeg⟩

end Papers.arxiv_2004_01040
