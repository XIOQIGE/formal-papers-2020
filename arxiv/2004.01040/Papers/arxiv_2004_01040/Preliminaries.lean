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

public import PaperLib.Algebra.Quaternion.Basic
public import PaperLib.NumberTheory.HilbertSymbol.DyadicInert
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

import PaperLib.NumberTheory.HilbertSymbol.RealClosed
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.RealPlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Transport

/-!
# Preliminaries on Quaternion Algebras, Local Ramification, and Local-Global Splitting

This module formalizes Section 1 and the first half of Section 2 of Vincenzo Acciaro, Diana Savin,
Mohammed Taous, and Abdelkader Zekhnini, *"On quaternion algebras over some extensions of quadratic
number fields"* (`arXiv:2004.01040v1`), under standard Lean axioms.

## Main declarations

* **Section 1 — Generalized quaternion algebras, splitting, and division criteria**:
  - `Papers.arxiv_2004_01040.IsSplitQuaternion`, `Papers.arxiv_2004_01040.IsSplitOver`,
    `Papers.arxiv_2004_01040.IsDivisionQuaternion`: matrix splitting, scalar-extension splitting,
    and division-algebra predicates on Mathlib's `ℍ[F, a, b]`.
  - `Papers.arxiv_2004_01040.finrank_quaternion_eq_four`,
    `Papers.arxiv_2004_01040.norm_eq_mul_star`,
    `Papers.arxiv_2004_01040.normForm_coordinates`,
    `Papers.arxiv_2004_01040.divisionRingOfIsDivisionQuaternion`,
    `Papers.arxiv_2004_01040.isDivisionQuaternion_iff_isDomain`,
    `Papers.arxiv_2004_01040.isDivisionQuaternion_iff_normForm_eq_zero`,
    `Papers.arxiv_2004_01040.IsSplitQuaternion.baseChange`.
* **Section 2 — Local ramification, reduced discriminants, and splitting criteria**:
  - `Papers.arxiv_2004_01040.IsRamifiedAtFinitePlace`,
    `Papers.arxiv_2004_01040.IsRamifiedAtRealPlace`,
    `Papers.arxiv_2004_01040.reducedDiscrIdeal`,
    `Papers.arxiv_2004_01040.ratReducedDiscr`,
    `Papers.arxiv_2004_01040.IsSmallRamifiedRatQuat`: finite-place and real-place ramification,
    the reduced discriminant ideal in `𝓞 K`, the rational reduced discriminant in `ℕ`, and
    small-ramified rational quaternion algebras.
  - `Papers.arxiv_2004_01040.isSplitQuaternion_iff_conic_has_point`,
    `Papers.arxiv_2004_01040.isSplitQuaternion_iff_mem_range_norm_splittingField`,
    `Papers.arxiv_2004_01040.isSplitQuaternion_iff_exists_quadraticAlgebra_norm`,
    `Papers.arxiv_2004_01040.isSplitQuaternion_or_isDivisionQuaternion`,
    `Papers.arxiv_2004_01040.isDivisionQuaternion_iff_not_isSplitQuaternion`: conic, quadratic
    norm, and split-or-division dichotomy criteria over fields of characteristic different from `2`.
  - `Papers.arxiv_2004_01040.isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real`,
    `Papers.arxiv_2004_01040.isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_unramified_real`,
    `Papers.arxiv_2004_01040.isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one`,
    `Papers.arxiv_2004_01040.isDivisionQuaternion_rat_iff_exists_prime_dvd_ratReducedDiscr`,
    `Papers.arxiv_2004_01040.counterexample_reducedDiscrIdeal_eq_one_sqrt5`: Hasse–Minkowski–
    Albert–Brauer–Hasse–Noether local-global splitting for quaternion algebras over number fields,
    its unconditional specialization to `ℚ` via Hilbert reciprocity, and the concrete `ℚ(√5)`
    counterexample when real places are omitted.

## Source correspondence

* Section 1 (`main.tex`, lines 64–110): `IsSplitQuaternion`, `IsSplitOver`, `isSplitOver_iff`,
  `IsSplitQuaternion.baseChange`, `IsDivisionQuaternion`, `finrank_quaternion_eq_four`,
  `norm_eq_mul_star`, `normForm_coordinates`, `divisionRingOfIsDivisionQuaternion`,
  `isDivisionQuaternion_iff_isDomain`, `isDivisionQuaternion_iff_normForm_eq_zero`.
* Section 2, local ramification and reduced discriminants (`main.tex`, lines 203–224, 247–248,
  341, 395–396): `IsRamifiedAtFinitePlace`, `isRamifiedAtFinitePlace_iff_not_isSplitQuaternion`,
  `isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one`,
  `isRamifiedAtFinitePlace_iff_not_exists_sq_add_sq_eq_one`, `finite_setOf_isRamifiedAtFinitePlace`,
  `IsRamifiedAtRealPlace`, `reducedDiscrIdeal`, `asIdeal_dvd_reducedDiscrIdeal_iff`,
  `reducedDiscrIdeal_eq_one_iff`, `ratReducedDiscr`, `ratReducedDiscr_pos`,
  `squarefree_ratReducedDiscr`, `span_ratReducedDiscr_eq_reducedDiscrIdeal`,
  `prime_dvd_ratReducedDiscr_iff_hilbertSymbol`, `dvd_two_mul_of_prime_dvd_ratReducedDiscr`,
  `IsSmallRamifiedRatQuat`.
* Proposition 2.1 (, `main.tex`, lines 215–224, 247–248):
  `isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real`,
  `isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_unramified_real`,
  `isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one`,
  `isDivisionQuaternion_rat_iff_exists_prime_dvd_ratReducedDiscr`,
  `counterexample_reducedDiscrIdeal_eq_one_sqrt5`.
* Proposition 2.2 (, `main.tex`, lines 226–233, making projective conic
  nontriviality `(x₀, y₀, z₀) ≠ (0, 0, 0)` and the standing hypotheses `char(K) ≠ 2`, `a, b ≠ 0`
  explicit): `isSplitQuaternion_iff_conic_has_point`,
  `isSplitQuaternion_iff_exists_mul_sq_add_mul_sq_eq_one`.
* Proposition 2.3 (, `main.tex`, lines 236–240):
  `isSplitQuaternion_iff_mem_range_norm_splittingField`,
  `isSplitQuaternion_iff_exists_quadraticAlgebra_norm`.
* Proposition 2.4 (, `main.tex`, lines 242–246):
  `isSplitQuaternion_or_isDivisionQuaternion`, `isDivisionQuaternion_iff_not_isSplitQuaternion`.

## Formalization Notes

* Proposition 2.1 (, `main.tex`, lines 215–220) states over an arbitrary number
  field `K` that `H_K(a, b)` splits if and only if its reduced discriminant ideal `D_{H_K(a, b)}`
  (defined on lines 211–213 as the product of ramified prime ideals of `𝓞 K`) equals `𝓞 K`,
  omitting ramification at real infinite places. Over `K = ℚ(√5)` (`QuadraticAlgebra ℚ 5 0`),
  `ℍ[K, -1, -1]` ramifies at both real places and at no finite prime ideal, so
  `reducedDiscrIdeal K (-1) (-1) = 1` even though `ℍ[K, -1, -1]` is a division algebra
  (`counterexample_reducedDiscrIdeal_eq_one_sqrt5`). Over `ℚ` (where Hilbert reciprocity prevents
  isolated ramification at the single real place) or whenever `H_K(a, b)` is unramified at all real
  places (such as for positive rational parameters `p, q > 0`), the unamended equivalence holds.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open Polynomial
open scoped Quaternion TensorProduct

namespace Papers.arxiv_2004_01040

/-! ### 1. Generalized Quaternion Algebras, Splitting, and Division Algebras -/

section QuaternionFoundations

/-- Over any nontrivial commutative ring `F`, the quaternion algebra `ℍ[F, a, b]` has rank `4` as an
`F`-module. -/
theorem finrank_quaternion_eq_four (F : Type*) [CommRing F] [Nontrivial F] (a b : F) :
    Module.finrank F ℍ[F,a,b] = 4 := by
  rw [Module.finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK a 0 b), Fintype.card_fin]

/-- Every quaternion `x : ℍ[F, a, b]` multiplied by its conjugate `star x` equals its reduced norm
coerced into `ℍ[F, a, b]`. -/
theorem norm_eq_mul_star {F : Type*} [CommRing F] {a b : F} (x : ℍ[F,a,b]) :
    (QuaternionAlgebra.normForm a 0 b x : ℍ[F,a,b]) = x * star x :=
  (QuaternionAlgebra.self_mul_star a 0 b x).symm

/-- Coordinate formula `x₁² - a x₂² - b x₃² + a b x₄²` for the reduced norm on `ℍ[F, a, b]`. -/
theorem normForm_coordinates {F : Type*} [CommRing F] (a b : F) (x : ℍ[F,a,b]) :
    QuaternionAlgebra.normForm a 0 b x =
      x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2 := by
  rw [QuaternionAlgebra.normForm_apply_coordinates]
  ring

/-- A quaternion algebra `ℍ[F, a, b]` over a commutative ring `F` is split if it is isomorphic as an
`F`-algebra to the `2 × 2` matrix algebra `M₂(F)`. -/
def IsSplitQuaternion (F : Type*) [CommRing F] (a b : F) : Prop :=
  Nonempty (ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)

/-- Definitional unfolding of `IsSplitQuaternion`. -/
theorem isSplitQuaternion_def (F : Type*) [CommRing F] (a b : F) :
    IsSplitQuaternion F a b = Nonempty (ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
  rfl

@[simp, grind =]
theorem isSplitQuaternion_iff {F : Type*} [CommRing F] {a b : F} :
    IsSplitQuaternion F a b ↔ Nonempty (ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
  Iff.rfl

/-- Symmetry of quaternion splitting in the parameters `a` and `b`. -/
theorem isSplitQuaternion_comm {F : Type*} [CommRing F] {a b : F} :
    IsSplitQuaternion F a b ↔ IsSplitQuaternion F b a :=
  ⟨fun ⟨e⟩ ↦ ⟨(QuaternionAlgebra.swapEquiv b a).trans e⟩,
    fun ⟨e⟩ ↦ ⟨(QuaternionAlgebra.swapEquiv a b).trans e⟩⟩

/-- A quaternion algebra `ℍ[F, a, b]` splits over an `F`-algebra `L` if its scalar extension
`L ⊗[F] ℍ[F, a, b]` is isomorphic as an `L`-algebra to `M₂(L)`. -/
def IsSplitOver (F L : Type*) [CommRing F] [CommRing L] [Algebra F L] (a b : F) : Prop :=
  Nonempty ((L ⊗[F] ℍ[F,a,b]) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

/-- Definitional unfolding of `IsSplitOver`. -/
theorem isSplitOver_def (F L : Type*) [CommRing F] [CommRing L] [Algebra F L] (a b : F) :
    IsSplitOver F L a b = Nonempty ((L ⊗[F] ℍ[F,a,b]) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) :=
  rfl

/-- Scalar-extension splitting `IsSplitOver F L a b` is equivalent to splitting of the base-changed
quaternion algebra `ℍ[L, algebraMap F L a, algebraMap F L b]`. -/
@[simp, grind =]
theorem isSplitOver_iff {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {a b : F} :
    IsSplitOver F L a b ↔ IsSplitQuaternion L (algebraMap F L a) (algebraMap F L b) := by
  let e := TauCeti.QuaternionAlgebra.baseChangeTwoParams F L a b
  exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Monotonicity of quaternion splitting under arbitrary scalar extension `F → L`. -/
theorem IsSplitQuaternion.baseChange {F : Type*} (L : Type*) [CommRing F] [CommRing L]
    [Algebra F L] {a b : F} (h : IsSplitQuaternion F a b) :
    IsSplitQuaternion L (algebraMap F L a) (algebraMap F L b) := by
  obtain ⟨e⟩ := h
  rw [← isSplitOver_iff]
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl (R := L) (A₁ := L)) e).trans
    (TauCeti.Algebra.matrixBaseChangeAlgEquiv F L (Fin 2))⟩

/-- Monotonicity of quaternion splitting along any ring homomorphism `f : F →+* L`. -/
theorem IsSplitQuaternion.map {F L : Type*} [CommRing F] [CommRing L] (f : F →+* L) {a b : F}
    (h : IsSplitQuaternion F a b) : IsSplitQuaternion L (f a) (f b) := by
  let _ : Algebra F L := f.toAlgebra
  exact h.baseChange L

/-- A quaternion algebra `ℍ[F, a, b]` over a commutative ring `F` is a division algebra if `F` is
nontrivial and every nonzero element of `ℍ[F, a, b]` is a two-sided unit. -/
def IsDivisionQuaternion (F : Type*) [CommRing F] (a b : F) : Prop :=
  Nontrivial F ∧ ∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x

/-- Definitional unfolding of `IsDivisionQuaternion`. -/
theorem isDivisionQuaternion_def (F : Type*) [CommRing F] (a b : F) :
    IsDivisionQuaternion F a b = (Nontrivial F ∧ ∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x) :=
  rfl

@[simp, grind =]
theorem isDivisionQuaternion_iff {F : Type*} [Field F] {a b : F} :
    IsDivisionQuaternion F a b ↔ ∀ x : ℍ[F,a,b], x ≠ 0 → IsUnit x :=
  and_iff_right inferInstance

/-- Symmetry of the division-algebra property in the parameters `a` and `b`. -/
theorem isDivisionQuaternion_comm {F : Type*} [CommRing F] {a b : F} :
    IsDivisionQuaternion F a b ↔ IsDivisionQuaternion F b a := by
  let e := QuaternionAlgebra.swapEquiv a b
  refine ⟨fun ⟨hF, hu⟩ ↦ ⟨hF, fun x hx ↦ ?_⟩, fun ⟨hF, hu⟩ ↦ ⟨hF, fun x hx ↦ ?_⟩⟩
  · have h1 : e.symm x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg e h0)
    simpa using (hu (e.symm x) h1).map e.toRingHom
  · have h1 : e x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg e.symm h0)
    simpa using (hu (e x) h1).map e.symm.toRingHom

/-- Construct a `DivisionRing` structure on `ℍ[F, a, b]` from `IsDivisionQuaternion F a b`. -/
@[instance_reducible]
noncomputable def divisionRingOfIsDivisionQuaternion {F : Type*} [CommRing F] {a b : F}
    (h : IsDivisionQuaternion F a b) : DivisionRing ℍ[F,a,b] := by
  have _ : Nontrivial F := h.1
  exact DivisionRing.ofIsUnitOrEqZero fun x ↦ or_iff_not_imp_right.mpr (h.2 x)

/-- Over a field `F`, `ℍ[F, a, b]` is a division algebra if and only if `x = 0` is the unique
element of reduced norm zero. -/
theorem isDivisionQuaternion_iff_normForm_eq_zero {F : Type*} [Field F] {a b : F} :
    IsDivisionQuaternion F a b ↔ ∀ x : ℍ[F,a,b], QuaternionAlgebra.normForm a 0 b x = 0 → x = 0 :=
  isDivisionQuaternion_iff.trans (QuaternionAlgebra.anisotropic_normForm_iff a 0 b).symm

/-- Over a field `F`, `ℍ[F, a, b]` is a division algebra if and only if it is a domain (has no
nonzero zero divisors). -/
theorem isDivisionQuaternion_iff_isDomain {F : Type*} [Field F] {a b : F} :
    IsDivisionQuaternion F a b ↔ IsDomain ℍ[F,a,b] := by
  rw [isDivisionQuaternion_iff_normForm_eq_zero]
  constructor
  · intro haniso
    have hno : NoZeroDivisors ℍ[F,a,b] :=
      ⟨fun {x y} hxy ↦ by
        have hnorm : QuaternionAlgebra.normForm a 0 b x *
            QuaternionAlgebra.normForm a 0 b y = 0 := by
          rw [← QuaternionAlgebra.normForm_mul, hxy, map_zero]
        rcases mul_eq_zero.mp hnorm with hx | hy
        · exact Or.inl (haniso x hx)
        · exact Or.inr (haniso y hy)⟩
    exact @NoZeroDivisors.to_isDomain _ _ inferInstance hno
  · intro hdom x hx
    by_contra hx0
    have hmem : x ∈ nonZeroDivisors ℍ[F,a,b] := mem_nonZeroDivisors_of_ne_zero hx0
    have hnorm := (QuaternionAlgebra.mem_nonZeroDivisors_iff.mp hmem).1 1
    rw [hx] at hnorm
    exact one_ne_zero (hnorm (zero_mul 1))

/-- Over a field `F`, `ℍ[F, a, b]` is a division algebra if and only if `NoZeroDivisors ℍ[F, a, b]`
holds. -/
theorem isDivisionQuaternion_iff_noZeroDivisors {F : Type*} [Field F] {a b : F} :
    IsDivisionQuaternion F a b ↔ NoZeroDivisors ℍ[F,a,b] := by
  rw [isDivisionQuaternion_iff_isDomain, isDomain_iff_noZeroDivisors_and_nontrivial]
  exact and_iff_left inferInstance

end QuaternionFoundations

/-! ### 2. Field-Generic Dichotomy, Conic Criterion, and Quadratic Norm Criterion -/

section FieldCriteria

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact CharP.char_ne_one F (ringChar F) h1
  · exact hchar h2'

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` splits if and only if the
norm-equation Hilbert symbol `(a, b)_K` equals `1`. -/
theorem isSplitQuaternion_iff_hilbertSymbol_eq_one {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ↔ TauCeti.hilbertSymbol (Units.mk0 a ha) (Units.mk0 b hb) = 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact (TauCeti.hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix
    (Units.mk0 a ha) (Units.mk0 b hb)).symm

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is a division algebra if
and only if the norm-equation Hilbert symbol `(a, b)_K` equals `-1`. -/
theorem isDivisionQuaternion_iff_hilbertSymbol_eq_neg_one {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDivisionQuaternion K a b ↔
      TauCeti.hilbertSymbol (Units.mk0 a ha) (Units.mk0 b hb) = -1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isDivisionQuaternion_iff]
  exact (TauCeti.hilbertSymbol_eq_neg_one_iff_forall_isUnit (Units.mk0 a ha) (Units.mk0 b hb)).symm

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is either split or a
division algebra. -/
theorem isSplitQuaternion_or_isDivisionQuaternion {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ∨ IsDivisionQuaternion K a b := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isSplitQuaternion_iff, isDivisionQuaternion_iff]
  exact (TauCeti.QuaternionAlgebra.forall_isUnit_or_nonempty_algEquiv_matrix
    (Units.mk0 a ha) (Units.mk0 b hb)).symm

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is a division algebra if
and only if it is not split. -/
theorem isDivisionQuaternion_iff_not_isSplitQuaternion {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDivisionQuaternion K a b ↔ ¬ IsSplitQuaternion K a b := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isDivisionQuaternion_iff, isSplitQuaternion_iff]
  have h := TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit
    (Units.mk0 a ha) (Units.mk0 b hb)
  exact (not_iff_comm.mp h.symm).symm

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is split if and only if it
is not a division algebra. -/
theorem isSplitQuaternion_iff_not_isDivisionQuaternion {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ↔ ¬ IsDivisionQuaternion K a b := by
  rw [isDivisionQuaternion_iff_not_isSplitQuaternion hchar ha hb, not_not]

/-- Descent of the division-algebra property from a field extension `L / F` to `F`. -/
theorem IsDivisionQuaternion.of_baseChange {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdiv : IsDivisionQuaternion L (algebraMap F L a) (algebraMap F L b)) :
    IsDivisionQuaternion F a b := by
  have hcharL : ringChar L ≠ 2 := by
    intro h2
    have h20 : (2 : L) = 0 := by
      have hc : (ringChar L : L) = 0 := ringChar.Nat.cast_ringChar
      simpa [h2] using hc
    have h2F : (2 : F) = 0 :=
      (map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).mp
        (by simpa [map_ofNat] using h20)
    exact two_ne_zero_of_ringChar_ne_two hchar h2F
  have haL : algebraMap F L a ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr ha
  have hbL : algebraMap F L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hb
  rw [isDivisionQuaternion_iff_not_isSplitQuaternion hchar ha hb]
  intro hsplit
  exact (isDivisionQuaternion_iff_not_isSplitQuaternion hcharL haL hbL).mp hdiv
    (hsplit.baseChange L)

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is split if and only if the
projective ternary conic `a x₀² + b y₀² = z₀²` admits a nontrivial rational point in `K³`. -/
theorem isSplitQuaternion_iff_conic_has_point {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ↔
      ∃ x₀ y₀ z₀ : K, (x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0) ∧ a * x₀ ^ 2 + b * y₀ ^ 2 = z₀ ^ 2 := by
  rw [isSplitQuaternion_iff_hilbertSymbol_eq_one hchar ha hb]
  exact TauCeti.hilbertSymbol_eq_one_iff_exists_sq_add_sq_eq_sq
    (two_ne_zero_of_ringChar_ne_two hchar) (Units.mk0 a ha) (Units.mk0 b hb)

/-- Over a field `K` with `ringChar K ≠ 2` and `a, b ≠ 0`, `ℍ[K, a, b]` is split if and only if the
affine conic `a x² + b y² = 1` has a solution `(x, y)` in `K²`. -/
theorem isSplitQuaternion_iff_exists_mul_sq_add_mul_sq_eq_one {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ↔ ∃ x y : K, a * x ^ 2 + b * y ^ 2 = 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  rw [isSplitQuaternion_iff]
  have hsq : Nonempty (ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
      ∃ u w : K, b = u ^ 2 - a * w ^ 2 :=
    TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
      (Units.mk0 a ha) (Units.mk0 b hb)
  rw [hsq]
  constructor
  · rintro ⟨u, w, huw⟩
    by_cases hu : u = 0
    · subst hu
      have hw : w ≠ 0 := by
        intro hw0
        simp [hw0, hb] at huw
      refine ⟨(a + 1) / (2 * a), (a - 1) / (2 * a * w), ?_⟩
      have hbw : b = -a * w ^ 2 := by linear_combination huw
      rw [hbw]
      field_simp
      ring
    · refine ⟨w / u, 1 / u, ?_⟩
      have hbw : b = u ^ 2 - a * w ^ 2 := huw
      rw [hbw]
      field_simp
      ring
  · rintro ⟨x, y, hxy⟩
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := by
        intro hx0
        simp [hx0] at hxy
      have hsq : IsSquare a := ⟨1 / x, by
        have hx2 : a * x ^ 2 = 1 := by simpa using hxy
        field_simp
        exact hx2⟩
      exact TauCeti.exists_eq_sq_sub_mul_sq_of_isSquare hsq ha.isUnit b
    · refine ⟨1 / y, x / y, ?_⟩
      have hby : b * y ^ 2 = 1 - a * x ^ 2 := by linear_combination hxy
      field_simp
      linear_combination hby

/-- Over a field `F` with `ringChar F ≠ 2` and `a, b ≠ 0`, `ℍ[F, a, b]` is split if and only if `a`
is a norm from the quadratic `F`-algebra `QuadraticAlgebra F b 0`. -/
theorem isSplitQuaternion_iff_exists_quadraticAlgebra_norm {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion F a b ↔ ∃ z : QuadraticAlgebra F b 0, z.norm = a := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isSplitQuaternion_comm, isSplitQuaternion_iff]
  exact TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_norm_eq
    (Units.mk0 b hb) (Units.mk0 a ha)

/-- Over a field `F` with `ringChar F ≠ 2` and `a, b ≠ 0`, `ℍ[F, a, b]` is split if and only if `a`
lies in the image of the field norm from the splitting field `F(√b)` of `X² - b` over `F`. -/
theorem isSplitQuaternion_iff_mem_range_norm_splittingField {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion F a b ↔
      a ∈ Set.range (Algebra.norm F : (X ^ 2 - C b).SplittingField → F) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  set p : F[X] := X ^ 2 - C b
  by_cases hsq : IsSquare b
  · obtain ⟨s, rfl⟩ := hsq
    have hsplit_quat : IsSplitQuaternion F a (s * s) := by
      rw [isSplitQuaternion_iff_hilbertSymbol_eq_one hchar ha hb]
      have hs0 : s ≠ 0 := fun hs ↦ hb (by simp [hs])
      exact TauCeti.hilbertSymbol_eq_one_of_isSquare_right _
        ⟨Units.mk0 s hs0, Units.ext rfl⟩
    have hp_splits : Splits p := by
      have hp_fac : p = (X - C s) * (X - C (-s)) := by
        dsimp only [p]
        simp only [map_neg, map_mul]
        ring
      rw [hp_fac]
      exact Splits.mul (Splits.X_sub_C s) (Splits.X_sub_C (-s))
    have htop_bot : (⊤ : Subalgebra F p.SplittingField) = ⊥ :=
      (IsSplittingField.splits_iff p.SplittingField p).mp hp_splits
    have hbij : Function.Bijective (algebraMap F p.SplittingField) :=
      Algebra.bijective_algebraMap_iff.mpr htop_bot
    let e : F ≃ₐ[F] p.SplittingField := AlgEquiv.ofBijective (Algebra.ofId F p.SplittingField) hbij
    have hfinrank : Module.finrank F p.SplittingField = 1 := by
      rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    refine iff_of_true hsplit_quat ⟨algebraMap F p.SplittingField a, ?_⟩
    rw [Algebra.norm_algebraMap, hfinrank, pow_one]
  · rw [isSplitQuaternion_iff_exists_quadraticAlgebra_norm hchar ha hb]
    have _ : Fact (¬ IsSquare b) := ⟨hsq⟩
    let E := QuadraticAlgebra F b 0
    let ω : E := QuadraticAlgebra.omega
    have hω_sq : ω ^ 2 = algebraMap F E b := by
      rw [Algebra.algebraMap_eq_smul_one]
      simpa [ω, zero_smul, add_zero] using
        (QuadraticAlgebra.omega_pow_two_eq_add (R := F) (a := b) (b := 0))
    have hp_map : p.map (algebraMap F E) = (X - C ω) * (X - C (-ω)) := by
      dsimp only [p]
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      rw [← hω_sq]
      simp only [map_neg, map_pow]
      ring
    have hp_splits_E : Splits (p.map (algebraMap F E)) := by
      rw [hp_map]
      exact Splits.mul (Splits.X_sub_C ω) (Splits.X_sub_C (-ω))
    have hp_ne_zero : p ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f ↦ f.coeff 2) h0
      simp [p] at hcoeff
    have hω_root : ω ∈ p.rootSet E := by
      rw [mem_rootSet_of_ne hp_ne_zero]
      simp [p, hω_sq]
    have hadj_E : Algebra.adjoin F (p.rootSet E : Set E) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = algebraMap F E z.re + algebraMap F E z.im * ω := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Algebra.smul_def,
          smul_mul_assoc, one_mul, ← Algebra.smul_def]
        exact (QuadraticAlgebra.re_smul_add_im_smul z).symm
      rw [hz]
      exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin hω_root))
    have _ : IsSplittingField F E p := ⟨hp_splits_E, hadj_E⟩
    let e : E ≃ₐ[F] p.SplittingField := IsSplittingField.algEquiv E p
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨e z, ?_⟩
      rw [Algebra.norm_eq_of_algEquiv e, Algebra.norm_quadraticAlgebra_apply, hz]
    · rintro ⟨w, hw⟩
      refine ⟨e.symm w, ?_⟩
      rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e,
        e.apply_symm_apply, hw]

end FieldCriteria

/-! ### 3. Local Ramification and Reduced Discriminants over Number Fields and `ℚ` -/

section LocalRamificationAndDiscriminant

/-- A quaternion algebra `ℍ[K, a, b]` over a number field `K` ramifies at a finite place
`v : HeightOneSpectrum (𝓞 K)` if its completion `ℍ[K_v, a, b]` is a division algebra. -/
def IsRamifiedAtFinitePlace (K : Type*) [Field K] [NumberField K] (a b : K)
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  IsDivisionQuaternion (v.adicCompletion K)
    (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)

/-- Definitional unfolding of `IsRamifiedAtFinitePlace`. -/
theorem isRamifiedAtFinitePlace_def (K : Type*) [Field K] [NumberField K] (a b : K)
    (v : HeightOneSpectrum (𝓞 K)) :
    IsRamifiedAtFinitePlace K a b v =
      IsDivisionQuaternion (v.adicCompletion K)
        (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b) :=
  rfl

@[simp, grind =]
theorem isRamifiedAtFinitePlace_iff {K : Type*} [Field K] [NumberField K] {a b : K}
    {v : HeightOneSpectrum (𝓞 K)} :
    IsRamifiedAtFinitePlace K a b v ↔
      IsDivisionQuaternion (v.adicCompletion K)
        (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b) :=
  Iff.rfl

/-- Symmetry of finite-place ramification in the parameters `a` and `b`. -/
theorem isRamifiedAtFinitePlace_comm {K : Type*} [Field K] [NumberField K] {a b : K}
    {v : HeightOneSpectrum (𝓞 K)} :
    IsRamifiedAtFinitePlace K a b v ↔ IsRamifiedAtFinitePlace K b a v :=
  isDivisionQuaternion_comm

private lemma ringChar_adicCompletion_ne_two {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ringChar (v.adicCompletion K) ≠ 2 := by
  let _ : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  rw [ringChar.eq_zero]
  decide

/-- For nonzero `a, b ∈ K`, `v` ramifies in `ℍ[K, a, b]` if and only if the completed quaternion
algebra `ℍ[K_v, a, b]` does not split. -/
theorem isRamifiedAtFinitePlace_iff_not_isSplitQuaternion {K : Type*} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    IsRamifiedAtFinitePlace K a b v ↔
      ¬ IsSplitQuaternion (v.adicCompletion K)
        (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b) := by
  have ha' : algebraMap K (v.adicCompletion K) a ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr ha
  have hb' : algebraMap K (v.adicCompletion K) b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hb
  exact isDivisionQuaternion_iff_not_isSplitQuaternion
    (ringChar_adicCompletion_ne_two v) ha' hb'

/-- For nonzero `a, b ∈ K`, `v` ramifies in `ℍ[K, a, b]` if and only if the local Hilbert symbol
`(a, b)_v` equals `-1`. -/
theorem isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one {K : Type*} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    IsRamifiedAtFinitePlace K a b v ↔
      TauCeti.hilbertSymbol (v.unitAtFinitePlace (Units.mk0 a ha))
        (v.unitAtFinitePlace (Units.mk0 b hb)) = -1 := by
  have ha' : algebraMap K (v.adicCompletion K) a ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr ha
  have hb' : algebraMap K (v.adicCompletion K) b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hb
  rw [isRamifiedAtFinitePlace_iff,
    isDivisionQuaternion_iff_hilbertSymbol_eq_neg_one (ringChar_adicCompletion_ne_two v) ha' hb']
  have h1 : Units.mk0 (algebraMap K (v.adicCompletion K) a) ha' =
      v.unitAtFinitePlace (Units.mk0 a ha) := by ext; simp
  have h2 : Units.mk0 (algebraMap K (v.adicCompletion K) b) hb' =
      v.unitAtFinitePlace (Units.mk0 b hb) := by ext; simp
  rw [h1, h2]

/-- For nonzero `a, b ∈ K`, `v` is unramified in `ℍ[K, a, b]` if and only if `(a, b)_v = 1`. -/
theorem not_isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_one {K : Type*} [Field K] [NumberField K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ¬ IsRamifiedAtFinitePlace K a b v ↔
      TauCeti.hilbertSymbol (v.unitAtFinitePlace (Units.mk0 a ha))
        (v.unitAtFinitePlace (Units.mk0 b hb)) = 1 := by
  rw [isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one ha hb v, ← Int.units_ne_iff_eq_neg,
    not_not]

/-- For nonzero `a, b ∈ K`, `v` ramifies in `ℍ[K, a, b]` if and only if `a x² + b y² = 1` has no
solution `(x, y)` in the completion `K_v`. -/
theorem isRamifiedAtFinitePlace_iff_not_exists_sq_add_sq_eq_one {K : Type*} [Field K]
    [NumberField K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    IsRamifiedAtFinitePlace K a b v ↔
      ¬ ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a * x ^ 2 +
          algebraMap K (v.adicCompletion K) b * y ^ 2 = 1 := by
  have ha' : algebraMap K (v.adicCompletion K) a ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr ha
  have hb' : algebraMap K (v.adicCompletion K) b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hb
  rw [isRamifiedAtFinitePlace_iff_not_isSplitQuaternion ha hb v,
    isSplitQuaternion_iff_exists_mul_sq_add_mul_sq_eq_one
      (ringChar_adicCompletion_ne_two v) ha' hb']

/-- Only finitely many finite places of a number field `K` ramify in `ℍ[K, a, b]` (`a, b ≠ 0`). -/
theorem finite_setOf_isRamifiedAtFinitePlace {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | IsRamifiedAtFinitePlace K a b v}.Finite := by
  refine (TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace
    (Units.mk0 a ha) (Units.mk0 b hb)).subset fun v hv ↦ ?_
  rw [Function.mem_mulSupport]
  rw [Set.mem_ofPred_eq, isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one ha hb v] at hv
  rw [hv]
  decide

/-- A quaternion algebra `ℍ[K, a, b]` over a field `K` ramifies at a real infinite place `w`
if the real quaternion algebra obtained along `embedding_of_isReal w.2` is a division algebra. -/
def IsRamifiedAtRealPlace (K : Type*) [Field K] (a b : K)
    (w : {w : InfinitePlace K // w.IsReal}) : Prop :=
  IsDivisionQuaternion ℝ (embedding_of_isReal w.2 a) (embedding_of_isReal w.2 b)

/-- Definitional unfolding of `IsRamifiedAtRealPlace`. -/
theorem isRamifiedAtRealPlace_def (K : Type*) [Field K] (a b : K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    IsRamifiedAtRealPlace K a b w =
      IsDivisionQuaternion ℝ (embedding_of_isReal w.2 a) (embedding_of_isReal w.2 b) :=
  rfl

@[simp, grind =]
theorem isRamifiedAtRealPlace_iff {K : Type*} [Field K] {a b : K}
    {w : {w : InfinitePlace K // w.IsReal}} :
    IsRamifiedAtRealPlace K a b w ↔
      IsDivisionQuaternion ℝ (embedding_of_isReal w.2 a) (embedding_of_isReal w.2 b) :=
  Iff.rfl

/-- Symmetry of real-place ramification in the parameters `a` and `b`. -/
theorem isRamifiedAtRealPlace_comm {K : Type*} [Field K] {a b : K}
    {w : {w : InfinitePlace K // w.IsReal}} :
    IsRamifiedAtRealPlace K a b w ↔ IsRamifiedAtRealPlace K b a w :=
  isDivisionQuaternion_comm

/-- For nonzero `a, b ∈ K`, `w` ramifies in `ℍ[K, a, b]` if and only if the archimedean Hilbert
symbol `(a, b)_w` equals `-1`. -/
theorem isRamifiedAtRealPlace_iff_hilbertSymbol_eq_neg_one {K : Type*} [Field K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (w : {w : InfinitePlace K // w.IsReal}) :
    IsRamifiedAtRealPlace K a b w ↔
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (Units.mk0 a ha))
        (TauCeti.unitAtRealPlace w (Units.mk0 b hb)) = -1 := by
  have hchar : ringChar ℝ ≠ 2 := by rw [ringChar.eq_zero]; decide
  have ha' : embedding_of_isReal w.2 a ≠ 0 :=
    (map_ne_zero_iff _ (embedding_of_isReal w.2).injective).mpr ha
  have hb' : embedding_of_isReal w.2 b ≠ 0 :=
    (map_ne_zero_iff _ (embedding_of_isReal w.2).injective).mpr hb
  rw [isRamifiedAtRealPlace_iff, isDivisionQuaternion_iff_hilbertSymbol_eq_neg_one hchar ha' hb']
  have h1 : Units.mk0 (embedding_of_isReal w.2 a) ha' =
      TauCeti.unitAtRealPlace w (Units.mk0 a ha) := by ext; simp
  have h2 : Units.mk0 (embedding_of_isReal w.2 b) hb' =
      TauCeti.unitAtRealPlace w (Units.mk0 b hb) := by ext; simp
  rw [h1, h2]

/-- For nonzero `a, b ∈ K`, `w` is unramified in `ℍ[K, a, b]` if and only if `(a, b)_w = 1`. -/
theorem not_isRamifiedAtRealPlace_iff_hilbertSymbol_eq_one {K : Type*} [Field K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (w : {w : InfinitePlace K // w.IsReal}) :
    ¬ IsRamifiedAtRealPlace K a b w ↔
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (Units.mk0 a ha))
        (TauCeti.unitAtRealPlace w (Units.mk0 b hb)) = 1 := by
  rw [isRamifiedAtRealPlace_iff_hilbertSymbol_eq_neg_one ha hb w, ← Int.units_ne_iff_eq_neg,
    not_not]

/-- For nonzero `a, b ∈ K`, a real place `w` ramifies in `ℍ[K, a, b]` if and only if both `a` and
`b` are strictly negative under the real embedding at `w`. -/
theorem isRamifiedAtRealPlace_iff_neg {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (w : {w : InfinitePlace K // w.IsReal}) :
    IsRamifiedAtRealPlace K a b w ↔
      embedding_of_isReal w.2 a < 0 ∧ embedding_of_isReal w.2 b < 0 := by
  rw [isRamifiedAtRealPlace_iff_hilbertSymbol_eq_neg_one ha hb w,
    TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff]
  rfl

/-- For nonzero `a, b ∈ K`, a real place `w` is unramified in `ℍ[K, a, b]` if and only if at least
one of `a` or `b` is strictly positive at `w`. -/
theorem not_isRamifiedAtRealPlace_iff_pos {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (w : {w : InfinitePlace K // w.IsReal}) :
    ¬ IsRamifiedAtRealPlace K a b w ↔
      0 < embedding_of_isReal w.2 a ∨ 0 < embedding_of_isReal w.2 b := by
  rw [not_isRamifiedAtRealPlace_iff_hilbertSymbol_eq_one ha hb w,
    TauCeti.hilbertSymbol_unitAtRealPlace_eq_one_iff]
  rfl

/-- The reduced discriminant ideal `D_{H_K(a, b)}` of `ℍ[K, a, b]` in `𝓞 K`, defined as the
product of the prime ideals `v.asIdeal` of `𝓞 K` at which `ℍ[K, a, b]` ramifies. -/
noncomputable def reducedDiscrIdeal (K : Type*) [Field K] [NumberField K] (a b : K) :
    Ideal (𝓞 K) := by
  classical
  exact ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if IsRamifiedAtFinitePlace K a b v then v.asIdeal else 1

/-- Explicit `finprod` presentation of `reducedDiscrIdeal`. -/
theorem reducedDiscrIdeal_def (K : Type*) [Field K] [NumberField K] (a b : K)
    [DecidablePred (IsRamifiedAtFinitePlace K a b)] :
    reducedDiscrIdeal K a b =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        if IsRamifiedAtFinitePlace K a b v then v.asIdeal else 1 := by
  unfold reducedDiscrIdeal
  congr 1
  ext v
  split_ifs <;> rfl

/-- Symmetry of `reducedDiscrIdeal` in `a` and `b`. -/
theorem reducedDiscrIdeal_comm {K : Type*} [Field K] [NumberField K] (a b : K) :
    reducedDiscrIdeal K a b = reducedDiscrIdeal K b a := by
  classical
  rw [reducedDiscrIdeal_def, reducedDiscrIdeal_def]
  exact finprod_congr fun v ↦ by simp only [isRamifiedAtFinitePlace_comm]

private lemma reducedDiscrIdeal_eq_finset_prod {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedDiscrIdeal K a b =
      ∏ v ∈ (finite_setOf_isRamifiedAtFinitePlace ha hb).toFinset, v.asIdeal := by
  classical
  rw [reducedDiscrIdeal_def]
  have hsupp : Function.mulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        if IsRamifiedAtFinitePlace K a b v then v.asIdeal else 1) ⊆
      (finite_setOf_isRamifiedAtFinitePlace ha hb).toFinset := by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hnot
    have hite : (if IsRamifiedAtFinitePlace K a b v then v.asIdeal else 1) = 1 := by
      split_ifs
      rfl
    exact hv hite
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
  split_ifs
  rfl

/-- For nonzero `a, b ∈ K`, a nonzero prime ideal `v.asIdeal` divides `reducedDiscrIdeal K a b` if
and only if `v` ramifies in `ℍ[K, a, b]`. -/
theorem asIdeal_dvd_reducedDiscrIdeal_iff {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal ∣ reducedDiscrIdeal K a b ↔ IsRamifiedAtFinitePlace K a b v := by
  rw [reducedDiscrIdeal_eq_finset_prod ha hb]
  constructor
  · intro hdvd
    have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    obtain ⟨w, hw_mem, hvw⟩ := Prime.exists_mem_finset_dvd hv_prime hdvd
    have hle : w.asIdeal ≤ v.asIdeal := Ideal.dvd_iff_le.mp hvw
    have heq : w = v :=
      HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle)
    rw [← heq]
    exact (Set.Finite.mem_toFinset _).mp hw_mem
  · intro hv
    exact Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).mpr hv)

/-- For nonzero `a, b ∈ K`, `reducedDiscrIdeal K a b = 1` (equivalently `= ⊤`, the full ring of
integers `𝓞 K`) if and only if no finite place of `K` ramifies in `ℍ[K, a, b]`. -/
theorem reducedDiscrIdeal_eq_one_iff {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    reducedDiscrIdeal K a b = 1 ↔
      ∀ v : HeightOneSpectrum (𝓞 K), ¬ IsRamifiedAtFinitePlace K a b v := by
  constructor
  · intro h1 v hv
    have hdvd : v.asIdeal ∣ 1 := h1 ▸ (asIdeal_dvd_reducedDiscrIdeal_iff ha hb v).mpr hv
    exact v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one hdvd))
  · intro hall
    classical
    rw [reducedDiscrIdeal_def]
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    split_ifs with h
    · exact (hall v h).elim
    · rfl

/-- The rational reduced discriminant `D_{H_ℚ(a, b)} ∈ ℕ` of a quaternion algebra `ℍ[ℚ, a, b]`,
defined as the product of the rational primes `p` whose finite place ramifies in `ℍ[ℚ, a, b]`. -/
noncomputable def ratReducedDiscr (a b : ℚ) : ℕ := by
  classical
  exact ∏ᶠ p : Nat.Primes,
    if IsRamifiedAtFinitePlace ℚ a b ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
    then (p : ℕ) else 1

/-- Explicit `finprod` presentation of `ratReducedDiscr`. -/
theorem ratReducedDiscr_def (a b : ℚ)
    [DecidablePred fun p : Nat.Primes ↦
      IsRamifiedAtFinitePlace ℚ a b ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)] :
    ratReducedDiscr a b =
      ∏ᶠ p : Nat.Primes,
        if IsRamifiedAtFinitePlace ℚ a b ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        then (p : ℕ) else 1 := by
  unfold ratReducedDiscr
  congr 1
  ext p
  split_ifs <;> rfl

/-- Symmetry of `ratReducedDiscr` in `a` and `b`. -/
theorem ratReducedDiscr_comm (a b : ℚ) : ratReducedDiscr a b = ratReducedDiscr b a := by
  classical
  rw [ratReducedDiscr_def, ratReducedDiscr_def]
  exact finprod_congr fun p ↦ by simp only [isRamifiedAtFinitePlace_comm]

private lemma finite_setOf_rat_ramified {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    {p : Nat.Primes |
      IsRamifiedAtFinitePlace ℚ a b
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)}.Finite :=
  (finite_setOf_isRamifiedAtFinitePlace ha hb).preimage
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective.injOn

private lemma ratReducedDiscr_eq_finset_prod {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratReducedDiscr a b =
      ∏ p ∈ (finite_setOf_rat_ramified ha hb).toFinset, (p : ℕ) := by
  classical
  rw [ratReducedDiscr_def]
  have hsupp : Function.mulSupport
      (fun p : Nat.Primes ↦
        if IsRamifiedAtFinitePlace ℚ a b ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        then (p : ℕ) else 1) ⊆
      (finite_setOf_rat_ramified ha hb).toFinset := by
    intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hnot
    have hite : (if IsRamifiedAtFinitePlace ℚ a b
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) then (p : ℕ) else 1) = 1 := by
      split_ifs
      rfl
    exact hp hite
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  split_ifs
  rfl

/-- For nonzero `a, b ∈ ℚ`, the rational reduced discriminant `ratReducedDiscr a b` is positive. -/
theorem ratReducedDiscr_pos {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < ratReducedDiscr a b := by
  rw [ratReducedDiscr_eq_finset_prod ha hb]
  exact Finset.prod_pos fun p _ ↦ p.2.pos

/-- For nonzero `a, b ∈ ℚ`, `ratReducedDiscr a b` is squarefree. -/
theorem squarefree_ratReducedDiscr {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Squarefree (ratReducedDiscr a b) := by
  rw [ratReducedDiscr_eq_finset_prod ha hb]
  classical
  generalize (finite_setOf_rat_ramified ha hb).toFinset = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun q hq ↦ ?_, p.2.squarefree, ih⟩
    refine (Nat.coprime_primes p.2 q.2).mpr fun heq ↦ hp ?_
    exact Subtype.ext heq ▸ hq

/-- For nonzero `a, b ∈ ℚ` and any prime `p : ℕ`, `p` divides `ratReducedDiscr a b` if and only if
the finite place of `ℚ` above `p` ramifies in `ℍ[ℚ, a, b]`. -/
theorem prime_dvd_ratReducedDiscr_iff_isRamified {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    p ∣ ratReducedDiscr a b ↔
      IsRamifiedAtFinitePlace ℚ a b
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩) := by
  rw [ratReducedDiscr_eq_finset_prod ha hb]
  constructor
  · intro hdvd
    obtain ⟨q, hq_mem, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hdvd
    have heq : (⟨p, hp⟩ : Nat.Primes) = q :=
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp q.2).mp hpq)
    rw [heq]
    exact (Set.Finite.mem_toFinset _).mp hq_mem
  · intro hram
    have hmem : (⟨p, hp⟩ : Nat.Primes) ∈ (finite_setOf_rat_ramified ha hb).toFinset := by
      have hset : (⟨p, hp⟩ : Nat.Primes) ∈ {q : Nat.Primes |
          IsRamifiedAtFinitePlace ℚ a b
            ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)} := hram
      exact (Set.Finite.mem_toFinset (finite_setOf_rat_ramified ha hb)).mpr hset
    exact Finset.dvd_prod_of_mem (fun q : Nat.Primes ↦ (q : ℕ)) hmem

/-- For nonzero `a, b ∈ ℚ` and a prime `p : ℕ`, `p` divides `ratReducedDiscr a b` if and only if
the `p`-adic Hilbert symbol `(a, b)_{ℚ_[p]}` equals `-1`. -/
theorem prime_dvd_ratReducedDiscr_iff_hilbertSymbol {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    {p : ℕ} [Fact p.Prime] :
    p ∣ ratReducedDiscr a b ↔
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (Units.mk0 a ha))
        (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (Units.mk0 b hb)) = -1 := by
  have hp : p.Prime := Fact.out
  rw [prime_dvd_ratReducedDiscr_iff_isRamified ha hb hp,
    isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one ha hb,
    TauCeti.hilbertSymbol_unitAtFinitePlace_rat ⟨p, hp⟩ (Units.mk0 a ha) (Units.mk0 b hb)]

private lemma asIdeal_primesEquiv_symm (p : Nat.Primes) :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal =
      Ideal.span {((p : ℕ) : 𝓞 ℚ)} := by
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  have hgen : Rat.HeightOneSpectrum.natGenerator v = (p : ℕ) :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hmap : v.asIdeal.map e = (Ideal.span {((p : ℕ) : 𝓞 ℚ)}).map e := by
    rw [← Rat.HeightOneSpectrum.span_natGenerator v, hgen, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hcomap := congrArg (Ideal.comap e) hmap
  simpa only [Ideal.comap_map_of_bijective _ e.bijective] using hcomap

/-- Over `ℚ`, the principal ideal generated by `ratReducedDiscr a b` in `𝓞 ℚ` coincides with the
reduced discriminant ideal `reducedDiscrIdeal ℚ a b`. -/
theorem span_ratReducedDiscr_eq_reducedDiscrIdeal {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Ideal.span {((ratReducedDiscr a b : ℕ) : 𝓞 ℚ)} = reducedDiscrIdeal ℚ a b := by
  let e := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
  have hmap_finset : (finite_setOf_isRamifiedAtFinitePlace ha hb).toFinset =
      (finite_setOf_rat_ramified ha hb).toFinset.map e.toEmbedding := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hv ↦ ⟨e.symm v, by simpa [e] using hv, e.apply_symm_apply v⟩,
      fun ⟨p, hp, hpv⟩ ↦ hpv ▸ hp⟩
  rw [reducedDiscrIdeal_eq_finset_prod ha hb, hmap_finset, Finset.prod_map,
    ratReducedDiscr_eq_finset_prod ha hb]
  classical
  generalize (finite_setOf_rat_ramified ha hb).toFinset = S
  induction S using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      ← Ideal.span_singleton_mul_span_singleton, ih]
    congr 1
    exact (asIdeal_primesEquiv_symm p).symm

/-- For nonzero `a, b ∈ ℚ`, `ratReducedDiscr a b = 1` iff `reducedDiscrIdeal ℚ a b = 1`. -/
theorem ratReducedDiscr_eq_one_iff_reducedDiscrIdeal_eq_one
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ratReducedDiscr a b = 1 ↔ reducedDiscrIdeal ℚ a b = 1 := by
  rw [← span_ratReducedDiscr_eq_reducedDiscrIdeal ha hb]
  constructor
  · intro h1
    rw [h1, Nat.cast_one, Ideal.span_singleton_one, Ideal.one_eq_top]
  · intro h1
    have htop : Ideal.span {((ratReducedDiscr a b : ℕ) : 𝓞 ℚ)} = ⊤ :=
      h1.trans Ideal.one_eq_top
    have hu : IsUnit ((ratReducedDiscr a b : ℕ) : 𝓞 ℚ) :=
      Ideal.span_singleton_eq_top.mp htop
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have huZ : IsUnit (ratReducedDiscr a b : ℤ) := by
      simpa using hu.map e.toRingHom
    rcases Int.isUnit_iff.mp huZ with hpos | hneg
    · exact_mod_cast hpos
    · omega

/-- For nonzero integers `m, n : ℤ`, every prime `p : ℕ` dividing `ratReducedDiscr m n` must divide
`2 * m * n`. -/
theorem dvd_two_mul_of_prime_dvd_ratReducedDiscr {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ratReducedDiscr (m : ℚ) (n : ℚ)) :
    (p : ℤ) ∣ 2 * m * n := by
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  by_contra hndvd
  have hp2m : ¬ (p : ℤ) ∣ 2 * m := fun h ↦ hndvd (dvd_mul_of_dvd_left h n)
  have hp2 : ¬ (p : ℤ) ∣ 2 := fun h ↦ hp2m (dvd_mul_of_dvd_left h m)
  have hpm : ¬ (p : ℤ) ∣ m := fun h ↦ hp2m (dvd_mul_of_dvd_right h 2)
  have hpn : ¬ (p : ℤ) ∣ n := fun h ↦ hndvd (dvd_mul_of_dvd_right h (2 * m))
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
  have hmem_iff (z : ℤ) : (z : 𝓞 ℚ) ∈ v.asIdeal ↔ (p : ℤ) ∣ z := by
    rw [asIdeal_primesEquiv_symm ⟨p, hp⟩, Ideal.mem_span_singleton]
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨e c, by simpa using congrArg e hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by simpa using hc)⟩⟩
  have hv2 : v.valuation ℚ 2 = 1 := by
    have h := (v.valuation_eq_one_iff_notMem (K := ℚ) (r := (2 : 𝓞 ℚ))).mpr
      (mt (hmem_iff 2).mp hp2)
    simpa only [map_ofNat] using h
  have hvm : v.valuation ℚ (m : ℚ) = 1 := by
    have h := (v.valuation_eq_one_iff_notMem (K := ℚ) (r := (m : 𝓞 ℚ))).mpr
      (mt (hmem_iff m).mp hpm)
    simpa only [map_intCast] using h
  have hvn : v.valuation ℚ (n : ℚ) = 1 := by
    have h := (v.valuation_eq_one_iff_notMem (K := ℚ) (r := (n : 𝓞 ℚ))).mpr
      (mt (hmem_iff n).mp hpn)
    simpa only [map_intCast] using h
  have h1 := TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one
    (a := Units.mk0 (m : ℚ) hmQ) (b := Units.mk0 (n : ℚ) hnQ) hv2 hvm hvn
  have hram := (prime_dvd_ratReducedDiscr_iff_isRamified hmQ hnQ hp).mp hdvd
  rw [isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_neg_one hmQ hnQ v, h1] at hram
  exact absurd hram (by decide)

/-- A rational quaternion algebra `ℍ[ℚ, a, b]` is small-ramified if its rational reduced
discriminant is the product of two distinct prime numbers. -/
def IsSmallRamifiedRatQuat (a b : ℚ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ratReducedDiscr a b = p * q

/-- Definitional unfolding of `IsSmallRamifiedRatQuat`. -/
theorem isSmallRamifiedRatQuat_def (a b : ℚ) :
    IsSmallRamifiedRatQuat a b =
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ratReducedDiscr a b = p * q) :=
  rfl

@[simp, grind =]
theorem isSmallRamifiedRatQuat_iff {a b : ℚ} :
    IsSmallRamifiedRatQuat a b ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ratReducedDiscr a b = p * q :=
  Iff.rfl

/-- Symmetry of `IsSmallRamifiedRatQuat` in `a` and `b`. -/
theorem isSmallRamifiedRatQuat_comm {a b : ℚ} :
    IsSmallRamifiedRatQuat a b ↔ IsSmallRamifiedRatQuat b a := by
  simp only [isSmallRamifiedRatQuat_iff, ratReducedDiscr_comm a b]

end LocalRamificationAndDiscriminant

/-! ### 4. Local-Global Splitting Criteria and the `ℚ(√5)` Counterexample -/

section LocalGlobalSplitting

private theorem hilbertSymbol_eq_one_iff_local_zero {K₀ : Type} [Field K₀] [NumberField K₀]
    (a b : K₀ˣ) :
    TauCeti.hilbertSymbol a b = 1 ↔
      (∀ v : HeightOneSpectrum (𝓞 K₀),
        TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1) ∧
      ∀ w : {w : InfinitePlace K₀ // w.IsReal},
        TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w a)
          (TauCeti.unitAtRealPlace w b) = 1 := by
  constructor
  · intro h1
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · have hu (x : K₀ˣ) : v.unitAtFinitePlace x =
          Units.map (algebraMap K₀ (v.adicCompletion K₀)).toMonoidHom x :=
        Units.ext (v.unitAtFinitePlace_apply x)
      rw [hu a, hu b]
      exact TauCeti.hilbertSymbol_units_map_eq_one_of_eq_one
        (algebraMap K₀ (v.adicCompletion K₀)) h1
    · have hu (x : K₀ˣ) : TauCeti.unitAtRealPlace w x =
          Units.map (embedding_of_isReal w.2).toMonoidHom x :=
        Units.ext (TauCeti.unitAtRealPlace_apply w x)
      rw [hu a, hu b]
      exact TauCeti.hilbertSymbol_units_map_eq_one_of_eq_one (embedding_of_isReal w.2) h1
  · rintro ⟨hfin, hreal⟩
    by_cases hsq : IsSquare (a : K₀)
    · have _ : Invertible (2 : K₀) := invertibleOfNonzero two_ne_zero
      exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left (Units.isSquare_coe_iff.mp hsq) b
    · rw [TauCeti.hilbertSymbol_eq_one_iff,
        TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hsq b]
      refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · have hv := hfin v
        rw [TauCeti.hilbertSymbol_eq_one_iff] at hv
        obtain ⟨u, v', huv⟩ := hv
        exact ⟨u, v', by simpa using huv⟩
      · have hw_sym :
            TauCeti.hilbertSymbol (Units.map (algebraMap K₀ w.Completion).toMonoidHom a)
              (Units.map (algebraMap K₀ w.Completion).toMonoidHom b) = 1 := by
          rcases w.isReal_or_isComplex with hw | hw
          · rw [TauCeti.hilbertSymbol_completion_eq_unitAtRealPlace ⟨w, hw⟩ a b]
            exact hreal ⟨w, hw⟩
          · exact TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hw _ _
        rw [TauCeti.hilbertSymbol_eq_one_iff] at hw_sym
        obtain ⟨u, v', huv⟩ := hw_sym
        exact ⟨u, v', by simpa using huv⟩

/-- **Hasse–Minkowski–Albert–Brauer–Hasse–Noether local-global splitting criterion.** Over any
number field `K` and nonzero `a, b ∈ K`, `ℍ[K, a, b]` splits if and only if its reduced
discriminant ideal equals `1` (`𝓞 K`) and no real infinite place of `K` ramifies in `ℍ[K, a, b]`. -/
theorem isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real
    {K : Type*} [Field K] [NumberField K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion K a b ↔
      reducedDiscrIdeal K a b = 1 ∧
        ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ IsRamifiedAtRealPlace K a b w := by
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq_zero]; decide
  rw [isSplitQuaternion_iff_hilbertSymbol_eq_one hchar ha hb, reducedDiscrIdeal_eq_one_iff ha hb]
  simp_rw [not_isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_one ha hb,
    not_isRamifiedAtRealPlace_iff_hilbertSymbol_eq_one ha hb]
  set ua := Units.mk0 a ha
  set ub := Units.mk0 b hb
  have _ : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have _ : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  let a₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) ua
  let b₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) ub
  have hua : Units.map (e : Shrink.{0} K →* K) a₀ = ua := Units.ext (e.apply_symm_apply ua)
  have hub : Units.map (e : Shrink.{0} K →* K) b₀ = ub := Units.ext (e.apply_symm_apply ub)
  rw [← hua, ← hub, TauCeti.hilbertSymbol_units_map_ringEquiv e a₀ b₀,
    hilbertSymbol_eq_one_iff_local_zero a₀ b₀]
  refine and_congr ?_ ?_
  · let ev := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
    exact ⟨fun hall v ↦ by
        obtain ⟨v₀, rfl⟩ := ev.surjective v
        simpa [ev] using hall v₀,
      fun hall v₀ ↦ by
        simpa [ev] using hall (ev v₀)⟩
  · let ew := InfinitePlace.realEquivOfRingEquiv e
    exact ⟨fun hall w ↦ by
        obtain ⟨w₀, rfl⟩ := ew.surjective w
        rw [TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ a₀,
          TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ b₀]
        exact hall w₀,
      fun hall w₀ ↦ by
        have hw := hall (ew w₀)
        rwa [TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ a₀,
          TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e w₀ b₀] at hw⟩

/-- Whenever `ℍ[K, a, b]` is unramified at every real infinite place of `K`, `ℍ[K, a, b]` splits
if and only if `reducedDiscrIdeal K a b = 1`. -/
theorem isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_unramified_real
    {K : Type*} [Field K] [NumberField K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal}, ¬ IsRamifiedAtRealPlace K a b w) :
    IsSplitQuaternion K a b ↔ reducedDiscrIdeal K a b = 1 := by
  rw [isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real ha hb,
    and_iff_left hreal]

/-- If at every real place of `K` either `a > 0` or `b > 0`, then `ℍ[K, a, b]` splits if and only
if `reducedDiscrIdeal K a b = 1`. -/
theorem isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_pos_at_real
    {K : Type*} [Field K] [NumberField K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpos : ∀ w : {w : InfinitePlace K // w.IsReal},
      0 < embedding_of_isReal w.2 a ∨ 0 < embedding_of_isReal w.2 b) :
    IsSplitQuaternion K a b ↔ reducedDiscrIdeal K a b = 1 :=
  isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_unramified_real ha hb fun w ↦
    (not_isRamifiedAtRealPlace_iff_pos ha hb w).mpr (hpos w)

/-- For nonzero natural numbers `m, n : ℕ`, `ℍ[K, m, n]` is automatically unramified at all real
places and hence splits over `K` if and only if `reducedDiscrIdeal K m n = 1`. -/
theorem isSplitQuaternion_natCast_iff_reducedDiscrIdeal_eq_one
    {K : Type*} [Field K] [NumberField K] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsSplitQuaternion K (m : K) (n : K) ↔ reducedDiscrIdeal K (m : K) (n : K) = 1 := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_of_pos_at_real hmK hnK fun w ↦ Or.inl ?_
  rw [map_natCast]
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)

/-- Over `ℚ`, `ℍ[ℚ, a, b]` (`a, b ≠ 0`) splits unconditionally if and only if
`ratReducedDiscr a b = 1` (even when `a < 0` and `b < 0`, since Hilbert's product formula rules out
ramification solely at the single real place of `ℚ`). -/
theorem isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion ℚ a b ↔ ratReducedDiscr a b = 1 := by
  rw [isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real ha hb,
    ← ratReducedDiscr_eq_one_iff_reducedDiscrIdeal_eq_one ha hb]
  refine ⟨And.left, fun h1 ↦ ⟨h1, fun w ↦ ?_⟩⟩
  rw [not_isRamifiedAtRealPlace_iff_hilbertSymbol_eq_one ha hb w]
  have hreal_eq (x : ℚˣ) :
      TauCeti.unitAtRealPlace w x = Units.map (algebraMap ℚ ℝ).toMonoidHom x := by
    ext
    simp [eq_ratCast]
  rw [hreal_eq, hreal_eq]
  have hpf := TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one
    (Units.mk0 a ha) (Units.mk0 b hb)
  have hfin1 : (∏ᶠ ℓ : Nat.Primes,
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (Units.mk0 a ha))
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (Units.mk0 b hb))) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun ℓ ↦ ?_
    rw [← TauCeti.hilbertSymbol_unitAtFinitePlace_rat ℓ,
      ← not_isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_one ha hb]
    have hnone := (reducedDiscrIdeal_eq_one_iff ha hb).mp
      ((ratReducedDiscr_eq_one_iff_reducedDiscrIdeal_eq_one ha hb).mp h1)
    exact hnone _
  rwa [hfin1, one_mul] at hpf

/-- Over `ℚ`, `ℍ[ℚ, a, b]` (`a, b ≠ 0`) splits unconditionally if and only if
`reducedDiscrIdeal ℚ a b = 1`. -/
theorem isSplitQuaternion_rat_iff_reducedDiscrIdeal_eq_one {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSplitQuaternion ℚ a b ↔ reducedDiscrIdeal ℚ a b = 1 :=
  (isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one ha hb).trans
    (ratReducedDiscr_eq_one_iff_reducedDiscrIdeal_eq_one ha hb)

/-- Over `ℚ`, `ℍ[ℚ, a, b]` (`a, b ≠ 0`) is a division algebra if and only if some prime `p`
divides `ratReducedDiscr a b`. -/
theorem isDivisionQuaternion_rat_iff_exists_prime_dvd_ratReducedDiscr
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsDivisionQuaternion ℚ a b ↔ ∃ p : ℕ, p.Prime ∧ p ∣ ratReducedDiscr a b := by
  have hchar : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  rw [isDivisionQuaternion_iff_not_isSplitQuaternion hchar ha hb,
    isSplitQuaternion_rat_iff_ratReducedDiscr_eq_one ha hb]
  exact ⟨fun hne ↦ Nat.exists_prime_and_dvd hne,
    fun ⟨p, hp, hdvd⟩ h1 ↦ hp.ne_one (Nat.dvd_one.mp (h1 ▸ hdvd))⟩

private lemma exists_goldenRatio_quadraticFiveRat :
    let _ : Fact (¬ IsSquare (5 : ℚ)) := ⟨by norm_num⟩
    let _ : NumberField (QuadraticAlgebra ℚ (5 : ℚ) 0) :=
      NumberField.of_module_finite ℚ (QuadraticAlgebra ℚ (5 : ℚ) 0)
    ∃ θ : 𝓞 (QuadraticAlgebra ℚ (5 : ℚ) 0),
      minpoly ℤ θ = X ^ 2 - X - 1 ∧
        Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ (5 : ℚ) 0)} = ⊤ := by
  intro _ _
  let K5 := QuadraticAlgebra ℚ (5 : ℚ) 0
  let θK : K5 := ⟨1 / 2, 1 / 2⟩
  have hθ_eq : θK ^ 2 - θK - 1 = 0 := by
    rw [sq]
    ext
    · change (θK * θK - θK - 1).re = 0
      dsimp only [θK]
      rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one,
        QuadraticAlgebra.re_mul]
      norm_num
    · change (θK * θK - θK - 1).im = 0
      dsimp only [θK]
      rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one,
        QuadraticAlgebra.im_mul]
      norm_num
  have hmonZ : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have haevalZ : aeval θK (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simpa only [map_sub, map_pow, aeval_X, map_one] using hθ_eq
  let θ : 𝓞 K5 := ⟨θK, ⟨X ^ 2 - X - 1, hmonZ, haevalZ⟩⟩
  have hnot_scalar : θK ∉ Set.range (algebraMap ℚ K5) := by
    rintro ⟨q, hq⟩
    have him := congrArg QuadraticAlgebra.im hq
    rw [QuadraticAlgebra.algebraMap_im] at him
    have him' : (0 : ℚ) = 1 / 2 := him
    norm_num at him'
  have hmonQ : (X ^ 2 - X - 1 : ℚ[X]).Monic := by monicity!
  have haevalQ : aeval θK (X ^ 2 - X - 1 : ℚ[X]) = 0 := by
    simpa only [map_sub, map_pow, aeval_X, map_one] using hθ_eq
  have hdvd : minpoly ℚ θK ∣ (X ^ 2 - X - 1 : ℚ[X]) := minpoly.dvd ℚ θK haevalQ
  have hmon_min : (minpoly ℚ θK).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral θK)
  have hdeg_pos : 0 < (minpoly ℚ θK).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral θK)
  have hdeg_le : (minpoly ℚ θK).natDegree ≤ 2 := by
    have hdeg2 : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [← hdeg2]
    exact natDegree_le_of_dvd hdvd hmonQ.ne_zero
  have hdeg_ne_one : (minpoly ℚ θK).natDegree ≠ 1 := by
    intro h1
    have hp : minpoly ℚ θK = X + C ((minpoly ℚ θK).coeff 0) := by
      have hc1 : (minpoly ℚ θK).coeff 1 = 1 := by
        rw [← h1, ← leadingCoeff, hmon_min.leadingCoeff]
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1.le, hc1, map_one, one_mul]
    have h0 := minpoly.aeval ℚ θK
    rw [hp, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg, ← map_neg] at h0
    exact hnot_scalar ⟨-(minpoly ℚ θK).coeff 0, h0.symm⟩
  have hdeg2 : (minpoly ℚ θK).natDegree = 2 := by omega
  have hminQ : minpoly ℚ θK = X ^ 2 - X - 1 := by
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := fun h0 ↦ hmonQ.ne_zero (by rw [hq, h0, mul_zero])
    have hdeg_rhs : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hdeg_q : q.natDegree = 0 := by
      have hsum := natDegree_mul hmon_min.ne_zero hq0
      rw [← hq, hdeg_rhs, hdeg2] at hsum
      omega
    have hmon_q : q.Monic := by
      rw [Monic.def]
      calc q.leadingCoeff
          = (minpoly ℚ θK).leadingCoeff * q.leadingCoeff := by
            rw [hmon_min.leadingCoeff, one_mul]
        _ = (X ^ 2 - X - 1 : ℚ[X]).leadingCoeff := by rw [← leadingCoeff_mul, ← hq]
        _ = 1 := hmonQ.leadingCoeff
    rw [hq, eq_one_of_monic_natDegree_zero hmon_q hdeg_q, mul_one]
  have hminZ : minpoly ℤ θ = X ^ 2 - X - 1 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    have hcoe : (minpoly ℤ θ).map (algebraMap ℤ ℚ) = minpoly ℚ (θ : K5) :=
      (NumberField.RingOfIntegers.minpoly_rat_coe θ).symm
    rw [hcoe]
    have hmap : (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ 2 - X - 1 : ℚ[X]) := by
      simp
    rw [hmap]
    exact hminQ
  have hgen : Algebra.adjoin ℚ {(θ : K5)} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z = algebraMap ℚ K5 (z.re - z.im) + algebraMap ℚ K5 (2 * z.im) * (θ : K5) := by
      ext
      · change z.re =
            (algebraMap ℚ K5 (z.re - z.im) + algebraMap ℚ K5 (2 * z.im) * θK).re
        rw [QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
        dsimp only [θK]
        ring
      · change z.im =
            (algebraMap ℚ K5 (z.re - z.im) + algebraMap ℚ K5 (2 * z.im) * θK).im
        rw [QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
          QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
        dsimp only [θK]
        ring
    rw [hz]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.self_mem_adjoin_singleton ℚ (θ : K5)))
  exact ⟨θ, hminZ, hgen⟩

/-- Counterexample over `K = ℚ(√5)` (`QuadraticAlgebra ℚ 5 0`) demonstrating the necessity of the
real-place condition in local-global quaternion splitting: `ℍ[ℚ(√5), -1, -1]` has trivial finite
reduced discriminant ideal `reducedDiscrIdeal K (-1) (-1) = 1`, yet it is a division algebra and
is not split over `ℚ(√5)`. -/
theorem counterexample_reducedDiscrIdeal_eq_one_sqrt5 :
    let _ : Fact (¬ IsSquare (5 : ℚ)) := ⟨by norm_num⟩
    let _ : NumberField (QuadraticAlgebra ℚ (5 : ℚ) 0) :=
      NumberField.of_module_finite ℚ (QuadraticAlgebra ℚ (5 : ℚ) 0)
    reducedDiscrIdeal (QuadraticAlgebra ℚ (5 : ℚ) 0) (-1) (-1) = 1 ∧
      IsDivisionQuaternion (QuadraticAlgebra ℚ (5 : ℚ) 0) (-1) (-1) ∧
      ¬ IsSplitQuaternion (QuadraticAlgebra ℚ (5 : ℚ) 0) (-1) (-1) := by
  intro _ _
  classical
  let K5 := QuadraticAlgebra ℚ (5 : ℚ) 0
  obtain ⟨θ, hmin, hgen⟩ := exists_goldenRatio_quadraticFiveRat
  have hprime2 : (Ideal.span {(2 : 𝓞 K5)}).IsPrime := by
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using
      TauCeti.NumberField.Sqrt5.isPrime_map_span_two hmin hgen
  let v₂ : HeightOneSpectrum (𝓞 K5) := ⟨Ideal.span {(2 : 𝓞 K5)}, hprime2, by simp⟩
  have hodd_unram : ∀ v : HeightOneSpectrum (𝓞 K5), v ≠ v₂ →
      TauCeti.hilbertSymbol (v.unitAtFinitePlace (-1 : K5ˣ))
        (v.unitAtFinitePlace (-1 : K5ˣ)) = 1 := by
    intro v hv
    have h2_notmem : (2 : 𝓞 K5) ∉ v.asIdeal := fun h2 ↦ hv <|
      HeightOneSpectrum.ext ((hprime2.isMaximal (by simp)).eq_of_le v.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr h2)).symm
    have hv2 : v.valuation K5 2 = 1 := by
      have h := (v.valuation_eq_one_iff_notMem (K := K5) (r := (2 : 𝓞 K5))).mpr h2_notmem
      simpa only [map_ofNat] using h
    exact TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one hv2 (by simp) (by simp)
  obtain ⟨w₁, w₂, hne, hw, -, -⟩ := TauCeti.NumberField.Sqrt5.exists_realPlaces_pos_neg hmin hgen
  have hreal_prod : ∏ w : {w : InfinitePlace K5 // w.IsReal},
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (-1 : K5ˣ))
        (TauCeti.unitAtRealPlace w (-1 : K5ˣ)) = 1 := by
    rw [show Finset.univ = ({w₁, w₂} : Finset {w : InfinitePlace K5 // w.IsReal}) by
      convert hw]
    rw [Finset.prod_pair hne,
      (TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff w₁ (-1) (-1)).mpr (by simp),
      (TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff w₂ (-1) (-1)).mpr (by simp)]
    decide
  have hv₂_unram : TauCeti.hilbertSymbol (v₂.unitAtFinitePlace (-1 : K5ˣ))
      (v₂.unitAtFinitePlace (-1 : K5ˣ)) = 1 := by
    have hpf := TauCeti.hilbertSymbol_productFormula (-1 : K5ˣ) (-1 : K5ˣ)
    rwa [finprod_eq_single _ v₂ hodd_unram, hreal_prod, mul_one] at hpf
  have hdiscr : reducedDiscrIdeal K5 (-1) (-1) = 1 := by
    rw [reducedDiscrIdeal_eq_one_iff (by norm_num) (by norm_num)]
    intro v
    rw [not_isRamifiedAtFinitePlace_iff_hilbertSymbol_eq_one (by norm_num) (by norm_num) v]
    have hu : Units.mk0 (-1 : K5) (by norm_num) = (-1 : K5ˣ) := Units.ext rfl
    rw [hu]
    by_cases hv : v = v₂
    · subst hv
      exact hv₂_unram
    · exact hodd_unram v hv
  have hram_w₁ : IsRamifiedAtRealPlace K5 (-1) (-1) w₁ := by
    rw [isRamifiedAtRealPlace_iff_neg (by norm_num) (by norm_num) w₁]
    simp
  have hnot_split : ¬ IsSplitQuaternion K5 (-1) (-1) := fun hsplit ↦
    ((isSplitQuaternion_iff_reducedDiscrIdeal_eq_one_and_unramified_real
      (K := K5) (a := -1) (b := -1) (by norm_num) (by norm_num)).mp hsplit).2 w₁ hram_w₁
  have hchar : ringChar K5 ≠ 2 := by rw [ringChar.eq_zero]; decide
  have hdiv : IsDivisionQuaternion K5 (-1) (-1) :=
    (isDivisionQuaternion_iff_not_isSplitQuaternion hchar (by norm_num) (by norm_num)).mpr
      hnot_split
  exact ⟨hdiscr, hdiv, hnot_split⟩

end LocalGlobalSplitting

end Papers.arxiv_2004_01040
