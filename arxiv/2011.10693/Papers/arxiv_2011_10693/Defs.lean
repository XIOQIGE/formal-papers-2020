module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jordan Broussard, "Templates, Arrays, and Overlays", arXiv:2011.10693 (v1),
https://arxiv.org/abs/2011.10693v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Arrays, Shift Operators, Templates, Overlays, and Initial Layouts

This module establishes the foundational definitions for bi-infinite two-dimensional arrays
`ℤ × ℤ → F` over a field `F`, commuting shift operators `X` (column shift) and `Y` (row shift),
templates as bivariate polynomials `MvPolynomial (Fin 2) F` acting faithfully via `X` and `Y`,
finitely supported overlays `(ℤ × ℤ) →₀ F` with shifted overlay / Hadamard product, the two-sided
bijection between templates and nonnegative-quadrant overlays, initial conditions layouts, basis
arrays and their pointwise linear combinations, standard and alternative layouts, overlay shape
predicates, and the concrete worked examples from Broussard's *Templates, Arrays, and Overlays*
(`arXiv:2011.10693v1`).

## Main declarations

* `Papers.arxiv_2011_10693.BiArray`, `Papers.arxiv_2011_10693.instModuleBiArray`: the vector
  space `ℤ × ℤ → F` of bi-infinite arrays (`Observation 1`).
* `Papers.arxiv_2011_10693.shiftX`, `Papers.arxiv_2011_10693.shiftY`,
  `Papers.arxiv_2011_10693.commute_shiftX_shiftY`: invertible commuting shift operators
  `(shiftX A) (r, c) = A (r, c - 1)` and `(shiftY A) (r, c) = A (r - 1, c)`.
* `Papers.arxiv_2011_10693.Template`, `Papers.arxiv_2011_10693.Template.evalOp`,
  `Papers.arxiv_2011_10693.Template.evalOp_injective`: bivariate polynomials
  `MvPolynomial (Fin 2) F` (`Definition 1`) and faithful evaluation `X ↦ shiftX`, `Y ↦ shiftY`.
* `Papers.arxiv_2011_10693.IsAnnihilatedBy`, `Papers.arxiv_2011_10693.IsTemplateArray`:
  annihilation by a linear operator (`Definition 2`) and by a template (`Definition 3`).
* `Papers.arxiv_2011_10693.Overlay`, `Papers.arxiv_2011_10693.Overlay.ofTemplate`,
  `Papers.arxiv_2011_10693.Overlay.toTemplate`, `Papers.arxiv_2011_10693.Overlay.apply`:
  finitely supported overlays `(ℤ × ℤ) →₀ F` (`Definition 4`), two-sided template-overlay
  correspondence, and the shifted overlay / Hadamard product.
* `Papers.arxiv_2011_10693.IsInitialLayout`, `Papers.arxiv_2011_10693.basisArray`,
  `Papers.arxiv_2011_10693.basisSumArray`: initial conditions layouts (`Definition 5`), basis
  arrays `E(p)`, and pointwise sums `∑ᶠ p : γ, d p * basisArray B hγ p.1 q`.
* `Papers.arxiv_2011_10693.IsOverlayBounds`, `Papers.arxiv_2011_10693.IsRectOverlay`,
  `Papers.arxiv_2011_10693.isRectOverlay_iff_isOverlayBounds`,
  `Papers.arxiv_2011_10693.exists_isOverlayBounds_of_support_bounds`: overlay bounding-box and
  rectangular corner-nonvanishing predicates (`Theorem 2`, `Lemma 4`, `Theorem 6`).
* `Papers.arxiv_2011_10693.standardLayoutAt`, `Papers.arxiv_2011_10693.standardLayout`,
  `Papers.arxiv_2011_10693.diagonalHalfRowLayout`: standard (`Definition 6`, `Theorem 2`) and
  diagonal-plus-half-row (`Lemma 3`) layouts.
* `Papers.arxiv_2011_10693.triangularTemplate`, `Papers.arxiv_2011_10693.triangularOverlay`:
  the three-term triangular template `b₀₀ + b₁₀ Y + b₁₁ X Y` and its overlay (`Lemma 3`).
* `Papers.arxiv_2011_10693.pascalTemplate`, `Papers.arxiv_2011_10693.workedTemplate`: concrete
  worked examples (`T = I - Y(I + X)` and `T = XY + 3Y + 2X - I`) with recurrence and entry
  formulas.

## Source correspondence

* Observation 1 (`Templates_Arrays_and_Overlays.tex:111`): `BiArray`, `instModuleBiArray`
* Shift operators (`Templates_Arrays_and_Overlays.tex:115`): `shiftX`, `shiftY`,
  `shiftX_comp_shiftY`, `commute_shiftX_shiftY`, `shiftXEquiv`, `shiftYEquiv`
* Definition 1 (`Templates_Arrays_and_Overlays.tex:117-121`): `Template`, `Template.evalOp`,
  `Template.evalOp_injective`
* Definition 2 (`Templates_Arrays_and_Overlays.tex:123-125`): `IsAnnihilatedBy`
* Definition 3 (`Templates_Arrays_and_Overlays.tex:127-129`): `IsTemplateArray`
* Definition 4 (`Templates_Arrays_and_Overlays.tex:141-143`, `158-165`): `Overlay`,
  `Overlay.ofTemplate`, `Overlay.toTemplate`, `Overlay.toTemplate_ofTemplate`,
  `Overlay.ofTemplate_toTemplate`, `Overlay.apply`, `Overlay.apply_ofTemplate`
* Worked examples (`Templates_Arrays_and_Overlays.tex:131-138`, `218-626`): `pascalTemplate`,
  `isTemplateArray_pascalTemplate_iff`, `ofTemplate_pascalTemplate_entry`,
  `pascalOverlay_isOverlayBounds`, `workedTemplate`, `isTemplateArray_workedTemplate_iff`,
  `ofTemplate_workedTemplate_entry`, `workedOverlay_isRectOverlay`, `worked_example_entries`
* Theorem 2 & Definition 6 (,
  `Templates_Arrays_and_Overlays.tex:633-636`, `978-980`): `IsOverlayBounds`,
  `exists_isOverlayBounds_of_support_bounds`, `standardLayoutAt`, `standardLayout`
* Definition 5 (`Templates_Arrays_and_Overlays.tex:972-976`): `IsInitialLayout`,
  `isInitialLayout_zero_iff`, `ne_univ_of_isInitialLayout_of_ne_zero`, `basisArray`, `basisSumArray`
* Lemma 3 (`Templates_Arrays_and_Overlays.tex:982-1049`): `triangularTemplate`,
  `triangularOverlay`, `diagonalHalfRowLayout`
* Lemma 4, Theorem 5, Theorem 6 & Lemma 7 (`Templates_Arrays_and_Overlays.tex:1225-1338`):
  `IsRectOverlay`, `isRectOverlay_iff_isOverlayBounds`, `basisArray`, `basisSumArray`

## Formalization Notes

In the worked example (`Templates_Arrays_and_Overlays.tex:456`), the narrative text writes
`$0*1+0*3+1*2-z*-1=0$` where the diagram (`lines 500-507`) computes `0*1 + 1*3 + 0*2 + z*(-1) = 0`
giving `z = 3` at `(2, 1)`. In the final diagram (`lines 561-562`), cell `(3, 2)` is printed as
`58` rather than `3 + 3 * 13 + 2 * 9 = 60` and cell `(3, 3)` as `249` rather than `253`;
`worked_example_entries` records the exact recurrence values `A (3, 2) = 60` and `A (3, 3) = 253`.
-/

public section

namespace Papers.arxiv_2011_10693

/-- A bi-infinite two-dimensional array `A : ℤ × ℤ → F`, indexed by `(row, column)`. -/
abbrev BiArray (F : Type*) : Type _ := ℤ × ℤ → F

/-- The set of arrays `ℤ × ℤ → F` forms a vector space over `F` under entry-wise addition and
scalar multiplication. -/
noncomputable abbrev instModuleBiArray (F : Type*) [Field F] : Module F (BiArray F) :=
  Pi.module (ℤ × ℤ) (fun _ ↦ F) F

lemma instModuleBiArray_def (F : Type*) [Field F] :
    instModuleBiArray F = Pi.module (ℤ × ℤ) (fun _ ↦ F) F := rfl

/-- A template is a bivariate polynomial in the commuting shift operators `X` (variable `0`)
and `Y` (variable `1`) over `F`. -/
abbrev Template (F : Type*) [CommSemiring F] : Type _ := MvPolynomial (Fin 2) F

/-- An overlay is an array `(ℤ × ℤ) →₀ F` with finite support, where entry `(i, j)` represents
the coefficient `b_{i,j}` of `X^j Y^i` in a template. -/
abbrev Overlay (F : Type*) [Zero F] : Type _ := (ℤ × ℤ) →₀ F

section Layouts

/-- The standard initial conditions layout anchored at row `r₀`: `m` consecutive rows
`r₀ ≤ r < r₀ + m`, together with `u` consecutive columns `a ≤ c < a + u` above (`r < r₀`) and
`l` consecutive columns `d ≤ c < d + l` below (`r₀ + m ≤ r`). -/
@[expose] def standardLayoutAt (r₀ : ℤ) (m u l : ℕ) (a d : ℤ) : Set (ℤ × ℤ) :=
  {p | (r₀ ≤ p.1 ∧ p.1 < r₀ + m) ∨ (p.1 < r₀ ∧ a ≤ p.2 ∧ p.2 < a + u) ∨
    (r₀ + m ≤ p.1 ∧ d ≤ p.2 ∧ p.2 < d + l)}

@[simp, grind =] lemma mem_standardLayoutAt_iff (r₀ : ℤ) (m u l : ℕ) (a d : ℤ) (r c : ℤ) :
    (r, c) ∈ standardLayoutAt r₀ m u l a d ↔
      (r₀ ≤ r ∧ r < r₀ + m) ∨ (r < r₀ ∧ a ≤ c ∧ c < a + u) ∨
      (r₀ + m ≤ r ∧ d ≤ c ∧ c < d + l) := Iff.rfl

/-- The standard initial conditions layout anchored at row `0`: `m` consecutive rows
`0 ≤ r < m`, together with `u` consecutive columns `a ≤ c < a + u` above (`r < 0`) and `l`
consecutive columns `d ≤ c < d + l` below (`m ≤ r`). -/
@[expose] def standardLayout (m u l : ℕ) (a d : ℤ) : Set (ℤ × ℤ) := standardLayoutAt 0 m u l a d

lemma standardLayout_eq_standardLayoutAt_zero (m u l : ℕ) (a d : ℤ) :
    standardLayout m u l a d = standardLayoutAt 0 m u l a d := rfl

@[simp, grind =] lemma mem_standardLayout_iff (m u l : ℕ) (a d : ℤ) (r c : ℤ) :
    (r, c) ∈ standardLayout m u l a d ↔
      (0 ≤ r ∧ r < m) ∨ (r < 0 ∧ a ≤ c ∧ c < a + u) ∨ ((m : ℤ) ≤ r ∧ d ≤ c ∧ c < d + l) := by
  simp [standardLayout_eq_standardLayoutAt_zero]

/-- When `m = 0` and `u = l = n` with `a = d`, `standardLayout` reduces to `n` consecutive full
columns `a ≤ c < a + n`. -/
lemma standardLayout_zero_eq (n : ℕ) (a : ℤ) :
    standardLayout 0 n n a a = {p : ℤ × ℤ | a ≤ p.2 ∧ p.2 < a + n} := by
  ext ⟨r, c⟩
  change (r, c) ∈ standardLayout 0 n n a a ↔ a ≤ c ∧ c < a + n
  rw [mem_standardLayout_iff]; omega

/-- The alternative initial conditions layout consisting of the main diagonal `{(i, i) | i ∈ ℤ}`
together with the strict left half-row `{(k, c) | c < k}` at row `k`. -/
@[expose] def diagonalHalfRowLayout (k : ℤ) : Set (ℤ × ℤ) :=
  {p | p.1 = p.2 ∨ (p.1 = k ∧ p.2 < k)}

@[simp, grind =] lemma mem_diagonalHalfRowLayout_iff (k r c : ℤ) :
    (r, c) ∈ diagonalHalfRowLayout k ↔ r = c ∨ (r = k ∧ c < k) := Iff.rfl

end Layouts

section VectorSpace

variable {F : Type*} [Field F]

/-- The horizontal right-shift operator `X` on bi-infinite arrays: `(X A)_{r,c} = A_{r, c - 1}`. -/
@[expose] def shiftX : BiArray F →ₗ[F] BiArray F :=
  { toFun := fun A p ↦ A (p.1, p.2 - 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The vertical down-shift operator `Y` on bi-infinite arrays: `(Y A)_{r,c} = A_{r - 1, c}`. -/
@[expose] def shiftY : BiArray F →ₗ[F] BiArray F :=
  { toFun := fun A p ↦ A (p.1 - 1, p.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The horizontal left-shift operator `X⁻¹`: `(X⁻¹ A)_{r,c} = A_{r, c + 1}`. -/
@[expose] def shiftXInv : BiArray F →ₗ[F] BiArray F :=
  { toFun := fun A p ↦ A (p.1, p.2 + 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- The vertical up-shift operator `Y⁻¹`: `(Y⁻¹ A)_{r,c} = A_{r + 1, c}`. -/
@[expose] def shiftYInv : BiArray F →ₗ[F] BiArray F :=
  { toFun := fun A p ↦ A (p.1 + 1, p.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma shiftX_apply (A : BiArray F) (r c : ℤ) :
    shiftX A (r, c) = A (r, c - 1) := rfl
@[simp, grind =] lemma shiftY_apply (A : BiArray F) (r c : ℤ) :
    shiftY A (r, c) = A (r - 1, c) := rfl
@[simp, grind =] lemma shiftXInv_apply (A : BiArray F) (r c : ℤ) :
    shiftXInv A (r, c) = A (r, c + 1) := rfl
@[simp, grind =] lemma shiftYInv_apply (A : BiArray F) (r c : ℤ) :
    shiftYInv A (r, c) = A (r + 1, c) := rfl

/-- The shift operator `X` as a linear automorphism of `BiArray F`. -/
@[expose] def shiftXEquiv : BiArray F ≃ₗ[F] BiArray F :=
  LinearEquiv.ofLinearMap shiftX shiftXInv (by ext A ⟨r, c⟩; simp) (by ext A ⟨r, c⟩; simp)

/-- The shift operator `Y` as a linear automorphism of `BiArray F`. -/
@[expose] def shiftYEquiv : BiArray F ≃ₗ[F] BiArray F :=
  LinearEquiv.ofLinearMap shiftY shiftYInv (by ext A ⟨r, c⟩; simp) (by ext A ⟨r, c⟩; simp)

@[simp] lemma shiftXEquiv_apply (A : BiArray F) (r c : ℤ) :
    shiftXEquiv A (r, c) = A (r, c - 1) := rfl
@[simp] lemma shiftXEquiv_symm_apply (A : BiArray F) (r c : ℤ) :
    shiftXEquiv.symm A (r, c) = A (r, c + 1) := rfl
@[simp] lemma shiftYEquiv_apply (A : BiArray F) (r c : ℤ) :
    shiftYEquiv A (r, c) = A (r - 1, c) := rfl
@[simp] lemma shiftYEquiv_symm_apply (A : BiArray F) (r c : ℤ) :
    shiftYEquiv.symm A (r, c) = A (r + 1, c) := rfl

/-- The shift operators `X` and `Y` commute: `X ∘ Y = Y ∘ X`. -/
lemma shiftX_comp_shiftY :
    (shiftX (F := F)).comp shiftY = (shiftY (F := F)).comp shiftX := by
  ext A ⟨r, c⟩; rfl

/-- The shift operators `X` and `Y` commute in `Module.End F (BiArray F)`. -/
lemma commute_shiftX_shiftY : Commute (shiftX (F := F)) shiftY :=
  shiftX_comp_shiftY

/-- Iterating `shiftX` `k` times shifts the column index by `k`. -/
@[simp]
lemma shiftX_pow_apply (k : ℕ) (A : BiArray F) (r c : ℤ) :
    ((shiftX (F := F)) ^ k) A (r, c) = A (r, c - k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftX_apply, ih]
    exact congrArg A (Prod.ext rfl (by omega))

/-- Iterating `shiftY` `k` times shifts the row index by `k`. -/
@[simp]
lemma shiftY_pow_apply (k : ℕ) (A : BiArray F) (r c : ℤ) :
    ((shiftY (F := F)) ^ k) A (r, c) = A (r - k, c) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftY_apply, ih]
    exact congrArg A (Prod.ext (by omega) rfl)

/-- The polynomial indeterminate `X` (column shift) in `Template F`. -/
@[expose] noncomputable def templateX : Template F := MvPolynomial.X 0

/-- The polynomial indeterminate `Y` (row shift) in `Template F`. -/
@[expose] noncomputable def templateY : Template F := MvPolynomial.X 1

private def shiftMonomialHom : Multiplicative (Fin 2 →₀ ℕ) →* Module.End F (BiArray F) where
  toFun m :=
    let d := m.toAdd
    { toFun := fun A p ↦ A (p.1 - (d 1 : ℤ), p.2 - (d 0 : ℤ))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext A ⟨r, c⟩; simp
  map_mul' m₁ m₂ := by
    ext A ⟨r, c⟩
    change A (r - ↑((m₁.toAdd + m₂.toAdd) 1), c - ↑((m₁.toAdd + m₂.toAdd) 0)) =
      A (r - ↑(m₁.toAdd 1) - ↑(m₂.toAdd 1), c - ↑(m₁.toAdd 0) - ↑(m₂.toAdd 0))
    exact congrArg A (Prod.ext (by simp; omega) (by simp; omega))

/-- The `F`-algebra homomorphism evaluating a template polynomial at `X ↦ shiftX`, `Y ↦ shiftY`. -/
noncomputable def Template.evalOp : Template F →ₐ[F] Module.End F (BiArray F) :=
  AddMonoidAlgebra.lift F (Module.End F (BiArray F)) (Fin 2 →₀ ℕ) shiftMonomialHom

@[simp] lemma Template.evalOp_monomial (d : Fin 2 →₀ ℕ) (a : F) (A : BiArray F) (r c : ℤ) :
    Template.evalOp (MvPolynomial.monomial d a) A (r, c) =
      a * A (r - (d 1 : ℤ), c - (d 0 : ℤ)) := by
  change (AddMonoidAlgebra.lift F (Module.End F (BiArray F)) (Fin 2 →₀ ℕ) shiftMonomialHom
    (AddMonoidAlgebra.single d a)) A (r, c) = _
  rw [AddMonoidAlgebra.lift_single]; rfl

@[simp] lemma Template.evalOp_X : Template.evalOp (F := F) templateX = shiftX := by
  ext A ⟨r, c⟩; rw [templateX, MvPolynomial.X, Template.evalOp_monomial]; simp

@[simp] lemma Template.evalOp_Y : Template.evalOp (F := F) templateY = shiftY := by
  ext A ⟨r, c⟩; rw [templateY, MvPolynomial.X, Template.evalOp_monomial]; simp

/-- Explicit expansion of `(T A)_{r,c}` as a finite sum over the support of the polynomial `T`. -/
lemma Template.evalOp_apply (T : Template F) (A : BiArray F) (r c : ℤ) :
    Template.evalOp T A (r, c) =
      ∑ d ∈ T.support, T.coeff d * A (r - (d 1 : ℤ), c - (d 0 : ℤ)) := by
  conv_lhs => rw [T.as_sum]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun d _ ↦ Template.evalOp_monomial d (T.coeff d) A r c

lemma Template.evalOp_def (T : Template F) :
    Template.evalOp T =
      ∑ d ∈ T.support, T.coeff d • ((shiftX (F := F)) ^ d 0 * (shiftY (F := F)) ^ d 1) := by
  ext A ⟨r, c⟩
  rw [Template.evalOp_apply, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, Pi.smul_apply, smul_eq_mul,
    shiftX_pow_apply, shiftY_pow_apply]

/-- An array `A` is annihilated by a linear operator `Ψ` if `Ψ A = 0`. -/
@[expose] def IsAnnihilatedBy (Ψ : Module.End F (BiArray F)) (A : BiArray F) : Prop := Ψ A = 0

@[simp, grind =] lemma isAnnihilatedBy_iff (Ψ : Module.End F (BiArray F)) (A : BiArray F) :
    IsAnnihilatedBy Ψ A ↔ Ψ A = 0 := Iff.rfl

/-- An array `A` is a template array with template `T` if `A` is annihilated by `T.evalOp`. -/
@[expose] def IsTemplateArray (T : Template F) (A : BiArray F) : Prop :=
  IsAnnihilatedBy (Template.evalOp T) A

@[simp, grind =] lemma isTemplateArray_iff (T : Template F) (A : BiArray F) :
    IsTemplateArray T A ↔ Template.evalOp T A = 0 := Iff.rfl

/-- Entry-wise characterization of being a template array with template `T`. -/
lemma isTemplateArray_iff_forall (T : Template F) (A : BiArray F) :
    IsTemplateArray T A ↔
      ∀ r c : ℤ, ∑ d ∈ T.support, T.coeff d * A (r - (d 1 : ℤ), c - (d 0 : ℤ)) = 0 := by
  rw [isTemplateArray_iff, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, Template.evalOp_apply]

/-- The overlay product (shifted Hadamard product) of an overlay `B` with an array `A` at
reference cell `(r, c)`: `∑ q ∈ B.support, B q * A (r - q.1, c - q.2)`. -/
noncomputable def Overlay.apply (B : Overlay F) (A : BiArray F) : BiArray F :=
  fun p ↦ ∑ q ∈ B.support, B q * A (p.1 - q.1, p.2 - q.2)

lemma Overlay.apply_def (B : Overlay F) (A : BiArray F) (r c : ℤ) :
    B.apply A (r, c) = ∑ q ∈ B.support, B q * A (r - q.1, c - q.2) := by rfl

/-- Applying an overlay `B` is an `F`-linear endomorphism of `BiArray F`. -/
noncomputable def Overlay.toLinearMap (B : Overlay F) : Module.End F (BiArray F) where
  toFun := B.apply
  map_add' A₁ A₂ := by ext ⟨r, c⟩; simp [Overlay.apply, mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    ext ⟨r, c⟩
    simp only [Overlay.apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring

@[simp, grind =] lemma Overlay.toLinearMap_apply (B : Overlay F) (A : BiArray F) (r c : ℤ) :
    B.toLinearMap A (r, c) = ∑ q ∈ B.support, B q * A (r - q.1, c - q.2) := by rfl

/-- Any finite superset `S` of `B.support` computes the same overlay product. -/
lemma Overlay.apply_eq_sum_of_support_subset (B : Overlay F) (A : BiArray F)
    {S : Finset (ℤ × ℤ)} (hS : B.support ⊆ S) (r c : ℤ) :
    B.apply A (r, c) = ∑ q ∈ S, B q * A (r - q.1, c - q.2) := by
  rw [Overlay.apply_def]
  exact Finset.sum_subset hS fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, zero_mul]

/-- The overlay product of `B` with `A` on an explicit rectangle `[0..m] × [0..n]` when
`B.support ⊆ Icc 0 m ×ˢ Icc 0 n`. -/
lemma Overlay.apply_eq_double_sum (B : Overlay F) (A : BiArray F) {m n : ℕ}
    (hsupp : ∀ p ∈ B.support, 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n) (r c : ℤ) :
    B.apply A (r, c) =
      ∑ i ∈ Finset.Icc (0 : ℤ) m, ∑ j ∈ Finset.Icc (0 : ℤ) n, B (i, j) * A (r - i, c - j) := by
  rw [← Finset.sum_product']
  refine B.apply_eq_sum_of_support_subset A (fun p hp ↦ ?_) r c
  rcases hsupp p hp with ⟨h1, h2, h3, h4⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩

/-- The overlay associated to a template `T`, placing the coefficient of `X^c Y^r` at `(r, c)`. -/
noncomputable def Overlay.ofTemplate (T : Template F) : Overlay F :=
  ∑ d ∈ T.support, Finsupp.single ((d 1 : ℤ), (d 0 : ℤ)) (T.coeff d)

lemma Overlay.ofTemplate_def (T : Template F) :
    Overlay.ofTemplate T =
      ∑ d ∈ T.support, Finsupp.single ((d 1 : ℤ), (d 0 : ℤ)) (T.coeff d) := by rfl

/-- Lookup of an entry in `Overlay.ofTemplate T` at nonnegative integer coordinates `(i, j)`. -/
@[simp]
lemma Overlay.ofTemplate_apply_natCast (T : Template F) (i j : ℕ) :
    Overlay.ofTemplate T ((i : ℤ), (j : ℤ)) =
      T.coeff (Finsupp.equivFunOnFinite.symm ![j, i]) := by
  classical
  rw [Overlay.ofTemplate_def, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  let d₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j, i]
  have hd₀ : ∀ d : Fin 2 →₀ ℕ, ((d 1 : ℤ), (d 0 : ℤ)) = ((i : ℤ), (j : ℤ)) ↔ d = d₀ := by
    intro d
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [d₀]⟩
    have h1 : d 1 = i := Int.ofNat.inj (congrArg Prod.fst h)
    have h0 : d 0 = j := Int.ofNat.inj (congrArg Prod.snd h)
    ext k; fin_cases k <;> simp [d₀, h0, h1]
  simp_rw [hd₀]
  rw [Finset.sum_ite_eq']
  by_cases hmem : d₀ ∈ T.support
  · simp [hmem, d₀]
  · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem, d₀]

/-- `Overlay.ofTemplate T` vanishes outside the nonnegative quadrant `ℕ × ℕ`. -/
lemma Overlay.ofTemplate_apply_eq_zero_of_neg (T : Template F) {r c : ℤ}
    (h : r < 0 ∨ c < 0) : Overlay.ofTemplate T (r, c) = 0 := by
  classical
  rw [Overlay.ofTemplate_def, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  exact Finset.sum_eq_zero fun d _ ↦ ite_eq_right fun heq ↦ by
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega

/-- Every entry in the support of `Overlay.ofTemplate T` lies in `ℕ × ℕ`. -/
lemma Overlay.ofTemplate_support_nonneg (T : Template F) {p : ℤ × ℤ}
    (hp : p ∈ (Overlay.ofTemplate T).support) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  by_contra h
  have hor : p.1 < 0 ∨ p.2 < 0 := by omega
  exact Finsupp.mem_support_iff.mp hp (Overlay.ofTemplate_apply_eq_zero_of_neg T hor)

/-- The overlay product of `Overlay.ofTemplate T` with `A` equals `Template.evalOp T A`. -/
lemma Overlay.apply_ofTemplate (T : Template F) (A : BiArray F) :
    (Overlay.ofTemplate T).apply A = Template.evalOp T A := by
  classical
  ext ⟨r, c⟩
  rw [Template.evalOp_apply]
  let f : (Fin 2 →₀ ℕ) → ℤ × ℤ := fun d ↦ ((d 1 : ℤ), (d 0 : ℤ))
  have hf_inj : Set.InjOn f (T.support : Set (Fin 2 →₀ ℕ)) := fun d₁ _ d₂ _ h ↦ by
    have h1 : d₁ 1 = d₂ 1 := Int.ofNat.inj (congrArg Prod.fst h)
    have h0 : d₁ 0 = d₂ 0 := Int.ofNat.inj (congrArg Prod.snd h)
    ext k; fin_cases k <;> assumption
  have hsub : (Overlay.ofTemplate T).support ⊆ T.support.image f := fun p hp ↦ by
    rw [Finsupp.mem_support_iff, Overlay.ofTemplate_def, Finsupp.finsetSum_apply] at hp
    simp only [Finsupp.single_apply] at hp
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Finset.mem_image.mpr ⟨d, hd, by by_contra hne'; exact hne (ite_eq_right hne')⟩
  rw [Overlay.apply_eq_sum_of_support_subset _ _ hsub, Finset.sum_image hf_inj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hval : Overlay.ofTemplate T (f d) = T.coeff d := by
    rw [Overlay.ofTemplate_apply_natCast]
    exact congrArg T.coeff (by ext k; fin_cases k <;> simp)
  rw [hval]

/-- An array `A` is annihilated by `Overlay.ofTemplate T` iff `A` is a template array with `T`. -/
lemma isAnnihilatedBy_ofTemplate_iff (T : Template F) (A : BiArray F) :
    IsAnnihilatedBy (Overlay.ofTemplate T).toLinearMap A ↔ IsTemplateArray T A := by
  simp only [isAnnihilatedBy_iff, isTemplateArray_iff]
  change (Overlay.ofTemplate T).apply A = 0 ↔ Template.evalOp T A = 0
  rw [Overlay.apply_ofTemplate]

/-- Convert an overlay supported in the nonnegative quadrant `ℕ × ℕ` back to a template. -/
noncomputable def Overlay.toTemplate (B : Overlay F) : Template F :=
  ∑ p ∈ B.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat]) (B p)

lemma Overlay.toTemplate_def (B : Overlay F) :
    B.toTemplate =
      ∑ p ∈ B.support,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat]) (B p) := by
  rfl

/-- If an overlay `B` is supported in the nonnegative quadrant `ℕ × ℕ`, then converting `B` to a
template and back recovers `B`. -/
lemma Overlay.ofTemplate_toTemplate (B : Overlay F)
    (hnonneg : ∀ p ∈ B.support, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    Overlay.ofTemplate B.toTemplate = B := by
  classical
  ext ⟨r, c⟩
  by_cases hneg : r < 0 ∨ c < 0
  · rw [Overlay.ofTemplate_apply_eq_zero_of_neg _ hneg]
    by_contra hne
    have ⟨h1, h2⟩ := hnonneg (r, c) (Finsupp.mem_support_iff.mpr (Ne.symm hne))
    omega
  · push Not at hneg
    lift r to ℕ using hneg.1; lift c to ℕ using hneg.2
    rw [Overlay.ofTemplate_apply_natCast, Overlay.toTemplate_def, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    have hiff : ∀ p ∈ B.support,
        (Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat] =
          Finsupp.equivFunOnFinite.symm ![c, r]) ↔ p = ((r : ℤ), (c : ℤ)) := fun p hp ↦ by
      have ⟨hp1, hp2⟩ := hnonneg p hp
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
      have h' := Finsupp.equivFunOnFinite.symm.injective h
      have h0 : p.2.toNat = c := congrFun h' 0
      have h1 : p.1.toNat = r := congrFun h' 1
      ext <;> dsimp <;> omega
    have hsum :
        (∑ p ∈ B.support,
          if Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat] =
              Finsupp.equivFunOnFinite.symm ![c, r] then B p else 0) =
        ∑ p ∈ B.support, if p = ((r : ℤ), (c : ℤ)) then B p else 0 :=
      Finset.sum_congr rfl fun p hp ↦ if_congr (hiff p hp) rfl rfl
    rw [hsum, Finset.sum_ite_eq', Finsupp.if_mem_support]

/-- For an overlay `B` supported in `ℕ × ℕ`, `B.toTemplate` induces the exact same linear operator
on `BiArray F` as `B.apply`. -/
lemma Overlay.evalOp_toTemplate (B : Overlay F)
    (hnonneg : ∀ p ∈ B.support, 0 ≤ p.1 ∧ 0 ≤ p.2) (A : BiArray F) :
    Template.evalOp B.toTemplate A = B.apply A := by
  rw [← Overlay.apply_ofTemplate, Overlay.ofTemplate_toTemplate B hnonneg]

private def deltaOrigin : BiArray F := fun p ↦ if p = (0, 0) then 1 else 0

private lemma apply_deltaOrigin (B : Overlay F) (p : ℤ × ℤ) :
    B.apply deltaOrigin p = B p := by
  classical
  rcases p with ⟨r, c⟩
  rw [Overlay.apply_def]
  have hsum :
      (∑ q ∈ B.support, B q * deltaOrigin (r - q.1, c - q.2)) =
        ∑ q ∈ B.support, if q = (r, c) then B q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases q with ⟨i, j⟩
    dsimp only [deltaOrigin]
    by_cases h : i = r ∧ j = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h1 : ¬ (r - i, c - j) = (0, 0) := by simp only [Prod.mk.injEq]; omega
      have h2 : ¬ (i, j) = (r, c) := by simp only [Prod.mk.injEq]; omega
      rw [ite_eq_right h1, mul_zero, ite_eq_right h2]
  rw [hsum, Finset.sum_ite_eq', Finsupp.if_mem_support]

/-- Two overlays inducing the same linear operator on `BiArray F` are equal. -/
lemma Overlay.toLinearMap_injective : Function.Injective (Overlay.toLinearMap (F := F)) := by
  intro B₁ B₂ h
  ext p
  rw [← apply_deltaOrigin B₁ p, ← apply_deltaOrigin B₂ p]
  exact congrFun (LinearMap.congr_fun h deltaOrigin) p

/-- Converting any template `T` to its overlay and back recovers `T`. -/
@[simp]
lemma Overlay.toTemplate_ofTemplate (T : Template F) :
    (Overlay.ofTemplate T).toTemplate = T := by
  classical
  ext d
  rw [Overlay.toTemplate_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hiff : ∀ p ∈ (Overlay.ofTemplate T).support,
      (Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat] = d) ↔
        p = ((d 1 : ℤ), (d 0 : ℤ)) := fun p hp ↦ by
    have ⟨hp1, hp2⟩ := Overlay.ofTemplate_support_nonneg T hp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      ext <;> simp <;> omega
    · rw [h]
      ext k; fin_cases k <;> simp
  have hsum :
      (∑ p ∈ (Overlay.ofTemplate T).support,
        if Finsupp.equivFunOnFinite.symm ![p.2.toNat, p.1.toNat] = d then
          Overlay.ofTemplate T p else 0) =
      ∑ p ∈ (Overlay.ofTemplate T).support,
        if p = ((d 1 : ℤ), (d 0 : ℤ)) then Overlay.ofTemplate T p else 0 :=
    Finset.sum_congr rfl fun p hp ↦ if_congr (hiff p hp) rfl rfl
  rw [hsum, Finset.sum_ite_eq', Finsupp.if_mem_support, Overlay.ofTemplate_apply_natCast]
  exact congrArg T.coeff (by ext k; fin_cases k <;> simp)

/-- `Overlay.ofTemplate` is injective: distinct templates have distinct overlays. -/
lemma Overlay.ofTemplate_injective : Function.Injective (Overlay.ofTemplate (F := F)) :=
  Function.LeftInverse.injective Overlay.toTemplate_ofTemplate

/-- `Template.evalOp` is injective: distinct polynomial templates induce distinct linear operators
on `BiArray F` (`X` and `Y` are algebraically independent over `F`). -/
theorem Template.evalOp_injective : Function.Injective (Template.evalOp (F := F)) := by
  intro T₁ T₂ h
  apply Overlay.ofTemplate_injective
  apply Overlay.toLinearMap_injective
  ext A ⟨r, c⟩
  change (Overlay.ofTemplate T₁).apply A (r, c) = (Overlay.ofTemplate T₂).apply A (r, c)
  rw [Overlay.apply_ofTemplate, Overlay.apply_ofTemplate, h]

/-- The subspace of arrays annihilated by an overlay `B`. -/
noncomputable def Overlay.solutionSpace (B : Overlay F) : Submodule F (BiArray F) :=
  LinearMap.ker B.toLinearMap

@[simp, grind =]
lemma Overlay.mem_solutionSpace_iff (B : Overlay F) (A : BiArray F) :
    A ∈ B.solutionSpace ↔ B.apply A = 0 := by rfl

/-- An initial conditions layout `γ : Set (ℤ × ℤ)` for an overlay `B` is one for which every
assignment of initial values `g : γ → F` extends to a unique array `A : BiArray F` annihilated by
`B`. -/
@[expose] def IsInitialLayout (B : Overlay F) (γ : Set (ℤ × ℤ)) : Prop :=
  ∀ g : γ → F, ∃! A : BiArray F, B.apply A = 0 ∧ ∀ p : γ, A p.1 = g p

lemma isInitialLayout_def (B : Overlay F) (γ : Set (ℤ × ℤ)) :
    IsInitialLayout B γ ↔
      ∀ g : γ → F, ∃! A : BiArray F, B.apply A = 0 ∧ ∀ p : γ, A p.1 = g p := Iff.rfl

/-- For the zero overlay `0`, a layout `γ` determines a unique annihilated array iff `γ` is all of
`ℤ × ℤ`. -/
lemma isInitialLayout_zero_iff (γ : Set (ℤ × ℤ)) :
    IsInitialLayout (0 : Overlay F) γ ↔ γ = Set.univ := by
  have hzero_apply : ∀ A : BiArray F, (0 : Overlay F).apply A = 0 := fun A ↦ by
    ext ⟨r, c⟩; simp [Overlay.apply_def]
  constructor
  · intro h
    ext p₀
    simp only [Set.mem_univ, iff_true]
    by_contra hp₀
    classical
    let A₂ : BiArray F := fun q ↦ if q = p₀ then 1 else 0
    have heq : A₂ = 0 := (h 0).unique
      ⟨hzero_apply A₂, fun p ↦ ite_eq_right fun (hqp : p.1 = p₀) ↦ hp₀ (hqp ▸ p.2)⟩
      ⟨hzero_apply 0, fun _ ↦ rfl⟩
    have h10 : (1 : F) = 0 := by simpa [A₂] using congrFun heq p₀
    exact one_ne_zero h10
  · rintro rfl g
    refine ⟨fun p ↦ g ⟨p, Set.mem_univ p⟩,
      ⟨hzero_apply _, fun ⟨p, _⟩ ↦ rfl⟩,
      fun A' ⟨_, hA'⟩ ↦ funext fun p ↦ hA' ⟨p, Set.mem_univ p⟩⟩

/-- For any nonzero overlay `B ≠ 0`, no initial conditions layout can be all of `ℤ × ℤ`. -/
lemma ne_univ_of_isInitialLayout_of_ne_zero {B : Overlay F} (hB : B ≠ 0) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) : γ ≠ Set.univ := by
  rintro rfl
  obtain ⟨A, ⟨hA_sol, hA_init⟩, _⟩ := hγ (fun p ↦ deltaOrigin p.1)
  have hA_eq : A = deltaOrigin := funext fun p ↦ hA_init ⟨p, Set.mem_univ p⟩
  rw [hA_eq] at hA_sol
  exact hB (Finsupp.ext fun p ↦ by rw [Finsupp.zero_apply, ← apply_deltaOrigin B p, hA_sol]; rfl)

/-- Restriction of a solution in `B.solutionSpace` to a layout `γ` as a linear map. -/
noncomputable def Overlay.restrictToLayout (B : Overlay F) (γ : Set (ℤ × ℤ)) :
    B.solutionSpace →ₗ[F] (γ → F) :=
  { toFun := fun A p ↦ A.1 p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma Overlay.restrictToLayout_apply (B : Overlay F) (γ : Set (ℤ × ℤ))
    (A : B.solutionSpace) (p : γ) : B.restrictToLayout γ A p = A.1 p.1 := by rfl

/-- `IsInitialLayout B γ` holds iff restricting `B.solutionSpace` to `γ` is bijective. -/
lemma isInitialLayout_iff_bijective (B : Overlay F) (γ : Set (ℤ × ℤ)) :
    IsInitialLayout B γ ↔ Function.Bijective (B.restrictToLayout γ) := by
  constructor
  · intro h
    refine ⟨fun A₁ A₂ heq ↦ ?_, fun g ↦ ?_⟩
    · have h1 : B.apply A₁.1 = 0 ∧ ∀ p : γ, A₁.1 p.1 = B.restrictToLayout γ A₁ p :=
        ⟨(Overlay.mem_solutionSpace_iff B A₁.1).mp A₁.2, fun _ ↦ by simp⟩
      have h2 : B.apply A₂.1 = 0 ∧ ∀ p : γ, A₂.1 p.1 = B.restrictToLayout γ A₁ p :=
        ⟨(Overlay.mem_solutionSpace_iff B A₂.1).mp A₂.2, fun p ↦ by
          rw [← Overlay.restrictToLayout_apply, heq]⟩
      exact Subtype.ext ((h (B.restrictToLayout γ A₁)).unique h1 h2)
    · obtain ⟨A, ⟨hA, hAg⟩, _⟩ := h g
      exact ⟨⟨A, (Overlay.mem_solutionSpace_iff B A).mpr hA⟩,
        funext fun p ↦ by rw [Overlay.restrictToLayout_apply]; exact hAg p⟩
  · intro ⟨hinj, hsurj⟩ g
    obtain ⟨A, hAg⟩ := hsurj g
    refine ⟨A.1, ⟨(Overlay.mem_solutionSpace_iff B A.1).mp A.2,
      fun p ↦ by rw [← Overlay.restrictToLayout_apply, hAg]⟩, fun A' ⟨hA', hA'g⟩ ↦ ?_⟩
    have hsub : (⟨A', (Overlay.mem_solutionSpace_iff B A').mpr hA'⟩ : B.solutionSpace) = A :=
      hinj (funext fun p ↦ by rw [Overlay.restrictToLayout_apply]; dsimp only; rw [hA'g p, ← hAg])
    exact congrArg Subtype.val hsub

/-- For an initial layout `γ`, the unique linear equivalence between `γ → F` and
`B.solutionSpace`. -/
noncomputable def Overlay.layoutEquiv (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) : (γ → F) ≃ₗ[F] B.solutionSpace :=
  (LinearEquiv.ofBijective (B.restrictToLayout γ)
    ((isInitialLayout_iff_bijective B γ).mp hγ)).symm

@[simp] lemma Overlay.layoutEquiv_apply_mem (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (g : γ → F) (p : γ) :
    (B.layoutEquiv hγ g).1 p.1 = g p := by
  have h := (LinearEquiv.ofBijective (B.restrictToLayout γ)
    ((isInitialLayout_iff_bijective B γ).mp hγ)).apply_symm_apply g
  rw [← Overlay.restrictToLayout_apply]; exact congrFun h p

/-- The unique array annihilated by `B` extending initial conditions `g : γ → F` on an initial
layout `γ`. -/
noncomputable def Overlay.extendLayout (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (g : γ → F) : BiArray F := (B.layoutEquiv hγ g).1

lemma Overlay.apply_extendLayout (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (g : γ → F) : B.apply (B.extendLayout hγ g) = 0 :=
  (Overlay.mem_solutionSpace_iff B _).mp (B.layoutEquiv hγ g).2

@[simp] lemma Overlay.extendLayout_on_layout (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) (g : γ → F) (p : γ) : B.extendLayout hγ g p.1 = g p :=
  B.layoutEquiv_apply_mem hγ g p

/-- Uniqueness characterization of `Overlay.extendLayout`. -/
lemma Overlay.eq_extendLayout_of_eq_on (B : Overlay F) {γ : Set (ℤ × ℤ)}
    (hγ : IsInitialLayout B γ) {A : BiArray F} (hA : B.apply A = 0)
    (g : γ → F) (hAg : ∀ p : γ, A p.1 = g p) : A = B.extendLayout hγ g :=
  (hγ g).unique ⟨hA, hAg⟩ ⟨B.apply_extendLayout hγ g, B.extendLayout_on_layout hγ g⟩

/-- For an initial conditions layout `γ` and a point `p ∈ γ`, the basis array `E(p)`
annihilated by `B` whose restriction to `γ` is the Kronecker delta at `p`. -/
noncomputable def basisArray (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (p : ℤ × ℤ) : BiArray F := B.extendLayout hγ (fun q ↦ if q.1 = p then 1 else 0)

lemma basisArray_def (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ) (p : ℤ × ℤ) :
    basisArray B hγ p = B.extendLayout hγ (fun q ↦ if q.1 = p then 1 else 0) := by rfl

lemma apply_basisArray (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ) (p : ℤ × ℤ) :
    B.apply (basisArray B hγ p) = 0 := B.apply_extendLayout hγ _

lemma basisArray_apply_mem (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (p : ℤ × ℤ) {q : ℤ × ℤ} (hq : q ∈ γ) : basisArray B hγ p q = if q = p then 1 else 0 := by
  rw [basisArray_def]; exact B.extendLayout_on_layout hγ (fun x ↦ if x.1 = p then 1 else 0) ⟨q, hq⟩

@[simp] lemma basisArray_self (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    {p : ℤ × ℤ} (hp : p ∈ γ) : basisArray B hγ p p = 1 := by
  simpa using basisArray_apply_mem B hγ p hp

lemma basisArray_of_ne (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (p : ℤ × ℤ) {q : ℤ × ℤ} (hq : q ∈ γ) (hne : q ≠ p) : basisArray B hγ p q = 0 := by
  simpa [hne] using basisArray_apply_mem B hγ p hq

/-- Uniqueness characterization of `basisArray`: any array annihilated by `B` matching the
Kronecker delta on `γ` equals `basisArray B hγ p`. -/
lemma eq_basisArray (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (p : ℤ × ℤ) {A : BiArray F} (hA : B.apply A = 0)
    (hinit : ∀ q ∈ γ, A q = if q = p then (1 : F) else 0) : A = basisArray B hγ p := by
  rw [basisArray_def]; exact B.eq_extendLayout_of_eq_on hγ hA _ fun q ↦ hinit q.1 q.2

/-- Pointwise linear combination `q ↦ ∑ᶠ p : γ, d p * basisArray B hγ p.1 q` of basis arrays
weighted by initial values `d : γ → F` on an initial conditions layout `γ`. -/
noncomputable def basisSumArray (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (d : γ → F) : BiArray F := fun q ↦ ∑ᶠ p : γ, d p * basisArray B hγ p.1 q

lemma basisSumArray_def (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ) (d : γ → F) :
    basisSumArray B hγ d = fun q ↦ ∑ᶠ p : γ, d p * basisArray B hγ p.1 q := by rfl

@[simp] lemma basisSumArray_apply (B : Overlay F) {γ : Set (ℤ × ℤ)} (hγ : IsInitialLayout B γ)
    (d : γ → F) (r c : ℤ) :
    basisSumArray B hγ d (r, c) = ∑ᶠ p : γ, d p * basisArray B hγ p.1 (r, c) := by rfl

/-- Structural bounding-box and row-span conditions on an overlay `B`:
- `B` is supported in the rectangle `[0, m] × [0, n]`;
- column `0` and column `n` each contain at least one nonzero entry;
- top row `i = m` has nonzero span `[s, s + u]` (`s + u ≤ n`);
- bottom row `i = 0` has nonzero span `[t, t + l]` (`t + l ≤ n`). -/
structure IsOverlayBounds (B : Overlay F) (m n u l s t : ℕ) : Prop where
  /-- Every nonzero entry lies in `[0, m] × [0, n]`. -/
  support_subset : ∀ p ∈ B.support, 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n
  /-- Column `0` contains a nonzero entry. -/
  exists_col_zero : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), 0) ≠ 0
  /-- Column `n` contains a nonzero entry. -/
  exists_col_left : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), (n : ℤ)) ≠ 0
  /-- The top-row nonzero span fits inside `[0, n]`. -/
  top_span_le : s + u ≤ n
  /-- Rightmost entry in top row `m` is nonzero. -/
  top_right_ne_zero : B ((m : ℤ), (s : ℤ)) ≠ 0
  /-- Leftmost entry in top row `m` is nonzero. -/
  top_left_ne_zero : B ((m : ℤ), ((s + u : ℕ) : ℤ)) ≠ 0
  /-- Every entry in top row `m` outside `[s, s + u]` vanishes. -/
  top_eq_zero_outside : ∀ j : ℤ, j < (s : ℤ) ∨ ((s + u : ℕ) : ℤ) < j → B ((m : ℤ), j) = 0
  /-- The bottom-row nonzero span fits inside `[0, n]`. -/
  bot_span_le : t + l ≤ n
  /-- Rightmost entry in bottom row `0` is nonzero. -/
  bot_right_ne_zero : B (0, (t : ℤ)) ≠ 0
  /-- Leftmost entry in bottom row `0` is nonzero. -/
  bot_left_ne_zero : B (0, ((t + l : ℕ) : ℤ)) ≠ 0
  /-- Every entry in bottom row `0` outside `[t, t + l]` vanishes. -/
  bot_eq_zero_outside : ∀ j : ℤ, j < (t : ℤ) ∨ ((t + l : ℕ) : ℤ) < j → B (0, j) = 0

/-- An `(m + 1) × (n + 1)` rectangular overlay supported in `[0, m] × [0, n]` whose four corner
entries `(0, 0)`, `(0, n)`, `(m, 0)`, and `(m, n)` are all nonzero. -/
structure IsRectOverlay (B : Overlay F) (m n : ℕ) : Prop where
  /-- Every nonzero entry lies in `[0, m] × [0, n]`. -/
  support_subset : ∀ p ∈ B.support, 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n
  /-- Bottom-right corner entry `B (0, 0)` is nonzero. -/
  bot_right_ne_zero : B (0, 0) ≠ 0
  /-- Bottom-left corner entry `B (0, n)` is nonzero. -/
  bot_left_ne_zero : B (0, (n : ℤ)) ≠ 0
  /-- Top-right corner entry `B (m, 0)` is nonzero. -/
  top_right_ne_zero : B ((m : ℤ), 0) ≠ 0
  /-- Top-left corner entry `B (m, n)` is nonzero. -/
  top_left_ne_zero : B ((m : ℤ), (n : ℤ)) ≠ 0

/-- Every rectangular overlay with four nonzero corners satisfies `IsOverlayBounds` with full
top and bottom row spans `u = l = n` and offsets `s = t = 0`. -/
lemma IsRectOverlay.isOverlayBounds {B : Overlay F} {m n : ℕ}
    (hB : IsRectOverlay B m n) : IsOverlayBounds B m n n n 0 0 where
  support_subset := hB.support_subset
  exists_col_zero := ⟨0, Nat.zero_le m, hB.bot_right_ne_zero⟩
  exists_col_left := ⟨0, Nat.zero_le m, hB.bot_left_ne_zero⟩
  top_span_le := by omega
  top_right_ne_zero := by simpa using hB.top_right_ne_zero
  top_left_ne_zero := by simpa using hB.top_left_ne_zero
  top_eq_zero_outside j hj := by
    by_contra hne
    have ⟨_, _, h1, h2⟩ := hB.support_subset ((m : ℤ), j) (Finsupp.mem_support_iff.mpr hne)
    simp only [Nat.cast_zero, zero_add] at hj; omega
  bot_span_le := by omega
  bot_right_ne_zero := by simpa using hB.bot_right_ne_zero
  bot_left_ne_zero := by simpa using hB.bot_left_ne_zero
  bot_eq_zero_outside j hj := by
    by_contra hne
    have ⟨_, _, h1, h2⟩ := hB.support_subset (0, j) (Finsupp.mem_support_iff.mpr hne)
    simp only [Nat.cast_zero, zero_add] at hj; omega

/-- An `(m + 1) × (n + 1)` overlay is a rectangular overlay with four nonzero corners iff its
bounding box satisfies `IsOverlayBounds` with full top and bottom row spans `u = l = n` and
offsets `s = t = 0`. -/
lemma isRectOverlay_iff_isOverlayBounds {B : Overlay F} {m n : ℕ} :
    IsRectOverlay B m n ↔ IsOverlayBounds B m n n n 0 0 :=
  ⟨IsRectOverlay.isOverlayBounds, fun h ↦
    ⟨h.support_subset, by simpa using h.bot_right_ne_zero, by simpa using h.bot_left_ne_zero,
      by simpa using h.top_right_ne_zero, by simpa using h.top_left_ne_zero⟩⟩

/-- Intrinsic `(u, l)` span-width characterization: if `B` is supported in `[0, m] × [0, n]` with
nonzero entries in columns `0` and `n`, row `m` has nonzero column support with minimum `s` and
maximum `s_max` of span `s_max - s = u`, and row `0` has nonzero column support with minimum `t`
and maximum `t_max` of span `t_max - t = l`, then `IsOverlayBounds B m n u l s t` holds. -/
lemma exists_isOverlayBounds_of_support_bounds {B : Overlay F} {m n u l : ℕ}
    (hsupp : ∀ p ∈ B.support, 0 ≤ p.1 ∧ p.1 ≤ m ∧ 0 ≤ p.2 ∧ p.2 ≤ n)
    (hcol0 : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), 0) ≠ 0)
    (hcoln : ∃ i : ℕ, i ≤ m ∧ B ((i : ℤ), (n : ℤ)) ≠ 0)
    (htop : ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ n ∧ j₂ - j₁ = u ∧
      B ((m : ℤ), (j₁ : ℤ)) ≠ 0 ∧ B ((m : ℤ), (j₂ : ℤ)) ≠ 0 ∧
      ∀ j : ℤ, B ((m : ℤ), j) ≠ 0 → (j₁ : ℤ) ≤ j ∧ j ≤ (j₂ : ℤ))
    (hbot : ∃ j₁ j₂ : ℕ, j₁ ≤ j₂ ∧ j₂ ≤ n ∧ j₂ - j₁ = l ∧
      B (0, (j₁ : ℤ)) ≠ 0 ∧ B (0, (j₂ : ℤ)) ≠ 0 ∧
      ∀ j : ℤ, B (0, j) ≠ 0 → (j₁ : ℤ) ≤ j ∧ j ≤ (j₂ : ℤ)) :
    ∃ s t : ℕ, IsOverlayBounds B m n u l s t := by
  obtain ⟨s, s₂, hs12, hs2n, hsu, hms, hms2, htop_in⟩ := htop
  obtain ⟨t, t₂, ht12, ht2n, htl, h0t, h0t2, hbot_in⟩ := hbot
  have hs_eq : s + u = s₂ := by omega
  have ht_eq : t + l = t₂ := by omega
  refine ⟨s, t, {
    support_subset := hsupp
    exists_col_zero := hcol0
    exists_col_left := hcoln
    top_span_le := by omega
    top_right_ne_zero := hms
    top_left_ne_zero := by rwa [hs_eq]
    top_eq_zero_outside := fun j hj ↦ by
      by_contra hne
      have ⟨h1, h2⟩ := htop_in j hne
      rw [hs_eq] at hj
      omega
    bot_span_le := by omega
    bot_right_ne_zero := h0t
    bot_left_ne_zero := by rwa [ht_eq]
    bot_eq_zero_outside := fun j hj ↦ by
      by_contra hne
      have ⟨h1, h2⟩ := hbot_in j hne
      rw [ht_eq] at hj
      omega
  }⟩

private lemma ofTemplate_apply_int (T : Template F) (i j : ℤ) :
    Overlay.ofTemplate T (i, j) =
      if 0 ≤ i ∧ 0 ≤ j then T.coeff (Finsupp.equivFunOnFinite.symm ![j.toNat, i.toNat])
      else 0 := by
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  · rw [ite_eq_left h]; lift i to ℕ using h.1; lift j to ℕ using h.2; simp
  · rw [ite_eq_right h, Overlay.ofTemplate_apply_eq_zero_of_neg _ (by omega)]

private lemma ofTemplate_add (T₁ T₂ : Template F) :
    Overlay.ofTemplate (T₁ + T₂) = Overlay.ofTemplate T₁ + Overlay.ofTemplate T₂ := by
  ext ⟨r, c⟩; simp only [Finsupp.add_apply, ofTemplate_apply_int]
  split_ifs <;> simp [AddMonoidAlgebra.coeff_add]

private lemma ofTemplate_sub (T₁ T₂ : Template F) :
    Overlay.ofTemplate (T₁ - T₂) = Overlay.ofTemplate T₁ - Overlay.ofTemplate T₂ := by
  ext ⟨r, c⟩; simp only [Finsupp.sub_apply, ofTemplate_apply_int]; split_ifs <;> simp

private lemma ofTemplate_C_mul (a : F) (T : Template F) :
    Overlay.ofTemplate (MvPolynomial.C a * T) = a • Overlay.ofTemplate T := by
  ext ⟨r, c⟩; simp only [Finsupp.smul_apply, smul_eq_mul, ofTemplate_apply_int]
  split_ifs <;> simp [MvPolynomial.coeff_C_mul]

private lemma ofTemplate_monomial_entry (a : F) (r₀ c₀ : ℕ) (i j : ℤ) :
    Overlay.ofTemplate
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![c₀, r₀]) a) (i, j) =
      if i = (r₀ : ℤ) ∧ j = (c₀ : ℤ) then a else 0 := by
  rw [ofTemplate_apply_int]
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  · rw [ite_eq_left h, MvPolynomial.coeff_monomial]
    refine if_congr ⟨fun heq ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩ rfl rfl
    · have h' := Finsupp.equivFunOnFinite.symm.injective heq
      have h0 : c₀ = j.toNat := congrFun h' 0
      have h1 : r₀ = i.toNat := congrFun h' 1
      omega
    · ext k; fin_cases k <;> simp <;> omega
  · rw [ite_eq_right h]; split_ifs <;> first | rfl | omega

private lemma ofTemplate_C_entry (a : F) (i j : ℤ) :
    Overlay.ofTemplate (MvPolynomial.C a) (i, j) = if i = 0 ∧ j = 0 then a else 0 := by
  have hC : (MvPolynomial.C a : Template F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 0]) a := by
    rw [MvPolynomial.C_apply]
    exact congrArg (fun d ↦ MvPolynomial.monomial d a) (by ext k; fin_cases k <;> simp)
  simpa [hC] using ofTemplate_monomial_entry a 0 0 i j

private lemma ofTemplate_X_entry (i j : ℤ) :
    Overlay.ofTemplate (templateX (F := F)) (i, j) = if i = 0 ∧ j = 1 then 1 else 0 := by
  have hX : (templateX : Template F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0]) 1 :=
    congrArg (fun d ↦ MvPolynomial.monomial d (1 : F)) (by ext k; fin_cases k <;> simp)
  simpa [hX] using ofTemplate_monomial_entry (1 : F) 0 1 i j

private lemma ofTemplate_Y_entry (i j : ℤ) :
    Overlay.ofTemplate (templateY (F := F)) (i, j) = if i = 1 ∧ j = 0 then 1 else 0 := by
  have hY : (templateY : Template F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 1]) 1 :=
    congrArg (fun d ↦ MvPolynomial.monomial d (1 : F)) (by ext k; fin_cases k <;> simp)
  simpa [hY] using ofTemplate_monomial_entry (1 : F) 1 0 i j

private lemma ofTemplate_XY_entry (i j : ℤ) :
    Overlay.ofTemplate (templateX * templateY : Template F) (i, j) =
      if i = 1 ∧ j = 1 then 1 else 0 := by
  have hXY : (templateX * templateY : Template F) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 1]) 1 := by
    rw [templateX, templateY, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : F)) (by ext k; fin_cases k <;> simp)
  simpa [hXY] using ofTemplate_monomial_entry (1 : F) 1 1 i j

/-- The three-term triangular template `T = b₀₀ + b₁₀ Y + b₁₁ X Y`. -/
noncomputable def triangularTemplate (b₀₀ b₁₀ b₁₁ : F) : Template F :=
  MvPolynomial.C b₀₀ + MvPolynomial.C b₁₀ * templateY +
    MvPolynomial.C b₁₁ * (templateX * templateY)

lemma triangularTemplate_def (b₀₀ b₁₀ b₁₁ : F) :
    triangularTemplate b₀₀ b₁₀ b₁₁ =
      MvPolynomial.C b₀₀ + MvPolynomial.C b₁₀ * templateY +
        MvPolynomial.C b₁₁ * (templateX * templateY) := by rfl

/-- The three-cell overlay associated to `triangularTemplate b₀₀ b₁₀ b₁₁`. -/
noncomputable def triangularOverlay (b₀₀ b₁₀ b₁₁ : F) : Overlay F :=
  Overlay.ofTemplate (triangularTemplate b₀₀ b₁₀ b₁₁)

lemma triangularOverlay_def (b₀₀ b₁₀ b₁₁ : F) :
    triangularOverlay b₀₀ b₁₀ b₁₁ = Overlay.ofTemplate (triangularTemplate b₀₀ b₁₀ b₁₁) := by rfl

@[simp]
lemma evalOp_triangularTemplate_apply (b₀₀ b₁₀ b₁₁ : F) (A : BiArray F) (r c : ℤ) :
    Template.evalOp (triangularTemplate b₀₀ b₁₀ b₁₁) A (r, c) =
      b₀₀ * A (r, c) + b₁₀ * A (r - 1, c) + b₁₁ * A (r - 1, c - 1) := by
  simp only [triangularTemplate_def, map_add, map_mul, MvPolynomial.algHom_C,
    Template.evalOp_X, Template.evalOp_Y, LinearMap.add_apply, mul_apply_eq_comp,
    Module.algebraMap_end_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    shiftX_apply, shiftY_apply]

@[simp]
lemma triangularOverlay_apply_array (b₀₀ b₁₀ b₁₁ : F) (A : BiArray F) (r c : ℤ) :
    (triangularOverlay b₀₀ b₁₀ b₁₁).apply A (r, c) =
      b₀₀ * A (r, c) + b₁₀ * A (r - 1, c) + b₁₁ * A (r - 1, c - 1) := by
  rw [triangularOverlay_def, Overlay.apply_ofTemplate, evalOp_triangularTemplate_apply]

/-- Entry-wise formula for `triangularOverlay b₀₀ b₁₀ b₁₁`. -/
lemma triangularOverlay_entry (b₀₀ b₁₀ b₁₁ : F) (i j : ℤ) :
    triangularOverlay b₀₀ b₁₀ b₁₁ (i, j) =
      if i = 0 ∧ j = 0 then b₀₀
      else if i = 1 ∧ j = 0 then b₁₀
      else if i = 1 ∧ j = 1 then b₁₁
      else 0 := by
  rw [triangularOverlay_def, triangularTemplate_def, ofTemplate_add, ofTemplate_add,
    ofTemplate_C_mul, ofTemplate_C_mul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    ofTemplate_C_entry, ofTemplate_Y_entry, ofTemplate_XY_entry]
  split_ifs <;> try omega
  all_goals ring

end VectorSpace

section WorkedExamples

/-- The Pascal-triangle template `T = 1 - Y (1 + X)`. -/
noncomputable def pascalTemplate (F : Type*) [Field F] : Template F :=
  1 - templateY * (1 + templateX)

/-- `pascalTemplate F` is the special case `b₀₀ = 1`, `b₁₀ = -1`, `b₁₁ = -1` of
`triangularTemplate`. -/
lemma pascalTemplate_eq_triangularTemplate (F : Type*) [Field F] :
    pascalTemplate F = triangularTemplate (1 : F) (-1) (-1) := by
  rw [pascalTemplate, triangularTemplate_def]; simp only [map_one, map_neg]; ring

/-- Explicit entry formula for the overlay of `pascalTemplate F`. -/
lemma ofTemplate_pascalTemplate_entry (F : Type*) [Field F] (i j : ℤ) :
    Overlay.ofTemplate (pascalTemplate F) (i, j) =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then -1
      else if i = 1 ∧ j = 1 then -1
      else 0 := by
  rw [pascalTemplate_eq_triangularTemplate, ← triangularOverlay_def]
  exact triangularOverlay_entry (1 : F) (-1) (-1) i j

/-- The overlay of `pascalTemplate F` satisfies `IsOverlayBounds` with `m = 1`, `n = 1`, `u = 1`,
`l = 0`, `s = 0`, `t = 0`. -/
lemma pascalOverlay_isOverlayBounds (F : Type*) [Field F] :
    IsOverlayBounds (Overlay.ofTemplate (pascalTemplate F)) 1 1 1 0 0 0 where
  support_subset p hp := by
    rcases p with ⟨r, c⟩
    have hne := Finsupp.mem_support_iff.mp hp
    rw [ofTemplate_pascalTemplate_entry] at hne
    split_ifs at hne
    all_goals try omega
    exact absurd rfl hne
  exists_col_zero := ⟨0, by omega, by rw [Nat.cast_zero, ofTemplate_pascalTemplate_entry]; simp⟩
  exists_col_left := ⟨1, by omega, by simp [ofTemplate_pascalTemplate_entry]⟩
  top_span_le := by omega
  top_right_ne_zero := by simp [ofTemplate_pascalTemplate_entry]
  top_left_ne_zero := by simp [ofTemplate_pascalTemplate_entry]
  top_eq_zero_outside j hj := by
    rw [Nat.cast_one, ofTemplate_pascalTemplate_entry]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hj
    split_ifs <;> first | rfl | omega
  bot_span_le := by omega
  bot_right_ne_zero := by simp [ofTemplate_pascalTemplate_entry]
  bot_left_ne_zero := by simp [ofTemplate_pascalTemplate_entry]
  bot_eq_zero_outside j hj := by
    rw [ofTemplate_pascalTemplate_entry]
    simp only [Nat.cast_zero, zero_add] at hj
    split_ifs <;> first | rfl | omega

/-- An array `A` is a template array for `T = I - Y(I + X)` iff it satisfies Pascal's recurrence
`A_{r,c} = A_{r-1,c} + A_{r-1,c-1}` for all `(r, c) ∈ ℤ²`. -/
theorem isTemplateArray_pascalTemplate_iff (F : Type*) [Field F] (A : BiArray F) :
    IsTemplateArray (pascalTemplate F) A ↔
      ∀ r c : ℤ, A (r, c) = A (r - 1, c) + A (r - 1, c - 1) := by
  rw [isTemplateArray_iff, pascalTemplate_eq_triangularTemplate, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, evalOp_triangularTemplate_apply, one_mul, neg_one_mul]
  refine forall₂_congr fun r c ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- The bivariate template `T = X Y + 3 Y + 2 X - 1` over `ℚ`. -/
noncomputable def workedTemplate : Template ℚ :=
  templateX * templateY + 3 * templateY + 2 * templateX - 1

private lemma workedTemplate_eq_C :
    workedTemplate =
      templateX * templateY + MvPolynomial.C (3 : ℚ) * templateY +
        MvPolynomial.C (2 : ℚ) * templateX - MvPolynomial.C (1 : ℚ) := by
  rw [workedTemplate, map_ofNat MvPolynomial.C 3, map_ofNat MvPolynomial.C 2, map_one]

/-- Explicit entry formula for the overlay of `workedTemplate`. -/
lemma ofTemplate_workedTemplate_entry (i j : ℤ) :
    Overlay.ofTemplate workedTemplate (i, j) =
      if i = 1 ∧ j = 1 then (1 : ℚ)
      else if i = 1 ∧ j = 0 then 3
      else if i = 0 ∧ j = 1 then 2
      else if i = 0 ∧ j = 0 then -1
      else 0 := by
  rw [workedTemplate_eq_C, ofTemplate_sub, ofTemplate_add, ofTemplate_add,
    ofTemplate_C_mul, ofTemplate_C_mul]
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    ofTemplate_XY_entry, ofTemplate_Y_entry, ofTemplate_X_entry, ofTemplate_C_entry]
  split_ifs <;> try omega
  all_goals norm_num

/-- The overlay of `workedTemplate` is a `2 × 2` rectangular overlay (`m = 1`, `n = 1`) with four
nonzero corners. -/
lemma workedOverlay_isRectOverlay : IsRectOverlay (Overlay.ofTemplate workedTemplate) 1 1 where
  support_subset p hp := by
    rcases p with ⟨r, c⟩
    have hne := Finsupp.mem_support_iff.mp hp
    rw [ofTemplate_workedTemplate_entry] at hne
    split_ifs at hne
    all_goals try omega
    exact absurd rfl hne
  bot_right_ne_zero := by rw [ofTemplate_workedTemplate_entry]; norm_num
  bot_left_ne_zero := by simp [ofTemplate_workedTemplate_entry]
  top_right_ne_zero := by simp [ofTemplate_workedTemplate_entry]
  top_left_ne_zero := by simp [ofTemplate_workedTemplate_entry]

/-- Entry-wise recurrence for `workedTemplate`:
`A_{r-1,c-1} + 3 A_{r-1,c} + 2 A_{r,c-1} - A_{r,c} = 0`. -/
theorem isTemplateArray_workedTemplate_iff (A : BiArray ℚ) :
    IsTemplateArray workedTemplate A ↔
      ∀ r c : ℤ, A (r - 1, c - 1) + 3 * A (r - 1, c) + 2 * A (r, c - 1) - A (r, c) = 0 := by
  have heval : ∀ r c : ℤ,
      Template.evalOp workedTemplate A (r, c) =
        A (r - 1, c - 1) + 3 * A (r - 1, c) + 2 * A (r, c - 1) - A (r, c) := by
    intro r c
    rw [workedTemplate_eq_C]
    simp only [map_sub, map_add, map_mul, MvPolynomial.algHom_C, Template.evalOp_X,
      Template.evalOp_Y, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      one_mul, shiftX_apply, shiftY_apply]
  rw [isTemplateArray_iff, funext_iff]
  simp only [Prod.forall, Pi.zero_apply, heval]

/-- Concrete verification of the populated entries in the worked example
(`A_{0,0} = 1`, `A_{0,c} = 0` for `c ≠ 0`, `A_{r,0} = 0` for `r ≠ 0`,
annihilated by `T = XY + 3Y + 2X - I`). -/
theorem worked_example_entries (A : BiArray ℚ)
    (hA : IsTemplateArray workedTemplate A) (h00 : A (0, 0) = 1)
    (hrow0 : ∀ c : ℤ, c ≠ 0 → A (0, c) = 0) (hcol0 : ∀ r : ℤ, r ≠ 0 → A (r, 0) = 0) :
    A (1, 1) = 1 ∧ A (1, 2) = 2 ∧ A (1, 3) = 4 ∧
      A (2, 1) = 3 ∧ A (2, 2) = 13 ∧ A (2, 3) = 40 ∧
      A (3, 1) = 9 ∧ A (3, 2) = 60 ∧ A (3, 3) = 253 ∧
      A (-1, -1) = 1 ∧ A (-1, 1) = -(2 / 3 : ℚ) ∧
      A (-1, 2) = 2 / 9 ∧ A (-1, 3) = -(2 / 27 : ℚ) ∧
      A (1, -1) = -(3 / 2 : ℚ) ∧ A (2, -1) = 3 / 4 ∧ A (3, -1) = -(3 / 8 : ℚ) := by
  have hrec := (isTemplateArray_workedTemplate_iff A).mp hA
  have h11 : A (1, 1) = 1 := by
    have hr := hrec 1 1; norm_num at hr; linarith [hrow0 1 (by decide), hcol0 1 (by decide)]
  have h12 : A (1, 2) = 2 := by
    have hr := hrec 1 2; norm_num at hr; linarith [hrow0 1 (by decide), hrow0 2 (by decide)]
  have h13 : A (1, 3) = 4 := by
    have hr := hrec 1 3; norm_num at hr; linarith [hrow0 2 (by decide), hrow0 3 (by decide)]
  have h21 : A (2, 1) = 3 := by
    have hr := hrec 2 1; norm_num at hr; linarith [hcol0 1 (by decide), hcol0 2 (by decide)]
  have h22 : A (2, 2) = 13 := by have hr := hrec 2 2; norm_num at hr; linarith
  have h23 : A (2, 3) = 40 := by have hr := hrec 2 3; norm_num at hr; linarith
  have h31 : A (3, 1) = 9 := by
    have hr := hrec 3 1; norm_num at hr; linarith [hcol0 2 (by decide), hcol0 3 (by decide)]
  have h32 : A (3, 2) = 60 := by have hr := hrec 3 2; norm_num at hr; linarith
  have h33 : A (3, 3) = 253 := by have hr := hrec 3 3; norm_num at hr; linarith
  have hm1m1 : A (-1, -1) = 1 := by
    have hr := hrec 0 0; norm_num at hr; linarith [hrow0 (-1) (by decide), hcol0 (-1) (by decide)]
  have hm11 : A (-1, 1) = -(2 / 3 : ℚ) := by
    have hr := hrec 0 1; norm_num at hr; linarith [hcol0 (-1) (by decide), hrow0 1 (by decide)]
  have hm12 : A (-1, 2) = 2 / 9 := by
    have hr := hrec 0 2; norm_num at hr; linarith [hrow0 1 (by decide), hrow0 2 (by decide)]
  have hm13 : A (-1, 3) = -(2 / 27 : ℚ) := by
    have hr := hrec 0 3; norm_num at hr; linarith [hrow0 2 (by decide), hrow0 3 (by decide)]
  have h1m1 : A (1, -1) = -(3 / 2 : ℚ) := by
    have hr := hrec 1 0; norm_num at hr; linarith [hrow0 (-1) (by decide), hcol0 1 (by decide)]
  have h2m1 : A (2, -1) = 3 / 4 := by
    have hr := hrec 2 0; norm_num at hr; linarith [hcol0 1 (by decide), hcol0 2 (by decide)]
  have h3m1 : A (3, -1) = -(3 / 8 : ℚ) := by
    have hr := hrec 3 0; norm_num at hr; linarith [hcol0 2 (by decide), hcol0 3 (by decide)]
  exact ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33,
    hm1m1, hm11, hm12, hm13, h1m1, h2m1, h3m1⟩

end WorkedExamples

end Papers.arxiv_2011_10693

end
