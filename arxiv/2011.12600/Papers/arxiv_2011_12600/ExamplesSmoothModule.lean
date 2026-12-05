module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Alvarez-Picallo, Jean-Simon Pacaud
   Lemay, "Cartesian Difference Categories", arXiv:2011.12600, https://arxiv.org/abs/2011.12600,
   DOI: https://doi.org/10.46298/lmcs-17(3:23)2021. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Euclidean
public import PaperLib.Algebra.Category.SemimoduleCat
public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps
public import Papers.arxiv_2011_12600.DifferentialAndChangeAction

/-!
# Examples of Cartesian Difference Categories: Smooth Functions and Module Morphisms

This module formalizes Sections 5.1 and 5.3 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), under standard Lean
axioms.

* **Section 5.1 (Smooth functions, `SMOOTH`)**: We equip the smooth Euclidean category
  `CategoryTheory.EuclideanCat` with its Cartesian difference category structure induced by its
  Cartesian differential category structure (zero infinitesimal extension `ε = 0` and Fréchet
  directional derivative `∂ = D`), establish the coordinate Jacobian and partial-derivative sum
  formulas on `EuclideanCat.space n ⟶ EuclideanCat.space m`, show that the induced action is first
  projection `x ⊕ y = x`, characterize Cartesian-difference-linear maps as classical `ℝ`-linear
  maps (equivalently continuous linear maps and matrices), and show that every smooth map is
  `ε`-linear.
* **Section 5.3 (Module morphisms, `MOD_R`)**: For any commutative semiring `R`, we package
  `SemimoduleCat.{v} R` into `ModCat.{v} R` with chosen finite products (inherited from
  `SemimoduleCat.binaryBicone` and `SemimoduleCat.of R PUnit`), pointwise Cartesian left-additive
  structure, and a Cartesian differential category structure with `D[f](m, n) = f(n)`. For every
  scalar `r : R`, we construct the scalar infinitesimal extension `ε^r(f)(m) = r • f(m)` and a
  Cartesian difference category structure with the same combinator `∂[f](m, n) = f(n)`, prove the
  induced action formula `m ⊕ n = m + r • n`, prove that every morphism is both linear and
  `ε^r`-linear, and show that for `r ≠ 0` (in particular `r = 1` over any nontrivial `R`) this
  infinitesimal extension differs from the zero extension (and for `r ≠ 1`, from the identity
  extension).

## Main declarations

* `Papers.arxiv_2011_12600.instInfinitesimalExtensionEuclideanCat`,
  `Papers.arxiv_2011_12600.instCartesianDifferenceCategoryEuclideanCat`: Cartesian difference
  structure on `EuclideanCat` with `ε = 0` and `∂ = D`.
* `Papers.arxiv_2011_12600.euclidean_eps_eq_zero`,
  `Papers.arxiv_2011_12600.euclidean_diff_eq_cartDeriv`,
  `Papers.arxiv_2011_12600.euclidean_diff_apply`,
  `Papers.arxiv_2011_12600.euclidean_diff_jacobian`,
  `Papers.arxiv_2011_12600.euclidean_diff_jacobian_apply`,
  `Papers.arxiv_2011_12600.euclidean_actObj_apply`,
  `Papers.arxiv_2011_12600.euclidean_isCdCLinear_iff_isDiffLinear`,
  `Papers.arxiv_2011_12600.euclidean_isCdCLinear_iff_exists_clm`,
  `Papers.arxiv_2011_12600.euclidean_isCdCLinear_iff_isLinearMap`,
  `Papers.arxiv_2011_12600.euclidean_isCdCLinear_iff_exists_matrix`,
  `Papers.arxiv_2011_12600.euclidean_isEpsLinear`: explicit formulas and linearity
  characterizations for `SMOOTH`.
* `Papers.arxiv_2011_12600.ModCat`, `Papers.arxiv_2011_12600.ModCat.of`,
  `Papers.arxiv_2011_12600.ModCat.instCategory`,
  `Papers.arxiv_2011_12600.ModCat.instCartesianMonoidalCategory`,
  `Papers.arxiv_2011_12600.ModCat.instCartesianLeftAdditiveCategory`,
  `Papers.arxiv_2011_12600.ModCat.instCartesianDifferentialCategory`: the category `MOD_R` of
  `R`-semimodules and `R`-linear maps with chosen products, pointwise addition, and differential
  combinator `D[f](m, n) = f(n)`.
* `Papers.arxiv_2011_12600.ModCat.scalarInfinitesimalExtension`,
  `Papers.arxiv_2011_12600.ModCat.scalarCartesianDifferenceCategory`,
  `Papers.arxiv_2011_12600.ModCat.scalarEps_apply`,
  `Papers.arxiv_2011_12600.ModCat.scalarDiff_apply`,
  `Papers.arxiv_2011_12600.ModCat.scalarActObj_apply`,
  `Papers.arxiv_2011_12600.ModCat.isCdCLinear_all`,
  `Papers.arxiv_2011_12600.ModCat.isEpsLinear_all`,
  `Papers.arxiv_2011_12600.ModCat.scalarInfinitesimalExtension_ne_zero`,
  `Papers.arxiv_2011_12600.ModCat.scalarInfinitesimalExtension_one_ne_zero`,
  `Papers.arxiv_2011_12600.ModCat.scalarInfinitesimalExtension_ne_id`: scalar infinitesimal
  extensions `ε^r`, Cartesian difference structures on `ModCat R`, linearity properties, and
  separation from the zero and identity infinitesimal extensions.
-/

public section

universe v u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open PaperLib.CategoryTheory (EuclideanCat)
open scoped Matrix

/-! ### 1. Smooth functions (`SMOOTH` via `CategoryTheory.EuclideanCat`) -/

section SmoothExample

/-- The zero infinitesimal extension `ε = 0` on `EuclideanCat`. -/
@[instance_reducible]
noncomputable instance instInfinitesimalExtensionEuclideanCat :
    InfinitesimalExtension EuclideanCat :=
  zeroInfinitesimalExtension EuclideanCat

/-- The Cartesian difference category structure on `EuclideanCat` induced by its Cartesian
differential category structure (`ε = 0` and `∂ = D`). -/
@[instance_reducible]
noncomputable instance instCartesianDifferenceCategoryEuclideanCat :
    CartesianDifferenceCategory EuclideanCat :=
  CartesianDifferentialCategory.toCartesianDifferenceCategory EuclideanCat

/-- On `EuclideanCat`, the infinitesimal extension vanishes identically. -/
theorem euclidean_eps_eq_zero {E F : EuclideanCat} (f : E ⟶ F) :
    eps f = 0 :=
  zeroInfinitesimalExtension_eps f

/-- On `EuclideanCat`, the Cartesian difference combinator coincides with the Cartesian
differential combinator `cartDeriv`. -/
theorem euclidean_diff_eq_cartDeriv {E F : EuclideanCat} (f : E ⟶ F) :
    diff f = cartDeriv f :=
  CartesianDifferentialCategory.toCartesianDifferenceCategory_diff f

/-- Pointwise evaluation of the Cartesian difference combinator on `EuclideanCat`: it coincides
with the Fréchet directional derivative `fderiv ℝ f x y`. -/
theorem euclidean_diff_apply {E F : EuclideanCat} (f : E ⟶ F) (p : ↥(E ⊗ E)) :
    (diff f) p = fderiv ℝ f (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by
  rw [euclidean_diff_eq_cartDeriv, EuclideanCat.cartDeriv_apply]

/-- Coordinate Jacobian matrix-vector formula for the difference combinator of a smooth map
`f : EuclideanCat.space n ⟶ EuclideanCat.space m`. -/
theorem euclidean_diff_jacobian {n m : ℕ} (f : EuclideanCat.space n ⟶ EuclideanCat.space m)
    (x y : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp ((diff f) (WithLp.toLp 2 (x, y))) =
      EuclideanCat.jacobianMatrix f x *ᵥ y.ofLp := by
  rw [euclidean_diff_eq_cartDeriv]
  exact EuclideanCat.ofLp_cartDeriv_toLp f x y

/-- Coordinatewise partial-derivative sum formula for the difference combinator of a smooth map
`f : EuclideanCat.space n ⟶ EuclideanCat.space m`. -/
theorem euclidean_diff_jacobian_apply {n m : ℕ} (f : EuclideanCat.space n ⟶ EuclideanCat.space m)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((diff f) (WithLp.toLp 2 (x, y))) i =
      ∑ j : Fin n, EuclideanCat.jacobianMatrix f x i j * y j := by
  have h := congrFun (euclidean_diff_jacobian f x y) i
  simpa only [Matrix.mulVec, dotProduct] using h

/-- Explicit directional-partial-derivative sum formula for the `i`-th coordinate of
`(diff f) (x, y)` on `EuclideanCat.space n ⟶ EuclideanCat.space m`. -/
theorem euclidean_diff_partial_apply {n m : ℕ} (f : EuclideanCat.space n ⟶ EuclideanCat.space m)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((diff f) (WithLp.toLp 2 (x, y))) i =
      ∑ j : Fin n,
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (f z) i) x (EuclideanSpace.single j 1) *
          y j := by
  simpa only [EuclideanCat.jacobianMatrix_apply] using euclidean_diff_jacobian_apply f x y i

/-- Since `ε = 0` on `EuclideanCat`, the induced change-action morphism `actObj E` is the first
projection `fst E E`. -/
theorem euclidean_actObj_eq_fst (E : EuclideanCat) :
    actObj E = fst E E := by
  rw [actObj_def, euclidean_eps_eq_zero, add_zero]

/-- Pointwise evaluation of the induced change action on `EuclideanCat`: `x ⊕ y = x`. -/
theorem euclidean_actObj_apply (E : EuclideanCat) (p : ↥(E ⊗ E)) :
    (actObj E) p = (WithLp.ofLp p).1 := by
  rw [euclidean_actObj_eq_fst, EuclideanCat.fst_apply]

/-- On `EuclideanCat`, linearity in the Cartesian difference category sense coincides with
differential-linearity in the Cartesian differential category sense. -/
theorem euclidean_isCdCLinear_iff_isDiffLinear {E F : EuclideanCat} (f : E ⟶ F) :
    IsCdCLinear f ↔ IsDiffLinear f := by
  rw [isCdCLinear_iff, isDiffLinear_iff, euclidean_diff_eq_cartDeriv]

/-- A smooth map `f : E ⟶ F` in `EuclideanCat` is linear in the Cartesian difference category
sense if and only if it is induced by a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
theorem euclidean_isCdCLinear_iff_exists_clm {E F : EuclideanCat} (f : E ⟶ F) :
    IsCdCLinear f ↔ ∃ L : E →L[ℝ] F, f = EuclideanCat.ofCLM L := by
  rw [euclidean_isCdCLinear_iff_isDiffLinear, EuclideanCat.isDiffLinear_iff_exists_clm]

/-- A smooth map `f : E ⟶ F` in `EuclideanCat` is linear in the Cartesian difference category
sense if and only if its underlying function is `ℝ`-linear in the classical sense. -/
theorem euclidean_isCdCLinear_iff_isLinearMap {E F : EuclideanCat} (f : E ⟶ F) :
    IsCdCLinear f ↔ IsLinearMap ℝ (f : E → F) := by
  rw [euclidean_isCdCLinear_iff_exists_clm]
  constructor
  · rintro ⟨L, rfl⟩
    exact L.toLinearMap.isLinear
  · intro hlin
    let L : E →ₗ[ℝ] F := hlin.mk' (f : E → F)
    refine ⟨L.toContinuousLinearMap, ?_⟩
    ext x
    rfl

/-- A smooth map `f : EuclideanCat.space n ⟶ EuclideanCat.space m` is linear in the Cartesian
difference category sense if and only if it is given by an `m × n` real matrix. -/
theorem euclidean_isCdCLinear_iff_exists_matrix {n m : ℕ}
    (f : EuclideanCat.space n ⟶ EuclideanCat.space m) :
    IsCdCLinear f ↔ ∃ M : Matrix (Fin m) (Fin n) ℝ, f = EuclideanCat.ofMatrix M := by
  rw [euclidean_isCdCLinear_iff_isDiffLinear, EuclideanCat.isDiffLinear_iff_exists_matrix]

/-- Every smooth morphism in `EuclideanCat` is `ε`-linear because `ε = 0`. -/
theorem euclidean_isEpsLinear {E F : EuclideanCat} (f : E ⟶ F) :
    IsEpsLinear f :=
  isEpsLinear_of_eps_eq_zero (fun g ↦ euclidean_eps_eq_zero g) f

/-- The smooth squaring map `EuclideanCat.sqMap` on `EuclideanCat.space 1` is not linear in the
Cartesian difference category sense (though it is `ε`-linear). -/
theorem euclidean_not_isCdCLinear_sqMap :
    ¬ IsCdCLinear EuclideanCat.sqMap := by
  rw [euclidean_isCdCLinear_iff_isDiffLinear]
  exact EuclideanCat.not_isDiffLinear_sqMap

end SmoothExample

/-! ### 2. Module morphisms (`MOD_R` via `SemimoduleCat R`) -/

/-- Thin wrapper around `SemimoduleCat.{v} R` for a commutative semiring `R`, carrying the chosen
Cartesian monoidal, left-additive, differential, and scalar Cartesian difference structures of
`MOD_R`. -/
structure ModCat (R : Type u) [CommSemiring R] : Type (max u (v + 1)) where
  /-- The underlying `R`-semimodule in `SemimoduleCat.{v} R`. -/
  obj : SemimoduleCat.{v} R

namespace ModCat

section CategoryAndCartesian

variable {R : Type u} [CommSemiring R]

/-- Extensionality for objects of `ModCat R`. -/
@[ext]
theorem ext {M N : ModCat.{v} R} (h : M.obj = N.obj) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- Package an `R`-semimodule `M : Type v` as an object of `ModCat.{v} R`. -/
abbrev of (M : Type v) [AddCommMonoid M] [Module R M] : ModCat.{v} R :=
  ⟨SemimoduleCat.of R M⟩

/-- Category structure on `ModCat.{v} R` with canonical `SemimoduleCat.{v} R` morphisms
(`R`-linear maps). -/
@[instance_reducible]
instance instCategory : Category.{v} (ModCat.{v} R) where
  Hom M N := M.obj ⟶ N.obj
  id M := 𝟙 M.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- Pointwise extensionality for morphisms in `ModCat.{v} R`. -/
@[ext]
theorem hom_ext {M N : ModCat.{v} R} {f g : M ⟶ N}
    (h : ∀ x : M.obj, f.hom x = g.hom x) : f = g :=
  SemimoduleCat.hom_ext (LinearMap.ext h)

/-- Evaluating the identity morphism in `ModCat.{v} R`. -/
@[simp]
theorem id_apply (M : ModCat.{v} R) (x : M.obj) :
    (𝟙 M : M ⟶ M).hom x = x :=
  rfl

/-- Evaluating a composite morphism in `ModCat.{v} R`. -/
@[simp]
theorem comp_apply {M N P : ModCat.{v} R} (f : M ⟶ N) (g : N ⟶ P) (x : M.obj) :
    (f ≫ g).hom x = g.hom (f.hom x) :=
  rfl

/-- Chosen terminal object `PUnit` in `ModCat.{v} R`. -/
abbrev unit : ModCat.{v} R :=
  of PUnit.{v + 1}

/-- Chosen binary product `M × N` in `ModCat.{v} R`, reusing `SemimoduleCat.binaryBicone`. -/
abbrev prod (M N : ModCat.{v} R) : ModCat.{v} R :=
  ⟨(SemimoduleCat.binaryBicone M.obj N.obj).pt⟩

/-- Chosen terminal limit cone in `ModCat.{v} R` with cone point `PUnit`. -/
abbrev terminalLimitCone : Limits.LimitCone (Functor.empty.{0} (ModCat.{v} R)) where
  cone := Limits.asEmptyCone (unit (R := R))
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun (M : ModCat.{v} R) ↦ SemimoduleCat.ofHom (0 : M.obj →ₗ[R] PUnit.{v + 1}))
    (fun _ _ ↦ hom_ext fun _ ↦ Subsingleton.elim _ _)

/-- Chosen binary product limit cone in `ModCat.{v} R`, inherited from
`SemimoduleCat.binaryBicone`. -/
abbrev binaryProductLimitCone (M N : ModCat.{v} R) : Limits.LimitCone (Limits.pair M N) where
  cone := Limits.BinaryFan.mk (P := prod M N)
    ((SemimoduleCat.binaryBicone M.obj N.obj).fst : prod M N ⟶ M)
    ((SemimoduleCat.binaryBicone M.obj N.obj).snd : prod M N ⟶ N)
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun {X} (f : X ⟶ M) (g : X ⟶ N) ↦
      (SemimoduleCat.ofHom (f.hom.prod g.hom) : X ⟶ prod M N))
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ hf hg ↦ hom_ext fun x ↦
      Prod.ext (congrArg (fun k : _ ⟶ M ↦ k.hom x) hf)
        (congrArg (fun k : _ ⟶ N ↦ k.hom x) hg))

/-- Chosen `CartesianMonoidalCategory` structure on `ModCat.{v} R` with unit `PUnit` and binary
product `M × N`. -/
@[instance_reducible]
instance instCartesianMonoidalCategory : CartesianMonoidalCategory (ModCat.{v} R) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Underlying object of the monoidal unit in `ModCat.{v} R`. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (ModCat.{v} R)).obj = SemimoduleCat.of R PUnit.{v + 1} := by
  rfl

/-- Underlying object of a binary product in `ModCat.{v} R`. -/
@[simp]
theorem tensorObj_obj (M N : ModCat.{v} R) :
    (M ⊗ N).obj = SemimoduleCat.of R (M.obj × N.obj) := by
  rfl

/-- Evaluation of the first Cartesian projection in `ModCat.{v} R`. -/
@[simp]
theorem fst_apply (M N : ModCat.{v} R) (p : M.obj × N.obj) :
    (fst M N).hom p = p.1 := by
  rfl

/-- Evaluation of the second Cartesian projection in `ModCat.{v} R`. -/
@[simp]
theorem snd_apply (M N : ModCat.{v} R) (p : M.obj × N.obj) :
    (snd M N).hom p = p.2 := by
  rfl

/-- Evaluation of Cartesian pairing `lift f g` in `ModCat.{v} R`. -/
theorem lift_apply {X M N : ModCat.{v} R} (f : X ⟶ M) (g : X ⟶ N) (x : X.obj) :
    (lift f g).hom x = (f.hom x, g.hom x) := by
  rfl

/-- Evaluation of the terminal morphism in `ModCat.{v} R`. -/
@[simp]
theorem toUnit_apply (M : ModCat.{v} R) (x : M.obj) :
    (toUnit M).hom x = PUnit.unit := by
  rfl

/-- Pointwise `CartesianLeftAdditiveCategory` structure on `ModCat.{v} R`, reusing the canonical
`AddCommMonoid` structure on `SemimoduleCat` morphisms. -/
@[instance_reducible]
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory (ModCat.{v} R) where
  homMonoid M N := inferInstanceAs (AddCommMonoid (M.obj ⟶ N.obj))
  comp_add _ _ _ := hom_ext fun _ ↦ rfl
  comp_zero _ := hom_ext fun _ ↦ rfl
  add_fst _ _ := hom_ext fun _ ↦ rfl
  zero_fst := hom_ext fun _ ↦ rfl
  add_snd _ _ := hom_ext fun _ ↦ rfl
  zero_snd := hom_ext fun _ ↦ rfl

/-- Evaluation of the zero morphism in `ModCat.{v} R`. -/
theorem zero_apply {M N : ModCat.{v} R} (x : M.obj) :
    (0 : M ⟶ N).hom x = 0 := by
  rfl

/-- Pointwise evaluation of morphism addition in `ModCat.{v} R`. -/
@[simp]
theorem add_apply {M N : ModCat.{v} R} (f g : M ⟶ N) (x : M.obj) :
    (f + g).hom x = f.hom x + g.hom x := by
  rfl

/-- Every morphism in `ModCat.{v} R` is additive (so `ModCat.{v} R` is Cartesian additive). -/
theorem isAdditive_all {M N : ModCat.{v} R} (f : M ⟶ N) : IsAdditive f := by
  rw [isAdditive_def]
  refine ⟨fun g h ↦ hom_ext fun x ↦ ?_, fun {_} ↦ hom_ext fun _ ↦ ?_⟩
  · rw [comp_apply, add_apply, add_apply, comp_apply, comp_apply, map_add]
  · rw [comp_apply, zero_apply, zero_apply, map_zero]

end CategoryAndCartesian

/-! ### 3. Cartesian differential and scalar Cartesian difference structures on `ModCat R` -/

section ScalarDifferenceAndDifferential

variable {R : Type u} [CommSemiring R]

/-- The scalar infinitesimal extension `ε^r` on `ModCat.{v} R` induced by `r : R`, acting by
`(ε^r f)(m) = r • f(m)`. -/
@[instance_reducible]
def scalarInfinitesimalExtension (r : R) : InfinitesimalExtension (ModCat.{v} R) where
  eps {M N} f := SemimoduleCat.ofHom (r • f.hom)
  eps_add f g := hom_ext fun m ↦ by
    rw [add_apply]
    exact smul_add r (f.hom m) (g.hom m)
  eps_zero := hom_ext fun _ ↦ smul_zero r
  eps_comp _ _ := hom_ext fun _ ↦ rfl
  eps_fst _ _ := hom_ext fun _ ↦ rfl
  eps_snd _ _ := hom_ext fun _ ↦ rfl

/-- Definitional formula for `scalarInfinitesimalExtension r` on morphisms. -/
theorem scalarEps_def (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) :
    (scalarInfinitesimalExtension (R := R) r).eps f = SemimoduleCat.ofHom (r • f.hom) := by
  rfl

/-- Pointwise evaluation of the scalar infinitesimal extension `ε^r`: `(ε^r f)(m) = r • f(m)`. -/
@[simp]
theorem scalarEps_apply (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) (m : M.obj) :
    ((scalarInfinitesimalExtension (R := R) r).eps f).hom m = r • f.hom m := by
  rfl

/-- For every scalar `r : R`, `ModCat.{v} R` is a Cartesian difference category with infinitesimal
extension `ε^r` and difference combinator `∂[f] = snd M M ≫ f`, i.e., `∂[f](m, n) = f(n)`. -/
@[instance_reducible]
def scalarCartesianDifferenceCategory (r : R) :
    @CartesianDifferenceCategory (ModCat.{v} R) _ _ _
      (scalarInfinitesimalExtension (R := R) r) :=
  let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
  { diff := fun {M _} f ↦ snd M M ≫ f
    comp_add_eps := fun x y f ↦ hom_ext fun z ↦ by
      rw [comp_apply, add_apply, add_apply, comp_apply, scalarEps_apply, scalarEps_apply,
        comp_apply, comp_apply, lift_apply, snd_apply, map_add, map_smul]
    diff_add := fun f g ↦ comp_add _ f g
    diff_zero := comp_zero _
    diff_eps := fun f ↦ hom_ext fun _ ↦ by
      rw [comp_apply, scalarEps_apply, scalarEps_apply, comp_apply]
    lift_add_diff := fun x y z f ↦ hom_ext fun w ↦ by
      rw [comp_apply, comp_apply, lift_apply, snd_apply, add_apply, add_apply,
        comp_apply, comp_apply, lift_apply, snd_apply, comp_apply, comp_apply,
        lift_apply, snd_apply, map_add]
    lift_zero_diff := fun x f ↦ hom_ext fun w ↦ by
      rw [comp_apply, comp_apply, lift_apply, snd_apply, zero_apply, zero_apply, map_zero]
    diff_id := fun M ↦ Category.comp_id (snd M M)
    diff_fst := fun _ _ ↦ rfl
    diff_snd := fun _ _ ↦ rfl
    diff_lift := fun f g ↦ comp_lift _ f g
    diff_comp := fun f g ↦ by rw [lift_snd_assoc, Category.assoc]
    diff_diff_zero := fun x y z f ↦ by simp only [lift_snd_assoc]
    diff_diff_symm_zero := fun x y z f ↦ by simp only [lift_snd_assoc] }

/-- Definitional formula for the difference combinator of `scalarCartesianDifferenceCategory r`. -/
theorem scalarDiff_def (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) :
    (scalarCartesianDifferenceCategory (R := R) r).diff f = snd M M ≫ f := by
  rfl

/-- Pointwise evaluation of the difference combinator on `ModCat.{v} R`:
`∂[f](m, n) = f(n)`. -/
@[simp]
theorem scalarDiff_apply (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) (m n : M.obj) :
    ((scalarCartesianDifferenceCategory (R := R) r).diff f).hom (m, n) = f.hom n := by
  rfl

/-- `ModCat.{v} R` is also a Cartesian differential category with the same combinator
`D[f] = snd M M ≫ f`, i.e., `D[f](m, n) = f(n)`. -/
@[instance_reducible]
instance instCartesianDifferentialCategory : CartesianDifferentialCategory (ModCat.{v} R) where
  cartDeriv {M _} f := snd M M ≫ f
  cartDeriv_add f g := comp_add _ f g
  cartDeriv_zero := comp_zero _
  lift_add_cartDeriv _ y z f := hom_ext fun w ↦ by
    rw [comp_apply, comp_apply, lift_apply, snd_apply, add_apply, add_apply,
      comp_apply, comp_apply, lift_apply, snd_apply, comp_apply, comp_apply,
      lift_apply, snd_apply, map_add]
  lift_zero_cartDeriv _ f := hom_ext fun w ↦ by
    rw [comp_apply, comp_apply, lift_apply, snd_apply, zero_apply, zero_apply, map_zero]
  cartDeriv_id M := Category.comp_id (snd M M)
  cartDeriv_fst _ _ := rfl
  cartDeriv_snd _ _ := rfl
  cartDeriv_lift f g := comp_lift _ f g
  cartDeriv_comp f g := by rw [lift_snd_assoc, Category.assoc]
  cartDeriv_cartDeriv_zero _ _ _ _ := by simp only [lift_snd_assoc]
  cartDeriv_cartDeriv_symm _ _ _ _ _ := by simp only [lift_snd_assoc]

/-- Definitional formula for `cartDeriv` on `ModCat.{v} R`. -/
theorem cartDeriv_def {M N : ModCat.{v} R} (f : M ⟶ N) :
    cartDeriv f = snd M M ≫ f := by
  rfl

/-- Pointwise evaluation of `cartDeriv` on `ModCat.{v} R`: `D[f](m, n) = f(n)`. -/
@[simp]
theorem cartDeriv_apply {M N : ModCat.{v} R} (f : M ⟶ N) (m n : M.obj) :
    (cartDeriv f).hom (m, n) = f.hom n := by
  rfl

/-- Every morphism in `ModCat.{v} R` is differential-linear. -/
theorem isDiffLinear_all {M N : ModCat.{v} R} (f : M ⟶ N) : IsDiffLinear f := by
  rw [isDiffLinear_iff, cartDeriv_def]

/-- Pointwise formula for the induced change action `actObj M` on `ModCat.{v} R` with scalar
infinitesimal extension `ε^r`: `m ⊕ n = m + r • n`. -/
theorem scalarActObj_apply (r : R) (M : ModCat.{v} R) (m n : M.obj) :
    let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
    (actObj M).hom (m, n) = m + r • n := by
  let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
  exact congrArg (fun k : M ⊗ M ⟶ M ↦ k.hom (m, n)) (actObj_def M)

/-- For every scalar `r : R`, every morphism in `ModCat.{v} R` is linear in the Cartesian
difference category sense. -/
theorem isCdCLinear_all (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) :
    let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
    let _ : CartesianDifferenceCategory (ModCat.{v} R) :=
      scalarCartesianDifferenceCategory (R := R) r
    IsCdCLinear f := by
  let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
  let _ : CartesianDifferenceCategory (ModCat.{v} R) :=
    scalarCartesianDifferenceCategory (R := R) r
  rw [isCdCLinear_iff]
  exact scalarDiff_def r f

/-- For every scalar `r : R`, every morphism in `ModCat.{v} R` is `ε^r`-linear. -/
theorem isEpsLinear_all (r : R) {M N : ModCat.{v} R} (f : M ⟶ N) :
    let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
    let _ : CartesianDifferenceCategory (ModCat.{v} R) :=
      scalarCartesianDifferenceCategory (R := R) r
    IsEpsLinear f :=
  let _ : InfinitesimalExtension (ModCat.{v} R) := scalarInfinitesimalExtension (R := R) r
  let _ : CartesianDifferenceCategory (ModCat.{v} R) :=
    scalarCartesianDifferenceCategory (R := R) r
  (isCdCLinear_all r f).isEpsLinear

/-- If `ModCat.{v} R` contains an object `M` and element `m : M.obj` with `r • m ≠ 0`, then
`scalarInfinitesimalExtension r` is distinct from `zeroInfinitesimalExtension`. -/
theorem scalarInfinitesimalExtension_ne_zero_of_smul_ne_zero {r : R}
    (M : ModCat.{v} R) (m : M.obj) (hm : r • m ≠ 0) :
    scalarInfinitesimalExtension (R := R) r ≠ zeroInfinitesimalExtension (ModCat.{v} R) := by
  intro h
  have hval := congrArg (fun e : InfinitesimalExtension (ModCat.{v} R) ↦ (e.eps (𝟙 M)).hom m) h
  rw [scalarEps_apply, zeroInfinitesimalExtension_eps, id_apply, zero_apply] at hval
  exact hm hval

/-- For any nonzero scalar `r : R`, the scalar infinitesimal extension `ε^r` on
`ModCat.{max u v} R` is strictly distinct from the zero infinitesimal extension (witnessed on
`ModCat.of (ULift.{v} R)` and `𝟙`), separating `scalarCartesianDifferenceCategory r` from the
zero-extension Cartesian difference structure induced by `instCartesianDifferentialCategory`. -/
theorem scalarInfinitesimalExtension_ne_zero {r : R} (hr : r ≠ 0) :
    scalarInfinitesimalExtension (R := R) r ≠
      zeroInfinitesimalExtension (ModCat.{max u v} R) := by
  refine scalarInfinitesimalExtension_ne_zero_of_smul_ne_zero
    (M := of (R := R) (ULift.{v} R)) (ULift.up (1 : R)) ?_
  intro h
  have h1 : r = 0 := by
    have := congrArg ULift.down h
    simpa [smul_eq_mul, mul_one] using this
  exact hr h1

/-- Over any nontrivial commutative semiring `R`, the scalar infinitesimal extension `ε^1` on
`ModCat.{max u v} R` is distinct from the zero infinitesimal extension. -/
theorem scalarInfinitesimalExtension_one_ne_zero [Nontrivial R] :
    scalarInfinitesimalExtension (R := R) (1 : R) ≠
      zeroInfinitesimalExtension (ModCat.{max u v} R) :=
  scalarInfinitesimalExtension_ne_zero one_ne_zero

/-- For any scalar `r ≠ 1` in `R`, the scalar infinitesimal extension `ε^r` on
`ModCat.{max u v} R` is distinct from the identity infinitesimal extension (witnessed on
`ModCat.of (ULift.{v} R)` and `𝟙`). -/
theorem scalarInfinitesimalExtension_ne_id {r : R} (hr : r ≠ 1) :
    scalarInfinitesimalExtension (R := R) r ≠
      idInfinitesimalExtension (ModCat.{max u v} R) := by
  intro h
  let M : ModCat.{max u v} R := of (R := R) (ULift.{v} R)
  have hval := congrArg
    (fun e : InfinitesimalExtension (ModCat.{max u v} R) ↦ (e.eps (𝟙 M)).hom (ULift.up (1 : R))) h
  rw [scalarEps_apply, idInfinitesimalExtension_eps, id_apply] at hval
  have h1 : r = 1 := by
    have := congrArg ULift.down hval
    simpa [M, smul_eq_mul, mul_one] using this
  exact hr h1

/-- For `r = 0`, the scalar infinitesimal extension `ε^0` coincides with the zero infinitesimal
extension. -/
theorem scalarInfinitesimalExtension_zero :
    scalarInfinitesimalExtension (R := R) (0 : R) =
      zeroInfinitesimalExtension (ModCat.{v} R) := by
  refine InfinitesimalExtension.ext fun {M N} f ↦ hom_ext fun m ↦ ?_
  rw [scalarEps_apply, zeroInfinitesimalExtension_eps, zero_apply, zero_smul]

/-- For `r = 1`, the scalar infinitesimal extension `ε^1` coincides with the identity
infinitesimal extension. -/
theorem scalarInfinitesimalExtension_one :
    scalarInfinitesimalExtension (R := R) (1 : R) =
      idInfinitesimalExtension (ModCat.{v} R) := by
  refine InfinitesimalExtension.ext fun {M N} f ↦ hom_ext fun m ↦ ?_
  rw [scalarEps_apply, idInfinitesimalExtension_eps, one_smul]

end ScalarDifferenceAndDifferential

end ModCat

end Papers.arxiv_2011_12600
