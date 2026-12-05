module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Papers.arxiv_2010_15543.StrongRank
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular

import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw

/-!
# Elliptic Curves over Commutative Rings and Bosma–Lenstra Addition Laws

This module formalizes Subsection 2.3 (Definition 7 and the Bosma–Lenstra addition laws) of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), under standard Lean axioms.

## Main declarations

* `shortCurve`, `paperDiscriminant`, `shortCurve_Δ_eq_sixteen_mul_paperDiscriminant`,
  `isElliptic_shortCurve_iff`: short Weierstrass curves `Y²Z = X³ + AXZ² + BZ³` and the sharp
  ellipticity criterion `IsUnit (2 : R) ∧ IsUnit (paperDiscriminant A B)`.
* `RingPoint`, `RingPoint.mk`, `RingPoint.zero`, `RingPoint.IsAffine`, `RingPoint.IsInfinity`,
  `RingPoint.some`: projective `R`-points of a Weierstrass curve over a commutative ring.
* `bosmaLenstraS`, `bosmaLenstraT`, `bosmaLenstraS_eq_neg_addXYZ`,
  `bosmaLenstraT_eq_dblAddXYZ`, `addMatrix`, `RingPoint.instAddCommGroupRingPoint`,
  `RingPoint.add_eq_mk_of_colComb`, `RingPoint.add_eq_mk_of_bosmaLenstra`: the Bosma–Lenstra
  `(2, 2)`-bidegree addition laws and the resulting `AddCommGroup (RingPoint W)` over any ring
  satisfying `HasRankOneColumnCombination R`.
* `RingPoint.mapAddMonoidHom`, `RingPoint.ringEquivAddEquiv`, `RingPoint.toAffineAddEquiv`:
  functoriality along ring homomorphisms and canonical group isomorphism with Mathlib's
  `W.toAffine.Point` over fields.

## Source correspondence

* Definition 7 (`main.tex` lines 376–389): `shortCurve`,
  `paperDiscriminant`, `isElliptic_shortCurve_iff`, `RingPoint`, `RingPoint.zero`,
  `RingPoint.IsAffine`, `RingPoint.IsInfinity`, `RingPoint.some`.
* Bosma–Lenstra addition laws (`main.tex` lines 391–422): `bosmaLenstraS`, `bosmaLenstraT`,
  `bosmaLenstraS_eq_neg_addXYZ`, `bosmaLenstraT_eq_dblAddXYZ`, `addMatrix`,
  `RingPoint.instAddCommGroupRingPoint`, `RingPoint.add_eq_mk_of_colComb`,
  `RingPoint.add_eq_mk_of_bosmaLenstra`, `RingPoint.mapAddMonoidHom`,
  `RingPoint.toAffineAddEquiv`.

## Formalization Notes

* Definition 7 (`main.tex` lines 378–383) requires only `-(4A³ + 27B²) ∈ Rˣ`, omitting the factor
  `16` in `Δ = 16 · (-(4A³ + 27B²))`. The sharp ellipticity condition is
  `IsUnit (2 : R) ∧ IsUnit (paperDiscriminant A B)` (`isElliptic_shortCurve_iff`); explicit
  characteristic-two counterexamples over `ZMod 2` and `ZMod 4` are proved in `RingSplitting.lean`.
-/

public section

namespace Papers.arxiv_2010_15543

open scoped Matrix

/-! ### 1. Short Weierstrass curves and the paper discriminant -/

section ShortCurve

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The short Weierstrass curve `Y²Z = X³ + AXZ² + BZ³` over a commutative ring `R`. -/
def shortCurve (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

theorem shortCurve_def (A B : R) : shortCurve A B = ⟨0, 0, 0, A, B⟩ := by rfl

@[simp] theorem shortCurve_a₁ (A B : R) : (shortCurve A B).a₁ = 0 := by rfl
@[simp] theorem shortCurve_a₂ (A B : R) : (shortCurve A B).a₂ = 0 := by rfl
@[simp] theorem shortCurve_a₃ (A B : R) : (shortCurve A B).a₃ = 0 := by rfl
@[simp] theorem shortCurve_a₄ (A B : R) : (shortCurve A B).a₄ = A := by rfl
@[simp] theorem shortCurve_a₆ (A B : R) : (shortCurve A B).a₆ = B := by rfl
@[simp] theorem shortCurve_b₂ (A B : R) : (shortCurve A B).b₂ = 0 := by
  simp [shortCurve_def, WeierstrassCurve.b₂]
@[simp] theorem shortCurve_b₄ (A B : R) : (shortCurve A B).b₄ = 2 * A := by
  simp [shortCurve_def, WeierstrassCurve.b₄]
@[simp] theorem shortCurve_b₆ (A B : R) : (shortCurve A B).b₆ = 4 * B := by
  simp [shortCurve_def, WeierstrassCurve.b₆]
@[simp] theorem shortCurve_b₈ (A B : R) : (shortCurve A B).b₈ = -A ^ 2 := by
  simp [shortCurve_def, WeierstrassCurve.b₈]
@[simp] theorem shortCurve_c₄ (A B : R) : (shortCurve A B).c₄ = -48 * A := by
  simp [WeierstrassCurve.c₄]; ring
@[simp] theorem shortCurve_Δ (A B : R) : (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp [WeierstrassCurve.Δ]; ring
@[simp] theorem map_shortCurve (f : R →+* S) (A B : R) :
    (shortCurve A B).map f = shortCurve (f A) (f B) := by
  simp [shortCurve_def, WeierstrassCurve.map]

/-- The reduced short-Weierstrass discriminant `-(4A³ + 27B²)`. -/
def paperDiscriminant (A B : R) : R := -(4 * A ^ 3 + 27 * B ^ 2)

theorem paperDiscriminant_def (A B : R) :
    paperDiscriminant A B = -(4 * A ^ 3 + 27 * B ^ 2) := by rfl

@[simp] theorem map_paperDiscriminant (f : R →+* S) (A B : R) :
    f (paperDiscriminant A B) = paperDiscriminant (f A) (f B) := by
  rw [paperDiscriminant_def, paperDiscriminant_def]
  simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]

/-- The full Weierstrass discriminant of `shortCurve A B` is `16` times `paperDiscriminant A B`. -/
theorem shortCurve_Δ_eq_sixteen_mul_paperDiscriminant (A B : R) :
    (shortCurve A B).Δ = 16 * paperDiscriminant A B := by
  rw [shortCurve_Δ, paperDiscriminant_def]; ring

/-- `shortCurve A B` is elliptic iff both `2` and `paperDiscriminant A B` are units in `R`. -/
theorem isElliptic_shortCurve_iff (A B : R) :
    (shortCurve A B).IsElliptic ↔ IsUnit (2 : R) ∧ IsUnit (paperDiscriminant A B) := by
  rw [WeierstrassCurve.isElliptic_iff, shortCurve_Δ_eq_sixteen_mul_paperDiscriminant,
    IsUnit.mul_iff, show (16 : R) = (2 : R) ^ 4 by norm_num, isUnit_pow_iff (by norm_num : 4 ≠ 0)]

end ShortCurve

/-! ### 2. Projective curve points over a commutative ring -/

/-- The projective `R`-points of a Weierstrass curve `W` over a commutative ring `R`: points of
`ProjectiveSpace 2 R` whose homogeneous representatives satisfy `W.toProjective.Equation`. -/
@[ext]
structure RingPoint {R : Type*} [CommRing R] (W : WeierstrassCurve R) where
  private mkRaw ::
  /-- Underlying point in `ProjectiveSpace 2 R`. -/
  val : ProjectiveSpace 2 R
  /-- Homogeneous Weierstrass equation on representatives. -/
  equation : ProjectiveSpace.lift (fun v _ ↦ W.toProjective.Equation v)
    (fun u v _ ↦ propext (W.toProjective.equation_smul v u.isUnit)) val

namespace RingPoint

section Basic

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R}

theorem val_injective : Function.Injective (val (W := W)) := fun _ _ h ↦ RingPoint.ext h

/-- Construct a `RingPoint W` from a unimodular triple `v` satisfying `W.toProjective.Equation`. -/
def mk {v : Fin 3 → R} (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v) :
    RingPoint W :=
  ⟨ProjectiveSpace.mk v hv, by rwa [ProjectiveSpace.lift_mk]⟩

@[simp] theorem val_mk {v : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (heq : W.toProjective.Equation v) : (mk hv heq).val = ProjectiveSpace.mk v hv := by rfl

/-- Two unimodular solutions represent the same `RingPoint W` iff they differ by a unit `Rˣ`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {v w : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (hv_eq : W.toProjective.Equation v) (hw : Module.IsUnimodular R w)
    (hw_eq : W.toProjective.Equation w) :
    mk hv hv_eq = mk hw hw_eq ↔ ∃ u : Rˣ, u • w = v := by
  rw [RingPoint.ext_iff, val_mk, val_mk, ProjectiveSpace.mk_eq_mk_iff]

/-- Induction principle for `RingPoint W` along homogeneous coordinate representatives. -/
@[elab_as_elim]
theorem ind {motive : RingPoint W → Prop}
    (hmk : ∀ (v : Fin 3 → R) (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v),
      motive (mk hv heq))
    (P : RingPoint W) : motive P := by
  rcases P with ⟨p, hp⟩
  induction p using ProjectiveSpace.ind with
  | hmk v hv => exact hmk v hv (by rwa [ProjectiveSpace.lift_mk] at hp)

private lemma eq_ndrec_prop_fun {β : Type*} {P : β → Prop} {α : Type*} {x y : β} (e : x = y)
    (g₁ : P x → α) (g₂ : P y → α) (hg : ∀ h₁ h₂, g₁ h₁ = g₂ h₂) :
    Eq.ndrec (motive := fun q ↦ P q → α) g₁ e = g₂ := by subst e; exact funext fun h ↦ hg h h

private def ofUnimodularLift (W : WeierstrassCurve R) :
    ∀ (P : WeierstrassCurve.Projective.PointClass R),
      W.toProjective.UnimodularLift P → RingPoint W :=
  Quotient.rec (motive := fun q ↦ W.toProjective.UnimodularLift q → RingPoint W)
    (fun v h ↦ mk ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).2
      ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).1)
    (fun _ _ h ↦ eq_ndrec_prop_fun (Quotient.sound h) _ _ fun _ _ ↦ by
      obtain ⟨u, rfl⟩ := h; exact (mk_eq_mk_iff _ _ _ _).mpr ⟨u, rfl⟩)

/-- Canonical equivalence between `RingPoint W` and unimodular `PointClass R` classes. -/
def equivUnimodularLift (W : WeierstrassCurve R) :
    RingPoint W ≃
      {P : WeierstrassCurve.Projective.PointClass R // W.toProjective.UnimodularLift P} where
  toFun P :=
    ⟨ProjectiveSpace.lift (fun v _ ↦ (⟦v⟧ : WeierstrassCurve.Projective.PointClass R))
      (fun u v _ ↦ Quotient.sound ⟨u, rfl⟩) P.val, by
        induction P using RingPoint.ind with
        | hmk v hv heq =>
          rw [val_mk, ProjectiveSpace.lift_mk]
          exact (WeierstrassCurve.Projective.unimodularLift_iff v).mpr ⟨heq, hv⟩⟩
  invFun P := ofUnimodularLift W P.1 P.2
  left_inv P := by
    induction P using RingPoint.ind with
    | hmk v hv heq =>
      apply RingPoint.ext
      change (ofUnimodularLift W (ProjectiveSpace.lift
        (fun v _ ↦ (⟦v⟧ : WeierstrassCurve.Projective.PointClass R))
        (fun u v _ ↦ Quotient.sound ⟨u, rfl⟩) (ProjectiveSpace.mk v hv)) _).val = _
      simp only [ProjectiveSpace.lift_mk]; rfl
  right_inv P := by
    rcases P with ⟨p, hp⟩
    induction p using Quotient.inductionOn with
    | _ v =>
      apply Subtype.ext
      change ProjectiveSpace.lift (fun v _ ↦ (⟦v⟧ : WeierstrassCurve.Projective.PointClass R))
        (fun u v _ ↦ Quotient.sound ⟨u, rfl⟩)
        (mk ((WeierstrassCurve.Projective.unimodularLift_iff v).mp hp).2
          ((WeierstrassCurve.Projective.unimodularLift_iff v).mp hp).1).val = ⟦v⟧
      rw [val_mk, ProjectiveSpace.lift_mk]

@[simp] theorem equivUnimodularLift_mk {v : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (heq : W.toProjective.Equation v) :
    equivUnimodularLift W (mk hv heq) =
      ⟨⟦v⟧, (WeierstrassCurve.Projective.unimodularLift_iff v).mpr ⟨heq, hv⟩⟩ := by
  apply Subtype.ext
  simp only [equivUnimodularLift, Equiv.coe_fn_mk, val_mk, ProjectiveSpace.lift_mk]

@[simp] theorem equivUnimodularLift_symm_mk {v : Fin 3 → R}
    (h : W.toProjective.UnimodularLift ⟦v⟧) :
    (equivUnimodularLift W).symm ⟨⟦v⟧, h⟩ =
      mk ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).2
        ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).1 := by rfl

private def liftAux {α : Type*}
    (f : ∀ v : Fin 3 → R, Module.IsUnimodular R v → W.toProjective.Equation v → α)
    (hf : ∀ (u : Rˣ) (v : Fin 3 → R) (hv : Module.IsUnimodular R v)
      (heq : W.toProjective.Equation v),
      f (u • v) ((Units.isUnimodular_smul_iff u).mpr hv)
        ((W.toProjective.equation_smul v u.isUnit).mpr heq) = f v hv heq)
    (p : {P : WeierstrassCurve.Projective.PointClass R // W.toProjective.UnimodularLift P}) : α :=
  Quotient.rec (motive := fun q ↦ W.toProjective.UnimodularLift q → α)
    (fun v h ↦ f v ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).2
      ((WeierstrassCurve.Projective.unimodularLift_iff v).mp h).1)
    (fun _ _ h ↦ eq_ndrec_prop_fun (Quotient.sound h) _ _ fun _ _ ↦ by
      obtain ⟨u, rfl⟩ := h; exact hf u _ _ _)
    p.1 p.2

/-- Descend an `Rˣ`-invariant function on unimodular solutions of `W.toProjective.Equation` to
`RingPoint W`. -/
protected def lift {α : Type*}
    (f : ∀ v : Fin 3 → R, Module.IsUnimodular R v → W.toProjective.Equation v → α)
    (hf : ∀ (u : Rˣ) (v : Fin 3 → R) (hv : Module.IsUnimodular R v)
      (heq : W.toProjective.Equation v),
      f (u • v) ((Units.isUnimodular_smul_iff u).mpr hv)
        ((W.toProjective.equation_smul v u.isUnit).mpr heq) = f v hv heq)
    (P : RingPoint W) : α :=
  liftAux f hf (equivUnimodularLift W P)

@[simp] protected theorem lift_mk {α : Type*}
    (f : ∀ v : Fin 3 → R, Module.IsUnimodular R v → W.toProjective.Equation v → α)
    (hf : ∀ (u : Rˣ) (v : Fin 3 → R) (hv : Module.IsUnimodular R v)
      (heq : W.toProjective.Equation v),
      f (u • v) ((Units.isUnimodular_smul_iff u).mpr hv)
        ((W.toProjective.equation_smul v u.isUnit).mpr heq) = f v hv heq)
    {v : Fin 3 → R} (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v) :
    RingPoint.lift f hf (mk hv heq) = f v hv heq := by
  unfold RingPoint.lift
  rw [equivUnimodularLift_mk]
  rfl

/-- The distinguished zero point `[0 : 1 : 0]` on `W`. -/
def zero (W : WeierstrassCurve R) : RingPoint W :=
  mk (IsUnit.isUnimodular_pi (i := 1) (by simp)) W.toProjective.equation_zero

instance instZero (W : WeierstrassCurve R) : Zero (RingPoint W) := ⟨zero W⟩

theorem zero_def (W : WeierstrassCurve R) :
    (0 : RingPoint W) = mk (v := ![0, 1, 0]) (IsUnit.isUnimodular_pi (i := 1) (by simp))
      W.toProjective.equation_zero := by rfl

@[simp] theorem zero_eq (W : WeierstrassCurve R) : zero W = 0 := by rfl

/-- A point `P : RingPoint W` is affine when the `Z`-coordinate of any representative is a unit. -/
def IsAffine (P : RingPoint W) : Prop :=
  ProjectiveSpace.lift (fun v _ ↦ IsUnit (v 2))
    (fun u v _ ↦ propext (by simp [Units.smul_def, IsUnit.mul_iff, u.isUnit])) P.val

/-- A point `P : RingPoint W` is at infinity when it is not affine. -/
def IsInfinity (P : RingPoint W) : Prop := ¬ P.IsAffine

/-- Construct the affine point `[x : y : 1]` in `RingPoint W`. -/
def some {x y : R} (h : W.toAffine.Equation x y) : RingPoint W :=
  mk (IsUnit.isUnimodular_pi (i := 2) (by simp)) ((W.toProjective.equation_some x y).mpr h)

@[simp] theorem isAffine_mk_iff {v : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (heq : W.toProjective.Equation v) : (mk hv heq).IsAffine ↔ IsUnit (v 2) := by
  simp only [IsAffine, val_mk, ProjectiveSpace.lift_mk]

@[simp] theorem isInfinity_mk_iff {v : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (heq : W.toProjective.Equation v) : (mk hv heq).IsInfinity ↔ ¬ IsUnit (v 2) := by
  simp [IsInfinity]

@[simp] theorem isAffine_some {x y : R} (h : W.toAffine.Equation x y) : (some h).IsAffine := by
  simp [some]

@[simp] theorem isInfinity_zero [Nontrivial R] (W : WeierstrassCurve R) :
    (0 : RingPoint W).IsInfinity := by rw [zero_def, isInfinity_mk_iff]; simp

@[simp] theorem some_inj {x₁ y₁ x₂ y₂ : R} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) : some h₁ = some h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [some, some, mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨1, by rw [h1, h2, one_smul]⟩⟩
  have h2 : (u : R) = 1 := by simpa [Units.smul_def] using congrFun hu 2
  exact ⟨(by simpa [Units.smul_def, h2] using congrFun hu 0 : x₂ = x₁).symm,
    (by simpa [Units.smul_def, h2] using congrFun hu 1 : y₂ = y₁).symm⟩

/-- A point of `RingPoint W` is affine iff it equals `RingPoint.some h` for some affine `(x, y)`. -/
theorem isAffine_iff_exists_some (P : RingPoint W) :
    P.IsAffine ↔ ∃ (x y : R) (h : W.toAffine.Equation x y), P = some h := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    refine ⟨fun haff_pt ↦ ?_, fun ⟨_, _, h, hP⟩ ↦ hP ▸ isAffine_some h⟩
    obtain ⟨u, hu_eq⟩ := (isAffine_mk_iff hv heq).mp haff_pt
    let x : R := ↑u⁻¹ * v 0; let y : R := ↑u⁻¹ * v 1
    have hscaled : (u⁻¹ : Rˣ) • v = ![x, y, 1] := by
      ext i; fin_cases i <;> simp [x, y, Units.smul_def, ← hu_eq]
    have haff : W.toAffine.Equation x y := by
      rw [← W.toProjective.equation_some, ← hscaled]
      exact (W.toProjective.equation_smul v u⁻¹.isUnit).mpr heq
    exact ⟨x, y, haff, (mk_eq_mk_iff _ _ _ _).mpr ⟨u, by rw [← hscaled, smul_inv_smul]⟩⟩

theorem isAffine_or_isInfinity (P : RingPoint W) : P.IsAffine ∨ P.IsInfinity := em P.IsAffine

instance instSubsingleton [Subsingleton R] : Subsingleton (RingPoint W) where
  allEq P Q := by
    induction P using RingPoint.ind with
    | hmk v hv hv_eq =>
      induction Q using RingPoint.ind with
      | hmk w hw hw_eq => exact (mk_eq_mk_iff _ _ _ _).mpr ⟨1, Subsingleton.elim _ _⟩

instance instUnique [Subsingleton R] : Unique (RingPoint W) := ⟨⟨0⟩, fun P ↦ Subsingleton.elim P 0⟩

end Basic

end RingPoint

/-! ### 3. Explicit Bosma–Lenstra addition polynomials `(S₁, S₂, S₃)` and `(T₁, T₂, T₃)` -/

section BosmaLenstraFormulas

variable {R : Type*} [CommRing R]

/-- The first Bosma–Lenstra `(2, 2)`-bidegree addition law `(S₁, S₂, S₃)` for `shortCurve A B`. -/
def bosmaLenstraS (A B : R) (P Q : Fin 3 → R) : Fin 3 → R :=
  let X₁ := P 0; let Y₁ := P 1; let Z₁ := P 2
  let X₂ := Q 0; let Y₂ := Q 1; let Z₂ := Q 2
  ![(X₁ * Y₂ - X₂ * Y₁) * (Y₁ * Z₂ + Y₂ * Z₁) + (X₁ * Z₂ - X₂ * Z₁) * Y₁ * Y₂
      - A * (X₁ * Z₂ - X₂ * Z₁) * (X₁ * Z₂ + X₂ * Z₁)
      - 3 * B * (X₁ * Z₂ - X₂ * Z₁) * Z₁ * Z₂,
    -3 * X₁ * X₂ * (X₁ * Y₂ - X₂ * Y₁) - Y₁ * Y₂ * (Y₁ * Z₂ - Y₂ * Z₁)
      - A * (X₁ * Y₂ - X₂ * Y₁) * Z₁ * Z₂
      + A * (Y₁ * Z₂ - Y₂ * Z₁) * (X₁ * Z₂ + X₂ * Z₁)
      + 3 * B * (Y₁ * Z₂ - Y₂ * Z₁) * Z₁ * Z₂,
    3 * X₁ * X₂ * (X₁ * Z₂ - X₂ * Z₁) - (Y₁ * Z₂ - Y₂ * Z₁) * (Y₁ * Z₂ + Y₂ * Z₁)
      + A * (X₁ * Z₂ - X₂ * Z₁) * Z₁ * Z₂]

/-- The second Bosma–Lenstra `(2, 2)`-bidegree addition law `(T₁, T₂, T₃)` for `shortCurve A B`. -/
def bosmaLenstraT (A B : R) (P Q : Fin 3 → R) : Fin 3 → R :=
  let X₁ := P 0; let Y₁ := P 1; let Z₁ := P 2
  let X₂ := Q 0; let Y₂ := Q 1; let Z₂ := Q 2
  ![Y₁ * Y₂ * (X₁ * Y₂ + X₂ * Y₁) - A * X₁ * X₂ * (Y₁ * Z₂ + Y₂ * Z₁)
      - A * (X₁ * Y₂ + X₂ * Y₁) * (X₁ * Z₂ + X₂ * Z₁)
      - 3 * B * (X₁ * Y₂ + X₂ * Y₁) * Z₁ * Z₂
      - 3 * B * (X₁ * Z₂ + X₂ * Z₁) * (Y₁ * Z₂ + Y₂ * Z₁)
      + A ^ 2 * (Y₁ * Z₂ + Y₂ * Z₁) * Z₁ * Z₂,
    Y₁ ^ 2 * Y₂ ^ 2 + 3 * A * X₁ ^ 2 * X₂ ^ 2
      + 9 * B * X₁ * X₂ * (X₁ * Z₂ + X₂ * Z₁)
      - A ^ 2 * X₁ * Z₂ * (X₁ * Z₂ + 2 * X₂ * Z₁)
      - A ^ 2 * X₂ * Z₁ * (2 * X₁ * Z₂ + X₂ * Z₁)
      - 3 * A * B * Z₁ * Z₂ * (X₁ * Z₂ + X₂ * Z₁)
      - (A ^ 3 + 9 * B ^ 2) * Z₁ ^ 2 * Z₂ ^ 2,
    3 * X₁ * X₂ * (X₁ * Y₂ + X₂ * Y₁) + Y₁ * Y₂ * (Y₁ * Z₂ + Y₂ * Z₁)
      + A * (X₁ * Y₂ + X₂ * Y₁) * Z₁ * Z₂
      + A * (X₁ * Z₂ + X₂ * Z₁) * (Y₁ * Z₂ + Y₂ * Z₁)
      + 3 * B * (Y₁ * Z₂ + Y₂ * Z₁) * Z₁ * Z₂]

theorem bosmaLenstraS_def (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraS A B P Q =
      ![(P 0 * Q 1 - Q 0 * P 1) * (P 1 * Q 2 + Q 1 * P 2) + (P 0 * Q 2 - Q 0 * P 2) * P 1 * Q 1
          - A * (P 0 * Q 2 - Q 0 * P 2) * (P 0 * Q 2 + Q 0 * P 2)
          - 3 * B * (P 0 * Q 2 - Q 0 * P 2) * P 2 * Q 2,
        -3 * P 0 * Q 0 * (P 0 * Q 1 - Q 0 * P 1) - P 1 * Q 1 * (P 1 * Q 2 - Q 1 * P 2)
          - A * (P 0 * Q 1 - Q 0 * P 1) * P 2 * Q 2
          + A * (P 1 * Q 2 - Q 1 * P 2) * (P 0 * Q 2 + Q 0 * P 2)
          + 3 * B * (P 1 * Q 2 - Q 1 * P 2) * P 2 * Q 2,
        3 * P 0 * Q 0 * (P 0 * Q 2 - Q 0 * P 2) - (P 1 * Q 2 - Q 1 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
          + A * (P 0 * Q 2 - Q 0 * P 2) * P 2 * Q 2] := by rfl

theorem bosmaLenstraT_def (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraT A B P Q =
      ![P 1 * Q 1 * (P 0 * Q 1 + Q 0 * P 1) - A * P 0 * Q 0 * (P 1 * Q 2 + Q 1 * P 2)
          - A * (P 0 * Q 1 + Q 0 * P 1) * (P 0 * Q 2 + Q 0 * P 2)
          - 3 * B * (P 0 * Q 1 + Q 0 * P 1) * P 2 * Q 2
          - 3 * B * (P 0 * Q 2 + Q 0 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
          + A ^ 2 * (P 1 * Q 2 + Q 1 * P 2) * P 2 * Q 2,
        P 1 ^ 2 * Q 1 ^ 2 + 3 * A * P 0 ^ 2 * Q 0 ^ 2
          + 9 * B * P 0 * Q 0 * (P 0 * Q 2 + Q 0 * P 2)
          - A ^ 2 * P 0 * Q 2 * (P 0 * Q 2 + 2 * Q 0 * P 2)
          - A ^ 2 * Q 0 * P 2 * (2 * P 0 * Q 2 + Q 0 * P 2)
          - 3 * A * B * P 2 * Q 2 * (P 0 * Q 2 + Q 0 * P 2)
          - (A ^ 3 + 9 * B ^ 2) * P 2 ^ 2 * Q 2 ^ 2,
        3 * P 0 * Q 0 * (P 0 * Q 1 + Q 0 * P 1) + P 1 * Q 1 * (P 1 * Q 2 + Q 1 * P 2)
          + A * (P 0 * Q 1 + Q 0 * P 1) * P 2 * Q 2
          + A * (P 0 * Q 2 + Q 0 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
          + 3 * B * (P 1 * Q 2 + Q 1 * P 2) * P 2 * Q 2] := by rfl

@[simp] theorem bosmaLenstraS_zero (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraS A B P Q 0 =
      (P 0 * Q 1 - Q 0 * P 1) * (P 1 * Q 2 + Q 1 * P 2) + (P 0 * Q 2 - Q 0 * P 2) * P 1 * Q 1
        - A * (P 0 * Q 2 - Q 0 * P 2) * (P 0 * Q 2 + Q 0 * P 2)
        - 3 * B * (P 0 * Q 2 - Q 0 * P 2) * P 2 * Q 2 := by rfl

@[simp] theorem bosmaLenstraS_one (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraS A B P Q 1 =
      -3 * P 0 * Q 0 * (P 0 * Q 1 - Q 0 * P 1) - P 1 * Q 1 * (P 1 * Q 2 - Q 1 * P 2)
        - A * (P 0 * Q 1 - Q 0 * P 1) * P 2 * Q 2
        + A * (P 1 * Q 2 - Q 1 * P 2) * (P 0 * Q 2 + Q 0 * P 2)
        + 3 * B * (P 1 * Q 2 - Q 1 * P 2) * P 2 * Q 2 := by rfl

@[simp] theorem bosmaLenstraS_two (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraS A B P Q 2 =
      3 * P 0 * Q 0 * (P 0 * Q 2 - Q 0 * P 2) - (P 1 * Q 2 - Q 1 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
        + A * (P 0 * Q 2 - Q 0 * P 2) * P 2 * Q 2 := by rfl

@[simp] theorem bosmaLenstraT_zero (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraT A B P Q 0 =
      P 1 * Q 1 * (P 0 * Q 1 + Q 0 * P 1) - A * P 0 * Q 0 * (P 1 * Q 2 + Q 1 * P 2)
        - A * (P 0 * Q 1 + Q 0 * P 1) * (P 0 * Q 2 + Q 0 * P 2)
        - 3 * B * (P 0 * Q 1 + Q 0 * P 1) * P 2 * Q 2
        - 3 * B * (P 0 * Q 2 + Q 0 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
        + A ^ 2 * (P 1 * Q 2 + Q 1 * P 2) * P 2 * Q 2 := by rfl

@[simp] theorem bosmaLenstraT_one (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraT A B P Q 1 =
      P 1 ^ 2 * Q 1 ^ 2 + 3 * A * P 0 ^ 2 * Q 0 ^ 2
        + 9 * B * P 0 * Q 0 * (P 0 * Q 2 + Q 0 * P 2)
        - A ^ 2 * P 0 * Q 2 * (P 0 * Q 2 + 2 * Q 0 * P 2)
        - A ^ 2 * Q 0 * P 2 * (2 * P 0 * Q 2 + Q 0 * P 2)
        - 3 * A * B * P 2 * Q 2 * (P 0 * Q 2 + Q 0 * P 2)
        - (A ^ 3 + 9 * B ^ 2) * P 2 ^ 2 * Q 2 ^ 2 := by rfl

@[simp] theorem bosmaLenstraT_two (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraT A B P Q 2 =
      3 * P 0 * Q 0 * (P 0 * Q 1 + Q 0 * P 1) + P 1 * Q 1 * (P 1 * Q 2 + Q 1 * P 2)
        + A * (P 0 * Q 1 + Q 0 * P 1) * P 2 * Q 2
        + A * (P 0 * Q 2 + Q 0 * P 2) * (P 1 * Q 2 + Q 1 * P 2)
        + 3 * B * (P 1 * Q 2 + Q 1 * P 2) * P 2 * Q 2 := by rfl

/-- For `shortCurve A B`, `bosmaLenstraS` equals `-(shortCurve A B).toProjective.addXYZ`. -/
theorem bosmaLenstraS_eq_neg_addXYZ (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraS A B P Q = -(shortCurve A B).toProjective.addXYZ P Q := by
  ext i
  match i with
  | 0 =>
    change bosmaLenstraS A B P Q 0 = -((shortCurve A B).toProjective.addX P Q)
    rw [bosmaLenstraS, WeierstrassCurve.Projective.addX]; simp [shortCurve_def]; ring
  | 1 =>
    change bosmaLenstraS A B P Q 1 = -((shortCurve A B).toProjective.addY P Q)
    rw [bosmaLenstraS, WeierstrassCurve.Projective.addY, WeierstrassCurve.Projective.negY_eq,
      WeierstrassCurve.Projective.negAddY]; simp [shortCurve_def]; ring
  | 2 =>
    change bosmaLenstraS A B P Q 2 = -((shortCurve A B).toProjective.addZ P Q)
    rw [bosmaLenstraS, WeierstrassCurve.Projective.addZ]; simp [shortCurve_def]; ring

private lemma shortCurve_dblAddX (A B : R) (P Q : Fin 3 → R) :
    (shortCurve A B).toProjective.dblAddX P Q =
      P 0 ^ 2 * (-0 * 0 * Q 0 ^ 2 - 0 * Q 0 * Q 1 - 0 ^ 2 * 0 * Q 0 * Q 2
          - 2 * 0 * A * Q 0 * Q 2 - 0 * 0 * Q 1 * Q 2 - A * Q 1 * Q 2
          - 0 * 0 ^ 2 * Q 2 ^ 2 - 3 * 0 * B * Q 2 ^ 2)
        + P 0 * P 1 * (0 ^ 2 * Q 0 ^ 2 - 0 * Q 0 ^ 2 + 2 * 0 * Q 0 * Q 1
          - 2 * A * Q 0 * Q 2 + Q 1 ^ 2 - 0 ^ 2 * Q 2 ^ 2 - 3 * B * Q 2 ^ 2)
        + P 0 * P 2 * (-0 * A * Q 0 ^ 2 - 0 * 0 * Q 0 ^ 2 - 2 * A * Q 0 * Q 1
          - 2 * 0 * 0 ^ 2 * Q 0 * Q 2 - 6 * 0 * B * Q 0 * Q 2
          - 2 * 0 * A * Q 0 * Q 2 - 2 * 0 ^ 2 * Q 1 * Q 2 - 6 * B * Q 1 * Q 2
          - 0 ^ 3 * B * Q 2 ^ 2 + 0 ^ 2 * 0 * A * Q 2 ^ 2
          - 0 * 0 * 0 ^ 2 * Q 2 ^ 2 - 4 * 0 * 0 * B * Q 2 ^ 2
          + 0 * A ^ 2 * Q 2 ^ 2 - 0 ^ 3 * Q 2 ^ 2 - 3 * 0 * B * Q 2 ^ 2)
        + P 1 ^ 2 * (0 * Q 0 ^ 2 + Q 0 * Q 1 + 0 * Q 0 * Q 2)
        + P 1 * P 2 * (0 * 0 * Q 0 ^ 2 - A * Q 0 ^ 2 + 2 * 0 * Q 0 * Q 1
          - 6 * B * Q 0 * Q 2 - 0 ^ 2 * B * Q 2 ^ 2 + 0 * 0 * A * Q 2 ^ 2
          - 0 * 0 ^ 2 * Q 2 ^ 2 - 4 * 0 * B * Q 2 ^ 2 + A ^ 2 * Q 2 ^ 2)
        + P 2 ^ 2 * (-0 * A * Q 0 ^ 2 - 3 * B * Q 0 * Q 1 - 0 ^ 3 * Q 0 * Q 2
          - 6 * 0 * B * Q 0 * Q 2 - 0 ^ 2 * B * Q 1 * Q 2
          + 0 * 0 * A * Q 1 * Q 2 - 0 * 0 ^ 2 * Q 1 * Q 2
          - 4 * 0 * B * Q 1 * Q 2 + A ^ 2 * Q 1 * Q 2 - 0 ^ 2 * 0 * B * Q 2 ^ 2
          + 0 * 0 ^ 2 * A * Q 2 ^ 2 - 0 * 0 ^ 3 * Q 2 ^ 2
          - 4 * 0 * 0 * B * Q 2 ^ 2 + 0 * A ^ 2 * Q 2 ^ 2) := rfl

private lemma shortCurve_dblAddY (A B : R) (P Q : Fin 3 → R) :
    (shortCurve A B).toProjective.dblAddY P Q =
      P 0 ^ 2 * (-0 ^ 2 * Q 0 ^ 2 + 3 * A * Q 0 ^ 2 + 0 ^ 2 * A * Q 0 * Q 2
          - 2 * 0 * 0 * 0 * Q 0 * Q 2 - 0 * A * Q 0 * Q 2
          + 3 * 0 ^ 2 * Q 0 * Q 2 + 9 * B * Q 0 * Q 2 + 3 * 0 ^ 2 * B * Q 2 ^ 2
          - 2 * 0 * 0 * A * Q 2 ^ 2 + 0 * 0 ^ 2 * Q 2 ^ 2
          + 3 * 0 * B * Q 2 ^ 2 - A ^ 2 * Q 2 ^ 2)
        + P 0 * P 1 * (0 * 0 * Q 0 ^ 2 - 3 * 0 * Q 0 ^ 2 + 2 * 0 * A * Q 0 * Q 2
          - 2 * 0 * 0 * Q 0 * Q 2 + 3 * 0 * B * Q 2 ^ 2 - 0 * A * Q 2 ^ 2)
        + P 0 * P 2 * (-0 * A * Q 0 ^ 2 + 9 * B * Q 0 ^ 2
          + 6 * 0 ^ 2 * B * Q 0 * Q 2 - 4 * 0 * 0 * A * Q 0 * Q 2
          + 2 * 0 * 0 ^ 2 * Q 0 * Q 2 + 12 * 0 * B * Q 0 * Q 2
          - 4 * A ^ 2 * Q 0 * Q 2 + 0 ^ 4 * B * Q 2 ^ 2
          - 0 ^ 3 * 0 * A * Q 2 ^ 2 + 0 ^ 2 * 0 * 0 ^ 2 * Q 2 ^ 2
          + 5 * 0 ^ 2 * 0 * B * Q 2 ^ 2 - 0 ^ 2 * A ^ 2 * Q 2 ^ 2
          - 0 * 0 * 0 * A * Q 2 ^ 2 - 0 * 0 ^ 3 * Q 2 ^ 2
          - 3 * 0 * 0 * B * Q 2 ^ 2 + 0 ^ 2 * 0 ^ 2 * Q 2 ^ 2
          + 4 * 0 ^ 2 * B * Q 2 ^ 2 - 0 * A ^ 2 * Q 2 ^ 2 - 0 ^ 2 * A * Q 2 ^ 2
          - 3 * A * B * Q 2 ^ 2)
        + P 1 ^ 2 * (0 * Q 0 * Q 1 + Q 1 ^ 2 + 0 * Q 1 * Q 2)
        + P 1 * P 2 * (0 * A * Q 0 ^ 2 - 0 * 0 * Q 0 ^ 2 + 6 * 0 * B * Q 0 * Q 2
          - 2 * 0 * A * Q 0 * Q 2 + 0 ^ 3 * B * Q 2 ^ 2
          - 0 ^ 2 * 0 * A * Q 2 ^ 2 + 0 * 0 * 0 ^ 2 * Q 2 ^ 2
          + 4 * 0 * 0 * B * Q 2 ^ 2 - 0 * A ^ 2 * Q 2 ^ 2 - 0 ^ 3 * Q 2 ^ 2
          - 3 * 0 * B * Q 2 ^ 2)
        + P 2 ^ 2 * (3 * 0 * B * Q 0 ^ 2 - A ^ 2 * Q 0 ^ 2
          + 0 ^ 2 * 0 * B * Q 0 * Q 2 - 0 * 0 * 0 * A * Q 0 * Q 2
          + 3 * 0 * 0 * B * Q 0 * Q 2 + 0 ^ 2 * 0 ^ 2 * Q 0 * Q 2
          + 4 * 0 ^ 2 * B * Q 0 * Q 2 - 0 * A ^ 2 * Q 0 * Q 2
          - 2 * 0 ^ 2 * A * Q 0 * Q 2 - 3 * A * B * Q 0 * Q 2
          + 0 ^ 3 * 0 * B * Q 2 ^ 2 - 0 ^ 2 * 0 ^ 2 * A * Q 2 ^ 2
          + 0 ^ 2 * A * B * Q 2 ^ 2 + 0 * 0 * 0 ^ 3 * Q 2 ^ 2
          + 4 * 0 * 0 * 0 * B * Q 2 ^ 2 - 2 * 0 * 0 * A ^ 2 * Q 2 ^ 2
          + 0 * 0 ^ 2 * A * Q 2 ^ 2 + 4 * 0 * A * B * Q 2 ^ 2
          - 0 ^ 4 * Q 2 ^ 2 - 6 * 0 ^ 2 * B * Q 2 ^ 2 - A ^ 3 * Q 2 ^ 2
          - 9 * B ^ 2 * Q 2 ^ 2) := rfl

private lemma shortCurve_dblAddZ (A B : R) (P Q : Fin 3 → R) :
    (shortCurve A B).toProjective.dblAddZ P Q =
      P 0 ^ 2 * (3 * 0 * Q 0 ^ 2 + 3 * Q 0 * Q 1 + 0 ^ 3 * Q 0 * Q 2
          + 2 * 0 * 0 * Q 0 * Q 2 + 0 ^ 2 * Q 1 * Q 2 + 0 * Q 1 * Q 2
          + 0 ^ 2 * 0 * Q 2 ^ 2 + 0 * A * Q 2 ^ 2)
        + P 0 * P 1 * (3 * Q 0 ^ 2 + 2 * 0 ^ 2 * Q 0 * Q 2 + 2 * 0 * Q 0 * Q 2
          + 2 * 0 * Q 1 * Q 2 + 2 * 0 * 0 * Q 2 ^ 2 + A * Q 2 ^ 2)
        + P 0 * P 2 * (0 * 0 * Q 0 ^ 2 + 3 * 0 * Q 0 ^ 2 + 2 * 0 * Q 0 * Q 1
          + 2 * 0 ^ 2 * 0 * Q 0 * Q 2 + 2 * 0 * A * Q 0 * Q 2
          + 2 * 0 * 0 * Q 0 * Q 2 + 2 * 0 * 0 * Q 1 * Q 2 + 2 * A * Q 1 * Q 2
          + 2 * 0 * 0 ^ 2 * Q 2 ^ 2 + 3 * 0 * B * Q 2 ^ 2 + 0 * A * Q 2 ^ 2)
        + P 1 ^ 2 * (0 * Q 0 * Q 2 + Q 1 * Q 2 + 0 * Q 2 ^ 2)
        + P 1 * P 2 * (0 * Q 0 ^ 2 + 2 * 0 * 0 * Q 0 * Q 2 + 2 * A * Q 0 * Q 2 + Q 1 ^ 2
          + 2 * 0 * Q 1 * Q 2 + 2 * 0 ^ 2 * Q 2 ^ 2 + 3 * B * Q 2 ^ 2)
        + P 2 ^ 2 * (0 * 0 * Q 0 ^ 2 + A * Q 0 * Q 1 + 0 * 0 ^ 2 * Q 0 * Q 2
          + 2 * 0 * A * Q 0 * Q 2 + 0 ^ 2 * Q 1 * Q 2 + 3 * B * Q 1 * Q 2
          + 0 ^ 3 * Q 2 ^ 2 + 3 * 0 * B * Q 2 ^ 2) := rfl

/-- For `shortCurve A B`, `bosmaLenstraT` equals `(shortCurve A B).toProjective.dblAddXYZ`. -/
theorem bosmaLenstraT_eq_dblAddXYZ (A B : R) (P Q : Fin 3 → R) :
    bosmaLenstraT A B P Q = (shortCurve A B).toProjective.dblAddXYZ P Q := by
  ext i
  match i with
  | 0 =>
    rw [WeierstrassCurve.Projective.dblAddXYZ_X, shortCurve_dblAddX, bosmaLenstraT_zero]
    ring
  | 1 =>
    rw [WeierstrassCurve.Projective.dblAddXYZ_Y, shortCurve_dblAddY, bosmaLenstraT_one]
    ring
  | 2 =>
    rw [WeierstrassCurve.Projective.dblAddXYZ_Z, shortCurve_dblAddZ, bosmaLenstraT_two]
    ring

end BosmaLenstraFormulas

/-! ### 4. The `3 × 2` Bosma–Lenstra addition matrix and localization helpers -/

section AddMatrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ring homomorphisms preserve unimodularity of finite coordinate tuples. -/
theorem isUnimodular_comp_ringHom {ι : Type*} [Finite ι] (f : R →+* S) {v : ι → R}
    (hv : Module.IsUnimodular R v) : Module.IsUnimodular S (f ∘ v) := by
  rw [isUnimodular_pi_iff_span_eq_top, Ideal.eq_top_iff_one] at hv ⊢
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨s.mapRange f (map_zero f), ?_⟩
  have hmap := congrArg f hs
  rw [map_one, Finsupp.sum, map_sum] at hmap
  rw [← hmap, Finsupp.sum_mapRange_index (by simp)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]

/-- Ring homomorphisms preserve the projective Weierstrass equation. -/
theorem equation_map_comp {W : WeierstrassCurve R} (f : R →+* S) {v : Fin 3 → R}
    (hv : W.toProjective.Equation v) : (W.map f).toProjective.Equation (f ∘ v) := by
  rw [WeierstrassCurve.Projective.equation_iff] at hv ⊢
  simpa [WeierstrassCurve.map] using congrArg f hv

/-- Negation `W.toProjective.neg` preserves unimodularity of `Fin 3 → R`. -/
theorem isUnimodular_neg {W : WeierstrassCurve R} {v : Fin 3 → R}
    (hv : Module.IsUnimodular R v) : Module.IsUnimodular R (W.toProjective.neg v) := by
  rw [isUnimodular_pi_iff_span_eq_top] at hv ⊢
  refine eq_top_iff.mpr (hv ▸ Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have h0 : v 0 ∈ Ideal.span (Set.range (W.toProjective.neg v)) :=
    Ideal.subset_span ⟨0, by simp [WeierstrassCurve.Projective.neg_X]⟩
  have h2 : v 2 ∈ Ideal.span (Set.range (W.toProjective.neg v)) :=
    Ideal.subset_span ⟨2, by simp [WeierstrassCurve.Projective.neg_Z]⟩
  have h1' : -v 1 - W.a₁ * v 0 - W.a₃ * v 2 ∈ Ideal.span (Set.range (W.toProjective.neg v)) :=
    Ideal.subset_span ⟨1, by
      simp [WeierstrassCurve.Projective.neg_Y, WeierstrassCurve.Projective.negY]⟩
  match i with
  | 0 => exact h0
  | 1 =>
    rw [show v 1 = -(-v 1 - W.a₁ * v 0 - W.a₃ * v 2) - W.a₁ * v 0 - W.a₃ * v 2 by ring]
    exact sub_mem (sub_mem (neg_mem h1') (Ideal.mul_mem_left _ _ h0))
      (Ideal.mul_mem_left _ _ h2)
  | 2 => exact h2

/-- The `3 × 2` matrix whose columns are `addXYZ P Q` and `dblAddXYZ P Q`. -/
noncomputable def addMatrix (W : WeierstrassCurve R) (P Q : Fin 3 → R) :
    Matrix (Fin 3) (Fin 2) R :=
  Matrix.of fun i j ↦
    if j = 0 then W.toProjective.addXYZ P Q i else W.toProjective.dblAddXYZ P Q i

theorem addMatrix_def (W : WeierstrassCurve R) (P Q : Fin 3 → R) :
    addMatrix W P Q = Matrix.of fun i j ↦
      if j = 0 then W.toProjective.addXYZ P Q i else W.toProjective.dblAddXYZ P Q i := by rfl

@[simp] theorem addMatrix_apply_zero (W : WeierstrassCurve R) (P Q : Fin 3 → R) (i : Fin 3) :
    addMatrix W P Q i 0 = W.toProjective.addXYZ P Q i := by rfl

@[simp] theorem addMatrix_apply_one (W : WeierstrassCurve R) (P Q : Fin 3 → R) (i : Fin 3) :
    addMatrix W P Q i 1 = W.toProjective.dblAddXYZ P Q i := by rfl

theorem addMatrix_mulVec (W : WeierstrassCurve R) (P Q : Fin 3 → R) (c : Fin 2 → R) :
    addMatrix W P Q *ᵥ c =
      c 0 • W.toProjective.addXYZ P Q + c 1 • W.toProjective.dblAddXYZ P Q := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem addMatrix_smul (W : WeierstrassCurve R) (P Q : Fin 3 → R) (u v : R) :
    addMatrix W (u • P) (v • Q) = (u * v) ^ 2 • addMatrix W P Q := by
  ext i j; match j with
  | 0 => simp [WeierstrassCurve.Projective.addXYZ_smul]
  | 1 => simp [WeierstrassCurve.Projective.dblAddXYZ_smul]

/-- For an elliptic curve `W` and unimodular solutions `P, Q`, `addMatrix W P Q` has primitive
entries. -/
theorem isPrimitiveEntries_addMatrix {W : WeierstrassCurve R} [W.IsElliptic] {P Q : Fin 3 → R}
    (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q) :
    IsPrimitiveEntries (addMatrix W P Q) := by
  rw [isPrimitiveEntries_def]
  have hrange : Set.range (Function.uncurry (addMatrix W P Q)) =
      Set.range (W.toProjective.addXYZ P Q) ∪ Set.range (W.toProjective.dblAddXYZ P Q) := by
    ext x
    refine ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · match j with | 0 => exact Or.inl ⟨i, h⟩ | 1 => exact Or.inr ⟨i, h⟩
    · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(i, 0), rfl⟩
      · exact ⟨(i, 1), rfl⟩
  rw [hrange]
  exact W.toProjective.span_range_addXYZ_union_range_dblAddXYZ_eq_top hP hQ hvP hvQ

private lemma addXYZ_mul_dblAddXYZ_sub_eq_zero {W : WeierstrassCurve R} {P Q : Fin 3 → R}
    (hP : W.toProjective.Equation P) (hQ : W.toProjective.Equation Q) (i₁ i₂ : Fin 3) :
    W.toProjective.addXYZ P Q i₁ * W.toProjective.dblAddXYZ P Q i₂ -
      W.toProjective.dblAddXYZ P Q i₁ * W.toProjective.addXYZ P Q i₂ = 0 := by
  open WeierstrassCurve.Projective in
  match i₁, i₂ with
  | 0, 0 | 1, 1 | 2, 2 => ring
  | 0, 1 =>
    rw [addXYZ_X, addXYZ_Y, dblAddXYZ_X, dblAddXYZ_Y]
    linear_combination addX_mul_dblAddY hP hQ
  | 0, 2 =>
    rw [addXYZ_X, addXYZ_Z, dblAddXYZ_X, dblAddXYZ_Z]
    linear_combination addX_mul_dblAddZ hP hQ
  | 1, 0 =>
    rw [addXYZ_X, addXYZ_Y, dblAddXYZ_X, dblAddXYZ_Y]
    linear_combination -addX_mul_dblAddY hP hQ
  | 1, 2 =>
    rw [addXYZ_Y, addXYZ_Z, dblAddXYZ_Y, dblAddXYZ_Z]
    linear_combination addY_mul_dblAddZ hP hQ
  | 2, 0 =>
    rw [addXYZ_X, addXYZ_Z, dblAddXYZ_X, dblAddXYZ_Z]
    linear_combination -addX_mul_dblAddZ hP hQ
  | 2, 1 =>
    rw [addXYZ_Y, addXYZ_Z, dblAddXYZ_Y, dblAddXYZ_Z]
    linear_combination -addY_mul_dblAddZ hP hQ

/-- All `2 × 2` minors of `addMatrix W P Q` vanish whenever `P` and `Q` lie on `W`. -/
theorem forall_det_fin_two_addMatrix_eq_zero {W : WeierstrassCurve R} {P Q : Fin 3 → R}
    (hP : W.toProjective.Equation P) (hQ : W.toProjective.Equation Q)
    (i₁ i₂ : Fin 3) (j₁ j₂ : Fin 2) :
    addMatrix W P Q i₁ j₁ * addMatrix W P Q i₂ j₂ -
      addMatrix W P Q i₁ j₂ * addMatrix W P Q i₂ j₁ = 0 := by
  have h := addXYZ_mul_dblAddXYZ_sub_eq_zero hP hQ i₁ i₂
  match j₁, j₂ with
  | 0, 0 | 1, 1 => ring
  | 0, 1 => simpa only [addMatrix_apply_zero, addMatrix_apply_one] using h
  | 1, 0 =>
    rw [addMatrix_apply_zero, addMatrix_apply_zero, addMatrix_apply_one, addMatrix_apply_one]
    linear_combination -h

/-- Over a nontrivial ring, `addMatrix W P Q` has strong rank `1`. -/
theorem strongRank_addMatrix [Nontrivial R] {W : WeierstrassCurve R} [W.IsElliptic]
    {P Q : Fin 3 → R} (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q) :
    strongRank (addMatrix W P Q) = 1 :=
  (strongRank_eq_one_iff_forall_det_fin_two_eq_zero
    (isPrimitiveEntries_addMatrix hvP hP hvQ hQ)).mpr
    (forall_det_fin_two_addMatrix_eq_zero hP hQ)

/-- Under `HasRankOneColumnCombination R`, `addMatrix W P Q` admits a unimodular column
combination. -/
theorem exists_isUnimodular_addMatrix_mulVec [HasRankOneColumnCombination R]
    {W : WeierstrassCurve R} [W.IsElliptic] {P Q : Fin 3 → R}
    (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q) :
    ∃ c : Fin 2 → R, Module.IsUnimodular R (addMatrix W P Q *ᵥ c) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨0, isUnimodular_pi_iff_span_eq_top.mpr (Subsingleton.elim _ _)⟩
  · exact HasRankOneColumnCombination.exists_isUnimodular_mulVec (by omega) (by omega)
      (addMatrix W P Q) (strongRank_addMatrix hvP hP hvQ hQ)
      (isPrimitiveEntries_addMatrix hvP hP hvQ hQ)

private lemma equation_linear_comb_of_unit_coord {W : WeierstrassCurve S} {v w : Fin 3 → S}
    (hv : W.toProjective.Equation v) {m : Fin 3} (hu : IsUnit (v m))
    (hdet : ∀ i, w i * v m = w m * v i) (a b : S) :
    W.toProjective.Equation (a • v + b • w) := by
  obtain ⟨u, hu_eq⟩ := hu
  let r : S := ↑u⁻¹ * w m
  have hw : w = r • v := funext fun i ↦ calc
    w i = (↑u⁻¹ : S) * (w i * (u : S)) := by
      rw [mul_comm _ (u : S), ← mul_assoc, Units.inv_mul, one_mul]
    _ = r * v i := by rw [hu_eq, hdet i, mul_assoc]
  rw [hw, smul_smul, ← add_smul, WeierstrassCurve.Projective.equation_iff]
  rw [WeierstrassCurve.Projective.equation_iff] at hv
  linear_combination (norm := (simp only [Pi.smul_apply, smul_eq_mul]; ring1))
    (a + b * r) ^ 3 * hv

private lemma equation_addMatrix_mulVec_of_isLocalRing [IsLocalRing S] {W : WeierstrassCurve S}
    [W.IsElliptic] {P Q : Fin 3 → S} (hvP : Module.IsUnimodular S P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular S Q)
    (hQ : W.toProjective.Equation Q) (c : Fin 2 → S) :
    W.toProjective.Equation (addMatrix W P Q *ᵥ c) := by
  obtain ⟨⟨m, j⟩, hmj⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp
    (isPrimitiveEntries_iff_isUnimodular.mp (isPrimitiveEntries_addMatrix hvP hP hvQ hQ))
  rw [addMatrix_mulVec]
  match j with
  | 0 =>
    exact equation_linear_comb_of_unit_coord (hP.addXYZ hQ) hmj
      (fun i ↦ by linear_combination -(addXYZ_mul_dblAddXYZ_sub_eq_zero hP hQ i m)) (c 0) (c 1)
  | 1 =>
    rw [add_comm]
    exact equation_linear_comb_of_unit_coord (hP.dblAddXYZ hQ) hmj
      (fun i ↦ by linear_combination addXYZ_mul_dblAddXYZ_sub_eq_zero hP hQ i m) (c 1) (c 0)

/-- Over any commutative ring `R`, every linear combination `addMatrix W P Q *ᵥ c` at unimodular
points `P, Q` of an elliptic curve `W` satisfies `W.toProjective.Equation`. -/
theorem equation_addMatrix_mulVec {W : WeierstrassCurve R} [W.IsElliptic] {P Q : Fin 3 → R}
    (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q) (c : Fin 2 → R) :
    W.toProjective.Equation (addMatrix W P Q *ᵥ c) := by
  rw [WeierstrassCurve.Projective.equation_iff]
  refine Module.eq_zero_of_localization_maximal (fun 𝔪 ↦ Localization.AtPrime 𝔪)
    (fun 𝔪 ↦ Algebra.linearMap R (Localization.AtPrime 𝔪)) _ fun 𝔪 _ ↦ ?_
  let φ : R →+* Localization.AtPrime 𝔪 := algebraMap R (Localization.AtPrime 𝔪)
  have hloc := equation_addMatrix_mulVec_of_isLocalRing (W := W.map φ)
    (isUnimodular_comp_ringHom φ hvP) (equation_map_comp φ hP)
    (isUnimodular_comp_ringHom φ hvQ) (equation_map_comp φ hQ) (φ ∘ c)
  have hvec : addMatrix (W.map φ) (φ ∘ P) (φ ∘ Q) *ᵥ (φ ∘ c) = φ ∘ (addMatrix W P Q *ᵥ c) := by
    ext i; simp [addMatrix_mulVec, WeierstrassCurve.Projective.map_addXYZ,
      WeierstrassCurve.Projective.map_dblAddXYZ]
  rw [hvec, WeierstrassCurve.Projective.equation_iff] at hloc
  simpa [φ, WeierstrassCurve.map] using hloc

/-- Any `R`-linear combination of `addXYZ P Q` and `dblAddXYZ P Q` at unimodular points `P, Q` of
an elliptic curve `W` satisfies `W.toProjective.Equation`. -/
theorem RingPoint.equation_of_colComb {W : WeierstrassCurve R} [W.IsElliptic] {P Q : Fin 3 → R}
    (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q) (c₀ c₁ : R) :
    W.toProjective.Equation
      (c₀ • W.toProjective.addXYZ P Q + c₁ • W.toProjective.dblAddXYZ P Q) := by
  simpa [addMatrix_mulVec] using equation_addMatrix_mulVec hvP hP hvQ hQ ![c₀, c₁]

end AddMatrix

/-! ### 5. Functorial maps, negation, localization transfer, and Bosma–Lenstra `AddCommGroup` -/

namespace RingPoint

section MapAndNeg

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Push a projective curve point `P : RingPoint W` forward along `f : R →+* S`. -/
def map {W : WeierstrassCurve R} (f : R →+* S) (P : RingPoint W) : RingPoint (W.map f) :=
  RingPoint.lift
    (fun v hv heq ↦ mk (isUnimodular_comp_ringHom f hv) (equation_map_comp f heq))
    (fun u v _ _ ↦ (mk_eq_mk_iff _ _ _ _).mpr
      ⟨Units.map f u, funext fun i ↦ by simp [Units.smul_def]⟩)
    P

@[simp] theorem map_mk {W : WeierstrassCurve R} (f : R →+* S) {v : Fin 3 → R}
    (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v) :
    map f (mk hv heq) = mk (isUnimodular_comp_ringHom f hv) (equation_map_comp f heq) := by
  simp only [map, RingPoint.lift_mk]

@[simp] theorem map_zero {W : WeierstrassCurve R} (f : R →+* S) : map f (0 : RingPoint W) = 0 := by
  rw [zero_def, zero_def, map_mk, mk_eq_mk_iff]; exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- Affine equation preservation along a ring homomorphism `f : R →+* S`. -/
theorem affine_equation_map {W : WeierstrassCurve R} (f : R →+* S) {x y : R}
    (h : W.toAffine.Equation x y) : (W.map f).toAffine.Equation (f x) (f y) := by
  have heq := equation_map_comp f ((W.toProjective.equation_some x y).mpr h)
  have hcomp : f ∘ ![x, y, 1] = ![f x, f y, 1] := by ext i; fin_cases i <;> simp
  rwa [hcomp, WeierstrassCurve.Projective.equation_some] at heq

@[simp] theorem map_some {W : WeierstrassCurve R} (f : R →+* S) {x y : R}
    (h : W.toAffine.Equation x y) : map f (some h) = some (affine_equation_map f h) := by
  rw [some, some, map_mk, mk_eq_mk_iff]; exact ⟨1, by ext i; fin_cases i <;> simp⟩

/-- Cast a `RingPoint` across an equality of Weierstrass curves. -/
def cast {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂) : RingPoint W₁ ≃ RingPoint W₂ :=
  Equiv.cast (congrArg RingPoint h)

@[simp] theorem cast_mk {W₁ W₂ : WeierstrassCurve R} (h : W₁ = W₂) {v : Fin 3 → R}
    (hv : Module.IsUnimodular R v) (heq : W₁.toProjective.Equation v) :
    cast h (mk hv heq) = mk hv (h ▸ heq) := by subst h; rfl

/-- **Localization principle for `RingPoint W`.** Two projective points agree iff their images
over `Localization.AtPrime 𝔪` agree for every maximal ideal `𝔪` of `R`. -/
theorem eq_of_map_localization_maximal {W : WeierstrassCurve R} {P Q : RingPoint W}
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal],
      map (algebraMap R (Localization.AtPrime 𝔪)) P =
        map (algebraMap R (Localization.AtPrime 𝔪)) Q) :
    P = Q := by
  induction P using RingPoint.ind with
  | hmk v hv hv_eq =>
    induction Q using RingPoint.ind with
    | hmk w hw hw_eq =>
      rw [mk_eq_mk_iff]
      have hminors : ∀ i j : Fin 3, v i * w j = v j * w i := by
        intro i j; rw [← sub_eq_zero]
        refine Module.eq_zero_of_localization_maximal (fun 𝔪 ↦ Localization.AtPrime 𝔪)
          (fun 𝔪 ↦ Algebra.linearMap R (Localization.AtPrime 𝔪)) _ fun 𝔪 _ ↦ ?_
        have hloc := h 𝔪; rw [map_mk, map_mk, mk_eq_mk_iff] at hloc
        obtain ⟨u, hu⟩ := hloc
        have hi := congrFun hu i; have hj := congrFun hu j
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Function.comp_apply] at hi hj
        change algebraMap R (Localization.AtPrime 𝔪) (v i * w j - v j * w i) = 0
        rw [map_sub, map_mul, map_mul, ← hi, ← hj]; ring
      obtain ⟨u, hu⟩ := (TauCeti.forall_mul_eq_mul_iff_exists_units
        (isUnimodular_pi_iff_span_eq_top.mp hw) (isUnimodular_pi_iff_span_eq_top.mp hv)).mp hminors
      exact ⟨u, funext fun i ↦ by simpa [Units.smul_def] using (hu i).symm⟩

/-- Point negation on `RingPoint W`: `[X : Y : Z] ↦ [X : -Y - a₁X - a₃Z : Z]`. -/
def neg {W : WeierstrassCurve R} (P : RingPoint W) : RingPoint W :=
  RingPoint.lift
    (fun v hv heq ↦ mk (isUnimodular_neg hv) ((W.toProjective.equation_neg v).mpr heq))
    (fun u v _ _ ↦ (mk_eq_mk_iff _ _ _ _).mpr
      ⟨u, by simpa [Units.smul_def] using (W.toProjective.neg_smul v (u : R)).symm⟩)
    P

private lemma neg_mk_raw {W : WeierstrassCurve R} {v : Fin 3 → R} (hv : Module.IsUnimodular R v)
    (heq : W.toProjective.Equation v) :
    neg (mk hv heq) = mk (isUnimodular_neg hv) ((W.toProjective.equation_neg v).mpr heq) := by
  simp only [neg, RingPoint.lift_mk]

theorem map_neg {W : WeierstrassCurve R} (f : R →+* S) (P : RingPoint W) :
    map f (neg P) = neg (map f P) := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    rw [neg_mk_raw, map_mk, map_mk, neg_mk_raw, mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul, WeierstrassCurve.Projective.map_neg]⟩

end MapAndNeg

section Addition

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma addRepProj_eq_mk [HasRankOneColumnCombination R] {W : WeierstrassCurve R}
    [W.IsElliptic] {P Q V : Fin 3 → R} (hvP : Module.IsUnimodular R P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular R Q)
    (hQ : W.toProjective.Equation Q) (hV_col : ∃ c, addMatrix W P Q *ᵥ c = V)
    (hvV : Module.IsUnimodular R V) :
    let hc := exists_isUnimodular_addMatrix_mulVec hvP hP hvQ hQ
    ProjectiveSpace.mk (addMatrix W P Q *ᵥ hc.choose) hc.choose_spec =
      ProjectiveSpace.mk V hvV := by
  dsimp only; rw [ProjectiveSpace.mk_eq_mk_iff]
  have hc := exists_isUnimodular_addMatrix_mulVec hvP hP hvQ hQ
  obtain ⟨u, hu⟩ := exists_units_smul_eq_of_forall_det_fin_two_eq_zero
    (forall_det_fin_two_addMatrix_eq_zero hP hQ) hV_col hvV ⟨hc.choose, rfl⟩ hc.choose_spec
  exact ⟨u, hu.symm⟩

private lemma addRepProj_smul [HasRankOneColumnCombination R] {W : WeierstrassCurve R}
    [W.IsElliptic] {P Q : Fin 3 → R} (u v : Rˣ) (hvP : Module.IsUnimodular R P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular R Q)
    (hQ : W.toProjective.Equation Q) :
    let hc₁ := exists_isUnimodular_addMatrix_mulVec ((Units.isUnimodular_smul_iff u).mpr hvP)
      ((W.toProjective.equation_smul P u.isUnit).mpr hP)
      ((Units.isUnimodular_smul_iff v).mpr hvQ)
      ((W.toProjective.equation_smul Q v.isUnit).mpr hQ)
    let hc₂ := exists_isUnimodular_addMatrix_mulVec hvP hP hvQ hQ
    ProjectiveSpace.mk (addMatrix W (u • P) (v • Q) *ᵥ hc₁.choose) hc₁.choose_spec =
      ProjectiveSpace.mk (addMatrix W P Q *ᵥ hc₂.choose) hc₂.choose_spec := by
  dsimp only
  have hc := exists_isUnimodular_addMatrix_mulVec hvP hP hvQ hQ
  let w : Rˣ := (u * v) ^ 2
  have hmul : addMatrix W (u • P) (v • Q) *ᵥ hc.choose = w • (addMatrix W P Q *ᵥ hc.choose) := by
    have hsm : addMatrix W (u • P) (v • Q) = (w : R) • addMatrix W P Q := by
      simpa [w, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_mul] using
        addMatrix_smul W P Q (u : R) (v : R)
    rw [hsm, Matrix.smul_mulVec]; ext i; simp [Units.smul_def]
  rw [addRepProj_eq_mk ((Units.isUnimodular_smul_iff u).mpr hvP)
    ((W.toProjective.equation_smul P u.isUnit).mpr hP)
    ((Units.isUnimodular_smul_iff v).mpr hvQ)
    ((W.toProjective.equation_smul Q v.isUnit).mpr hQ)
    ⟨hc.choose, hmul⟩ ((Units.isUnimodular_smul_iff w).mpr hc.choose_spec)]
  exact (ProjectiveSpace.mk_eq_mk_iff _ _).mpr ⟨w, rfl⟩

/-- The Bosma–Lenstra addition operation on `RingPoint W`. -/
noncomputable def add [HasRankOneColumnCombination R] {W : WeierstrassCurve R} [W.IsElliptic]
    (P Q : RingPoint W) : RingPoint W :=
  RingPoint.lift
    (fun p hvp hp ↦
      RingPoint.lift
        (fun q hvq hq ↦
          let hc := exists_isUnimodular_addMatrix_mulVec hvp hp hvq hq
          mk hc.choose_spec (equation_addMatrix_mulVec hvp hp hvq hq hc.choose))
        (fun v q hvq hq ↦ RingPoint.ext (by simpa using addRepProj_smul 1 v hvp hp hvq hq))
        Q)
    (fun u p hvp hp ↦ by
      induction Q using RingPoint.ind with
      | hmk q hvq hq =>
        simp only [RingPoint.lift_mk]
        exact RingPoint.ext (by simpa using addRepProj_smul u 1 hvp hp hvq hq))
    P

private lemma add_raw_eq_mk_of_colComb [HasRankOneColumnCombination R] {W : WeierstrassCurve R}
    [W.IsElliptic] {P Q V : Fin 3 → R} (hvP : Module.IsUnimodular R P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular R Q)
    (hQ : W.toProjective.Equation Q) (c : Fin 2 → R) (hV_eq : V = addMatrix W P Q *ᵥ c)
    (hvV : Module.IsUnimodular R V) (hV : W.toProjective.Equation V) :
    add (mk hvP hP) (mk hvQ hQ) = mk hvV hV := by
  apply RingPoint.ext
  rw [add, RingPoint.lift_mk, RingPoint.lift_mk, val_mk, val_mk]
  exact addRepProj_eq_mk hvP hP hvQ hQ ⟨c, hV_eq.symm⟩ hvV

private lemma map_add_raw [HasRankOneColumnCombination R] [HasRankOneColumnCombination S]
    {W : WeierstrassCurve R} [W.IsElliptic] (f : R →+* S) (P Q : RingPoint W) :
    map f (add P Q) = add (map f P) (map f Q) := by
  induction P using RingPoint.ind with
  | hmk p hvp hp =>
    induction Q using RingPoint.ind with
    | hmk q hvq hq =>
      obtain ⟨c, hc⟩ := exists_isUnimodular_addMatrix_mulVec hvp hp hvq hq
      have heqV := equation_addMatrix_mulVec hvp hp hvq hq c
      rw [add_raw_eq_mk_of_colComb hvp hp hvq hq c rfl hc heqV, map_mk, map_mk, map_mk]
      have hmul : f ∘ (addMatrix W p q *ᵥ c) =
          addMatrix (W.map f) (f ∘ p) (f ∘ q) *ᵥ (f ∘ c) := by
        ext i; simp [addMatrix_mulVec, WeierstrassCurve.Projective.map_addXYZ,
          WeierstrassCurve.Projective.map_dblAddXYZ]
      exact (add_raw_eq_mk_of_colComb (isUnimodular_comp_ringHom f hvp) (equation_map_comp f hp)
        (isUnimodular_comp_ringHom f hvq) (equation_map_comp f hq) (f ∘ c) hmul
        (isUnimodular_comp_ringHom f hc) (equation_map_comp f heqV)).symm

section LocalGroupBridge

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

variable {L : Type u} [CommRing L] [IsLocalRing L]

private noncomputable def localEquivOverHom (W : WeierstrassCurve L) :
    RingPoint W ≃ (𝟙_ (Over (Spec (.of L))) ⟶ Over.mk W.projModelOver) :=
  (equivUnimodularLift W).trans <|
    W.projModelPointsEquivUnimodular.symm.trans
      { toFun := fun g ↦ Over.homMk g.1 (by simpa using g.2)
        invFun := fun x ↦ ⟨x.left, by simpa using x.w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by ext1; rfl }

private lemma localEquivOverHom_mk_left (W : WeierstrassCurve L) {P : Fin 3 → L}
    (hvP : Module.IsUnimodular L P) (hP : W.toProjective.Equation P) {i : Fin 3}
    (hi : IsUnit (P i)) :
    (localEquivOverHom W (mk hvP hP)).left =
      W.projModelPoint (RingHom.id L) (by simpa only [WeierstrassCurve.map_id] using hP) hi := by
  have heq : W.projModelPointsEquivUnimodular
      ⟨W.projModelPoint (RingHom.id L) (by simpa only [WeierstrassCurve.map_id] using hP) hi,
        by simp⟩ = equivUnimodularLift W (mk hvP hP) := by
    apply Subtype.ext; rw [equivUnimodularLift_mk]
    exact W.projModelPointsEquivUnimodular_projModelPoint _ hi
  have hsymm := congrArg W.projModelPointsEquivUnimodular.symm heq
  rw [Equiv.symm_apply_apply] at hsymm
  exact congrArg Subtype.val hsymm.symm

private lemma localEquivOverHom_zero (W : WeierstrassCurve L) [W.IsElliptic] :
    localEquivOverHom W 0 = 1 := by
  ext1
  have hz : W.projModelPointsEquivUnimodular.symm (equivUnimodularLift W (0 : RingPoint W)) =
      ⟨W.projModelZero, W.projModelZero_projModelOver⟩ := by
    apply W.projModelPointsEquivUnimodular.injective
    rw [Equiv.apply_symm_apply, W.projModelPointsEquivUnimodular_projModelZero, zero_def,
      equivUnimodularLift_mk]
  rw [show (localEquivOverHom W 0).left = W.projModelZero from congrArg Subtype.val hz, Hom.one_def]
  simp [WeierstrassCurve.one_projModelOver_left]

private lemma localEquivOverHom_neg (W : WeierstrassCurve L) [W.IsElliptic] (P : RingPoint W) :
    localEquivOverHom W (neg P) = (localEquivOverHom W P)⁻¹ := by
  induction P using RingPoint.ind with
  | hmk p hvp hp =>
    obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hvp
    obtain ⟨j, hj⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp (isUnimodular_neg hvp)
    ext1
    rw [neg_mk_raw, localEquivOverHom_mk_left W _ _ hj, Hom.inv_def, Over.comp_left,
      WeierstrassCurve.inv_projModelOver_left, localEquivOverHom_mk_left W _ _ hi]
    exact (W.projModelPoint_projModelNeg (g := RingHom.id L)
      (hP := by simpa only [WeierstrassCurve.map_id] using hp) hi
      (by simpa only [WeierstrassCurve.map_id] using hj)).symm

private lemma localEquivOverHom_add (W : WeierstrassCurve L) [W.IsElliptic] (P Q : RingPoint W) :
    localEquivOverHom W (add P Q) = localEquivOverHom W P * localEquivOverHom W Q := by
  induction P using RingPoint.ind with
  | hmk p hvp hp =>
    induction Q using RingPoint.ind with
    | hmk q hvq hq =>
      obtain ⟨i, hi⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hvp
      obtain ⟨j, hj⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp hvq
      obtain ⟨⟨m, k⟩, hmk⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.mp
        (isPrimitiveEntries_iff_isUnimodular.mp (isPrimitiveEntries_addMatrix hvp hp hvq hq))
      have hp' : (W.toProjective.map (RingHom.id L)).Equation p := by
        simpa only [WeierstrassCurve.map_id] using hp
      have hq' : (W.toProjective.map (RingHom.id L)).Equation q := by
        simpa only [WeierstrassCurve.map_id] using hq
      have hmul_left : (localEquivOverHom W (mk hvp hp) * localEquivOverHom W (mk hvq hq)).left =
          pullback.lift (W.projModelPoint (RingHom.id L) hp' hi)
            (W.projModelPoint (RingHom.id L) hq' hj)
            ((W.projModelPoint_projModelOver (RingHom.id L) hp' hi).trans
              (W.projModelPoint_projModelOver (RingHom.id L) hq' hj).symm) ≫
            W.additionMorphism := by
        rw [Hom.mul_def, Over.comp_left, WeierstrassCurve.mul_projModelOver_left]
        congr 1; apply pullback.hom_ext
        · simp [localEquivOverHom_mk_left W hvp hp hi]
        · simp [localEquivOverHom_mk_left W hvq hq hj]
      match k with
      | 0 =>
        have hm : IsUnit (W.toProjective.addXYZ p q m) := hmk
        have hsum := add_raw_eq_mk_of_colComb hvp hp hvq hq ![1, 0] (by simp [addMatrix_mulVec])
          hm.isUnimodular_pi (hp.addXYZ hq)
        ext1; rw [hsum, localEquivOverHom_mk_left W _ _ hm, hmul_left]
        exact (W.lift_projModelPoint_additionMorphism_of_isUnit_addXYZ (g := RingHom.id L)
          (hP := hp') (hQ := hq') hi hj
          (by simpa only [WeierstrassCurve.map_id] using hm)).symm
      | 1 =>
        have hm : IsUnit (W.toProjective.dblAddXYZ p q m) := hmk
        have hsum := add_raw_eq_mk_of_colComb hvp hp hvq hq ![0, 1] (by simp [addMatrix_mulVec])
          hm.isUnimodular_pi (hp.dblAddXYZ hq)
        ext1; rw [hsum, localEquivOverHom_mk_left W _ _ hm, hmul_left]
        exact (W.lift_projModelPoint_additionMorphism_of_isUnit_dblAddXYZ (g := RingHom.id L)
          (hP := hp') (hQ := hq') hi hj
          (by simpa only [WeierstrassCurve.map_id] using hm)).symm

end LocalGroupBridge

open scoped CategoryTheory.MonObj in
/-- **The Bosma–Lenstra commutative group structure on `RingPoint W`.** Over any commutative ring
`R` satisfying `HasRankOneColumnCombination R` and any elliptic Weierstrass curve `W`, `RingPoint W`
forms an `AddCommGroup`. -/
noncomputable instance instAddCommGroupRingPoint [HasRankOneColumnCombination R]
    (W : WeierstrassCurve R) [W.IsElliptic] : AddCommGroup (RingPoint W) where
  add := add
  neg := neg
  nsmul := @nsmulRec _ (instZero W) ⟨add⟩
  zsmul := @zsmulRec _ (instZero W) ⟨add⟩ ⟨neg⟩ (@nsmulRec _ (instZero W) ⟨add⟩)
  add_assoc := by
    intro P Q T
    refine eq_of_map_localization_maximal fun _ _ ↦ (localEquivOverHom _).injective ?_
    change localEquivOverHom _ (map _ (add (add P Q) T)) =
      localEquivOverHom _ (map _ (add P (add Q T)))
    simp only [map_add_raw, localEquivOverHom_add, mul_assoc]
  add_comm := by
    intro P Q
    refine eq_of_map_localization_maximal fun _ _ ↦ (localEquivOverHom _).injective ?_
    change localEquivOverHom _ (map _ (add P Q)) = localEquivOverHom _ (map _ (add Q P))
    simp only [map_add_raw, localEquivOverHom_add]
    exact mul_comm _ _
  zero_add := by
    intro P
    refine eq_of_map_localization_maximal fun _ _ ↦ (localEquivOverHom _).injective ?_
    change localEquivOverHom _ (map _ (add 0 P)) = _
    simp only [map_add_raw, map_zero, localEquivOverHom_add, localEquivOverHom_zero, one_mul]
  add_zero := by
    intro P
    refine eq_of_map_localization_maximal fun _ _ ↦ (localEquivOverHom _).injective ?_
    change localEquivOverHom _ (map _ (add P 0)) = _
    simp only [map_add_raw, map_zero, localEquivOverHom_add, localEquivOverHom_zero, mul_one]
  neg_add_cancel := by
    intro P
    refine eq_of_map_localization_maximal fun _ _ ↦ (localEquivOverHom _).injective ?_
    change localEquivOverHom _ (map _ (add (neg P) P)) = localEquivOverHom _ (map _ 0)
    simp only [map_add_raw, map_neg, map_zero, localEquivOverHom_add, localEquivOverHom_neg,
      localEquivOverHom_zero, inv_mul_cancel]
  nsmul_zero := by intro _; rfl
  nsmul_succ := by intro _ _; rfl
  zsmul_zero' := by intro _; rfl
  zsmul_succ' := by intro _ _; rfl
  zsmul_neg' := by intro _ _; rfl

/-- Negation of a representative in `RingPoint W`. -/
@[simp] theorem neg_mk [HasRankOneColumnCombination R] {W : WeierstrassCurve R} [W.IsElliptic]
    {v : Fin 3 → R} (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v) :
    -(mk hv heq) = mk (isUnimodular_neg hv) ((W.toProjective.equation_neg v).mpr heq) := by
  exact neg_mk_raw hv heq

/-- Any unimodular `R`-linear combination of `addXYZ P Q` and `dblAddXYZ P Q` represents
`RingPoint.mk hvP hP + RingPoint.mk hvQ hQ`. -/
theorem add_eq_mk_of_colComb [HasRankOneColumnCombination R] {W : WeierstrassCurve R}
    [W.IsElliptic] {P Q V : Fin 3 → R} (hvP : Module.IsUnimodular R P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular R Q)
    (hQ : W.toProjective.Equation Q) (c₀ c₁ : R)
    (hV_eq : V = c₀ • W.toProjective.addXYZ P Q + c₁ • W.toProjective.dblAddXYZ P Q)
    (hvV : Module.IsUnimodular R V)
    (hV : W.toProjective.Equation V := hV_eq ▸ equation_of_colComb hvP hP hvQ hQ c₀ c₁) :
    mk hvP hP + mk hvQ hQ = mk hvV hV := by
  exact add_raw_eq_mk_of_colComb hvP hP hvQ hQ ![c₀, c₁] (by simpa [addMatrix_mulVec] using hV_eq)
    hvV hV

/-- For `shortCurve A B`, any unimodular linear combination of `bosmaLenstraS` and `bosmaLenstraT`
represents `RingPoint.mk hvP hP + RingPoint.mk hvQ hQ`. -/
theorem add_eq_mk_of_bosmaLenstra [HasRankOneColumnCombination R] {A B : R}
    [(shortCurve A B).IsElliptic] {P Q V : Fin 3 → R}
    (hvP : Module.IsUnimodular R P) (hP : (shortCurve A B).toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : (shortCurve A B).toProjective.Equation Q)
    (c₀ c₁ : R) (hV_eq : V = c₀ • bosmaLenstraS A B P Q + c₁ • bosmaLenstraT A B P Q)
    (hvV : Module.IsUnimodular R V)
    (hV : (shortCurve A B).toProjective.Equation V := by
      rw [hV_eq, bosmaLenstraS_eq_neg_addXYZ, bosmaLenstraT_eq_dblAddXYZ, smul_neg, ← neg_smul]
      exact equation_of_colComb hvP hP hvQ hQ (-c₀) c₁) :
    mk hvP hP + mk hvQ hQ = mk hvV hV := by
  have hV_eq' : V = (-c₀) • (shortCurve A B).toProjective.addXYZ P Q +
      c₁ • (shortCurve A B).toProjective.dblAddXYZ P Q := by
    rw [hV_eq, bosmaLenstraS_eq_neg_addXYZ, bosmaLenstraT_eq_dblAddXYZ, smul_neg, neg_smul]
  exact add_eq_mk_of_colComb hvP hP hvQ hQ (-c₀) c₁ hV_eq' hvV hV

/-- When `W.toProjective.addXYZ P Q` is unimodular, it represents `mk hvP hP + mk hvQ hQ`. -/
theorem add_eq_mk_addXYZ [HasRankOneColumnCombination R] {W : WeierstrassCurve R} [W.IsElliptic]
    {P Q : Fin 3 → R} (hvP : Module.IsUnimodular R P) (hP : W.toProjective.Equation P)
    (hvQ : Module.IsUnimodular R Q) (hQ : W.toProjective.Equation Q)
    (hadd : Module.IsUnimodular R (W.toProjective.addXYZ P Q)) :
    mk hvP hP + mk hvQ hQ = mk hadd (hP.addXYZ hQ) :=
  add_eq_mk_of_colComb hvP hP hvQ hQ 1 0 (by simp) hadd (hP.addXYZ hQ)

/-- When `W.toProjective.dblAddXYZ P Q` is unimodular, it represents `mk hvP hP + mk hvQ hQ`. -/
theorem add_eq_mk_dblAddXYZ [HasRankOneColumnCombination R] {W : WeierstrassCurve R}
    [W.IsElliptic] {P Q : Fin 3 → R} (hvP : Module.IsUnimodular R P)
    (hP : W.toProjective.Equation P) (hvQ : Module.IsUnimodular R Q)
    (hQ : W.toProjective.Equation Q)
    (hdbl : Module.IsUnimodular R (W.toProjective.dblAddXYZ P Q)) :
    mk hvP hP + mk hvQ hQ = mk hdbl (hP.dblAddXYZ hQ) :=
  add_eq_mk_of_colComb hvP hP hvQ hQ 0 1 (by simp) hdbl (hP.dblAddXYZ hQ)

end Addition

/-! ### 6. Functoriality, field comparison, product rings, and CRT splitting -/

section Functoriality

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [HasRankOneColumnCombination R] [HasRankOneColumnCombination S]
variable [HasRankOneColumnCombination T]

/-- Cast a `RingPoint` as an `AddEquiv` across an equality of elliptic Weierstrass curves. -/
noncomputable def castAddEquiv {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : W₁ = W₂) : RingPoint W₁ ≃+ RingPoint W₂ where
  toEquiv := cast h
  map_add' _ _ := by subst h; rfl

@[simp] theorem castAddEquiv_apply {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : W₁ = W₂) (P : RingPoint W₁) : castAddEquiv h P = cast h P := by rfl

/-- Group homomorphism `RingPoint W →+ RingPoint (W.map f)` induced by `f : R →+* S`. -/
noncomputable def mapAddMonoidHom (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S) :
    RingPoint W →+ RingPoint (W.map f) where
  toFun := map f
  map_zero' := map_zero f
  map_add' := by exact map_add_raw f

@[simp] theorem mapAddMonoidHom_mk (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
    {v : Fin 3 → R} (hv : Module.IsUnimodular R v) (heq : W.toProjective.Equation v) :
    mapAddMonoidHom W f (mk hv heq) =
      mk (isUnimodular_comp_ringHom f hv) (equation_map_comp f heq) := by exact map_mk f hv heq

@[simp] theorem mapAddMonoidHom_some (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
    {x y : R} (h : W.toAffine.Equation x y) :
    mapAddMonoidHom W f (some h) = some (affine_equation_map f h) := by exact map_some f h

theorem mapAddMonoidHom_id (W : WeierstrassCurve R) [W.IsElliptic] (P : RingPoint W) :
    mapAddMonoidHom W (RingHom.id R) P = cast W.map_id.symm P := by
  induction P using RingPoint.ind with
  | hmk v hv heq => rw [mapAddMonoidHom_mk, cast_mk, mk_eq_mk_iff]; exact ⟨1, by ext i; simp⟩

theorem mapAddMonoidHom_comp (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S) (g : S →+* T)
    (P : RingPoint W) :
    mapAddMonoidHom (W.map f) g (mapAddMonoidHom W f P) =
      cast (W.map_map f g).symm (mapAddMonoidHom W (g.comp f) P) := by
  induction P using RingPoint.ind with
  | hmk v hv heq =>
    rw [mapAddMonoidHom_mk, mapAddMonoidHom_mk, mapAddMonoidHom_mk, cast_mk, mk_eq_mk_iff]
    exact ⟨1, by ext i; simp⟩

/-- Group isomorphism `RingPoint W ≃+ RingPoint (W.map (e : R →+* S))` from `e : R ≃+* S`. -/
noncomputable def ringEquivAddEquiv (W : WeierstrassCurve R) [W.IsElliptic] (e : R ≃+* S) :
    RingPoint W ≃+ RingPoint (W.map (e : R →+* S)) where
  toFun := mapAddMonoidHom W (e : R →+* S)
  invFun P :=
    cast (by
      rw [WeierstrassCurve.map_map,
        show (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R from
          RingHom.ext fun x ↦ e.symm_apply_apply x,
        WeierstrassCurve.map_id])
      (mapAddMonoidHom (W.map (e : R →+* S)) (e.symm : S →+* R) P)
  left_inv P := by
    induction P using RingPoint.ind with
    | hmk v hv heq =>
      change cast _ (mapAddMonoidHom (W.map (e : R →+* S)) (e.symm : S →+* R)
        (mapAddMonoidHom W (e : R →+* S) (mk hv heq))) = mk hv heq
      rw [mapAddMonoidHom_mk, mapAddMonoidHom_mk, cast_mk, mk_eq_mk_iff]
      exact ⟨1, by ext i; simp⟩
  right_inv P := by
    induction P using RingPoint.ind with
    | hmk v hv heq =>
      change mapAddMonoidHom W (e : R →+* S) (cast _
        (mapAddMonoidHom (W.map (e : R →+* S)) (e.symm : S →+* R) (mk hv heq))) = mk hv heq
      rw [mapAddMonoidHom_mk, cast_mk, mapAddMonoidHom_mk, mk_eq_mk_iff]
      exact ⟨1, by ext i; simp⟩
  map_add' := map_add (mapAddMonoidHom W (e : R →+* S))

@[simp] theorem ringEquivAddEquiv_apply (W : WeierstrassCurve R) [W.IsElliptic] (e : R ≃+* S)
    (P : RingPoint W) : ringEquivAddEquiv W e P = mapAddMonoidHom W (e : R →+* S) P := by rfl

end Functoriality

section FieldComparison

open scoped CategoryTheory.MonObj

variable {F : Type*} [Field F] [DecidableEq F]

/-- Over a field `F`, `RingPoint W` is canonically isomorphic as an additive group to Mathlib's
`W.toAffine.Point`. -/
noncomputable def toAffineAddEquiv (W : WeierstrassCurve F) [W.IsElliptic] :
    RingPoint W ≃+ W.toAffine.Point where
  toFun P := (W.projModelPointsMulEquiv (localEquivOverHom W P)).toAdd
  invFun Q :=
    (localEquivOverHom W).symm (W.projModelPointsMulEquiv.symm (Multiplicative.ofAdd Q))
  left_inv P := by
    simp only [ofAdd_toAdd, MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv Q := by
    simp only [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  map_add' P Q := by
    change (W.projModelPointsMulEquiv (localEquivOverHom W (add P Q))).toAdd = _
    rw [localEquivOverHom_add, map_mul, toAdd_mul]

@[simp] theorem toAffineAddEquiv_zero (W : WeierstrassCurve F) [W.IsElliptic] :
    toAffineAddEquiv W 0 = 0 := _root_.map_zero (toAffineAddEquiv W)

@[simp] theorem toAffineAddEquiv_some (W : WeierstrassCurve F) [W.IsElliptic] {x y : F}
    (h : W.toAffine.Equation x y) :
    toAffineAddEquiv W (some h) = .some x y (W.toAffine.equation_iff_nonsingular.mp h) := by
  have h1 : toAffineAddEquiv W (some h) = W.projModelPointsEquiv
      ⟨(localEquivOverHom W (some h)).left, by simpa using (localEquivOverHom W (some h)).w⟩ := by
    simp [toAffineAddEquiv, WeierstrassCurve.toAdd_projModelPointsMulEquiv]
  rw [h1]
  have h2 : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
  have hleft := localEquivOverHom_mk_left W (P := ![x, y, 1])
    (IsUnit.isUnimodular_pi (i := 2) h2) ((W.toProjective.equation_some x y).mpr h) h2
  have heq' : (W.toProjective.map (RingHom.id F)).Equation ![x, y, 1] := by
    simpa only [WeierstrassCurve.map_id] using (W.toProjective.equation_some x y).mpr h
  have hpt : W.projModelPointsEquiv
      ⟨(localEquivOverHom W (some h)).left, by simpa using (localEquivOverHom W (some h)).w⟩ =
      W.projModelPointsEquiv ⟨W.projModelPoint (RingHom.id F) heq' h2,
        by simp [W.projModelPoint_projModelOver (RingHom.id F) heq' h2]⟩ :=
    congrArg W.projModelPointsEquiv (Subtype.ext hleft)
  rw [hpt, W.projModelPointsEquiv_projModelPoint]
  exact WeierstrassCurve.Projective.Point.toAffine_some
    ((W.toProjective.nonsingular_some x y).mpr (W.toAffine.equation_iff_nonsingular.mp h))

@[simp] theorem toAffineAddEquiv_symm_some (W : WeierstrassCurve F) [W.IsElliptic] {x y : F}
    (h : W.toAffine.Nonsingular x y) : (toAffineAddEquiv W).symm (.some x y h) = some h.1 := by
  apply (toAffineAddEquiv W).injective; simp

end FieldComparison

end RingPoint

end Papers.arxiv_2010_15543
