module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Goncharov, "Rota-Baxter operators on
   cocommutative Hopf algebras", arXiv:2011.14390, https://arxiv.org/abs/2011.14390, DOI:
   https://doi.org/10.1016/j.jalgebra.2021.04.024. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Core Definitions for Rota–Baxter Operators on Groups and Hopf Algebras

This module houses the shared definitions, classes, and carrier wrappers for the formalization of
Maxim Goncharov's *Rota-Baxter operators on cocommutative Hopf algebras* (`arXiv:2011.14390`):

- Rota–Baxter operators on groups (`GroupRB.IsGroupRotaBaxterOp`), their involutive duals
  (`GroupRB.groupDual`), and the descendent group carrier (`GroupRB.GroupDescendent`).
- The Hopf adjoint action (`HopfRB.adjointAction`), Rota–Baxter action (`HopfRB.rotaBaxterAction`),
  deformed multiplication (`HopfRB.rotaBaxterMul`), Hopf Rota–Baxter operator predicate
  (`HopfRB.IsRotaBaxterOp`), and descendent Hopf algebra carrier (`HopfRB.Descendent`).
- The Grossman–Larson enveloping carrier (`PostLieEnveloping.EnvelopingGrossmanLarson`) for a
  post-Lie algebra.

## Main declarations

- `Papers.arxiv_2011_14390.GroupRB.IsGroupRotaBaxterOp`, `GroupRB.groupDual`,
  `GroupRB.GroupDescendent`.
- `Papers.arxiv_2011_14390.HopfRB.adjointAction`, `HopfRB.rotaBaxterAction`,
  `HopfRB.rotaBaxterMul`, `HopfRB.IsRotaBaxterOp`, `HopfRB.Descendent`,
  `HopfRB.Descendent.descendentEnd`.
- `Papers.arxiv_2011_14390.PostLieEnveloping.EnvelopingGrossmanLarson`.

## Source correspondence

- `main.tex`, §1 & §2 (lines 79–84, 150) & §4 Statement 1 (lines
  435–439): `GroupRB.IsGroupRotaBaxterOp`, `GroupRB.groupDual`, `GroupRB.GroupDescendent`.
- `main.tex`, §2 Definition  (lines 116–119) & §4
  Definition (lines 490–492, 623): `HopfRB.adjointAction`, `HopfRB.rotaBaxterAction`,
  `HopfRB.rotaBaxterMul`, `HopfRB.IsRotaBaxterOp`, `HopfRB.Descendent`.
- `main.tex`, §4 `[FLMK]` (lines 450–453):
  `PostLieEnveloping.EnvelopingGrossmanLarson`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390

open scoped TensorProduct

/-! ### 1. Rota–Baxter groups and the descendent group carrier -/

namespace GroupRB

/-- A map `B : G → G` on a group `G` is a Rota–Baxter operator (of weight `1`) if
`B g * B h = B (g * B g * h * (B g)⁻¹)` for all `g, h : G`. -/
class IsGroupRotaBaxterOp {G : Type*} [Group G] (B : G → G) : Prop where
  /-- The group Rota–Baxter identity `B g * B h = B (g * B g * h * (B g)⁻¹)`. -/
  map_mul_rotaBaxter (g h : G) : B g * B h = B (g * B g * h * (B g)⁻¹)

/-- Characterizing identity for `GroupRB.IsGroupRotaBaxterOp`. -/
theorem isGroupRotaBaxterOp_def {G : Type*} [Group G] (B : G → G) :
    IsGroupRotaBaxterOp B ↔ ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹) :=
  ⟨fun h ↦ h.map_mul_rotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `GroupRB.IsGroupRotaBaxterOp B`. -/
@[simp, grind =] theorem isGroupRotaBaxterOp_iff {G : Type*} [Group G] {B : G → G} :
    IsGroupRotaBaxterOp B ↔ ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹) :=
  isGroupRotaBaxterOp_def B

/-- The dual operator `B̃(g) = g⁻¹ * B(g⁻¹)` of a map `B : G → G` on a group `G`. -/
def groupDual {G : Type*} [Group G] (B : G → G) (g : G) : G := g⁻¹ * B g⁻¹

/-- Unfolding formula for `GroupRB.groupDual`. -/
theorem groupDual_def {G : Type*} [Group G] (B : G → G) :
    groupDual B = fun g ↦ g⁻¹ * B g⁻¹ := rfl

/-- Evaluation formula `groupDual B g = g⁻¹ * B g⁻¹`. -/
@[simp, grind =] theorem groupDual_apply {G : Type*} [Group G] (B : G → G) (g : G) :
    groupDual B g = g⁻¹ * B g⁻¹ := rfl

/-- Type synonym equipping a group `G` with the descendent group product
`g *_B h = g * B g * h * (B g)⁻¹` induced by a group Rota–Baxter operator `B : G → G`. -/
def GroupDescendent {G : Type*} (_B : G → G) : Type _ := G

namespace GroupDescendent

/-- Canonical equivalence between `G` and `GroupDescendent B`. -/
def ofDescendent {G : Type*} (B : G → G) : G ≃ GroupDescendent B := Equiv.refl G

section Basic
variable {G : Type*} [Group G] {B : G → G}

/-- Identity element `1` of `GroupDescendent B`. -/
instance instOne : One (GroupDescendent B) where
  one := ofDescendent B 1

/-- Descendent multiplication `g *_B h = g * B g * h * (B g)⁻¹` on `GroupDescendent B`. -/
instance instMul : Mul (GroupDescendent B) where
  mul x y := ofDescendent B
    ((ofDescendent B).symm x * B ((ofDescendent B).symm x) * (ofDescendent B).symm y *
      (B ((ofDescendent B).symm x))⁻¹)

/-- Descendent inversion `g⁻¹_B = (B g)⁻¹ * g⁻¹ * B g` on `GroupDescendent B`. -/
instance instInv : Inv (GroupDescendent B) where
  inv x := ofDescendent B
    ((B ((ofDescendent B).symm x))⁻¹ * ((ofDescendent B).symm x)⁻¹ * B ((ofDescendent B).symm x))

/-- Unwrapping `1 : GroupDescendent B` yields `1 : G`. -/
@[simp, grind =] theorem symm_one : (ofDescendent B).symm 1 = 1 := rfl

/-- Unwrapping a product in `GroupDescendent B` yields `g * B g * h * (B g)⁻¹`. -/
@[simp, grind =] theorem symm_mul (x y : GroupDescendent B) :
    (ofDescendent B).symm (x * y) =
      (ofDescendent B).symm x * B ((ofDescendent B).symm x) * (ofDescendent B).symm y *
        (B ((ofDescendent B).symm x))⁻¹ := rfl

/-- Unwrapping an inverse in `GroupDescendent B` yields `(B g)⁻¹ * g⁻¹ * B g`. -/
@[simp, grind =] theorem symm_inv (x : GroupDescendent B) :
    (ofDescendent B).symm x⁻¹ =
      (B ((ofDescendent B).symm x))⁻¹ * ((ofDescendent B).symm x)⁻¹ *
        B ((ofDescendent B).symm x) := rfl

/-- Wrapping `1 : G` gives `1 : GroupDescendent B`. -/
@[simp, grind =] theorem ofDescendent_one : ofDescendent B (1 : G) = 1 := rfl

/-- Wrapping `g * B g * h * (B g)⁻¹` gives the descendent product in `GroupDescendent B`. -/
@[simp, grind =] theorem ofDescendent_mul (g h : G) :
    ofDescendent B (g * B g * h * (B g)⁻¹) = ofDescendent B g * ofDescendent B h := rfl

/-- Wrapping `(B g)⁻¹ * g⁻¹ * B g` gives the descendent inverse in `GroupDescendent B`. -/
@[simp, grind =] theorem ofDescendent_inv (g : G) :
    ofDescendent B ((B g)⁻¹ * g⁻¹ * B g) = (ofDescendent B g)⁻¹ := rfl

end Basic
end GroupDescendent
end GroupRB

/-! ### 2. Hopf adjoint action, Rota–Baxter multiplication, `IsRotaBaxterOp`, and `Descendent` -/

namespace HopfRB

open Coalgebra Bialgebra HopfAlgebra

section ActionsAndOp

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The left Hopf adjoint action `a ▷ y = a₍₁₎ * y * S(a₍₂₎)` of a Hopf algebra `H` on itself. -/
noncomputable def adjointAction : H →ₗ[R] H →ₗ[R] H :=
  TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
    (LinearMap.mul R H) ((LinearMap.mul R H).flip ∘ₗ antipode R)) ∘ₗ comul

/-- Unfolding formula for `HopfRB.adjointAction`. -/
theorem adjointAction_def :
    adjointAction R H = TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
      (LinearMap.mul R H) ((LinearMap.mul R H).flip ∘ₗ antipode R)) ∘ₗ comul := rfl

/-- Sweedler representation formula `adjointAction R H a y = ∑ a₍₁₎ * y * S(a₍₂₎)`. -/
theorem adjointAction_repr {a : H} {ι : Type*} (𝓡 : Repr R a ι) (y : H) :
    adjointAction R H a y = ∑ i ∈ 𝓡.index, 𝓡.left i * y * antipode R (𝓡.right i) := by
  rw [adjointAction_def, LinearMap.comp_apply, ← 𝓡.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.llcomp_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.flip_apply, mul_assoc]

/-- The Rota–Baxter action `x ▷_B y = B(x₍₁₎) * y * S(B(x₍₂₎))` induced by a linear map `B`. -/
noncomputable def rotaBaxterAction (B : H →ₗ[R] H) : H →ₗ[R] H →ₗ[R] H :=
  TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
    (LinearMap.mul R H ∘ₗ B) ((LinearMap.mul R H).flip ∘ₗ antipode R ∘ₗ B)) ∘ₗ comul

/-- Unfolding formula for `HopfRB.rotaBaxterAction`. -/
theorem rotaBaxterAction_def (B : H →ₗ[R] H) :
    rotaBaxterAction B = TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
      (LinearMap.mul R H ∘ₗ B) ((LinearMap.mul R H).flip ∘ₗ antipode R ∘ₗ B)) ∘ₗ comul := rfl

/-- Sweedler representation formula `rotaBaxterAction B x y = ∑ B(x₍₁₎) * y * S(B(x₍₂₎))`. -/
theorem rotaBaxterAction_repr (B : H →ₗ[R] H) {x : H} {ι : Type*} (𝓡 : Repr R x ι) (y : H) :
    rotaBaxterAction B x y = ∑ i ∈ 𝓡.index, B (𝓡.left i) * y * antipode R (B (𝓡.right i)) := by
  rw [rotaBaxterAction_def, LinearMap.comp_apply, ← 𝓡.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.llcomp_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.flip_apply, mul_assoc]

/-- The Rota–Baxter deformed multiplication `x *_B y = x₍₁₎ * (x₍₂₎ ▷_B y)` induced by a linear
endomorphism `B : H →ₗ[R] H`. -/
noncomputable def rotaBaxterMul (B : H →ₗ[R] H) : H →ₗ[R] H →ₗ[R] H :=
  TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
    (LinearMap.mul R H) (rotaBaxterAction B)) ∘ₗ comul

/-- Unfolding formula for `HopfRB.rotaBaxterMul`. -/
theorem rotaBaxterMul_def (B : H →ₗ[R] H) :
    rotaBaxterMul B = TensorProduct.lift ((LinearMap.llcomp R H H H).compl₁₂
      (LinearMap.mul R H) (rotaBaxterAction B)) ∘ₗ comul := rfl

/-- Sweedler representation formula `rotaBaxterMul B x y = ∑ x₍₁₎ * rotaBaxterAction B x₍₂₎ y`. -/
theorem rotaBaxterMul_repr (B : H →ₗ[R] H) {x : H} {ι : Type*} (𝓡 : Repr R x ι) (y : H) :
    rotaBaxterMul B x y = ∑ i ∈ 𝓡.index, 𝓡.left i * rotaBaxterAction B (𝓡.right i) y := by
  rw [rotaBaxterMul_def, LinearMap.comp_apply, ← 𝓡.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.llcomp_apply,
      LinearMap.mul_apply']

/-- Right-parenthesized triple Sweedler formula for `HopfRB.rotaBaxterMul`. -/
theorem rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) {x : H} {ι : Type*} {κ : ι → Type*}
    (𝓡 : Repr R x ι) (𝓡₂ : (i : ι) → Repr R (𝓡.right i) (κ i)) (y : H) :
    rotaBaxterMul B x y =
      ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index,
        𝓡.left i * B ((𝓡₂ i).left j) * y * antipode R (B ((𝓡₂ i).right j)) := by
  rw [rotaBaxterMul_repr B 𝓡 y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rotaBaxterAction_repr B (𝓡₂ i) y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

/-- Left-parenthesized triple Sweedler formula for `HopfRB.rotaBaxterMul` (via coassociativity). -/
theorem rotaBaxterMul_triple_repr_left (B : H →ₗ[R] H) {x : H} {ι : Type*} {κ : ι → Type*}
    (𝓡 : Repr R x ι) (𝓡₁ : (i : ι) → Repr R (𝓡.left i) (κ i)) (y : H) :
    rotaBaxterMul B x y =
      ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index,
        (𝓡₁ i).left j * B ((𝓡₁ i).right j) * y * antipode R (B (𝓡.right i)) := by
  rw [rotaBaxterMul_triple_repr_right B 𝓡 (fun i ↦ ℛ R (𝓡.right i)) y]
  let ψ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map LinearMap.id
      (LinearMap.mul' R H ∘ₗ TensorProduct.map (LinearMap.mulRight R y ∘ₗ B) (antipode R ∘ₗ B))
  have hψ : ∀ a b c : H, ψ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = a * B b * y * antipode R (B c) :=
    fun _ _ _ ↦ by
      change _ * (B _ * y * antipode R (B _)) = _; simp only [LinearMap.id_apply, mul_assoc]
  have h := congrArg ψ (sum_tmul_tmul_eq 𝓡 𝓡₁ (fun i ↦ ℛ R (𝓡.right i)))
  simp only [map_sum, hψ] at h
  exact h.symm

/-- A coalgebra endomorphism `B : H →ₗc[R] H` of a Hopf algebra `H` is a Rota–Baxter operator if
`B x * B y = B (x₍₁₎ * B(x₍₂₎) * y * S(B(x₍₃₎)))` for all `x, y : H`. -/
class IsRotaBaxterOp (B : H →ₗc[R] H) : Prop where
  /-- The Hopf Rota–Baxter identity `B x * B y = B (rotaBaxterMul B x y)`. -/
  map_mul_rotaBaxter (x y : H) : B x * B y = B (rotaBaxterMul (B : H →ₗ[R] H) x y)

/-- Characterizing identity for `HopfRB.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (B : H →ₗc[R] H) :
    IsRotaBaxterOp B ↔ ∀ x y : H, B x * B y = B (rotaBaxterMul (B : H →ₗ[R] H) x y) :=
  ⟨fun h ↦ h.map_mul_rotaBaxter, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `HopfRB.IsRotaBaxterOp B`. -/
@[simp, grind =] theorem isRotaBaxterOp_iff {B : H →ₗc[R] H} :
    IsRotaBaxterOp B ↔ ∀ x y : H, B x * B y = B (rotaBaxterMul (B : H →ₗ[R] H) x y) :=
  isRotaBaxterOp_def B

end ActionsAndOp

/-- Type wrapper equipping `H` with the descendent Hopf algebra structure `H_B` induced by a
Rota–Baxter operator `B : H →ₗc[R] H`: multiplication is `rotaBaxterMul (B : H →ₗ[R] H)`,
coalgebra structure is inherited from `H`, and antipode is the descendent antipode. -/
structure Descendent {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H]
    [CoalgebraStruct R H] (B : H →ₗc[R] H) where
  /-- Wrap an element of `H` as an element of `Descendent B`. -/
  ofDescendent ::
  /-- Unwrap an element of `Descendent B` back to `H`. -/
  toUnderlying : H

namespace Descendent

section Basic

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
  {B : H →ₗc[R] H}

/-- Extensionality for `HopfRB.Descendent B` via `toUnderlying`. -/
@[ext] theorem ext {x y : Descendent B} (h : x.toUnderlying = y.toUnderlying) : x = y := by
  cases x; cases y; congr

/-- Canonical bijection `H ≃ Descendent B`. -/
def equiv (B : H →ₗc[R] H) : H ≃ Descendent B :=
  ⟨ofDescendent, toUnderlying, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `HopfRB.Descendent.equiv`. -/
@[simp, grind =] theorem equiv_apply (h : H) : equiv B h = ofDescendent h := rfl
/-- Inverse evaluation of `HopfRB.Descendent.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Descendent B) :
    (equiv B).symm x = x.toUnderlying := rfl
/-- Unwrapping a wrapped element of `Descendent B` recovers the original element. -/
@[simp] theorem toUnderlying_ofDescendent (h : H) :
    (ofDescendent (B := B) h).toUnderlying = h := rfl
/-- Wrapping an unwrapped element of `Descendent B` recovers the original element. -/
@[simp] theorem ofDescendent_toUnderlying (x : Descendent B) :
    ofDescendent x.toUnderlying = x := rfl
/-- Two elements of `Descendent B` are equal iff their unwrapped values in `H` are equal. -/
@[simp, grind =] theorem toUnderlying_inj {x y : Descendent B} :
    x.toUnderlying = y.toUnderlying ↔ x = y :=
  (equiv B).symm.injective.eq_iff

/-- `Descendent B` inherits nontriviality from `H`. -/
instance instNontrivial [Nontrivial H] : Nontrivial (Descendent B) := (equiv B).symm.nontrivial
/-- `Descendent B` inherits subsingleton structure from `H`. -/
instance instSubsingleton [Subsingleton H] : Subsingleton (Descendent B) :=
  (equiv B).symm.subsingleton
/-- `Descendent B` inherits uniqueness from `H`. -/
instance instUnique [Unique H] : Unique (Descendent B) := (equiv B).symm.unique
/-- `Descendent B` inherits decidable equality from `H`. -/
instance instDecidableEq [DecidableEq H] : DecidableEq (Descendent B) :=
  (equiv B).symm.decidableEq

/-- `AddCommMonoid` structure on `Descendent B`, inherited from `H`. -/
instance instAddCommMonoid : AddCommMonoid (Descendent B) where
  zero := ofDescendent 0
  add x y := ofDescendent (x.toUnderlying + y.toUnderlying)
  nsmul n x := ofDescendent (n • x.toUnderlying)
  add_assoc x y z := ext (add_assoc x.toUnderlying y.toUnderlying z.toUnderlying)
  zero_add x := ext (zero_add x.toUnderlying)
  add_zero x := ext (add_zero x.toUnderlying)
  nsmul_zero x := ext (zero_nsmul x.toUnderlying)
  nsmul_succ n x := ext (succ_nsmul x.toUnderlying n)
  add_comm x y := ext (add_comm x.toUnderlying y.toUnderlying)

/-- Unwrapping `0 : Descendent B` gives `0 : H`. -/
@[simp, grind =] theorem toUnderlying_zero : (0 : Descendent B).toUnderlying = 0 := rfl
/-- Wrapping `0 : H` gives `0 : Descendent B`. -/
@[simp, grind =] theorem ofDescendent_zero : ofDescendent (B := B) (0 : H) = 0 := rfl
/-- Unwrapping preserves addition in `Descendent B`. -/
@[simp, grind =] theorem toUnderlying_add (x y : Descendent B) :
    (x + y).toUnderlying = x.toUnderlying + y.toUnderlying := rfl
/-- Wrapping preserves addition in `Descendent B`. -/
@[simp, grind =] theorem ofDescendent_add (a b : H) :
    ofDescendent (B := B) (a + b) = ofDescendent a + ofDescendent b := rfl
/-- Unwrapping commutes with finite sums in `Descendent B`. -/
@[simp, grind =] theorem toUnderlying_sum {ι : Type*} (s : Finset ι) (f : ι → Descendent B) :
    (∑ i ∈ s, f i).toUnderlying = ∑ i ∈ s, (f i).toUnderlying :=
  map_sum ({ toFun := toUnderlying, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Descendent B →+ H) f s

/-- `Module R` structure on `Descendent B`, inherited from `H`. -/
instance instModule : Module R (Descendent B) where
  smul r x := ofDescendent (r • x.toUnderlying)
  one_smul x := ext (one_smul R x.toUnderlying)
  mul_smul r s x := ext (mul_smul r s x.toUnderlying)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.toUnderlying y.toUnderlying)
  add_smul r s x := ext (add_smul r s x.toUnderlying)
  zero_smul x := ext (zero_smul R x.toUnderlying)

/-- Unwrapping commutes with `R`-scalar multiplication in `Descendent B`. -/
@[simp, grind =] theorem toUnderlying_smul (r : R) (x : Descendent B) :
    (r • x).toUnderlying = r • x.toUnderlying := rfl
/-- Wrapping commutes with `R`-scalar multiplication in `Descendent B`. -/
@[simp, grind =] theorem ofDescendent_smul (r : R) (a : H) :
    ofDescendent (B := B) (r • a) = r • ofDescendent a := rfl

/-- Canonical `R`-linear equivalence `H ≃ₗ[R] Descendent B`. -/
def linearEquiv (B : H →ₗc[R] H) : H ≃ₗ[R] Descendent B :=
  { equiv B with map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Forward evaluation of `HopfRB.Descendent.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (h : H) : linearEquiv B h = ofDescendent h := rfl
/-- Inverse evaluation of `HopfRB.Descendent.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (x : Descendent B) :
    (linearEquiv B).symm x = x.toUnderlying := rfl

/-- Coalgebra structure operations on `Descendent B`, transported from `H` via `linearEquiv B`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (Descendent B) where
  comul :=
    TensorProduct.map (linearEquiv B).toLinearMap (linearEquiv B).toLinearMap ∘ₗ
      comul ∘ₗ (linearEquiv B).symm.toLinearMap
  counit := counit ∘ₗ (linearEquiv B).symm.toLinearMap

/-- Comultiplication of `ofDescendent h` is the transported comultiplication of `h`. -/
@[simp, grind =] theorem comul_ofDescendent (h : H) :
    comul (R := R) (ofDescendent (B := B) h) =
      TensorProduct.map (linearEquiv B).toLinearMap (linearEquiv B).toLinearMap (comul h) := rfl
/-- Counit of `ofDescendent h` equals the counit of `h`. -/
@[simp, grind =] theorem counit_ofDescendent (h : H) :
    counit (R := R) (ofDescendent (B := B) h) = counit (R := R) h := rfl
/-- Unwrapping both tensor factors of `comul x` recovers `comul x.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_comul (x : Descendent B) :
    TensorProduct.map (linearEquiv B).symm.toLinearMap (linearEquiv B).symm.toLinearMap
        (comul (R := R) x) =
      comul (R := R) x.toUnderlying := by
  cases x
  rw [comul_ofDescendent, toUnderlying_ofDescendent, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp]
  simp

/-- Canonical `R`-coalgebra equivalence `H ≃ₗc[R] Descendent B`. -/
noncomputable def coalgEquiv (B : H →ₗc[R] H) : H ≃ₗc[R] Descendent B where
  __ := linearEquiv B
  counit_comp := by ext; rfl
  map_comp_comul := by ext; rfl

/-- Forward evaluation of `HopfRB.Descendent.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (h : H) : coalgEquiv B h = ofDescendent h := rfl
/-- Inverse evaluation of `HopfRB.Descendent.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (x : Descendent B) :
    (coalgEquiv B).symm x = x.toUnderlying := rfl

/-- Transported coalgebra endomorphism `Descendent.descendentEnd B` corresponding to `B`. -/
noncomputable def descendentEnd (B : H →ₗc[R] H) : Descendent B →ₗc[R] Descendent B :=
  ((coalgEquiv B).toCoalgHom.comp B).comp (coalgEquiv B).symm.toCoalgHom

/-- Unfolding formula for `Descendent.descendentEnd`. -/
theorem descendentEnd_def (B : H →ₗc[R] H) :
    descendentEnd B = ((coalgEquiv B).toCoalgHom.comp B).comp (coalgEquiv B).symm.toCoalgHom := rfl

/-- Unwrapping `descendentEnd B x` gives `B x.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_descendentEnd (x : Descendent B) :
    (descendentEnd B x).toUnderlying = B x.toUnderlying := rfl
/-- Evaluation of `Descendent.descendentEnd B` at `x`. -/
theorem descendentEnd_apply (x : Descendent B) :
    descendentEnd B x = ofDescendent (B x.toUnderlying) := rfl

end Basic

section CoalgebraInst

variable {R H : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
  {B : H →ₗc[R] H}

/-- `Descendent B` inherits coassociative `R`-coalgebra structure from `H`. -/
noncomputable instance instCoalgebra : Coalgebra R (Descendent B) :=
  (coalgEquiv B).toCoalgebra

/-- `Descendent B` inherits cocommutativity from `H`. -/
instance instIsCocomm [Coalgebra.IsCocomm R H] : Coalgebra.IsCocomm R (Descendent B) :=
  TauCeti.Coalgebra.IsCocomm.of_surjective (coalgEquiv B) (coalgEquiv B).surjective

end CoalgebraInst

section AddCommGroup

variable {R H : Type*} [CommSemiring R] [AddCommGroup H] [Module R H] [CoalgebraStruct R H]
  {B : H →ₗc[R] H}

/-- `AddCommGroup` structure on `Descendent B` when `H` is an `AddCommGroup`. -/
instance instAddCommGroup : AddCommGroup (Descendent B) where
  __ := instAddCommMonoid
  neg x := ofDescendent (-x.toUnderlying)
  sub x y := ofDescendent (x.toUnderlying - y.toUnderlying)
  zsmul z x := ofDescendent (z • x.toUnderlying)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toUnderlying y.toUnderlying)
  zsmul_zero' x := ext (zero_zsmul x.toUnderlying)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toUnderlying)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toUnderlying)
  neg_add_cancel x := ext (neg_add_cancel x.toUnderlying)

/-- Unwrapping `-x` in `Descendent B` gives `-x.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_neg (x : Descendent B) :
    (-x).toUnderlying = -x.toUnderlying := rfl
/-- Wrapping `-h` in `Descendent B` gives `-ofDescendent h`. -/
@[simp, grind =] theorem ofDescendent_neg (h : H) :
    ofDescendent (B := B) (-h) = -ofDescendent h := rfl
/-- Unwrapping `x - y` in `Descendent B` gives `x.toUnderlying - y.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_sub (x y : Descendent B) :
    (x - y).toUnderlying = x.toUnderlying - y.toUnderlying := rfl
/-- Wrapping `a - b` in `Descendent B` gives `ofDescendent a - ofDescendent b`. -/
@[simp, grind =] theorem ofDescendent_sub (a b : H) :
    ofDescendent (B := B) (a - b) = ofDescendent a - ofDescendent b := rfl

end AddCommGroup

section MulOne

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] {B : H →ₗc[R] H}

/-- Unit element `1 : Descendent B`, inherited from `1 : H`. -/
instance instOne : One (Descendent B) where
  one := ofDescendent 1

/-- Descendent multiplication `x *_B y = rotaBaxterMul (B : H →ₗ[R] H) x y` on `Descendent B`. -/
noncomputable instance instMul : Mul (Descendent B) where
  mul x y := ofDescendent (rotaBaxterMul (B : H →ₗ[R] H) x.toUnderlying y.toUnderlying)

/-- Unwrapping `1 : Descendent B` gives `1 : H`. -/
@[simp, grind =] theorem toUnderlying_one : (1 : Descendent B).toUnderlying = 1 := rfl
/-- Wrapping `1 : H` gives `1 : Descendent B`. -/
@[simp, grind =] theorem ofDescendent_one : ofDescendent (B := B) (1 : H) = 1 := rfl
/-- Unwrapping `x * y` in `Descendent B` gives
`rotaBaxterMul (B : H →ₗ[R] H) x.toUnderlying y.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_mul (x y : Descendent B) :
    (x * y).toUnderlying = rotaBaxterMul (B : H →ₗ[R] H) x.toUnderlying y.toUnderlying := rfl
/-- Wrapping a descendent product equals multiplying the wrapped elements in `Descendent B`. -/
@[simp, grind =] theorem ofDescendent_mul (a b : H) :
    ofDescendent (B := B) a * ofDescendent b =
      ofDescendent (rotaBaxterMul (B : H →ₗ[R] H) a b) := rfl

end MulOne

end Descendent
end HopfRB

/-! ### 3. Grossman–Larson enveloping carrier -/

namespace PostLieEnveloping

open Coalgebra

/-- Type synonym for `UniversalEnvelopingAlgebra R L` carrying the Grossman–Larson multiplication
`f *_{GL} g = ∑ f₍₁₎ * (f₍₂₎ · g)` and the unchanged coalgebra structure of `U(L)`. -/
structure EnvelopingGrossmanLarson (R L : Type*) [CommRing R] [PostLieRing L]
    [PostLieAlgebra R L] where
  /-- Wraps an element of `UniversalEnvelopingAlgebra R L` into `EnvelopingGrossmanLarson R L`. -/
  ofEnveloping ::
  /-- Unwraps an element of `EnvelopingGrossmanLarson R L` back into
  `UniversalEnvelopingAlgebra R L`. -/
  toEnveloping : UniversalEnvelopingAlgebra R L

namespace EnvelopingGrossmanLarson

variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]

/-- Extensionality for `PostLieEnveloping.EnvelopingGrossmanLarson R L`. -/
@[ext] theorem ext {x y : EnvelopingGrossmanLarson R L} (h : x.toEnveloping = y.toEnveloping) :
    x = y := by cases x; cases y; congr

variable (R L) in
/-- Canonical equivalence between `EnvelopingGrossmanLarson R L` and `U(L)`. -/
def equiv : EnvelopingGrossmanLarson R L ≃ UniversalEnvelopingAlgebra R L :=
  ⟨toEnveloping, ofEnveloping, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `EnvelopingGrossmanLarson.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : EnvelopingGrossmanLarson R L) :
    equiv R L x = x.toEnveloping := rfl
/-- Inverse evaluation of `EnvelopingGrossmanLarson.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (u : UniversalEnvelopingAlgebra R L) :
    (equiv R L).symm u = ofEnveloping u := rfl
/-- Unwrapping a wrapped element of `EnvelopingGrossmanLarson R L` recovers the original element. -/
@[simp] theorem toEnveloping_ofEnveloping (u : UniversalEnvelopingAlgebra R L) :
    (ofEnveloping (R := R) u).toEnveloping = u := rfl
/-- Wrapping an unwrapped element of `EnvelopingGrossmanLarson R L` recovers `x`. -/
@[simp] theorem ofEnveloping_toEnveloping (x : EnvelopingGrossmanLarson R L) :
    ofEnveloping x.toEnveloping = x := rfl

/-- Additive group structure on `EnvelopingGrossmanLarson R L` inherited from `U(L)`. -/
instance instAddCommGroup : AddCommGroup (EnvelopingGrossmanLarson R L) where
  zero := ofEnveloping 0
  add a b := ofEnveloping (a.toEnveloping + b.toEnveloping)
  neg a := ofEnveloping (-a.toEnveloping)
  sub a b := ofEnveloping (a.toEnveloping - b.toEnveloping)
  nsmul n a := ofEnveloping (n • a.toEnveloping)
  zsmul z a := ofEnveloping (z • a.toEnveloping)
  add_assoc a b c := ext (add_assoc a.toEnveloping b.toEnveloping c.toEnveloping)
  zero_add a := ext (zero_add a.toEnveloping)
  add_zero a := ext (add_zero a.toEnveloping)
  nsmul_zero a := ext (zero_nsmul a.toEnveloping)
  nsmul_succ n a := ext (succ_nsmul a.toEnveloping n)
  zsmul_zero' a := ext (zero_zsmul a.toEnveloping)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toEnveloping)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toEnveloping)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.toEnveloping b.toEnveloping)
  neg_add_cancel a := ext (neg_add_cancel a.toEnveloping)
  add_comm a b := ext (add_comm a.toEnveloping b.toEnveloping)

/-- `R`-module structure on `EnvelopingGrossmanLarson R L` inherited from `U(L)`. -/
instance instModule : Module R (EnvelopingGrossmanLarson R L) where
  smul r a := ofEnveloping (r • a.toEnveloping)
  one_smul a := ext (one_smul R a.toEnveloping)
  mul_smul r s a := ext (mul_smul r s a.toEnveloping)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.toEnveloping b.toEnveloping)
  add_smul r s a := ext (add_smul r s a.toEnveloping)
  zero_smul a := ext (zero_smul R a.toEnveloping)

/-- Unwrapping `0 : EnvelopingGrossmanLarson R L` gives `0`. -/
@[simp, grind =] theorem toEnveloping_zero :
    (0 : EnvelopingGrossmanLarson R L).toEnveloping = 0 := rfl
/-- Unwrapping preserves addition in `EnvelopingGrossmanLarson R L`. -/
@[simp, grind =] theorem toEnveloping_add (a b : EnvelopingGrossmanLarson R L) :
    (a + b).toEnveloping = a.toEnveloping + b.toEnveloping := rfl
/-- Unwrapping preserves negation in `EnvelopingGrossmanLarson R L`. -/
@[simp, grind =] theorem toEnveloping_neg (a : EnvelopingGrossmanLarson R L) :
    (-a).toEnveloping = -a.toEnveloping := rfl
/-- Unwrapping preserves subtraction in `EnvelopingGrossmanLarson R L`. -/
@[simp, grind =] theorem toEnveloping_sub (a b : EnvelopingGrossmanLarson R L) :
    (a - b).toEnveloping = a.toEnveloping - b.toEnveloping := rfl
/-- Unwrapping preserves scalar multiplication in `EnvelopingGrossmanLarson R L`. -/
@[simp, grind =] theorem toEnveloping_smul (r : R) (a : EnvelopingGrossmanLarson R L) :
    (r • a).toEnveloping = r • a.toEnveloping := rfl

variable (R L) in
/-- Canonical `R`-linear isomorphism `EnvelopingGrossmanLarson R L ≃ₗ[R] U(L)`. -/
def linearEquiv : EnvelopingGrossmanLarson R L ≃ₗ[R] UniversalEnvelopingAlgebra R L where
  toEquiv := equiv R L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `EnvelopingGrossmanLarson.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (x : EnvelopingGrossmanLarson R L) :
    linearEquiv R L x = x.toEnveloping := rfl
/-- Inverse evaluation of `EnvelopingGrossmanLarson.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (u : UniversalEnvelopingAlgebra R L) :
    (linearEquiv R L).symm u = ofEnveloping u := rfl

/-- Unchanged coalgebra structure on `EnvelopingGrossmanLarson R L`, transported from `U(L)`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (EnvelopingGrossmanLarson R L) where
  comul := TensorProduct.map (linearEquiv R L).symm.toLinearMap
    (linearEquiv R L).symm.toLinearMap ∘ₗ comul ∘ₗ (linearEquiv R L).toLinearMap
  counit := counit ∘ₗ (linearEquiv R L).toLinearMap

/-- Unfolding equation for comultiplication on `EnvelopingGrossmanLarson R L`. -/
theorem comul_def : comul (R := R) (A := EnvelopingGrossmanLarson R L) =
    TensorProduct.map (linearEquiv R L).symm.toLinearMap
      (linearEquiv R L).symm.toLinearMap ∘ₗ comul ∘ₗ (linearEquiv R L).toLinearMap := rfl
/-- Unfolding equation for counit on `EnvelopingGrossmanLarson R L`. -/
theorem counit_def : counit (R := R) (A := EnvelopingGrossmanLarson R L) =
    counit ∘ₗ (linearEquiv R L).toLinearMap := rfl
/-- Counit of `ofEnveloping u` equals the counit of `u`. -/
@[simp, grind =] theorem counit_ofEnveloping (u : UniversalEnvelopingAlgebra R L) :
    counit (R := R) (ofEnveloping u) = counit (R := R) u := rfl
/-- Comultiplication of `ofEnveloping u` is the transported comultiplication of `u`. -/
@[simp, grind =] theorem comul_ofEnveloping (u : UniversalEnvelopingAlgebra R L) :
    comul (R := R) (ofEnveloping u) =
      TensorProduct.map (linearEquiv R L).symm.toLinearMap (linearEquiv R L).symm.toLinearMap
        (comul (R := R) u) := rfl

variable (R L) in
/-- Canonical `R`-coalgebra equivalence `U(L) ≃ₗc[R] EnvelopingGrossmanLarson R L`. -/
noncomputable def coalgEquiv :
    UniversalEnvelopingAlgebra R L ≃ₗc[R] EnvelopingGrossmanLarson R L where
  __ := (linearEquiv R L).symm
  counit_comp := LinearMap.ext fun _ ↦ rfl
  map_comp_comul := LinearMap.ext fun _ ↦ rfl

/-- Forward evaluation of `EnvelopingGrossmanLarson.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (u : UniversalEnvelopingAlgebra R L) :
    coalgEquiv R L u = ofEnveloping u := rfl
/-- Inverse evaluation of `EnvelopingGrossmanLarson.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (x : EnvelopingGrossmanLarson R L) :
    (coalgEquiv R L).symm x = x.toEnveloping := rfl

/-- Coassociative `R`-coalgebra structure on `EnvelopingGrossmanLarson R L`. -/
noncomputable instance instCoalgebra : Coalgebra R (EnvelopingGrossmanLarson R L) :=
  (coalgEquiv R L).toCoalgebra

/-- `EnvelopingGrossmanLarson R L` inherits cocommutativity from `U(L)`. -/
instance instIsCocomm : IsCocomm R (EnvelopingGrossmanLarson R L) :=
  TauCeti.Coalgebra.IsCocomm.of_surjective (coalgEquiv R L) (coalgEquiv R L).surjective

end EnvelopingGrossmanLarson

end PostLieEnveloping

end Papers.arxiv_2011_14390
