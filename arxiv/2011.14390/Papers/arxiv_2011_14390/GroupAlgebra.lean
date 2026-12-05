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

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Papers.arxiv_2011_14390.Descendent
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Rota–Baxter Operators on Group Algebras

This module formalizes the group-algebra results of Maxim Goncharov's *Rota-Baxter operators on
cocommutative Hopf algebras* (`arXiv:2011.14390`):

- The unique coalgebra-homomorphism extension `GroupAlgebra.extendCoalgHom` of an arbitrary map
  `B : G → G` to `MonoidAlgebra R G`, its restriction `GroupAlgebra.restrictGroupMap` over a
  commutative ring with connected prime spectrum, the bijective correspondence
  `GroupAlgebra.rotaBaxterEquiv` between group Rota–Baxter operators on `G` and Hopf Rota–Baxter
  operators on `MonoidAlgebra R G`, and compatibility with the involutive duals.
- The bialgebra (and Hopf algebra) isomorphism `GroupAlgebra.descendentBialgEquiv` identifying
  `MonoidAlgebra R (GroupRB.GroupDescendent B)` with the descendent Hopf algebra
  `HopfRB.Descendent (GroupAlgebra.extendCoalgHom R B)`.
- Subgroup factorization of the non-abelian symmetric group `Equiv.Perm (Fin 3)` (`S₃ = G₁ G₂`
  with `G₁ ∩ G₂ = ⊥`) and its induced Hopf subalgebra factorization of `ℚ[S₃]`, yielding:
  - a joint non-vacuity witness showing that the right-factor inverse projection gives a genuine
    nontrivial Rota–Baxter operator on `S₃` and on the non-commutative cocommutative Hopf algebra
    `ℚ[S₃]` (distinct from both the identity and the antipode);
  - concrete negative witnesses showing that the left-factor inverse projection is neither a group
    Rota–Baxter operator on `S₃` nor a Hopf Rota–Baxter operator on `ℚ[S₃]`.

## Main declarations

- `Papers.arxiv_2011_14390.GroupAlgebra.extendCoalgHom`,
  `Papers.arxiv_2011_14390.GroupAlgebra.extendCoalgHom_def`,
  `Papers.arxiv_2011_14390.GroupAlgebra.extendCoalgHom_single`,
  `Papers.arxiv_2011_14390.GroupAlgebra.extendCoalgHom_unique`,
  `Papers.arxiv_2011_14390.GroupAlgebra.isRotaBaxterOp_extendCoalgHom`,
  `Papers.arxiv_2011_14390.GroupAlgebra.isRotaBaxterOp_extendCoalgHom_iff`,
  `Papers.arxiv_2011_14390.GroupAlgebra.extendCoalgHom_groupDual`.
- `Papers.arxiv_2011_14390.GroupAlgebra.restrictGroupMap`,
  `Papers.arxiv_2011_14390.GroupAlgebra.restrictGroupMap_def`,
  `Papers.arxiv_2011_14390.GroupAlgebra.single_restrictGroupMap`,
  `Papers.arxiv_2011_14390.GroupAlgebra.isGroupRotaBaxterOp_restrictGroupMap`,
  `Papers.arxiv_2011_14390.GroupAlgebra.rotaBaxterEquiv`,
  `Papers.arxiv_2011_14390.GroupAlgebra.rotaBaxterEquiv_apply`,
  `Papers.arxiv_2011_14390.GroupAlgebra.rotaBaxterEquiv_symm_apply`.
- `Papers.arxiv_2011_14390.GroupAlgebra.descendentBialgEquiv`,
  `Papers.arxiv_2011_14390.GroupAlgebra.descendentBialgEquiv_single`,
  `Papers.arxiv_2011_14390.GroupAlgebra.descendentBialgEquiv_symm_ofDescendent_single`,
  `Papers.arxiv_2011_14390.GroupAlgebra.descendentBialgEquiv_antipode`.
- `Papers.arxiv_2011_14390.GroupAlgebra.subgroupSubalgebra`,
  `Papers.arxiv_2011_14390.GroupAlgebra.isHopfSubalgebra_subgroupSubalgebra`,
  `Papers.arxiv_2011_14390.GroupAlgebra.mul_subgroupSubalgebra_bijective`.
- `Papers.arxiv_2011_14390.GroupAlgebra.s3CycleSubgroup`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3SwapSubgroup`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3_mul_factorization`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3_inf_eq_bot`,
  `Papers.arxiv_2011_14390.GroupAlgebra.instIsGroupRotaBaxterOpS3RightFactorProj`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3LeftFactorProj_not_isGroupRotaBaxterOp`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3RightFactorHopfOp`,
  `Papers.arxiv_2011_14390.GroupAlgebra.instIsRotaBaxterOpS3RightFactorHopfOp`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3RightFactorHopfOp_ne_id`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3RightFactorHopfOp_ne_antipode`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3LeftFactorHopfOp`,
  `Papers.arxiv_2011_14390.GroupAlgebra.s3LeftFactorHopfOp_not_isRotaBaxterOp`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §3 Theorem 1 (lines 217–233):
  `GroupAlgebra.extendCoalgHom`, `GroupAlgebra.extendCoalgHom_unique`,
  `GroupAlgebra.isRotaBaxterOp_extendCoalgHom`, `GroupAlgebra.restrictGroupMap`,
  `GroupAlgebra.single_restrictGroupMap`, `GroupAlgebra.isGroupRotaBaxterOp_restrictGroupMap`,
  `GroupAlgebra.rotaBaxterEquiv`.
- `main.tex` (`arXiv:2011.14390`), §4 Remark (line 626):
  `GroupAlgebra.descendentBialgEquiv`, `GroupAlgebra.descendentBialgEquiv_antipode`.
- `main.tex` (`arXiv:2011.14390`), §2 Remarks (lines 184, 208):
  `GroupAlgebra.s3LeftFactorProj_not_isGroupRotaBaxterOp`,
  `GroupAlgebra.s3LeftFactorHopfOp_not_isRotaBaxterOp`, together with the positive non-vacuity
  witnesses `GroupAlgebra.instIsGroupRotaBaxterOpS3RightFactorProj` and
  `GroupAlgebra.instIsRotaBaxterOpS3RightFactorHopfOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.GroupAlgebra

open MonoidAlgebra Coalgebra HopfAlgebra
open scoped TensorProduct

/-! ### Theorem 1: Extension, restriction, and bijection of Rota–Baxter operators on `R[G]` -/

section ExtendCoalgHom

variable {R G : Type*} [CommSemiring R]

variable (R) in
/-- Unique `R`-coalgebra endomorphism of `MonoidAlgebra R G` extending a map `B : G → G` by
`single g r ↦ single (B g) r`. -/
noncomputable def extendCoalgHom (B : G → G) : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G where
  toLinearMap := mapDomainLinearMap R R B
  counit_comp := by
    ext g
    simp
  map_comp_comul := by
    ext g
    simp

/-- Unfolding formula for the underlying linear map of `GroupAlgebra.extendCoalgHom`. -/
theorem extendCoalgHom_def (B : G → G) :
    (extendCoalgHom R B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) =
      mapDomainLinearMap R R B := rfl

/-- Evaluation of `GroupAlgebra.extendCoalgHom` on a standard basis element `single g r`. -/
@[simp, grind =] theorem extendCoalgHom_single (B : G → G) (g : G) (r : R) :
    extendCoalgHom R B (single g r) = single (B g) r :=
  mapDomainLinearMap_single B r g

/-- Any `R`-linear endomorphism of `MonoidAlgebra R G` sending `single g 1` to `single (B g) 1`
for all `g : G` coincides with `GroupAlgebra.extendCoalgHom R B`. -/
theorem extendCoalgHom_unique_linearMap (B : G → G)
    (Φ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G)
    (hΦ : ∀ g : G, Φ (single g 1) = single (B g) 1) :
    Φ = (extendCoalgHom R B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) := by
  apply LinearMap.ext
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  | single g r =>
    have hsingle : single g r = r • single g (1 : R) := by rw [smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, hΦ g]
    change r • single (B g) 1 = r • extendCoalgHom R B (single g 1)
    rw [extendCoalgHom_single]

/-- Any `R`-coalgebra endomorphism of `MonoidAlgebra R G` sending `single g 1` to `single (B g) 1`
for all `g : G` equals `GroupAlgebra.extendCoalgHom R B`. -/
theorem extendCoalgHom_unique (B : G → G)
    (Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G)
    (hΦ : ∀ g : G, Φ (single g 1) = single (B g) 1) :
    Φ = extendCoalgHom R B :=
  CoalgHom.linearMapOfClass_injective
    (extendCoalgHom_unique_linearMap B (Φ : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) hΦ)

end ExtendCoalgHom

section ExtendGroupRB

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Evaluation of `HopfRB.rotaBaxterMul (extendCoalgHom R B)` on basis elements. -/
@[simp, grind =] theorem rotaBaxterMul_extendCoalgHom_single (B : G → G) (g h : G) (r s : R) :
    HopfRB.rotaBaxterMul (extendCoalgHom R B : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G)
      (single g r) (single h s) = single (g * B g * h * (B g)⁻¹) (r * s) := by
  have hsingle : single g r = r • single g (1 : R) := by rw [smul_single, smul_eq_mul, mul_one]
  have hsingle2 : single h s = s • single h (1 : R) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [hsingle, hsingle2, map_smul, map_smul, LinearMap.smul_apply,
    ← CoalgHom.toLinearMap_eq_ofClass,
    HopfRB.rotaBaxterMul_of_isGroupLikeElem (extendCoalgHom R B) (isGroupLikeElem_single_one g)]
  simp only [extendCoalgHom_single, antipode_single, antipode_one, single_mul_single,
    smul_single, smul_eq_mul, mul_one, mul_comm]

/-- A group Rota–Baxter operator `B : G → G` extends to a Hopf Rota–Baxter operator
`GroupAlgebra.extendCoalgHom R B` on `MonoidAlgebra R G`. -/
theorem isRotaBaxterOp_extendCoalgHom {B : G → G} (hB : GroupRB.IsGroupRotaBaxterOp B) :
    HopfRB.IsRotaBaxterOp (extendCoalgHom R B) where
  map_mul_rotaBaxter x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, LinearMap.add_apply, hx₁, hx₂]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | single h s =>
        simp [hB.map_mul_rotaBaxter g h]

/-- Typeclass instance propagating `GroupRB.IsGroupRotaBaxterOp B` to
`HopfRB.IsRotaBaxterOp (extendCoalgHom R B)`. -/
instance instIsRotaBaxterOpExtendCoalgHom {B : G → G} [hB : GroupRB.IsGroupRotaBaxterOp B] :
    HopfRB.IsRotaBaxterOp (extendCoalgHom R B) :=
  isRotaBaxterOp_extendCoalgHom hB

/-- Over a nontrivial commutative semiring `R`, `GroupAlgebra.extendCoalgHom R B` is a Hopf
Rota–Baxter operator if and only if `B` is a group Rota–Baxter operator. -/
theorem isRotaBaxterOp_extendCoalgHom_iff [Nontrivial R] (B : G → G) :
    HopfRB.IsRotaBaxterOp (extendCoalgHom R B) ↔ GroupRB.IsGroupRotaBaxterOp B := by
  refine ⟨fun h ↦ ⟨fun g h' ↦ ?_⟩, isRotaBaxterOp_extendCoalgHom⟩
  apply single_left_injective (R := R) one_ne_zero
  have heq := h.map_mul_rotaBaxter (single g (1 : R)) (single h' (1 : R))
  simpa using heq

/-- The extension of the group Rota–Baxter dual `GroupRB.groupDual B` equals the Hopf
Rota–Baxter dual `HopfRB.dualRotaBaxter (extendCoalgHom R B)`. -/
theorem extendCoalgHom_groupDual (B : G → G) :
    extendCoalgHom R (GroupRB.groupDual B) =
      HopfRB.dualRotaBaxter (extendCoalgHom R B) := by
  symm
  refine extendCoalgHom_unique (GroupRB.groupDual B) _ fun g ↦ ?_
  let 𝓡 : Coalgebra.Repr R (single g (1 : R)) Unit :=
    ⟨{()}, fun _ ↦ single g 1, fun _ ↦ single g 1, by
      simp [(isGroupLikeElem_single_one (R := R) (A := R) g).comul_eq_tmul_self]⟩
  rw [HopfRB.dualRotaBaxter_repr (extendCoalgHom R B) 𝓡]
  simp [𝓡]

end ExtendGroupRB

section RestrictAndEquiv

variable {R G : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Group G]

/-- Restrict a coalgebra endomorphism `Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G` over a
commutative ring with connected prime spectrum to its induced map `G → G` on basis elements. -/
noncomputable def restrictGroupMap (Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G) (g : G) : G :=
  TauCeti.MonoidAlgebra.groupLikeEquiv (R := R)
    ⟨Φ (single g 1), HopfRB.map_isGroupLikeElem Φ (isGroupLikeElem_single_one g)⟩

/-- Unfolding formula for `GroupAlgebra.restrictGroupMap`. -/
theorem restrictGroupMap_def (Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G) (g : G) :
    restrictGroupMap Φ g =
      TauCeti.MonoidAlgebra.groupLikeEquiv (R := R)
        ⟨Φ (single g 1), HopfRB.map_isGroupLikeElem Φ (isGroupLikeElem_single_one g)⟩ := rfl

/-- Any coalgebra endomorphism `Φ` of `MonoidAlgebra R G` maps each standard basis element
`single g 1` to `single (restrictGroupMap Φ g) 1` (in particular, `Φ(G) ⊆ G`). -/
@[simp, grind =] theorem single_restrictGroupMap
    (Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G) (g : G) :
    single (restrictGroupMap Φ g) (1 : R) = Φ (single g 1) :=
  ((TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff R
    ⟨Φ (single g 1), HopfRB.map_isGroupLikeElem Φ (isGroupLikeElem_single_one g)⟩
    (restrictGroupMap Φ g)).mp rfl).symm

/-- Every coalgebra endomorphism `Φ` of `MonoidAlgebra R G` over a ring with connected prime
spectrum is the extension of `restrictGroupMap Φ`. -/
@[simp, grind =] theorem extendCoalgHom_restrictGroupMap
    (Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G) :
    extendCoalgHom R (restrictGroupMap Φ) = Φ :=
  (extendCoalgHom_unique (restrictGroupMap Φ) Φ
    fun g ↦ (single_restrictGroupMap Φ g).symm).symm

/-- Restricting the extension `extendCoalgHom R B` recovers `B`. -/
@[simp, grind =] theorem restrictGroupMap_extendCoalgHom (B : G → G) :
    restrictGroupMap (extendCoalgHom R B) = B := by
  funext g
  exact (TauCeti.MonoidAlgebra.groupLikeEquiv_apply_eq_iff R
    ⟨extendCoalgHom R B (single g 1),
      HopfRB.map_isGroupLikeElem (extendCoalgHom R B) (isGroupLikeElem_single_one g)⟩
    (B g)).mpr (extendCoalgHom_single B g 1)

/-- The restriction of a Hopf Rota–Baxter operator on `MonoidAlgebra R G` to `G` is a group
Rota–Baxter operator on `G`. -/
theorem isGroupRotaBaxterOp_restrictGroupMap
    {Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G}
    (hΦ : HopfRB.IsRotaBaxterOp Φ) :
    GroupRB.IsGroupRotaBaxterOp (restrictGroupMap Φ) := by
  let _ : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  rw [← isRotaBaxterOp_extendCoalgHom_iff (R := R), extendCoalgHom_restrictGroupMap]
  exact hΦ

variable (R G) in
/-- Bijective correspondence between group Rota–Baxter operators on `G` and Hopf Rota–Baxter
operators on `MonoidAlgebra R G` over a commutative ring `R` with connected prime spectrum
(in particular over any field or integral domain). -/
noncomputable def rotaBaxterEquiv :
    {B : G → G // GroupRB.IsGroupRotaBaxterOp B} ≃
      {Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G // HopfRB.IsRotaBaxterOp Φ} where
  toFun B := ⟨extendCoalgHom R B.1, isRotaBaxterOp_extendCoalgHom B.2⟩
  invFun Φ := ⟨restrictGroupMap Φ.1, isGroupRotaBaxterOp_restrictGroupMap Φ.2⟩
  left_inv B := Subtype.ext (restrictGroupMap_extendCoalgHom B.1)
  right_inv Φ := Subtype.ext (extendCoalgHom_restrictGroupMap Φ.1)

/-- Forward evaluation of `GroupAlgebra.rotaBaxterEquiv`. -/
@[simp, grind =] theorem rotaBaxterEquiv_apply
    (B : {B : G → G // GroupRB.IsGroupRotaBaxterOp B}) :
    (rotaBaxterEquiv R G B).1 = extendCoalgHom R B.1 := rfl

/-- Inverse evaluation of `GroupAlgebra.rotaBaxterEquiv`. -/
@[simp, grind =] theorem rotaBaxterEquiv_symm_apply
    (Φ : {Φ : MonoidAlgebra R G →ₗc[R] MonoidAlgebra R G // HopfRB.IsRotaBaxterOp Φ}) :
    ((rotaBaxterEquiv R G).symm Φ).1 = restrictGroupMap Φ.1 := rfl

end RestrictAndEquiv

/-! ### §4 Remark: The descendent Hopf algebra of `R[G]` is `R[G_B]` -/

section DescendentGroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Evaluation of `HopfRB.descendentAntipode (extendCoalgHom R B)` on basis elements. -/
@[simp, grind =] theorem descendentAntipode_extendCoalgHom_single (B : G → G) (g : G) (r : R) :
    HopfRB.descendentAntipode (extendCoalgHom R B) (single g r) =
      single ((B g)⁻¹ * g⁻¹ * B g) r := by
  have hsingle : single g r = r • single g (1 : R) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul,
    HopfRB.descendentAntipode_of_isGroupLikeElem (extendCoalgHom R B)
      (isGroupLikeElem_single_one g)]
  simp [smul_single]

variable (R) in
/-- Bialgebra (and Hopf algebra) isomorphism between `MonoidAlgebra R (GroupRB.GroupDescendent B)`
and the descendent Hopf algebra `HopfRB.Descendent (extendCoalgHom R B)`, sending
`single (GroupRB.GroupDescendent.ofDescendent B g) r` to
`HopfRB.Descendent.ofDescendent (single g r)`. -/
noncomputable def descendentBialgEquiv (B : G → G) [GroupRB.IsGroupRotaBaxterOp B] :
    MonoidAlgebra R (GroupRB.GroupDescendent B) ≃ₐc[R]
      HopfRB.Descendent (extendCoalgHom R B) :=
  let eLin : MonoidAlgebra R (GroupRB.GroupDescendent B) ≃ₗ[R]
      HopfRB.Descendent (extendCoalgHom R B) :=
    (mapDomainLinearEquiv R R (GroupRB.GroupDescendent.ofDescendent B).symm).trans
      (HopfRB.Descendent.linearEquiv (extendCoalgHom R B))
  { toLinearEquiv := eLin
    counit_comp := by
      ext x
      simp [eLin]
    map_comp_comul := by
      ext x
      simp [eLin]
    map_mul' := fun x y ↦ by
      change eLin (x * y) = eLin x * eLin y
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
      | single g r =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
        | single h s =>
          apply HopfRB.Descendent.ext
          simp [eLin, GroupRB.GroupDescendent.symm_mul] }

/-- Forward evaluation of `GroupAlgebra.descendentBialgEquiv` on a basis element. -/
@[simp, grind =] theorem descendentBialgEquiv_single (B : G → G)
    [GroupRB.IsGroupRotaBaxterOp B] (g : G) (r : R) :
    descendentBialgEquiv R B (single (GroupRB.GroupDescendent.ofDescendent B g) r) =
      HopfRB.Descendent.ofDescendent (single g r) := by
  change HopfRB.Descendent.ofDescendent
    (mapDomainLinearEquiv R R (GroupRB.GroupDescendent.ofDescendent B).symm
      (single (GroupRB.GroupDescendent.ofDescendent B g) r)) = _
  simp

/-- Inverse evaluation of `GroupAlgebra.descendentBialgEquiv` on
`HopfRB.Descendent.ofDescendent (single g r)`. -/
@[simp, grind =] theorem descendentBialgEquiv_symm_ofDescendent_single (B : G → G)
    [GroupRB.IsGroupRotaBaxterOp B] (g : G) (r : R) :
    (descendentBialgEquiv R B).symm (HopfRB.Descendent.ofDescendent (single g r)) =
      single (GroupRB.GroupDescendent.ofDescendent B g) r := by
  apply (descendentBialgEquiv R B).injective
  change (descendentBialgEquiv R B)
      ((descendentBialgEquiv R B).symm (HopfRB.Descendent.ofDescendent (single g r))) =
    (descendentBialgEquiv R B) (single (GroupRB.GroupDescendent.ofDescendent B g) r)
  rw [BialgEquiv.apply_symm_apply, descendentBialgEquiv_single]

/-- `GroupAlgebra.descendentBialgEquiv` intertwines the antipodes of `R[G_B]` and `(R[G])_B`,
establishing a Hopf algebra isomorphism. -/
theorem descendentBialgEquiv_antipode (B : G → G)
    [GroupRB.IsGroupRotaBaxterOp B] (x : MonoidAlgebra R (GroupRB.GroupDescendent B)) :
    descendentBialgEquiv R B (antipode R x) = antipode R (descendentBialgEquiv R B x) :=
  BialgHomClass.map_antipode (descendentBialgEquiv R B) x

end DescendentGroupAlgebra

/-! ### Subgroup Hopf subalgebras of `R[G]` -/

section SubgroupHopfSubalgebra

variable {R G : Type*} [CommSemiring R] [Group G]

variable (R) in
/-- The subalgebra of `MonoidAlgebra R G` spanned by a subgroup `K ≤ G` (equivalently, the range
of `MonoidAlgebra.mapDomainAlgHom R R K.subtype`). -/
noncomputable def subgroupSubalgebra (K : Subgroup G) : Subalgebra R (MonoidAlgebra R G) :=
  (mapDomainAlgHom R R K.subtype).range

/-- Unfolding formula for `GroupAlgebra.subgroupSubalgebra`. -/
theorem subgroupSubalgebra_def (K : Subgroup G) :
    subgroupSubalgebra R K = (mapDomainAlgHom R R K.subtype).range := rfl

/-- Membership in `subgroupSubalgebra R K` holds for every `single k r` with `k ∈ K`. -/
theorem single_mem_subgroupSubalgebra {K : Subgroup G} {k : G} (hk : k ∈ K) (r : R) :
    single k r ∈ subgroupSubalgebra R K :=
  ⟨single ⟨k, hk⟩ r, mapDomain_single⟩

/-- Equivalence between `MonoidAlgebra R K` and `subgroupSubalgebra R K`. -/
noncomputable def subgroupSubalgebraEquiv (K : Subgroup G) :
    MonoidAlgebra R K ≃ₐ[R] subgroupSubalgebra R K :=
  AlgEquiv.ofInjective (mapDomainAlgHom R R K.subtype)
    (mapDomain_injective Subtype.val_injective)

/-- Forward evaluation of `subgroupSubalgebraEquiv` on `single k r`. -/
@[simp, grind =] theorem coe_subgroupSubalgebraEquiv_single (K : Subgroup G) (k : K) (r : R) :
    ((subgroupSubalgebraEquiv K (single k r) : subgroupSubalgebra R K) : MonoidAlgebra R G) =
      single (k : G) r := by
  change mapDomainAlgHom R R K.subtype (single k r) = single (k : G) r
  exact mapDomain_single

/-- For every subgroup `K ≤ G`, `subgroupSubalgebra R K` is a Hopf subalgebra of
`MonoidAlgebra R G`. -/
theorem isHopfSubalgebra_subgroupSubalgebra (K : Subgroup G) :
    (subgroupSubalgebra R K).IsHopfSubalgebra where
  comul_mem := by
    rintro x ⟨y, rfl⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add] at hy₁ hy₂ ⊢
      exact Submodule.add_mem _ hy₁ hy₂
    | single k r =>
      refine ⟨⟨single (k : G) 1, single_mem_subgroupSubalgebra k.2 1⟩ ⊗ₜ[R]
          ⟨single (k : G) r, single_mem_subgroupSubalgebra k.2 r⟩, ?_⟩
      change single (k : G) 1 ⊗ₜ[R] single (k : G) r =
        comul (R := R) (mapDomainAlgHom R R K.subtype (single k r))
      have hmap : mapDomainAlgHom R R K.subtype (single k r) = single (k : G) r := mapDomain_single
      rw [hmap]
      simp
  antipode_mem := by
    rintro x ⟨y, rfl⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add] at hy₁ hy₂ ⊢
      exact (subgroupSubalgebra R K).add_mem hy₁ hy₂
    | single k r =>
      have hmap : (mapDomainAlgHom R R K.subtype).toRingHom (single k r) = single (k : G) r :=
        mapDomain_single
      rw [hmap, antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]
      exact single_mem_subgroupSubalgebra (K.inv_mem k.2) r

/-- If `G = G₁ * G₂` with `G₁ ⊓ G₂ = ⊥`, then the multiplication map
`subgroupSubalgebra R G₁ ⊗[R] subgroupSubalgebra R G₂ →ₗ[R] MonoidAlgebra R G` is bijective. -/
theorem mul_subgroupSubalgebra_bijective {G₁ G₂ : Subgroup G}
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (hdisj : G₁ ⊓ G₂ = ⊥) :
    Function.Bijective
      (LinearMap.mul' R (MonoidAlgebra R G) ∘ₗ
        TensorProduct.map (subgroupSubalgebra R G₁).val.toLinearMap
          (subgroupSubalgebra R G₂).val.toLinearMap) := by
  classical
  have huniq : ∀ {a₁ b₁ a₂ b₂ : G}, a₁ ∈ G₁ → b₁ ∈ G₁ → a₂ ∈ G₂ → b₂ ∈ G₂ →
      a₁ * a₂ = b₁ * b₂ → a₁ = b₁ ∧ a₂ = b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h
    have hmem : b₁⁻¹ * a₁ ∈ G₁ ⊓ G₂ := by
      refine ⟨G₁.mul_mem (G₁.inv_mem hb₁) ha₁, ?_⟩
      have heq : b₁⁻¹ * a₁ = b₂ * a₂⁻¹ := by
        have h1 : b₁⁻¹ * (a₁ * a₂) * a₂⁻¹ = b₁⁻¹ * (b₁ * b₂) * a₂⁻¹ := by rw [h]
        simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using h1
      rw [heq]
      exact G₂.mul_mem hb₂ (G₂.inv_mem ha₂)
    rw [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    subst hmem
    exact ⟨rfl, mul_left_cancel h⟩
  let eG : G₁ × G₂ ≃ G :=
    Equiv.ofBijective (fun p : G₁ × G₂ ↦ (p.1 : G) * (p.2 : G))
      ⟨fun p q hpq ↦ by
        obtain ⟨h1, h2⟩ := huniq p.1.2 q.1.2 p.2.2 q.2.2 hpq
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2),
       fun g ↦ by
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hfac g
        exact ⟨(⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩), rfl⟩⟩
  let e : subgroupSubalgebra R G₁ ⊗[R] subgroupSubalgebra R G₂ ≃ₗ[R] MonoidAlgebra R G :=
    ((TensorProduct.congr (subgroupSubalgebraEquiv G₁).symm.toLinearEquiv
        (subgroupSubalgebraEquiv G₂).symm.toLinearEquiv).trans
      (MonoidAlgebra.tensorEquiv (M := G₁) (N := G₂) R)).trans
      (mapDomainLinearEquiv R R eG)
  have he : e.toLinearMap =
      LinearMap.mul' R (MonoidAlgebra R G) ∘ₗ
        TensorProduct.map (subgroupSubalgebra R G₁).val.toLinearMap
          (subgroupSubalgebra R G₂).val.toLinearMap := by
    apply TensorProduct.ext'
    intro x₁ x₂
    obtain ⟨y₁, rfl⟩ := (subgroupSubalgebraEquiv G₁).surjective x₁
    obtain ⟨y₂, rfl⟩ := (subgroupSubalgebraEquiv G₂).surjective x₂
    induction y₁ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ b₁ ha₁ hb₁ =>
      simp only [map_add, TensorProduct.add_tmul, ha₁, hb₁]
    | single g₁ r₁ =>
      induction y₂ using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a₂ b₂ ha₂ hb₂ =>
        simp only [map_add, TensorProduct.tmul_add, ha₂, hb₂]
      | single g₂ r₂ =>
        change e (subgroupSubalgebraEquiv G₁ (single g₁ r₁) ⊗ₜ[R]
          subgroupSubalgebraEquiv G₂ (single g₂ r₂)) =
          ((subgroupSubalgebraEquiv G₁ (single g₁ r₁) : subgroupSubalgebra R G₁) :
            MonoidAlgebra R G) *
          ((subgroupSubalgebraEquiv G₂ (single g₂ r₂) : subgroupSubalgebra R G₂) :
            MonoidAlgebra R G)
        simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_apply_apply, tensorEquiv_single_tmul_single,
          mapDomainLinearEquiv_single, coe_subgroupSubalgebraEquiv_single, single_mul_single]
        rfl
  rw [← he]
  exact e.bijective

end SubgroupHopfSubalgebra

/-! ### §2 Remarks: Positive non-vacuity and negative left-factor witnesses on `S₃` -/

section S3Witnesses

/-- The 3-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def s3Cycle : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 3)`. -/
def s3Swap : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1

/-- The cyclic subgroup `G₁ = ⟨(0 1 2)⟩ ≤ Equiv.Perm (Fin 3)` of order 3. -/
def s3CycleSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers s3Cycle

/-- The order-2 subgroup `G₂ = ⟨(0 1)⟩ ≤ Equiv.Perm (Fin 3)`. -/
def s3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers s3Swap

private lemma s3Cycle_pow_three : s3Cycle ^ (3 : ℕ) = 1 := by decide
private lemma s3Swap_sq : s3Swap ^ (2 : ℕ) = 1 := by decide
private lemma s3Cycle_ne_one : s3Cycle ≠ 1 := by decide
private lemma s3Cycle_sq_ne_one : s3Cycle ^ (2 : ℕ) ≠ 1 := by decide
private lemma s3Swap_ne_one : s3Swap ≠ 1 := by decide

/-- `Equiv.Perm (Fin 3)` is non-abelian: `s3Cycle` and `s3Swap` do not commute. -/
theorem s3Cycle_mul_s3Swap_ne : s3Cycle * s3Swap ≠ s3Swap * s3Cycle := by decide

private lemma mem_s3CycleSubgroup_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ s3CycleSubgroup ↔ g = 1 ∨ g = s3Cycle ∨ g = s3Cycle ^ (2 : ℕ) := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hpow : s3Cycle ^ n = s3Cycle ^ (n % 3) := by
      have hdiv : n = 3 * (n / 3) + n % 3 := (Int.mul_ediv_add_emod n 3).symm
      conv_lhs => rw [hdiv, zpow_add, zpow_mul]
      have h3 : s3Cycle ^ (3 : ℤ) = 1 := s3Cycle_pow_three
      rw [h3, one_zpow, one_mul]
    rw [hpow]
    rcases hmod with h | h | h <;> rw [h]
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (Or.inl (zpow_one _))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact s3CycleSubgroup.one_mem
    · exact Subgroup.mem_zpowers s3Cycle
    · exact s3CycleSubgroup.pow_mem (Subgroup.mem_zpowers s3Cycle) 2

private lemma mem_s3SwapSubgroup_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ s3SwapSubgroup ↔ g = 1 ∨ g = s3Swap := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hpow : s3Swap ^ n = s3Swap ^ (n % 2) := by
      have hdiv : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
      conv_lhs => rw [hdiv, zpow_add, zpow_mul]
      have h2 : s3Swap ^ (2 : ℤ) = 1 := s3Swap_sq
      rw [h2, one_zpow, one_mul]
    rw [hpow]
    rcases hmod with h | h <;> rw [h]
    · exact Or.inl (zpow_zero _)
    · exact Or.inr (zpow_one _)
  · rintro (rfl | rfl)
    · exact s3SwapSubgroup.one_mem
    · exact Subgroup.mem_zpowers s3Swap

/-- Every element of `Equiv.Perm (Fin 3)` factors as `g₁ * g₂` with `g₁ ∈ s3CycleSubgroup` and
`g₂ ∈ s3SwapSubgroup`. -/
theorem s3_mul_factorization :
    ∀ g : Equiv.Perm (Fin 3), ∃ g₁ ∈ s3CycleSubgroup, ∃ g₂ ∈ s3SwapSubgroup, g = g₁ * g₂ := by
  have hdec : ∀ g : Equiv.Perm (Fin 3),
      ∃ g₁ : Equiv.Perm (Fin 3), (g₁ = 1 ∨ g₁ = s3Cycle ∨ g₁ = s3Cycle ^ (2 : ℕ)) ∧
        ∃ g₂ : Equiv.Perm (Fin 3), (g₂ = 1 ∨ g₂ = s3Swap) ∧ g = g₁ * g₂ := by decide
  intro g
  obtain ⟨g₁, hg₁, g₂, hg₂, hEq⟩ := hdec g
  exact ⟨g₁, (mem_s3CycleSubgroup_iff g₁).mpr hg₁, g₂, (mem_s3SwapSubgroup_iff g₂).mpr hg₂, hEq⟩

/-- The subgroups `s3CycleSubgroup` and `s3SwapSubgroup` of `Equiv.Perm (Fin 3)` intersect
trivially. -/
theorem s3_inf_eq_bot : s3CycleSubgroup ⊓ s3SwapSubgroup = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨hg₁, hg₂⟩
  change g ∈ s3CycleSubgroup at hg₁
  change g ∈ s3SwapSubgroup at hg₂
  rw [mem_s3CycleSubgroup_iff] at hg₁
  rw [mem_s3SwapSubgroup_iff] at hg₂
  have hne1 : s3Cycle ≠ s3Swap := by decide
  have hne2 : s3Cycle ^ (2 : ℕ) ≠ s3Swap := by decide
  rcases hg₁ with rfl | rfl | rfl <;> rcases hg₂ with h | h
  · exact Subgroup.mem_bot.mpr rfl
  · exact absurd h.symm s3Swap_ne_one
  · exact absurd h s3Cycle_ne_one
  · exact absurd h hne1
  · exact absurd h s3Cycle_sq_ne_one
  · exact absurd h hne2

/-- The right-factor inverse projection `g₁ * g₂ ↦ g₂⁻¹` on `Equiv.Perm (Fin 3)`. -/
noncomputable def s3RightFactorProj : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) :=
  GroupRB.groupMulFactorProj s3CycleSubgroup s3SwapSubgroup s3_mul_factorization

/-- The right-factor inverse projection on `S₃` is a group Rota–Baxter operator. -/
instance instIsGroupRotaBaxterOpS3RightFactorProj :
    GroupRB.IsGroupRotaBaxterOp s3RightFactorProj :=
  GroupRB.IsGroupRotaBaxterOp.of_mul_factorization s3CycleSubgroup s3SwapSubgroup
    s3_mul_factorization s3_inf_eq_bot

/-- The left-factor inverse projection `g₁ * g₂ ↦ g₁⁻¹` on `Equiv.Perm (Fin 3)` with respect to
the factorization `S₃ = s3CycleSubgroup * s3SwapSubgroup`. -/
noncomputable def s3LeftFactorProj (g : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  ((s3_mul_factorization g).choose)⁻¹

private lemma s3LeftFactorProj_mul {g₁ g₂ : Equiv.Perm (Fin 3)}
    (hg₁ : g₁ ∈ s3CycleSubgroup) (hg₂ : g₂ ∈ s3SwapSubgroup) :
    s3LeftFactorProj (g₁ * g₂) = g₁⁻¹ := by
  have hspec := (s3_mul_factorization (g₁ * g₂)).choose_spec
  have hspec2 := hspec.2.choose_spec
  have hmem : g₁⁻¹ * (s3_mul_factorization (g₁ * g₂)).choose ∈
      s3CycleSubgroup ⊓ s3SwapSubgroup := by
    refine ⟨s3CycleSubgroup.mul_mem (s3CycleSubgroup.inv_mem hg₁) hspec.1, ?_⟩
    have heq : g₁⁻¹ * (s3_mul_factorization (g₁ * g₂)).choose =
        g₂ * (hspec.2.choose)⁻¹ := by
      have h1 := congrArg (fun x ↦ g₁⁻¹ * x * (hspec.2.choose)⁻¹) hspec2.2.symm
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using h1
    rw [heq]
    exact s3SwapSubgroup.mul_mem hg₂ (s3SwapSubgroup.inv_mem hspec2.1)
  rw [s3_inf_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact congrArg Inv.inv hmem.symm

/-- The left-factor inverse projection `g₁ * g₂ ↦ g₁⁻¹` on `Equiv.Perm (Fin 3)` is **not** a
group Rota–Baxter operator (refuting the left-factor analogue of subgroup-factorization RB
operators). -/
theorem s3LeftFactorProj_not_isGroupRotaBaxterOp :
    ¬ GroupRB.IsGroupRotaBaxterOp s3LeftFactorProj := by
  intro hRB
  have h := hRB.map_mul_rotaBaxter s3Swap s3Cycle
  have h1 : s3LeftFactorProj s3Swap = 1 := by
    have := s3LeftFactorProj_mul s3CycleSubgroup.one_mem (Subgroup.mem_zpowers s3Swap)
    simpa using this
  have h2 : s3LeftFactorProj s3Cycle = s3Cycle⁻¹ := by
    have := s3LeftFactorProj_mul (Subgroup.mem_zpowers s3Cycle) s3SwapSubgroup.one_mem
    simpa using this
  have hrel : s3Swap * s3Cycle = s3Cycle ^ (2 : ℕ) * s3Swap := by decide
  have h3 : s3LeftFactorProj (s3Swap * s3Cycle) = (s3Cycle ^ (2 : ℕ))⁻¹ := by
    rw [hrel]
    exact s3LeftFactorProj_mul (s3CycleSubgroup.pow_mem (Subgroup.mem_zpowers s3Cycle) 2)
      (Subgroup.mem_zpowers s3Swap)
  rw [h1, h2, one_mul, mul_one, inv_one, mul_one, h3] at h
  have hne : s3Cycle⁻¹ ≠ (s3Cycle ^ (2 : ℕ))⁻¹ := by decide
  exact hne h

/-- The right-factor Hopf Rota–Baxter operator on `ℚ[S₃]` obtained via
`HopfRB.rotaBaxterOfHopfSubalgebraMul` from `S₃ = s3CycleSubgroup * s3SwapSubgroup`. -/
noncomputable def s3RightFactorHopfOp :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗc[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  HopfRB.rotaBaxterOfHopfSubalgebraMul
    (isHopfSubalgebra_subgroupSubalgebra (R := ℚ) s3CycleSubgroup)
    (isHopfSubalgebra_subgroupSubalgebra (R := ℚ) s3SwapSubgroup)
    (mul_subgroupSubalgebra_bijective (R := ℚ) s3_mul_factorization s3_inf_eq_bot)

/-- `s3RightFactorHopfOp` equals the coalgebra extension `extendCoalgHom ℚ s3RightFactorProj`. -/
theorem s3RightFactorHopfOp_eq_extendCoalgHom :
    s3RightFactorHopfOp = extendCoalgHom ℚ s3RightFactorProj := by
  refine extendCoalgHom_unique s3RightFactorProj s3RightFactorHopfOp fun g ↦ ?_
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := s3_mul_factorization g
  have hmul : single (g₁ * g₂) (1 : ℚ) =
      ((⟨single g₁ 1, single_mem_subgroupSubalgebra hg₁ 1⟩ :
          subgroupSubalgebra ℚ s3CycleSubgroup) : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) *
        ((⟨single g₂ 1, single_mem_subgroupSubalgebra hg₂ 1⟩ :
          subgroupSubalgebra ℚ s3SwapSubgroup) : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
    simp
  rw [hmul, s3RightFactorHopfOp, HopfRB.rotaBaxterOfHopfSubalgebraMul_mul]
  simp [s3RightFactorProj, GroupRB.groupMulFactorProj_mul s3_mul_factorization s3_inf_eq_bot
    hg₁ hg₂]

/-- `s3RightFactorHopfOp` is a Hopf Rota–Baxter operator on the non-commutative cocommutative Hopf
algebra `ℚ[S₃]` (joint non-vacuity witness). -/
instance instIsRotaBaxterOpS3RightFactorHopfOp :
    HopfRB.IsRotaBaxterOp s3RightFactorHopfOp :=
  HopfRB.isRotaBaxterOp_rotaBaxterOfHopfSubalgebraMul
    (isHopfSubalgebra_subgroupSubalgebra (R := ℚ) s3CycleSubgroup)
    (isHopfSubalgebra_subgroupSubalgebra (R := ℚ) s3SwapSubgroup)
    (mul_subgroupSubalgebra_bijective (R := ℚ) s3_mul_factorization s3_inf_eq_bot)

/-- Restricting `s3RightFactorHopfOp` back to `S₃` via `rotaBaxterEquiv.symm` recovers
`s3RightFactorProj`. -/
theorem rotaBaxterEquiv_symm_s3RightFactorHopfOp :
    ((rotaBaxterEquiv ℚ (Equiv.Perm (Fin 3))).symm
      ⟨s3RightFactorHopfOp, instIsRotaBaxterOpS3RightFactorHopfOp⟩).1 = s3RightFactorProj := by
  change restrictGroupMap s3RightFactorHopfOp = s3RightFactorProj
  rw [s3RightFactorHopfOp_eq_extendCoalgHom, restrictGroupMap_extendCoalgHom]

/-- `s3RightFactorHopfOp` is nontrivial: it is distinct from the identity coalgebra endomorphism. -/
theorem s3RightFactorHopfOp_ne_id :
    s3RightFactorHopfOp ≠ CoalgHom.id ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  intro heq
  have h := CoalgHom.congr_fun heq (single s3Cycle (1 : ℚ))
  rw [s3RightFactorHopfOp_eq_extendCoalgHom, extendCoalgHom_single, CoalgHom.id_apply] at h
  have hproj : s3RightFactorProj s3Cycle = 1 := by
    have := GroupRB.groupMulFactorProj_mul s3_mul_factorization s3_inf_eq_bot
      (Subgroup.mem_zpowers s3Cycle) s3SwapSubgroup.one_mem
    simpa [s3RightFactorProj] using this
  rw [hproj] at h
  exact s3Cycle_ne_one (single_left_injective (R := ℚ) one_ne_zero h).symm

/-- `s3RightFactorHopfOp` is nontrivial: it is distinct from the antipode on `ℚ[S₃]`. -/
theorem s3RightFactorHopfOp_ne_antipode :
    s3RightFactorHopfOp ≠
      (HopfAlgebra.antipodeCoalgEquivOfIsCocomm ℚ
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).toCoalgHom := by
  intro heq
  have h := CoalgHom.congr_fun heq (single s3Cycle (1 : ℚ))
  rw [s3RightFactorHopfOp_eq_extendCoalgHom, extendCoalgHom_single] at h
  have hproj : s3RightFactorProj s3Cycle = 1 := by
    have := GroupRB.groupMulFactorProj_mul s3_mul_factorization s3_inf_eq_bot
      (Subgroup.mem_zpowers s3Cycle) s3SwapSubgroup.one_mem
    simpa [s3RightFactorProj] using this
  rw [hproj] at h
  change single (1 : Equiv.Perm (Fin 3)) (1 : ℚ) = antipode ℚ (single s3Cycle (1 : ℚ)) at h
  simp only [antipode_single, antipode_one] at h
  have hinv := single_left_injective (R := ℚ) one_ne_zero h
  exact s3Cycle_ne_one (inv_eq_one.mp hinv.symm)

/-- The left-factor coalgebra endomorphism `h₁ * h₂ ↦ S(h₁) * ε(h₂)` on `ℚ[S₃]` induced by the
Hopf subalgebra factorization `ℚ[S₃] ≅ ℚ[G₁] ⊗ ℚ[G₂]`. -/
noncomputable def s3LeftFactorHopfOp :
    MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗc[ℚ] MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) :=
  extendCoalgHom ℚ s3LeftFactorProj

/-- On any product `h₁ * h₂` with `h₁ ∈ subgroupSubalgebra ℚ s3CycleSubgroup` and
`h₂ ∈ subgroupSubalgebra ℚ s3SwapSubgroup`, `s3LeftFactorHopfOp` evaluates to
`counit h₂ • antipode ℚ h₁`. -/
theorem s3LeftFactorHopfOp_mul
    (h₁ : subgroupSubalgebra ℚ s3CycleSubgroup)
    (h₂ : subgroupSubalgebra ℚ s3SwapSubgroup) :
    s3LeftFactorHopfOp ((h₁ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) *
      (h₂ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) =
      counit (R := ℚ) (h₂ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) •
        antipode ℚ (h₁ : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  rcases h₁ with ⟨_, ⟨y₁, rfl⟩⟩
  rcases h₂ with ⟨_, ⟨y₂, rfl⟩⟩
  induction y₁ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ b₁ ha₁ hb₁ =>
    simp only [map_add, add_mul, smul_add, ha₁, hb₁]
  | single g₁ r₁ =>
    induction y₂ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₂ b₂ ha₂ hb₂ =>
      simp only [map_add, mul_add, add_smul, ha₂, hb₂]
    | single g₂ r₂ =>
      have hm₁ : mapDomainAlgHom ℚ ℚ s3CycleSubgroup.subtype (single g₁ r₁) =
          single (g₁ : Equiv.Perm (Fin 3)) r₁ := mapDomain_single
      have hm₂ : mapDomainAlgHom ℚ ℚ s3SwapSubgroup.subtype (single g₂ r₂) =
          single (g₂ : Equiv.Perm (Fin 3)) r₂ := mapDomain_single
      change s3LeftFactorHopfOp
          (mapDomainAlgHom ℚ ℚ s3CycleSubgroup.subtype (single g₁ r₁) *
            mapDomainAlgHom ℚ ℚ s3SwapSubgroup.subtype (single g₂ r₂)) =
        counit (R := ℚ) (mapDomainAlgHom ℚ ℚ s3SwapSubgroup.subtype (single g₂ r₂)) •
          antipode ℚ (mapDomainAlgHom ℚ ℚ s3CycleSubgroup.subtype (single g₁ r₁))
      rw [hm₁, hm₂, single_mul_single, s3LeftFactorHopfOp, extendCoalgHom_single,
        s3LeftFactorProj_mul g₁.2 g₂.2]
      simp [smul_single, mul_comm]

/-- The left-factor map `h₁ * h₂ ↦ S(h₁) * ε(h₂)` on `ℚ[S₃]` is a coalgebra endomorphism that is
**not** a Hopf Rota–Baxter operator. -/
theorem s3LeftFactorHopfOp_not_isRotaBaxterOp :
    ¬ HopfRB.IsRotaBaxterOp s3LeftFactorHopfOp := by
  rw [s3LeftFactorHopfOp, isRotaBaxterOp_extendCoalgHom_iff]
  exact s3LeftFactorProj_not_isGroupRotaBaxterOp

end S3Witnesses

end Papers.arxiv_2011_14390.GroupAlgebra
