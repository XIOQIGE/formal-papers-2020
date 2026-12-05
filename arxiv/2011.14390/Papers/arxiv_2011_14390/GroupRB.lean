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

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic
public import Papers.arxiv_2011_14390.Defs

import Mathlib.Tactic.Group

/-!
# Lie and Group Rota–Baxter Operators and the Convolution Group

This module formalizes the associative, Lie, and group Rota–Baxter preliminaries together with the
convolution group on cocommutative coalgebra homomorphisms used in Maxim Goncharov's
*Rota-Baxter operators on cocommutative Hopf algebras* (`arXiv:2011.14390`):

- Weight scaling for associative and Lie Rota–Baxter operators (`LieRB.isRotaBaxterOp_smul`,
  `LieRB.isLieRotaBaxterOp_smul`), the involutive dual `-P - LinearMap.id` of a weight-1 Lie
  Rota–Baxter operator (`LieRB.isLieRotaBaxterOp_dual`), and the complementary Lie subalgebra
  splitting construction (`LieRB.isLieRotaBaxterOp_of_isCompl`).
- Group Rota–Baxter operator identities: identity preservation
  (`GroupRB.IsGroupRotaBaxterOp.map_one`), involutivity and closure under the dual operator
  (`GroupRB.groupDual_groupDual`, `GroupRB.IsGroupRotaBaxterOp.groupDual`), the subgroup
  factorization construction (`GroupRB.groupMulFactorProj`,
  `GroupRB.IsGroupRotaBaxterOp.of_mul_factorization`), and the descendent group structure
  (`GroupRB.GroupDescendent.instGroup`, `GroupRB.GroupDescendent.toTargetMonoidHom`,
  `GroupRB.GroupDescendent.isGroupRotaBaxterOp`).
- The scoped convolution group structure `Group (WithConv (C →ₗc[R] H))` on coalgebra homomorphisms
  from a cocommutative coalgebra into a cocommutative Hopf algebra (`ConvGroup.convOne`,
  `ConvGroup.convMul`, `ConvGroup.convMonoid`, `ConvGroup.convInv`, `ConvGroup.convGroup`).

## Main declarations

- `Papers.arxiv_2011_14390.LieRB.isRotaBaxterOp_smul`,
  `Papers.arxiv_2011_14390.LieRB.isLieRotaBaxterOp_smul`,
  `Papers.arxiv_2011_14390.LieRB.isLieRotaBaxterOp_dual`,
  `Papers.arxiv_2011_14390.LieRB.isLieRotaBaxterOp_of_isCompl`.
- `Papers.arxiv_2011_14390.GroupRB.IsGroupRotaBaxterOp.map_one`,
  `Papers.arxiv_2011_14390.GroupRB.groupDual_groupDual`,
  `Papers.arxiv_2011_14390.GroupRB.IsGroupRotaBaxterOp.groupDual`,
  `Papers.arxiv_2011_14390.GroupRB.groupMulFactorProj`,
  `Papers.arxiv_2011_14390.GroupRB.IsGroupRotaBaxterOp.of_mul_factorization`,
  `Papers.arxiv_2011_14390.GroupRB.GroupDescendent.instGroup`,
  `Papers.arxiv_2011_14390.GroupRB.GroupDescendent.toTargetMonoidHom`,
  `Papers.arxiv_2011_14390.GroupRB.GroupDescendent.isGroupRotaBaxterOp`.
- `Papers.arxiv_2011_14390.ConvGroup.convOne`, `Papers.arxiv_2011_14390.ConvGroup.convMul`,
  `Papers.arxiv_2011_14390.ConvGroup.convMonoid`, `Papers.arxiv_2011_14390.ConvGroup.convInv`,
  `Papers.arxiv_2011_14390.ConvGroup.convGroup`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §1  (lines 50–55):
  `LieRB.isRotaBaxterOp_smul`, `LieRB.isLieRotaBaxterOp_smul`.
- `main.tex` (`arXiv:2011.14390`), §1 & §2 (lines 79–84, 150, 184):
  `LieRB.isLieRotaBaxterOp_dual`, `LieRB.isLieRotaBaxterOp_of_isCompl`,
  `GroupRB.IsGroupRotaBaxterOp.map_one`, `GroupRB.groupDual_groupDual`,
  `GroupRB.IsGroupRotaBaxterOp.groupDual`, `GroupRB.groupMulFactorProj`,
  `GroupRB.IsGroupRotaBaxterOp.of_mul_factorization`.
- `main.tex` (`arXiv:2011.14390`), §4 Statement 1 (lines 435–439):
  `GroupRB.GroupDescendent.instGroup`, `GroupRB.GroupDescendent.toTargetMonoidHom`,
  `GroupRB.GroupDescendent.isGroupRotaBaxterOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390

/-! ### 1. Scaling, duality, and complementary splittings for associative and Lie RB operators -/

namespace LieRB

/-- Scaling an associative Rota–Baxter operator `P` of weight `wt` by `α : R` yields an associative
Rota–Baxter operator of weight `α * wt`. -/
theorem isRotaBaxterOp_smul {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {wt : R} {P : A →ₗ[R] A}
    (hP : RotaBaxter.IsRotaBaxterOp wt P) (α : R) :
    RotaBaxter.IsRotaBaxterOp (α * wt) (α • P) where
  map_mul_rotaBaxter x y := by
    simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      ← smul_add, hP.map_mul_rotaBaxter, smul_smul]
    rw [smul_add, smul_smul, mul_right_comm α α wt]

/-- Scaling a Lie Rota–Baxter operator `P` of weight `wt` by `α : R` yields a Lie Rota–Baxter
operator of weight `α * wt`. -/
theorem isLieRotaBaxterOp_smul {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {wt : R} {P : L →ₗ[R] L} (hP : RotaBaxter.IsLieRotaBaxterOp wt P) (α : R) :
    RotaBaxter.IsLieRotaBaxterOp (α * wt) (α • P) where
  map_lie_rotaBaxter x y := by
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, map_add, map_smul,
      ← smul_add, hP.map_lie_rotaBaxter, smul_smul]
    rw [smul_add, smul_smul, mul_right_comm α α wt]

/-- If `P` is a Lie Rota–Baxter operator of weight `1`, then `-P - LinearMap.id` is also a Lie
Rota–Baxter operator of weight `1`. -/
theorem isLieRotaBaxterOp_dual {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {P : L →ₗ[R] L} (hP : RotaBaxter.IsLieRotaBaxterOp (1 : R) P) :
    RotaBaxter.IsLieRotaBaxterOp (1 : R) (-P - LinearMap.id) where
  map_lie_rotaBaxter x y := by
    have h := hP.map_lie_rotaBaxter x y
    simp only [one_smul, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply,
      sub_lie, lie_sub, neg_lie, lie_neg, map_sub, map_add, map_neg] at h ⊢
    rw [h]
    abel

/-- If a Lie algebra `L` decomposes as a direct sum of two Lie subalgebras `g₁` and `g₂`, then the
negative projection onto `g₂` along `g₁` (`x₁ + x₂ ↦ -x₂`) is a Lie Rota–Baxter operator of
weight `1`. -/
theorem isLieRotaBaxterOp_of_isCompl {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (g₁ g₂ : LieSubalgebra R L) (h : IsCompl g₁.toSubmodule g₂.toSubmodule) :
    RotaBaxter.IsLieRotaBaxterOp (1 : R) (-(g₂.toSubmodule.projection g₁.toSubmodule h.symm)) where
  map_lie_rotaBaxter x y := by
    let p₁ := g₁.toSubmodule.projection g₂.toSubmodule h
    let p₂ := g₂.toSubmodule.projection g₁.toSubmodule h.symm
    have hsum : ∀ z : L, p₁ z + p₂ z = z := Submodule.projection_add_projection_eq_self h
    have hp₁ : ∀ z : L, p₁ z ∈ g₁ := fun z ↦ by
      have : p₁ z ∈ LinearMap.range p₁ := LinearMap.mem_range_self p₁ z
      rwa [Submodule.range_projection] at this
    have hp₂ : ∀ z : L, p₂ z ∈ g₂ := fun z ↦ by
      have : p₂ z ∈ LinearMap.range p₂ := LinearMap.mem_range_self p₂ z
      rwa [Submodule.range_projection] at this
    have hp₂_left : ∀ z ∈ g₁, p₂ z = 0 := fun z hz ↦
      Submodule.projection_apply_of_mem_right h.symm hz
    have hp₂_right : ∀ z ∈ g₂, p₂ z = z := fun z hz ↦
      Submodule.projection_apply_of_mem_left h.symm hz
    have hlie : ⁅-p₂ x, y⁆ + ⁅x, -p₂ y⁆ + (1 : R) • ⁅x, y⁆ = ⁅p₁ x, p₁ y⁆ - ⁅p₂ x, p₂ y⁆ := by
      calc ⁅-p₂ x, y⁆ + ⁅x, -p₂ y⁆ + (1 : R) • ⁅x, y⁆
        _ = ⁅-p₂ x, p₁ y + p₂ y⁆ + ⁅p₁ x + p₂ x, -p₂ y⁆ + ⁅p₁ x + p₂ x, p₁ y + p₂ y⁆ := by
            rw [one_smul, hsum x, hsum y]
        _ = ⁅p₁ x, p₁ y⁆ - ⁅p₂ x, p₂ y⁆ := by
            simp only [add_lie, lie_add, neg_lie, lie_neg]
            abel
    change ⁅-p₂ x, -p₂ y⁆ = -p₂ (⁅-p₂ x, y⁆ + ⁅x, -p₂ y⁆ + (1 : R) • ⁅x, y⁆)
    rw [hlie, map_sub, hp₂_left _ (g₁.lie_mem (hp₁ x) (hp₁ y)),
      hp₂_right _ (g₂.lie_mem (hp₂ x) (hp₂ y)), neg_lie, lie_neg, neg_neg, zero_sub, neg_neg]

end LieRB

/-! ### 2. Rota–Baxter groups, duality, subgroup factorizations, and descendent groups -/

namespace GroupRB

/-- Every group Rota–Baxter operator preserves the identity element `1`. -/
theorem IsGroupRotaBaxterOp.map_one {G : Type*} [Group G] {B : G → G}
    (hB : IsGroupRotaBaxterOp B) : B 1 = 1 := by
  have h := hB.map_mul_rotaBaxter 1 1
  simp only [one_mul, mul_one, mul_inv_cancel] at h
  exact mul_left_cancel (h.trans (mul_one (B 1)).symm)

/-- Taking the group Rota–Baxter dual twice recovers the original map. -/
@[simp, grind =] theorem groupDual_groupDual {G : Type*} [Group G] (B : G → G) :
    groupDual (groupDual B) = B := by
  funext g
  simp [groupDual_apply]

/-- The dual `GroupRB.groupDual B` of a group Rota–Baxter operator `B` is again a group
Rota–Baxter operator. -/
theorem IsGroupRotaBaxterOp.groupDual {G : Type*} [Group G] {B : G → G}
    (hB : IsGroupRotaBaxterOp B) : IsGroupRotaBaxterOp (GroupRB.groupDual B) where
  map_mul_rotaBaxter g h := by
    let Bt := GroupRB.groupDual B
    have h1 := hB.map_mul_rotaBaxter g⁻¹ h⁻¹
    have h2 : (g * Bt g * h * (Bt g)⁻¹)⁻¹ = g⁻¹ * B g⁻¹ * h⁻¹ * (B g⁻¹)⁻¹ := by
      simp only [Bt, groupDual_apply]; group
    change Bt g * Bt h = (g * Bt g * h * (Bt g)⁻¹)⁻¹ * B (g * Bt g * h * (Bt g)⁻¹)⁻¹
    rw [h2, ← h1]
    simp only [Bt, groupDual_apply]; group

/-- Given subgroups `G₁, G₂ ≤ G` with unique factorization `G = G₁ * G₂` and `G₁ ⊓ G₂ = ⊥`,
`groupMulFactorProj G₁ G₂ hfac g` is the unique `g₂⁻¹` where `g = g₁ * g₂` with `g₁ ∈ G₁`,
`g₂ ∈ G₂`. -/
noncomputable def groupMulFactorProj {G : Type*} [Group G] (G₁ G₂ : Subgroup G)
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (g : G) : G :=
  ((hfac g).choose_spec.2.choose)⁻¹

/-- Unfolding formula for `GroupRB.groupMulFactorProj`. -/
theorem groupMulFactorProj_def {G : Type*} [Group G] (G₁ G₂ : Subgroup G)
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (g : G) :
    groupMulFactorProj G₁ G₂ hfac g = ((hfac g).choose_spec.2.choose)⁻¹ := rfl

private lemma groupMulFactor_unique {G : Type*} [Group G] {G₁ G₂ : Subgroup G}
    (hdisj : G₁ ⊓ G₂ = ⊥) {a₁ b₁ a₂ b₂ : G} (ha₁ : a₁ ∈ G₁) (hb₁ : b₁ ∈ G₁)
    (ha₂ : a₂ ∈ G₂) (hb₂ : b₂ ∈ G₂) (h : a₁ * a₂ = b₁ * b₂) : a₁ = b₁ ∧ a₂ = b₂ := by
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

/-- On a product `g₁ * g₂` with `g₁ ∈ G₁` and `g₂ ∈ G₂`, `groupMulFactorProj` evaluates to
`g₂⁻¹`. -/
@[simp, grind =] theorem groupMulFactorProj_mul {G : Type*} [Group G] {G₁ G₂ : Subgroup G}
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (hdisj : G₁ ⊓ G₂ = ⊥)
    {g₁ g₂ : G} (hg₁ : g₁ ∈ G₁) (hg₂ : g₂ ∈ G₂) :
    groupMulFactorProj G₁ G₂ hfac (g₁ * g₂) = g₂⁻¹ := by
  have hspec := (hfac (g₁ * g₂)).choose_spec
  have hspec2 := hspec.2.choose_spec
  have huniq := groupMulFactor_unique hdisj hspec.1 hg₁ hspec2.1 hg₂ hspec2.2.symm
  rw [groupMulFactorProj_def, huniq.2]

/-- Uniqueness of the factorization projection: any map sending `g₁ * g₂ ↦ g₂⁻¹` equals
`groupMulFactorProj G₁ G₂ hfac`. -/
theorem groupMulFactorProj_unique {G : Type*} [Group G] {G₁ G₂ : Subgroup G}
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (hdisj : G₁ ⊓ G₂ = ⊥)
    {B : G → G} (hB : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₂, B (g₁ * g₂) = g₂⁻¹) :
    B = groupMulFactorProj G₁ G₂ hfac := by
  funext g
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hfac g
  rw [hB g₁ hg₁ g₂ hg₂, groupMulFactorProj_mul hfac hdisj hg₁ hg₂]

/-- If `G = G₁ * G₂` with `G₁ ⊓ G₂ = ⊥`, then the unique map `B : G → G` sending `g₁ * g₂ ↦ g₂⁻¹`
is a group Rota–Baxter operator on `G`. -/
theorem IsGroupRotaBaxterOp.of_mul_factorization {G : Type*} [Group G] (G₁ G₂ : Subgroup G)
    (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂) (hdisj : G₁ ⊓ G₂ = ⊥) :
    IsGroupRotaBaxterOp (groupMulFactorProj G₁ G₂ hfac) where
  map_mul_rotaBaxter g h := by
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hfac g
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := hfac h
    rw [groupMulFactorProj_mul hfac hdisj hg₁ hg₂, groupMulFactorProj_mul hfac hdisj hh₁ hh₂]
    have hprod : g₁ * g₂ * g₂⁻¹ * (h₁ * h₂) * (g₂⁻¹)⁻¹ = (g₁ * h₁) * (h₂ * g₂) := by group
    rw [hprod, groupMulFactorProj_mul hfac hdisj (G₁.mul_mem hg₁ hh₁) (G₂.mul_mem hh₂ hg₂),
      mul_inv_rev]

namespace GroupDescendent

section GroupStruct
variable {G : Type*} [Group G] {B : G → G}

private lemma map_descendent_inv [hB : IsGroupRotaBaxterOp B] (g : G) :
    B ((B g)⁻¹ * g⁻¹ * B g) = (B g)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by
    rw [hB.map_mul_rotaBaxter]
    have heq : g * B g * ((B g)⁻¹ * g⁻¹ * B g) * (B g)⁻¹ = 1 := by group
    rw [heq, hB.map_one]

/-- For any group Rota–Baxter operator `B` on `G`, `GroupDescendent B` is a group with product
`g * B g * h * (B g)⁻¹` and inverse `(B g)⁻¹ * g⁻¹ * B g`. -/
instance instGroup [hB : IsGroupRotaBaxterOp B] : Group (GroupDescendent B) where
  mul_assoc x y z := (ofDescendent B).symm.injective <| by
    simp only [symm_mul, ← hB.map_mul_rotaBaxter]; group
  one_mul x := (ofDescendent B).symm.injective <| by
    simp only [symm_mul, symm_one, hB.map_one]; group
  mul_one x := (ofDescendent B).symm.injective <| by
    simp only [symm_mul, symm_one]; group
  inv_mul_cancel x := (ofDescendent B).symm.injective <| by
    let g := (ofDescendent B).symm x
    simp only [symm_mul, symm_inv, symm_one]
    change (B g)⁻¹ * g⁻¹ * B g * B ((B g)⁻¹ * g⁻¹ * B g) * g * (B ((B g)⁻¹ * g⁻¹ * B g))⁻¹ = 1
    rw [map_descendent_inv (B := B) g]; group

/-- The group Rota–Baxter operator `B` is a group homomorphism from `GroupDescendent B` into `G`. -/
def toTargetMonoidHom [hB : IsGroupRotaBaxterOp B] : GroupDescendent B →* G where
  toFun x := B ((ofDescendent B).symm x)
  map_one' := hB.map_one
  map_mul' x y := (hB.map_mul_rotaBaxter ((ofDescendent B).symm x) ((ofDescendent B).symm y)).symm

/-- Evaluation of `GroupDescendent.toTargetMonoidHom` at `x`. -/
@[simp, grind =] theorem toTargetMonoidHom_apply [IsGroupRotaBaxterOp B]
    (x : GroupDescendent B) : toTargetMonoidHom (B := B) x = B ((ofDescendent B).symm x) := rfl

/-- The operator `B` transported to `GroupDescendent B` remains a group Rota–Baxter operator on
`GroupDescendent B`. -/
theorem isGroupRotaBaxterOp [hB : IsGroupRotaBaxterOp B] :
    IsGroupRotaBaxterOp (fun x : GroupDescendent B ↦ ofDescendent B (B ((ofDescendent B).symm x)))
    where
  map_mul_rotaBaxter x y := (ofDescendent B).symm.injective <| by
    let g := (ofDescendent B).symm x
    let h := (ofDescendent B).symm y
    have hstep : ∀ a b : G, B (a * B a * b * (B a)⁻¹) = B a * B b :=
      fun a b ↦ (hB.map_mul_rotaBaxter a b).symm
    simp only [symm_mul, symm_inv, Equiv.symm_apply_apply]
    change B g * B (B g) * B h * (B (B g))⁻¹ =
      B (g * B g * B g * (B g)⁻¹ * B (g * B g * B g * (B g)⁻¹) * h *
        (B (g * B g * B g * (B g)⁻¹))⁻¹ *
        B (g * B g * B g * (B g)⁻¹ * B (g * B g * B g * (B g)⁻¹) * h *
          (B (g * B g * B g * (B g)⁻¹))⁻¹) *
        ((B (B g))⁻¹ * (B g)⁻¹ * B (B g)) *
        (B (g * B g * B g * (B g)⁻¹ * B (g * B g * B g * (B g)⁻¹) * h *
          (B (g * B g * B g * (B g)⁻¹))⁻¹))⁻¹)
    rw [hstep _ ((B (B g))⁻¹ * (B g)⁻¹ * B (B g)), hstep _ h, hstep g (B g),
      map_descendent_inv (B := B) (B g)]

end GroupStruct

end GroupDescendent

end GroupRB

/-! ### 3. Scoped convolution group on cocommutative coalgebra homomorphisms -/

namespace ConvGroup

open Coalgebra HopfAlgebra WithConv

section ConvOne
variable {R C H : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Semiring H] [Bialgebra R H]

/-- Convolution identity `1 = η ∘ ε` in `WithConv (C →ₗc[R] H)`. -/
noncomputable scoped instance convOne : One (WithConv (C →ₗc[R] H)) where
  one := toConv <| (Bialgebra.unitBialgHom R H).toCoalgHom.comp (Coalgebra.counitCoalgHom R C)

/-- Unfolding formula for the convolution identity on `WithConv (C →ₗc[R] H)`. -/
theorem convOne_def :
    (1 : WithConv (C →ₗc[R] H)) =
      toConv ((Bialgebra.unitBialgHom R H).toCoalgHom.comp (Coalgebra.counitCoalgHom R C)) := rfl

/-- Evaluation of the convolution identity on `WithConv (C →ₗc[R] H)`. -/
@[scoped simp, scoped grind =] theorem convOne_apply (c : C) :
    (1 : WithConv (C →ₗc[R] H)) c = algebraMap R H (counit (R := R) c) := rfl

/-- Coercion to `WithConv (C →ₗ[R] H)` preserves the convolution unit `1`. -/
@[scoped simp, scoped grind =] theorem toLinearMap_convOne :
    toConv ((1 : WithConv (C →ₗc[R] H)).ofConv : C →ₗ[R] H) = (1 : WithConv (C →ₗ[R] H)) := rfl

end ConvOne

section ConvMonoid
variable {R C H : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [IsCocomm R C] [Semiring H] [Bialgebra R H]

/-- Convolution product `(f * g)(c) = f(c₍₁₎) * g(c₍₂₎)` in `WithConv (C →ₗc[R] H)`. -/
noncomputable scoped instance convMul : Mul (WithConv (C →ₗc[R] H)) where
  mul f g := toConv <|
    (Bialgebra.mulCoalgHom R H).comp
      ((Coalgebra.TensorProduct.map f.ofConv g.ofConv).comp (Coalgebra.comulCoalgHom R C))

/-- Natural-number convolution powers on `WithConv (C →ₗc[R] H)`. -/
noncomputable scoped instance convPow : Pow (WithConv (C →ₗc[R] H)) ℕ := ⟨fun f n ↦ npowRec n f⟩

/-- Unfolding formula for the convolution product on `WithConv (C →ₗc[R] H)`. -/
theorem convMul_def (f g : WithConv (C →ₗc[R] H)) :
    f * g = toConv ((Bialgebra.mulCoalgHom R H).comp
      ((Coalgebra.TensorProduct.map f.ofConv g.ofConv).comp (Coalgebra.comulCoalgHom R C))) := rfl

private lemma convPow_succ (f : WithConv (C →ₗc[R] H)) (n : ℕ) : f ^ (n + 1) = (f ^ n) * f := rfl

/-- Coercion to `WithConv (C →ₗ[R] H)` preserves the convolution product. -/
@[scoped simp, scoped grind =] theorem toLinearMap_convMul (f g : WithConv (C →ₗc[R] H)) :
    toConv ((f * g).ofConv : C →ₗ[R] H) =
      toConv (f.ofConv : C →ₗ[R] H) * toConv (g.ofConv : C →ₗ[R] H) := rfl

/-- Coercion to `WithConv (C →ₗ[R] H)` preserves natural-number convolution powers. -/
@[scoped simp] theorem toLinearMap_convPow (f : WithConv (C →ₗc[R] H)) :
    ∀ n : ℕ, toConv ((f ^ n).ofConv : C →ₗ[R] H) = toConv (f.ofConv : C →ₗ[R] H) ^ n
  | 0 => rfl
  | n + 1 => by simp only [convPow_succ, pow_succ, toLinearMap_convMul, toLinearMap_convPow]

/-- Sweedler representation formula for the convolution product on `WithConv (C →ₗc[R] H)`. -/
theorem convMul_apply_repr {c : C} {ι : Type*} (𝓡 : Coalgebra.Repr R c ι)
    (f g : WithConv (C →ₗc[R] H)) :
    (f * g) c = ∑ i ∈ 𝓡.index, f (𝓡.left i) * g (𝓡.right i) := by
  have h := congrArg (fun φ : WithConv (C →ₗ[R] H) ↦ φ c) (toLinearMap_convMul f g)
  exact h.trans (𝓡.convMul_apply (toConv (f.ofConv : C →ₗ[R] H)) (toConv (g.ofConv : C →ₗ[R] H)))

/-- Convolution monoid structure on coalgebra homomorphisms from a cocommutative coalgebra `C`
into a bialgebra `H`. -/
noncomputable scoped instance convMonoid : Monoid (WithConv (C →ₗc[R] H)) :=
  (toConv_injective.comp <| CoalgHom.linearMapOfClass_injective.comp ofConv_injective).monoid _
    toLinearMap_convOne toLinearMap_convMul toLinearMap_convPow

end ConvMonoid

section ConvInv
variable {R C H : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Semiring H] [HopfAlgebra R H] [IsCocomm R H]

/-- Convolution inverse `f⁻¹ = S ∘ f` in `WithConv (C →ₗc[R] H)`. -/
noncomputable scoped instance convInv : Inv (WithConv (C →ₗc[R] H)) where
  inv f := toConv <| (HopfAlgebra.antipodeCoalgEquivOfIsCocomm R H).toCoalgHom.comp f.ofConv

/-- Unfolding formula for the convolution inverse on `WithConv (C →ₗc[R] H)`. -/
theorem convInv_def (f : WithConv (C →ₗc[R] H)) :
    f⁻¹ = toConv ((HopfAlgebra.antipodeCoalgEquivOfIsCocomm R H).toCoalgHom.comp f.ofConv) := rfl

/-- Evaluation of the convolution inverse on `WithConv (C →ₗc[R] H)`. -/
@[scoped simp, scoped grind =] theorem convInv_apply (f : WithConv (C →ₗc[R] H)) (c : C) :
    f⁻¹ c = antipode R (f c) := rfl

/-- Coercion to `WithConv (C →ₗ[R] H)` sends `f⁻¹` to `antipode R ∘ₗ f`. -/
@[scoped simp, scoped grind =] theorem toLinearMap_convInv (f : WithConv (C →ₗc[R] H)) :
    toConv ((f⁻¹).ofConv : C →ₗ[R] H) = toConv (antipode R ∘ₗ (f.ofConv : C →ₗ[R] H)) := rfl

end ConvInv

section ConvGroupStruct
variable {R C H : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [IsCocomm R C] [Semiring H] [HopfAlgebra R H] [IsCocomm R H]

/-- Convolution group structure on coalgebra homomorphisms from a cocommutative coalgebra `C` into
a cocommutative Hopf algebra `H`, with inverse `f⁻¹ = S ∘ f`. -/
noncomputable scoped instance convGroup : Group (WithConv (C →ₗc[R] H)) where
  __ := convMonoid
  inv_mul_cancel f := by
    apply ofConv_injective
    apply CoalgHom.linearMapOfClass_injective
    apply toConv_injective
    change toConv ((f⁻¹ * f).ofConv : C →ₗ[R] H) =
      toConv ((1 : WithConv (C →ₗc[R] H)).ofConv : C →ₗ[R] H)
    rw [toLinearMap_convMul, toLinearMap_convInv, toLinearMap_convOne]
    have hcomp := LinearMap.convMul_comp_coalgHom_distrib
      (toConv (antipode R : H →ₗ[R] H)) (toConv (LinearMap.id : H →ₗ[R] H)) f.ofConv
    apply WithConv.ofConv_injective
    have hcomp' : (toConv (antipode R ∘ₗ (f.ofConv : C →ₗ[R] H)) *
        toConv (f.ofConv : C →ₗ[R] H)).ofConv =
        (toConv (antipode R : H →ₗ[R] H) * toConv (LinearMap.id : H →ₗ[R] H)).ofConv ∘ₗ
          (f.ofConv : C →ₗ[R] H) := hcomp.symm
    rw [hcomp', LinearMap.antipode_mul_id]
    exact LinearMap.convOne_comp_coalgHom f.ofConv

end ConvGroupStruct

end ConvGroup

end Papers.arxiv_2011_14390
