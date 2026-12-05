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

public import Papers.arxiv_2011_14390.Descendent
public import Papers.arxiv_2011_14390.Friedrichs
public import Papers.arxiv_2011_14390.PostLieEnveloping

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Rota–Baxter Operators on Universal Enveloping Algebras

This module formalizes the universal enveloping algebra results of Maxim Goncharov's *Rota-Baxter
operators on cocommutative Hopf algebras* (`arXiv:2011.14390`):

- Functorial bialgebra equivalences `EnvelopingAlgebra.mapBialgEquiv` and the canonical extension
  `EnvelopingAlgebra.extendLieOp` of a weight-1 Lie Rota–Baxter operator `P : L →ₗ[R] L` to a
  cocommutative Hopf Rota–Baxter operator on `UniversalEnvelopingAlgebra R L` (Lemmas 2 and 3).
- Identification of the extended post-Lie product on `U(L)` with the Rota–Baxter action
  `HopfRB.rotaBaxterAction (extendLieOp P)` via both the adjoint action and Ebrahimi-Fard–
  Lundervold–Munthe-Kaas uniqueness (Proposition 3).
- Uniqueness of the extension (`EnvelopingAlgebra.eq_extendLieOp_of_apply_ι`), dual compatibility
  `extendLieOp (-P - LinearMap.id) = HopfRB.dualRotaBaxter (extendLieOp P)`, restriction of Hopf
  Rota–Baxter operators on `U(L)` over a characteristic-zero field (Lemma 4), and the bijective
  correspondence `EnvelopingAlgebra.rotaBaxterEquiv` (Theorem 2).
- The bialgebra and Hopf algebra isomorphism `EnvelopingAlgebra.descendentBialgEquiv` identifying
  the universal enveloping algebra of the descendent Lie algebra with the descendent Hopf algebra
  `HopfRB.Descendent (extendLieOp P)` (Corollary 2 and §4 Remark).

## Main declarations

- `Papers.arxiv_2011_14390.HopfRB.IsRotaBaxterOp.map_ι_mul`: generator-product Rota–Baxter
  identity for canonical Lie generators.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.mapBialgEquiv`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.lieRotaBaxterPostLieEquiv`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.ePostLie`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_one`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_ι`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_ι_mul`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.comul_extendLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.counit_extendLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.isRotaBaxterOp_extendLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.instIsRotaBaxterOpExtendLieOp`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.envelopingPostLieMul_eq_rotaBaxterAction`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterAction_extendLieOp_one_left`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterAction_extendLieOp_ι_ι`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterAction_extendLieOp_ι_mul_left`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterAction_extendLieOp_mul_right`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterAction_extendLieOp_unique`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.eq_extendLieOp_of_apply_ι`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.extendLieOp_dual`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.restrictLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.ι_restrictLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.isLieRotaBaxterOp_restrictLieOp`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.rotaBaxterEquiv`.
- `Papers.arxiv_2011_14390.EnvelopingAlgebra.descendentBialgEquiv`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.descendentBialgEquiv_ι`,
  `Papers.arxiv_2011_14390.EnvelopingAlgebra.descendentBialgEquiv_antipode`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §3 Lemma 2 (lines 240–333):
  `EnvelopingAlgebra.extendLieOp`, `EnvelopingAlgebra.extendLieOp_ι`,
  `EnvelopingAlgebra.extendLieOp_ι_mul`, `EnvelopingAlgebra.isRotaBaxterOp_extendLieOp`.
- `main.tex` (`arXiv:2011.14390`), §3 Lemma 3 (lines 335–364):
  `EnvelopingAlgebra.comul_extendLieOp`, `EnvelopingAlgebra.counit_extendLieOp`.
- `main.tex` (`arXiv:2011.14390`), §3 Lemma 4 (lines 366–375):
  `EnvelopingAlgebra.restrictLieOp`, `EnvelopingAlgebra.ι_restrictLieOp`,
  `EnvelopingAlgebra.isLieRotaBaxterOp_restrictLieOp`.
- `main.tex` (`arXiv:2011.14390`), §3 Theorem 2 (lines 377–383):
  `HopfRB.IsRotaBaxterOp.map_ι_mul`, `EnvelopingAlgebra.eq_extendLieOp_of_apply_ι`,
  `EnvelopingAlgebra.rotaBaxterEquiv`.
- `main.tex` (`arXiv:2011.14390`), §4 Proposition 3 (lines 454–471):
  `EnvelopingAlgebra.envelopingPostLieMul_eq_rotaBaxterAction`,
  `EnvelopingAlgebra.rotaBaxterAction_extendLieOp_one_left`,
  `EnvelopingAlgebra.rotaBaxterAction_extendLieOp_ι_mul_left`,
  `EnvelopingAlgebra.rotaBaxterAction_extendLieOp_mul_right`.
- `main.tex` (`arXiv:2011.14390`), §4 Corollary 2 & Remarks (lines
  473–486, 626): `EnvelopingAlgebra.descendentBialgEquiv`,
  `EnvelopingAlgebra.descendentBialgEquiv_ι`, `EnvelopingAlgebra.descendentBialgEquiv_antipode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390

open scoped TensorProduct

namespace HopfRB

section LieGenMul

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Generator-product Rota–Baxter identity: for any Hopf Rota–Baxter operator `B` on
`UniversalEnvelopingAlgebra R L`, any `x : L`, and any `a : UniversalEnvelopingAlgebra R L`,
`B (ι R x) * B a = B (ι R x * a + (B (ι R x) * a - a * B (ι R x)))`. -/
theorem IsRotaBaxterOp.map_ι_mul
    {B : UniversalEnvelopingAlgebra R L →ₗc[R] UniversalEnvelopingAlgebra R L}
    (hB : IsRotaBaxterOp B) (x : L) (a : UniversalEnvelopingAlgebra R L) :
    B (UniversalEnvelopingAlgebra.ι R x) * B a =
      B (UniversalEnvelopingAlgebra.ι R x * a +
        (B (UniversalEnvelopingAlgebra.ι R x) * a -
          a * B (UniversalEnvelopingAlgebra.ι R x))) := by
  rw [hB.map_mul_rotaBaxter, rotaBaxterMul_of_isPrimitiveElem (B : _ →ₗ[R] _) hB.map_one
    (Friedrichs.isPrimitiveElem_ι x)
    (hB.map_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι x)) a]
  rfl

end LieGenMul

end HopfRB

namespace EnvelopingAlgebra

open UniversalEnvelopingAlgebra Coalgebra

/-! ### Functorial bialgebra equivalences and post-Lie transport -/

section BialgEquivAndPostLie

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- A Lie algebra isomorphism `e : L₁ ≃ₗ⁅R⁆ L₂` induces a bialgebra isomorphism
`UniversalEnvelopingAlgebra R L₁ ≃ₐc[R] UniversalEnvelopingAlgebra R L₂`. -/
noncomputable def mapBialgEquiv (e : L₁ ≃ₗ⁅R⁆ L₂) :
    UniversalEnvelopingAlgebra R L₁ ≃ₐc[R] UniversalEnvelopingAlgebra R L₂ :=
  BialgEquiv.ofBialgHom
    (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R e.toLieHom)
    (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R e.symm.toLieHom)
    (by
      rw [← TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp]
      have h : e.toLieHom.comp e.symm.toLieHom = LieHom.id := LieHom.ext e.apply_symm_apply
      rw [h, TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id])
    (by
      rw [← TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp]
      have h : e.symm.toLieHom.comp e.toLieHom = LieHom.id := LieHom.ext e.symm_apply_apply
      rw [h, TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id])

/-- Underlying bialgebra homomorphism of `EnvelopingAlgebra.mapBialgEquiv`. -/
@[simp] theorem mapBialgEquiv_toBialgHom (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (mapBialgEquiv e : UniversalEnvelopingAlgebra R L₁ →ₐc[R] UniversalEnvelopingAlgebra R L₂) =
      TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R e.toLieHom := rfl

/-- Evaluation of `mapBialgEquiv` on a canonical Lie generator `ι R x`. -/
@[grind =] theorem mapBialgEquiv_ι (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    mapBialgEquiv e (ι R x) = ι R (e x) :=
  TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_ι R e.toLieHom x

/-- Simp-normal form of `mapBialgEquiv_ι`. -/
@[simp] theorem mapBialgEquiv_ι' (e : L₁ ≃ₗ⁅R⁆ L₂) (x : L₁) :
    mapBialgEquiv e (mkAlgHom R L₁ (TensorAlgebra.ι R x)) =
      mkAlgHom R L₂ (TensorAlgebra.ι R (e x)) := by
  simpa only [ι_apply] using mapBialgEquiv_ι e x

/-- Inverse of `EnvelopingAlgebra.mapBialgEquiv`. -/
@[simp] theorem mapBialgEquiv_symm (e : L₁ ≃ₗ⁅R⁆ L₂) :
    (mapBialgEquiv e).symm = mapBialgEquiv e.symm := rfl

end BialgEquivAndPostLie

section PostLieEquiv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Canonical Lie isomorphism `L ≃ₗ⁅R⁆ RotaBaxter.LieRotaBaxterPostLie (1 : R) P` (whose
underlying map is `ofLie (1 : R) P`, since `1 • ⁅x, y⁆ = ⁅x, y⁆`). -/
def lieRotaBaxterPostLieEquiv (P : L →ₗ[R] L) :
    L ≃ₗ⁅R⁆ RotaBaxter.LieRotaBaxterPostLie (1 : R) P where
  toFun := RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P
  invFun := (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm.injective <| by
    rw [RotaBaxter.LieRotaBaxterPostLie.symm_lie, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, one_smul]

/-- Forward evaluation of `EnvelopingAlgebra.lieRotaBaxterPostLieEquiv`. -/
@[simp, grind =] theorem lieRotaBaxterPostLieEquiv_apply (P : L →ₗ[R] L) (x : L) :
    lieRotaBaxterPostLieEquiv P x = RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x := rfl

/-- Inverse evaluation of `EnvelopingAlgebra.lieRotaBaxterPostLieEquiv`. -/
@[simp, grind =] theorem lieRotaBaxterPostLieEquiv_symm_apply (P : L →ₗ[R] L)
    (x : RotaBaxter.LieRotaBaxterPostLie (1 : R) P) :
    (lieRotaBaxterPostLieEquiv P).symm x =
      (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm x := rfl

/-- When `L` is a free `R`-module, `RotaBaxter.LieRotaBaxterPostLie (1 : R) P` is also a free
`R`-module. -/
scoped instance instModuleFreeLieRotaBaxterPostLie [Module.Free R L] (P : L →ₗ[R] L) :
    Module.Free R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P) :=
  Module.Free.of_equiv (lieRotaBaxterPostLieEquiv P).toLinearEquiv

/-- Induced bialgebra isomorphism
`U(L) ≃ₐc[R] U(RotaBaxter.LieRotaBaxterPostLie (1 : R) P)` lifting `lieRotaBaxterPostLieEquiv`. -/
noncomputable def ePostLie (P : L →ₗ[R] L) :
    UniversalEnvelopingAlgebra R L ≃ₐc[R]
      UniversalEnvelopingAlgebra R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P) :=
  mapBialgEquiv (lieRotaBaxterPostLieEquiv P)

/-- Unfolding formula for `EnvelopingAlgebra.ePostLie`. -/
theorem ePostLie_def (P : L →ₗ[R] L) :
    ePostLie P = mapBialgEquiv (lieRotaBaxterPostLieEquiv P) := rfl

/-- Evaluation of `ePostLie P` on a canonical Lie generator `ι R x`. -/
@[grind =] theorem ePostLie_ι (P : L →ₗ[R] L) (x : L) :
    ePostLie P (ι R x) = ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x) :=
  mapBialgEquiv_ι (lieRotaBaxterPostLieEquiv P) x

/-- Simp-normal form of `ePostLie_ι`. -/
@[simp] theorem ePostLie_ι' (P : L →ₗ[R] L) (x : L) :
    ePostLie P (mkAlgHom R L (TensorAlgebra.ι R x)) =
      mkAlgHom R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
        (TensorAlgebra.ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x)) := by
  simpa only [ι_apply] using ePostLie_ι P x

/-- Evaluation of `(ePostLie P).symm` on a canonical Lie generator `ι R x`. -/
@[grind =] theorem ePostLie_symm_ι (P : L →ₗ[R] L)
    (x : RotaBaxter.LieRotaBaxterPostLie (1 : R) P) :
    (ePostLie P).symm (ι R x) = ι R ((RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm x) :=
  mapBialgEquiv_ι (lieRotaBaxterPostLieEquiv P).symm x

/-- Simp-normal form of `ePostLie_symm_ι`. -/
@[simp] theorem ePostLie_symm_ι' (P : L →ₗ[R] L)
    (x : RotaBaxter.LieRotaBaxterPostLie (1 : R) P) :
    (ePostLie P).symm
        (mkAlgHom R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P) (TensorAlgebra.ι R x)) =
      mkAlgHom R L
        (TensorAlgebra.ι R ((RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm x)) := by
  simpa only [ι_apply] using ePostLie_symm_ι P x

end PostLieEquiv

/-! ### Extension of weight-1 Lie Rota–Baxter operators to `U(L)` -/

section ExtendLieOp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

private lemma envelopingDerivHom_ePostLie_eq (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (x : L)
    (u : UniversalEnvelopingAlgebra R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)) :
    (PostLieEnveloping.envelopingDerivHom R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
        (SubAdjacentLie.ofSubAdjacent (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x)) :
          Module.End R _) u =
      ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x)) * u -
        u * ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x)) := by
  let L_P := RotaBaxter.LieRotaBaxterPostLie (1 : R) P
  let x' : L_P := RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x
  let Px' : L_P := RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x)
  change (PostLieEnveloping.envelopingDerivHom R L_P (SubAdjacentLie.ofSubAdjacent x') :
    Module.End R (UniversalEnvelopingAlgebra R L_P)) u = ι R Px' * u - u * ι R Px'
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y' =>
    rw [PostLieEnveloping.envelopingDerivHom_ι, Equiv.symm_apply_apply]
    have hlie : ι R Px' * ι R y' - ι R y' * ι R Px' = ι R ⁅Px', y'⁆ := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [hlie]
    congr 1
    apply (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm.injective
    rw [RotaBaxter.LieRotaBaxterPostLie.symm_tri, RotaBaxter.LieRotaBaxterPostLie.symm_lie,
      one_smul]
    rfl
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PostLieEnveloping.envelopingDerivHom_one,
      smul_zero, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
  | add a b ha hb =>
    rw [map_add, ha, hb, mul_add, add_mul]
    abel
  | mul a b ha hb =>
    rw [PostLieEnveloping.envelopingDerivHom_mul, ha, hb, sub_mul, mul_sub]
    simp only [mul_assoc]
    abel

variable [Module.Free R L]

/-- Canonical `R`-coalgebra endomorphism `extendLieOp P : U(L) →ₗc[R] U(L)` extending a weight-1
Lie Rota–Baxter operator `P : L →ₗ[R] L` to the universal enveloping algebra via the
Grossman–Larson isomorphism. -/
noncomputable def extendLieOp (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    U →ₗc[R] U :=
  (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R
      (RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom
        (wt := (1 : R)) (P := P))).toCoalgHom.comp
    ((PostLieEnveloping.grossmanLarsonCoalgEquiv R
        (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)).symm.toCoalgHom.comp
      (ePostLie P).toCoalgHom)

/-- Unfolding formula for `EnvelopingAlgebra.extendLieOp`. -/
theorem extendLieOp_def (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    extendLieOp P =
      (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R
        (RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom
          (wt := (1 : R)) (P := P))).toCoalgHom.comp
        ((PostLieEnveloping.grossmanLarsonCoalgEquiv R
          (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)).symm.toCoalgHom.comp
          (ePostLie P).toCoalgHom) := rfl

private lemma extendLieOp_apply_eq (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (a : U) :
    extendLieOp P a =
      TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R
        (RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom (wt := (1 : R)) (P := P))
        ((PostLieEnveloping.grossmanLarsonCoalgEquiv R
          (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)).symm (ePostLie P a)) := rfl

/-- `extendLieOp P` fixes the multiplicative identity `1`. -/
@[grind =] theorem extendLieOp_one (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    extendLieOp P 1 = 1 := by
  rw [extendLieOp_apply_eq, map_one, PostLieEnveloping.grossmanLarsonCoalgEquiv_symm_one, map_one]

/-- `extendLieOp P` restricts to `P` on the canonical Lie generators. -/
@[grind =] theorem extendLieOp_ι (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (x : L) : extendLieOp P (ι R x) = ι R (P x) := by
  rw [extendLieOp_apply_eq, ePostLie_ι, PostLieEnveloping.grossmanLarsonCoalgEquiv_symm_ι,
    TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_ι,
    RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Simp-normal form of `extendLieOp_ι`. -/
@[simp] theorem extendLieOp_ι' (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (x : L) :
    extendLieOp P (mkAlgHom R L (TensorAlgebra.ι R x)) =
      mkAlgHom R L (TensorAlgebra.ι R (P x)) := by
  simpa only [ι_apply] using extendLieOp_ι P x

/-- Left-generator product recursion for `extendLieOp P`:
`extendLieOp P (ι R x * h) = extendLieOp P (ι R x) * extendLieOp P h -
  extendLieOp P (extendLieOp P (ι R x) * h - h * extendLieOp P (ι R x))`. -/
theorem extendLieOp_ι_mul (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (x : L) (h : U) :
    extendLieOp P (ι R x * h) =
      extendLieOp P (ι R x) * extendLieOp P h -
        extendLieOp P (extendLieOp P (ι R x) * h - h * extendLieOp P (ι R x)) := by
  let L_P := RotaBaxter.LieRotaBaxterPostLie (1 : R) P
  let psi := PostLieEnveloping.grossmanLarsonCoalgEquiv R L_P
  let x' : L_P := RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x
  let xsub : SubAdjacentLie L_P := SubAdjacentLie.ofSubAdjacent x'
  have hrec := PostLieEnveloping.grossmanLarsonCoalgHom_ι_mul (R := R) (L := L_P) xsub
    (psi.symm (ePostLie P h))
  rw [Equiv.symm_apply_apply, show PostLieEnveloping.grossmanLarsonCoalgHom R L_P
    (psi.symm (ePostLie P h)) = ePostLie P h from psi.apply_symm_apply (ePostLie P h),
    envelopingDerivHom_ePostLie_eq] at hrec
  have hcomm : ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x)) * ePostLie P h -
      ePostLie P h * ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x)) =
      ePostLie P (ι R (P x) * h - h * ι R (P x)) := by
    rw [map_sub, map_mul, map_mul, ePostLie_ι]
  rw [hcomm] at hrec
  have hePost : ePostLie P (ι R x * h) = ι R x' * ePostLie P h := by
    rw [map_mul, ePostLie_ι]
  have hdiff : psi.symm (ePostLie P (ι R x * h)) =
      ι R xsub * psi.symm (ePostLie P h) -
        psi.symm (ePostLie P (ι R (P x) * h - h * ι R (P x))) :=
    eq_sub_of_add_eq <| psi.injective <| by
      change psi (psi.symm (ePostLie P (ι R x * h)) +
          psi.symm (ePostLie P (ι R (P x) * h - h * ι R (P x)))) =
        psi (ι R xsub * psi.symm (ePostLie P h))
      rw [map_add, psi.apply_symm_apply, psi.apply_symm_apply, hePost]
      exact hrec.symm
  rw [extendLieOp_apply_eq P (ι R x * h), hdiff, map_sub, map_mul, extendLieOp_ι,
    ← extendLieOp_apply_eq P h, ← extendLieOp_apply_eq P (ι R (P x) * h - h * ι R (P x))]
  congr 1
  rw [TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_ι,
    RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- `extendLieOp P` is compatible with comultiplication on `U(L)`. -/
theorem comul_extendLieOp (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (f : U) :
    comul (R := R) (extendLieOp P f) =
      TensorProduct.map (extendLieOp P : U →ₗ[R] U) (extendLieOp P : U →ₗ[R] U)
        (comul (R := R) f) :=
  (CoalgHomClass.map_comp_comul_apply (extendLieOp P) f).symm

/-- `extendLieOp P` preserves the counit on `U(L)`. -/
theorem counit_extendLieOp (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (f : U) :
    counit (R := R) (extendLieOp P f) = counit (R := R) f :=
  CoalgHomClass.counit_comp_apply (extendLieOp P) f

/-! ### Extended post-Lie action and Rota–Baxter identity on `U(L)` -/

/-- Transporting the extended post-Lie multiplication on
`U(RotaBaxter.LieRotaBaxterPostLie (1 : R) P)` back along `ePostLie P` coincides with
`HopfRB.rotaBaxterAction (extendLieOp P)`. -/
theorem envelopingPostLieMul_eq_rotaBaxterAction (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (f g : U) :
    PostLieEnveloping.envelopingPostLieMul R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
      (ePostLie P f) (ePostLie P g) =
      ePostLie P (HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) f g) := by
  let L_P := RotaBaxter.LieRotaBaxterPostLie (1 : R) P
  let psi := PostLieEnveloping.grossmanLarsonCoalgEquiv R L_P
  let up : UniversalEnvelopingAlgebra R (SubAdjacentLie L_P) →ₐc[R] U :=
    TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R
      (RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom (wt := (1 : R)) (P := P))
  let Φ₁ : UniversalEnvelopingAlgebra R (SubAdjacentLie L_P) →ₐ[R] Module.End R U :=
    { toFun := fun u ↦ HopfRB.adjointAction R U (up u)
      map_one' := LinearMap.ext fun y ↦ by
        change HopfRB.adjointAction R U (up 1) y = y
        rw [map_one, HopfRB.adjointAction_one]
      map_mul' := fun a b ↦ LinearMap.ext fun y ↦ by
        change HopfRB.adjointAction R U (up (a * b)) y =
          HopfRB.adjointAction R U (up a) (HopfRB.adjointAction R U (up b) y)
        rw [map_mul, HopfRB.adjointAction_mul_left]
      map_zero' := LinearMap.ext fun y ↦ by
        change HopfRB.adjointAction R U (up 0) y = 0
        rw [map_zero, map_zero, LinearMap.zero_apply]
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
        change HopfRB.adjointAction R U (up (a + b)) y =
          HopfRB.adjointAction R U (up a) y + HopfRB.adjointAction R U (up b) y
        rw [map_add, map_add, LinearMap.add_apply]
      commutes' := fun r ↦ LinearMap.ext fun y ↦ by
        change HopfRB.adjointAction R U (up (algebraMap R _ r)) y = r • y
        rw [AlgHomClass.commutes up r, Algebra.algebraMap_eq_smul_one, map_smul,
          LinearMap.smul_apply, HopfRB.adjointAction_one] }
  let Φ₂ : UniversalEnvelopingAlgebra R (SubAdjacentLie L_P) →ₐ[R] Module.End R U :=
    { toFun := fun u ↦ (ePostLie P).symm.toAlgEquiv.toLinearMap ∘ₗ
        PostLieEnveloping.envelopingActionHom R L_P u ∘ₗ (ePostLie P).toAlgEquiv.toLinearMap
      map_one' := LinearMap.ext fun y ↦ by
        change (ePostLie P).symm
            (PostLieEnveloping.envelopingActionHom R L_P 1 (ePostLie P y)) = y
        rw [PostLieEnveloping.envelopingActionHom_one_apply, BialgEquiv.symm_apply_apply]
      map_mul' := fun a b ↦ LinearMap.ext fun y ↦ by
        change (ePostLie P).symm (PostLieEnveloping.envelopingActionHom R L_P (a * b)
            (ePostLie P y)) =
          (ePostLie P).symm (PostLieEnveloping.envelopingActionHom R L_P a (ePostLie P
            ((ePostLie P).symm
              (PostLieEnveloping.envelopingActionHom R L_P b (ePostLie P y)))))
        rw [BialgEquiv.apply_symm_apply, map_mul]; rfl
      map_zero' := LinearMap.ext fun y ↦ by simp
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by simp
      commutes' := fun r ↦ LinearMap.ext fun y ↦ by
        change (ePostLie P).symm (PostLieEnveloping.envelopingActionHom R L_P
            (algebraMap R _ r) (ePostLie P y)) = r • y
        rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
          PostLieEnveloping.envelopingActionHom_one_apply, map_smul, BialgEquiv.symm_apply_apply] }
  have hΦ : Φ₁ = Φ₂ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    ext y
    change HopfRB.adjointAction R U (up (ι R x)) y =
      (ePostLie P).symm (PostLieEnveloping.envelopingActionHom R L_P (ι R x) (ePostLie P y))
    rw [TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_ι,
      RotaBaxter.LieRotaBaxterPostLie.subAdjacentToTargetLieHom_apply,
      HopfRB.adjointAction_of_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι _),
      PostLieEnveloping.envelopingActionHom_ι]
    let x₀ : L := (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm
      (SubAdjacentLie.ofSubAdjacent.symm x)
    have hx : x = SubAdjacentLie.ofSubAdjacent
        (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x₀) := by simp [x₀]
    conv_rhs => rw [hx, envelopingDerivHom_ePostLie_eq]
    have hcomm : ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x₀)) * ePostLie P y -
        ePostLie P y * ι R (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P (P x₀)) =
        ePostLie P (ι R (P x₀) * y - y * ι R (P x₀)) := by
      rw [map_sub, map_mul, map_mul, ePostLie_ι]
    rw [hcomm, BialgEquiv.symm_apply_apply]
  have hu := LinearMap.congr_fun (AlgHom.congr_fun hΦ (psi.symm (ePostLie P f))) g
  change HopfRB.adjointAction R U (extendLieOp P f) g =
    (ePostLie P).symm (PostLieEnveloping.envelopingActionHom R L_P (psi.symm (ePostLie P f))
      (ePostLie P g)) at hu
  rw [← HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction,
    ← PostLieEnveloping.envelopingPostLieMul_def] at hu
  have hu' := congrArg (ePostLie P) hu
  rw [BialgEquiv.apply_symm_apply] at hu'
  exact hu'.symm

/-- Left identity law `1 · g = g` on `U(L)` for `HopfRB.rotaBaxterAction (extendLieOp P)`. -/
@[grind =] theorem rotaBaxterAction_extendLieOp_one_left (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (g : U) :
    HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) 1 g = g := by
  rw [HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction, extendLieOp_one,
    HopfRB.adjointAction_one]

/-- Generator evaluation `ι x · ι y = ι ⁅P x, y⁆` for
`HopfRB.rotaBaxterAction (extendLieOp P)`. -/
theorem rotaBaxterAction_extendLieOp_ι_ι (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (x y : L) :
    HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (ι R x) (ι R y) =
      ι R ⁅P x, y⁆ := by
  rw [HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction, extendLieOp_ι,
    HopfRB.adjointAction_of_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι (P x)),
    LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- Left-generator recursion `(ι x * f) · g = ι x · (f · g) - (ι x · f) · g` on `U(L)` for
`HopfRB.rotaBaxterAction (extendLieOp P)`. -/
theorem rotaBaxterAction_extendLieOp_ι_mul_left (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (x : L) (f g : U) :
    HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (ι R x * f) g =
      HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (ι R x)
          (HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) f g) -
        HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U)
          (HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (ι R x) f) g := by
  simp only [HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction]
  rw [extendLieOp_ι_mul, extendLieOp_ι, map_sub, LinearMap.sub_apply,
    HopfRB.adjointAction_mul_left,
    HopfRB.adjointAction_of_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι (P x)),
    HopfRB.adjointAction_of_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι (P x))]

/-- Right Sweedler distributivity `f · (g * h) = ∑ (f_{(1)} · g) * (f_{(2)} · h)` on `U(L)` for
`HopfRB.rotaBaxterAction (extendLieOp P)`. -/
theorem rotaBaxterAction_extendLieOp_mul_right {ι : Type*} (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (f : U) (r : Repr R f ι) (g h : U) :
    HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) f (g * h) =
      ∑ i ∈ r.index,
        HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (r.left i) g *
          HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) (r.right i) h := by
  simp only [HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction]
  simpa only [Repr.induced_index, Repr.induced_left, Repr.induced_right, Function.comp_apply,
    CoalgHom.coe_linearMapOfClass] using
    HopfRB.adjointAction_mul_right (r.induced (extendLieOp P)) g h

/-- Uniqueness of the extended post-Lie product on `U(L)`: any `R`-bilinear map
`m : U(L) →ₗ[R] U(L) →ₗ[R] U(L)` sending `ι x ↦ ι y ↦ ι ⁅P x, y⁆` and satisfying the left unit,
left-generator recursion, and right Sweedler distributivity axioms coincides with
`HopfRB.rotaBaxterAction (extendLieOp P)`. -/
theorem rotaBaxterAction_extendLieOp_unique (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (m : U →ₗ[R] U →ₗ[R] U)
    (h1 : ∀ f, m 1 f = f)
    (hι : ∀ x y : L, m (ι R x) (ι R y) = ι R ⁅P x, y⁆)
    (h2 : ∀ (x : L) (f g : U), m (ι R x * f) g = m (ι R x) (m f g) - m (m (ι R x) f) g)
    (h3 : ∀ (f g h : U), m f (g * h) = ∑ i ∈ (Repr.arbitrary R f).index,
      m ((Repr.arbitrary R f).left i) g * m ((Repr.arbitrary R f).right i) h) :
    m = HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) := by
  let L_P := RotaBaxter.LieRotaBaxterPostLie (1 : R) P
  let UL_P := UniversalEnvelopingAlgebra R L_P
  let m' : UL_P →ₗ[R] UL_P →ₗ[R] UL_P :=
    LinearMap.mk₂ R (fun a b ↦ ePostLie P (m ((ePostLie P).symm a) ((ePostLie P).symm b)))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
      (fun _ _ _ ↦ by simp only [map_add])
      (fun _ _ _ ↦ by simp only [map_smul])
  have hm'_apply : ∀ a b : UL_P,
      m' a b = ePostLie P (m ((ePostLie P).symm a) ((ePostLie P).symm b)) :=
    fun _ _ ↦ rfl
  have hm'_eq : m' = PostLieEnveloping.envelopingPostLieMul R L_P := by
    refine PostLieEnveloping.envelopingPostLieMul_unique m'
      (fun f ↦ by
        rw [hm'_apply, map_one, h1, BialgEquiv.apply_symm_apply])
      (fun x y ↦ by
        rw [hm'_apply, ePostLie_symm_ι, ePostLie_symm_ι, hι, ePostLie_ι,
          ← RotaBaxter.LieRotaBaxterPostLie.symm_tri, Equiv.apply_symm_apply])
      (fun x f g ↦ by
        rw [hm'_apply, map_mul, ePostLie_symm_ι, h2, map_sub, hm'_apply, hm'_apply, hm'_apply,
          hm'_apply, ePostLie_symm_ι, BialgEquiv.symm_apply_apply, BialgEquiv.symm_apply_apply])
      (fun f g h ↦ by
        rw [hm'_apply, map_mul, h3]
        let r0 := Repr.arbitrary R ((ePostLie P).symm f)
        let r1 : Repr R f _ :=
          ⟨r0.index, fun i ↦ ePostLie P (r0.left i), fun i ↦ ePostLie P (r0.right i), by
            have hc := CoalgHomClass.map_comp_comul_apply (ePostLie P).toCoalgHom
              ((ePostLie P).symm f)
            rw [← r0.eq, map_sum] at hc
            have h1 : (ePostLie P).toCoalgHom ((ePostLie P).symm f) = f :=
              (ePostLie P).apply_symm_apply f
            rw [h1] at hc
            exact hc.symm.symm⟩
        let bil : UL_P ⊗[R] UL_P →ₗ[R] UL_P := TensorProduct.lift (LinearMap.mk₂ R
          (fun a b ↦ m' a g * m' b h)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))
        have hsum1 : bil (comul (R := R) f) =
            ∑ i ∈ (Repr.arbitrary R f).index,
              m' ((Repr.arbitrary R f).left i) g * m' ((Repr.arbitrary R f).right i) h := by
          rw [← (Repr.arbitrary R f).eq, map_sum]; rfl
        have hsum2 : bil (comul (R := R) f) =
            ∑ i ∈ r1.index, m' (r1.left i) g * m' (r1.right i) h := by
          rw [← r1.eq, map_sum]; rfl
        have hsum_eq : ∑ i ∈ (Repr.arbitrary R f).index,
              m' ((Repr.arbitrary R f).left i) g * m' ((Repr.arbitrary R f).right i) h =
            ∑ i ∈ r1.index, m' (r1.left i) g * m' (r1.right i) h :=
          hsum1.symm.trans hsum2
        rw [map_sum, hsum_eq]
        simp only [r1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, hm'_apply, hm'_apply, BialgEquiv.symm_apply_apply,
          BialgEquiv.symm_apply_apply])
  ext f g
  have h := LinearMap.congr_fun (LinearMap.congr_fun hm'_eq (ePostLie P f)) (ePostLie P g)
  rw [hm'_apply, BialgEquiv.symm_apply_apply, BialgEquiv.symm_apply_apply,
    envelopingPostLieMul_eq_rotaBaxterAction] at h
  exact (ePostLie P).injective h

private lemma ePostLie_rotaBaxterMul_extendLieOp (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (f g : U) :
    ePostLie P (HopfRB.rotaBaxterMul (extendLieOp P : U →ₗ[R] U) f g) =
      PostLieEnveloping.grossmanLarsonCoalgEquiv R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
        ((PostLieEnveloping.grossmanLarsonCoalgEquiv R
            (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)).symm (ePostLie P f) *
          (PostLieEnveloping.grossmanLarsonCoalgEquiv R
            (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)).symm (ePostLie P g)) := by
  let rf : Repr R (ePostLie P f) _ := (ℛ R f).induced (ePostLie P).toCoalgHom
  rw [← PostLieEnveloping.grossmanLarsonMul_eq_transport,
    PostLieEnveloping.grossmanLarsonMul_apply (ePostLie P f) rf (ePostLie P g),
    HopfRB.rotaBaxterMul_repr (extendLieOp P : U →ₗ[R] U) (ℛ R f) g, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ePostLie P ((ℛ R f).left i *
      HopfRB.rotaBaxterAction (extendLieOp P : U →ₗ[R] U) ((ℛ R f).right i) g) =
    ePostLie P ((ℛ R f).left i) *
      PostLieEnveloping.envelopingPostLieMul R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
        (ePostLie P ((ℛ R f).right i)) (ePostLie P g)
  rw [map_mul, envelopingPostLieMul_eq_rotaBaxterAction]

/-- The coalgebra extension `extendLieOp P` of a weight-1 Lie Rota–Baxter operator `P` is a Hopf
Rota–Baxter operator on `U(L)`. -/
theorem isRotaBaxterOp_extendLieOp (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    HopfRB.IsRotaBaxterOp (extendLieOp P) where
  map_mul_rotaBaxter f g := by
    rw [extendLieOp_apply_eq P (HopfRB.rotaBaxterMul (extendLieOp P : U →ₗ[R] U) f g),
      ePostLie_rotaBaxterMul_extendLieOp, CoalgEquiv.symm_apply_apply, map_mul,
      extendLieOp_apply_eq P f, extendLieOp_apply_eq P g]

/-- Typeclass instance propagating `RotaBaxter.IsLieRotaBaxterOp (1 : R) P` to
`HopfRB.IsRotaBaxterOp (extendLieOp P)`. -/
instance instIsRotaBaxterOpExtendLieOp {P : L →ₗ[R] L} [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    HopfRB.IsRotaBaxterOp (extendLieOp P) :=
  isRotaBaxterOp_extendLieOp P

/-! ### Uniqueness, dual compatibility, restriction, and bijective correspondence -/

/-- Uniqueness of the extension: any Hopf Rota–Baxter operator `B` on `U(L)` agreeing with `P` on
the canonical Lie generators (`B (ι R x) = ι R (P x)`) equals `extendLieOp P`. -/
theorem eq_extendLieOp_of_apply_ι (P : L →ₗ[R] L) [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (B : U →ₗc[R] U) [hB : HopfRB.IsRotaBaxterOp B]
    (hBι : ∀ x : L, B (ι R x) = ι R (P x)) : B = extendLieOp P := by
  let p : Submodule R U := LinearMap.eqLocus (B : U →ₗ[R] U) (extendLieOp P : U →ₗ[R] U)
  have h1 : (1 : U) ∈ p := by
    change B 1 = extendLieOp P 1
    rw [hB.map_one, extendLieOp_one]
  have hfilt : ∀ k : ℕ, TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k ≤ p := by
    intro k
    induction k with
    | zero =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_zero]
      rintro _ ha
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 ha
      rw [Algebra.algebraMap_eq_smul_one]
      exact p.smul_mem r h1
    | succ k ih =>
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff]
      intro l hl
      cases l with
      | nil => simpa using h1
      | cons x t =>
        have ht : (t.map ⇑(ι R)).prod ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k :=
          TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration R L
            (Nat.le_of_lt_succ (by simpa using hl))
        have hcomm : ι R (P x) * (t.map ⇑(ι R)).prod - (t.map ⇑(ι R)).prod * ι R (P x) ∈
            TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k := by
          have hprev := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_mem_pbwFiltrationPrevious R L
            (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R L (P x)) ht
          rwa [Nat.add_comm 1 k, TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
            at hprev
        have hBa : B (t.map ⇑(ι R)).prod = extendLieOp P (t.map ⇑(ι R)).prod := ih ht
        have hBc : B (ι R (P x) * (t.map ⇑(ι R)).prod - (t.map ⇑(ι R)).prod * ι R (P x)) =
            extendLieOp P (ι R (P x) * (t.map ⇑(ι R)).prod - (t.map ⇑(ι R)).prod * ι R (P x)) :=
          ih hcomm
        have hmul := hB.map_ι_mul x (t.map ⇑(ι R)).prod
        rw [map_add, hBι x] at hmul
        have heq : B (ι R x * (t.map ⇑(ι R)).prod) =
            ι R (P x) * B (t.map ⇑(ι R)).prod -
              B (ι R (P x) * (t.map ⇑(ι R)).prod - (t.map ⇑(ι R)).prod * ι R (P x)) :=
          eq_sub_of_add_eq hmul.symm
        change B (ι R x * (t.map ⇑(ι R)).prod) = extendLieOp P (ι R x * (t.map ⇑(ι R)).prod)
        rw [heq, hBa, hBc, ← extendLieOp_ι P x, ← extendLieOp_ι_mul]
  apply CoalgHom.linearMapOfClass_injective
  ext a
  obtain ⟨k, hk⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration R L a
  exact hfilt k hk

/-- Compatibility with the involutive duals: extending `-P - LinearMap.id` produces the Hopf
Rota–Baxter dual `HopfRB.dualRotaBaxter (extendLieOp P)`. -/
theorem extendLieOp_dual (P : L →ₗ[R] L) [hP : RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    @extendLieOp R L _ _ _ _ (-P - LinearMap.id) (LieRB.isLieRotaBaxterOp_dual hP) =
      HopfRB.dualRotaBaxter (extendLieOp P) := by
  let _ := LieRB.isLieRotaBaxterOp_dual hP
  have _ : HopfRB.IsRotaBaxterOp (HopfRB.dualRotaBaxter (extendLieOp P)) :=
    (isRotaBaxterOp_extendLieOp P).dualRotaBaxter
  symm
  refine eq_extendLieOp_of_apply_ι (-P - LinearMap.id) (HopfRB.dualRotaBaxter (extendLieOp P))
    fun x ↦ ?_
  let 𝓡 : Repr R (ι R x) Bool :=
    ⟨Finset.univ, fun b ↦ cond b 1 (ι R x), fun b ↦ cond b (ι R x) 1, by
      simp [add_comm]⟩
  rw [HopfRB.dualRotaBaxter_repr (extendLieOp P) 𝓡]
  simp only [𝓡, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  change HopfAlgebra.antipode R (1 : U) * extendLieOp P (HopfAlgebra.antipode R (ι R x)) +
      HopfAlgebra.antipode R (ι R x) * extendLieOp P (HopfAlgebra.antipode R (1 : U)) =
    ι R (-P x - x)
  have hS1 : HopfAlgebra.antipode R (1 : U) = 1 := HopfAlgebra.antipode_one
  have hSx : HopfAlgebra.antipode R (ι R x) = -ι R x :=
    (Friedrichs.isPrimitiveElem_ι x).antipode_eq_neg
  rw [hS1, hSx, map_neg, extendLieOp_one, extendLieOp_ι, one_mul, mul_one,
    map_sub, map_neg, sub_eq_add_neg]

end ExtendLieOp

section FriedrichsCorrespondence

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]

local notation "U" => UniversalEnvelopingAlgebra F L

/-- Restriction of a Hopf Rota–Baxter operator `B : U(L) →ₗc[F] U(L)` to a linear endomorphism of
`L`, obtained by Friedrichs' theorem (`Friedrichs.primitiveLieEquiv`) and preservation of primitive
elements (`HopfRB.IsRotaBaxterOp.map_isPrimitiveElem`). -/
noncomputable def restrictLieOp (B : U →ₗc[F] U) [hB : HopfRB.IsRotaBaxterOp B] :
    L →ₗ[F] L where
  toFun x := (Friedrichs.primitiveLieEquiv F L).symm
    ⟨B (ι F x), hB.map_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι x)⟩
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change B (ι F (x + y)) = B (ι F x) + B (ι F y)
    rw [map_add, map_add]
  map_smul' r x := by
    change (Friedrichs.primitiveLieEquiv F L).symm _ = r • _
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    change B (ι F (r • x)) = r • B (ι F x)
    rw [map_smul, map_smul]

/-- Unfolding formula for `EnvelopingAlgebra.restrictLieOp`. -/
theorem restrictLieOp_def (B : U →ₗc[F] U) [hB : HopfRB.IsRotaBaxterOp B] (x : L) :
    restrictLieOp B x = (Friedrichs.primitiveLieEquiv F L).symm
      ⟨B (ι F x), hB.map_isPrimitiveElem (Friedrichs.isPrimitiveElem_ι x)⟩ := rfl

/-- `B` maps `ι F x` to `ι F (restrictLieOp B x)`, proving `B(L) ⊆ L` inside `U(L)`. -/
@[grind =] theorem ι_restrictLieOp (B : U →ₗc[F] U) [HopfRB.IsRotaBaxterOp B] (x : L) :
    ι F (restrictLieOp B x) = B (ι F x) :=
  Friedrichs.ι_primitiveLieEquiv_symm _

/-- Simp-normal form of `ι_restrictLieOp`. -/
@[simp] theorem mkAlgHom_ι_restrictLieOp (B : U →ₗc[F] U) [HopfRB.IsRotaBaxterOp B] (x : L) :
    mkAlgHom F L (TensorAlgebra.ι F (restrictLieOp B x)) =
      B (mkAlgHom F L (TensorAlgebra.ι F x)) := by
  simpa only [ι_apply] using ι_restrictLieOp B x

/-- Restricting a Hopf Rota–Baxter operator `B` on `U(L)` to `L` yields a Lie Rota–Baxter operator
of weight `1` on `L`. -/
theorem isLieRotaBaxterOp_restrictLieOp (B : U →ₗc[F] U) [hB : HopfRB.IsRotaBaxterOp B] :
    RotaBaxter.IsLieRotaBaxterOp (1 : F) (restrictLieOp B) where
  map_lie_rotaBaxter x y := TauCeti.UniversalEnvelopingAlgebra.ι_injective F L <| by
    have hxy := hB.map_ι_mul x (ι F y)
    have hyx := hB.map_ι_mul y (ι F x)
    rw [← ι_restrictLieOp B x, ← ι_restrictLieOp B y] at hxy hyx
    have hlhs : ι F ⁅restrictLieOp B x, restrictLieOp B y⁆ =
        ι F (restrictLieOp B x) * ι F (restrictLieOp B y) -
          ι F (restrictLieOp B y) * ι F (restrictLieOp B x) := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    have hbx : ι F (restrictLieOp B x) * ι F y - ι F y * ι F (restrictLieOp B x) =
        ι F ⁅restrictLieOp B x, y⁆ := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    have hby : ι F (restrictLieOp B y) * ι F x - ι F x * ι F (restrictLieOp B y) =
        ι F ⁅restrictLieOp B y, x⁆ := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [hbx] at hxy
    rw [hby] at hyx
    rw [hlhs, hxy, hyx, ← map_sub, ι_restrictLieOp]
    congr 1
    have hxy0 : ι F ⁅x, y⁆ = ι F x * ι F y - ι F y * ι F x := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    rw [one_smul, map_add, map_add, ← hbx, ← lie_skew x (restrictLieOp B y), map_neg,
      hxy0, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    abel

/-- Typeclass instance propagating `HopfRB.IsRotaBaxterOp B` to
`RotaBaxter.IsLieRotaBaxterOp (1 : F) (restrictLieOp B)`. -/
instance instIsLieRotaBaxterOpRestrictLieOp {B : U →ₗc[F] U} [HopfRB.IsRotaBaxterOp B] :
    RotaBaxter.IsLieRotaBaxterOp (1 : F) (restrictLieOp B) :=
  isLieRotaBaxterOp_restrictLieOp B

/-- Restricting the extension `extendLieOp P` recovers `P`. -/
@[simp, grind =] theorem restrictLieOp_extendLieOp (P : L →ₗ[F] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : F) P] :
    restrictLieOp (extendLieOp P) = P := by
  ext x
  apply TauCeti.UniversalEnvelopingAlgebra.ι_injective F L
  rw [ι_restrictLieOp, extendLieOp_ι]

/-- Extending the restriction `restrictLieOp B` recovers `B`. -/
@[simp, grind =] theorem extendLieOp_restrictLieOp (B : U →ₗc[F] U)
    [HopfRB.IsRotaBaxterOp B] :
    extendLieOp (restrictLieOp B) = B :=
  (eq_extendLieOp_of_apply_ι (restrictLieOp B) B fun x ↦ (ι_restrictLieOp B x).symm).symm

variable (F L) in
/-- Bijective correspondence between weight-1 Lie Rota–Baxter operators on `L` and Hopf
Rota–Baxter operators on `UniversalEnvelopingAlgebra F L`. -/
noncomputable def rotaBaxterEquiv :
    {P : L →ₗ[F] L // RotaBaxter.IsLieRotaBaxterOp (1 : F) P} ≃
      {B : U →ₗc[F] U // HopfRB.IsRotaBaxterOp B} where
  toFun P := let _ := P.2; ⟨extendLieOp P.1, isRotaBaxterOp_extendLieOp P.1⟩
  invFun B := let _ := B.2; ⟨restrictLieOp B.1, isLieRotaBaxterOp_restrictLieOp B.1⟩
  left_inv P := Subtype.ext <| by
    let _ := P.2
    exact restrictLieOp_extendLieOp P.1
  right_inv B := Subtype.ext <| by
    let _ := B.2
    exact extendLieOp_restrictLieOp B.1

/-- Forward evaluation of `EnvelopingAlgebra.rotaBaxterEquiv`. -/
@[simp, grind =] theorem rotaBaxterEquiv_apply (P : L →ₗ[F] L)
    [hP : RotaBaxter.IsLieRotaBaxterOp (1 : F) P] :
    (rotaBaxterEquiv F L ⟨P, hP⟩).1 = extendLieOp P := rfl

/-- Inverse evaluation of `EnvelopingAlgebra.rotaBaxterEquiv`. -/
@[simp, grind =] theorem rotaBaxterEquiv_symm_apply (B : U →ₗc[F] U)
    [hB : HopfRB.IsRotaBaxterOp B] :
    ((rotaBaxterEquiv F L).symm ⟨B, hB⟩).1 = restrictLieOp B := rfl

end FriedrichsCorrespondence

/-! ### Descendent Hopf algebra isomorphism -/

section DescendentEnveloping

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

/-- Bialgebra (and Hopf algebra) isomorphism between the universal enveloping algebra of the
descendent Lie algebra `SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)` and the
descendent Hopf algebra `HopfRB.Descendent (extendLieOp P)`. -/
noncomputable def descendentBialgEquiv (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] :
    UniversalEnvelopingAlgebra R (SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)) ≃ₐc[R]
      HopfRB.Descendent (extendLieOp P) :=
  let psi :=
    PostLieEnveloping.grossmanLarsonCoalgEquiv R (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)
  let eCoalg : UniversalEnvelopingAlgebra R
      (SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)) ≃ₗc[R]
      HopfRB.Descendent (extendLieOp P) :=
    (psi.trans (ePostLie P).symm.toCoalgEquiv).trans
      (HopfRB.Descendent.coalgEquiv (extendLieOp P))
  { toLinearEquiv := eCoalg.toLinearEquiv
    counit_comp := eCoalg.counit_comp
    map_comp_comul := eCoalg.map_comp_comul
    map_mul' := fun u v ↦ by
      apply HopfRB.Descendent.ext
      change (ePostLie P).symm (psi (u * v)) =
        ((HopfRB.Descendent.ofDescendent ((ePostLie P).symm (psi u)) :
            HopfRB.Descendent (extendLieOp P)) *
          HopfRB.Descendent.ofDescendent ((ePostLie P).symm (psi v))).toUnderlying
      rw [HopfRB.Descendent.toUnderlying_mul, HopfRB.Descendent.toUnderlying_ofDescendent,
        HopfRB.Descendent.toUnderlying_ofDescendent]
      apply (ePostLie P).injective
      change ePostLie P ((ePostLie P).symm (psi (u * v))) =
        ePostLie P (HopfRB.rotaBaxterMul (extendLieOp P : UniversalEnvelopingAlgebra R L →ₗ[R]
          UniversalEnvelopingAlgebra R L) ((ePostLie P).symm (psi u)) ((ePostLie P).symm (psi v)))
      rw [BialgEquiv.apply_symm_apply, ePostLie_rotaBaxterMul_extendLieOp,
        BialgEquiv.apply_symm_apply, BialgEquiv.apply_symm_apply, psi.symm_apply_apply,
        psi.symm_apply_apply] }

/-- Evaluation of `EnvelopingAlgebra.descendentBialgEquiv` on a canonical Lie generator. -/
@[grind =] theorem descendentBialgEquiv_ι (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (x : SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)) :
    descendentBialgEquiv P (ι R x) =
      HopfRB.Descendent.ofDescendent
        (ι R ((RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm
          (SubAdjacentLie.ofSubAdjacent.symm x))) := by
  change HopfRB.Descendent.ofDescendent
    ((ePostLie P).symm (PostLieEnveloping.grossmanLarsonCoalgEquiv R _ (ι R x))) = _
  rw [PostLieEnveloping.grossmanLarsonCoalgEquiv_apply, PostLieEnveloping.grossmanLarsonCoalgHom_ι,
    ePostLie_symm_ι]

/-- Simp-normal form of `descendentBialgEquiv_ι`. -/
@[simp] theorem descendentBialgEquiv_ι' (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (x : SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P)) :
    descendentBialgEquiv P
        (mkAlgHom R (SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P))
          (TensorAlgebra.ι R x)) =
      HopfRB.Descendent.ofDescendent
        (mkAlgHom R L (TensorAlgebra.ι R
          ((RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P).symm
            (SubAdjacentLie.ofSubAdjacent.symm x)))) := by
  simpa only [ι_apply] using descendentBialgEquiv_ι P x

/-- Inverse evaluation of `EnvelopingAlgebra.descendentBialgEquiv` on `ofDescendent (ι R x)`. -/
@[grind =] theorem descendentBialgEquiv_symm_ofDescendent_ι (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (x : L) :
    (descendentBialgEquiv P).symm (HopfRB.Descendent.ofDescendent (ι R x)) =
      ι R (SubAdjacentLie.ofSubAdjacent (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x)) := by
  apply (descendentBialgEquiv P).injective
  change descendentBialgEquiv P ((descendentBialgEquiv P).symm
      (HopfRB.Descendent.ofDescendent (ι R x))) =
    descendentBialgEquiv P
      (ι R (SubAdjacentLie.ofSubAdjacent (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x)))
  rw [BialgEquiv.apply_symm_apply, descendentBialgEquiv_ι, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- Simp-normal form of `descendentBialgEquiv_symm_ofDescendent_ι`. -/
@[simp] theorem descendentBialgEquiv_symm_ofDescendent_ι' (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P] (x : L) :
    (descendentBialgEquiv P).symm
        (HopfRB.Descendent.ofDescendent (mkAlgHom R L (TensorAlgebra.ι R x))) =
      mkAlgHom R (SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P))
        (TensorAlgebra.ι R
          (SubAdjacentLie.ofSubAdjacent (RotaBaxter.LieRotaBaxterPostLie.ofLie (1 : R) P x))) := by
  simpa only [ι_apply] using descendentBialgEquiv_symm_ofDescendent_ι P x

/-- `descendentBialgEquiv P` intertwines the canonical antipode on
`U(SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P))` with the descendent antipode on
`HopfRB.Descendent (extendLieOp P)`. -/
theorem descendentBialgEquiv_antipode (P : L →ₗ[R] L)
    [RotaBaxter.IsLieRotaBaxterOp (1 : R) P]
    (u : UniversalEnvelopingAlgebra R
      (SubAdjacentLie (RotaBaxter.LieRotaBaxterPostLie (1 : R) P))) :
    descendentBialgEquiv P (HopfAlgebra.antipode R u) =
      HopfAlgebra.antipode R (descendentBialgEquiv P u) :=
  BialgHomClass.map_antipode (descendentBialgEquiv P) u

end DescendentEnveloping

end EnvelopingAlgebra

end Papers.arxiv_2011_14390
