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

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.Primitive
public import Papers.arxiv_2011_14390.GroupRB
public import TauCeti.Algebra.HopfAlgebra.Subalgebra

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.Algebra.Coalgebra.Basic

/-!
# Rota–Baxter Operators on Cocommutative Hopf Algebras

This module formalizes the core structural properties, duality, and factorization constructions for
Rota–Baxter operators on Hopf algebras from Section 2 of Maxim Goncharov's *Rota-Baxter operators
on cocommutative Hopf algebras* (`arXiv:2011.14390`):

- Algebraic identities for the Hopf adjoint action (`HopfRB.adjointAction`), the Rota–Baxter
  action (`HopfRB.rotaBaxterAction`), and the deformed product (`HopfRB.rotaBaxterMul`), including
  unit laws, evaluations on group-like and primitive elements, and counit multiplicativity.
- Preservation of group-like elements, the unit `1`, and primitive elements by Hopf Rota–Baxter
  operators (`HopfRB.map_isGroupLikeElem`, `HopfRB.IsRotaBaxterOp.map_one`,
  `HopfRB.IsRotaBaxterOp.map_isPrimitiveElem`).
- Characterization of Rota–Baxter operators on commutative Hopf algebras as bialgebra endomorphisms
  (`HopfRB.isRotaBaxterOp_iff_map_mul_of_comm`,
  `HopfRB.isRotaBaxterOp_iff_exists_bialgHom_of_comm`).
- Coalgebra compatibility of `rotaBaxterAction` and `rotaBaxterMul` on cocommutative Hopf algebras,
  the involutive dual `HopfRB.dualRotaBaxter`, and closure of Rota–Baxter operators under duality
  (`HopfRB.IsRotaBaxterOp.dualRotaBaxter`).
- The Hopf subalgebra factorization construction (`HopfRB.rotaBaxterOfHopfSubalgebraMul`,
  `HopfRB.isRotaBaxterOp_rotaBaxterOfHopfSubalgebraMul`) and the antipode example
  (`HopfRB.isRotaBaxterOp_antipode`).

## Main declarations

- `Papers.arxiv_2011_14390.HopfRB.adjointAction_one`,
  `Papers.arxiv_2011_14390.HopfRB.adjointAction_mul_right`,
  `Papers.arxiv_2011_14390.HopfRB.adjointAction_mul_left`,
  `Papers.arxiv_2011_14390.HopfRB.adjointAction_of_isGroupLikeElem`,
  `Papers.arxiv_2011_14390.HopfRB.adjointAction_of_isPrimitiveElem`.
- `Papers.arxiv_2011_14390.HopfRB.rotaBaxterAction_coalgHom_eq_adjointAction`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_one_left`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_one_right`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_of_isGroupLikeElem`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_of_isPrimitiveElem`,
  `Papers.arxiv_2011_14390.HopfRB.counit_rotaBaxterMul`.
- `Papers.arxiv_2011_14390.HopfRB.map_isGroupLikeElem`,
  `Papers.arxiv_2011_14390.HopfRB.IsRotaBaxterOp.map_one`,
  `Papers.arxiv_2011_14390.HopfRB.IsRotaBaxterOp.map_isPrimitiveElem`.
- `Papers.arxiv_2011_14390.HopfRB.adjointAction_of_comm`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_of_comm`,
  `Papers.arxiv_2011_14390.HopfRB.isRotaBaxterOp_iff_map_mul_of_comm`,
  `Papers.arxiv_2011_14390.HopfRB.isRotaBaxterOp_iff_exists_bialgHom_of_comm`.
- `Papers.arxiv_2011_14390.HopfRB.comul_rotaBaxterAction`,
  `Papers.arxiv_2011_14390.HopfRB.comul_rotaBaxterMul`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_antipode`,
  `Papers.arxiv_2011_14390.HopfRB.dualRotaBaxter`,
  `Papers.arxiv_2011_14390.HopfRB.dualRotaBaxter_involutive`,
  `Papers.arxiv_2011_14390.HopfRB.IsRotaBaxterOp.dualRotaBaxter`.
- `Papers.arxiv_2011_14390.HopfRB.rotaBaxterOfHopfSubalgebraMul`,
  `Papers.arxiv_2011_14390.HopfRB.rotaBaxterOfHopfSubalgebraMul_mul`,
  `Papers.arxiv_2011_14390.HopfRB.isRotaBaxterOp_rotaBaxterOfHopfSubalgebraMul`,
  `Papers.arxiv_2011_14390.HopfRB.isRotaBaxterOp_antipode`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §2  & Remark
  (lines 116–122): `HopfRB.adjointAction_of_comm`, `HopfRB.rotaBaxterMul_of_comm`,
  `HopfRB.isRotaBaxterOp_iff_map_mul_of_comm`,
  `HopfRB.isRotaBaxterOp_iff_exists_bialgHom_of_comm`.
- `main.tex` (`arXiv:2011.14390`), §2 Lemma 1 (lines 126–147):
  `HopfRB.map_isGroupLikeElem`, `HopfRB.IsRotaBaxterOp.map_one`,
  `HopfRB.IsRotaBaxterOp.map_isPrimitiveElem`.
- `main.tex` (`arXiv:2011.14390`), §2 Proposition 1 (lines 152–182):
  `HopfRB.comul_rotaBaxterAction`, `HopfRB.comul_rotaBaxterMul`,
  `HopfRB.dualRotaBaxter`, `HopfRB.dualRotaBaxter_involutive`,
  `HopfRB.IsRotaBaxterOp.dualRotaBaxter`.
- `main.tex` (`arXiv:2011.14390`), §2 Proposition 2 (lines 186–206):
  `HopfRB.rotaBaxterOfHopfSubalgebraMul`, `HopfRB.rotaBaxterOfHopfSubalgebraMul_mul`,
  `HopfRB.isRotaBaxterOp_rotaBaxterOfHopfSubalgebraMul`.
- `main.tex` (`arXiv:2011.14390`), §2 Corollary 1 (line 210):
  `HopfRB.rotaBaxterMul_antipode`, `HopfRB.isRotaBaxterOp_antipode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.HopfRB

open Coalgebra Bialgebra HopfAlgebra
open scoped TensorProduct ConvGroup

/-! ### 1. Hopf adjoint action, Rota–Baxter multiplication, and basic properties -/

section AdjointAndRB

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The unit `1` acts trivially under `HopfRB.adjointAction`. -/
@[simp, grind =] theorem adjointAction_one (y : H) : adjointAction R H 1 y = y := by
  let 𝓡 : Repr R (1 : H) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Algebra.TensorProduct.one_def]⟩
  rw [adjointAction_repr 𝓡 y]; simp [𝓡]

/-- Measuring identity `a ▷ (y * z) = ∑ (a₍₁₎ ▷ y) * (a₍₂₎ ▷ z)` for
`HopfRB.adjointAction`. -/
theorem adjointAction_mul_right {a : H} {ι : Type*} (𝓡 : Repr R a ι) (y z : H) :
    adjointAction R H a (y * z) =
      ∑ i ∈ 𝓡.index, adjointAction R H (𝓡.left i) y * adjointAction R H (𝓡.right i) z := by
  symm
  let g₁ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (LinearMap.mulRight R y) (antipode R)
  let g₂ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (LinearMap.mulRight R z) (antipode R)
  let φ : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H := LinearMap.mul' R H ∘ₗ TensorProduct.map g₁ g₂
  have hLHS :
      ∑ i ∈ 𝓡.index, adjointAction R H (𝓡.left i) y * adjointAction R H (𝓡.right i) z =
        φ (TensorProduct.map comul comul (comul a)) := by
    rw [← 𝓡.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjointAction_repr (ℛ R (𝓡.left i)), adjointAction_repr (ℛ R (𝓡.right i)),
      TensorProduct.map_tmul, ← (ℛ R (𝓡.left i)).eq, ← (ℛ R (𝓡.right i)).eq,
      TensorProduct.sum_tmul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hco : TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) ∘ₗ comul =
      (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TensorProduct.assoc R H H H).toLinearMap ∘ₗ comul.rTensor H ∘ₗ comul) ∘ₗ comul := by
    simp [coassoc_simps]
  have hco_a := LinearMap.congr_fun hco a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco_a
  rw [hLHS, hco_a, ← (ℛ R a).eq, map_sum, map_sum, map_sum, adjointAction_repr (ℛ R a) (y * z)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change φ ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
      ((ℛ R a).left i ⊗ₜ[R] (TensorProduct.assoc R H H H)
        (comul.rTensor H (comul ((ℛ R a).right i))))) = _
  rw [← (ℛ R ((ℛ R a).right i)).eq, map_sum, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
  have hinner : ∀ j ∈ (ℛ R ((ℛ R a).right i)).index,
      φ ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
        ((ℛ R a).left i ⊗ₜ[R] (TensorProduct.assoc R H H H)
          (comul ((ℛ R ((ℛ R a).right i)).left j) ⊗ₜ[R] (ℛ R ((ℛ R a).right i)).right j))) =
        (ℛ R a).left i * (y * z) *
          antipode R (counit (R := R) ((ℛ R ((ℛ R a).right i)).left j) •
            (ℛ R ((ℛ R a).right i)).right j) := by
    intro j _
    let v := (ℛ R ((ℛ R a).right i)).left j
    let w := (ℛ R ((ℛ R a).right i)).right j
    rw [← (ℛ R v).eq, TensorProduct.sum_tmul, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    have hterms : ∀ k ∈ (ℛ R v).index,
        φ ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
          ((ℛ R a).left i ⊗ₜ[R] (TensorProduct.assoc R H H H)
            (((ℛ R v).left k ⊗ₜ[R] (ℛ R v).right k) ⊗ₜ[R] w))) =
          (ℛ R a).left i * y * (antipode R ((ℛ R v).left k) * (ℛ R v).right k) * z *
            antipode R w := fun k _ ↦ by
      change ((ℛ R a).left i * y * antipode R ((ℛ R v).left k)) *
        ((ℛ R v).right k * z * antipode R w) = _
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl hterms, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_antipode_mul_eq_smul (ℛ R v), mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
      map_smul, mul_smul_comm]
    simp only [v, w, mul_assoc]
  have hinner' : ∀ j ∈ (ℛ R ((ℛ R a).right i)).index,
      φ ((TensorProduct.assoc R H H (H ⊗[R] H)).symm
        ((ℛ R a).left i ⊗ₜ[R] (TensorProduct.assoc R H H H)
          (comul.rTensor H ((ℛ R ((ℛ R a).right i)).left j ⊗ₜ[R]
            (ℛ R ((ℛ R a).right i)).right j)))) =
        (ℛ R a).left i * (y * z) *
          antipode R (counit (R := R) ((ℛ R ((ℛ R a).right i)).left j) •
            (ℛ R ((ℛ R a).right i)).right j) := fun j hj ↦ by
    rw [LinearMap.rTensor_tmul]; exact hinner j hj
  rw [Finset.sum_congr rfl hinner', ← Finset.mul_sum, ← map_sum,
    sum_counit_smul (ℛ R ((ℛ R a).right i))]

/-- Left module law `(a * b) ▷ y = a ▷ (b ▷ y)` for `HopfRB.adjointAction`. -/
theorem adjointAction_mul_left (a b y : H) :
    adjointAction R H (a * b) y = adjointAction R H a (adjointAction R H b y) := by
  rw [adjointAction_repr ((ℛ R a).mul (ℛ R b)) y, adjointAction_repr (ℛ R a),
    adjointAction_repr (ℛ R b)]
  simp only [Repr.mul_index, Repr.mul_left, Repr.mul_right, Finset.sum_product,
    antipode_mul_antidistrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- On a group-like element `g`, `adjointAction R H g y = g * y * S g`. -/
theorem adjointAction_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem R g) (y : H) :
    adjointAction R H g y = g * y * antipode R g := by
  let 𝓡 : Repr R g Unit := ⟨{()}, fun _ ↦ g, fun _ ↦ g, by simp [hg.comul_eq_tmul_self]⟩
  rw [adjointAction_repr 𝓡 y]; simp [𝓡]

/-- For a coalgebra endomorphism `B : H →ₗc[R] H`, `rotaBaxterAction B x y` equals
`adjointAction R H (B x) y`. -/
@[simp, grind =] theorem rotaBaxterAction_coalgHom_eq_adjointAction (B : H →ₗc[R] H) (x y : H) :
    rotaBaxterAction (B : H →ₗ[R] H) x y = adjointAction R H (B x) y := by
  rw [rotaBaxterAction_repr (B : H →ₗ[R] H) (ℛ R x) y,
    adjointAction_repr ((ℛ R x).induced B) y]
  rfl

/-- Left identity law `rotaBaxterMul B 1 y = y` whenever `B 1 = 1`. -/
@[simp, grind =] theorem rotaBaxterMul_one_left (B : H →ₗ[R] H) (h1 : B 1 = 1) (y : H) :
    rotaBaxterMul B 1 y = y := by
  let 𝓡 : Repr R (1 : H) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Algebra.TensorProduct.one_def]⟩
  rw [rotaBaxterMul_repr B 𝓡 y]
  simp only [𝓡, Finset.sum_singleton, one_mul]
  rw [rotaBaxterAction_repr B 𝓡 y]
  simp [𝓡, h1]

/-- Right identity law `rotaBaxterMul B x 1 = x` for any coalgebra endomorphism
`B : H →ₗc[R] H`. -/
@[simp, grind =] theorem rotaBaxterMul_one_right (B : H →ₗc[R] H) (x : H) :
    rotaBaxterMul (B : H →ₗ[R] H) x 1 = x := by
  rw [rotaBaxterMul_repr (B : H →ₗ[R] H) (ℛ R x) 1]
  have hterm : ∀ i ∈ (ℛ R x).index,
      (ℛ R x).left i * rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).right i) 1 =
        counit (R := R) ((ℛ R x).right i) • (ℛ R x).left i := by
    intro i _
    rw [rotaBaxterAction_coalgHom_eq_adjointAction,
      adjointAction_repr (ℛ R (B ((ℛ R x).right i))) 1]
    simp only [mul_one, sum_mul_antipode_eq_smul, CoalgHomClass.counit_comp_apply,
      mul_smul_comm, mul_one]
  rw [Finset.sum_congr rfl hterm, sum_smul_counit (ℛ R x)]

/-- On a group-like element `g` and coalgebra endomorphism `B`,
`rotaBaxterMul B g y = g * B g * y * S(B g)`. -/
theorem rotaBaxterMul_of_isGroupLikeElem (B : H →ₗc[R] H) {g : H} (hg : IsGroupLikeElem R g)
    (y : H) : rotaBaxterMul B.toLinearMap g y = g * B g * y * antipode R (B g) := by
  let 𝓡 : Repr R g Unit := ⟨{()}, fun _ ↦ g, fun _ ↦ g, by simp [hg.comul_eq_tmul_self]⟩
  rw [rotaBaxterMul_repr B.toLinearMap 𝓡 y]
  simp only [𝓡, Finset.sum_singleton, CoalgHom.toLinearMap_eq_ofClass,
    rotaBaxterAction_coalgHom_eq_adjointAction]
  rw [adjointAction_of_isGroupLikeElem (hg.map B)]
  simp only [mul_assoc]

/-- The counit is multiplicative with respect to `rotaBaxterMul B` for any coalgebra endomorphism
`B : H →ₗc[R] H`. -/
@[simp, grind =] theorem counit_rotaBaxterMul (B : H →ₗc[R] H) (x y : H) :
    counit (R := R) (rotaBaxterMul (B : H →ₗ[R] H) x y) =
      counit (R := R) x * counit (R := R) y := by
  rw [rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).right i)) y]
  simp only [map_sum, counit_mul, counit_antipode]
  have hB : ∀ z : H, counit (R := R) ((B : H →ₗ[R] H) z) = counit (R := R) z :=
    fun z ↦ CoalgHomClass.counit_comp_apply B z
  have hce : ∀ a : H, ∑ i ∈ (ℛ R a).index,
      counit (R := R) ((ℛ R a).left i) * counit (R := R) ((ℛ R a).right i) = counit (R := R) a :=
    fun a ↦ by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        congrArg (counit (R := R)) (sum_counit_smul (ℛ R a))
  have hstep : ∀ i ∈ (ℛ R x).index,
      ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
        counit (R := R) ((ℛ R x).left i) *
          counit (R := R) ((B : H →ₗ[R] H) ((ℛ R ((ℛ R x).right i)).left j)) *
          counit (R := R) y *
          counit (R := R) ((B : H →ₗ[R] H) ((ℛ R ((ℛ R x).right i)).right j)) =
      counit (R := R) ((ℛ R x).left i) * counit (R := R) ((ℛ R x).right i) * counit (R := R) y := by
    intro i _
    simp only [hB]
    calc _ = counit (R := R) ((ℛ R x).left i) *
            (∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
              counit (R := R) ((ℛ R ((ℛ R x).right i)).left j) *
                counit (R := R) ((ℛ R ((ℛ R x).right i)).right j)) * counit (R := R) y := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hce]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hce]

/-- Every Rota–Baxter operator on a Hopf algebra satisfies `B 1 = 1`. -/
@[simp, grind =] theorem IsRotaBaxterOp.map_one {B : H →ₗc[R] H} (hB : IsRotaBaxterOp B) :
    B 1 = 1 := by
  have hg : IsGroupLikeElem R (B 1) := (IsGroupLikeElem.one (R := R) (A := H)).map B
  have h1 : B 1 * B 1 = B 1 := by
    rw [hB.map_mul_rotaBaxter 1 1, rotaBaxterMul_one_right B 1]
  have hinv := congrArg (fun z ↦ z * antipode R (B 1)) h1
  simp only [mul_assoc, hg.mul_antipode_cancel, mul_one] at hinv
  exact hinv

/-- Every Rota–Baxter operator on a Hopf algebra preserves primitive elements. -/
theorem IsRotaBaxterOp.map_isPrimitiveElem {B : H →ₗc[R] H} (hB : IsRotaBaxterOp B) {x : H}
    (hx : IsPrimitiveElem R x) : IsPrimitiveElem R (B x) where
  counit_eq_zero := by rw [CoalgHomClass.counit_comp_apply, hx.counit_eq_zero]
  comul_eq_tmul_add_tmul := by
    rw [← CoalgHomClass.map_comp_comul_apply, hx.comul_eq_tmul_add_tmul, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    change B 1 ⊗ₜ[R] B x + B x ⊗ₜ[R] B 1 = 1 ⊗ₜ[R] B x + B x ⊗ₜ[R] 1
    rw [hB.map_one]

end AdjointAndRB

section CoalgGroupLike

/-- Any coalgebra homomorphism preserves group-like elements. -/
theorem map_isGroupLikeElem {R C D : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) {g : C} (hg : IsGroupLikeElem R g) : IsGroupLikeElem R (f g) :=
  hg.map f

end CoalgGroupLike

section RingPrimitive

variable {R H : Type*} [CommSemiring R] [Ring H] [HopfAlgebra R H]

/-- On a primitive element `a`, `adjointAction R H a y = a * y - y * a`. -/
theorem adjointAction_of_isPrimitiveElem {a : H} (ha : IsPrimitiveElem R a) (y : H) :
    adjointAction R H a y = a * y - y * a := by
  let 𝓡 : Repr R a Bool :=
    ⟨Finset.univ, fun b ↦ cond b 1 a, fun b ↦ cond b a 1, by
      simp [ha.comul_eq_tmul_add_tmul, add_comm]⟩
  rw [adjointAction_repr 𝓡 y]
  simp [𝓡, ha.antipode_eq_neg, sub_eq_add_neg, add_comm]

/-- On a primitive element `x` with `B 1 = 1` and `B x` primitive,
`rotaBaxterMul B x y = x * y + (B x * y - y * B x)`. -/
theorem rotaBaxterMul_of_isPrimitiveElem (B : H →ₗ[R] H) (h1 : B 1 = 1) {x : H}
    (hx : IsPrimitiveElem R x) (hBx : IsPrimitiveElem R (B x)) (y : H) :
    rotaBaxterMul B x y = x * y + (B x * y - y * B x) := by
  let 𝓡 : Repr R x Bool :=
    ⟨Finset.univ, fun b ↦ cond b 1 x, fun b ↦ cond b x 1, by
      simp [hx.comul_eq_tmul_add_tmul, add_comm]⟩
  let 𝓡1 : Repr R (1 : H) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Algebra.TensorProduct.one_def]⟩
  rw [rotaBaxterMul_repr B 𝓡 y]
  simp only [𝓡, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, one_mul]
  rw [rotaBaxterAction_repr B 𝓡 y, rotaBaxterAction_repr B 𝓡1 y]
  simp only [𝓡, 𝓡1, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Finset.sum_singleton,
    h1, one_mul, antipode_one, mul_one, hBx.antipode_eq_neg, mul_neg]
  abel

end RingPrimitive

/-! ### 2. Commutative Hopf algebras -/

section Commutative

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

/-- On a commutative Hopf algebra `H`, `adjointAction R H a y = counit a • y`. -/
theorem adjointAction_of_comm (a y : H) : adjointAction R H a y = counit (R := R) a • y := by
  rw [adjointAction_repr (ℛ R a) y]
  have h : ∑ i ∈ (ℛ R a).index, (ℛ R a).left i * y * antipode R ((ℛ R a).right i) =
      (∑ i ∈ (ℛ R a).index, (ℛ R a).left i * antipode R ((ℛ R a).right i)) * y := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, sum_mul_antipode_eq_smul (ℛ R a), smul_mul_assoc, one_mul]

/-- On a commutative Hopf algebra `H`, `rotaBaxterMul B x y = x * y` for any coalgebra
endomorphism `B : H →ₗc[R] H`. -/
@[simp, grind =] theorem rotaBaxterMul_of_comm (B : H →ₗc[R] H) (x y : H) :
    rotaBaxterMul (B : H →ₗ[R] H) x y = x * y := by
  rw [rotaBaxterMul_repr (B : H →ₗ[R] H) (ℛ R x) y]
  have hterm : ∀ i ∈ (ℛ R x).index,
      (ℛ R x).left i * rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).right i) y =
        (counit (R := R) ((ℛ R x).right i) • (ℛ R x).left i) * y := by
    intro i _
    rw [rotaBaxterAction_coalgHom_eq_adjointAction, adjointAction_of_comm,
      CoalgHomClass.counit_comp_apply, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_smul_counit (ℛ R x)]

/-- On a commutative Hopf algebra `H`, a coalgebra endomorphism `B : H →ₗc[R] H` is a Rota–Baxter
operator if and only if `B` is multiplicative (`B (x * y) = B x * B y`). -/
theorem isRotaBaxterOp_iff_map_mul_of_comm (B : H →ₗc[R] H) :
    IsRotaBaxterOp B ↔ ∀ x y : H, B (x * y) = B x * B y := by
  simp only [isRotaBaxterOp_iff, rotaBaxterMul_of_comm, eq_comm]

/-- On a commutative Hopf algebra `H`, a coalgebra endomorphism `B : H →ₗc[R] H` is a Rota–Baxter
operator if and only if it underlies a bialgebra endomorphism `H →ₐc[R] H`. -/
theorem isRotaBaxterOp_iff_exists_bialgHom_of_comm (B : H →ₗc[R] H) :
    IsRotaBaxterOp B ↔ ∃ f : H →ₐc[R] H, f.toCoalgHom = B := by
  constructor
  · intro hB
    refine ⟨{ toCoalgHom := B
              map_one' := hB.map_one
              map_mul' := (isRotaBaxterOp_iff_map_mul_of_comm B).mp hB }, rfl⟩
  · rintro ⟨f, rfl⟩
    exact (isRotaBaxterOp_iff_map_mul_of_comm f.toCoalgHom).mpr fun x y ↦ map_mul f x y

end Commutative

/-! ### 3. Coalgebra compatibility of `rotaBaxterMul` and the dual operator -/

section CocommAndDual

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [IsCocomm R H]

private lemma tensorTensorTensorComm_comp_comul4 :
    (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
      TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) ∘ₗ comul =
    TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) ∘ₗ comul := by
  simp [coassoc_simps]

private lemma comul_antipode_cocomm (a : H) :
    comul (R := R) (antipode R a) = TensorProduct.map (antipode R) (antipode R) (comul a) :=
  (CoalgHomClass.map_comp_comul_apply (antipodeCoalgEquivOfIsCocomm R H) a).symm

/-- On a cocommutative Hopf algebra, comultiplication distributes over `rotaBaxterAction B` for any
coalgebra endomorphism `B : H →ₗc[R] H`. -/
theorem comul_rotaBaxterAction (B : H →ₗc[R] H) (x y : H) :
    comul (R := R) (rotaBaxterAction (B : H →ₗ[R] H) x y) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).left i) ((ℛ R y).left j) ⊗ₜ[R]
          rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).right i) ((ℛ R y).right j) := by
  rw [rotaBaxterAction_coalgHom_eq_adjointAction]
  let M : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    LinearMap.mul' R (H ⊗[R] H) ∘ₗ
      TensorProduct.map (LinearMap.mulRight R (comul (R := R) y))
        (TensorProduct.map (antipode R) (antipode R))
  have hLHS : comul (R := R) (adjointAction R H (B x) y) =
      M (TensorProduct.map comul comul (comul (B x))) := by
    rw [adjointAction_repr (ℛ R (B x)) y, map_sum, ← (ℛ R (B x)).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, comul_mul, comul_mul, comul_antipode_cocomm]
    rfl
  have hRHS : ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).left i) ((ℛ R y).left j) ⊗ₜ[R]
          rotaBaxterAction (B : H →ₗ[R] H) ((ℛ R x).right i) ((ℛ R y).right j) =
      M ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
        (TensorProduct.map comul comul (comul (B x)))) := by
    have hBx : comul (R := R) (B x) =
        ∑ i ∈ (ℛ R x).index, B ((ℛ R x).left i) ⊗ₜ[R] B ((ℛ R x).right i) :=
      ((ℛ R x).induced B).eq.symm
    rw [hBx, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul,
      ← (ℛ R (B ((ℛ R x).left i))).eq, ← (ℛ R (B ((ℛ R x).right i))).eq,
      TensorProduct.sum_tmul, map_sum, map_sum]
    simp only [rotaBaxterAction_coalgHom_eq_adjointAction,
      adjointAction_repr (ℛ R (B ((ℛ R x).left i))),
      adjointAction_repr (ℛ R (B ((ℛ R x).right i)))]
    simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change ∑ j ∈ (ℛ R y).index, _ =
      (((ℛ R (B ((ℛ R x).left i))).left k ⊗ₜ[R] (ℛ R (B ((ℛ R x).right i))).left l) *
        comul (R := R) y) *
      (antipode R ((ℛ R (B ((ℛ R x).left i))).right k) ⊗ₜ[R]
        antipode R ((ℛ R (B ((ℛ R x).right i))).right l))
    rw [← (ℛ R y).eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Algebra.TensorProduct.tmul_mul_tmul]
  have hco4 := LinearMap.congr_fun (tensorTensorTensorComm_comp_comul4 (R := R) (H := H)) (B x)
  simp only [LinearMap.comp_apply] at hco4
  rw [hLHS, hRHS, hco4]

/-- On a cocommutative Hopf algebra `H`, comultiplication distributes over `rotaBaxterMul B` for
any coalgebra endomorphism `B : H →ₗc[R] H`. -/
theorem comul_rotaBaxterMul (B : H →ₗc[R] H) (x y : H) :
    comul (R := R) (rotaBaxterMul B.toLinearMap x y) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        rotaBaxterMul B.toLinearMap ((ℛ R x).left i) ((ℛ R y).left j) ⊗ₜ[R]
          rotaBaxterMul B.toLinearMap ((ℛ R x).right i) ((ℛ R y).right j) := by
  let act2 : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
    ∑ j ∈ (ℛ R y).index,
      TensorProduct.map
        ((rotaBaxterAction B.toLinearMap).flip ((ℛ R y).left j))
        ((rotaBaxterAction B.toLinearMap).flip ((ℛ R y).right j))
  let M : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    LinearMap.mul' R (H ⊗[R] H) ∘ₗ act2.lTensor (H ⊗[R] H)
  have hact2_comul : ∀ b : H, act2 (comul (R := R) b) =
      comul (R := R) (rotaBaxterAction B.toLinearMap b y) := fun b ↦ by
    rw [CoalgHom.toLinearMap_eq_ofClass, comul_rotaBaxterAction B b y, ← (ℛ R b).eq,
      LinearMap.sum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hLHS : comul (R := R) (rotaBaxterMul B.toLinearMap x y) =
      M (TensorProduct.map comul comul (comul x)) := by
    rw [rotaBaxterMul_repr B.toLinearMap (ℛ R x) y, map_sum, ← (ℛ R x).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, comul_mul, ← hact2_comul]
    rfl
  have hRHS : ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        rotaBaxterMul B.toLinearMap ((ℛ R x).left i) ((ℛ R y).left j) ⊗ₜ[R]
          rotaBaxterMul B.toLinearMap ((ℛ R x).right i) ((ℛ R y).right j) =
      M ((TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
        (TensorProduct.map comul comul (comul x))) := by
    conv_rhs => rw [← (ℛ R x).eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, ← (ℛ R ((ℛ R x).left i)).eq, ← (ℛ R ((ℛ R x).right i)).eq,
      TensorProduct.sum_tmul, map_sum, map_sum]
    simp only [rotaBaxterMul_repr B.toLinearMap (ℛ R ((ℛ R x).left i)),
      rotaBaxterMul_repr B.toLinearMap (ℛ R ((ℛ R x).right i))]
    simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change ∑ j ∈ (ℛ R y).index, _ =
      ((ℛ R ((ℛ R x).left i)).left k ⊗ₜ[R] (ℛ R ((ℛ R x).right i)).left l) *
        act2 ((ℛ R ((ℛ R x).left i)).right k ⊗ₜ[R] (ℛ R ((ℛ R x).right i)).right l)
    rw [LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [TensorProduct.map_tmul, LinearMap.flip_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
  have hco4 := LinearMap.congr_fun (tensorTensorTensorComm_comp_comul4 (R := R) (H := H)) x
  simp only [LinearMap.comp_apply] at hco4
  rw [hLHS, hRHS, hco4]

/-- For the antipode on a cocommutative Hopf algebra, `rotaBaxterMul (antipode R) x y = y * x`. -/
@[simp, grind =] theorem rotaBaxterMul_antipode (x y : H) :
    rotaBaxterMul (antipode R) x y = y * x := by
  rw [rotaBaxterMul_triple_repr_left (antipode R) (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).left i)) y]
  have hcancel : ∀ i ∈ (ℛ R x).index,
      ∑ j ∈ (ℛ R ((ℛ R x).left i)).index,
        (ℛ R ((ℛ R x).left i)).left j * antipode R ((ℛ R ((ℛ R x).left i)).right j) * y *
          antipode R (antipode R ((ℛ R x).right i)) =
        y * (counit (R := R) ((ℛ R x).left i) • (ℛ R x).right i) := by
    intro i _
    rw [antipode_antipode_of_isCocomm, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_congr rfl hcancel, ← Finset.mul_sum, sum_counit_smul (ℛ R x)]

/-- The dual coalgebra endomorphism `B̃(x) = S(x₍₁₎) * B(S(x₍₂₎))` of `B : H →ₗc[R] H` on a
cocommutative Hopf algebra `H`, defined in the convolution group `WithConv (H →ₗc[R] H)`. -/
noncomputable def dualRotaBaxter (B : H →ₗc[R] H) : H →ₗc[R] H :=
  (WithConv.toConv (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom *
    WithConv.toConv (B.comp (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom)).ofConv

/-- Unfolding formula for `HopfRB.dualRotaBaxter`. -/
theorem dualRotaBaxter_def (B : H →ₗc[R] H) :
    dualRotaBaxter B =
      (WithConv.toConv (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom *
        WithConv.toConv (B.comp (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom)).ofConv := rfl

/-- Sweedler representation formula `dualRotaBaxter B x = ∑ S(x₍₁₎) * B(S(x₍₂₎))`. -/
theorem dualRotaBaxter_repr (B : H →ₗc[R] H) {x : H} {ι : Type*} (𝓡 : Repr R x ι) :
    dualRotaBaxter B x =
      ∑ i ∈ 𝓡.index, antipode R (𝓡.left i) * B (antipode R (𝓡.right i)) :=
  ConvGroup.convMul_apply_repr 𝓡
    (WithConv.toConv (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom)
    (WithConv.toConv (B.comp (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom))

private lemma dualRotaBaxter_conv_mul (B : H →ₗc[R] H) :
    WithConv.toConv (CoalgHom.id R H) * WithConv.toConv (dualRotaBaxter B) =
      WithConv.toConv (B.comp (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom) := by
  have hS : (WithConv.toConv (CoalgHom.id R H))⁻¹ =
      WithConv.toConv (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom := by
    apply WithConv.ofConv_injective; ext x; rfl
  rw [dualRotaBaxter_def, WithConv.toConv_ofConv, ← hS, ← mul_assoc,
    mul_inv_cancel (G := WithConv (H →ₗc[R] H)), one_mul]

/-- Taking the Hopf Rota–Baxter dual twice recovers `B`. -/
@[simp, grind =] theorem dualRotaBaxter_involutive (B : H →ₗc[R] H) :
    dualRotaBaxter (dualRotaBaxter B) = B := by
  let S := (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom
  have hcomp : ∀ f g : H →ₗc[R] H,
      ((WithConv.toConv f * WithConv.toConv g).ofConv).comp S =
        (WithConv.toConv (f.comp S) * WithConv.toConv (g.comp S)).ofConv := fun f g ↦ by
    apply CoalgHom.linearMapOfClass_injective
    apply WithConv.toConv_injective
    change WithConv.toConv (((WithConv.toConv f * WithConv.toConv g).ofConv : H →ₗ[R] H) ∘ₗ
        (S : H →ₗ[R] H)) =
      WithConv.toConv ((WithConv.toConv (f.comp S) * WithConv.toConv (g.comp S)).ofConv : H →ₗ[R] H)
    rw [ConvGroup.toLinearMap_convMul]
    apply WithConv.ofConv_injective
    have hmul : ((WithConv.toConv f * WithConv.toConv g).ofConv : H →ₗ[R] H) =
        (WithConv.toConv (f : H →ₗ[R] H) * WithConv.toConv (g : H →ₗ[R] H)).ofConv :=
      congrArg WithConv.ofConv
        (ConvGroup.toLinearMap_convMul (WithConv.toConv f) (WithConv.toConv g))
    rw [hmul, ← CoalgHom.toLinearMap_eq_ofClass S, LinearMap.convMul_comp_coalgHom_distrib]
    rfl
  have hSS : (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom.comp S = CoalgHom.id R H := by
    ext x; exact antipode_antipode_of_isCocomm x
  have hSinv : WithConv.toConv S * WithConv.toConv (CoalgHom.id R H) = 1 := by
    have h : (WithConv.toConv (CoalgHom.id R H))⁻¹ = WithConv.toConv S := by
      apply WithConv.ofConv_injective; ext x; rfl
    rw [← h, inv_mul_cancel (G := WithConv (H →ₗc[R] H))]
  apply WithConv.toConv_injective
  rw [dualRotaBaxter_def, WithConv.toConv_ofConv, dualRotaBaxter_def, hcomp,
    CoalgHom.comp_assoc, hSS, CoalgHom.comp_id, WithConv.toConv_ofConv, ← mul_assoc, hSinv,
    one_mul]

private lemma antipode_rotaBaxterMul_dual (B : H →ₗc[R] H) (x y : H) :
    antipode R (rotaBaxterMul (dualRotaBaxter B).toLinearMap x y) =
      rotaBaxterMul B.toLinearMap (antipode R x) (antipode R y) := by
  let Bt := dualRotaBaxter B
  let S := (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom
  have h_id_Bt : ∀ a : H,
      ∑ i ∈ (ℛ R a).index, (ℛ R a).left i * Bt ((ℛ R a).right i) = B (antipode R a) := fun a ↦ by
    have h := congrArg (fun φ : WithConv (H →ₗc[R] H) ↦ φ a) (dualRotaBaxter_conv_mul B)
    rwa [ConvGroup.convMul_apply_repr (ℛ R a)] at h
  rw [rotaBaxterMul_triple_repr_left Bt.toLinearMap (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).left i)) y,
    map_sum]
  have hLHS_step : ∀ i ∈ (ℛ R x).index,
      antipode R (∑ j ∈ (ℛ R ((ℛ R x).left i)).index,
        (ℛ R ((ℛ R x).left i)).left j * Bt.toLinearMap ((ℛ R ((ℛ R x).left i)).right j) * y *
          antipode R (Bt.toLinearMap ((ℛ R x).right i))) =
      ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
        antipode R ((ℛ R ((ℛ R x).right i)).left j) *
          B (antipode R ((ℛ R ((ℛ R x).right i)).right j)) * antipode R y *
          antipode R (B (antipode R ((ℛ R x).left i))) := by
    intro i _
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change antipode R ((∑ j ∈ (ℛ R ((ℛ R x).left i)).index,
        (ℛ R ((ℛ R x).left i)).left j * Bt ((ℛ R ((ℛ R x).left i)).right j)) * y *
        antipode R (Bt ((ℛ R x).right i))) = _
    rw [h_id_Bt ((ℛ R x).left i), antipode_mul_antidistrib, antipode_mul_antidistrib,
      antipode_antipode_of_isCocomm, ← mul_assoc, dualRotaBaxter_repr B (ℛ R ((ℛ R x).right i)),
      Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl hLHS_step]
  change _ = rotaBaxterMul B.toLinearMap (S x) (antipode R y)
  rw [rotaBaxterMul_triple_repr_left B.toLinearMap ((ℛ R x).induced S)
      (fun i ↦ (ℛ R ((ℛ R x).left i)).induced S) (antipode R y)]
  let φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map (antipode R)
      (LinearMap.mul' R H ∘ₗ TensorProduct.map
        (LinearMap.mulRight R (antipode R y) ∘ₗ B.toLinearMap ∘ₗ antipode R)
        (antipode R ∘ₗ B.toLinearMap ∘ₗ antipode R))
  have hφ : ∀ a b c : H,
      φ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
        antipode R a * B (antipode R b) * antipode R y * antipode R (B (antipode R c)) :=
    fun _ _ _ ↦ by
      change antipode R _ * (B (antipode R _) * antipode R y * antipode R (B (antipode R _))) = _
      simp only [mul_assoc]
  have hLHS_φ :
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
        antipode R ((ℛ R ((ℛ R x).right i)).left j) *
          B (antipode R ((ℛ R ((ℛ R x).right i)).right j)) * antipode R y *
          antipode R (B (antipode R ((ℛ R x).left i))) =
      φ ((TensorProduct.assoc R H H H).toLinearMap
        ((TensorProduct.comm R H (H ⊗[R] H)).toLinearMap (comul.lTensor H (comul x)))) := by
    rw [← (ℛ R x).eq, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum,
      map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (hφ _ _ _).symm
  have hRHS_φ :
      ∑ i ∈ ((ℛ R x).induced S).index, ∑ j ∈ ((ℛ R ((ℛ R x).left i)).induced S).index,
        ((ℛ R ((ℛ R x).left i)).induced S).left j *
          B.toLinearMap (((ℛ R ((ℛ R x).left i)).induced S).right j) * antipode R y *
          antipode R (B.toLinearMap (((ℛ R x).induced S).right i)) =
      φ (comul.lTensor H (comul x)) := by
    rw [← (ℛ R x).eq, map_sum, map_sum]
    have hco := congrArg φ (sum_tmul_tmul_eq (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).left i))
      (fun i ↦ ℛ R ((ℛ R x).right i)))
    simp only [map_sum, hφ] at hco
    have hR : ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
          antipode R ((ℛ R x).left i) * B (antipode R ((ℛ R ((ℛ R x).right i)).left j)) *
            antipode R y * antipode R (B (antipode R ((ℛ R ((ℛ R x).right i)).right j))) =
        ∑ i ∈ (ℛ R x).index, φ (comul.lTensor H ((ℛ R x).left i ⊗ₜ[R] (ℛ R x).right i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.lTensor_tmul, ← (ℛ R ((ℛ R x).right i)).eq, TensorProduct.tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (hφ _ _ _).symm
    rw [← hR, ← hco]; rfl
  have hco3 :
      (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
        (TensorProduct.comm R H (H ⊗[R] H)).toLinearMap ∘ₗ comul.lTensor H ∘ₗ comul =
      comul.lTensor H ∘ₗ comul := by
    simp [coassoc_simps]
  have hco3_x := LinearMap.congr_fun hco3 x
  simp only [LinearMap.comp_apply] at hco3_x
  rw [hLHS_φ, hco3_x, ← hRHS_φ]

/-- For any Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`, its dual
`HopfRB.dualRotaBaxter B` is also a Rota–Baxter operator on `H`. -/
theorem IsRotaBaxterOp.dualRotaBaxter {B : H →ₗc[R] H} (hB : IsRotaBaxterOp B) :
    IsRotaBaxterOp (HopfRB.dualRotaBaxter B) where
  map_mul_rotaBaxter x y := by
    let Bt := HopfRB.dualRotaBaxter B
    let S := (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom
    let hrepr : Repr R (rotaBaxterMul Bt.toLinearMap x y) ((H × H) × (H × H)) :=
      ⟨(ℛ R x).index ×ˢ (ℛ R y).index,
        fun p ↦ rotaBaxterMul Bt.toLinearMap ((ℛ R x).left p.1) ((ℛ R y).left p.2),
        fun p ↦ rotaBaxterMul Bt.toLinearMap ((ℛ R x).right p.1) ((ℛ R y).right p.2),
        by rw [Finset.sum_product, comul_rotaBaxterMul Bt x y]⟩
    symm
    change Bt (rotaBaxterMul Bt.toLinearMap x y) = Bt x * Bt y
    rw [dualRotaBaxter_repr B hrepr]
    simp only [hrepr, Finset.sum_product]
    have h1 : ∀ i ∈ (ℛ R x).index, ∀ j ∈ (ℛ R y).index,
        antipode R (rotaBaxterMul Bt.toLinearMap ((ℛ R x).left i) ((ℛ R y).left j)) *
          B (antipode R (rotaBaxterMul Bt.toLinearMap ((ℛ R x).right i) ((ℛ R y).right j))) =
        rotaBaxterMul B.toLinearMap (antipode R ((ℛ R x).left i)) (antipode R ((ℛ R y).left j)) *
          (B (antipode R ((ℛ R x).right i)) * B (antipode R ((ℛ R y).right j))) :=
      fun _ _ _ _ ↦ by
        rw [antipode_rotaBaxterMul_dual B, antipode_rotaBaxterMul_dual B,
          CoalgHom.toLinearMap_eq_ofClass B, ← hB.map_mul_rotaBaxter]
    rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ h1 i hi j hj]
    let g₁ : H ⊗[R] H →ₗ[R] H :=
      LinearMap.mul' R H ∘ₗ TensorProduct.map (antipode R) (B.toLinearMap ∘ₗ antipode R)
    let g₂ : H ⊗[R] H →ₗ[R] H :=
      LinearMap.mul' R H ∘ₗ
        TensorProduct.map (antipode R ∘ₗ B.toLinearMap ∘ₗ antipode R) (B.toLinearMap ∘ₗ antipode R)
    let ψ : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
      ∑ j ∈ (ℛ R y).index,
        LinearMap.mul' R H ∘ₗ TensorProduct.map
          (LinearMap.mulRight R (antipode R ((ℛ R y).left j)) ∘ₗ g₁)
          (LinearMap.mulRight R (B (antipode R ((ℛ R y).right j))) ∘ₗ g₂)
    have hψ_tmul : ∀ a₁ a₂ a₃ a₄ : H,
        ψ ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] (a₃ ⊗ₜ[R] a₄)) =
          ∑ j ∈ (ℛ R y).index,
            antipode R a₁ * B (antipode R a₂) * antipode R ((ℛ R y).left j) *
              (antipode R (B (antipode R a₃)) * B (antipode R a₄)) *
              B (antipode R ((ℛ R y).right j)) := fun _ _ _ _ ↦ by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        change (antipode R _ * B (antipode R _) * antipode R _) *
          (antipode R (B (antipode R _)) * B (antipode R _) * B (antipode R _)) = _
        simp only [mul_assoc]
    have hLHS_ψ :
        ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
          rotaBaxterMul B.toLinearMap (antipode R ((ℛ R x).left i)) (antipode R ((ℛ R y).left j)) *
            (B (antipode R ((ℛ R x).right i)) * B (antipode R ((ℛ R y).right j))) =
        ψ ((TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap
            ((comul.rTensor H ∘ₗ comul).rTensor H (comul x))) := by
      rw [← (ℛ R x).eq, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply]
      change _ = ψ ((TensorProduct.assoc R (H ⊗[R] H) H H)
        (comul.rTensor H (comul ((ℛ R x).left i)) ⊗ₜ[R] (ℛ R x).right i))
      rw [← (ℛ R ((ℛ R x).left i)).eq, map_sum, TensorProduct.sum_tmul, map_sum, map_sum]
      have hterm :
          ∑ j ∈ (ℛ R y).index,
            rotaBaxterMul B.toLinearMap (antipode R ((ℛ R x).left i))
              (antipode R ((ℛ R y).left j)) *
              (B (antipode R ((ℛ R x).right i)) * B (antipode R ((ℛ R y).right j))) =
          ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
            ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).left k)).index,
              ψ (((ℛ R ((ℛ R ((ℛ R x).left i)).left k)).left l ⊗ₜ[R]
                  (ℛ R ((ℛ R ((ℛ R x).left i)).left k)).right l) ⊗ₜ[R]
                ((ℛ R ((ℛ R x).left i)).right k ⊗ₜ[R] (ℛ R x).right i)) := by
        have hrb_i : ∀ j ∈ (ℛ R y).index,
            rotaBaxterMul B.toLinearMap (antipode R ((ℛ R x).left i))
              (antipode R ((ℛ R y).left j)) =
            ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
              ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).left k)).index,
                antipode R ((ℛ R ((ℛ R ((ℛ R x).left i)).left k)).left l) *
                  B (antipode R ((ℛ R ((ℛ R ((ℛ R x).left i)).left k)).right l)) *
                  antipode R ((ℛ R y).left j) *
                  antipode R (B (antipode R ((ℛ R ((ℛ R x).left i)).right k))) := fun j _ ↦
          rotaBaxterMul_triple_repr_left B.toLinearMap
            ((ℛ R ((ℛ R x).left i)).induced S)
            (fun k ↦ (ℛ R ((ℛ R ((ℛ R x).left i)).left k)).induced S)
            (antipode R ((ℛ R y).left j))
        simp_rw [hψ_tmul]
        rw [Finset.sum_congr rfl fun j hj ↦ congrArg (· * _) (hrb_i j hj)]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]
      rw [hterm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.rTensor_tmul, ← (ℛ R ((ℛ R ((ℛ R x).left i)).left k)).eq,
        TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hco4 :
        (TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap ∘ₗ
          (comul.rTensor H ∘ₗ comul).rTensor H ∘ₗ comul =
        TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) ∘ₗ comul := by
      simp [coassoc_simps]
    have hco4_x := LinearMap.congr_fun hco4 x
    simp only [LinearMap.comp_apply] at hco4_x
    have hg₁ : ∀ a : H, g₁ (comul a) = Bt a := fun a ↦ by
      rw [← (ℛ R a).eq, map_sum, dualRotaBaxter_repr B (ℛ R a)]; rfl
    have hg₂ : ∀ a : H, g₂ (comul a) = counit (R := R) a • (1 : H) := fun a ↦ by
      rw [← (ℛ R a).eq, map_sum]
      have h := sum_antipode_mul_eq_smul (((ℛ R a).induced S).induced B)
      change ∑ i ∈ (ℛ R a).index,
          antipode R (B (S ((ℛ R a).left i))) * B (S ((ℛ R a).right i)) = _
      simpa only [Repr.induced_index, Repr.induced_left, Repr.induced_right,
        Function.comp_apply, CoalgHomClass.counit_comp_apply, counit_antipode] using h
    rw [hLHS_ψ, hco4_x, ← (ℛ R x).eq, map_sum, map_sum]
    have hterm : ∀ i ∈ (ℛ R x).index,
        ψ (TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H))
          ((ℛ R x).left i ⊗ₜ[R] (ℛ R x).right i)) =
        counit (R := R) ((ℛ R x).right i) • (Bt ((ℛ R x).left i) * Bt y) := fun i _ ↦ by
      rw [TensorProduct.map_tmul, LinearMap.sum_apply]
      have hj : ∀ j ∈ (ℛ R y).index,
          (LinearMap.mul' R H ∘ₗ TensorProduct.map
            (LinearMap.mulRight R (antipode R ((ℛ R y).left j)) ∘ₗ g₁)
            (LinearMap.mulRight R (B (antipode R ((ℛ R y).right j))) ∘ₗ g₂))
            (comul ((ℛ R x).left i) ⊗ₜ[R] comul ((ℛ R x).right i)) =
          counit (R := R) ((ℛ R x).right i) •
            (Bt ((ℛ R x).left i) *
              (antipode R ((ℛ R y).left j) * B (antipode R ((ℛ R y).right j)))) := fun j _ ↦ by
        change (g₁ (comul ((ℛ R x).left i)) * antipode R ((ℛ R y).left j)) *
          (g₂ (comul ((ℛ R x).right i)) * B (antipode R ((ℛ R y).right j))) = _
        rw [hg₁, hg₂, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
      rw [Finset.sum_congr rfl hj, ← Finset.smul_sum, ← Finset.mul_sum,
        ← dualRotaBaxter_repr B (ℛ R y)]
    rw [Finset.sum_congr rfl hterm]
    have hfinal : ∑ i ∈ (ℛ R x).index,
          counit (R := R) ((ℛ R x).right i) • (Bt ((ℛ R x).left i) * Bt y) =
        Bt (∑ i ∈ (ℛ R x).index, counit (R := R) ((ℛ R x).right i) • (ℛ R x).left i) * Bt y := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_mul_assoc]
    rw [hfinal, sum_smul_counit (ℛ R x)]

end CocommAndDual

/-! ### 4. Hopf subalgebra factorization and the antipode example -/

section SubalgebraFactorization

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [IsCocomm R H]

/-- Given Hopf subalgebras `H₁, H₂ ≤ H` such that multiplication `H₁ ⊗[R] H₂ →ₗ[R] H` is
bijective, `rotaBaxterOfHopfSubalgebraMul h₁ h₂ hbi` is the coalgebra endomorphism sending
`a * b ↦ counit a • antipode R b` for `a ∈ H₁`, `b ∈ H₂`. -/
noncomputable def rotaBaxterOfHopfSubalgebraMul {H₁ H₂ : Subalgebra R H}
    (h₁ : H₁.IsHopfSubalgebra) (h₂ : H₂.IsHopfSubalgebra)
    (hbi : Function.Bijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap)) :
    H →ₗc[R] H := by
  let μ : H₁ ⊗[R] H₂ ≃ₗ[R] H :=
    LinearEquiv.ofBijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap) hbi
  let f : H₁ ⊗[R] H₂ →ₗ[R] H :=
    TensorProduct.lift ((LinearMap.lsmul R H).compl₁₂
      (counit ∘ₗ H₁.val.toLinearMap) (antipode R ∘ₗ H₂.val.toLinearMap))
  let B_lin : H →ₗ[R] H := f ∘ₗ μ.symm.toLinearMap
  have hB_mul : ∀ (a : H₁) (b : H₂), B_lin ((a : H) * (b : H)) =
      counit (R := R) (a : H) • antipode R (b : H) := fun a b ↦ by
    have hμ : μ (a ⊗ₜ[R] b) = (a : H) * (b : H) := rfl
    rw [← hμ]
    change f (μ.symm (μ (a ⊗ₜ[R] b))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  refine ⟨B_lin, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := μ.surjective x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.comp_apply] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]
    | tmul a b =>
      change counit (R := R) (B_lin ((a : H) * (b : H))) = counit (R := R) ((a : H) * (b : H))
      rw [hB_mul, map_smul, counit_antipode, smul_eq_mul, counit_mul]
  · obtain ⟨t, rfl⟩ := μ.surjective x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [LinearMap.comp_apply, map_add] at ht₁ ht₂ ⊢; rw [ht₁, ht₂]
    | tmul a b =>
      change TensorProduct.map B_lin B_lin (comul (R := R) ((a : H) * (b : H))) =
        comul (R := R) (B_lin ((a : H) * (b : H)))
      obtain ⟨ta, hta⟩ := h₁.comul_mem a.2
      obtain ⟨tb, htb⟩ := h₂.comul_mem b.2
      have hcomulS : comul (R := R) (antipode R (b : H)) =
          TensorProduct.map (antipode R) (antipode R) (comul (b : H)) :=
        (CoalgHomClass.map_comp_comul_apply (antipodeCoalgEquivOfIsCocomm R H) (b : H)).symm
      rw [hB_mul, comul_mul, ← hta, ← htb, map_smul, hcomulS, ← htb]
      have hkey : ∀ (u : H₁ ⊗[R] H₁) (v : H₂ ⊗[R] H₂),
          TensorProduct.map B_lin B_lin
            (TensorProduct.map H₁.toSubmodule.subtype H₁.toSubmodule.subtype u *
              TensorProduct.map H₂.toSubmodule.subtype H₂.toSubmodule.subtype v) =
          counit (R := R) (LinearMap.mul' R H
              (TensorProduct.map H₁.toSubmodule.subtype H₁.toSubmodule.subtype u)) •
            TensorProduct.map (antipode R) (antipode R)
              (TensorProduct.map H₂.toSubmodule.subtype H₂.toSubmodule.subtype v) := by
        intro u v
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, add_mul, add_smul, hu₁, hu₂]
        | tmul a₁ a₂ =>
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ hv₁ hv₂ => simp only [map_add, mul_add, smul_add, hv₁, hv₂]
          | tmul b₁ b₂ =>
            simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
              Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply, counit_mul,
              hB_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
      rw [hkey ta tb, hta]
      congr 1
      rw [← (ℛ R (a : H)).eq, map_sum, map_sum]
      simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.mul'_apply, counit_mul] using
        congrArg (counit (R := R)) (sum_counit_smul (ℛ R (a : H)))

/-- Evaluation of `HopfRB.rotaBaxterOfHopfSubalgebraMul` on a product `a * b` with
`a ∈ H₁`, `b ∈ H₂`. -/
@[simp, grind =] theorem rotaBaxterOfHopfSubalgebraMul_mul {H₁ H₂ : Subalgebra R H}
    (h₁ : H₁.IsHopfSubalgebra) (h₂ : H₂.IsHopfSubalgebra)
    (hbi : Function.Bijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap))
    (a : H₁) (b : H₂) :
    rotaBaxterOfHopfSubalgebraMul h₁ h₂ hbi ((a : H) * (b : H)) =
      counit (R := R) (a : H) • antipode R (b : H) := by
  let μ : H₁ ⊗[R] H₂ ≃ₗ[R] H :=
    LinearEquiv.ofBijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap) hbi
  have hμ : μ (a ⊗ₜ[R] b) = (a : H) * (b : H) := rfl
  change (TensorProduct.lift _ ∘ₗ μ.symm.toLinearMap) ((a : H) * (b : H)) = _
  rw [← hμ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl

/-- `HopfRB.rotaBaxterOfHopfSubalgebraMul h₁ h₂ hbi` is a Rota–Baxter operator on `H`. -/
theorem isRotaBaxterOp_rotaBaxterOfHopfSubalgebraMul {H₁ H₂ : Subalgebra R H}
    (h₁ : H₁.IsHopfSubalgebra) (h₂ : H₂.IsHopfSubalgebra)
    (hbi : Function.Bijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap)) :
    IsRotaBaxterOp (rotaBaxterOfHopfSubalgebraMul h₁ h₂ hbi) := by
  let B := rotaBaxterOfHopfSubalgebraMul h₁ h₂ hbi
  let μ : H₁ ⊗[R] H₂ ≃ₗ[R] H :=
    LinearEquiv.ofBijective
      (LinearMap.mul' R H ∘ₗ TensorProduct.map H₁.val.toLinearMap H₂.val.toLinearMap) hbi
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨tx, rfl⟩ := μ.surjective x
  obtain ⟨ty, rfl⟩ := μ.surjective y
  induction tx using TensorProduct.inductionOn with
  | add tx₁ tx₂ htx₁ htx₂ => simp only [map_add, add_mul, LinearMap.add_apply, htx₁, htx₂]
  | tmul a b =>
    induction ty using TensorProduct.inductionOn with
    | add ty₁ ty₂ hty₁ hty₂ => simp only [map_add, mul_add, hty₁, hty₂]
    | tmul a' b' =>
      let y0 : H := (a' : H) * (b' : H)
      change B ((a : H) * (b : H)) * B y0 = B (rotaBaxterMul B.toLinearMap ((a : H) * (b : H)) y0)
      have hrb_mul : rotaBaxterMul B.toLinearMap ((a : H) * (b : H)) y0 =
          ((a * a' : H₁) : H) * ((b' * b : H₂) : H) := by
        obtain ⟨ta, hta⟩ := h₁.comul_mem a.2
        obtain ⟨tb, htb⟩ := h₂.comul_mem b.2
        let ψ : H ⊗[R] H →ₗ[R] H :=
          LinearMap.mul' R H ∘ₗ
            ((adjointAction R H).flip y0 ∘ₗ B.toLinearMap).lTensor H
        let f₁ : H ⊗[R] H →ₗ[R] H :=
          TensorProduct.lift ((LinearMap.lsmul R H).flip.compl₁₂ LinearMap.id counit)
        let f₂ : H ⊗[R] H →ₗ[R] H :=
          LinearMap.mul' R H ∘ₗ
            ((adjointAction R H).flip y0 ∘ₗ antipode R).lTensor H
        have hψ_eq : rotaBaxterMul B.toLinearMap ((a : H) * (b : H)) y0 =
            ψ (comul (R := R) ((a : H) * (b : H))) := by
          rw [rotaBaxterMul_repr B.toLinearMap (ℛ R ((a : H) * (b : H))),
            ← (ℛ R ((a : H) * (b : H))).eq, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [CoalgHom.toLinearMap_eq_ofClass, rotaBaxterAction_coalgHom_eq_adjointAction]; rfl
        have hstep : ∀ (u : H₁ ⊗[R] H₁) (v : H₂ ⊗[R] H₂),
            ψ (TensorProduct.map H₁.toSubmodule.subtype H₁.toSubmodule.subtype u *
                TensorProduct.map H₂.toSubmodule.subtype H₂.toSubmodule.subtype v) =
              f₁ (TensorProduct.map H₁.toSubmodule.subtype H₁.toSubmodule.subtype u) *
              f₂ (TensorProduct.map H₂.toSubmodule.subtype H₂.toSubmodule.subtype v) := by
          intro u v
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ hu₁ hu₂ => simp only [map_add, add_mul, hu₁, hu₂]
          | tmul a₁ a₂ =>
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ hv₁ hv₂ => simp only [map_add, mul_add, hv₁, hv₂]
            | tmul b₁ b₂ =>
              simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
                Algebra.TensorProduct.tmul_mul_tmul]
              change ((a₁ : H) * (b₁ : H)) * adjointAction R H (B ((a₂ : H) * (b₂ : H))) y0 =
                (counit (R := R) (a₂ : H) • (a₁ : H)) *
                  ((b₁ : H) * adjointAction R H (antipode R (b₂ : H)) y0)
              rw [rotaBaxterOfHopfSubalgebraMul_mul, map_smul, LinearMap.smul_apply,
                mul_smul_comm, smul_mul_assoc, mul_assoc]
        have ha_eq : f₁ (comul (R := R) (a : H)) = (a : H) := by
          rw [← (ℛ R (a : H)).eq, map_sum]; exact sum_smul_counit (ℛ R (a : H))
        have hb_eq : f₂ (comul (R := R) (b : H)) = y0 * (b : H) := by
          rw [← rotaBaxterMul_antipode (R := R) (b : H) y0,
            rotaBaxterMul_repr (antipode R) (ℛ R (b : H)) y0, ← (ℛ R (b : H)).eq, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hact := rotaBaxterAction_coalgHom_eq_adjointAction
            (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom ((ℛ R (b : H)).right i) y0
          exact congrArg ((ℛ R (b : H)).left i * ·) hact.symm
        rw [hψ_eq, comul_mul, ← hta, ← htb, hstep ta tb, hta, htb, ha_eq, hb_eq]
        simp only [y0, Subalgebra.coe_mul, mul_assoc]
      rw [hrb_mul, rotaBaxterOfHopfSubalgebraMul_mul, rotaBaxterOfHopfSubalgebraMul_mul,
        rotaBaxterOfHopfSubalgebraMul_mul]
      simp only [Subalgebra.coe_mul, counit_mul, antipode_mul_antidistrib, smul_mul_smul_comm]

/-- The antipode of any cocommutative Hopf algebra `H` is a Rota–Baxter operator on `H`. -/
theorem isRotaBaxterOp_antipode :
    IsRotaBaxterOp (antipodeCoalgEquivOfIsCocomm R H).toCoalgHom where
  map_mul_rotaBaxter x y := by
    change antipode R x * antipode R y = antipode R (rotaBaxterMul (antipode R) x y)
    rw [rotaBaxterMul_antipode, antipode_mul_antidistrib]

end SubalgebraFactorization

end Papers.arxiv_2011_14390.HopfRB
