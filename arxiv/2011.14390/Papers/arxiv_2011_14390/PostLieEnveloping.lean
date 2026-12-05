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

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Papers.arxiv_2011_14390.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic

import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Post-Lie Enveloping Algebras and the Grossman–Larson Hopf Algebra
For any post-Lie algebra `L` over a commutative ring `R`, left post-Lie multiplication lifts to a
derivation action of `SubAdjacentLie L` on `UniversalEnvelopingAlgebra R L` and a coalgebra
homomorphism `grossmanLarsonCoalgHom : U(SubAdjacentLie L) →ₗc[R] U(L)`. When `L` is a free
`R`-module, this map is a coalgebra isomorphism; transporting multiplication yields the unique
extended post-Lie product `envelopingPostLieMul` and the Grossman–Larson Hopf algebra structure on
`EnvelopingGrossmanLarson R L`, isomorphic as an `R`-bialgebra to `U(SubAdjacentLie L)`.
## Main declarations
- `Papers.arxiv_2011_14390.PostLieEnveloping.triLieDeriv`, `triLieDerivHom`,
  `envelopingDerivHom`, `envelopingActionHom`, `envelopingActionHom_mul_right`.
- `Papers.arxiv_2011_14390.PostLieEnveloping.grossmanLarsonLeftLieHom`,
  `grossmanLarsonLeftHom`, `grossmanLarsonCoalgHom`, `grossmanLarsonCoalgHom_bijective`,
  `grossmanLarsonCoalgEquiv`.
- `Papers.arxiv_2011_14390.PostLieEnveloping.envelopingPostLieMul`,
  `envelopingPostLieMul_one_left`, `envelopingPostLieMul_ι_mul_left`,
  `envelopingPostLieMul_mul_right`, `envelopingPostLieMul_ι_ι`, `envelopingPostLieMul_unique`.
- `Papers.arxiv_2011_14390.PostLieEnveloping.grossmanLarsonMul`,
  `grossmanLarsonMul_eq_transport`, `EnvelopingGrossmanLarson.instHopfAlgebra`,
  `envelopingSubAdjacentBialgEquiv`.
## Source correspondence
- `main.tex`, §4 – (lines 442–453):
  `envelopingPostLieMul`, `envelopingPostLieMul_one_left`, `envelopingPostLieMul_ι_mul_left`,
  `envelopingPostLieMul_mul_right`, `envelopingPostLieMul_unique`, `grossmanLarsonMul`,
  `EnvelopingGrossmanLarson.instHopfAlgebra`, `envelopingSubAdjacentBialgEquiv`.
## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.PostLieEnveloping

open scoped TensorProduct
open Coalgebra PostLieAlgebra

/-! ### 1. Derivation Action and the Grossman–Larson Coalgebra Homomorphism -/
section ActionAndCoalgHom
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]
local notation "UL" => UniversalEnvelopingAlgebra R L
local notation "UG" => UniversalEnvelopingAlgebra R (SubAdjacentLie L)
variable (R L) in
/-- Left post-Lie multiplication `y ↦ x ▷ y` as a Lie derivation of `L`. -/
def triLieDeriv (x : L) : LieDerivation R L L where
  toLinearMap := triLinear R L x
  leibniz' a b := by
    simp only [triLinear_apply, PostLieRing.tri_lie, sub_eq_add_neg]
    rw [← lie_skew b (PostLieRing.tri x a), neg_neg, add_comm]
/-- Definitional unfolding of `triLieDeriv`. -/
theorem triLieDeriv_def (x : L) : (triLieDeriv R L x : L →ₗ[R] L) = triLinear R L x := rfl
/-- Evaluation of `triLieDeriv R L x` on `y`. -/
@[simp, grind =] theorem triLieDeriv_apply (x y : L) :
    triLieDeriv R L x y = PostLieRing.tri x y := rfl
variable (R L) in
/-- Left post-Lie multiplication as a Lie hom `SubAdjacentLie L →ₗ⁅R⁆ LieDerivation R L L`. -/
def triLieDerivHom : SubAdjacentLie L →ₗ⁅R⁆ LieDerivation R L L where
  toFun x := triLieDeriv R L (SubAdjacentLie.ofSubAdjacent.symm x)
  map_add' _ _ := LieDerivation.ext fun _ ↦ PostLieRing.add_tri _ _ _
  map_smul' _ _ := LieDerivation.ext fun _ ↦ PostLieAlgebra.smul_tri _ _ _
  map_lie' {x y} := LieDerivation.ext fun z ↦ by
    have h := LinearMap.congr_fun (LieHom.map_lie (triLieHom R L) x y) z
    simpa only [LieDerivation.lie_apply, triLieDeriv_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, mul_apply_eq_comp, triLieHom_apply] using h
/-- Evaluation of `triLieDerivHom R L x` on `y`. -/
@[simp, grind =] theorem triLieDerivHom_apply (x : SubAdjacentLie L) (y : L) :
    triLieDerivHom R L x y = PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x) y := rfl
variable (R L) in
/-- Lift of left post-Lie multiplication to derivations of `UniversalEnvelopingAlgebra R L`, as a
Lie homomorphism from `SubAdjacentLie L` to `TauCeti.derivationLieAlgebra R U(L)`. -/
noncomputable def envelopingDerivHom : SubAdjacentLie L →ₗ⁅R⁆ TauCeti.derivationLieAlgebra R UL :=
  (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom R L).comp (triLieDerivHom R L)
/-- Definitional unfolding of `envelopingDerivHom`. -/
theorem envelopingDerivHom_def : envelopingDerivHom R L =
    (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom R L).comp
      (triLieDerivHom R L) := rfl
/-- Evaluation of `envelopingDerivHom` on a canonical Lie generator `ι R y`. -/
theorem envelopingDerivHom_ι (x : SubAdjacentLie L) (y : L) :
    (envelopingDerivHom R L x : Module.End R UL) (UniversalEnvelopingAlgebra.ι R y) =
      UniversalEnvelopingAlgebra.ι R (PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x) y) := by
  rw [envelopingDerivHom_def, LieHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι, triLieDerivHom_apply]
/-- Simp-normal form of `envelopingDerivHom_ι` on `mkAlgHom (TensorAlgebra.ι R y)`. -/
@[simp] theorem envelopingDerivHom_ι' (x : SubAdjacentLie L) (y : L) :
    (envelopingDerivHom R L x : Module.End R UL)
        (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R y)) =
      UniversalEnvelopingAlgebra.mkAlgHom R L
        (TensorAlgebra.ι R (PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x) y)) := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using envelopingDerivHom_ι (R := R) x y
/-- Leibniz rule for `envelopingDerivHom`. -/
theorem envelopingDerivHom_mul (x : SubAdjacentLie L) (g h : UL) :
    (envelopingDerivHom R L x : Module.End R UL) (g * h) =
      (envelopingDerivHom R L x : Module.End R UL) g * h +
        g * (envelopingDerivHom R L x : Module.End R UL) h :=
  TauCeti.derivationLieAlgebra.leibniz (envelopingDerivHom R L x) g h
/-- `envelopingDerivHom R L x` annihilates the multiplicative identity `1`. -/
theorem envelopingDerivHom_one (x : SubAdjacentLie L) :
    (envelopingDerivHom R L x : Module.End R UL) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero (envelopingDerivHom R L x)
variable (R L) in
/-- The `R`-algebra representation `U(SubAdjacentLie L) →ₐ[R] Module.End R U(L)` lifting
`envelopingDerivHom`. -/
noncomputable def envelopingActionHom : UG →ₐ[R] Module.End R UL :=
  UniversalEnvelopingAlgebra.lift R
    ((TauCeti.derivationLieAlgebra R UL).incl.comp (envelopingDerivHom R L))
/-- Definitional unfolding of `envelopingActionHom`. -/
theorem envelopingActionHom_def : envelopingActionHom R L =
    UniversalEnvelopingAlgebra.lift R
      ((TauCeti.derivationLieAlgebra R UL).incl.comp (envelopingDerivHom R L)) := rfl
/-- On a Lie generator `ι R x` of `U(SubAdjacentLie L)`, `envelopingActionHom` acts by
`envelopingDerivHom R L x`. -/
theorem envelopingActionHom_ι (x : SubAdjacentLie L) :
    envelopingActionHom R L (UniversalEnvelopingAlgebra.ι R x) =
      (envelopingDerivHom R L x : Module.End R UL) :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ x
/-- Simp-normal form of `envelopingActionHom_ι` on `mkAlgHom (TensorAlgebra.ι R x)`. -/
@[simp] theorem envelopingActionHom_ι' (x : SubAdjacentLie L) :
    envelopingActionHom R L
        (UniversalEnvelopingAlgebra.mkAlgHom R (SubAdjacentLie L) (TensorAlgebra.ι R x)) =
      (envelopingDerivHom R L x : Module.End R UL) := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using envelopingActionHom_ι (R := R) x
/-- The unit `1` of `U(SubAdjacentLie L)` acts as the identity under `envelopingActionHom`. -/
@[grind =] theorem envelopingActionHom_one_apply (g : UL) :
    envelopingActionHom R L 1 g = g := by rw [map_one]; rfl
/-- `U(L)` is a `U(SubAdjacentLie L)`-module algebra under `envelopingActionHom`:
`u ▷ (g * h) = ∑ (u_{(1)} ▷ g) * (u_{(2)} ▷ h)`. -/
theorem envelopingActionHom_mul_right {ι : Type*} (u : UG) (r : Repr R u ι) (g h : UL) :
    envelopingActionHom R L u (g * h) =
      ∑ i ∈ r.index, envelopingActionHom R L (r.left i) g *
        envelopingActionHom R L (r.right i) h := by
  have haux : ∀ (t : UG) (g h : UL), envelopingActionHom R L t (g * h) =
      (TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦
          envelopingActionHom R L a g * envelopingActionHom R L b h)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))) (comul (R := R) t) := by
    intro t; induction t using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x =>
      intro g h; rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add]
      change envelopingActionHom R L (UniversalEnvelopingAlgebra.ι R x) (g * h) =
        envelopingActionHom R L (UniversalEnvelopingAlgebra.ι R x) g * envelopingActionHom R L 1 h +
          envelopingActionHom R L 1 g * envelopingActionHom R L (UniversalEnvelopingAlgebra.ι R x) h
      rw [envelopingActionHom_ι, envelopingActionHom_one_apply, envelopingActionHom_one_apply,
        envelopingDerivHom_mul]
    | algebraMap c =>
      intro g h
      rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        envelopingActionHom_one_apply, map_smul, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, map_smul]
      change c • (g * h) = c • (envelopingActionHom R L 1 g * envelopingActionHom R L 1 h)
      rw [envelopingActionHom_one_apply, envelopingActionHom_one_apply]
    | add a b ha hb => intro g h; rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
    | mul a b ha hb =>
      intro g h; rw [map_mul (envelopingActionHom R L) a b, mul_apply_eq_comp, hb]
      let ra := Repr.arbitrary R a; let rb := Repr.arbitrary R b
      rw [← rb.eq, map_sum, map_sum]
      have hstep : ∀ j ∈ rb.index, envelopingActionHom R L a
          (envelopingActionHom R L (rb.left j) g * envelopingActionHom R L (rb.right j) h) =
          ∑ i ∈ ra.index, envelopingActionHom R L (ra.left i * rb.left j) g *
            envelopingActionHom R L (ra.right i * rb.right j) h := fun j _ ↦ by
        rw [ha, ← ra.eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change envelopingActionHom R L (ra.left i) (envelopingActionHom R L (rb.left j) g) *
            envelopingActionHom R L (ra.right i) (envelopingActionHom R L (rb.right j) h) = _
        rw [map_mul (envelopingActionHom R L), map_mul (envelopingActionHom R L),
          mul_apply_eq_comp, mul_apply_eq_comp]
      change ∑ j ∈ rb.index, envelopingActionHom R L a
          (envelopingActionHom R L (rb.left j) g * envelopingActionHom R L (rb.right j) h) = _
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm, ← (ra.mul rb).eq, map_sum,
        Coalgebra.Repr.mul_index, Finset.sum_product]; rfl
  rw [haux u g h, ← r.eq, map_sum]; rfl

variable (R L) in
/-- The Lie algebra homomorphism `SubAdjacentLie L →ₗ⁅R⁆ Module.End R U(L)` sending
`x ↦ (h ↦ ι (ofSubAdjacent.symm x) * h + envelopingDerivHom x h)`. -/
noncomputable def grossmanLarsonLeftLieHom : SubAdjacentLie L →ₗ⁅R⁆ Module.End R UL where
  toFun x :=
    LinearMap.mulLeft R (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x)) +
      (envelopingDerivHom R L x : Module.End R UL)
  map_add' x y := LinearMap.ext fun h ↦ by
    simp only [SubAdjacentLie.symm_add, map_add, LinearMap.add_apply, LinearMap.mulLeft_apply,
      AddMemClass.coe_add, add_mul]; abel
  map_smul' r x := LinearMap.ext fun h ↦ by
    simp only [SubAdjacentLie.symm_smul, map_smul, RingHom.id_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, SetLike.val_smul_of_tower, smul_add,
      smul_mul_assoc]
  map_lie' {x y} := LinearMap.ext fun h ↦ by
    have hD : (envelopingDerivHom R L ⁅x, y⁆ : Module.End R UL) h =
        (envelopingDerivHom R L x : Module.End R UL)
            ((envelopingDerivHom R L y : Module.End R UL) h) -
          (envelopingDerivHom R L y : Module.End R UL)
            ((envelopingDerivHom R L x : Module.End R UL) h) := by rw [LieHom.map_lie]; rfl
    have hlie : UniversalEnvelopingAlgebra.ι R
          ⁅SubAdjacentLie.ofSubAdjacent.symm x, SubAdjacentLie.ofSubAdjacent.symm y⁆ =
        UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm y) -
          UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm y) *
            UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
    have hDx : (envelopingDerivHom R L x : Module.End R UL)
        (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm y) * h) =
        UniversalEnvelopingAlgebra.ι R (PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x)
            (SubAdjacentLie.ofSubAdjacent.symm y)) * h +
          UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm y) *
            (envelopingDerivHom R L x : Module.End R UL) h := by
      rw [envelopingDerivHom_mul, envelopingDerivHom_ι]
    have hDy : (envelopingDerivHom R L y : Module.End R UL)
        (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) * h) =
        UniversalEnvelopingAlgebra.ι R (PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm y)
            (SubAdjacentLie.ofSubAdjacent.symm x)) * h +
          UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            (envelopingDerivHom R L y : Module.End R UL) h := by
      rw [envelopingDerivHom_mul, envelopingDerivHom_ι]
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, mul_apply_eq_comp, SubAdjacentLie.symm_lie, map_sub, map_add,
      mul_add, add_mul, sub_mul, hD, hDx, hDy, hlie, mul_assoc]; abel
/-- Evaluation of `grossmanLarsonLeftLieHom R L x` on `h`. -/
@[simp, grind =] theorem grossmanLarsonLeftLieHom_apply (x : SubAdjacentLie L) (h : UL) :
    grossmanLarsonLeftLieHom R L x h =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) * h +
        (envelopingDerivHom R L x : Module.End R UL) h := rfl

variable (R L) in
/-- The `R`-algebra representation `U(SubAdjacentLie L) →ₐ[R] Module.End R U(L)` lifting
`grossmanLarsonLeftLieHom`. -/
noncomputable def grossmanLarsonLeftHom : UG →ₐ[R] Module.End R UL :=
  UniversalEnvelopingAlgebra.lift R (grossmanLarsonLeftLieHom R L)
/-- Definitional unfolding of `grossmanLarsonLeftHom`. -/
theorem grossmanLarsonLeftHom_def : grossmanLarsonLeftHom R L =
    UniversalEnvelopingAlgebra.lift R (grossmanLarsonLeftLieHom R L) := rfl
/-- Evaluation of `grossmanLarsonLeftHom` on a canonical Lie generator. -/
theorem grossmanLarsonLeftHom_ι (x : SubAdjacentLie L) :
    grossmanLarsonLeftHom R L (UniversalEnvelopingAlgebra.ι R x) =
      grossmanLarsonLeftLieHom R L x :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ x
/-- Simp-normal form of `grossmanLarsonLeftHom_ι` on `mkAlgHom (TensorAlgebra.ι R x)`. -/
@[simp] theorem grossmanLarsonLeftHom_ι' (x : SubAdjacentLie L) :
    grossmanLarsonLeftHom R L
        (UniversalEnvelopingAlgebra.mkAlgHom R (SubAdjacentLie L) (TensorAlgebra.ι R x)) =
      grossmanLarsonLeftLieHom R L x := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using grossmanLarsonLeftHom_ι (R := R) x
/-- The unit `1` of `U(SubAdjacentLie L)` acts as the identity under `grossmanLarsonLeftHom`. -/
@[grind =] theorem grossmanLarsonLeftHom_one_apply (g : UL) :
    grossmanLarsonLeftHom R L 1 g = g := by rw [map_one]; rfl

private lemma envelopingDerivHom_comul (x : SubAdjacentLie L) (g : UL) :
    comul (R := R) ((envelopingDerivHom R L x : Module.End R UL) g) =
      ((envelopingDerivHom R L x : Module.End R UL).rTensor UL) (comul (R := R) g) +
        ((envelopingDerivHom R L x : Module.End R UL).lTensor UL) (comul (R := R) g) := by
  let D : Module.End R UL := envelopingDerivHom R L x
  let D2 : Module.End R (UL ⊗[R] UL) := D.rTensor UL + D.lTensor UL
  change comul (R := R) (D g) = D2 (comul (R := R) g)
  induction g using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y =>
    simp only [D2, LinearMap.add_apply, D, envelopingDerivHom_ι,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, envelopingDerivHom_one, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, zero_add]
  | algebraMap c =>
    simp only [D2, LinearMap.add_apply, D, Algebra.algebraMap_eq_smul_one, map_smul,
      envelopingDerivHom_one, smul_zero, map_zero, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb =>
    have hD2_mul : ∀ t₁ t₂ : UL ⊗[R] UL, D2 (t₁ * t₂) = D2 t₁ * t₂ + t₁ * D2 t₂ := fun t₁ t₂ ↦ by
      induction t₁ using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        induction t₂ using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          simp only [D2, LinearMap.add_apply, Algebra.TensorProduct.tmul_mul_tmul,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, D, envelopingDerivHom_mul,
            TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, mul_add]; abel
        | add u v hu hv => rw [mul_add, map_add, hu, hv, mul_add, map_add, mul_add]; abel
      | add u v hu hv => rw [add_mul, map_add, hu, hv, add_mul, map_add, add_mul]; abel
    rw [show D (a * b) = D a * b + a * D b from envelopingDerivHom_mul x a b,
      map_add, Bialgebra.comul_mul, Bialgebra.comul_mul, Bialgebra.comul_mul, ha, hb, hD2_mul]

private lemma counit_envelopingDerivHom (x : SubAdjacentLie L) (g : UL) :
    counit (R := R) ((envelopingDerivHom R L x : Module.End R UL) g) = 0 := by
  induction g using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y => rw [envelopingDerivHom_ι, TauCeti.UniversalEnvelopingAlgebra.counit_ι]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, envelopingDerivHom_one, smul_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul a b ha hb =>
    rw [envelopingDerivHom_mul, map_add, Bialgebra.counit_mul, Bialgebra.counit_mul, ha, hb,
      zero_mul, mul_zero, add_zero]

private lemma induction_mul_left_ι {P : UG → Prop} (h1 : P 1)
    (hι : ∀ (x : SubAdjacentLie L) (w : UG), P w → P (UniversalEnvelopingAlgebra.ι R x * w))
    (hsmul : ∀ (c : R) (w : UG), P w → P (c • w))
    (hadd : ∀ a b : UG, P a → P b → P (a + b)) (u : UG) : P u := by
  have hmain : ∀ a w : UG, P w → P (a * w) := by
    intro a; induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x => exact hι x
    | algebraMap c =>
      intro w hw; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact hsmul c w hw
    | add a₁ a₂ ha₁ ha₂ => intro w hw; rw [add_mul]; exact hadd _ _ (ha₁ w hw) (ha₂ w hw)
    | mul a₁ a₂ ha₁ ha₂ => intro w hw; rw [mul_assoc]; exact ha₁ (a₂ * w) (ha₂ w hw)
  simpa only [mul_one] using hmain u 1 h1

private lemma grossmanLarsonLeftHom_eq_mul_envelopingActionHom_aux (u : UG) (g : UL) :
    grossmanLarsonLeftHom R L u g =
      (TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦
          grossmanLarsonLeftHom R L a 1 * envelopingActionHom R L b g)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))) (comul (R := R) u) := by
  refine induction_mul_left_ι (P := fun w ↦ ∀ h : UL, grossmanLarsonLeftHom R L w h =
      (TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦
          grossmanLarsonLeftHom R L a 1 * envelopingActionHom R L b h)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))) (comul (R := R) w))
    (fun h ↦ by
      rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      change grossmanLarsonLeftHom R L 1 h =
        grossmanLarsonLeftHom R L 1 1 * envelopingActionHom R L 1 h
      rw [grossmanLarsonLeftHom_one_apply, grossmanLarsonLeftHom_one_apply,
        envelopingActionHom_one_apply, one_mul])
    (fun x w hw h ↦ by
      rw [map_mul (grossmanLarsonLeftHom R L), mul_apply_eq_comp, grossmanLarsonLeftHom_ι,
        grossmanLarsonLeftLieHom_apply, hw h]
      let rw_ := Repr.arbitrary R w; rw [← rw_.eq, map_sum, Finset.mul_sum, map_sum]
      have hL : ∑ i ∈ rw_.index,
            (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
                (grossmanLarsonLeftHom R L (rw_.left i) 1 *
                  envelopingActionHom R L (rw_.right i) h) +
              (envelopingDerivHom R L x : Module.End R UL)
                (grossmanLarsonLeftHom R L (rw_.left i) 1 *
                  envelopingActionHom R L (rw_.right i) h)) =
          ∑ i ∈ rw_.index,
            (grossmanLarsonLeftHom R L (UniversalEnvelopingAlgebra.ι R x * rw_.left i) 1 *
                envelopingActionHom R L (rw_.right i) h +
              grossmanLarsonLeftHom R L (rw_.left i) 1 *
                envelopingActionHom R L (UniversalEnvelopingAlgebra.ι R x * rw_.right i) h) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [envelopingDerivHom_mul, map_mul (grossmanLarsonLeftHom R L), mul_apply_eq_comp,
            grossmanLarsonLeftHom_ι, grossmanLarsonLeftLieHom_apply,
            map_mul (envelopingActionHom R L), mul_apply_eq_comp, envelopingActionHom_ι, add_mul,
            mul_assoc]; abel
      change (∑ i ∈ rw_.index,
          UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            (grossmanLarsonLeftHom R L (rw_.left i) 1 * envelopingActionHom R L (rw_.right i) h)) +
        (∑ i ∈ rw_.index, (envelopingDerivHom R L x : Module.End R UL)
          (grossmanLarsonLeftHom R L (rw_.left i) 1 * envelopingActionHom R L (rw_.right i) h)) = _
      rw [← Finset.sum_add_distrib, hL, Bialgebra.comul_mul,
        TauCeti.UniversalEnvelopingAlgebra.comul_ι, ← rw_.eq, add_mul, Finset.mul_sum,
        Finset.mul_sum, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
    (fun c w hw h ↦ by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hw h])
    (fun a b ha hb h ↦ by rw [map_add, LinearMap.add_apply, map_add, map_add, ha h, hb h]) u g

/-- Comultiplication compatibility of `u ↦ grossmanLarsonLeftHom R L u 1`. -/
theorem comul_grossmanLarsonLeftHom_one (u : UG) :
    TensorProduct.map
        ((LinearMap.applyₗ (1 : UL)).comp (grossmanLarsonLeftHom R L).toLinearMap)
        ((LinearMap.applyₗ (1 : UL)).comp (grossmanLarsonLeftHom R L).toLinearMap)
        (comul (R := R) u) =
      comul (R := R) (grossmanLarsonLeftHom R L u 1) := by
  let Ψ : UG →ₗ[R] UL := (LinearMap.applyₗ (1 : UL)).comp (grossmanLarsonLeftHom R L).toLinearMap
  have hΨ_ι_mul : ∀ (x : SubAdjacentLie L) (w : UG), Ψ (UniversalEnvelopingAlgebra.ι R x * w) =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) * Ψ w +
        (envelopingDerivHom R L x : Module.End R UL) (Ψ w) := fun x w ↦ by
    simp only [Ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
      map_mul, mul_apply_eq_comp, grossmanLarsonLeftHom_ι, grossmanLarsonLeftLieHom_apply]
  refine induction_mul_left_ι
    (P := fun w ↦ TensorProduct.map Ψ Ψ (comul (R := R) w) = comul (R := R) (Ψ w))
    (by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          show Ψ 1 = 1 from grossmanLarsonLeftHom_one_apply 1, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def])
    (fun x c hc ↦ by
      have haux : ∀ t : UG ⊗[R] UG,
          TensorProduct.map Ψ Ψ ((UniversalEnvelopingAlgebra.ι R x ⊗ₜ[R] 1) * t +
            (1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R x) * t) =
            (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) ⊗ₜ[R] 1 +
              1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x)) *
              TensorProduct.map Ψ Ψ t +
            ((envelopingDerivHom R L x : Module.End R UL).rTensor _ (TensorProduct.map Ψ Ψ t) +
              (envelopingDerivHom R L x : Module.End R UL).lTensor _ (TensorProduct.map Ψ Ψ t)) :=
        fun t ↦ by
          induction t using TensorProduct.inductionOn with
          | tmul c₁ c₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
              TensorProduct.map_tmul, hΨ_ι_mul, TensorProduct.add_tmul, TensorProduct.tmul_add,
              add_mul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]; abel
          | add a b ha hb =>
            rw [mul_add, mul_add, add_add_add_comm, map_add, ha, hb, map_add, mul_add, map_add,
              map_add]; abel
      rw [Bialgebra.comul_mul, TauCeti.UniversalEnvelopingAlgebra.comul_ι, add_mul, haux, hc,
        hΨ_ι_mul, map_add, Bialgebra.comul_mul, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
        envelopingDerivHom_comul])
    (fun r c hc ↦ by rw [map_smul, map_smul, map_smul, map_smul, hc])
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb]) u
/-- Counit compatibility of `u ↦ grossmanLarsonLeftHom R L u 1`. -/
theorem counit_grossmanLarsonLeftHom_one (u : UG) :
    counit (R := R) (grossmanLarsonLeftHom R L u 1) = counit (R := R) u :=
  induction_mul_left_ι
    (P := fun w ↦ counit (R := R) (grossmanLarsonLeftHom R L w 1) = counit (R := R) w)
    (by rw [grossmanLarsonLeftHom_one_apply, Bialgebra.counit_one, Bialgebra.counit_one])
    (fun x w _ ↦ by
      rw [map_mul (grossmanLarsonLeftHom R L), mul_apply_eq_comp, grossmanLarsonLeftHom_ι,
        grossmanLarsonLeftLieHom_apply, map_add, Bialgebra.counit_mul,
        TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul, counit_envelopingDerivHom, add_zero,
        Bialgebra.counit_mul, TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul])
    (fun c w hw ↦ by rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hw])
    (fun a b ha hb ↦ by rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]) u
variable (R L) in
/-- Coalgebra hom `Ψ : U(SubAdjacentLie L) →ₗc[R] U(L)`, `u ↦ grossmanLarsonLeftHom R L u 1`. -/
noncomputable def grossmanLarsonCoalgHom : UG →ₗc[R] UL where
  toLinearMap := (LinearMap.applyₗ (1 : UL)).comp (grossmanLarsonLeftHom R L).toLinearMap
  counit_comp := LinearMap.ext fun u ↦ counit_grossmanLarsonLeftHom_one u
  map_comp_comul := LinearMap.ext fun u ↦ comul_grossmanLarsonLeftHom_one u
/-- Definitional unfolding of `grossmanLarsonCoalgHom`. -/
theorem grossmanLarsonCoalgHom_def (u : UG) :
    grossmanLarsonCoalgHom R L u = grossmanLarsonLeftHom R L u 1 := rfl
/-- `grossmanLarsonCoalgHom` sends `1` to `1`. -/
@[simp, grind =] theorem grossmanLarsonCoalgHom_one : grossmanLarsonCoalgHom R L 1 = 1 :=
  grossmanLarsonLeftHom_one_apply 1
/-- `grossmanLarsonCoalgHom` sends `ι R x` to `ι R (ofSubAdjacent.symm x)`. -/
theorem grossmanLarsonCoalgHom_ι (x : SubAdjacentLie L) :
    grossmanLarsonCoalgHom R L (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) := by
  rw [grossmanLarsonCoalgHom_def, grossmanLarsonLeftHom_ι, grossmanLarsonLeftLieHom_apply,
    envelopingDerivHom_one, mul_one, add_zero]
/-- Simp-normal form of `grossmanLarsonCoalgHom_ι` on `mkAlgHom (TensorAlgebra.ι R x)`. -/
@[simp] theorem grossmanLarsonCoalgHom_ι' (x : SubAdjacentLie L) :
    grossmanLarsonCoalgHom R L
        (UniversalEnvelopingAlgebra.mkAlgHom R (SubAdjacentLie L) (TensorAlgebra.ι R x)) =
      UniversalEnvelopingAlgebra.mkAlgHom R L
        (TensorAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x)) := by
  simpa only [UniversalEnvelopingAlgebra.ι_apply] using grossmanLarsonCoalgHom_ι (R := R) x
/-- Left-multiplication recursion for `grossmanLarsonCoalgHom`. -/
theorem grossmanLarsonCoalgHom_ι_mul (x : SubAdjacentLie L) (u : UG) :
    grossmanLarsonCoalgHom R L (UniversalEnvelopingAlgebra.ι R x * u) =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
          grossmanLarsonCoalgHom R L u +
        (envelopingDerivHom R L x : Module.End R UL) (grossmanLarsonCoalgHom R L u) := by
  rw [grossmanLarsonCoalgHom_def, map_mul, mul_apply_eq_comp, grossmanLarsonLeftHom_ι,
    grossmanLarsonLeftLieHom_apply]; rfl
/-- Fundamental splitting: `grossmanLarsonLeftHom u g = ∑ Ψ(u_{(1)}) * (u_{(2)} ▷ g)`. -/
theorem grossmanLarsonLeftHom_eq_mul_envelopingActionHom {ι : Type*}
    (u : UG) (r : Repr R u ι) (g : UL) :
    grossmanLarsonLeftHom R L u g =
      ∑ i ∈ r.index, grossmanLarsonCoalgHom R L (r.left i) *
        envelopingActionHom R L (r.right i) g := by
  rw [grossmanLarsonLeftHom_eq_mul_envelopingActionHom_aux, ← r.eq, map_sum]; rfl
end ActionAndCoalgHom

/-! ### 2. Bijectivity and the Extended Post-Lie Product -/
section BijectivityAndPostLieMul
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]
local notation "UL" => UniversalEnvelopingAlgebra R L
local notation "UG" => UniversalEnvelopingAlgebra R (SubAdjacentLie L)
private def subAdjacentLinearEquiv : SubAdjacentLie L ≃ₗ[R] L where
  toEquiv := SubAdjacentLie.ofSubAdjacent.symm; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma envelopingDerivHom_mem_pbwFiltration (x : SubAdjacentLie L) (k : ℕ) {u : UL}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k) :
    (envelopingDerivHom R L x : Module.End R UL) u ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k := by
  have hprod : ∀ l : List L, (envelopingDerivHom R L x : Module.End R UL)
      (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L l.length := fun l ↦ by
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, envelopingDerivHom_one]; exact Submodule.zero_mem _
    | cons y l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, envelopingDerivHom_mul,
        envelopingDerivHom_ι]
      refine Submodule.add_mem _ ?_ ?_
      · simpa [Nat.add_comm] using TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration R L
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R L
            (PostLieRing.tri (SubAdjacentLie.ofSubAdjacent.symm x) y))
          (TauCeti.UniversalEnvelopingAlgebra.prod_map_ι_mem_pbwFiltration R L le_rfl (l := l))
      · simpa [Nat.add_comm] using TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration R L
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R L y) ih
  have hle : TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k ≤
      (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k).comap
        (envelopingDerivHom R L x : Module.End R UL) :=
    (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff R L).2 fun l hl ↦
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono R L hl (hprod l)
  exact hle hu
private lemma grossmanLarsonCoalgHom_prod_mem_pbwFiltration (l : List (SubAdjacentLie L)) :
    grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L l.length := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, grossmanLarsonCoalgHom_one, List.length_nil]
    exact TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration R L 0
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, grossmanLarsonCoalgHom_ι_mul, List.length_cons]
    refine Submodule.add_mem _ ?_ ?_
    · simpa [Nat.add_comm] using TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration R L
        (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R L
          (SubAdjacentLie.ofSubAdjacent.symm x)) ih
    · exact TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono R L (Nat.le_succ _)
        (envelopingDerivHom_mem_pbwFiltration x l.length ih)
private lemma grossmanLarsonCoalgHom_prod_sub_mem_pbwFiltrationPrevious
    (l : List (SubAdjacentLie L)) :
    grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod -
        ((l.map SubAdjacentLie.ofSubAdjacent.symm).map ⇑(UniversalEnvelopingAlgebra.ι R)).prod ∈
      TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, grossmanLarsonCoalgHom_ι_mul, List.map_cons, List.map_cons,
      List.prod_cons, List.length_cons]
    have hsplit :
        (UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod +
          (envelopingDerivHom R L x : Module.End R UL)
            (grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod)) -
          UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            ((l.map SubAdjacentLie.ofSubAdjacent.symm).map
              ⇑(UniversalEnvelopingAlgebra.ι R)).prod =
        UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent.symm x) *
            (grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod -
              ((l.map SubAdjacentLie.ofSubAdjacent.symm).map
                ⇑(UniversalEnvelopingAlgebra.ι R)).prod) +
          (envelopingDerivHom R L x : Module.End R UL)
            (grossmanLarsonCoalgHom R L (l.map ⇑(UniversalEnvelopingAlgebra.ι R)).prod) := by
      rw [mul_sub]; abel
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · simpa [Nat.add_comm] using
        TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltrationPrevious_right R L
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R L
            (SubAdjacentLie.ofSubAdjacent.symm x)) ih
    · rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
      exact envelopingDerivHom_mem_pbwFiltration x l.length
        (grossmanLarsonCoalgHom_prod_mem_pbwFiltration l)

/-- When `L` is a free `R`-module, the coalgebra homomorphism
`grossmanLarsonCoalgHom R L : U(SubAdjacentLie L) →ₗc[R] U(L)` is bijective. -/
theorem grossmanLarsonCoalgHom_bijective [Module.Free R L] :
    Function.Bijective (grossmanLarsonCoalgHom R L) := by
  let e : SubAdjacentLie L ≃ₗ[R] L := subAdjacentLinearEquiv
  let ι := Module.Free.ChooseBasisIndex R L
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let bL : Module.Basis ι R L := Module.Free.chooseBasis R L
  let bG : Module.Basis ι R (SubAdjacentLie L) := bL.map e.symm
  let Φ : UG ≃ₗ[R] UL := bG.pbwEquiv.trans bL.pbwEquiv.symm
  have hΦ_basis : ∀ n : ι →₀ ℕ, Φ (bG.pbwBasis n) = bL.pbwBasis n := fun n ↦ by
    simp only [Φ, LinearEquiv.trans_apply, Module.Basis.pbwEquiv_apply,
      Module.Basis.pbwEval_pbwBasis]
    exact bL.pbwEquiv.injective (by
      rw [LinearEquiv.apply_symm_apply, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis])
  have hΨ_sub_Φ : ∀ (k : ℕ) (u : UG),
      u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R (SubAdjacentLie L) k →
      grossmanLarsonCoalgHom R L u - Φ u ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L k := fun k u hu ↦ by
    rw [← bG.span_image_pbwBasis_eq_pbwFiltration k] at hu
    have hle : Submodule.span R (bG.pbwBasis '' {n | (n.sum fun _ c ↦ c) ≤ k}) ≤
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L k).comap
          ((grossmanLarsonCoalgHom R L).toLinearMap - Φ.toLinearMap) := by
      rw [Submodule.span_le]; rintro _ ⟨n, hn, rfl⟩
      change grossmanLarsonCoalgHom R L (bG.pbwBasis n) - Φ (bG.pbwBasis n) ∈
        TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious R L k
      rw [hΦ_basis, Module.Basis.pbwBasis_apply, Module.Basis.pbwBasis_apply,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def,
        TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def]
      let ls := (n.toMultiset.sort (· ≤ ·)).map bG
      have hmap : ls.map SubAdjacentLie.ofSubAdjacent.symm =
          (n.toMultiset.sort (· ≤ ·)).map bL := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ ↦ by
          change e (e.symm (bL i)) = bL i; exact e.apply_symm_apply _
      have hlen : ls.length = n.sum fun _ c ↦ c := by
        simp [ls, Multiset.length_sort, Finsupp.card_toMultiset]; rfl
      have hdiff := grossmanLarsonCoalgHom_prod_sub_mem_pbwFiltrationPrevious (R := R) ls
      rw [hmap, hlen] at hdiff
      rcases (Set.mem_ofPred.1 hn).eq_or_lt with rfl | hlt
      · exact hdiff
      · cases k with
        | zero => omega
        | succ m =>
          rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ]
          exact TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono R L (Nat.lt_succ_iff.1 hlt)
            (TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_le R L _ hdiff)
    exact hle hu
  have hΦ_filt : ∀ (k : ℕ) (u : UG),
      u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R (SubAdjacentLie L) k ↔
        Φ u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k := fun k u ↦ by
    rw [bG.mem_pbwFiltration_iff_pbwBasis_repr, bL.mem_pbwFiltration_iff_pbwBasis_repr]
    have hrepr : bL.pbwBasis.repr (Φ u) = bG.pbwBasis.repr u := by
      have hsum := (bG.pbwBasis.linearCombination_repr u).symm
      apply bL.pbwBasis.repr.symm.injective
      rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_apply, Finsupp.sum]
      conv_lhs => rw [hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hΦ_basis]
    rw [hrepr]
  have hfilt : ∀ k : ℕ,
      (∀ u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R (SubAdjacentLie L) k,
        grossmanLarsonCoalgHom R L u = 0 → u = 0) ∧
      (∀ v ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R L k,
        ∃ u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R (SubAdjacentLie L) k,
          grossmanLarsonCoalgHom R L u = v) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun u hu h0 ↦ ?_, fun v hv ↦ ?_⟩
      · have hd := hΨ_sub_Φ 0 u hu
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot,
          h0, zero_sub, neg_eq_zero] at hd
        exact Φ.injective (hd.trans (map_zero Φ).symm)
      · have hu : Φ.symm v ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R
            (SubAdjacentLie L) 0 := (hΦ_filt 0 _).2 (by rwa [LinearEquiv.apply_symm_apply])
        have hd := hΨ_sub_Φ 0 (Φ.symm v) hu
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero, Submodule.mem_bot,
          LinearEquiv.apply_symm_apply, sub_eq_zero] at hd
        exact ⟨Φ.symm v, hu, hd⟩
    | succ k ih =>
      refine ⟨fun u hu h0 ↦ ?_, fun v hv ↦ ?_⟩
      · have hd := hΨ_sub_Φ (k + 1) u hu
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ, h0, zero_sub] at hd
        exact ih.1 u ((hΦ_filt k u).2 (by simpa using Submodule.neg_mem _ hd)) h0
      · have hu₁ : Φ.symm v ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R
            (SubAdjacentLie L) (k + 1) :=
          (hΦ_filt (k + 1) _).2 (by rwa [LinearEquiv.apply_symm_apply])
        have hd := hΨ_sub_Φ (k + 1) (Φ.symm v) hu₁
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ,
          LinearEquiv.apply_symm_apply] at hd
        obtain ⟨u₂, hu₂, hΨu₂⟩ := ih.2 (v - grossmanLarsonCoalgHom R L (Φ.symm v))
          (by simpa [neg_sub] using Submodule.neg_mem _ hd)
        exact ⟨Φ.symm v + u₂, Submodule.add_mem _ hu₁
          (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono R (SubAdjacentLie L)
            (Nat.le_succ k) hu₂), by rw [map_add, hΨu₂, add_sub_cancel]⟩
  refine ⟨fun u₁ u₂ h ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨k, hk⟩ :=
      TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration R (SubAdjacentLie L) (u₁ - u₂)
    exact sub_eq_zero.1 ((hfilt k).1 (u₁ - u₂) hk (by rw [map_sub, h, sub_self]))
  · obtain ⟨k, hk⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration R L v
    obtain ⟨u, _, hu⟩ := (hfilt k).2 v hk; exact ⟨u, hu⟩
variable (R L) in
/-- When `L` is a free `R`-module, `grossmanLarsonCoalgEquiv R L` is the canonical coalgebra
isomorphism `U(SubAdjacentLie L) ≃ₗc[R] U(L)`. -/
noncomputable def grossmanLarsonCoalgEquiv [Module.Free R L] : UG ≃ₗc[R] UL :=
  CoalgEquiv.ofBijective (grossmanLarsonCoalgHom_bijective (R := R) (L := L))
/-- Forward evaluation of `grossmanLarsonCoalgEquiv`. -/
@[simp, grind =] theorem grossmanLarsonCoalgEquiv_apply [Module.Free R L] (u : UG) :
    grossmanLarsonCoalgEquiv R L u = grossmanLarsonCoalgHom R L u := rfl
/-- The inverse of `grossmanLarsonCoalgEquiv` sends `1` to `1`. -/
@[simp, grind =] theorem grossmanLarsonCoalgEquiv_symm_one [Module.Free R L] :
    (grossmanLarsonCoalgEquiv R L).symm 1 = 1 :=
  (grossmanLarsonCoalgEquiv R L).injective (by simp)
/-- The inverse of `grossmanLarsonCoalgEquiv` sends `ι R x` to `ι R (ofSubAdjacent x)`. -/
theorem grossmanLarsonCoalgEquiv_symm_ι [Module.Free R L] (x : L) :
    (grossmanLarsonCoalgEquiv R L).symm (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent x) :=
  (grossmanLarsonCoalgEquiv R L).injective (by
    rw [CoalgEquiv.coe_toLinearEquiv, CoalgEquiv.apply_symm_apply, grossmanLarsonCoalgEquiv_apply,
      grossmanLarsonCoalgHom_ι, Equiv.symm_apply_apply])
variable (R L) in
/-- The extended post-Lie product `f · g := envelopingActionHom (Ψ⁻¹ f) g` on
`UniversalEnvelopingAlgebra R L` for a free post-Lie `R`-algebra `L`. -/
noncomputable def envelopingPostLieMul [Module.Free R L] : UL →ₗ[R] UL →ₗ[R] UL :=
  (envelopingActionHom R L).toLinearMap.comp
    (grossmanLarsonCoalgEquiv R L).symm.toLinearEquiv.toLinearMap
/-- Definitional unfolding of `envelopingPostLieMul`. -/
theorem envelopingPostLieMul_def [Module.Free R L] (f g : UL) :
    envelopingPostLieMul R L f g =
      envelopingActionHom R L ((grossmanLarsonCoalgEquiv R L).symm f) g := rfl
/-- Left identity law `1 · f = f` for the extended post-Lie product on `U(L)`. -/
@[simp, grind =] theorem envelopingPostLieMul_one_left [Module.Free R L] (f : UL) :
    envelopingPostLieMul R L 1 f = f := by
  rw [envelopingPostLieMul_def, grossmanLarsonCoalgEquiv_symm_one, envelopingActionHom_one_apply]
/-- On canonical Lie generators, `envelopingPostLieMul` acts as `envelopingDerivHom`. -/
theorem envelopingPostLieMul_ι_left [Module.Free R L] (x : L) (g : UL) :
    envelopingPostLieMul R L (UniversalEnvelopingAlgebra.ι R x) g =
      (envelopingDerivHom R L (SubAdjacentLie.ofSubAdjacent x) : Module.End R UL) g := by
  rw [envelopingPostLieMul_def, grossmanLarsonCoalgEquiv_symm_ι, envelopingActionHom_ι]
/-- On pairs of canonical Lie generators, `envelopingPostLieMul` extends `PostLieRing.tri`. -/
theorem envelopingPostLieMul_ι_ι [Module.Free R L] (x y : L) :
    envelopingPostLieMul R L (UniversalEnvelopingAlgebra.ι R x) (UniversalEnvelopingAlgebra.ι R y) =
      UniversalEnvelopingAlgebra.ι R (PostLieRing.tri x y) := by
  rw [envelopingPostLieMul_ι_left, envelopingDerivHom_ι, Equiv.symm_apply_apply]
/-- Left-generator recursion `(ι x * f) · g = ι x · (f · g) - (ι x · f) · g`. -/
theorem envelopingPostLieMul_ι_mul_left [Module.Free R L] (x : L) (f g : UL) :
    envelopingPostLieMul R L (UniversalEnvelopingAlgebra.ι R x * f) g =
      envelopingPostLieMul R L (UniversalEnvelopingAlgebra.ι R x) (envelopingPostLieMul R L f g) -
        envelopingPostLieMul R L
          (envelopingPostLieMul R L (UniversalEnvelopingAlgebra.ι R x) f) g := by
  set u := (grossmanLarsonCoalgEquiv R L).symm f
  have hrec := grossmanLarsonCoalgHom_ι_mul (SubAdjacentLie.ofSubAdjacent x) u
  rw [Equiv.symm_apply_apply, show grossmanLarsonCoalgHom R L u = f from
    (grossmanLarsonCoalgEquiv R L).apply_symm_apply f] at hrec
  have hsub : (grossmanLarsonCoalgEquiv R L).symm (UniversalEnvelopingAlgebra.ι R x * f) =
      UniversalEnvelopingAlgebra.ι R (SubAdjacentLie.ofSubAdjacent x) * u -
        (grossmanLarsonCoalgEquiv R L).symm
          ((envelopingDerivHom R L (SubAdjacentLie.ofSubAdjacent x) : Module.End R UL) f) :=
    eq_sub_of_add_eq (by
      rw [← map_add, ← hrec]; exact (grossmanLarsonCoalgEquiv R L).symm_apply_apply _)
  rw [envelopingPostLieMul_def, hsub, map_sub, LinearMap.sub_apply, map_mul, mul_apply_eq_comp,
    envelopingActionHom_ι, envelopingPostLieMul_ι_left, envelopingPostLieMul_ι_left]; rfl
/-- Right Sweedler distributivity `f · (g * h) = ∑ (f_{(1)} · g) * (f_{(2)} · h)`. -/
theorem envelopingPostLieMul_mul_right [Module.Free R L] {ι : Type*}
    (f : UL) (r : Repr R f ι) (g h : UL) :
    envelopingPostLieMul R L f (g * h) =
      ∑ i ∈ r.index, envelopingPostLieMul R L (r.left i) g *
        envelopingPostLieMul R L (r.right i) h := by
  let ψinv := (grossmanLarsonCoalgEquiv R L).symm
  simpa [envelopingPostLieMul_def, ψinv] using
    envelopingActionHom_mul_right (ψinv f) (r.induced ψinv) g h
/-- **Uniqueness of the extended post-Lie product**: any `R`-bilinear map
`m : U(L) →ₗ[R] U(L) →ₗ[R] U(L)` extending `PostLieRing.tri` on Lie generators and satisfying
the left unit, left-generator recursion, and right Sweedler distributivity axioms coincides with
`envelopingPostLieMul R L`. -/
theorem envelopingPostLieMul_unique [Module.Free R L] (m : UL →ₗ[R] UL →ₗ[R] UL)
    (h1 : ∀ f, m 1 f = f)
    (hι : ∀ x y : L, m (UniversalEnvelopingAlgebra.ι R x) (UniversalEnvelopingAlgebra.ι R y) =
      UniversalEnvelopingAlgebra.ι R (PostLieRing.tri x y))
    (h2 : ∀ (x : L) (f g : UL), m (UniversalEnvelopingAlgebra.ι R x * f) g =
      m (UniversalEnvelopingAlgebra.ι R x) (m f g) - m (m (UniversalEnvelopingAlgebra.ι R x) f) g)
    (h3 : ∀ (f g h : UL), m f (g * h) = ∑ i ∈ (Repr.arbitrary R f).index,
      m ((Repr.arbitrary R f).left i) g * m ((Repr.arbitrary R f).right i) h) :
    m = envelopingPostLieMul R L := by
  have hm_ι_mul : ∀ (x : L) (g h : UL), m (UniversalEnvelopingAlgebra.ι R x) (g * h) =
      m (UniversalEnvelopingAlgebra.ι R x) g * h + g * m (UniversalEnvelopingAlgebra.ι R x) h :=
    fun x g h ↦ by
      let bil : UL ⊗[R] UL →ₗ[R] UL := TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦ m a g * m b h)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))
      have hL : ∑ i ∈ (Repr.arbitrary R (UniversalEnvelopingAlgebra.ι R x)).index,
          m ((Repr.arbitrary R (UniversalEnvelopingAlgebra.ι R x)).left i) g *
            m ((Repr.arbitrary R (UniversalEnvelopingAlgebra.ι R x)).right i) h =
          bil (comul (R := R) (UniversalEnvelopingAlgebra.ι R x)) := by
        rw [← (Repr.arbitrary R (UniversalEnvelopingAlgebra.ι R x)).eq, map_sum]; rfl
      rw [h3, hL, TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add]
      change m (UniversalEnvelopingAlgebra.ι R x) g * m 1 h +
        m 1 g * m (UniversalEnvelopingAlgebra.ι R x) h = _
      rw [h1, h1]
  have hm_ι_one : ∀ x : L, m (UniversalEnvelopingAlgebra.ι R x) 1 = 0 := fun x ↦ by
    have h := hm_ι_mul x 1 1; rw [mul_one, mul_one, one_mul] at h
    exact (add_left_cancel (by rw [add_zero]; exact h)).symm
  have hm_ι : ∀ (x : L) (g : UL), m (UniversalEnvelopingAlgebra.ι R x) g =
      (envelopingDerivHom R L (SubAdjacentLie.ofSubAdjacent x) : Module.End R UL) g := fun x g ↦ by
    induction g using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι y => rw [hι, envelopingDerivHom_ι, Equiv.symm_apply_apply]
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hm_ι_one, envelopingDerivHom_one]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul a b ha hb => rw [hm_ι_mul, envelopingDerivHom_mul, ha, hb]
  have hm_Ψ : ∀ (u : UG) (g : UL),
      m (grossmanLarsonCoalgHom R L u) g = envelopingActionHom R L u g := fun u ↦
    induction_mul_left_ι (P := fun w ↦ ∀ h, m (grossmanLarsonCoalgHom R L w) h =
        envelopingActionHom R L w h)
      (fun h ↦ by rw [grossmanLarsonCoalgHom_one, h1, envelopingActionHom_one_apply])
      (fun x w hw h ↦ by
        rw [grossmanLarsonCoalgHom_ι_mul, map_add, LinearMap.add_apply, h2, hm_ι, hm_ι,
          Equiv.apply_symm_apply, sub_add_cancel, hw, map_mul (envelopingActionHom R L),
          mul_apply_eq_comp, envelopingActionHom_ι])
      (fun c w hw h ↦ by
        rw [map_smul, map_smul, LinearMap.smul_apply, hw, map_smul, LinearMap.smul_apply])
      (fun a b ha hb h ↦ by
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]) u
  ext f g
  have h := hm_Ψ ((grossmanLarsonCoalgEquiv R L).symm f) g
  rw [show grossmanLarsonCoalgHom R L ((grossmanLarsonCoalgEquiv R L).symm f) = f from
    (grossmanLarsonCoalgEquiv R L).apply_symm_apply f] at h
  exact h
end BijectivityAndPostLieMul

/-! ### 3. Grossman–Larson Multiplication, Hopf Algebra Structure, and Bialgebra Isomorphism -/
section GrossmanLarsonHopf
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]
local notation "UL" => UniversalEnvelopingAlgebra R L
local notation "UG" => UniversalEnvelopingAlgebra R (SubAdjacentLie L)
variable (R L) in
/-- The Grossman–Larson multiplication `f *_{GL} g = ∑ f_{(1)} * (f_{(2)} · g)` on
`UniversalEnvelopingAlgebra R L` for a free post-Lie `R`-algebra `L`. -/
noncomputable def grossmanLarsonMul [Module.Free R L] : UL →ₗ[R] UL →ₗ[R] UL :=
  LinearMap.flip
    { toFun := fun g ↦
        (TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦ a * envelopingPostLieMul R L b g)
          (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp))).comp (comul (R := R))
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, ← (Repr.arbitrary R f).eq, map_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (Repr.arbitrary R f).left i *
              envelopingPostLieMul R L ((Repr.arbitrary R f).right i) (g₁ + g₂) =
            (Repr.arbitrary R f).left i *
                envelopingPostLieMul R L ((Repr.arbitrary R f).right i) g₁ +
              (Repr.arbitrary R f).left i *
                envelopingPostLieMul R L ((Repr.arbitrary R f).right i) g₂
          rw [map_add, mul_add]
      map_smul' := fun c g ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          ← (Repr.arbitrary R f).eq, map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (Repr.arbitrary R f).left i *
              envelopingPostLieMul R L ((Repr.arbitrary R f).right i) (c • g) =
            c • ((Repr.arbitrary R f).left i *
              envelopingPostLieMul R L ((Repr.arbitrary R f).right i) g)
          rw [map_smul, mul_smul_comm] }
/-- Sweedler sum formula for `grossmanLarsonMul`. -/
theorem grossmanLarsonMul_apply [Module.Free R L] {ι : Type*} (f : UL) (r : Repr R f ι) (g : UL) :
    grossmanLarsonMul R L f g =
      ∑ i ∈ r.index, r.left i * envelopingPostLieMul R L (r.right i) g := by
  change (TensorProduct.lift _) (comul (R := R) f) = _; rw [← r.eq, map_sum]; rfl
/-- `grossmanLarsonMul` is the transport of multiplication on `U(SubAdjacentLie L)` along
`grossmanLarsonCoalgEquiv R L`: `f *_{GL} g = Ψ(Ψ⁻¹(f) * Ψ⁻¹(g))`. -/
theorem grossmanLarsonMul_eq_transport [Module.Free R L] (f g : UL) :
    grossmanLarsonMul R L f g =
      grossmanLarsonCoalgEquiv R L
        ((grossmanLarsonCoalgEquiv R L).symm f * (grossmanLarsonCoalgEquiv R L).symm g) := by
  set u := (grossmanLarsonCoalgEquiv R L).symm f; set v := (grossmanLarsonCoalgEquiv R L).symm g
  have hΨu : grossmanLarsonCoalgHom R L u = f := (grossmanLarsonCoalgEquiv R L).apply_symm_apply f
  have hΨv : grossmanLarsonCoalgHom R L v = g := (grossmanLarsonCoalgEquiv R L).apply_symm_apply g
  let ru := Repr.arbitrary R u
  let rf : Repr R f _ :=
    ⟨ru.index, fun i ↦ grossmanLarsonCoalgHom R L (ru.left i),
      fun i ↦ grossmanLarsonCoalgHom R L (ru.right i), by
        rw [← hΨu, ← CoalgHomClass.map_comp_comul_apply (grossmanLarsonCoalgHom R L) u,
          ← ru.eq, map_sum]; rfl⟩
  rw [grossmanLarsonMul_apply f rf g]
  have hRHS : grossmanLarsonCoalgEquiv R L (u * v) = grossmanLarsonLeftHom R L u g := by
    rw [grossmanLarsonCoalgEquiv_apply, grossmanLarsonCoalgHom_def, map_mul, mul_apply_eq_comp]
    exact congrArg (grossmanLarsonLeftHom R L u) hΨv
  rw [hRHS, grossmanLarsonLeftHom_eq_mul_envelopingActionHom u ru g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rf, envelopingPostLieMul_def]
  congr 1; exact congrArg (fun t ↦ envelopingActionHom R L t g)
    ((grossmanLarsonCoalgEquiv R L).symm_apply_apply (ru.right i))
end GrossmanLarsonHopf

namespace EnvelopingGrossmanLarson
section Free
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L] [Module.Free R L]
variable (R L) in
/-- Coalgebra isomorphism `U(SubAdjacentLie L) ≃ₗc[R] EnvelopingGrossmanLarson R L`. -/
noncomputable def transportCoalgEquiv :
    UniversalEnvelopingAlgebra R (SubAdjacentLie L) ≃ₗc[R] EnvelopingGrossmanLarson R L :=
  (grossmanLarsonCoalgEquiv R L).trans (coalgEquiv R L)
/-- Forward evaluation of `EnvelopingGrossmanLarson.transportCoalgEquiv`. -/
@[simp, grind =] theorem transportCoalgEquiv_apply
    (u : UniversalEnvelopingAlgebra R (SubAdjacentLie L)) :
    transportCoalgEquiv R L u = ofEnveloping (grossmanLarsonCoalgHom R L u) := rfl
/-- Inverse evaluation of `EnvelopingGrossmanLarson.transportCoalgEquiv`. -/
@[simp, grind =] theorem transportCoalgEquiv_symm_apply (x : EnvelopingGrossmanLarson R L) :
    (transportCoalgEquiv R L).symm x = (grossmanLarsonCoalgEquiv R L).symm x.toEnveloping := rfl
private lemma mul_transport_def (a b : EnvelopingGrossmanLarson R L) :
    ofEnveloping (grossmanLarsonMul R L a.toEnveloping b.toEnveloping) =
      transportCoalgEquiv R L
        ((transportCoalgEquiv R L).symm a * (transportCoalgEquiv R L).symm b) :=
  ext (grossmanLarsonMul_eq_transport a.toEnveloping b.toEnveloping)
/-- Associative ring structure on `EnvelopingGrossmanLarson R L` via `grossmanLarsonMul`. -/
noncomputable instance instRing : Ring (EnvelopingGrossmanLarson R L) where
  __ := instAddCommGroup; one := ofEnveloping 1
  mul a b := ofEnveloping (grossmanLarsonMul R L a.toEnveloping b.toEnveloping)
  mul_assoc a b c := ext <| by
    change grossmanLarsonMul R L (grossmanLarsonMul R L a.toEnveloping b.toEnveloping)
        c.toEnveloping =
      grossmanLarsonMul R L a.toEnveloping (grossmanLarsonMul R L b.toEnveloping c.toEnveloping)
    simp only [grossmanLarsonMul_eq_transport, CoalgEquiv.symm_apply_apply, mul_assoc]
  one_mul a := ext <| by
    change grossmanLarsonMul R L 1 a.toEnveloping = a.toEnveloping
    rw [grossmanLarsonMul_eq_transport, grossmanLarsonCoalgEquiv_symm_one, one_mul,
      CoalgEquiv.apply_symm_apply]
  mul_one a := ext <| by
    change grossmanLarsonMul R L a.toEnveloping 1 = a.toEnveloping
    rw [grossmanLarsonMul_eq_transport, grossmanLarsonCoalgEquiv_symm_one, mul_one,
      CoalgEquiv.apply_symm_apply]
  left_distrib a b c := ext (map_add (grossmanLarsonMul R L a.toEnveloping) _ _)
  right_distrib a b c := ext (by
    change grossmanLarsonMul R L (a.toEnveloping + b.toEnveloping) c.toEnveloping =
      grossmanLarsonMul R L a.toEnveloping c.toEnveloping +
        grossmanLarsonMul R L b.toEnveloping c.toEnveloping
    rw [map_add, LinearMap.add_apply])
  zero_mul a := ext (by change grossmanLarsonMul R L 0 a.toEnveloping = 0; simp)
  mul_zero a := ext (map_zero (grossmanLarsonMul R L a.toEnveloping))
/-- Unwrapping `1 : EnvelopingGrossmanLarson R L` yields `1` in `U(L)`. -/
@[simp, grind =] theorem toEnveloping_one :
    (1 : EnvelopingGrossmanLarson R L).toEnveloping = 1 := rfl
/-- Unwrapping a Grossman–Larson product yields `grossmanLarsonMul`. -/
@[simp, grind =] theorem toEnveloping_mul (a b : EnvelopingGrossmanLarson R L) :
    (a * b).toEnveloping = grossmanLarsonMul R L a.toEnveloping b.toEnveloping := rfl
/-- `R`-algebra structure on `EnvelopingGrossmanLarson R L`. -/
noncomputable instance instAlgebra : Algebra R (EnvelopingGrossmanLarson R L) where
  smul r a := r • a
  algebraMap :=
    { toFun := fun r ↦ ofEnveloping (algebraMap R (UniversalEnvelopingAlgebra R L) r)
      map_one' := ext (map_one _)
      map_zero' := ext (map_zero _)
      map_add' := fun r s ↦ ext (map_add _ r s)
      map_mul' := fun r s ↦ ext <| by
        change algebraMap R (UniversalEnvelopingAlgebra R L) (r * s) =
          grossmanLarsonMul R L (algebraMap R _ r) (algebraMap R _ s)
        have h1 : algebraMap R (UniversalEnvelopingAlgebra R L) r = r • (1 : _) :=
          Algebra.algebraMap_eq_smul_one r
        have h2 : algebraMap R (UniversalEnvelopingAlgebra R L) s = s • (1 : _) :=
          Algebra.algebraMap_eq_smul_one s
        rw [h1, h2, map_smul (grossmanLarsonMul R L), LinearMap.smul_apply, map_smul,
          grossmanLarsonMul_eq_transport, grossmanLarsonCoalgEquiv_symm_one, one_mul,
          grossmanLarsonCoalgEquiv_apply, grossmanLarsonCoalgHom_one, smul_smul,
          Algebra.algebraMap_eq_smul_one] }
  commutes' r a := ext <| by
    change grossmanLarsonMul R L (algebraMap R _ r) a.toEnveloping =
      grossmanLarsonMul R L a.toEnveloping (algebraMap R _ r)
    rw [Algebra.algebraMap_eq_smul_one, map_smul (grossmanLarsonMul R L), LinearMap.smul_apply,
      map_smul, grossmanLarsonMul_eq_transport, grossmanLarsonMul_eq_transport,
      grossmanLarsonCoalgEquiv_symm_one, one_mul, mul_one]
  smul_def' r a := ext <| by
    change r • a.toEnveloping = grossmanLarsonMul R L (algebraMap R _ r) a.toEnveloping
    rw [Algebra.algebraMap_eq_smul_one, map_smul (grossmanLarsonMul R L), LinearMap.smul_apply,
      grossmanLarsonMul_eq_transport, grossmanLarsonCoalgEquiv_symm_one, one_mul,
      CoalgEquiv.apply_symm_apply]
/-- Unwrapping `algebraMap R (EnvelopingGrossmanLarson R L) r` yields `algebraMap R U(L) r`. -/
@[simp, grind =] theorem toEnveloping_algebraMap (r : R) :
    (algebraMap R (EnvelopingGrossmanLarson R L) r).toEnveloping =
      algebraMap R (UniversalEnvelopingAlgebra R L) r := rfl
/-- `R`-bialgebra structure on `EnvelopingGrossmanLarson R L`. -/
noncomputable instance instBialgebra : Bialgebra R (EnvelopingGrossmanLarson R L) :=
  Bialgebra.mk' R (EnvelopingGrossmanLarson R L)
    (by change counit (R := R) (1 : UniversalEnvelopingAlgebra R L) = 1; exact Bialgebra.counit_one)
    (fun {a b} ↦ by
      rw [show a * b = transportCoalgEquiv R L
          ((transportCoalgEquiv R L).symm a * (transportCoalgEquiv R L).symm b) from
        mul_transport_def a b,
        CoalgHomClass.counit_comp_apply (transportCoalgEquiv R L), Bialgebra.counit_mul,
        CoalgHomClass.counit_comp_apply (transportCoalgEquiv R L).symm,
        CoalgHomClass.counit_comp_apply (transportCoalgEquiv R L).symm])
    (by
      change TensorProduct.map (linearEquiv R L).symm.toLinearMap
        (linearEquiv R L).symm.toLinearMap (comul (R := R) (1 : UniversalEnvelopingAlgebra R L)) = 1
      rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      exact Algebra.TensorProduct.one_def.symm)
    (fun {a b} ↦ by
      let e := transportCoalgEquiv R L
      let eL : UniversalEnvelopingAlgebra R (SubAdjacentLie L) →ₗ[R]
          EnvelopingGrossmanLarson R L := LinearMap.ofClass e
      have hmul : ∀ u v, eL (u * v) = eL u * eL v := fun u v ↦ by
        change e (u * v) = e u * e v
        rw [show e u * e v = e (e.symm (e u) * e.symm (e v)) from mul_transport_def (e u) (e v),
          CoalgEquiv.symm_apply_apply, CoalgEquiv.symm_apply_apply]
      have hT : ∀ t₁ t₂ : UniversalEnvelopingAlgebra R (SubAdjacentLie L) ⊗[R]
          UniversalEnvelopingAlgebra R (SubAdjacentLie L),
          TensorProduct.map eL eL (t₁ * t₂) =
            TensorProduct.map eL eL t₁ * TensorProduct.map eL eL t₂ := fun t₁ t₂ ↦ by
        induction t₁ using TensorProduct.inductionOn with
        | tmul x₁ y₁ =>
          induction t₂ using TensorProduct.inductionOn with
          | tmul x₂ y₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, hmul]
          | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
        | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
      rw [show a * b = e (e.symm a * e.symm b) from mul_transport_def a b,
        ← CoalgHomClass.map_comp_comul_apply e, Bialgebra.comul_mul]
      change TensorProduct.map eL eL (comul (R := R) (e.symm a) * comul (R := R) (e.symm b)) = _
      rw [hT]
      have ha : TensorProduct.map eL eL (comul (R := R) (e.symm a)) = comul (R := R) a := by
        simpa only [CoalgEquiv.apply_symm_apply] using
          CoalgHomClass.map_comp_comul_apply e (e.symm a)
      have hb : TensorProduct.map eL eL (comul (R := R) (e.symm b)) = comul (R := R) b := by
        simpa only [CoalgEquiv.apply_symm_apply] using
          CoalgHomClass.map_comp_comul_apply e (e.symm b)
      rw [ha, hb])
/-- `R`-Hopf algebra structure on `EnvelopingGrossmanLarson R L`, with antipode transported from
`UniversalEnvelopingAlgebra R (SubAdjacentLie L)` along `transportCoalgEquiv`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (EnvelopingGrossmanLarson R L) :=
  let e := transportCoalgEquiv R L
  let S : EnvelopingGrossmanLarson R L →ₗ[R] EnvelopingGrossmanLarson R L :=
    { toFun := fun a ↦ e (HopfAlgebra.antipode R (e.symm a))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
  let hconv (f g : UniversalEnvelopingAlgebra R (SubAdjacentLie L) →ₗ[R]
        UniversalEnvelopingAlgebra R (SubAdjacentLie L))
      (f' g' : EnvelopingGrossmanLarson R L →ₗ[R] EnvelopingGrossmanLarson R L)
      (hf : ∀ u, f' (e u) = e (f u)) (hg : ∀ u, g' (e u) = e (g u))
      (hfg : ∀ (u : UniversalEnvelopingAlgebra R (SubAdjacentLie L)) (ru : Repr R u _),
        ∑ i ∈ ru.index, f (ru.left i) * g (ru.right i) = algebraMap R _ (counit (R := R) u)) :
      WithConv.toConv f' * WithConv.toConv g' = 1 :=
    WithConv.ext <| LinearMap.ext fun a ↦ by
      let u := e.symm a; let ru := Repr.arbitrary R u
      let ra : Repr R a _ := ⟨ru.index, fun i ↦ e (ru.left i), fun i ↦ e (ru.right i), by
        rw [← e.apply_symm_apply a, ← CoalgHomClass.map_comp_comul_apply e u,
          ← ru.eq, map_sum]; rfl⟩
      rw [ra.convMul_apply, LinearMap.convOne_apply]
      have hterm : ∀ i ∈ ru.index, f' (e (ru.left i)) * g' (e (ru.right i)) =
          e (f (ru.left i) * g (ru.right i)) := fun i _ ↦ by
        rw [hf, hg, show e (f (ru.left i)) * e (g (ru.right i)) =
            e (e.symm (e (f (ru.left i))) * e.symm (e (g (ru.right i)))) from mul_transport_def _ _,
          CoalgEquiv.symm_apply_apply, CoalgEquiv.symm_apply_apply]
      change ∑ i ∈ ru.index, f' (e (ru.left i)) * g' (e (ru.right i)) =
        algebraMap R _ (counit (R := R) a)
      rw [Finset.sum_congr rfl hterm, ← map_sum, hfg u ru, Algebra.algebraMap_eq_smul_one, map_smul,
        Algebra.algebraMap_eq_smul_one, CoalgHomClass.counit_comp_apply e.symm a,
        show e 1 = 1 from ext grossmanLarsonCoalgHom_one]
  HopfAlgebra.ofConvInverse S
    (hconv (HopfAlgebra.antipode R) LinearMap.id S LinearMap.id
      (fun u ↦ by simp only [S, LinearMap.coe_mk, AddHom.coe_mk, CoalgEquiv.symm_apply_apply])
      (fun _ ↦ rfl) fun _ ru ↦ HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit ru)
    (hconv LinearMap.id (HopfAlgebra.antipode R) LinearMap.id S (fun _ ↦ rfl)
      (fun u ↦ by simp only [S, LinearMap.coe_mk, AddHom.coe_mk, CoalgEquiv.symm_apply_apply])
      fun _ ru ↦ HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit ru)
end Free
end EnvelopingGrossmanLarson

section BialgIso
variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]
variable (R L) in
/-- **Ebrahimi-Fard–Lundervold–Munthe-Kaas bialgebra isomorphism**: for any post-Lie `R`-algebra
`L` that is free as an `R`-module, the universal enveloping algebra of `SubAdjacentLie L` is
isomorphic as an `R`-bialgebra (hence Hopf algebra) to `EnvelopingGrossmanLarson R L`. -/
noncomputable def envelopingSubAdjacentBialgEquiv [Module.Free R L] :
    UniversalEnvelopingAlgebra R (SubAdjacentLie L) ≃ₐc[R] EnvelopingGrossmanLarson R L where
  __ := EnvelopingGrossmanLarson.transportCoalgEquiv R L
  map_mul' u v := by
    apply EnvelopingGrossmanLarson.ext
    change grossmanLarsonCoalgEquiv R L (u * v) =
      grossmanLarsonMul R L (grossmanLarsonCoalgEquiv R L u) (grossmanLarsonCoalgEquiv R L v)
    rw [grossmanLarsonMul_eq_transport, CoalgEquiv.symm_apply_apply, CoalgEquiv.symm_apply_apply]
/-- Forward evaluation of `envelopingSubAdjacentBialgEquiv` after unwrapping to `U(L)`. -/
@[simp, grind =] theorem envelopingSubAdjacentBialgEquiv_apply [Module.Free R L]
    (u : UniversalEnvelopingAlgebra R (SubAdjacentLie L)) :
    (envelopingSubAdjacentBialgEquiv R L u).toEnveloping = grossmanLarsonCoalgHom R L u := rfl
/-- Inverse evaluation of `envelopingSubAdjacentBialgEquiv`. -/
@[simp, grind =] theorem envelopingSubAdjacentBialgEquiv_symm_apply [Module.Free R L]
    (x : EnvelopingGrossmanLarson R L) :
    (envelopingSubAdjacentBialgEquiv R L).symm x =
      (grossmanLarsonCoalgEquiv R L).symm x.toEnveloping := rfl
end BialgIso
end Papers.arxiv_2011_14390.PostLieEnveloping
