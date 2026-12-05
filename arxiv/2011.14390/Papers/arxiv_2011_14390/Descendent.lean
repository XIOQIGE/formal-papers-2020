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

public import Papers.arxiv_2011_14390.HopfRB

import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# The Descendent Hopf Algebra of a Rota–Baxter Hopf Algebra

This module formalizes Section 4 of Maxim Goncharov's *Rota-Baxter operators on cocommutative
Hopf algebras* (`arXiv:2011.14390`):

- The arbitrary-representation coalgebra compatibility identity for the Rota–Baxter deformed
  product `HopfRB.rotaBaxterMul` (Proposition 4).
- The descendent antipode `HopfRB.descendentAntipode` (`S_B(x) = S(B(x₍₁₎)) * S(x₍₂₎) * B(x₍₃₎)`)
  and its bundled coalgebra endomorphism `HopfRB.descendentAntipodeCoalgHom`, together with
  Proposition 5 (`B(x₍₁₎) * B(S_B(x₍₂₎)) = ε(x) • 1`), the intertwining identity `B ∘ S_B = S ∘ B`,
  and the left/right descendent antipode axioms.
- Associativity of `HopfRB.rotaBaxterMul` and the descendent Hopf algebra structure on
  `HopfRB.Descendent B` (`H_B`, Theorem 4).
- Proposition 6: `B` lifts to a bialgebra (hence Hopf algebra) homomorphism
  `HopfRB.Descendent.toTargetBialgHom : Descendent B →ₐc[R] H` intertwining antipodes, and its
  transport `HopfRB.Descendent.descendentEnd` is a Rota–Baxter operator on `Descendent B`.

## Main declarations

- `Papers.arxiv_2011_14390.HopfRB.comul_rotaBaxterMul_repr`: arbitrary-representation Sweedler
  form of comultiplication on `rotaBaxterMul`.
- `Papers.arxiv_2011_14390.HopfRB.descendentAntipode`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipode_def`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipode_triple_repr_left`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipode_triple_repr_right`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipode_one`,
  `Papers.arxiv_2011_14390.HopfRB.counit_descendentAntipode`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipode_of_isGroupLikeElem`,
  `Papers.arxiv_2011_14390.HopfRB.descendentAntipodeCoalgHom`.
- `Papers.arxiv_2011_14390.HopfRB.mul_descendentAntipode_right`,
  `Papers.arxiv_2011_14390.HopfRB.convMul_comp_descendentAntipode`,
  `Papers.arxiv_2011_14390.HopfRB.sum_mul_comp_descendentAntipode`,
  `Papers.arxiv_2011_14390.HopfRB.comp_descendentAntipode_eq_antipode_comp`,
  `Papers.arxiv_2011_14390.HopfRB.map_descendentAntipode`,
  `Papers.arxiv_2011_14390.HopfRB.comp_descendentAntipode_convMul`,
  `Papers.arxiv_2011_14390.HopfRB.sum_comp_descendentAntipode_mul`,
  `Papers.arxiv_2011_14390.HopfRB.mul_descendentAntipode_left`.
- `Papers.arxiv_2011_14390.HopfRB.rotaBaxterMul_assoc`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.instSemiring`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.instRing`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.instAlgebra`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.instBialgebra`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.instHopfAlgebra`.
- `Papers.arxiv_2011_14390.HopfRB.Descendent.toTargetBialgHom`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.toTargetBialgHom_antipode`,
  `Papers.arxiv_2011_14390.HopfRB.Descendent.isRotaBaxterOp_descendentEnd`.

## Source correspondence

- `main.tex` (`arXiv:2011.14390`), §4 Remark (line 483; lines
  521–524): `HopfRB.descendentAntipode`, `HopfRB.descendentAntipodeCoalgHom`.
- `main.tex` (`arXiv:2011.14390`), §4 Proposition 4 (lines
  494–498): `HopfRB.comul_rotaBaxterMul_repr`, `HopfRB.Descendent.instBialgebra`.
- `main.tex` (`arXiv:2011.14390`), §4 Proposition 5 (lines
  526–538) and `\eqref{anteq}`, `\eqref{anteq2}` (lines 566–594):
  `HopfRB.mul_descendentAntipode_right`, `HopfRB.convMul_comp_descendentAntipode`,
  `HopfRB.sum_mul_comp_descendentAntipode`, `HopfRB.comp_descendentAntipode_eq_antipode_comp`,
  `HopfRB.comp_descendentAntipode_convMul`, `HopfRB.sum_comp_descendentAntipode_mul`,
  `HopfRB.mul_descendentAntipode_left`.
- `main.tex` (`arXiv:2011.14390`), §4 Theorem 4 (lines 540–595):
  `HopfRB.rotaBaxterMul_assoc`, `HopfRB.Descendent.instHopfAlgebra`.
- `main.tex` (`arXiv:2011.14390`), §4 Proposition 6 (lines
  598–620): `HopfRB.Descendent.toTargetBialgHom`, `HopfRB.Descendent.toTargetBialgHom_antipode`,
  `HopfRB.Descendent.isRotaBaxterOp_descendentEnd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_14390.HopfRB

open Coalgebra Bialgebra HopfAlgebra
open scoped TensorProduct ConvGroup

/-! ### Proposition 4 (arbitrary-representation form) -/

section Prop4

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]

/-- Arbitrary-representation Sweedler form of `comul_rotaBaxterMul`:
`Δ(x *_B y) = ∑ (x₍₁₎ *_B y₍₁₎) ⊗ (x₍₂₎ *_B y₍₂₎)`. -/
theorem comul_rotaBaxterMul_repr (B : H →ₗc[R] H) {x y : H} {ι κ : Type*}
    (𝓡x : Repr R x ι) (𝓡y : Repr R y κ) :
    comul (R := R) (rotaBaxterMul (B : H →ₗ[R] H) x y) =
      ∑ i ∈ 𝓡x.index, ∑ j ∈ 𝓡y.index,
        rotaBaxterMul (B : H →ₗ[R] H) (𝓡x.left i) (𝓡y.left j) ⊗ₜ[R]
          rotaBaxterMul (B : H →ₗ[R] H) (𝓡x.right i) (𝓡y.right j) := by
  let M : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    TensorProduct.map (TensorProduct.lift (rotaBaxterMul (B : H →ₗ[R] H)))
      (TensorProduct.lift (rotaBaxterMul (B : H →ₗ[R] H))) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
  have h1 : M (comul (R := R) x ⊗ₜ[R] comul (R := R) y) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).left i) ((ℛ R y).left j) ⊗ₜ[R]
          rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).right i) ((ℛ R y).right j) := by
    rw [← (ℛ R x).eq, ← (ℛ R y).eq, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h2 : M (comul (R := R) x ⊗ₜ[R] comul (R := R) y) =
      ∑ i ∈ 𝓡x.index, ∑ j ∈ 𝓡y.index,
        rotaBaxterMul (B : H →ₗ[R] H) (𝓡x.left i) (𝓡y.left j) ⊗ₜ[R]
          rotaBaxterMul (B : H →ₗ[R] H) (𝓡x.right i) (𝓡y.right j) := by
    rw [← 𝓡x.eq, ← 𝓡y.eq, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have h := comul_rotaBaxterMul B x y
  rw [CoalgHom.toLinearMap_eq_ofClass] at h
  exact h.trans (h1.symm.trans h2)

end Prop4

/-! ### Descendent antipode `S_B` and Proposition 5 -/

section DescendentAntipode

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The descendent antipode `S_B(x) = S(B(x₍₁₎)) * S(x₍₂₎) * B(x₍₃₎)` associated with a
coalgebra endomorphism `B : H →ₗc[R] H`. -/
noncomputable def descendentAntipode (B : H →ₗc[R] H) : H →ₗ[R] H :=
  (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) * WithConv.toConv (antipode R) *
    WithConv.toConv (B : H →ₗ[R] H)).ofConv

/-- Unfolding formula for `HopfRB.descendentAntipode`. -/
theorem descendentAntipode_def (B : H →ₗc[R] H) :
    descendentAntipode B =
      (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) * WithConv.toConv (antipode R) *
        WithConv.toConv (B : H →ₗ[R] H)).ofConv := rfl

/-- Left-parenthesized triple Sweedler formula for `HopfRB.descendentAntipode`. -/
theorem descendentAntipode_triple_repr_left (B : H →ₗc[R] H) {x : H} {ι : Type*}
    {κ : ι → Type*} (𝓡 : Repr R x ι) (𝓡₁ : (i : ι) → Repr R (𝓡.left i) (κ i)) :
    descendentAntipode B x =
      ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₁ i).index,
        antipode R (B ((𝓡₁ i).left j)) * antipode R ((𝓡₁ i).right j) * B (𝓡.right i) := by
  have h1 := 𝓡.convMul_apply
    (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) * WithConv.toConv (antipode R))
    (WithConv.toConv (B : H →ₗ[R] H))
  rw [descendentAntipode_def]
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [(𝓡₁ i).convMul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Right-parenthesized triple Sweedler formula for `HopfRB.descendentAntipode`. -/
theorem descendentAntipode_triple_repr_right (B : H →ₗc[R] H) {x : H} {ι : Type*}
    {κ : ι → Type*} (𝓡 : Repr R x ι) (𝓡₂ : (i : ι) → Repr R (𝓡.right i) (κ i)) :
    descendentAntipode B x =
      ∑ i ∈ 𝓡.index, ∑ j ∈ (𝓡₂ i).index,
        antipode R (B (𝓡.left i)) * antipode R ((𝓡₂ i).left j) * B ((𝓡₂ i).right j) := by
  have hmul := congrArg WithConv.ofConv (mul_assoc
    (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)))
    (WithConv.toConv (antipode R))
    (WithConv.toConv (B : H →ₗ[R] H)))
  have h1 := 𝓡.convMul_apply (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)))
    (WithConv.toConv (antipode R) * WithConv.toConv (B : H →ₗ[R] H))
  rw [descendentAntipode_def, hmul]
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [(𝓡₂ i).convMul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    change antipode R (B (𝓡.left i)) * (antipode R ((𝓡₂ i).left _) * B ((𝓡₂ i).right _)) = _
    rw [mul_assoc]

/-- Whenever `B 1 = 1`, `descendentAntipode B 1 = 1`. -/
@[simp, grind =] theorem descendentAntipode_one (B : H →ₗc[R] H) (h1 : B 1 = 1) :
    descendentAntipode B 1 = 1 := by
  let 𝓡 : Repr R (1 : H) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Algebra.TensorProduct.one_def]⟩
  rw [descendentAntipode_triple_repr_left B 𝓡 (fun _ ↦ 𝓡)]
  simp [𝓡, h1]

/-- The descendent antipode preserves the counit for any coalgebra endomorphism `B`. -/
@[simp, grind =] theorem counit_descendentAntipode (B : H →ₗc[R] H) (x : H) :
    counit (R := R) (descendentAntipode B x) = counit (R := R) x := by
  rw [descendentAntipode_triple_repr_left B (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).left i)), map_sum]
  have hce : ∀ a : H, ∑ i ∈ (ℛ R a).index,
      counit (R := R) ((ℛ R a).left i) * counit (R := R) ((ℛ R a).right i) = counit (R := R) a :=
    fun a ↦ by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        congrArg (counit (R := R)) (sum_counit_smul (ℛ R a))
  have hstep : ∀ i ∈ (ℛ R x).index,
      counit (R := R) (∑ j ∈ (ℛ R ((ℛ R x).left i)).index,
        antipode R (B ((ℛ R ((ℛ R x).left i)).left j)) *
          antipode R ((ℛ R ((ℛ R x).left i)).right j) * B ((ℛ R x).right i)) =
        counit (R := R) ((ℛ R x).left i) * counit (R := R) ((ℛ R x).right i) := fun i _ ↦ by
    simp only [map_sum, counit_mul, counit_antipode, CoalgHomClass.counit_comp_apply,
      ← Finset.sum_mul, hce]
  rw [Finset.sum_congr rfl hstep, hce]

/-- On a group-like element `g`, `descendentAntipode B g = S(B g) * S g * B g`. -/
theorem descendentAntipode_of_isGroupLikeElem (B : H →ₗc[R] H) {g : H}
    (hg : IsGroupLikeElem R g) :
    descendentAntipode B g = antipode R (B g) * antipode R g * B g := by
  let 𝓡 : Repr R g Unit := ⟨{()}, fun _ ↦ g, fun _ ↦ g, by simp [hg.comul_eq_tmul_self]⟩
  rw [descendentAntipode_triple_repr_left B 𝓡 (fun _ ↦ 𝓡)]
  simp [𝓡]

section Cocomm

variable [Coalgebra.IsCocomm R H]

/-- Over a cocommutative Hopf algebra, `descendentAntipode B` is a coalgebra endomorphism equal
to `(toConv B)⁻¹ * (toConv (CoalgHom.id R H))⁻¹ * toConv B` in `WithConv (H →ₗc[R] H)`. -/
noncomputable def descendentAntipodeCoalgHom (B : H →ₗc[R] H) : H →ₗc[R] H :=
  ((WithConv.toConv B)⁻¹ * (WithConv.toConv (CoalgHom.id R H))⁻¹ * WithConv.toConv B).ofConv

/-- Unfolding formula for `HopfRB.descendentAntipodeCoalgHom`. -/
theorem descendentAntipodeCoalgHom_def (B : H →ₗc[R] H) :
    descendentAntipodeCoalgHom B =
      ((WithConv.toConv B)⁻¹ * (WithConv.toConv (CoalgHom.id R H))⁻¹ * WithConv.toConv B).ofConv :=
  rfl

/-- Coercion of `descendentAntipodeCoalgHom B` to `H →ₗ[R] H` equals `descendentAntipode B`. -/
@[simp] theorem toLinearMap_descendentAntipodeCoalgHom (B : H →ₗc[R] H) :
    (descendentAntipodeCoalgHom B : H →ₗ[R] H) = descendentAntipode B := by
  apply WithConv.toConv_injective
  rw [descendentAntipodeCoalgHom_def, ConvGroup.toLinearMap_convMul, ConvGroup.toLinearMap_convMul,
    ConvGroup.toLinearMap_convInv, ConvGroup.toLinearMap_convInv, descendentAntipode_def,
    WithConv.toConv_ofConv]
  rfl

/-- Evaluation of `descendentAntipodeCoalgHom B` coincides with `descendentAntipode B`. -/
@[simp, grind =] theorem descendentAntipodeCoalgHom_apply (B : H →ₗc[R] H) (x : H) :
    descendentAntipodeCoalgHom B x = descendentAntipode B x :=
  LinearMap.congr_fun (toLinearMap_descendentAntipodeCoalgHom B) x

private lemma sum_mul_four_comm_right (f₁ f₂ f₃ f₄ : H →ₗ[R] H) {x : H} {ι : Type*}
    (𝓡 : Repr R x ι) :
    ∑ i ∈ 𝓡.index, ∑ j ∈ (ℛ R (𝓡.left i)).index,
        ∑ k ∈ (ℛ R ((ℛ R (𝓡.left i)).left j)).index,
          f₁ ((ℛ R ((ℛ R (𝓡.left i)).left j)).left k) *
            f₂ ((ℛ R ((ℛ R (𝓡.left i)).left j)).right k) *
            f₃ (𝓡.right i) *
            f₄ ((ℛ R (𝓡.left i)).right j) =
      ((WithConv.toConv f₁ * WithConv.toConv f₂) *
        (WithConv.toConv f₃ * WithConv.toConv f₄)) x := by
  let Φ : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map
      (LinearMap.mul' R H ∘ₗ TensorProduct.map f₁ f₂)
      (LinearMap.mul' R H ∘ₗ TensorProduct.map f₃ f₄)
  have hΦ : ∀ a b c d : H, Φ ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)) = (f₁ a * f₂ b) * (f₃ c * f₄ d) :=
    fun _ _ _ _ ↦ rfl
  have hLHS :
      ∑ i ∈ 𝓡.index, ∑ j ∈ (ℛ R (𝓡.left i)).index,
          ∑ k ∈ (ℛ R ((ℛ R (𝓡.left i)).left j)).index,
            f₁ ((ℛ R ((ℛ R (𝓡.left i)).left j)).left k) *
              f₂ ((ℛ R ((ℛ R (𝓡.left i)).left j)).right k) *
              f₃ (𝓡.right i) *
              f₄ ((ℛ R (𝓡.left i)).right j) =
        Φ (TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap
          ((TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap
            ((comul.rTensor H ∘ₗ comul).rTensor H (comul x)))) := by
    rw [← 𝓡.eq]; simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
    rw [← (ℛ R (𝓡.left i)).eq]; simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.rTensor_tmul]
    rw [← (ℛ R ((ℛ R (𝓡.left i)).left j)).eq]; simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.comm_tmul]
    rw [hΦ]; simp only [mul_assoc]
  have hRHS : ((WithConv.toConv f₁ * WithConv.toConv f₂) *
        (WithConv.toConv f₃ * WithConv.toConv f₄)) x =
      Φ (TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) (comul x)) := by
    rw [← (ℛ R x).eq, map_sum, map_sum, (ℛ R x).convMul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, ← (ℛ R ((ℛ R x).left i)).eq, ← (ℛ R ((ℛ R x).right i)).eq,
      TensorProduct.sum_tmul, map_sum, (ℛ R ((ℛ R x).left i)).convMul_apply,
      (ℛ R ((ℛ R x).right i)).convMul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (hΦ _ _ _ _).symm
  have hco :
      TensorProduct.map LinearMap.id (TensorProduct.comm R H H).toLinearMap ∘ₗ
        (TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap ∘ₗ
        (comul.rTensor H ∘ₗ comul).rTensor H ∘ₗ comul =
      TensorProduct.map (comul (R := R) (A := H)) (comul (R := R) (A := H)) ∘ₗ comul := by
    simp [coassoc_simps]
  have hco_x := LinearMap.congr_fun hco x
  simp only [LinearMap.comp_apply] at hco_x
  rw [hLHS, hRHS, hco_x]

private lemma conv_mul_antipode_comp (B : H →ₗc[R] H) :
    WithConv.toConv (B : H →ₗ[R] H) * WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) = 1 := by
  have h := congrArg (fun φ : WithConv (H →ₗc[R] H) ↦ WithConv.toConv (φ.ofConv : H →ₗ[R] H))
    (mul_inv_cancel (WithConv.toConv B))
  simpa only [ConvGroup.toLinearMap_convMul, ConvGroup.toLinearMap_convInv,
    ConvGroup.toLinearMap_convOne, WithConv.ofConv_toConv] using h

private lemma conv_antipode_comp_mul (B : H →ₗc[R] H) :
    WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) * WithConv.toConv (B : H →ₗ[R] H) = 1 := by
  have h := congrArg (fun φ : WithConv (H →ₗc[R] H) ↦ WithConv.toConv (φ.ofConv : H →ₗ[R] H))
    (inv_mul_cancel (WithConv.toConv B))
  simpa only [ConvGroup.toLinearMap_convMul, ConvGroup.toLinearMap_convInv,
    ConvGroup.toLinearMap_convOne, WithConv.ofConv_toConv] using h

/-- Right descendent antipode identity `∑ x₍₁₎ *_B S_B(x₍₂₎) = ε(x) • 1` for any coalgebra
endomorphism `B : H →ₗc[R] H` on a cocommutative Hopf algebra `H`. -/
theorem mul_descendentAntipode_right (B : H →ₗc[R] H) {x : H} {ι : Type*} (𝓡 : Repr R x ι) :
    ∑ i ∈ 𝓡.index,
      rotaBaxterMul (B : H →ₗ[R] H) (𝓡.left i) (descendentAntipode B (𝓡.right i)) =
      algebraMap R H (counit (R := R) x) := by
  have hterm : ∀ i ∈ 𝓡.index,
      rotaBaxterMul (B : H →ₗ[R] H) (𝓡.left i) (descendentAntipode B (𝓡.right i)) =
        ∑ j ∈ (ℛ R (𝓡.left i)).index, ∑ k ∈ (ℛ R ((ℛ R (𝓡.left i)).left j)).index,
          (LinearMap.id : H →ₗ[R] H) ((ℛ R ((ℛ R (𝓡.left i)).left j)).left k) *
            (B : H →ₗ[R] H) ((ℛ R ((ℛ R (𝓡.left i)).left j)).right k) *
            descendentAntipode B (𝓡.right i) *
            (antipode R ∘ₗ (B : H →ₗ[R] H)) ((ℛ R (𝓡.left i)).right j) := fun i _ ↦
    rotaBaxterMul_triple_repr_left (B : H →ₗ[R] H) (ℛ R (𝓡.left i))
      (fun j ↦ ℛ R ((ℛ R (𝓡.left i)).left j)) (descendentAntipode B (𝓡.right i))
  rw [Finset.sum_congr rfl hterm, sum_mul_four_comm_right]
  have hprod :
      (WithConv.toConv (LinearMap.id : H →ₗ[R] H) * WithConv.toConv (B : H →ₗ[R] H)) *
        (WithConv.toConv (descendentAntipode B) *
          WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))) = 1 := by
    rw [descendentAntipode_def]
    simp only [WithConv.toConv_ofConv, mul_assoc]
    calc WithConv.toConv (LinearMap.id : H →ₗ[R] H) *
            (WithConv.toConv (B : H →ₗ[R] H) *
              (WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) *
                (WithConv.toConv (antipode R : H →ₗ[R] H) *
                  (WithConv.toConv (B : H →ₗ[R] H) *
                    WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))))))
        = WithConv.toConv (LinearMap.id : H →ₗ[R] H) *
            ((WithConv.toConv (B : H →ₗ[R] H) *
              WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))) *
              (WithConv.toConv (antipode R : H →ₗ[R] H) *
                (WithConv.toConv (B : H →ₗ[R] H) *
                  WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))))) := by
          simp only [mul_assoc]
      _ = WithConv.toConv (LinearMap.id : H →ₗ[R] H) *
            (1 * (WithConv.toConv (antipode R : H →ₗ[R] H) * 1)) := by
          rw [conv_mul_antipode_comp B]
      _ = 1 := by rw [mul_one, one_mul, LinearMap.id_mul_antipode]
  rw [hprod, LinearMap.convOne_apply]

/-- For a Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`, `B ∘ₗ S_B` is a right
convolution inverse of `B`. -/
theorem convMul_comp_descendentAntipode (B : H →ₗc[R] H) [hB : IsRotaBaxterOp B] :
    WithConv.toConv (B : H →ₗ[R] H) *
      WithConv.toConv ((B : H →ₗ[R] H) ∘ₗ descendentAntipode B) = 1 := by
  ext x
  rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply]
  have hterm : ∀ i ∈ (ℛ R x).index,
      (B : H →ₗ[R] H) ((ℛ R x).left i) *
        ((B : H →ₗ[R] H) ∘ₗ descendentAntipode B) ((ℛ R x).right i) =
      B (rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).left i)
        (descendentAntipode B ((ℛ R x).right i))) := fun i _ ↦
    hB.map_mul_rotaBaxter ((ℛ R x).left i) (descendentAntipode B ((ℛ R x).right i))
  rw [Finset.sum_congr rfl hterm, ← map_sum, mul_descendentAntipode_right B (ℛ R x),
    Algebra.algebraMap_eq_smul_one, map_smul, hB.map_one]

/-- Pointwise Sweedler identity `∑ B(x₍₁₎) * B(S_B(x₍₂₎)) = algebraMap R H (counit x)` for a
Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`. -/
theorem sum_mul_comp_descendentAntipode (B : H →ₗc[R] H) [IsRotaBaxterOp B] {x : H} {ι : Type*}
    (𝓡 : Repr R x ι) :
    ∑ i ∈ 𝓡.index, B (𝓡.left i) * B (descendentAntipode B (𝓡.right i)) =
      algebraMap R H (counit (R := R) x) := by
  have h := congrArg (fun φ : WithConv (H →ₗ[R] H) ↦ φ x)
    (convMul_comp_descendentAntipode B)
  simpa only [𝓡.convMul_apply, LinearMap.convOne_apply, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass] using h

/-- For a Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`, `B ∘ₗ S_B = S ∘ₗ B`. -/
theorem comp_descendentAntipode_eq_antipode_comp (B : H →ₗc[R] H) [IsRotaBaxterOp B] :
    (B : H →ₗ[R] H) ∘ₗ descendentAntipode B = antipode R ∘ₗ (B : H →ₗ[R] H) :=
  WithConv.toConv_injective <|
    (left_inv_eq_right_inv (conv_antipode_comp_mul B) (convMul_comp_descendentAntipode B)).symm

/-- Pointwise intertwining `B (descendentAntipode B x) = antipode R (B x)`. -/
@[simp, grind =] theorem map_descendentAntipode (B : H →ₗc[R] H) [IsRotaBaxterOp B] (x : H) :
    B (descendentAntipode B x) = antipode R (B x) :=
  LinearMap.congr_fun (comp_descendentAntipode_eq_antipode_comp B) x

/-- `B ∘ₗ S_B` is a left convolution inverse of `B`. -/
theorem comp_descendentAntipode_convMul (B : H →ₗc[R] H) [IsRotaBaxterOp B] :
    WithConv.toConv ((B : H →ₗ[R] H) ∘ₗ descendentAntipode B) *
      WithConv.toConv (B : H →ₗ[R] H) = 1 := by
  rw [comp_descendentAntipode_eq_antipode_comp B]
  exact conv_antipode_comp_mul B

/-- Pointwise Sweedler identity `∑ B(S_B(x₍₁₎)) * B(x₍₂₎) = algebraMap R H (counit x)` for a
Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`. -/
theorem sum_comp_descendentAntipode_mul (B : H →ₗc[R] H) [IsRotaBaxterOp B] {x : H} {ι : Type*}
    (𝓡 : Repr R x ι) :
    ∑ i ∈ 𝓡.index, B (descendentAntipode B (𝓡.left i)) * B (𝓡.right i) =
      algebraMap R H (counit (R := R) x) := by
  have h := congrArg (fun φ : WithConv (H →ₗ[R] H) ↦ φ x)
    (comp_descendentAntipode_convMul B)
  simpa only [𝓡.convMul_apply, LinearMap.convOne_apply, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass] using h

/-- Left descendent antipode identity `∑ S_B(x₍₁₎) *_B x₍₂₎ = ε(x) • 1` for a Rota–Baxter operator
`B` on a cocommutative Hopf algebra `H`. -/
theorem mul_descendentAntipode_left (B : H →ₗc[R] H) [IsRotaBaxterOp B] {x : H} {ι : Type*}
    (𝓡 : Repr R x ι) :
    ∑ i ∈ 𝓡.index,
      rotaBaxterMul (B : H →ₗ[R] H) (descendentAntipode B (𝓡.left i)) (𝓡.right i) =
      algebraMap R H (counit (R := R) x) := by
  let SB := descendentAntipodeCoalgHom B
  have hterm : ∀ i ∈ 𝓡.index,
      rotaBaxterMul (B : H →ₗ[R] H) (descendentAntipode B (𝓡.left i)) (𝓡.right i) =
        ∑ j ∈ (ℛ R (𝓡.left i)).index, ∑ k ∈ (ℛ R ((ℛ R (𝓡.left i)).left j)).index,
          descendentAntipode B ((ℛ R ((ℛ R (𝓡.left i)).left j)).left k) *
            (antipode R ∘ₗ (B : H →ₗ[R] H)) ((ℛ R ((ℛ R (𝓡.left i)).left j)).right k) *
            (LinearMap.id : H →ₗ[R] H) (𝓡.right i) *
            (B : H →ₗ[R] H) ((ℛ R (𝓡.left i)).right j) := fun i _ ↦ by
    rw [← descendentAntipodeCoalgHom_apply B (𝓡.left i)]
    have h := rotaBaxterMul_triple_repr_left (B : H →ₗ[R] H) ((ℛ R (𝓡.left i)).induced SB)
      (fun j ↦ (ℛ R ((ℛ R (𝓡.left i)).left j)).induced SB) (𝓡.right i)
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [Repr.induced_left, Repr.induced_right, Function.comp_apply,
      CoalgHom.coe_linearMapOfClass, descendentAntipodeCoalgHom_apply, SB]
    rw [map_descendentAntipode, map_descendentAntipode, antipode_antipode_of_isCocomm]
    rfl
  rw [Finset.sum_congr rfl hterm, sum_mul_four_comm_right]
  have hprod :
      (WithConv.toConv (descendentAntipode B) *
          WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))) *
        (WithConv.toConv (LinearMap.id : H →ₗ[R] H) * WithConv.toConv (B : H →ₗ[R] H)) = 1 := by
    rw [descendentAntipode_def, WithConv.toConv_ofConv]
    calc _ = WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) *
            WithConv.toConv (antipode R : H →ₗ[R] H) *
            (WithConv.toConv (B : H →ₗ[R] H) * WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H))) *
            WithConv.toConv (LinearMap.id : H →ₗ[R] H) * WithConv.toConv (B : H →ₗ[R] H) := by
          simp only [mul_assoc]
      _ = WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) *
            (WithConv.toConv (antipode R : H →ₗ[R] H) *
              WithConv.toConv (LinearMap.id : H →ₗ[R] H)) *
            WithConv.toConv (B : H →ₗ[R] H) := by
          rw [conv_mul_antipode_comp B, mul_one]; simp only [mul_assoc]
      _ = WithConv.toConv (antipode R ∘ₗ (B : H →ₗ[R] H)) * WithConv.toConv (B : H →ₗ[R] H) := by
          rw [LinearMap.antipode_mul_id, mul_one]
      _ = 1 := conv_antipode_comp_mul B
  rw [hprod, LinearMap.convOne_apply]

end Cocomm

end DescendentAntipode

/-! ### Theorem 4: Associativity of `rotaBaxterMul` and the Descendent Hopf Algebra `H_B` -/

section Associativity

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private lemma rotaBaxterMul_assoc_collapse (B : H →ₗc[R] H) (x y₁ w : H) :
    ∑ i ∈ (ℛ R x).index, ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
        ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
          ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).index,
            ((ℛ R ((ℛ R x).left i)).left k *
              B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).left l)) *
            y₁ *
            (antipode R (B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).right l)) *
              B ((ℛ R ((ℛ R x).right i)).left r)) *
            w * antipode R (B ((ℛ R ((ℛ R x).right i)).right r)) =
      rotaBaxterMul (B : H →ₗ[R] H) x (y₁ * w) := by
  let g₁ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mulRight R y₁ ∘ₗ LinearMap.mul' R H ∘ₗ
      TensorProduct.map LinearMap.id (B : H →ₗ[R] H)
  let g₂ : H ⊗[R] H →ₗ[R] H :=
    LinearMap.mulRight R w ∘ₗ LinearMap.mul' R H ∘ₗ
      TensorProduct.map (antipode R ∘ₗ (B : H →ₗ[R] H)) (B : H →ₗ[R] H)
  let g₃ : H →ₗ[R] H := antipode R ∘ₗ (B : H →ₗ[R] H)
  let Ψ : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] H) →ₗ[R] H :=
    LinearMap.mul' R H ∘ₗ TensorProduct.map g₁ (LinearMap.mul' R H ∘ₗ TensorProduct.map g₂ g₃)
  let e : (H ⊗[R] (H ⊗[R] H)) ⊗[R] (H ⊗[R] H) ≃ₗ[R]
      (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] H) :=
    ((TensorProduct.assoc R H H H).symm.rTensor (H ⊗[R] H)).trans
      ((TensorProduct.assoc R (H ⊗[R] H) H (H ⊗[R] H)).trans
        ((TensorProduct.assoc R H H H).symm.lTensor (H ⊗[R] H)))
  have hΨ : ∀ a₁ a₂ a₃ b c : H,
      Ψ ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] ((a₃ ⊗ₜ[R] b) ⊗ₜ[R] c)) =
        (a₁ * B a₂) * y₁ * (antipode R (B a₃) * B b) * w * antipode R (B c) :=
    fun _ _ _ _ _ ↦ by
      change (_ * _ * y₁) * ((antipode R (B _) * B _ * w) * antipode R (B _)) = _
      simp only [LinearMap.id_apply, CoalgHom.coe_linearMapOfClass, mul_assoc]
  have hLHS :
      ∑ i ∈ (ℛ R x).index, ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
          ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
            ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).index,
              ((ℛ R ((ℛ R x).left i)).left k *
                B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).left l)) *
              y₁ *
              (antipode R (B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).right l)) *
                B ((ℛ R ((ℛ R x).right i)).left r)) *
              w * antipode R (B ((ℛ R ((ℛ R x).right i)).right r)) =
      Ψ (e (TensorProduct.map (comul.lTensor H ∘ₗ comul) (comul (R := R) (A := H))
        (comul x))) := by
    rw [← (ℛ R x).eq]; simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (ℛ R ((ℛ R x).right i)).eq]; simp only [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← (ℛ R ((ℛ R x).left i)).eq]; simp only [TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [LinearMap.lTensor_tmul]
    rw [← (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).eq]
    simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (hΨ _ _ _ _ _).symm
  have hco :
      e.toLinearMap ∘ₗ
        TensorProduct.map (comul.lTensor H ∘ₗ comul) (comul (R := R) (A := H)) ∘ₗ comul =
      TensorProduct.map (comul (R := R) (A := H))
        (TensorProduct.map (comul (R := R) (A := H)) LinearMap.id ∘ₗ comul) ∘ₗ comul := by
    simp [e, coassoc_simps]
  have hco_x := LinearMap.congr_fun hco x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco_x
  have hg₂ : ∀ b : H, g₂ (comul (R := R) b) = counit (R := R) b • w := fun b ↦ by
    have hg₂_tmul : ∀ u v : H, g₂ (u ⊗ₜ[R] v) = (antipode R (B u) * B v) * w := fun _ _ ↦ rfl
    rw [← (ℛ R b).eq, map_sum]; simp_rw [hg₂_tmul, ← Finset.sum_mul]
    have h := sum_antipode_mul_eq_smul ((ℛ R b).induced B)
    have h' : ∑ t ∈ (ℛ R b).index, antipode R (B ((ℛ R b).left t)) * B ((ℛ R b).right t) =
        counit (R := R) b • 1 := by
      simpa only [Repr.induced_index, Repr.induced_left, Repr.induced_right,
        Function.comp_apply, CoalgHomClass.counit_comp_apply] using h
    rw [h', smul_mul_assoc, one_mul]
  have hRHS :
      Ψ (TensorProduct.map (comul (R := R) (A := H))
        (TensorProduct.map (comul (R := R) (A := H)) LinearMap.id ∘ₗ comul) (comul x)) =
      rotaBaxterMul (B : H →ₗ[R] H) x (y₁ * w) := by
    rw [rotaBaxterMul_triple_repr_left (B : H →ₗ[R] H) (ℛ R x)
      (fun i ↦ ℛ R ((ℛ R x).left i)) (y₁ * w), ← (ℛ R x).eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      ← (ℛ R ((ℛ R x).right i)).eq, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
    have hmid :
        ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
          (LinearMap.mul' R H ∘ₗ TensorProduct.map g₂ g₃)
            (comul ((ℛ R ((ℛ R x).right i)).left r) ⊗ₜ[R]
              (ℛ R ((ℛ R x).right i)).right r) =
        w * antipode R (B ((ℛ R x).right i)) := by
      have hterm : ∀ r ∈ (ℛ R ((ℛ R x).right i)).index,
          (LinearMap.mul' R H ∘ₗ TensorProduct.map g₂ g₃)
            (comul ((ℛ R ((ℛ R x).right i)).left r) ⊗ₜ[R]
              (ℛ R ((ℛ R x).right i)).right r) =
          w * antipode R (B (counit (R := R) ((ℛ R ((ℛ R x).right i)).left r) •
            (ℛ R ((ℛ R x).right i)).right r)) := fun r _ ↦ by
        change g₂ (comul ((ℛ R ((ℛ R x).right i)).left r)) *
          antipode R (B ((ℛ R ((ℛ R x).right i)).right r)) = _
        rw [hg₂, smul_mul_assoc, map_smul, map_smul, mul_smul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← map_sum,
        sum_counit_smul (ℛ R ((ℛ R x).right i))]
    have hleft :
        g₁ (comul ((ℛ R x).left i)) =
          ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
            (ℛ R ((ℛ R x).left i)).left k * B ((ℛ R ((ℛ R x).left i)).right k) * y₁ := by
      rw [← (ℛ R ((ℛ R x).left i)).eq, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hterm_i :
        ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
          (LinearMap.mul' R H)
            ((TensorProduct.map g₁ (LinearMap.mul' R H ∘ₗ TensorProduct.map g₂ g₃))
              (comul ((ℛ R x).left i) ⊗ₜ[R]
                (TensorProduct.map (comul (R := R) (A := H)) LinearMap.id)
                  ((ℛ R ((ℛ R x).right i)).left r ⊗ₜ[R]
                    (ℛ R ((ℛ R x).right i)).right r))) =
          g₁ (comul ((ℛ R x).left i)) *
            ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
              (LinearMap.mul' R H ∘ₗ TensorProduct.map g₂ g₃)
                (comul ((ℛ R ((ℛ R x).right i)).left r) ⊗ₜ[R]
                  (ℛ R ((ℛ R x).right i)).right r) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hterm_i, hleft, hmid, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [CoalgHom.coe_linearMapOfClass, mul_assoc]
  rw [hLHS, hco_x, hRHS]

variable [Coalgebra.IsCocomm R H]

/-- Associativity of the Rota–Baxter deformed product `(x *_B y) *_B z = x *_B (y *_B z)`. -/
theorem rotaBaxterMul_assoc (B : H →ₗc[R] H) [hB : IsRotaBaxterOp B] (x y z : H) :
    rotaBaxterMul (B : H →ₗ[R] H) (rotaBaxterMul (B : H →ₗ[R] H) x y) z =
      rotaBaxterMul (B : H →ₗ[R] H) x (rotaBaxterMul (B : H →ₗ[R] H) y z) := by
  let repr_xy : Repr R (rotaBaxterMul (B : H →ₗ[R] H) x y) ((H × H) × (H × H)) :=
    ⟨(ℛ R x).index ×ˢ (ℛ R y).index,
      fun p ↦ rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).left p.1) ((ℛ R y).left p.2),
      fun p ↦ rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).right p.1) ((ℛ R y).right p.2),
      by rw [Finset.sum_product, comul_rotaBaxterMul_repr B (ℛ R x) (ℛ R y)]⟩
  let repr_xy_right : (p : (H × H) × (H × H)) →
      Repr R (repr_xy.right p) ((H × H) × (H × H)) := fun p ↦
    ⟨(ℛ R ((ℛ R x).right p.1)).index ×ˢ (ℛ R ((ℛ R y).right p.2)).index,
      fun q ↦ rotaBaxterMul (B : H →ₗ[R] H)
        ((ℛ R ((ℛ R x).right p.1)).left q.1) ((ℛ R ((ℛ R y).right p.2)).left q.2),
      fun q ↦ rotaBaxterMul (B : H →ₗ[R] H)
        ((ℛ R ((ℛ R x).right p.1)).right q.1) ((ℛ R ((ℛ R y).right p.2)).right q.2),
      by
        rw [Finset.sum_product]
        dsimp only
        exact (comul_rotaBaxterMul_repr B (ℛ R ((ℛ R x).right p.1))
          (ℛ R ((ℛ R y).right p.2))).symm⟩
  rw [rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) repr_xy repr_xy_right z]
  simp only [repr_xy, repr_xy_right, Finset.sum_product]
  have hswap : ∀ i ∈ (ℛ R x).index, ∀ j ∈ (ℛ R y).index,
      ∑ r ∈ (ℛ R ((ℛ R x).right i)).index, ∑ s ∈ (ℛ R ((ℛ R y).right j)).index,
        rotaBaxterMul (B : H →ₗ[R] H) ((ℛ R x).left i) ((ℛ R y).left j) *
          (B : H →ₗ[R] H) (rotaBaxterMul (B : H →ₗ[R] H)
            ((ℛ R ((ℛ R x).right i)).left r) ((ℛ R ((ℛ R y).right j)).left s)) *
          z * antipode R ((B : H →ₗ[R] H) (rotaBaxterMul (B : H →ₗ[R] H)
            ((ℛ R ((ℛ R x).right i)).right r) ((ℛ R ((ℛ R y).right j)).right s))) =
      ∑ s ∈ (ℛ R ((ℛ R y).right j)).index, ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
        (∑ k ∈ (ℛ R ((ℛ R x).left i)).index, ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).index,
          ((ℛ R ((ℛ R x).left i)).left k *
            B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).left l)) *
          ((ℛ R y).left j) *
          (antipode R (B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).right l)) *
            B ((ℛ R ((ℛ R x).right i)).left r)) *
          (B ((ℛ R ((ℛ R y).right j)).left s) * z *
            antipode R (B ((ℛ R ((ℛ R y).right j)).right s))) *
          antipode R (B ((ℛ R ((ℛ R x).right i)).right r))) := fun i _ j _ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) (ℛ R ((ℛ R x).left i))
      (fun k ↦ ℛ R ((ℛ R ((ℛ R x).left i)).right k)) ((ℛ R y).left j)]
    simp only [CoalgHom.coe_linearMapOfClass, ← hB.map_mul_rotaBaxter, antipode_mul_antidistrib,
      Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hswap i hi j hj,
    Finset.sum_comm]
  have houter : ∀ j ∈ (ℛ R y).index,
      ∑ i ∈ (ℛ R x).index, ∑ s ∈ (ℛ R ((ℛ R y).right j)).index,
          ∑ r ∈ (ℛ R ((ℛ R x).right i)).index,
            ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
              ∑ l ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).index,
                ((ℛ R ((ℛ R x).left i)).left k *
                  B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).left l)) *
                ((ℛ R y).left j) *
                (antipode R (B ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).right l)) *
                  B ((ℛ R ((ℛ R x).right i)).left r)) *
                (B ((ℛ R ((ℛ R y).right j)).left s) * z *
                  antipode R (B ((ℛ R ((ℛ R y).right j)).right s))) *
                antipode R (B ((ℛ R ((ℛ R x).right i)).right r)) =
      ∑ s ∈ (ℛ R ((ℛ R y).right j)).index,
        rotaBaxterMul (B : H →ₗ[R] H) x
          ((ℛ R y).left j * B ((ℛ R ((ℛ R y).right j)).left s) * z *
            antipode R (B ((ℛ R ((ℛ R y).right j)).right s))) := fun j _ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simpa only [mul_assoc] using rotaBaxterMul_assoc_collapse B x ((ℛ R y).left j)
      (B ((ℛ R ((ℛ R y).right j)).left s) * z *
        antipode R (B ((ℛ R ((ℛ R y).right j)).right s)))
  rw [Finset.sum_congr rfl houter,
    rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) (ℛ R y)
      (fun j ↦ ℛ R ((ℛ R y).right j)) z, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [CoalgHom.coe_linearMapOfClass, mul_assoc]

end Associativity

/-! ### The Descendent Hopf Algebra `H_B` and Proposition 6 -/

namespace Descendent

section DescendentHopf

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  {B : H →ₗc[R] H} [hB : IsRotaBaxterOp B]

/-- Semiring structure on `Descendent B` equipped with `rotaBaxterMul`. -/
noncomputable instance instSemiring : Semiring (Descendent B) where
  __ := instAddCommMonoid
  __ := instOne
  __ := instMul
  npow n x := npowRec n x
  natCast n := ofDescendent (n : H)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  mul_assoc x y z := ext (rotaBaxterMul_assoc B x.toUnderlying y.toUnderlying z.toUnderlying)
  one_mul x := ext (rotaBaxterMul_one_left (B : H →ₗ[R] H) hB.map_one x.toUnderlying)
  mul_one x := ext (rotaBaxterMul_one_right B x.toUnderlying)
  zero_mul x := ext (by simp)
  mul_zero x := ext (by simp)
  left_distrib x y z := ext (by simp)
  right_distrib x y z := ext (by simp)

/-- `Algebra R` structure on `Descendent B`. -/
noncomputable instance instAlgebra : Algebra R (Descendent B) where
  smul r x := r • x
  algebraMap :=
    { toFun r := ofDescendent (algebraMap R H r)
      map_one' := ext (map_one (algebraMap R H))
      map_mul' r s := ext <| by
        change algebraMap R H (r * s) =
          rotaBaxterMul (B : H →ₗ[R] H) (algebraMap R H r) (algebraMap R H s)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, map_smul, rotaBaxterMul_one_right, smul_smul, mul_comm]
      map_zero' := ext (map_zero (algebraMap R H))
      map_add' r s := ext (map_add (algebraMap R H) r s) }
  commutes' r x := ext <| by
    change rotaBaxterMul (B : H →ₗ[R] H) (algebraMap R H r) x.toUnderlying =
      rotaBaxterMul (B : H →ₗ[R] H) x.toUnderlying (algebraMap R H r)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      rotaBaxterMul_one_left (B : H →ₗ[R] H) hB.map_one, LinearMap.map_smul,
      rotaBaxterMul_one_right]
  smul_def' r x := ext <| by
    change r • x.toUnderlying = rotaBaxterMul (B : H →ₗ[R] H) (algebraMap R H r) x.toUnderlying
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      rotaBaxterMul_one_left (B : H →ₗ[R] H) hB.map_one]

/-- Unwrapping `algebraMap R (Descendent B) r` gives `algebraMap R H r`. -/
@[simp, grind =] theorem toUnderlying_algebraMap (r : R) :
    (algebraMap R (Descendent B) r).toUnderlying = algebraMap R H r := rfl

/-- Wrapping `algebraMap R H r` gives `algebraMap R (Descendent B) r`. -/
@[simp, grind =] theorem ofDescendent_algebraMap (r : R) :
    ofDescendent (B := B) (algebraMap R H r) = algebraMap R (Descendent B) r := rfl

/-- Bialgebra structure on `Descendent B` with descendent multiplication `rotaBaxterMul` and
coalgebra structure inherited from `H`. -/
noncomputable instance instBialgebra : Bialgebra R (Descendent B) :=
  Bialgebra.mk' R (Descendent B)
    (by
      change counit (R := R) (ofDescendent (B := B) (1 : H)) = 1
      rw [counit_ofDescendent, Bialgebra.counit_one])
    (fun {x y} ↦ counit_rotaBaxterMul B x.toUnderlying y.toUnderlying)
    (by
      change comul (R := R) (ofDescendent (B := B) (1 : H)) = 1
      rw [comul_ofDescendent, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        TensorProduct.map_tmul]
      rfl)
    (fun {x y} ↦ by
      cases x with | ofDescendent a => cases y with | ofDescendent b =>
      rw [ofDescendent_mul, comul_ofDescendent, comul_rotaBaxterMul_repr B (ℛ R a) (ℛ R b),
        comul_ofDescendent, comul_ofDescendent, ← (ℛ R a).eq, ← (ℛ R b).eq]
      simp only [map_sum, TensorProduct.map_tmul, Finset.sum_mul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- For any Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`, `Descendent B` is a
cocommutative Hopf algebra with deformed multiplication `rotaBaxterMul (B : H →ₗ[R] H)` and
antipode `descendentAntipode B`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (Descendent B) :=
  HopfAlgebra.ofConvInverse
    ((linearEquiv B).toLinearMap ∘ₗ descendentAntipode B ∘ₗ (linearEquiv B).symm.toLinearMap)
    (WithConv.ext <| LinearMap.ext fun ⟨h⟩ ↦ by
      rw [show ({ toUnderlying := h } : Descendent B) = coalgEquiv B h from rfl,
        ((ℛ R h).induced (coalgEquiv B)).convMul_apply, LinearMap.convOne_apply]
      apply ext
      rw [toUnderlying_algebraMap, CoalgHomClass.counit_comp_apply, toUnderlying_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (mul_descendentAntipode_left B (ℛ R h)))
    (WithConv.ext <| LinearMap.ext fun ⟨h⟩ ↦ by
      rw [show ({ toUnderlying := h } : Descendent B) = coalgEquiv B h from rfl,
        ((ℛ R h).induced (coalgEquiv B)).convMul_apply, LinearMap.convOne_apply]
      apply ext
      rw [toUnderlying_algebraMap, CoalgHomClass.counit_comp_apply, toUnderlying_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (mul_descendentAntipode_right B (ℛ R h)))

/-- Unwrapping `antipode R x` in `Descendent B` gives `descendentAntipode B x.toUnderlying`. -/
@[simp, grind =] theorem toUnderlying_antipode (x : Descendent B) :
    (antipode R x).toUnderlying = descendentAntipode B x.toUnderlying := rfl

/-- Wrapping `descendentAntipode B h` gives `antipode R (ofDescendent h)`. -/
@[simp, grind =] theorem antipode_ofDescendent (h : H) :
    antipode R (ofDescendent (B := B) h) = ofDescendent (descendentAntipode B h) := rfl

/-! ### Bialgebra homomorphism `H_B → H` and Rota–Baxter operator on `H_B` -/

variable (B) in
/-- For any Rota–Baxter operator `B` on a cocommutative Hopf algebra `H`, `B` defines a bialgebra
homomorphism `Descendent B →ₐc[R] H`. -/
noncomputable def toTargetBialgHom : Descendent B →ₐc[R] H where
  toLinearMap := (B : H →ₗ[R] H) ∘ₗ (linearEquiv B).symm.toLinearMap
  counit_comp := by ext x; exact CoalgHomClass.counit_comp_apply B x.toUnderlying
  map_comp_comul := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    cases x
    rw [comul_ofDescendent, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact CoalgHomClass.map_comp_comul_apply B _
  map_one' := hB.map_one
  map_mul' x y := (hB.map_mul_rotaBaxter x.toUnderlying y.toUnderlying).symm

/-- Evaluation of `Descendent.toTargetBialgHom B` at `x`. -/
@[simp, grind =] theorem toTargetBialgHom_apply (x : Descendent B) :
    toTargetBialgHom B x = B x.toUnderlying := rfl

/-- `Descendent.toTargetBialgHom B` intertwines the descendent antipode on `Descendent B` with
the antipode on `H`. -/
theorem toTargetBialgHom_antipode (x : Descendent B) :
    toTargetBialgHom B (antipode R x) = antipode R (toTargetBialgHom B x) :=
  map_descendentAntipode B x.toUnderlying

/-- The transported coalgebra endomorphism `descendentEnd B` is a Rota–Baxter operator on the
descendent Hopf algebra `Descendent B`. -/
theorem isRotaBaxterOp_descendentEnd : IsRotaBaxterOp (descendentEnd B) where
  map_mul_rotaBaxter x y := by
    apply ext
    cases x with | ofDescendent a =>
    change rotaBaxterMul (B : H →ₗ[R] H) (B a) (B y.toUnderlying) =
      toTargetBialgHom B
        (rotaBaxterMul (descendentEnd B : Descendent B →ₗ[R] Descendent B) (coalgEquiv B a) y)
    let 𝓡 := (ℛ R a).induced (coalgEquiv B)
    let 𝓡₂ : (i : H × H) → Repr R (𝓡.right i) (H × H) :=
      fun i ↦ (ℛ R ((ℛ R a).right i)).induced (coalgEquiv B)
    rw [rotaBaxterMul_triple_repr_right (descendentEnd B : Descendent B →ₗ[R] Descendent B)
      𝓡 𝓡₂ y, map_sum]
    simp only [𝓡, 𝓡₂, Repr.induced_index, Repr.induced_left, Repr.induced_right,
      Function.comp_apply, coalgEquiv_apply]
    have hstep : ∀ i ∈ (ℛ R a).index,
        toTargetBialgHom B (∑ j ∈ (ℛ R ((ℛ R a).right i)).index,
          ofDescendent (B := B) ((ℛ R a).left i) *
            (descendentEnd B : Descendent B →ₗ[R] Descendent B)
              (ofDescendent ((ℛ R ((ℛ R a).right i)).left j)) * y *
            antipode R ((descendentEnd B : Descendent B →ₗ[R] Descendent B)
              (ofDescendent ((ℛ R ((ℛ R a).right i)).right j)))) =
        ∑ j ∈ (ℛ R ((ℛ R a).right i)).index,
          B ((ℛ R a).left i) *
            B (B ((ℛ R ((ℛ R a).right i)).left j)) * B y.toUnderlying *
            antipode R (B (B ((ℛ R ((ℛ R a).right i)).right j))) := fun i _ ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, toTargetBialgHom_apply, toUnderlying_antipode,
        CoalgHom.coe_linearMapOfClass, toUnderlying_descendentEnd, map_descendentAntipode]
    rw [Finset.sum_congr rfl hstep]
    have hfin := rotaBaxterMul_triple_repr_right (B : H →ₗ[R] H) ((ℛ R a).induced B)
      (fun i ↦ (ℛ R ((ℛ R a).right i)).induced B) (B y.toUnderlying)
    simpa only [Repr.induced_index, Repr.induced_left, Repr.induced_right, Function.comp_apply,
      CoalgHom.coe_linearMapOfClass] using hfin

end DescendentHopf

section RingInstance

variable {R H : Type*} [CommSemiring R] [Ring H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  {B : H →ₗc[R] H} [IsRotaBaxterOp B]

/-- Ring structure on `Descendent B` when `H` is a ring. -/
noncomputable instance instRing : Ring (Descendent B) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast z := ofDescendent (z : H)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

end RingInstance

end Descendent

end Papers.arxiv_2011_14390.HopfRB
