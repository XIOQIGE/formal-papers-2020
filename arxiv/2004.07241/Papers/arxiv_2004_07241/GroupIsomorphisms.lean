module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Finite Hyperfields of Order
   $n\leq 5$", arXiv:2004.07241 (v1), https://arxiv.org/abs/2004.07241v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_07241.GroupHyperfields
public import Mathlib.Algebra.Group.Units.Equiv

import Mathlib.Data.ZMod.Basic

/-!
# Group-Hyperfield Representation, Isomorphisms, Morphisms, and Quotient Cardinality

Building on `Papers.arxiv_2004_07241.GroupHyperfields`, this module proves:

1. **Representation theorem (`equivWithZeroGroupHyper`)**: every `KrasnerHyperfield K` equipped
   with `φ : Kˣ ≃* G` is isomorphic (`KrasnerEquiv`) to
   `WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ)`, whose `1 ⊞ g` table satisfies
   `ValidOnePlus`.
2. **Isomorphism criterion (`krasnerEquiv_withZeroGroupHyper_iff`)**: two valid
   `WithZeroGroupHyper` hyperfields are `KrasnerEquiv` iff there exists `ψ : G₁ ≃* G₂` sending
   `e₁ ↦ e₂` and `op₁ g` onto `op₂ (ψ g)`.
3. **Small-group automorphisms and decidable non-isomorphism (`autTableIsoBool`)**: classifies
   all multiplicative automorphisms of `C₂`, `C₃`, `C₄`, and `C₂ × C₂`, and gives a decidable
   check for `IsEmpty (KrasnerEquiv ...)`, plus `WithZeroGroupHyper.mkHom` and
   `tableHomSubsetBool` for diagram morphisms.
4. **Quotient cardinality framework**: defines `krasnerEquivSetoid` and proves
   `quotient_card_eq_of_classification` and `quotient_subtype_card_eq_of_classification`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### Section 1: Representation Theorem -/

section Representation
variable (K : Type*) [KrasnerHyperfield K] {G : Type*} [CommGroup G] (φ : Kˣ ≃* G)

private lemma neg_one_ne_zero_krasner : (-1 : K) ≠ 0 := fun h ↦
  one_ne_zero (by rw [← neg_neg (1 : K), h, Polygroup.neg_zero])

/-- The multiplicative unit `-1` in a `KrasnerHyperfield`. -/
def unitNegOne : Kˣ := Units.mk0 (-1 : K) (neg_one_ne_zero_krasner K)

/-- Coercion of `unitNegOne K` to `K` is `-1`. -/
@[simp, grind =] theorem coe_unitNegOne : ((unitNegOne K : Kˣ) : K) = -1 := by
  simp [unitNegOne]

/-- The image of `-1` under `φ : Kˣ ≃* G`. -/
def negOneImg : G := φ (unitNegOne K)

/-- `negOneImg K φ` is self-inverse in `G`. -/
theorem negOneImg_mul_self : negOneImg K φ * negOneImg K φ = 1 := by
  rw [negOneImg, ← map_mul]
  have h1 : unitNegOne K * unitNegOne K = 1 := by
    ext; simp [coe_unitNegOne]
  rw [h1, map_one]

/-- Multiplicative equivalence `K ≃* WithZero G` induced by `φ : Kˣ ≃* G`. -/
noncomputable def krasnerMulEquivWithZero : K ≃* WithZero G where
  toFun x := WithZero.map' φ.toMonoidHom (krasnerUnitsMulWithZeroEquiv K x)
  invFun y := (krasnerUnitsMulWithZeroEquiv K).symm (WithZero.map' φ.symm.toMonoidHom y)
  left_inv x := by
    have h : ∀ z : WithZero Kˣ,
        WithZero.map' φ.symm.toMonoidHom (WithZero.map' φ.toMonoidHom z) = z := fun z ↦ by
      induction z using WithZero.recZeroCoe with
      | zero => rfl
      | coe u => simp [WithZero.map'_coe]
    change (krasnerUnitsMulWithZeroEquiv K).symm
      (WithZero.map' φ.symm.toMonoidHom
        (WithZero.map' φ.toMonoidHom (krasnerUnitsMulWithZeroEquiv K x))) = x
    rw [h, MulEquiv.symm_apply_apply]
  right_inv y := by
    have h : ∀ z : WithZero G,
        WithZero.map' φ.toMonoidHom (WithZero.map' φ.symm.toMonoidHom z) = z := fun z ↦ by
      induction z using WithZero.recZeroCoe with
      | zero => rfl
      | coe g => simp [WithZero.map'_coe]
    change WithZero.map' φ.toMonoidHom
      (krasnerUnitsMulWithZeroEquiv K
        ((krasnerUnitsMulWithZeroEquiv K).symm (WithZero.map' φ.symm.toMonoidHom y))) = y
    rw [MulEquiv.apply_symm_apply, h]
  map_mul' x y := by
    rw [map_mul, map_mul]

/-- Evaluation of `krasnerMulEquivWithZero` at `0`. -/
@[simp, grind =] theorem krasnerMulEquivWithZero_zero :
    krasnerMulEquivWithZero K φ 0 = 0 := by
  simp [krasnerMulEquivWithZero, WithZero.map'_zero]

/-- Evaluation of `krasnerMulEquivWithZero` at a unit `(u : Kˣ)`. -/
@[simp, grind =] theorem krasnerMulEquivWithZero_coe (u : Kˣ) :
    krasnerMulEquivWithZero K φ (u : K) = (φ u : WithZero G) := by
  simp [krasnerMulEquivWithZero]

/-- Inverse evaluation of `krasnerMulEquivWithZero` at `0`. -/
@[simp, grind =] theorem krasnerMulEquivWithZero_symm_zero :
    (krasnerMulEquivWithZero K φ).symm 0 = 0 := by
  simp [krasnerMulEquivWithZero, WithZero.map'_zero]

/-- Inverse evaluation of `krasnerMulEquivWithZero` at `(g : WithZero G)`. -/
@[simp, grind =] theorem krasnerMulEquivWithZero_symm_coe (g : G) :
    (krasnerMulEquivWithZero K φ).symm (g : WithZero G) = ((φ.symm g : Kˣ) : K) := by
  simp [krasnerMulEquivWithZero]

/-- Induced `1 ⊞ g` table on `G` extracted from a `KrasnerHyperfield K` along `φ : Kˣ ≃* G`. -/
noncomputable def inducedOnePlus : G → Set (WithZero G) :=
  fun g ↦ (krasnerMulEquivWithZero K φ) '' HyperAdd.hadd (1 : K) ((φ.symm g : Kˣ) : K)

/-- Any `KrasnerHyperfield K` with `φ : Kˣ ≃* G` is isomorphic (`KrasnerEquiv`) to
`WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ)`. -/
noncomputable def equivWithZeroGroupHyper :
    KrasnerEquiv K (WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ)) where
  toFun x := ⟨krasnerMulEquivWithZero K φ x⟩
  invFun y := (krasnerMulEquivWithZero K φ).symm y.val
  left_inv x := (krasnerMulEquivWithZero K φ).symm_apply_apply x
  right_inv y := WithZeroGroupHyper.ext ((krasnerMulEquivWithZero K φ).apply_symm_apply y.val)
  map_zero' := by simp
  map_mul' x y := by
    ext; change krasnerMulEquivWithZero K φ (x * y) = _
    rw [map_mul]; rfl
  image_hadd' x y := by
    by_cases hx : x = 0
    · subst hx
      rw [Polygroup.zero_hadd, Set.image_singleton]
      ext z; simp [WithZeroGroupHyper.ext_iff]
    by_cases hy : y = 0
    · subst hy
      rw [Polygroup.hadd_zero, Set.image_singleton]
      ext z; simp [WithZeroGroupHyper.ext_iff]
    let u₁ : Kˣ := Units.mk0 x hx
    let u₂ : Kˣ := Units.mk0 y hy
    have hxy : HyperAdd.hadd x y =
        ((u₁ : K) * ·) '' HyperAdd.hadd (1 : K) ((u₁⁻¹ * u₂ : Kˣ) : K) := by
      rw [NonUnitalKrasnerHyperring.mul_hadd (u₁ : K) 1 ((u₁⁻¹ * u₂ : Kˣ) : K), mul_one,
        ← Units.val_mul, mul_inv_cancel_left]
      rfl
    have he1 : krasnerMulEquivWithZero K φ x = (φ u₁ : WithZero G) := by
      simpa [u₁] using krasnerMulEquivWithZero_coe K φ u₁
    have he2 : krasnerMulEquivWithZero K φ y = (φ u₂ : WithZero G) := by
      simpa [u₂] using krasnerMulEquivWithZero_coe K φ u₂
    ext z
    simp only [Set.mem_image, WithZeroGroupHyper.mem_hadd_iff, he1, he2,
      WithZeroGroupHyper.mem_wzHadd_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hxy, Set.mem_image] at hw
      rcases hw with ⟨t, ht, rfl⟩
      have hm : krasnerMulEquivWithZero K φ ((u₁ : K) * t) =
          (φ u₁ : WithZero G) * krasnerMulEquivWithZero K φ t := by
        rw [map_mul, krasnerMulEquivWithZero_coe]
      rw [hm, ← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
      refine ⟨t, ?_, rfl⟩
      simpa [map_mul, map_inv] using ht
    · intro hz
      let tz := (φ u₁ : WithZero G)⁻¹ * z.val
      change tz ∈ inducedOnePlus K φ ((φ u₁)⁻¹ * φ u₂) at hz
      rcases hz with ⟨t, ht, htz⟩
      have hxt : (u₁ : K) * t ∈ HyperAdd.hadd x y := by
        rw [hxy, Set.mem_image]
        refine ⟨t, ?_, rfl⟩
        simpa [map_mul, map_inv] using ht
      refine ⟨(u₁ : K) * t, hxt, WithZeroGroupHyper.ext ?_⟩
      change krasnerMulEquivWithZero K φ ((u₁ : K) * t) = z.val
      rw [map_mul, krasnerMulEquivWithZero_coe, htz]
      dsimp only [tz]
      rw [← mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, one_mul]

/-- The induced table `inducedOnePlus K φ` automatically satisfies `ValidOnePlus`. -/
theorem validOnePlus_inducedOnePlus :
    ValidOnePlus (negOneImg K φ) (inducedOnePlus K φ) := by
  let e := equivWithZeroGroupHyper K φ
  have h1 : ∀ g : G, (e '' HyperAdd.hadd (1 : K) ((φ.symm g : Kˣ) : K)) =
      {z : WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ) |
        z.val ∈ inducedOnePlus K φ g} := fun g ↦ by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, inducedOnePlus]
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨w, hw, congrArg WithZeroGroupHyper.val hzw⟩,
      fun ⟨w, hw, hzw⟩ ↦ ⟨w, hw, WithZeroGroupHyper.ext hzw⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    simp only [inducedOnePlus, Set.mem_image]
    constructor
    · rintro ⟨w, hw, hwg⟩
      have hw0 : w = 0 := (krasnerMulEquivWithZero K φ).injective
        (hwg.trans (krasnerMulEquivWithZero_zero K φ).symm)
      subst hw0
      have hneg : ((φ.symm g : Kˣ) : K) = -1 := Polygroup.zero_mem_hadd_iff.mp hw
      have hu : φ.symm g = unitNegOne K := Units.ext hneg
      rw [negOneImg, ← hu, φ.apply_symm_apply]
    · rintro rfl
      refine ⟨0, ?_, krasnerMulEquivWithZero_zero K φ⟩
      rw [negOneImg, φ.symm_apply_apply, coe_unitNegOne]
      exact Polygroup.zero_mem_hadd_neg 1
  · intro g
    obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty (1 : K) ((φ.symm g : Kˣ) : K)
    exact ⟨krasnerMulEquivWithZero K φ w, w, hw, rfl⟩
  · intro x y hy
    rcases hy with ⟨w, hw, hwy⟩
    have hw_eq : w = ((φ.symm y : Kˣ) : K) :=
      (krasnerMulEquivWithZero K φ).injective (hwy.trans (by simp))
    subst hw_eq
    have hcomm : ((φ.symm y : Kˣ) : K) ∈ HyperAdd.hadd ((φ.symm x : Kˣ) : K) 1 := by
      rwa [AddCanonicalHypergroup.hadd_comm]
    have hmul : ((φ.symm x⁻¹ * φ.symm y : Kˣ) : K) ∈
        (((φ.symm x : Kˣ) : K)⁻¹ * ·) '' HyperAdd.hadd ((φ.symm x : Kˣ) : K) 1 :=
      ⟨((φ.symm y : Kˣ) : K), hcomm, by dsimp only; simp [map_inv]⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd] at hmul
    have hinv1 : ((φ.symm x : Kˣ) : K)⁻¹ * ((φ.symm x : Kˣ) : K) = 1 :=
      inv_mul_cancel₀ (Units.ne_zero _)
    rw [hinv1, mul_one] at hmul
    have hx_inv : ((φ.symm x : Kˣ) : K)⁻¹ = ((φ.symm x⁻¹ : Kˣ) : K) := by
      simp [map_inv]
    rw [hx_inv] at hmul
    refine ⟨((φ.symm (x⁻¹ * y) : Kˣ) : K), ?_, by simp⟩
    simpa [map_mul, map_inv] using hmul
  · intro x y hy
    rcases hy with ⟨w, hw, hwy⟩
    have hw_eq : w = ((φ.symm y : Kˣ) : K) :=
      (krasnerMulEquivWithZero K φ).injective (hwy.trans (by simp))
    subst hw_eq
    have hh1 := (Polygroup.mem_hadd_rev hw).1
    have hsc : ((φ.symm y : Kˣ) : K)⁻¹ * 1 ∈
        (((φ.symm y : Kˣ) : K)⁻¹ * ·) ''
          HyperAdd.hadd ((φ.symm y : Kˣ) : K) (-((φ.symm x : Kˣ) : K)) :=
      ⟨1, hh1, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd, inv_mul_cancel₀ (Units.ne_zero _), mul_one] at hsc
    have heq : ((φ.symm y : Kˣ) : K)⁻¹ * (-((φ.symm x : Kˣ) : K)) =
        ((φ.symm (negOneImg K φ * x * y⁻¹) : Kˣ) : K) := by
      have hneg : -((φ.symm x : Kˣ) : K) = ((unitNegOne K * φ.symm x : Kˣ) : K) := by
        simp [coe_unitNegOne]
      have hinv : ((φ.symm y : Kˣ) : K)⁻¹ = (((φ.symm y)⁻¹ : Kˣ) : K) := by simp
      rw [hneg, hinv, ← Units.val_mul]
      congr 1
      apply φ.injective
      simp only [map_mul, map_inv, φ.apply_symm_apply, negOneImg]
      ac_rfl
    rw [heq] at hsc
    exact ⟨((φ.symm y⁻¹ : Kˣ) : K), by simpa [map_inv] using hsc, by simp⟩
  · intro x y
    have hassoc := Polygroup.hadd_assoc (1 : K) ((φ.symm x : Kˣ) : K) ((φ.symm y : Kˣ) : K)
    have hL : e '' haddRight (HyperAdd.hadd (1 : K) ((φ.symm x : Kˣ) : K))
          ((φ.symm y : Kˣ) : K) =
        {z : WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ) |
          z.val ∈ Hyperop.hopRight (WithZeroGroupHyper.wzHadd (inducedOnePlus K φ))
            (inducedOnePlus K φ x) (y : WithZero G)} := by
      have he_img : e '' haddRight (HyperAdd.hadd (1 : K) ((φ.symm x : Kˣ) : K))
            ((φ.symm y : Kˣ) : K) =
          haddRight (e '' HyperAdd.hadd (1 : K) ((φ.symm x : Kˣ) : K))
            (e ((φ.symm y : Kˣ) : K)) := by
        ext z
        simp only [Set.mem_image, mem_haddRight_iff]
        constructor
        · rintro ⟨w, ⟨u, hu, hwu⟩, rfl⟩
          refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
          rw [← e.image_hadd]; exact ⟨w, hwu, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, hzu⟩
          rw [← e.image_hadd] at hzu
          rcases hzu with ⟨w, hwu, rfl⟩
          exact ⟨w, ⟨u, hu, hwu⟩, rfl⟩
      rw [he_img, h1 x]
      ext z
      have hey : e ((φ.symm y : Kˣ) : K) = ⟨(y : WithZero G)⟩ := by
        ext; change krasnerMulEquivWithZero K φ ((φ.symm y : Kˣ) : K) = (y : WithZero G); simp
      rw [hey]
      simp only [mem_haddRight_iff, Hyperop.mem_hopRight_iff, Set.mem_ofPred_eq,
        WithZeroGroupHyper.mem_hadd_iff]
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u.val, hu, hzu⟩, fun ⟨u, hu, hzu⟩ ↦ ⟨⟨u⟩, hu, hzu⟩⟩
    have hR : e '' haddLeft (1 : K) (HyperAdd.hadd ((φ.symm x : Kˣ) : K) ((φ.symm y : Kˣ) : K)) =
        {z : WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ) |
          z.val ∈ Hyperop.hopLeft (WithZeroGroupHyper.wzHadd (inducedOnePlus K φ))
            (1 : WithZero G) (WithZeroGroupHyper.wzHadd (inducedOnePlus K φ) x y)} := by
      have hex : e '' HyperAdd.hadd ((φ.symm x : Kˣ) : K) ((φ.symm y : Kˣ) : K) =
          {v : WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ) |
            v.val ∈ WithZeroGroupHyper.wzHadd (inducedOnePlus K φ) x y} := by
        rw [e.image_hadd]
        have hx' : e ((φ.symm x : Kˣ) : K) = ⟨(x : WithZero G)⟩ := by
          ext; change krasnerMulEquivWithZero K φ ((φ.symm x : Kˣ) : K) = (x : WithZero G); simp
        have hy' : e ((φ.symm y : Kˣ) : K) = ⟨(y : WithZero G)⟩ := by
          ext; change krasnerMulEquivWithZero K φ ((φ.symm y : Kˣ) : K) = (y : WithZero G); simp
        rw [hx', hy']; rfl
      have he_img : e '' haddLeft (1 : K)
            (HyperAdd.hadd ((φ.symm x : Kˣ) : K) ((φ.symm y : Kˣ) : K)) =
          haddLeft (1 : WithZeroGroupHyper G (negOneImg K φ) (inducedOnePlus K φ))
            (e '' HyperAdd.hadd ((φ.symm x : Kˣ) : K) ((φ.symm y : Kˣ) : K)) := by
        ext z
        simp only [Set.mem_image, mem_haddLeft_iff]
        constructor
        · rintro ⟨w, ⟨v, hv, hvw⟩, rfl⟩
          refine ⟨e v, ⟨v, hv, rfl⟩, ?_⟩
          rw [← e.map_one, ← e.image_hadd]; exact ⟨w, hvw, rfl⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, hzv⟩
          rw [← e.map_one, ← e.image_hadd] at hzv
          rcases hzv with ⟨w, hvw, rfl⟩
          exact ⟨w, ⟨v, hv, hvw⟩, rfl⟩
      rw [he_img, hex]
      ext z
      simp only [mem_haddLeft_iff, Hyperop.mem_hopLeft_iff, Set.mem_ofPred_eq,
        WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.val_one]
      exact ⟨fun ⟨v, hv, hzv⟩ ↦ ⟨v.val, hv, hzv⟩, fun ⟨v, hv, hzv⟩ ↦ ⟨⟨v⟩, hv, hzv⟩⟩
    have hEq := congrArg (e '' ·) hassoc
    rw [hL, hR] at hEq
    ext w
    have hmem := Set.ext_iff.mp hEq ⟨w⟩
    simpa only [Set.mem_ofPred_eq] using hmem

end Representation

/-! ### Section 2: Isomorphism Criteria -/

section IsomorphismCriteria

/-- Any `KrasnerEquiv` between Krasner hyperfields induces a multiplicative isomorphism between
their unit groups. -/
def krasnerEquiv_to_unitsMulEquiv {K L : Type*} [KrasnerHyperfield K] [KrasnerHyperfield L]
    (e : KrasnerEquiv K L) : Kˣ ≃* Lˣ where
  toFun u := Units.mk0 (e u) fun h ↦
    u.ne_zero (EquivLike.injective e (h.trans e.map_zero.symm))
  invFun v := Units.mk0 (e.symm v) fun h ↦
    v.ne_zero (EquivLike.injective e.symm (h.trans e.symm.map_zero.symm))
  left_inv u := Units.ext (e.symm_apply_apply u)
  right_inv v := Units.ext (e.apply_symm_apply v)
  map_mul' u₁ u₂ := Units.ext (e.map_mul u₁ u₂)

/-- `KrasnerEquiv` preserves the condition `1 = -1`. -/
theorem krasnerEquiv_one_eq_neg_one_iff {K L : Type*} [KrasnerHyperfield K] [KrasnerHyperfield L]
    (e : KrasnerEquiv K L) : (1 : K) = -1 ↔ (1 : L) = -1 := by
  constructor
  · intro h
    calc (1 : L) = e 1 := e.map_one.symm
      _ = e (-1) := congrArg e h
      _ = -e 1 := e.map_neg 1
      _ = -1 := by rw [e.map_one]
  · intro h
    apply EquivLike.injective e
    rw [e.map_one, e.map_neg, e.map_one]
    exact h

/-- Construct a `KrasnerEquiv` between two `WithZeroGroupHyper` carriers from a group isomorphism
`ψ : G₁ ≃* G₂` mapping `op₁ g` onto `op₂ (ψ g)`. -/
def WithZeroGroupHyper.equivOfMulEquiv {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    {e₁ : G₁} {e₂ : G₂} {op₁ : G₁ → Set (WithZero G₁)} {op₂ : G₂ → Set (WithZero G₂)}
    (ψ : G₁ ≃* G₂) (hψop : ∀ g : G₁, (WithZero.map' ψ.toMonoidHom) '' op₁ g = op₂ (ψ g)) :
    KrasnerEquiv (WithZeroGroupHyper G₁ e₁ op₁) (WithZeroGroupHyper G₂ e₂ op₂) where
  toFun x := ⟨WithZero.map' ψ.toMonoidHom x.val⟩
  invFun y := ⟨WithZero.map' ψ.symm.toMonoidHom y.val⟩
  left_inv x := WithZeroGroupHyper.ext (by
    rcases x with ⟨v⟩
    induction v using WithZero.recZeroCoe <;> simp [WithZero.map'_zero])
  right_inv y := WithZeroGroupHyper.ext (by
    rcases y with ⟨v⟩
    induction v using WithZero.recZeroCoe <;> simp [WithZero.map'_zero])
  map_zero' := by simp [WithZero.map'_zero]
  map_mul' x y := by
    ext; change WithZero.map' ψ.toMonoidHom (x.val * y.val) = _; rw [map_mul]; rfl
  image_hadd' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    induction x using WithZero.recZeroCoe with
    | zero =>
      ext z
      simp only [Set.mem_image, WithZeroGroupHyper.mem_hadd_iff,
        WithZeroGroupHyper.wzHadd_zero_left, Set.mem_singleton_iff, WithZero.map'_zero]
      exact ⟨fun ⟨u, hu, huz⟩ ↦ by subst huz; rw [WithZeroGroupHyper.ext hu],
        fun hz ↦ ⟨⟨y⟩, rfl, WithZeroGroupHyper.ext hz.symm⟩⟩
    | coe g₁ =>
      induction y using WithZero.recZeroCoe with
      | zero =>
        ext z
        simp only [Set.mem_image, WithZeroGroupHyper.mem_hadd_iff,
          WithZeroGroupHyper.wzHadd_zero_right, Set.mem_singleton_iff, WithZero.map'_zero]
        exact ⟨fun ⟨u, hu, huz⟩ ↦ by
            subst huz; rw [WithZeroGroupHyper.ext hu]
            exact WithZero.map'_coe _ _,
          fun hz ↦ ⟨⟨(g₁ : WithZero G₁)⟩, rfl,
            WithZeroGroupHyper.ext (by rw [WithZero.map'_coe]; exact hz.symm)⟩⟩
      | coe g₂ =>
        ext z
        simp only [Set.mem_image, WithZeroGroupHyper.mem_hadd_iff,
          WithZeroGroupHyper.mem_wzHadd_coe, WithZero.map'_coe]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hmem : WithZero.map' ψ.toMonoidHom ((g₁ : WithZero G₁)⁻¹ * u.val) ∈
              op₂ (ψ (g₁⁻¹ * g₂)) := by
            rw [← hψop]; exact ⟨_, hu, rfl⟩
          rw [map_mul (WithZero.map' ψ.toMonoidHom), map_inv₀ (WithZero.map' ψ.toMonoidHom),
            WithZero.map'_coe, map_mul ψ, map_inv ψ] at hmem
          exact hmem
        · intro hz
          have hz' : ((ψ g₁ : WithZero G₂)⁻¹ * z.val) ∈ op₂ (ψ (g₁⁻¹ * g₂)) := by
            simpa [map_mul, map_inv] using hz
          rw [← hψop (g₁⁻¹ * g₂)] at hz'
          rcases hz' with ⟨v, hv, hvz⟩
          refine ⟨⟨(g₁ : WithZero G₁) * v⟩, ?_, WithZeroGroupHyper.ext ?_⟩
          · dsimp only
            rwa [← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
          · change WithZero.map' ψ.toMonoidHom ((g₁ : WithZero G₁) * v) = z.val
            rw [map_mul, WithZero.map'_coe, hvz]
            change (ψ g₁ : WithZero G₂) * ((ψ g₁ : WithZero G₂)⁻¹ * z.val) = z.val
            rw [← mul_assoc, mul_inv_cancel₀ WithZero.coe_ne_zero, one_mul]

/-- Exact characterization of `KrasnerEquiv` between two valid `WithZeroGroupHyper` hyperfields.
-/
theorem krasnerEquiv_withZeroGroupHyper_iff {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    {e₁ : G₁} {e₂ : G₂} {op₁ : G₁ → Set (WithZero G₁)} {op₂ : G₂ → Set (WithZero G₂)}
    (_he₁ : e₁ * e₁ = 1) (_he₂ : e₂ * e₂ = 1)
    (hv₁ : ValidOnePlus e₁ op₁) (hv₂ : ValidOnePlus e₂ op₂) :
    Nonempty (KrasnerEquiv (WithZeroGroupHyper G₁ e₁ op₁) (WithZeroGroupHyper G₂ e₂ op₂)) ↔
      ∃ ψ : G₁ ≃* G₂, ψ e₁ = e₂ ∧
        ∀ g : G₁, (WithZero.map' ψ.toMonoidHom) '' op₁ g = op₂ (ψ g) := by
  constructor
  · rintro ⟨f⟩
    have hcoe : ∀ g : G₁, (f ⟨(g : WithZero G₁)⟩).val ≠ 0 := fun g h ↦
      WithZero.coe_ne_zero (congrArg WithZeroGroupHyper.val (EquivLike.injective f
        ((WithZeroGroupHyper.ext h).trans f.map_zero.symm)))
    have hcoe_symm : ∀ g' : G₂, (f.symm ⟨(g' : WithZero G₂)⟩).val ≠ 0 := fun g' h ↦
      WithZero.coe_ne_zero (congrArg WithZeroGroupHyper.val (EquivLike.injective f.symm
        ((WithZeroGroupHyper.ext h).trans f.symm.map_zero.symm)))
    let ψ : G₁ ≃* G₂ :=
      { toFun := fun g ↦ WithZero.unzero (hcoe g)
        invFun := fun g' ↦ WithZero.unzero (hcoe_symm g')
        left_inv := fun g ↦ by
          apply WithZero.coe_injective
          dsimp only
          rw [WithZero.coe_unzero]
          have hf1 : (⟨((WithZero.unzero (hcoe g) : G₂) : WithZero G₂)⟩ :
              WithZeroGroupHyper G₂ e₂ op₂) = f ⟨(g : WithZero G₁)⟩ := by
            ext; simp [WithZero.coe_unzero]
          rw [hf1, f.symm_apply_apply]
        right_inv := fun g' ↦ by
          apply WithZero.coe_injective
          dsimp only
          rw [WithZero.coe_unzero]
          have hf1 : (⟨((WithZero.unzero (hcoe_symm g') : G₁) : WithZero G₁)⟩ :
              WithZeroGroupHyper G₁ e₁ op₁) = f.symm ⟨(g' : WithZero G₂)⟩ := by
            ext; simp [WithZero.coe_unzero]
          rw [hf1, f.apply_symm_apply]
        map_mul' := fun g₁ g₂ ↦ by
          apply WithZero.coe_injective
          simp only [WithZero.coe_mul, WithZero.coe_unzero]
          change (f (⟨(g₁ : WithZero G₁)⟩ * ⟨(g₂ : WithZero G₁)⟩)).val = _
          rw [f.map_mul]; rfl }
    have hf_val : ∀ x : WithZeroGroupHyper G₁ e₁ op₁,
        (f x).val = WithZero.map' ψ.toMonoidHom x.val := fun x ↦ by
      induction hx : x.val using WithZero.recZeroCoe with
      | zero =>
        have hx0 : x = 0 := WithZeroGroupHyper.ext hx
        subst hx0; rw [f.map_zero, WithZero.map'_zero]; rfl
      | coe g =>
        have hx' : x = ⟨(g : WithZero G₁)⟩ := WithZeroGroupHyper.ext hx
        subst hx'; simp [ψ]
    have hf1_eq : f (1 : WithZeroGroupHyper G₁ e₁ op₁) = 1 := by
      ext
      rw [hf_val]
      change WithZero.map' ψ.toMonoidHom (1 : WithZero G₁) = 1
      rw [← WithZero.coe_one, WithZero.map'_coe]
      exact congrArg WithZero.coe ψ.map_one
    have hψe : ψ e₁ = e₂ := by
      have himg := f.image_hadd (1 : WithZeroGroupHyper G₁ e₁ op₁) ⟨(e₁ : WithZero G₁)⟩
      have h0 : (0 : WithZeroGroupHyper G₁ e₁ op₁) ∈
          HyperAdd.hadd (1 : WithZeroGroupHyper G₁ e₁ op₁) ⟨(e₁ : WithZero G₁)⟩ := by
        rw [WithZeroGroupHyper.mem_hadd_one_coe]
        exact (hv₁.zero_mem_iff e₁).mpr rfl
      have h0' : f 0 ∈ HyperAdd.hadd (f 1) (f ⟨(e₁ : WithZero G₁)⟩) :=
        himg ▸ ⟨0, h0, rfl⟩
      have he1' : f ⟨(e₁ : WithZero G₁)⟩ = ⟨(ψ e₁ : WithZero G₂)⟩ := by
        ext; exact hf_val ⟨(e₁ : WithZero G₁)⟩
      rw [f.map_zero, hf1_eq, he1', WithZeroGroupHyper.mem_hadd_one_coe] at h0'
      exact (hv₂.zero_mem_iff (ψ e₁)).mp h0'
    refine ⟨ψ, hψe, fun g ↦ ?_⟩
    have himg := f.image_hadd (1 : WithZeroGroupHyper G₁ e₁ op₁) ⟨(g : WithZero G₁)⟩
    rw [hf1_eq] at himg
    have hg' : f ⟨(g : WithZero G₁)⟩ = ⟨(ψ g : WithZero G₂)⟩ := by
      ext; exact hf_val ⟨(g : WithZero G₁)⟩
    rw [hg'] at himg
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hm : (⟨WithZero.map' ψ.toMonoidHom u⟩ : WithZeroGroupHyper G₂ e₂ op₂) ∈
          f '' HyperAdd.hadd (1 : WithZeroGroupHyper G₁ e₁ op₁) ⟨(g : WithZero G₁)⟩ :=
        ⟨⟨u⟩, (WithZeroGroupHyper.mem_hadd_one_coe g ⟨u⟩).mpr hu,
          WithZeroGroupHyper.ext (hf_val ⟨u⟩)⟩
      rw [himg] at hm
      exact (WithZeroGroupHyper.mem_hadd_one_coe (ψ g) _).mp hm
    · intro hw
      have hm : (⟨w⟩ : WithZeroGroupHyper G₂ e₂ op₂) ∈
          f '' HyperAdd.hadd (1 : WithZeroGroupHyper G₁ e₁ op₁) ⟨(g : WithZero G₁)⟩ := by
        rw [himg]
        exact (WithZeroGroupHyper.mem_hadd_one_coe (ψ g) ⟨w⟩).mpr hw
      rcases hm with ⟨z, hz, hzw⟩
      refine ⟨z.val, (WithZeroGroupHyper.mem_hadd_one_coe g z).mp hz, ?_⟩
      rw [← hf_val z, hzw]
  · rintro ⟨ψ, _, hψop⟩
    exact ⟨WithZeroGroupHyper.equivOfMulEquiv ψ hψop⟩

end IsomorphismCriteria

/-! ### Section 3: Small-Group Automorphisms, Morphism Builders, and Quotient Counting -/

section GroupAutomorphisms

/-- The cyclic group of order `2`, `C₂ = Multiplicative (ZMod 2)`. -/
abbrev C2 : Type := Multiplicative (ZMod 2)
/-- Generator `a` of `C₂`. -/
@[expose] def c2_a : C2 := Multiplicative.ofAdd 1
/-- Exhaustive list of all elements of `C₂`. -/
@[expose] def c2_xs : List C2 := [1, c2_a]
/-- Every element of `C₂` lies in `c2_xs`. -/
theorem mem_c2_xs (g : C2) : g ∈ c2_xs := by revert g; decide

/-- Every multiplicative automorphism of `Multiplicative (ZMod 2)` is the identity. -/
theorem mulEquiv_zmod2_eq_refl (ψ : Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 2)) :
    ψ = MulEquiv.refl _ := by
  ext x
  have h2 : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases h2 x with rfl | rfl
  · simp
  · have ha : ψ (Multiplicative.ofAdd 1) ≠ 1 := fun h ↦ by
      have h1 := ψ.injective (h.trans ψ.map_one.symm)
      exact absurd h1 (by decide)
    rcases h2 (ψ (Multiplicative.ofAdd 1)) with h | h
    · exact absurd h ha
    · exact h

/-- Every multiplicative automorphism of `Multiplicative (ZMod 3)` is either `id` or `x ↦ x⁻¹`.
-/
theorem mulEquiv_zmod3_cases (ψ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3)) :
    (∀ x, ψ x = x) ∨ (∀ x, ψ x = x⁻¹) := by
  let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have h3 : ∀ x : Multiplicative (ZMod 3), x = 1 ∨ x = a ∨ x = a⁻¹ := by decide
  have ha1 : ψ a ≠ 1 := fun h ↦
    absurd (ψ.injective (h.trans ψ.map_one.symm)) (by decide)
  rcases h3 (ψ a) with h | h | h
  · exact absurd h ha1
  · left; intro x
    rcases h3 x with rfl | rfl | rfl
    · simp
    · exact h
    · rw [map_inv, h]
  · right; intro x
    rcases h3 x with rfl | rfl | rfl
    · simp
    · exact h
    · rw [map_inv, h, inv_inv]

/-- Every multiplicative automorphism of `Multiplicative (ZMod 4)` is either `id` or `x ↦ x⁻¹`.
-/
theorem mulEquiv_zmod4_cases (ψ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 4)) :
    (∀ x, ψ x = x) ∨ (∀ x, ψ x = x⁻¹) := by
  let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have h4 : ∀ x : Multiplicative (ZMod 4),
      x = 1 ∨ x = a ∨ x = a * a ∨ x = a⁻¹ := by decide
  have ha1 : ψ a ≠ 1 := fun h ↦
    absurd (ψ.injective (h.trans ψ.map_one.symm)) (by decide)
  have ha2 : ψ a ≠ a * a := fun h ↦ by
    have hsq : ψ (a * a) = 1 := by rw [map_mul, h]; decide
    exact absurd (ψ.injective (hsq.trans ψ.map_one.symm)) (by decide)
  rcases h4 (ψ a) with h | h | h | h
  · exact absurd h ha1
  · left; intro x
    rcases h4 x with rfl | rfl | rfl | rfl
    · simp
    · exact h
    · rw [map_mul, h]
    · rw [map_inv, h]
  · exact absurd h ha2
  · right; intro x
    rcases h4 x with rfl | rfl | rfl | rfl
    · simp
    · exact h
    · rw [map_mul, h]; decide
    · rw [map_inv, h, inv_inv]

/-- Canonical map on `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` determined by the
images `(u, v)` of the two standard generators. -/
@[expose] def v4Map (u v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  | x =>
    if x = (1, 1) then (1, 1)
    else if x = (Multiplicative.ofAdd 1, 1) then u
    else if x = (1, Multiplicative.ofAdd 1) then v
    else u * v

/-- Every automorphism of `C₂ × C₂` coincides with `v4Map u v` for distinct non-identity
elements `u, v`. -/
theorem mulEquiv_v4_cases
    (ψ : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :
    ∃ u v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v ∧ ∀ x, ψ x = v4Map u v x := by
  let a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  refine ⟨ψ a, ψ b, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun x ↦ ?_⟩
  · exact absurd (ψ.injective (h.trans ψ.map_one.symm)) (by decide)
  · exact absurd (ψ.injective (h.trans ψ.map_one.symm)) (by decide)
  · exact absurd (ψ.injective h) (by decide)
  · have h4 : ∀ y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        y = 1 ∨ y = a ∨ y = b ∨ y = a * b := by decide
    rcases h4 x with rfl | rfl | rfl | rfl
    · rw [map_one, v4Map]; symm; change _ = (1, 1)
      rw [ite_eq_left_iff]; exact fun h ↦ absurd rfl h
    · simp [v4Map, a]
    · simp [v4Map, b]
    · rw [map_mul]; simp [v4Map, a, b]

end GroupAutomorphisms

section HomAndIsoHelpers

/-- Construct a weak `HyperfieldHom` between two `WithZeroGroupHyper` hyperfields from a group
homomorphism `f : G₁ →* G₂` satisfying `∀ g, (WithZero.map' f) '' op₁ g ⊆ op₂ (f g)`. -/
def WithZeroGroupHyper.mkHom {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    {e₁ : G₁} {e₂ : G₂} {op₁ : G₁ → Set (WithZero G₁)} {op₂ : G₂ → Set (WithZero G₂)}
    (f : G₁ →* G₂)
    (hf : ∀ g : G₁, (WithZero.map' f) '' op₁ g ⊆ op₂ (f g)) :
    HyperfieldHom (WithZeroGroupHyper G₁ e₁ op₁) (WithZeroGroupHyper G₂ e₂ op₂) where
  toFun x := ⟨WithZero.map' f x.val⟩
  map_zero' := by simp [WithZero.map'_zero]
  map_one' := by simp
  map_mul' x y := by ext; simp [map_mul]
  image_hadd_subset' x y := by
    rintro _ ⟨u, hu, rfl⟩
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.wzHadd_zero_left,
        Set.mem_singleton_iff] at hu
      rw [WithZeroGroupHyper.mem_hadd_iff]
      simp [hu, WithZero.map'_zero]
    | coe g₁ =>
      induction y using WithZero.recZeroCoe with
      | zero =>
        rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.wzHadd_zero_right,
          Set.mem_singleton_iff] at hu
        rw [WithZeroGroupHyper.mem_hadd_iff]
        simp [hu, WithZero.map'_zero]
      | coe g₂ =>
        rw [WithZeroGroupHyper.mem_hadd_iff, WithZeroGroupHyper.mem_wzHadd_coe] at hu
        rw [WithZeroGroupHyper.mem_hadd_iff]
        dsimp only
        rw [WithZero.map'_coe, WithZero.map'_coe, WithZeroGroupHyper.mem_wzHadd_coe]
        have hmem : WithZero.map' f ((g₁ : WithZero G₁)⁻¹ * u.val) ∈ op₂ (f (g₁⁻¹ * g₂)) :=
          hf (g₁⁻¹ * g₂) ⟨_, hu, rfl⟩
        rw [map_mul (WithZero.map' f), map_inv₀ (WithZero.map' f), WithZero.map'_coe,
          map_mul f, map_inv f] at hmem
        exact hmem

/-- Evaluation of `WithZeroGroupHyper.mkHom`. -/
@[simp, grind =] theorem WithZeroGroupHyper.mkHom_apply {G₁ G₂ : Type*}
    [CommGroup G₁] [CommGroup G₂] {e₁ : G₁} {e₂ : G₂}
    {op₁ : G₁ → Set (WithZero G₁)} {op₂ : G₂ → Set (WithZero G₂)}
    (f : G₁ →* G₂) (hf : ∀ g : G₁, (WithZero.map' f) '' op₁ g ⊆ op₂ (f g))
    (x : WithZeroGroupHyper G₁ e₁ op₁) :
    (WithZeroGroupHyper.mkHom (e₂ := e₂) f hf) x =
      (⟨WithZero.map' f x.val⟩ : WithZeroGroupHyper G₂ e₂ op₂) := by rfl

/-- Injectivity of `WithZeroGroupHyper.mkHom` when `f : G₁ →* G₂` is injective. -/
theorem WithZeroGroupHyper.mkHom_injective {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    {e₁ : G₁} {e₂ : G₂} {op₁ : G₁ → Set (WithZero G₁)} {op₂ : G₂ → Set (WithZero G₂)}
    (f : G₁ →* G₂) (hf : ∀ g : G₁, (WithZero.map' f) '' op₁ g ⊆ op₂ (f g))
    (hinj : Function.Injective f) :
    Function.Injective (WithZeroGroupHyper.mkHom (e₁ := e₁) (e₂ := e₂) f hf) := fun _ _ hxy ↦
  WithZeroGroupHyper.ext (WithZero.map'_injective hinj (congrArg WithZeroGroupHyper.val hxy))

/-- Decidable `Bool`-valued check that a finite group homomorphism `f : G₁ →* G₂` maps
`tableOnePlus t₁` into `tableOnePlus t₂`. -/
@[expose] def tableHomSubsetBool {G₁ G₂ : Type*} [MulOneClass G₁] [MulOneClass G₂]
    (xs₁ : List G₁) (f : G₁ →* G₂)
    (t₁ : G₁ → WithZero G₁ → Bool) (t₂ : G₂ → WithZero G₂ → Bool) : Bool :=
  let wzs₁ : List (WithZero G₁) := (0 : WithZero G₁) :: xs₁.map WithZero.coe
  xs₁.all fun g ↦ wzs₁.all fun z ↦
    !(t₁ g z) || t₂ (f g) (WithZero.recZeroCoe 0 (fun w ↦ (f w : WithZero G₂)) z)

/-- Soundness of `tableHomSubsetBool`: implies the `Set` inclusion needed by
`WithZeroGroupHyper.mkHom`. -/
theorem tableHomSubset_of_bool {G₁ G₂ : Type*} [MulOneClass G₁] [MulOneClass G₂]
    (xs₁ : List G₁) (hxs₁ : ∀ g : G₁, g ∈ xs₁) (f : G₁ →* G₂)
    (t₁ : G₁ → WithZero G₁ → Bool) (t₂ : G₂ → WithZero G₂ → Bool)
    (hb : tableHomSubsetBool xs₁ f t₁ t₂ = true) :
    ∀ g : G₁, (WithZero.map' f) '' tableOnePlus t₁ g ⊆ tableOnePlus t₂ (f g) := by
  dsimp only [tableHomSubsetBool] at hb
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
  rintro g _ ⟨z, hz, rfl⟩
  have hz' := hb g (hxs₁ g) z (mem_wzs xs₁ hxs₁ z)
  rcases hz' with hf | ht
  · rw [mem_tableOnePlus] at hz
    exact absurd (hf.symm.trans hz) Bool.false_ne_true
  · induction z using WithZero.recZeroCoe with
    | zero => simpa [WithZero.map'_zero] using ht
    | coe w => simpa [WithZero.map'_coe] using ht

/-- Decidable `Bool`-valued isomorphism check over a candidate list `maps : List (G → G)` covering
all automorphisms of `G`. -/
@[expose] def autTableIsoBool {G : Type*} [DecidableEq G] (xs : List G) (maps : List (G → G))
    (e₁ e₂ : G) (t₁ t₂ : G → WithZero G → Bool) : Bool :=
  let wzs : List (WithZero G) := (0 : WithZero G) :: xs.map WithZero.coe
  maps.any fun σ ↦
    (σ e₁ == e₂) &&
    xs.all fun x ↦ wzs.all fun z ↦
      t₁ x z == t₂ (σ x) (WithZero.recZeroCoe 0 (fun w ↦ (σ w : WithZero G)) z)

/-- If `autTableIsoBool xs maps e₁ e₂ t₁ t₂ = false` and `maps` covers every `ψ : G ≃* G`, then
there is no `KrasnerEquiv` between the corresponding `WithZeroGroupHyper` hyperfields. -/
theorem isEmpty_krasnerEquiv_of_autTableIsoBool_false
    {G : Type*} [CommGroup G] [DecidableEq G]
    (xs : List G)
    (maps : List (G → G)) (hmaps : ∀ ψ : G ≃* G, ∃ σ ∈ maps, ∀ g, ψ g = σ g)
    {e₁ e₂ : G} (he₁ : e₁ * e₁ = 1) (he₂ : e₂ * e₂ = 1)
    {t₁ t₂ : G → WithZero G → Bool}
    (hv₁ : ValidOnePlus e₁ (tableOnePlus t₁)) (hv₂ : ValidOnePlus e₂ (tableOnePlus t₂))
    (hfalse : autTableIsoBool xs maps e₁ e₂ t₁ t₂ = false) :
    IsEmpty (KrasnerEquiv (WithZeroGroupHyper G e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper G e₂ (tableOnePlus t₂))) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨ψ, hψe, hψop⟩ := (krasnerEquiv_withZeroGroupHyper_iff he₁ he₂ hv₁ hv₂).mp ⟨f⟩
  obtain ⟨σ, hσ_mem, hσ_eq⟩ := hmaps ψ
  have htrue : autTableIsoBool xs maps e₁ e₂ t₁ t₂ = true := by
    dsimp only [autTableIsoBool]
    rw [List.any_eq_true]
    refine ⟨σ, hσ_mem, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr ?_, ?_⟩⟩
    · rw [← hσ_eq e₁, hψe]
    · rw [List.all_eq_true]; intro x _
      rw [List.all_eq_true]; intro z _
      rw [beq_iff_eq]
      have hset := Set.ext_iff.mp (hψop x)
      induction z using WithZero.recZeroCoe with
      | zero =>
        have h0 := hset 0
        simp only [Set.mem_image, mem_tableOnePlus] at h0
        have h0' : t₁ x 0 = true ↔ t₂ (σ x) 0 = true := by
          rw [← hσ_eq x]
          constructor
          · intro hx
            exact h0.mp ⟨0, hx, WithZero.map'_zero _⟩
          · intro hx
            rcases h0.mpr hx with ⟨u, hu, hu0⟩
            have hu_eq : u = 0 := by
              induction u using WithZero.recZeroCoe with
              | zero => rfl
              | coe g => simp [WithZero.map'_coe] at hu0
            rwa [← hu_eq]
        exact Bool.eq_iff_iff.mpr h0'
      | coe w =>
        have hw := hset (ψ w : WithZero G)
        simp only [Set.mem_image, mem_tableOnePlus] at hw
        have hw' : t₁ x (w : WithZero G) = true ↔ t₂ (σ x) (σ w : WithZero G) = true := by
          rw [← hσ_eq x, ← hσ_eq w]
          constructor
          · intro hx; exact hw.mp ⟨w, hx, rfl⟩
          · intro hx
            rcases hw.mpr hx with ⟨u, hu, huw⟩
            induction u using WithZero.recZeroCoe with
            | zero => simp [WithZero.map'_zero] at huw
            | coe g =>
              have hge : g = w := ψ.injective (WithZero.coe_injective huw)
              rwa [← hge]
        exact Bool.eq_iff_iff.mpr hw'
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- Exhaustive generator list of `G → G` covering all `Aut(Multiplicative (ZMod 3))`. -/
@[expose] def zmod3AutMaps : List (Multiplicative (ZMod 3) → Multiplicative (ZMod 3)) :=
  [id, (·⁻¹)]

/-- `zmod3AutMaps` covers every `ψ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3)`. -/
theorem mem_zmod3AutMaps (ψ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3)) :
    ∃ σ ∈ zmod3AutMaps, ∀ g, ψ g = σ g := by
  rcases mulEquiv_zmod3_cases ψ with h | h
  · exact ⟨id, List.mem_cons_self, h⟩
  · exact ⟨(·⁻¹), List.mem_cons_of_mem _ List.mem_cons_self, h⟩

/-- Exhaustive generator list of `G → G` covering all `Aut(Multiplicative (ZMod 4))`. -/
@[expose] def zmod4AutMaps : List (Multiplicative (ZMod 4) → Multiplicative (ZMod 4)) :=
  [id, (·⁻¹)]

/-- `zmod4AutMaps` covers every `ψ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 4)`. -/
theorem mem_zmod4AutMaps (ψ : Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 4)) :
    ∃ σ ∈ zmod4AutMaps, ∀ g, ψ g = σ g := by
  rcases mulEquiv_zmod4_cases ψ with h | h
  · exact ⟨id, List.mem_cons_self, h⟩
  · exact ⟨(·⁻¹), List.mem_cons_of_mem _ List.mem_cons_self, h⟩

/-- Exhaustive list of all `6` automorphisms of `C₂ × C₂`. -/
@[expose] def v4AutMaps :
    List ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
  let a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  let c : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := a * b
  [v4Map a b, v4Map a c, v4Map b a, v4Map b c, v4Map c a, v4Map c b]

/-- `v4AutMaps` covers every automorphism of `C₂ × C₂`. -/
theorem mem_v4AutMaps
    (ψ : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :
    ∃ σ ∈ v4AutMaps, ∀ g, ψ g = σ g := by
  obtain ⟨u, v, hu1, hv1, huv, h⟩ := mulEquiv_v4_cases ψ
  let a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let b : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  let c : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := a * b
  have h4 : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      x = 1 ∨ x = a ∨ x = b ∨ x = c := by decide
  rcases h4 u with rfl | rfl | rfl | rfl
  · exact absurd rfl hu1
  · rcases h4 v with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    · exact absurd rfl huv
    · exact ⟨v4Map a b, by simp [v4AutMaps, a, b], h⟩
    · exact ⟨v4Map a c, by simp [v4AutMaps, a, b, c], h⟩
  · rcases h4 v with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    · exact ⟨v4Map b a, by simp [v4AutMaps, a, b], h⟩
    · exact absurd rfl huv
    · exact ⟨v4Map b c, by simp [v4AutMaps, a, b, c], h⟩
  · rcases h4 v with rfl | rfl | rfl | rfl
    · exact absurd rfl hv1
    · exact ⟨v4Map c a, by simp [v4AutMaps, a, b, c], h⟩
    · exact ⟨v4Map c b, by simp [v4AutMaps, a, b, c], h⟩
    · exact absurd rfl huv

end HomAndIsoHelpers

/-! ### Section 4: Hyperfield Isomorphism Equivalence Relation and Quotient Cardinality -/

section QuotientCounting

/-- Isomorphism equivalence relation on `KrasnerHyperfield α` structures over a fixed carrier
`α`. -/
def krasnerEquivRel (α : Type*) (s₁ s₂ : KrasnerHyperfield α) : Prop :=
  Nonempty (@KrasnerEquiv α α s₁.toHyperAdd s₁.toZero s₁.toMul
    s₂.toHyperAdd s₂.toZero s₂.toMul)

/-- Definitional unfolding of `krasnerEquivRel`. -/
lemma krasnerEquivRel_def (α : Type*) (s₁ s₂ : KrasnerHyperfield α) :
    krasnerEquivRel α s₁ s₂ =
      Nonempty (@KrasnerEquiv α α s₁.toHyperAdd s₁.toZero s₁.toMul
        s₂.toHyperAdd s₂.toZero s₂.toMul) := by rfl

/-- `Setoid` on `KrasnerHyperfield α` induced by `KrasnerEquiv`. -/
def krasnerEquivSetoid (α : Type*) : Setoid (KrasnerHyperfield α) where
  r := krasnerEquivRel α
  iseqv :=
    ⟨fun s ↦ ⟨@KrasnerEquiv.refl α s.toHyperAdd s.toZero s.toMul⟩,
     fun {s₁ s₂} ⟨e⟩ ↦ ⟨@KrasnerEquiv.symm α α s₁.toHyperAdd s₁.toZero s₁.toMul
       s₂.toHyperAdd s₂.toZero s₂.toMul e⟩,
     fun {s₁ s₂ s₃} ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨@KrasnerEquiv.trans α α α s₁.toHyperAdd s₁.toZero s₁.toMul
       s₂.toHyperAdd s₂.toZero s₂.toMul s₃.toHyperAdd s₃.toZero s₃.toMul e₁ e₂⟩⟩

/-- Exact cardinality formula for isomorphism classes in a subclass `{s : KrasnerHyperfield α //
P s}` classified by `n` pairwise non-isomorphic concrete hyperfields `K : Fin n → Type` of
order `m`. -/
theorem quotient_subtype_card_eq_of_classification {α : Type*} [Fintype α]
    (P : KrasnerHyperfield α → Prop)
    {n m : ℕ} (hm : Fintype.card α = m)
    (K : Fin n → Type) [∀ i, Fintype (K i)] [∀ i, KrasnerHyperfield (K i)]
    (hcard : ∀ i, Fintype.card (K i) = m)
    (hP_rep : ∀ (i : Fin n) (e : K i ≃ α), P e.krasnerHyperfield)
    (hdistinct : ∀ i j : Fin n, i ≠ j → IsEmpty (KrasnerEquiv (K i) (K j)))
    (hexhaust : ∀ s : KrasnerHyperfield α, P s → ∃ i : Fin n,
      Nonempty (@KrasnerEquiv α (K i) s.toHyperAdd s.toZero s.toMul
        inferInstance inferInstance inferInstance)) :
    Nat.card (Quotient (Setoid.comap Subtype.val (krasnerEquivSetoid α) :
      Setoid {s : KrasnerHyperfield α // P s})) = n := by
  let S := Setoid.comap (Subtype.val : {s : KrasnerHyperfield α // P s} → KrasnerHyperfield α)
    (krasnerEquivSetoid α)
  let eRep : ∀ i : Fin n, K i ≃ α := fun i ↦ Fintype.equivOfCardEq ((hcard i).trans hm.symm)
  let rep : Fin n → {s : KrasnerHyperfield α // P s} :=
    fun i ↦ ⟨(eRep i).krasnerHyperfield, hP_rep i (eRep i)⟩
  let f : Fin n → Quotient S := fun i ↦ Quotient.mk S (rep i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hrel : krasnerEquivRel α (rep i).1 (rep j).1 := Quotient.exact hij
    rcases hrel with ⟨g⟩
    have gi : @KrasnerEquiv (K i) α _ _ _
        (eRep i).krasnerHyperfield.toHyperAdd (eRep i).krasnerHyperfield.toZero
        (eRep i).krasnerHyperfield.toMul := (eRep i).krasnerEquiv
    have gj : @KrasnerEquiv (K j) α _ _ _
        (eRep j).krasnerHyperfield.toHyperAdd (eRep j).krasnerHyperfield.toZero
        (eRep j).krasnerHyperfield.toMul := (eRep j).krasnerEquiv
    let gjSym := @KrasnerEquiv.symm (K j) α _ _ _
      (eRep j).krasnerHyperfield.toHyperAdd (eRep j).krasnerHyperfield.toZero
      (eRep j).krasnerHyperfield.toMul gj
    let giTrans := @KrasnerEquiv.trans (K i) α α _ _ _
      (eRep i).krasnerHyperfield.toHyperAdd (eRep i).krasnerHyperfield.toZero
      (eRep i).krasnerHyperfield.toMul
      (eRep j).krasnerHyperfield.toHyperAdd (eRep j).krasnerHyperfield.toZero
      (eRep j).krasnerHyperfield.toMul gi g
    exact (hdistinct i j hne).false (@KrasnerEquiv.trans (K i) α (K j) _ _ _
      (eRep j).krasnerHyperfield.toHyperAdd (eRep j).krasnerHyperfield.toZero
      (eRep j).krasnerHyperfield.toMul _ _ _ giTrans gjSym)
  have hsurj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q fun ⟨s, hs⟩ ↦ ?_
    obtain ⟨i, ⟨g⟩⟩ := hexhaust s hs
    refine ⟨i, Quotient.sound ?_⟩
    have gi : @KrasnerEquiv (K i) α _ _ _
        (eRep i).krasnerHyperfield.toHyperAdd (eRep i).krasnerHyperfield.toZero
        (eRep i).krasnerHyperfield.toMul := (eRep i).krasnerEquiv
    exact ⟨@KrasnerEquiv.trans α (K i) α
      (eRep i).krasnerHyperfield.toHyperAdd (eRep i).krasnerHyperfield.toZero
      (eRep i).krasnerHyperfield.toMul _ _ _ s.toHyperAdd s.toZero s.toMul
      (@KrasnerEquiv.symm (K i) α _ _ _
        (eRep i).krasnerHyperfield.toHyperAdd (eRep i).krasnerHyperfield.toZero
        (eRep i).krasnerHyperfield.toMul gi)
      (@KrasnerEquiv.symm α (K i) s.toHyperAdd s.toZero s.toMul _ _ _ g)⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm).trans (Nat.card_fin n)

/-- Exact cardinality formula for all isomorphism classes of `KrasnerHyperfield` structures on
any finite type `α` of cardinality `m`, given `n` pairwise non-isomorphic concrete hyperfields
`K : Fin n → Type` of order `m`. -/
theorem quotient_card_eq_of_classification {α : Type*} [Fintype α]
    {n m : ℕ} (hm : Fintype.card α = m)
    (K : Fin n → Type) [∀ i, Fintype (K i)] [∀ i, KrasnerHyperfield (K i)]
    (hcard : ∀ i, Fintype.card (K i) = m)
    (hdistinct : ∀ i j : Fin n, i ≠ j → IsEmpty (KrasnerEquiv (K i) (K j)))
    (hexhaust : ∀ s : KrasnerHyperfield α, ∃ i : Fin n,
      Nonempty (@KrasnerEquiv α (K i) s.toHyperAdd s.toZero s.toMul
        inferInstance inferInstance inferInstance)) :
    Nat.card (Quotient (krasnerEquivSetoid α)) = n := by
  have hsub := quotient_subtype_card_eq_of_classification (α := α) (fun _ ↦ True)
    hm K hcard (fun _ _ ↦ trivial) hdistinct (fun s _ ↦ hexhaust s)
  let eqv : Quotient (Setoid.comap (Subtype.val : {s : KrasnerHyperfield α // True} →
      KrasnerHyperfield α) (krasnerEquivSetoid α)) ≃ Quotient (krasnerEquivSetoid α) :=
    { toFun := Quotient.lift (fun x ↦ Quotient.mk (krasnerEquivSetoid α) x.1)
        (fun _ _ h ↦ Quotient.sound h)
      invFun := Quotient.lift (fun s ↦ Quotient.mk _ ⟨s, trivial⟩)
        (fun _ _ h ↦ Quotient.sound h)
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  exact (Nat.card_congr eqv.symm).trans hsub

end QuotientCounting

end Papers.arxiv_2004_07241

end
