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

public import Papers.arxiv_2004_07241.OrderTwoThreeFour
public import Papers.arxiv_2004_07241.OrderFiveCyclic
public import Papers.arxiv_2004_07241.OrderFiveKlein

import Mathlib.Data.ZMod.Basic

/-!
# Classification of Order-5 Finite Hyperfields, Cross-Order Diagrams, and Summary

Completes the formalization of Ziqi Liu's *Finite Hyperfields of Order $n\leq 5$*
(`arXiv:2004.07241v1`) under standard Lean axioms:

1. **Liu's weak hyperfield existence (`exists_liu_weakHyperfield_card_eq`)**: constructs
   `WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1` (`W(C_{n-1}, 1)`) of every
   finite order `n > 1` (Section 1.3).
2. **Cross-order morphisms and commuting faces for Diagrams 4 and 6**: constructs the
   injective weak homomorphisms `(𝔽₂)^{↑3} → (𝔽₂)^{↑^2 5}`, `𝕂^{↑3} → 𝕂^{↑^2 5}`,
   `𝕂^{↑3} → 𝕂^{↑^2 5}_→` (Diagram 4), `(𝔽₂)^{↑3} → (𝔽₂)^{⇑5}`, and `𝕂^{↑3} → (𝕂)^{\Rsh 5}`
   (Diagram 6) and proves all commuting triangles and rectangles with `natExtF2`, `natExtK`, `i₃`.
3. **Klein four-group quotient counts (`f53_quotient_card`, `f54_quotient_card`)**: proves there
   are `6` isomorphism classes on `Option V4` with `1 ≠ -1` and `5` with `1 = -1`.
4. **Main Theorem (`krasnerEquiv_order_five`, `quotient_card_order_five`,
   `summary_order_le_five`)**: establishes the `27` pairwise non-isomorphic hyperfields of order
   `5` (`9 + 7 + 6 + 5 = 27`) and summarizes all isomorphism counts for orders `1 ≤ n ≤ 5`.
-/

public section

namespace Papers.arxiv_2004_07241

/-! ### Section 1: Existence of Liu's Weak Hyperfield `W(C_{n-1}, 1)` (Section 1.3) -/

/-- For every integer `n > 1`, there exists a finite Krasner hyperfield `K` of cardinality `n`
isomorphic (`KrasnerEquiv`) to a weak hyperfield `WeakHyperfieldWithInv G e` (`e * e = 1`),
witnessed by Liu's `W(C_{n-1}, 1)` (`WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1`). -/
theorem exists_liu_weakHyperfield_card_eq (n : ℕ) (hn : 1 < n) :
    ∃ (K : Type) (_ : Fintype K) (_ : KrasnerHyperfield K)
      (G : Type) (_ : CommGroup G) (e : G),
      e * e = 1 ∧ Fintype.card K = n ∧ Nonempty (KrasnerEquiv K (WeakHyperfieldWithInv G e)) := by
  have hne : NeZero (n - 1) := ⟨by omega⟩
  let inst : KrasnerHyperfield (WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1) :=
    { hadd_nonempty := WeakHyperfieldWithInv.hadd_nonempty
      hadd_assoc := WeakHyperfieldWithInv.hadd_assoc_of_mul_self (one_mul 1)
      zero_hadd := WeakHyperfieldWithInv.zero_hadd
      hadd_zero := WeakHyperfieldWithInv.hadd_zero
      mem_hadd_rev := WeakHyperfieldWithInv.mem_hadd_rev_of_mul_self (one_mul 1)
      hadd_comm := WeakHyperfieldWithInv.hadd_comm_of_mul_self (one_mul 1)
      mul_hadd := WeakHyperfieldWithInv.mul_hadd
      hadd_mul := WeakHyperfieldWithInv.hadd_mul }
  refine ⟨WeakHyperfieldWithInv (Multiplicative (ZMod (n - 1))) 1, inferInstance, inst,
    Multiplicative (ZMod (n - 1)), inferInstance, 1,
    one_mul 1, ?_, ⟨KrasnerEquiv.refl _⟩⟩
  rw [WeakHyperfieldWithInv.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  omega

/-! ### Section 2: Cross-Order Arrows and Commuting Faces in Diagrams 4 and 6 -/

section CrossOrderDiagrams

private lemma disc2_cases' (x : DiscreteHyper (ZMod 2)) : x = 0 ∨ x = 1 := by
  rcases x with ⟨x⟩; fin_cases x <;> [exact .inl rfl; exact .inr rfl]

private lemma eq_of_hom_from_f2 {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L]
    (f g : HyperfieldHom (DiscreteHyper (ZMod 2)) L) : f = g := by
  ext x; rcases disc2_cases' x with rfl | rfl <;> simp

private lemma eq_of_hom_from_k2 {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L]
    (f g : HyperfieldHom KrasnerTwo L) : f = g := by
  ext x; cases x
  · exact f.map_zero.trans g.map_zero.symm
  · exact f.map_one.trans g.map_one.symm

private lemma i₃_val (x : HyperF2Up3) : (i₃ x).val = x.val := by
  have hc2 : ∀ g : C2, g = 1 ∨ g = c2_a := by decide
  have hwz : ∀ v : WithZero C2, v = 0 ∨ v = 1 ∨ v = c2_a :=
    WithZero.recZeroCoe (.inl rfl) (fun g ↦ .inr (by rcases hc2 g with rfl | rfl <;> simp))
  rcases hwz x.val with h | h | h
  · have hx0 : x = 0 := WithZeroGroupHyper.ext h
    subst hx0; rw [i₃.map_zero]; rfl
  · have hx1 : x = 1 := WithZeroGroupHyper.ext h
    subst hx1; rw [i₃.map_one]; rfl
  · have hne0 : i₃ x ≠ 0 := fun hz ↦ by
      have h0 : x = 0 := i₃_bijective.1 (hz.trans i₃.map_zero.symm)
      exact WithZero.coe_ne_zero (h.symm.trans (congrArg WithZeroGroupHyper.val h0))
    have hne1 : i₃ x ≠ 1 := fun hz ↦ by
      have h1 : x = 1 := i₃_bijective.1 (hz.trans i₃.map_one.symm)
      have hca1 : (c2_a : WithZero C2) = 1 := h.symm.trans (congrArg WithZeroGroupHyper.val h1)
      exact (by decide : (c2_a : WithZero C2) ≠ 1) hca1
    rcases hwz (i₃ x).val with h0 | h1 | ha
    · exact absurd (WithZeroGroupHyper.ext h0) hne0
    · exact absurd (WithZeroGroupHyper.ext h1) hne1
    · exact ha.trans h.symm

private def mkC2ToC4Hom {e₁ : C2} {e₂ : C4}
    {t₁ : C2 → WithZero C2 → Bool} {t₂ : C4 → WithZero C4 → Bool}
    (hb : tableHomSubsetBool c2_xs c2ToC4 t₁ t₂ = true) :
    HyperfieldHom (WithZeroGroupHyper C2 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper C4 e₂ (tableOnePlus t₂)) :=
  WithZeroGroupHyper.mkHom c2ToC4 (tableHomSubset_of_bool c2_xs mem_c2_xs c2ToC4 t₁ t₂ hb)

private lemma mkC2ToC4Hom_inj {e₁ : C2} {e₂ : C4}
    {t₁ : C2 → WithZero C2 → Bool} {t₂ : C4 → WithZero C4 → Bool}
    (hb : tableHomSubsetBool c2_xs c2ToC4 t₁ t₂ = true) :
    Function.Injective (mkC2ToC4Hom (e₁ := e₁) (e₂ := e₂) hb) :=
  WithZeroGroupHyper.mkHom_injective c2ToC4 _ c2ToC4_injective

/-- Group embedding `C₂ →* V4` sending `c2_a ↦ v4_a`. -/
@[expose] def c2ToV4A : C2 →* V4 where
  toFun x := if x = 1 then 1 else v4_a
  map_one' := rfl
  map_mul' x y := by revert x y; decide

/-- `c2ToV4A` is injective. -/
theorem c2ToV4A_injective : Function.Injective c2ToV4A := fun x y h ↦ by revert x y h; decide

private def mkC2ToV4AHom {e₁ : C2} {e₂ : V4}
    {t₁ : C2 → WithZero C2 → Bool} {t₂ : V4 → WithZero V4 → Bool}
    (hb : tableHomSubsetBool c2_xs c2ToV4A t₁ t₂ = true) :
    HyperfieldHom (WithZeroGroupHyper C2 e₁ (tableOnePlus t₁))
      (WithZeroGroupHyper V4 e₂ (tableOnePlus t₂)) :=
  WithZeroGroupHyper.mkHom c2ToV4A (tableHomSubset_of_bool c2_xs mem_c2_xs c2ToV4A t₁ t₂ hb)

private lemma mkC2ToV4AHom_inj {e₁ : C2} {e₂ : V4}
    {t₁ : C2 → WithZero C2 → Bool} {t₂ : V4 → WithZero V4 → Bool}
    (hb : tableHomSubsetBool c2_xs c2ToV4A t₁ t₂ = true) :
    Function.Injective (mkC2ToV4AHom (e₁ := e₁) (e₂ := e₂) hb) :=
  WithZeroGroupHyper.mkHom_injective c2ToV4A _ c2ToV4A_injective

/-- Diagram 4 cross-order morphism `(𝔽₂)^{↑3} → (𝔽₂)^{↑^2 5}` (`c2_a ↦ c4_a2`). -/
def hom_F2Up3_F2Up25 : HyperfieldHom HyperF2Up3 HyperF2Up25 := mkC2ToC4Hom (by decide)

/-- Evaluation of `hom_F2Up3_F2Up25`. -/
@[simp] theorem hom_F2Up3_F2Up25_apply (x : HyperF2Up3) :
    hom_F2Up3_F2Up25 x = ⟨WithZero.map' c2ToC4 x.val⟩ :=
  WithZeroGroupHyper.mkHom_apply _ _ x

/-- `hom_F2Up3_F2Up25` is injective. -/
theorem hom_F2Up3_F2Up25_injective : Function.Injective hom_F2Up3_F2Up25 :=
  mkC2ToC4Hom_inj _

/-- `(𝔽₂)^{↑^2 5}` is a weak hyperfield extension of `(𝔽₂)^{↑3}`. -/
theorem isWeakExtension_hyperF2Up3_hyperF2Up25 : IsWeakExtension HyperF2Up3 HyperF2Up25 :=
  isWeakExtension_iff.mpr ⟨hom_F2Up3_F2Up25, hom_F2Up3_F2Up25_injective⟩

/-- Cross-order morphism `𝕂^{↑3} → 𝕂^{↑^2 5}` (`c2_a ↦ c4_a2`). -/
def hom_KUp3_KUp25 : HyperfieldHom HyperKUp3 HyperKUp25 := mkC2ToC4Hom (by decide)

/-- Evaluation of `hom_KUp3_KUp25`. -/
@[simp] theorem hom_KUp3_KUp25_apply (x : HyperKUp3) :
    hom_KUp3_KUp25 x = ⟨WithZero.map' c2ToC4 x.val⟩ :=
  WithZeroGroupHyper.mkHom_apply _ _ x

/-- `hom_KUp3_KUp25` is injective. -/
theorem hom_KUp3_KUp25_injective : Function.Injective hom_KUp3_KUp25 :=
  mkC2ToC4Hom_inj _

/-- `𝕂^{↑^2 5}` is a weak hyperfield extension of `𝕂^{↑3}`. -/
theorem isWeakExtension_hyperKUp3_hyperKUp25 : IsWeakExtension HyperKUp3 HyperKUp25 :=
  isWeakExtension_iff.mpr ⟨hom_KUp3_KUp25, hom_KUp3_KUp25_injective⟩

/-- Diagram 4 cross-order morphism `𝕂^{↑3} → 𝕂^{↑^2 5}_→` (`c2_a ↦ c4_a2`). -/
def hom_KUp3_KUp25Arrow : HyperfieldHom HyperKUp3 HyperKUp25Arrow := mkC2ToC4Hom (by decide)

/-- Evaluation of `hom_KUp3_KUp25Arrow`. -/
@[simp] theorem hom_KUp3_KUp25Arrow_apply (x : HyperKUp3) :
    hom_KUp3_KUp25Arrow x = ⟨WithZero.map' c2ToC4 x.val⟩ :=
  WithZeroGroupHyper.mkHom_apply _ _ x

/-- `hom_KUp3_KUp25Arrow` is injective. -/
theorem hom_KUp3_KUp25Arrow_injective : Function.Injective hom_KUp3_KUp25Arrow :=
  mkC2ToC4Hom_inj _

/-- `𝕂^{↑^2 5}_→` is a weak hyperfield extension of `𝕂^{↑3}`. -/
theorem isWeakExtension_hyperKUp3_hyperKUp25Arrow : IsWeakExtension HyperKUp3 HyperKUp25Arrow :=
  isWeakExtension_iff.mpr ⟨hom_KUp3_KUp25Arrow, hom_KUp3_KUp25Arrow_injective⟩

/-- Commutativity of all cross-order faces in Diagram 4 involving `(𝔽₂)^{↑3}` and `𝕂^{↑3}`. -/
theorem diagram4_up3_commutes :
    hom_F2Up3_F2Up25.comp natExtF2 = hom_F2_F2Up25 ∧
    hom_KUp3_KUp25.comp natExtK = hom_KUp5_KUp25.comp hom_K_KUp5 ∧
    hom_KUp3_KUp25Arrow.comp natExtK = hom_KUp5_KUp25Arrow.comp hom_K_KUp5 ∧
    hom_KUp25_KUp25Arrow.comp hom_KUp3_KUp25 = hom_KUp3_KUp25Arrow ∧
    hom_KUp3_KUp25.comp i₃ = hom_F2Up25_KUp25.comp hom_F2Up3_F2Up25 ∧
    hom_KUp3_KUp25Arrow.comp i₃ =
      hom_F2Up25Arrow_KUp25Arrow.comp (hom_F2Up25_F2Up25Arrow.comp hom_F2Up3_F2Up25) := by
  refine ⟨eq_of_hom_from_f2 _ _, eq_of_hom_from_k2 _ _, eq_of_hom_from_k2 _ _, ?_, ?_, ?_⟩ <;>
    ext x <;> simp [i₃_val]

/-- Diagram 6 cross-order morphism `(𝔽₂)^{↑3} → (𝔽₂)^{⇑5}` (`c2_a ↦ v4_a`). -/
def hom_F2Up3_F2UpV5 : HyperfieldHom HyperF2Up3 HyperF2UpV5 := mkC2ToV4AHom (by decide)

/-- Evaluation of `hom_F2Up3_F2UpV5`. -/
@[simp] theorem hom_F2Up3_F2UpV5_apply (x : HyperF2Up3) :
    hom_F2Up3_F2UpV5 x = ⟨WithZero.map' c2ToV4A x.val⟩ :=
  WithZeroGroupHyper.mkHom_apply _ _ x

/-- `hom_F2Up3_F2UpV5` is injective. -/
theorem hom_F2Up3_F2UpV5_injective : Function.Injective hom_F2Up3_F2UpV5 :=
  mkC2ToV4AHom_inj _

/-- `(𝔽₂)^{⇑5}` is a weak hyperfield extension of `(𝔽₂)^{↑3}`. -/
theorem isWeakExtension_hyperF2Up3_hyperF2UpV5 : IsWeakExtension HyperF2Up3 HyperF2UpV5 :=
  isWeakExtension_iff.mpr ⟨hom_F2Up3_F2UpV5, hom_F2Up3_F2UpV5_injective⟩

/-- Diagram 6 cross-order morphism `𝕂^{↑3} → (𝕂)^{\Rsh 5}` (`c2_a ↦ v4_a`). -/
def hom_KUp3_KRsh5 : HyperfieldHom HyperKUp3 HyperKRsh5 := mkC2ToV4AHom (by decide)

/-- Evaluation of `hom_KUp3_KRsh5`. -/
@[simp] theorem hom_KUp3_KRsh5_apply (x : HyperKUp3) :
    hom_KUp3_KRsh5 x = ⟨WithZero.map' c2ToV4A x.val⟩ :=
  WithZeroGroupHyper.mkHom_apply _ _ x

/-- `hom_KUp3_KRsh5` is injective. -/
theorem hom_KUp3_KRsh5_injective : Function.Injective hom_KUp3_KRsh5 :=
  mkC2ToV4AHom_inj _

/-- `(𝕂)^{\Rsh 5}` is a weak hyperfield extension of `𝕂^{↑3}`. -/
theorem isWeakExtension_hyperKUp3_hyperKRsh5 : IsWeakExtension HyperKUp3 HyperKRsh5 :=
  isWeakExtension_iff.mpr ⟨hom_KUp3_KRsh5, hom_KUp3_KRsh5_injective⟩

/-- Commutativity of all cross-order faces in Diagram 6 involving `(𝔽₂)^{↑3}` and `𝕂^{↑3}`. -/
theorem diagram6_up3_commutes :
    hom_F2Up3_F2UpV5.comp natExtF2 = diag6_f2_f2UpV5 ∧
    diag6_kUpV5_kUpV5Arrow.comp diag6_krasnerTwo_kUpV5 =
      diag6_kRsh5_kUpV5Arrow.comp (hom_KUp3_KRsh5.comp natExtK) ∧
    diag6_f2UpV5Arrow_kUpV5Arrow.comp (diag6_f2UpV5_f2UpV5Arrow.comp hom_F2Up3_F2UpV5) =
      diag6_kRsh5_kUpV5Arrow.comp (hom_KUp3_KRsh5.comp i₃) := by
  refine ⟨eq_of_hom_from_f2 _ _, eq_of_hom_from_k2 _ _, ?_⟩
  ext x
  simp [i₃_val]

end CrossOrderDiagrams

/-! ### Section 3: Quotient Cardinalities for `V4` Blocks (`6` and `5`) -/

section V4Quotients

private def wzUnits {G : Type*} [CommGroup G] (e : G) (op : G → Set (WithZero G)) :
    (WithZeroGroupHyper G e op)ˣ ≃* G where
  toFun u := WithZero.unzero fun h ↦ u.ne_zero (WithZeroGroupHyper.ext h)
  invFun g := Units.mk0 ⟨g⟩ fun h ↦ WithZero.coe_ne_zero (congrArg WithZeroGroupHyper.val h)
  left_inv _ := Units.ext (WithZeroGroupHyper.ext (WithZero.coe_unzero _))
  right_inv _ := WithZero.coe_injective (WithZero.coe_unzero _)
  map_mul' _ _ := WithZero.coe_injective (by simp [WithZero.coe_mul, WithZero.coe_unzero])

private lemma v4_ab_neg_ne (op : V4 → Set (WithZero V4)) :
    (1 : WithZeroGroupHyper V4 v4_ab op) ≠ -1 := fun h ↦
  (by decide : (1 : WithZero V4) ≠ v4_ab) (by simpa using congrArg WithZeroGroupHyper.val h)

private lemma v4_one_neg_eq (op : V4 → Set (WithZero V4)) :
    (1 : WithZeroGroupHyper V4 1 op) = -1 := by
  ext; simp

/-- Exact cardinality `6` of isomorphism classes of Krasner hyperfields on `Option V4` with
`1 ≠ -1`. -/
theorem f53_quotient_card : Nat.card (Quotient (Setoid.comap Subtype.val
    (krasnerEquivSetoid (Option V4)) : Setoid {s : KrasnerHyperfield (Option V4) //
      let _ := s; Nonempty ((Option V4)ˣ ≃* V4) ∧ (1 : Option V4) ≠ -1})) = 6 := by
  refine quotient_subtype_card_eq_of_classification _ (m := 5) (by decide) f53Hyperfields
    (fun i ↦ by revert i; decide) (fun i e ↦ let _ := e.krasnerHyperfield;
      ⟨⟨(krasnerEquiv_to_unitsMulEquiv e.krasnerEquiv).symm.trans (wzUnits _ _)⟩,
       fun h1 ↦ v4_ab_neg_ne _ ((krasnerEquiv_one_eq_neg_one_iff e.krasnerEquiv).mpr h1)⟩)
    f53_pairwise_noniso
    (fun s ⟨⟨φ⟩, hne⟩ ↦ let _ := s; f53_classification_of_one_ne_neg_one (Option V4) φ hne)

/-- Exact cardinality `5` of isomorphism classes of Krasner hyperfields on `Option V4` with
`1 = -1`. -/
theorem f54_quotient_card : Nat.card (Quotient (Setoid.comap Subtype.val
    (krasnerEquivSetoid (Option V4)) : Setoid {s : KrasnerHyperfield (Option V4) //
      let _ := s; Nonempty ((Option V4)ˣ ≃* V4) ∧ (1 : Option V4) = -1})) = 5 := by
  refine quotient_subtype_card_eq_of_classification _ (m := 5) (by decide) f54Hyperfields
    (fun i ↦ by revert i; decide) (fun i e ↦ let _ := e.krasnerHyperfield;
      ⟨⟨(krasnerEquiv_to_unitsMulEquiv e.krasnerEquiv).symm.trans (wzUnits _ _)⟩,
       (krasnerEquiv_one_eq_neg_one_iff e.krasnerEquiv).mp (v4_one_neg_eq _)⟩)
    f54_pairwise_noniso
    (fun s ⟨⟨φ⟩, heq⟩ ↦ let _ := s; f54_classification_of_one_eq_neg_one (Option V4) φ heq)

end V4Quotients

/-! ### Section 4: Order-5 Classification (`27` Classes) and Order `≤ 5` Summary -/

/-- Disjoint-sum index of the four order-5 hyperfield blocks (`9 + 7 + 6 + 5 = 27`). -/
abbrev Order5BlockIdx : Type := (Fin 9 ⊕ Fin 7) ⊕ (Fin 6 ⊕ Fin 5)

/-- Canonical map from `Fin 27` to the four-block index `Order5BlockIdx`. -/
@[expose] def order5IdxOfFin (i : Fin 27) : Order5BlockIdx :=
  if h1 : i.val < 9 then .inl (.inl ⟨i.val, h1⟩)
  else if h2 : i.val < 16 then .inl (.inr ⟨i.val - 9, by omega⟩)
  else if h3 : i.val < 22 then .inr (.inl ⟨i.val - 16, by omega⟩)
  else .inr (.inr ⟨i.val - 22, by omega⟩)

/-- Canonical inverse map from `Order5BlockIdx` to `Fin 27`. -/
@[expose] def finOfOrder5Idx : Order5BlockIdx → Fin 27
  | .inl (.inl i) => ⟨i.val, by omega⟩
  | .inl (.inr i) => ⟨9 + i.val, by omega⟩
  | .inr (.inl i) => ⟨16 + i.val, by omega⟩
  | .inr (.inr i) => ⟨22 + i.val, by omega⟩

private lemma finOfOrder5Idx_left_inv (i : Fin 27) : finOfOrder5Idx (order5IdxOfFin i) = i := by
  fin_cases i <;> decide

private lemma order5IdxOfFin_right_inv (b : Order5BlockIdx) :
    order5IdxOfFin (finOfOrder5Idx b) = b := by
  rcases b with (i | i) | (i | i) <;> fin_cases i <;> decide

/-- Concrete representative hyperfield type indexed by `Order5BlockIdx`. -/
abbrev order5BlockType : Order5BlockIdx → Type
  | .inl (.inl i) => f51Hyperfields i
  | .inl (.inr i) => f52Hyperfields i
  | .inr (.inl i) => f53Hyperfields i
  | .inr (.inr i) => f54Hyperfields i

/-- Canonical `Fintype` instance on `order5BlockType b`. -/
@[expose, instance_reducible]
def instFintypeOrder5Block : ∀ b : Order5BlockIdx, Fintype (order5BlockType b)
  | .inl (.inl i) => (inferInstance : Fintype (f51Hyperfields i))
  | .inl (.inr i) => (inferInstance : Fintype (f52Hyperfields i))
  | .inr (.inl i) => (inferInstance : Fintype (f53Hyperfields i))
  | .inr (.inr i) => (inferInstance : Fintype (f54Hyperfields i))

/-- Canonical `KrasnerHyperfield` instance on `order5BlockType b`. -/
@[expose, instance_reducible]
def instKrasnerHyperfieldOrder5Block :
    ∀ b : Order5BlockIdx, KrasnerHyperfield (order5BlockType b)
  | .inl (.inl i) => instKrasnerHyperfieldF51 i
  | .inl (.inr i) => instKrasnerHyperfieldF52 i
  | .inr (.inl i) => instKrasnerHyperfieldF53 i
  | .inr (.inr i) => instKrasnerHyperfieldF54 i

/-- Family of all `27` canonical isomorphism-class representatives of Krasner hyperfields of
order `5` (`9` with `C₄, a² = -1`, `7` with `C₄, 1 = -1`, `6` with `V₄, ab = -1`, and `5` with
`V₄, 1 = -1`). -/
abbrev order5Reps (i : Fin 27) : Type := order5BlockType (order5IdxOfFin i)

/-- Canonical `Fintype` instance on `order5Reps i`. -/
@[instance_reducible]
instance instFintypeOrder5Reps (i : Fin 27) : Fintype (order5Reps i) :=
  instFintypeOrder5Block (order5IdxOfFin i)

/-- Canonical `KrasnerHyperfield` instance on `order5Reps i`. -/
@[instance_reducible]
instance instKrasnerHyperfieldOrder5Reps (i : Fin 27) : KrasnerHyperfield (order5Reps i) :=
  instKrasnerHyperfieldOrder5Block (order5IdxOfFin i)

/-- Every representative `order5Reps i` has cardinality `5`. -/
theorem order5Reps_card (i : Fin 27) : Fintype.card (order5Reps i) = 5 := by
  change @Fintype.card (order5BlockType (order5IdxOfFin i))
    (instFintypeOrder5Block (order5IdxOfFin i)) = 5
  generalize order5IdxOfFin i = b
  rcases b with (j | j) | (j | j) <;>
    simp [Fintype.card_multiplicative, ZMod.card]

private lemma isEmpty_krasnerEquiv_c4_v4 {e₁ : C4} {op₁ : C4 → Set (WithZero C4)}
    (hv₁ : ValidOnePlus e₁ op₁) (he₁ : e₁ * e₁ = 1)
    {e₂ : V4} {op₂ : V4 → Set (WithZero V4)}
    (hv₂ : ValidOnePlus e₂ op₂) (he₂ : e₂ * e₂ = 1) :
    @IsEmpty (@KrasnerEquiv (WithZeroGroupHyper C4 e₁ op₁) (WithZeroGroupHyper V4 e₂ op₂)
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toHyperAdd
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toZero
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toMul
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toHyperAdd
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toZero
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toMul) := by
  let _ := WithZeroGroupHyper.krasnerHyperfield he₁ hv₁
  let _ := WithZeroGroupHyper.krasnerHyperfield he₂ hv₂
  exact ⟨fun e ↦ isEmpty_mulEquiv_zmod4_v4.false
    ((wzUnits e₁ op₁).symm.trans ((krasnerEquiv_to_unitsMulEquiv e).trans (wzUnits e₂ op₂)))⟩

private lemma isEmpty_krasnerEquiv_v4_c4 {e₁ : V4} {op₁ : V4 → Set (WithZero V4)}
    (hv₁ : ValidOnePlus e₁ op₁) (he₁ : e₁ * e₁ = 1)
    {e₂ : C4} {op₂ : C4 → Set (WithZero C4)}
    (hv₂ : ValidOnePlus e₂ op₂) (he₂ : e₂ * e₂ = 1) :
    @IsEmpty (@KrasnerEquiv (WithZeroGroupHyper V4 e₁ op₁) (WithZeroGroupHyper C4 e₂ op₂)
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toHyperAdd
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toZero
      (WithZeroGroupHyper.krasnerHyperfield he₁ hv₁).toMul
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toHyperAdd
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toZero
      (WithZeroGroupHyper.krasnerHyperfield he₂ hv₂).toMul) := by
  let _ := WithZeroGroupHyper.krasnerHyperfield he₁ hv₁
  let _ := WithZeroGroupHyper.krasnerHyperfield he₂ hv₂
  exact ⟨fun e ↦ (isEmpty_krasnerEquiv_c4_v4 hv₂ he₂ hv₁ he₁).false e.symm⟩

private lemma order5Block_pairwise_noniso (b₁ b₂ : Order5BlockIdx) (hb : b₁ ≠ b₂) :
    @IsEmpty (@KrasnerEquiv (order5BlockType b₁) (order5BlockType b₂)
      (instKrasnerHyperfieldOrder5Block b₁).toHyperAdd
      (instKrasnerHyperfieldOrder5Block b₁).toZero
      (instKrasnerHyperfieldOrder5Block b₁).toMul
      (instKrasnerHyperfieldOrder5Block b₂).toHyperAdd
      (instKrasnerHyperfieldOrder5Block b₂).toZero
      (instKrasnerHyperfieldOrder5Block b₂).toMul) := by
  rcases b₁ with (i | i) | (i | i) <;> rcases b₂ with (j | j) | (j | j)
  · exact f51_pairwise_not_iso i j fun h ↦ hb (by subst h; rfl)
  · exact f51_f52_not_iso i j
  · exact isEmpty_krasnerEquiv_c4_v4 (validOnePlus_f51Tables i) c4_a2_mul_self
      (f53Tables_valid j) (v4_mul_self v4_ab)
  · exact isEmpty_krasnerEquiv_c4_v4 (validOnePlus_f51Tables i) c4_a2_mul_self
      (f54Tables_valid j) (v4_mul_self 1)
  · exact ⟨fun e ↦ (f51_f52_not_iso j i).false e.symm⟩
  · exact f52_pairwise_not_iso i j fun h ↦ hb (by subst h; rfl)
  · exact isEmpty_krasnerEquiv_c4_v4 (validOnePlus_f52Tables i) (one_mul 1)
      (f53Tables_valid j) (v4_mul_self v4_ab)
  · exact isEmpty_krasnerEquiv_c4_v4 (validOnePlus_f52Tables i) (one_mul 1)
      (f54Tables_valid j) (v4_mul_self 1)
  · exact isEmpty_krasnerEquiv_v4_c4 (f53Tables_valid i) (v4_mul_self v4_ab)
      (validOnePlus_f51Tables j) c4_a2_mul_self
  · exact isEmpty_krasnerEquiv_v4_c4 (f53Tables_valid i) (v4_mul_self v4_ab)
      (validOnePlus_f52Tables j) (one_mul 1)
  · exact f53_pairwise_noniso i j fun h ↦ hb (by subst h; rfl)
  · exact f53_f54_noniso i j
  · exact isEmpty_krasnerEquiv_v4_c4 (f54Tables_valid i) (v4_mul_self 1)
      (validOnePlus_f51Tables j) c4_a2_mul_self
  · exact isEmpty_krasnerEquiv_v4_c4 (f54Tables_valid i) (v4_mul_self 1)
      (validOnePlus_f52Tables j) (one_mul 1)
  · exact ⟨fun e ↦ (f53_f54_noniso j i).false e.symm⟩
  · exact f54_pairwise_noniso i j fun h ↦ hb (by subst h; rfl)

/-- **Main Theorem (Distinctness)**: all `27` canonical order-5 hyperfield representatives are
pairwise non-isomorphic. -/
theorem order5_pairwise_noniso (i j : Fin 27) (hij : i ≠ j) :
    IsEmpty (KrasnerEquiv (order5Reps i) (order5Reps j)) :=
  order5Block_pairwise_noniso (order5IdxOfFin i) (order5IdxOfFin j) fun h ↦
    hij (by simpa [finOfOrder5Idx_left_inv] using congrArg finOfOrder5Idx h)

private def order5BlockEquivOfEq {b₁ b₂ : Order5BlockIdx} (h : b₁ = b₂) :
    @KrasnerEquiv (order5BlockType b₁) (order5BlockType b₂)
      (instKrasnerHyperfieldOrder5Block b₁).toHyperAdd
      (instKrasnerHyperfieldOrder5Block b₁).toZero
      (instKrasnerHyperfieldOrder5Block b₁).toMul
      (instKrasnerHyperfieldOrder5Block b₂).toHyperAdd
      (instKrasnerHyperfieldOrder5Block b₂).toZero
      (instKrasnerHyperfieldOrder5Block b₂).toMul := by
  let _ := instKrasnerHyperfieldOrder5Block b₁
  subst h
  exact KrasnerEquiv.refl _

private lemma exists_order5Reps_of_block {K : Type*} [KrasnerHyperfield K]
    (b : Order5BlockIdx)
    (e : @KrasnerEquiv K (order5BlockType b) inferInstance inferInstance inferInstance
      (instKrasnerHyperfieldOrder5Block b).toHyperAdd
      (instKrasnerHyperfieldOrder5Block b).toZero
      (instKrasnerHyperfieldOrder5Block b).toMul) :
    ∃ i : Fin 27, Nonempty (KrasnerEquiv K (order5Reps i)) := by
  let _ := instKrasnerHyperfieldOrder5Block b
  exact ⟨finOfOrder5Idx b, ⟨e.trans (order5BlockEquivOfEq (order5IdxOfFin_right_inv b).symm)⟩⟩

/-- **Main Theorem (Exhaustiveness)**: every finite Krasner hyperfield `K` of cardinality `5` is
isomorphic (`KrasnerEquiv`) to one of the `27` canonical representatives `order5Reps i`. -/
theorem krasnerEquiv_order_five (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 5) :
    ∃ i : Fin 27, Nonempty (KrasnerEquiv K (order5Reps i)) := by
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hucard : Fintype.card Kˣ = 4 := by have := card_units_add_one K; omega
  rcases commGroup_card_four_equiv hucard with h4 | h4
  · obtain ⟨φ⟩ := h4
    by_cases hneg : (1 : K) = -1
    · obtain ⟨j, ⟨e⟩⟩ := f52_classification K φ hneg
      exact exists_order5Reps_of_block (.inl (.inr j)) e
    · obtain ⟨i, ⟨e⟩⟩ := f51_classification K φ hneg
      exact exists_order5Reps_of_block (.inl (.inl i)) e
  · obtain ⟨φ⟩ := h4
    by_cases hneg : (1 : K) = -1
    · obtain ⟨j, ⟨e⟩⟩ := f54_classification_of_one_eq_neg_one K φ hneg
      exact exists_order5Reps_of_block (.inr (.inr j)) e
    · obtain ⟨i, ⟨e⟩⟩ := f53_classification_of_one_ne_neg_one K φ hneg
      exact exists_order5Reps_of_block (.inr (.inl i)) e

private def equivF51 {K : Type*} [KrasnerHyperfield K] {i : Fin 27} (j : Fin 9)
    (hb : order5IdxOfFin i = .inl (.inl j)) (e : KrasnerEquiv K (order5Reps i)) :
    KrasnerEquiv K (f51Hyperfields j) :=
  let _ := instKrasnerHyperfieldOrder5Block (order5IdxOfFin i)
  let _ := instKrasnerHyperfieldOrder5Block (.inl (.inl j))
  e.trans (order5BlockEquivOfEq hb)

private def equivF52 {K : Type*} [KrasnerHyperfield K] {i : Fin 27} (j : Fin 7)
    (hb : order5IdxOfFin i = .inl (.inr j)) (e : KrasnerEquiv K (order5Reps i)) :
    KrasnerEquiv K (f52Hyperfields j) :=
  let _ := instKrasnerHyperfieldOrder5Block (order5IdxOfFin i)
  let _ := instKrasnerHyperfieldOrder5Block (.inl (.inr j))
  e.trans (order5BlockEquivOfEq hb)

private def equivF53 {K : Type*} [KrasnerHyperfield K] {i : Fin 27} (j : Fin 6)
    (hb : order5IdxOfFin i = .inr (.inl j)) (e : KrasnerEquiv K (order5Reps i)) :
    KrasnerEquiv K (f53Hyperfields j) :=
  let _ := instKrasnerHyperfieldOrder5Block (order5IdxOfFin i)
  let _ := instKrasnerHyperfieldOrder5Block (.inr (.inl j))
  e.trans (order5BlockEquivOfEq hb)

private def equivF54 {K : Type*} [KrasnerHyperfield K] {i : Fin 27} (j : Fin 5)
    (hb : order5IdxOfFin i = .inr (.inr j)) (e : KrasnerEquiv K (order5Reps i)) :
    KrasnerEquiv K (f54Hyperfields j) :=
  let _ := instKrasnerHyperfieldOrder5Block (order5IdxOfFin i)
  let _ := instKrasnerHyperfieldOrder5Block (.inr (.inr j))
  e.trans (order5BlockEquivOfEq hb)

/-- Explicit `27`-way named-carrier form of `krasnerEquiv_order_five` listing the `9` `C₄` (`a² =
-1`), `7` `C₄` (`1 = -1`), `6` `V₄` (`ab = -1`), and `5` `V₄` (`1 = -1`) hyperfields. -/
theorem krasnerEquiv_order_five_cases (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 5) :
    Nonempty (KrasnerEquiv K (DiscreteHyper (ZMod 5))) ∨
      Nonempty (KrasnerEquiv K HyperY) ∨ Nonempty (KrasnerEquiv K HyperYArrow) ∨
      Nonempty (KrasnerEquiv K HyperSUp5) ∨ Nonempty (KrasnerEquiv K HyperWUp5) ∨
      Nonempty (KrasnerEquiv K HyperSUp5Arrow) ∨ Nonempty (KrasnerEquiv K HyperWUp5Arrow) ∨
      Nonempty (KrasnerEquiv K HyperSUp5Arrow2) ∨ Nonempty (KrasnerEquiv K HyperWUp5Arrow2) ∨
      Nonempty (KrasnerEquiv K HyperKUp5) ∨ Nonempty (KrasnerEquiv K HyperF2Up25) ∨
      Nonempty (KrasnerEquiv K HyperKUp25) ∨ Nonempty (KrasnerEquiv K HyperM) ∨
      Nonempty (KrasnerEquiv K HyperF2Up25Arrow) ∨ Nonempty (KrasnerEquiv K HyperMPlus) ∨
      Nonempty (KrasnerEquiv K HyperKUp25Arrow) ∨ Nonempty (KrasnerEquiv K HyperSUpV5) ∨
      Nonempty (KrasnerEquiv K HyperWUpV5) ∨ Nonempty (KrasnerEquiv K HyperSUpV5Arrow) ∨
      Nonempty (KrasnerEquiv K HyperSUpV5Arrow2) ∨ Nonempty (KrasnerEquiv K HyperX) ∨
      Nonempty (KrasnerEquiv K HyperWUpV5Arrow) ∨ Nonempty (KrasnerEquiv K HyperKUpV5) ∨
      Nonempty (KrasnerEquiv K HyperF2UpV5) ∨ Nonempty (KrasnerEquiv K HyperF2UpV5Arrow) ∨
      Nonempty (KrasnerEquiv K HyperKRsh5) ∨ Nonempty (KrasnerEquiv K HyperKUpV5Arrow) := by
  obtain ⟨i, ⟨e⟩⟩ := krasnerEquiv_order_five K hcard
  fin_cases i
  · exact .inl ⟨(equivF51 0 (by decide) e).trans discreteZMod5EquivHyperF5.symm⟩
  · exact .inr (.inl ⟨equivF51 1 (by decide) e⟩)
  · exact .inr (.inr (.inl ⟨equivF51 2 (by decide) e⟩))
  · exact .inr (.inr (.inr (.inl ⟨equivF51 3 (by decide) e⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨equivF51 4 (by decide) e⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨equivF51 5 (by decide) e⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨equivF51 6 (by decide) e⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨equivF51 7 (by decide) e⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨equivF51 8 (by decide) e⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF52 0 (by decide) e⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF52 1 (by decide) e⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF52 2 (by decide) e⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF52 3 (by decide) e⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF52 4 (by decide) e⟩)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨equivF52 5 (by decide) e⟩))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inl ⟨equivF52 6 (by decide) e⟩)))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inl ⟨equivF53 0 (by decide) e⟩))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl ⟨equivF53 1 (by decide) e⟩)))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inl ⟨equivF53 2 (by decide) e⟩))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨equivF53 3 (by decide) e⟩)))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨equivF53 4 (by decide) e⟩))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF53 5 (by decide) e⟩)))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF54 0 (by decide) e⟩))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF54 1 (by decide) e⟩)))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF54 2 (by decide) e⟩))))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨equivF54 3 (by decide) e⟩)))))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨equivF54 4 (by decide) e⟩)))))))))))))))))))))))))

/-- **Main Theorem (Counting)**: on any finite type `α` of cardinality `5`, there are exactly `27`
isomorphism classes of Krasner hyperfields. -/
theorem quotient_card_order_five (α : Type*) [Fintype α] (hcard : Fintype.card α = 5) :
    Nat.card (Quotient (krasnerEquivSetoid α)) = 27 :=
  @quotient_card_eq_of_classification α _ 27 5 hcard order5Reps
    instFintypeOrder5Reps instKrasnerHyperfieldOrder5Reps order5Reps_card order5_pairwise_noniso
    fun s ↦ @krasnerEquiv_order_five α _ s hcard

/-- **Summary Theorem (Orders `1 ≤ n ≤ 5`)**: non-existence of order-1 hyperfields and exact
isomorphism-class counts `2, 5, 7, 27` for orders `2, 3, 4, 5` across any type universe. -/
theorem summary_order_le_five :
    (∀ (α : Type*) [Fintype α], Fintype.card α = 1 → IsEmpty (KrasnerHyperfield α)) ∧
    (∀ (α : Type*) [Fintype α], Fintype.card α = 2 →
      Nat.card (Quotient (krasnerEquivSetoid α)) = 2) ∧
    (∀ (α : Type*) [Fintype α], Fintype.card α = 3 →
      Nat.card (Quotient (krasnerEquivSetoid α)) = 5) ∧
    (∀ (α : Type*) [Fintype α], Fintype.card α = 4 →
      Nat.card (Quotient (krasnerEquivSetoid α)) = 7) ∧
    (∀ (α : Type*) [Fintype α], Fintype.card α = 5 →
      Nat.card (Quotient (krasnerEquivSetoid α)) = 27) :=
  ⟨fun α _ h1 ↦ ⟨fun _ ↦ no_krasnerHyperfield_card_one α h1⟩,
   fun α _ h2 ↦ quotient_card_order_two α h2,
   fun α _ h3 ↦ quotient_card_order_three α h3,
   fun α _ h4 ↦ quotient_card_order_four α h4,
   fun α _ h5 ↦ quotient_card_order_five α h5⟩

end Papers.arxiv_2004_07241

end
