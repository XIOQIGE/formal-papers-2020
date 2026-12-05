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

public import Papers.arxiv_2004_07241.GroupIsomorphisms

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Classification of Finite Hyperfields of Orders 2, 3, and 4 (Sections 2.1–2.3)

Formalizes Sections 2.1–2.3 of Ziqi Liu's *Finite Hyperfields of Order $n\leq 5$*
(`arXiv:2004.07241v1`) under standard Lean axioms: `Proposition \ref{F2}` (`2` classes of
order `2`), `Proposition \ref{F3}` & Diagram 1 (`5` classes of order `3`, Case 2.1 contradiction,
and `𝔽₃ → 𝕎 ← 𝕊`, `𝔽₃ ↛ 𝕊`), and `Proposition \ref{F4}` & Diagram 2 (`7` classes of order `4`,
Cases 3.2≃4.2 & 5≃6, invalid Cases 2/3.1/4.1, 12 morphisms & faces, and `(𝔽₂)^{↑4} ↛ (𝔽₂)^{↑^2 4}`).
-/

public section

namespace Papers.arxiv_2004_07241
open scoped Papers.arxiv_2004_07241

section Helpers
private lemma validTableBool_of_validOnePlus {G : Type*} [CommGroup G] [DecidableEq G]
    (xs : List G) (hxs : ∀ g : G, g ∈ xs) {e : G} {t : G → WithZero G → Bool}
    (hv : ValidOnePlus e (tableOnePlus t)) : validTableBool xs e t = true :=
  (show onePlusToBool (tableOnePlus t) = t by ext g z; rw [Bool.eq_iff_iff, ← mem_tableOnePlus
    (t := onePlusToBool (tableOnePlus t)), tableOnePlus_onePlusToBool, mem_tableOnePlus]) ▸
    validTableBool_onePlusToBool xs hxs e (tableOnePlus t) hv
private lemma disc2_cases (x : DiscreteHyper (ZMod 2)) : x = 0 ∨ x = 1 := by
  rcases x with ⟨x⟩; fin_cases x <;> [exact .inl rfl; exact .inr rfl]
private lemma disc3_cases (x : DiscreteHyper (ZMod 3)) : x = 0 ∨ x = 1 ∨ x = ⟨(2 : ZMod 3)⟩ := by
  rcases x with ⟨x⟩; fin_cases x <;> [exact .inl rfl; exact .inr (.inl rfl); exact .inr (.inr rfl)]
private lemma k2_cases (x : KrasnerTwo) : x = 0 ∨ x = 1 := by
  cases x <;> [exact .inl rfl; exact .inr rfl]
private lemma mem_hadd_disc_iff {α : Type*} [Add α] {x y z : DiscreteHyper α} :
    z ∈ HyperAdd.hadd x y ↔ z.val = x.val + y.val := by
  rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff, DiscreteHyper.ext_iff]
private lemma image_eq_iff_mem_iff {α β : Type*} (f : α → β) (g : β → α) (hr : ∀ b, f (g b) = b)
    (A : Set α) (B : Set β) (h : ∀ a, a ∈ A ↔ f a ∈ B) : f '' A = B := Set.ext fun b ↦
  ⟨fun ⟨_, ha, e⟩ ↦ e ▸ (h _).mp ha, fun hb ↦ ⟨g b, (h _).mpr ((hr b).symm ▸ hb), hr b⟩⟩
private lemma hom_from_f2_eq {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L] (f g :
    HyperfieldHom (DiscreteHyper (ZMod 2)) L) : f = g := by
  ext x; rcases disc2_cases x with rfl | rfl <;> simp
private def equivOfOpEq {G : Type*} [CommGroup G] {e₁ e₂ : G} {op₁ op₂ : G → Set (WithZero G)}
    (hop : op₁ = op₂) : KrasnerEquiv (WithZeroGroupHyper G e₁ op₁)
      (WithZeroGroupHyper G e₂ op₂) :=
  WithZeroGroupHyper.equivOfMulEquiv (MulEquiv.refl G) fun _ ↦ by
    subst hop; rw [show ⇑(WithZero.map' (MulEquiv.refl G).toMonoidHom) = id from
      congrArg DFunLike.coe (WithZero.map'_id (β := G)), Set.image_id]; rfl
private def equivWithZeroOfTable {K G : Type*} [HyperAdd K] [Zero K] [Mul K] [CommGroup G]
    [DecidableEq G] {e : G} (t : G → WithZero G → Bool) (toV : K → WithZero G)
    (invV : WithZero G → K) (hl : ∀ x, invV (toV x) = x) (hr : ∀ y, toV (invV y) = y)
    (hz : toV 0 = 0) (hm : ∀ x y, toV (x * y) = toV x * toV y)
    (ha : ∀ x y z, z ∈ HyperAdd.hadd x y ↔ wzHaddBool t (toV x) (toV y) (toV z) = true) :
    KrasnerEquiv K (WithZeroGroupHyper G e (tableOnePlus t)) where
  toFun x := ⟨toV x⟩; invFun y := invV y.val; left_inv := hl
  right_inv y := WithZeroGroupHyper.ext (hr y.val); map_zero' := WithZeroGroupHyper.ext hz
  map_mul' x y := WithZeroGroupHyper.ext (hm x y); image_hadd' x y :=
    image_eq_iff_mem_iff _ (fun y ↦ invV y.val) (fun y ↦ WithZeroGroupHyper.ext (hr y.val))
      _ _ fun z ↦ (ha x y z).trans (wzHaddBool_eq_true_iff t _ _ _)
private def mkIdHom {G : Type*} [CommGroup G] (xs : List G) (hxs : ∀ g : G, g ∈ xs) {e₁ e₂ : G}
    {t₁ t₂ : G → WithZero G → Bool} (hb : tableHomSubsetBool xs (MonoidHom.id G) t₁ t₂ = true) :
    HyperfieldHom (WithZeroGroupHyper G e₁ (tableOnePlus t₁)) (WithZeroGroupHyper G e₂
      (tableOnePlus t₂)) :=
  WithZeroGroupHyper.mkHom (MonoidHom.id G) (tableHomSubset_of_bool xs hxs _ t₁ t₂ hb)
private lemma mkIdHom_inj {G : Type*} [CommGroup G] (xs : List G) (hxs : ∀ g : G, g ∈ xs)
    {e₁ e₂ : G} {t₁ t₂ : G → WithZero G → Bool} (hb : tableHomSubsetBool xs (MonoidHom.id G)
      t₁ t₂ = true) : Function.Injective (mkIdHom xs hxs (e₁ := e₁) (e₂ := e₂) hb) :=
  WithZeroGroupHyper.mkHom_injective (MonoidHom.id G) _ Function.injective_id
private def homOfEquiv {A B : Type*} [HyperAdd A] [Zero A] [One A] [Mul A] [HyperAdd B]
    [Zero B] [One B] [Mul B] (e : KrasnerEquiv A B) (he : e 1 = 1) : HyperfieldHom A B :=
  ⟨e.toInclHom, he⟩
private lemma homOfEquiv_apply {A B : Type*} [HyperAdd A] [Zero A] [One A] [Mul A] [HyperAdd B]
    [Zero B] [One B] [Mul B] (e : KrasnerEquiv A B) (he : e 1 = 1) (x : A) :
    homOfEquiv e he x = e x := rfl
private lemma isWeakExtension_of_equiv_table {A B G : Type*} [HyperAdd A] [Zero A] [One A] [Mul A]
    [HyperAdd B] [Zero B] [One B] [Mul B] [CommGroup G] {e₁ e₂ : G} {t₁ t₂ : G → WithZero G → Bool}
    (xs : List G) (hxs : ∀ g : G, g ∈ xs)
    (eA : KrasnerEquiv A (WithZeroGroupHyper G e₁ (tableOnePlus t₁))) (heA : eA 1 = 1)
    (eB : KrasnerEquiv B (WithZeroGroupHyper G e₂ (tableOnePlus t₂))) (heB : eB 1 = 1)
    (hb : tableHomSubsetBool xs (MonoidHom.id G) t₁ t₂ = true) : IsWeakExtension A B :=
  isWeakExtension_iff.mpr ⟨(homOfEquiv eB.symm (by rw [← heB, eB.symm_apply_apply])).comp
    ((mkIdHom xs hxs hb).comp (homOfEquiv eA heA)), fun _ _ h ↦ by
      simp only [HyperfieldHom.comp_apply, homOfEquiv_apply] at h
      exact eA.injective ((mkIdHom_inj xs hxs hb) (eB.symm.injective h))⟩
private def weakHyperfieldWithInvEquivWithZero {G : Type*} [CommGroup G] [DecidableEq G]
    (xs : List G) (hxs : ∀ g : G, g ∈ xs) (e : G) (t : G → WithZero G → Bool)
    (hb : (xs.all fun g ↦ ((0 : WithZero G) :: xs.map WithZero.coe).all fun z ↦
      t g z == (decide (g = e) || decide (z ≠ 0))) = true) :
    KrasnerEquiv (WeakHyperfieldWithInv G e) (WithZeroGroupHyper G e (tableOnePlus t)) :=
  open WeakHyperfieldWithInv in equivWithZeroOfTable t val (⟨·⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rfl (fun _ _ ↦ rfl) fun ⟨x⟩ ⟨y⟩ ⟨z⟩ ↦ by
      simp only [List.all_eq_true, beq_iff_eq] at hb
      have ht {g w} : t g w = true ↔ g = e ∨ w ≠ 0 := by simp [hb g (hxs g) w (mem_wzs xs hxs w)]
      have h1 (g₁ g₂ : G) : (g₂ : WithZero G) = (e : WithZero G) * g₁ ↔ g₁⁻¹ * g₂ = e := by
        rw [← WithZero.coe_mul, WithZero.coe_inj, mul_comm e, ← inv_mul_eq_iff_eq_mul]
      induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe <;>
        simp [mem_hadd_iff, wzHaddBool_eq_true_iff, zero_hadd, hadd_zero, mem_tableOnePlus, ht,
          WeakHyperfieldWithInv.ext_iff, h1]; tauto
end Helpers

/-! ### Section 2.1: Finite Hyperfields of Order 2 (`Proposition \ref{F2}`, L241–248) -/
section OrderTwo
/-- The cyclic group of order `1`, `C₁ = Multiplicative (ZMod 1)`. -/
abbrev C1 : Type := Multiplicative (ZMod 1)
/-- Boolean `1 ⊞ g` table for `𝔽₂` on `C₁`: `1 ⊞ 1 = {0}`. -/
@[expose] def tF2 : C1 → WithZero C1 → Bool := fun _ z ↦ decide (z = 0)
/-- Boolean `1 ⊞ g` table for `𝕂` on `C₁`: `1 ⊞ 1 = {0, 1}`. -/
@[expose] def tK2 : C1 → WithZero C1 → Bool := fun _ _ ↦ true
private lemma mem_c1_xs (g : C1) : g ∈ ([1] : List C1) := by revert g; decide
/-- Validity of `tF2`. -/
theorem validOnePlus_tF2 : ValidOnePlus (1 : C1) (tableOnePlus tF2) :=
  validOnePlus_of_validTableBool [1] mem_c1_xs 1 tF2 (by decide)
/-- Validity of `tK2`. -/
theorem validOnePlus_tK2 : ValidOnePlus (1 : C1) (tableOnePlus tK2) :=
  validOnePlus_of_validTableBool [1] mem_c1_xs 1 tK2 (by decide)
private lemma wz_c1 (z : WithZero C1) : z = 0 ∨ z = 1 :=
  WithZero.recZeroCoe (.inl rfl) (fun g ↦ .inr (by simp [Subsingleton.elim g 1])) z
/-- Explicit isomorphism `DiscreteHyper (ZMod 2) ≃ WithZeroGroupHyper C₁ 1 (tableOnePlus tF2)`. -/
def f2_equiv_withZero :
    KrasnerEquiv (DiscreteHyper (ZMod 2)) (WithZeroGroupHyper C1 1 (tableOnePlus tF2)) :=
  equivWithZeroOfTable tF2 (fun x ↦ if x.val = 0 then 0 else 1) (WithZero.recZeroCoe 0 fun _ ↦ 1)
    (fun x ↦ by rcases disc2_cases x with rfl | rfl <;> rfl)
    (fun y ↦ by rcases wz_c1 y with rfl | rfl <;> rfl) rfl
    (fun x y ↦ by rcases disc2_cases x with rfl | rfl <;> rcases disc2_cases y with rfl | rfl <;>
      simp [DiscreteHyper.val_zero, DiscreteHyper.val_one])
    (fun x y z ↦ by rw [mem_hadd_disc_iff]; rcases disc2_cases x with rfl | rfl <;>
      rcases disc2_cases y with rfl | rfl <;> rcases disc2_cases z with rfl | rfl <;> decide)
/-- Explicit isomorphism `KrasnerTwo ≃ WithZeroGroupHyper C₁ 1 (tableOnePlus tK2)`. -/
def k2_equiv_withZero :
    KrasnerEquiv KrasnerTwo (WithZeroGroupHyper C1 1 (tableOnePlus tK2)) :=
  equivWithZeroOfTable tK2 (fun | .zero => 0 | .one => 1) (WithZero.recZeroCoe .zero fun _ ↦ .one)
    (fun x ↦ by cases x <;> rfl) (fun y ↦ by rcases wz_c1 y with rfl | rfl <;> rfl) rfl
    (fun x y ↦ by cases x <;> cases y <;> rfl) (fun x y z ↦ by
      rcases k2_cases x with rfl | rfl <;> rcases k2_cases y with rfl | rfl <;>
        rcases k2_cases z with rfl | rfl <;> simp only [Polygroup.zero_hadd, Polygroup.hadd_zero,
          KrasnerTwo.hadd_one_one, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide)
/-- **Proposition `\ref{F2}` (Exhaustiveness)**: every order-2 hyperfield is `𝔽₂` or `𝕂`. -/
theorem krasnerEquiv_order_two (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 2) : Nonempty (KrasnerEquiv K (DiscreteHyper (ZMod 2))) ∨
      Nonempty (KrasnerEquiv K KrasnerTwo) := by
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  obtain ⟨φ⟩ := commGroup_card_one_equiv (G := Kˣ) (by have := card_units_add_one K; omega)
  have h0 : (0 : WithZero C1) ∈ inducedOnePlus K φ 1 :=
    ((validOnePlus_inducedOnePlus K φ).zero_mem_iff 1).mpr (Subsingleton.elim _ 1).symm
  let e₁ := equivWithZeroGroupHyper K φ
  by_cases h1 : (1 : WithZero C1) ∈ inducedOnePlus K φ 1
  · exact .inr ⟨(e₁.trans (equivOfOpEq (funext fun g ↦ Subsingleton.elim g 1 ▸ Set.ext fun z ↦
      by rcases wz_c1 z with rfl | rfl <;> simp [tK2, h0, h1]))).trans k2_equiv_withZero.symm⟩
  · exact .inl ⟨(e₁.trans (equivOfOpEq (funext fun g ↦ Subsingleton.elim g 1 ▸ Set.ext fun z ↦
      by rcases wz_c1 z with rfl | rfl <;> simp [tF2, h0, h1]))).trans f2_equiv_withZero.symm⟩
/-- **Proposition `\ref{F2}` (Counting)**: on any type of cardinality `2`, there are `2` classes. -/
theorem quotient_card_order_two (α : Type*) [Fintype α] (hcard : Fintype.card α = 2) :
    Nat.card (Quotient (krasnerEquivSetoid α)) = 2 :=
  @quotient_card_eq_of_classification α _ 2 2 hcard
    (fun | 0 => DiscreteHyper (ZMod 2) | 1 => KrasnerTwo) (fun | 0 | 1 => inferInstance)
    (fun | 0 | 1 => inferInstance) (fun | 0 => discreteHyper_card _ | 1 => krasnerTwo_card)
    (fun i j hij ↦ match i, j with
      | 0, 1 => isEmpty_krasnerEquiv_f2_krasnerTwo
      | 1, 0 => ⟨fun e ↦ isEmpty_krasnerEquiv_f2_krasnerTwo.false e.symm⟩
      | 0, 0 | 1, 1 => absurd rfl hij)
    fun s ↦ by let _ : KrasnerHyperfield α := s; rcases krasnerEquiv_order_two α hcard with
      h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩]
end OrderTwo

section ExtHelpers
private lemma wz_ne {G : Type*} [CommGroup G] {e : G} {op : G → Set (WithZero G)} :
    (0 : WithZeroGroupHyper G e op) ≠ 1 :=
  fun h ↦ WithZero.zero_ne_coe (congrArg WithZeroGroupHyper.val h)
private lemma hom_f2_inj {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L] (h01 : (0 : L) ≠ 1)
    (f : HyperfieldHom (DiscreteHyper (ZMod 2)) L) : Function.Injective f := fun x y h ↦ by
  rcases disc2_cases x with rfl | rfl <;> rcases disc2_cases y with rfl | rfl <;> simp_all
private lemma hom_k2_inj {L : Type*} [HyperAdd L] [Zero L] [One L] [Mul L] (h01 : (0 : L) ≠ 1)
    (f : HyperfieldHom KrasnerTwo L) : Function.Injective f := fun x y h ↦ by
  rcases k2_cases x with rfl | rfl <;> rcases k2_cases y with rfl | rfl <;> simp_all
private def mkHomFromC1 {A G : Type*} [HyperAdd A] [Zero A] [One A] [Mul A] [CommGroup G]
    {e : G} {op : G → Set (WithZero G)} {t : C1 → WithZero C1 → Bool}
    (eqv : KrasnerEquiv A (WithZeroGroupHyper C1 1 (tableOnePlus t))) (heqv : eqv 1 = 1)
    (hb : ∀ z : WithZero C1, t 1 z = true → WithZero.map' (1 : C1 →* G) z ∈ op 1) :
    HyperfieldHom A (WithZeroGroupHyper G e op) :=
  (WithZeroGroupHyper.mkHom (1 : C1 →* G) fun g ↦ by
    rintro _ ⟨z, hz, rfl⟩; rw [Subsingleton.elim g 1, mem_tableOnePlus] at hz
    simpa using hb z hz).comp (homOfEquiv eqv heqv)
private def mkHomFromF2 {G : Type*} [CommGroup G] {e : G} {op : G → Set (WithZero G)} (h0 :
    (0 : WithZero G) ∈ op 1) : HyperfieldHom (DiscreteHyper (ZMod 2)) (WithZeroGroupHyper G e op) :=
  mkHomFromC1 f2_equiv_withZero f2_equiv_withZero.map_one fun z hz ↦ by
    rcases wz_c1 z with rfl | rfl; exacts [by simpa using h0, absurd hz (by decide)]
private def mkHomFromK2 {G : Type*} [CommGroup G] {e : G} {op : G → Set (WithZero G)}
    (h0 : (0 : WithZero G) ∈ op 1) (h1 : (1 : WithZero G) ∈ op 1) :
    HyperfieldHom KrasnerTwo (WithZeroGroupHyper G e op) :=
  mkHomFromC1 k2_equiv_withZero k2_equiv_withZero.map_one fun z _ ↦ by
    rcases wz_c1 z with rfl | rfl; exacts [by simpa using h0, by simpa using h1]
end ExtHelpers

/-! ### Section 2.2: Finite Hyperfields of Order 3 (`Proposition \ref{F3}`, L249–363) -/
section OrderThree
private lemma c2_cases (g : C2) : g = 1 ∨ g = c2_a := by revert g; decide
private lemma wz_c2 (z : WithZero C2) : z = 0 ∨ z = 1 ∨ z = c2_a :=
  WithZero.recZeroCoe (.inl rfl) (fun g ↦ .inr (by rcases c2_cases g with rfl | rfl <;> simp)) z
private lemma c2_props : c2_a ≠ 1 ∧ (1 : C2) ≠ c2_a ∧ c2_a⁻¹ = c2_a ∧ c2_a * c2_a = 1 ∧
    (1 : WithZero C2) ≠ 0 ∧ (c2_a : WithZero C2) ≠ 0 ∧ (c2_a : WithZero C2) ≠ 1 := by decide
/-- Canonical bijection `SignHyperfield ≃ Fin 3`. -/
def signHyperfieldEquivFin3 : SignHyperfield ≃ Fin 3 :=
  ⟨fun | .zero => 0 | .one => 1 | .negOne => 2, fun | 0 => .zero | 1 => .one | 2 => .negOne,
   fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
/-- Canonical `Fintype` instance on `SignHyperfield`. -/
scoped instance instFintypeSignHyperfield : Fintype SignHyperfield :=
  Fintype.ofEquiv (Fin 3) signHyperfieldEquivFin3.symm
/-- Cardinality of `SignHyperfield` is `3`. -/
theorem signHyperfield_card : Fintype.card SignHyperfield = 3 :=
  (Fintype.card_congr signHyperfieldEquivFin3).trans (Fintype.card_fin 3)
/-- Boolean `1 ⊞ g` table for `𝕊 = SignHyperfield` on `C₂` (`e = c2_a`). -/
@[expose] def tSign : C2 → WithZero C2 → Bool := fun g z ↦ if g = 1 then decide (z = 1) else true
/-- Boolean `1 ⊞ g` table for `𝕎 = WeakHyperfieldWithInv C2 c2_a` (`e = c2_a`). -/
@[expose] def tWeakSign : C2 → WithZero C2 → Bool :=
  fun g z ↦ if g = 1 then decide (z ≠ 0) else true
/-- Boolean `1 ⊞ g` table for `𝔽₃ = DiscreteHyper (ZMod 3)` on `C₂` (`e = c2_a`). -/
@[expose] def tF3 : C2 → WithZero C2 → Bool :=
  fun g z ↦ if g = 1 then decide (z = (c2_a : WithZero C2)) else decide (z = 0)
/-- Boolean `1 ⊞ g` table for `(𝔽₂)^{↑3}` on `C₂` (`e = 1`). -/
@[expose] def tF2Up3 : C2 → WithZero C2 → Bool :=
  fun g z ↦ if g = 1 then decide (z = 0 ∨ z = (c2_a : WithZero C2)) else decide (z ≠ 0)
/-- Boolean `1 ⊞ g` table for `𝕂^{↑3} = W(C₂, 1)` on `C₂` (`e = 1`). -/
@[expose] def tKUp3 : C2 → WithZero C2 → Bool := fun g z ↦ if g = 1 then true else decide (z ≠ 0)
/-- The order-3 hyperfield `(𝔽₂)^{↑3}` (Case 2.2 of `Proposition \ref{F3}`). -/
abbrev HyperF2Up3 : Type := WithZeroGroupHyper C2 1 (tableOnePlus tF2Up3)
/-- The order-3 hyperfield `𝕂^{↑3}` (Case 2.3 of `Proposition \ref{F3}`). -/
abbrev HyperKUp3 : Type := WithZeroGroupHyper C2 1 (tableOnePlus tKUp3)
private lemma c2Valid (e : C2) {t} (ht : validTableBool c2_xs e t = true) :
    ValidOnePlus e (tableOnePlus t) := validOnePlus_of_validTableBool c2_xs mem_c2_xs e t ht
/-- Validity of `tSign`. -/
theorem validOnePlus_tSign : ValidOnePlus c2_a (tableOnePlus tSign) := c2Valid c2_a (by decide)
/-- Validity of `tWeakSign`. -/
theorem validOnePlus_tWeakSign : ValidOnePlus c2_a (tableOnePlus tWeakSign) := c2Valid _ (by decide)
/-- Validity of `tF3`. -/
theorem validOnePlus_tF3 : ValidOnePlus c2_a (tableOnePlus tF3) := c2Valid c2_a (by decide)
/-- Validity of `tF2Up3`. -/
theorem validOnePlus_tF2Up3 : ValidOnePlus (1 : C2) (tableOnePlus tF2Up3) := c2Valid 1 (by decide)
/-- Validity of `tKUp3`. -/
theorem validOnePlus_tKUp3 : ValidOnePlus (1 : C2) (tableOnePlus tKUp3) := c2Valid 1 (by decide)
/-- `KrasnerHyperfield` instance on `HyperF2Up3`. -/
instance instKrasnerHyperfieldHyperF2Up3 : KrasnerHyperfield HyperF2Up3 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tF2Up3
/-- `KrasnerHyperfield` instance on `HyperKUp3`. -/
instance instKrasnerHyperfieldHyperKUp3 : KrasnerHyperfield HyperKUp3 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tKUp3
/-- `KrasnerHyperfield` instance on `WeakHyperfieldWithInv C2 c2_a` (`𝕎 = W(C₂, -1)`). -/
instance instKrasnerHyperfieldWeakSign : KrasnerHyperfield (WeakHyperfieldWithInv C2 c2_a) :=
  WeakHyperfieldWithInv.krasnerHyperfield (by decide)
/-- `KrasnerHyperfield` instance on `WeakHyperfieldWithInv C2 1` (`W(C₂, 1)`). -/
instance instKrasnerHyperfieldWeakC2One : KrasnerHyperfield (WeakHyperfieldWithInv C2 1) :=
  WeakHyperfieldWithInv.krasnerHyperfield rfl
/-- Cardinality of `HyperF2Up3` is `3`. -/
theorem hyperF2Up3_card : Fintype.card HyperF2Up3 = 3 := by simp
/-- Cardinality of `HyperKUp3` is `3`. -/
theorem hyperKUp3_card : Fintype.card HyperKUp3 = 3 := by simp
/-- Cardinality of `WeakHyperfieldWithInv C2 c2_a` is `3`. -/
theorem weakSign_card : Fintype.card (WeakHyperfieldWithInv C2 c2_a) = 3 := by simp
/-- Explicit isomorphism `SignHyperfield ≃ WithZeroGroupHyper C2 c2_a (tableOnePlus tSign)`. -/
def signHyperfield_equiv_withZero :
    KrasnerEquiv SignHyperfield (WithZeroGroupHyper C2 c2_a (tableOnePlus tSign)) :=
  equivWithZeroOfTable tSign (fun | .zero => 0 | .one => 1 | .negOne => (c2_a : WithZero C2))
    (WithZero.recZeroCoe .zero fun g ↦ if g = 1 then .one else .negOne) (fun x ↦ by
      cases x <;> rfl) (fun y ↦ by rcases wz_c2 y with rfl | rfl | rfl <;> rfl) rfl (fun x y ↦ by
      cases x <;> cases y <;> rfl) fun x y z ↦ by
      have sc (w : SignHyperfield) : w = 0 ∨ w = 1 ∨ w = -1 := by
        cases w <;> [exact .inr (.inr rfl); exact .inl rfl; exact .inr (.inl rfl)]
      rcases sc x with rfl | rfl | rfl <;> rcases sc y with rfl | rfl | rfl <;>
        rcases sc z with rfl | rfl | rfl <;> simp only [Polygroup.zero_hadd, Polygroup.hadd_zero,
          SignHyperfield.hadd_one_one, SignHyperfield.hadd_negOne_negOne,
          SignHyperfield.hadd_one_negOne, SignHyperfield.hadd_negOne_one,
          Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
/-- Explicit isomorphism `WeakHyperfieldWithInv C2 c2_a ≃ WithZeroGroupHyper C2 c2_a tWeakSign`. -/
def weakSign_equiv_withZero : KrasnerEquiv (WeakHyperfieldWithInv C2 c2_a)
    (WithZeroGroupHyper C2 c2_a (tableOnePlus tWeakSign)) :=
  weakHyperfieldWithInvEquivWithZero c2_xs mem_c2_xs c2_a tWeakSign (by decide)
/-- Explicit isomorphism `DiscreteHyper (ZMod 3) ≃ WithZeroGroupHyper C2 c2_a tF3`. -/
def f3_equiv_withZero :
    KrasnerEquiv (DiscreteHyper (ZMod 3)) (WithZeroGroupHyper C2 c2_a (tableOnePlus tF3)) :=
  equivWithZeroOfTable tF3
    (fun x ↦ if x.val = 0 then 0 else if x.val = 1 then 1 else (c2_a : WithZero C2))
    (WithZero.recZeroCoe 0 fun g ↦ if g = 1 then 1 else ⟨(2 : ZMod 3)⟩)
    (fun x ↦ by rcases disc3_cases x with rfl | rfl | rfl <;> rfl)
    (fun y ↦ by rcases wz_c2 y with rfl | rfl | rfl <;> rfl) rfl
    (fun x y ↦ by
      rcases disc3_cases x with rfl | rfl | rfl <;>
        rcases disc3_cases y with rfl | rfl | rfl <;>
        (simp only [DiscreteHyper.val_mul, DiscreteHyper.val_zero, DiscreteHyper.val_one]; decide))
    (fun x y z ↦ by
      rw [mem_hadd_disc_iff]
      rcases disc3_cases x with rfl | rfl | rfl <;>
        rcases disc3_cases y with rfl | rfl | rfl <;>
        rcases disc3_cases z with rfl | rfl | rfl <;> decide)
/-- Explicit isomorphism `HyperKUp3 ≃ WeakHyperfieldWithInv C2 1` (`𝕂^{↑3} = W(C₂, 1)`). -/
def hyperKUp3_equiv_weakHyperfieldWithInv : KrasnerEquiv HyperKUp3 (WeakHyperfieldWithInv C2 1) :=
  (weakHyperfieldWithInvEquivWithZero c2_xs mem_c2_xs 1 tKUp3 (by decide)).symm
/-- **Case 2.1 invalid contradiction (L279)**: `1 = -1` and `1 ⊞ 1 = {0}` fails `ValidOnePlus`. -/
theorem case2_1_order3_invalid (op : C2 → Set (WithZero C2)) (hv : ValidOnePlus (1 : C2) op) :
    op 1 ≠ ({0} : Set (WithZero C2)) := fun h11 ↦ by
  obtain ⟨z, hz⟩ := hv.nonempty c2_a
  have hca : (c2_a : WithZero C2) ∈ op c2_a := by
    rcases wz_c2 z with rfl | rfl | rfl
    · exact absurd hz ((hv.zero_mem_iff c2_a).not.mpr c2_props.1)
    · simpa [inv_one, mul_one, c2_props, WithZero.coe_one] using hv.comm c2_a 1 hz
    · exact hz
  simpa [one_mul, c2_props, h11] using hv.rev c2_a c2_a hca
/-- **L276**: `SignHyperfield` (`𝕊`) is not a weak hyperfield extension of `𝔽₃`. -/
theorem not_isWeakExtension_f3_sign :
    ¬ IsWeakExtension (DiscreteHyper (ZMod 3)) SignHyperfield := fun h ↦ by
  obtain ⟨f, _⟩ := isWeakExtension_iff.mp h
  have h1 := f.mem_hadd_map (show (-1 : DiscreteHyper (ZMod 3)) ∈
    HyperAdd.hadd (1 : DiscreteHyper (ZMod 3)) 1 by rw [mem_hadd_disc_iff]; decide)
  rw [f.map_neg, f.map_one, SignHyperfield.hadd_one_one] at h1; exact absurd h1 (by decide)
/-- **L277**: `WeakHyperfieldWithInv C2 c2_a` (`𝕎`) is a weak hyperfield extension of `𝔽₃`. -/
theorem isWeakExtension_f3_weakSign :
    IsWeakExtension (DiscreteHyper (ZMod 3)) (WeakHyperfieldWithInv C2 c2_a) :=
  isWeakExtension_of_equiv_table c2_xs mem_c2_xs f3_equiv_withZero f3_equiv_withZero.map_one
    weakSign_equiv_withZero rfl (by decide)
/-- **L277**: `WeakHyperfieldWithInv C2 c2_a` (`𝕎`) is a weak hyperfield extension of `𝕊`. -/
theorem isWeakExtension_sign_weakSign :
    IsWeakExtension SignHyperfield (WeakHyperfieldWithInv C2 c2_a) :=
  isWeakExtension_of_equiv_table c2_xs mem_c2_xs signHyperfield_equiv_withZero
    signHyperfield_equiv_withZero.map_one weakSign_equiv_withZero rfl (by decide)
/-- Diagram 1 natural extension `𝔽₂ → (𝔽₂)^{↑3}` (L358). -/
def natExtF2 : HyperfieldHom (DiscreteHyper (ZMod 2)) HyperF2Up3 :=
  mkHomFromF2 ((mem_tableOnePlus tF2Up3 1 0).mpr (by decide))
/-- `(𝔽₂)^{↑3}` is a weak hyperfield extension of `𝔽₂`. -/
theorem isWeakExtension_f2_hyperF2Up3 : IsWeakExtension (DiscreteHyper (ZMod 2)) HyperF2Up3 :=
  isWeakExtension_iff.mpr ⟨natExtF2, hom_f2_inj wz_ne natExtF2⟩
/-- Diagram 1 natural extension `𝕂 → 𝕂^{↑3}` (L358). -/
def natExtK : HyperfieldHom KrasnerTwo HyperKUp3 := mkHomFromK2
  ((mem_tableOnePlus tKUp3 1 0).mpr (by decide)) ((mem_tableOnePlus tKUp3 1 1).mpr (by decide))
/-- `𝕂^{↑3}` is a weak hyperfield extension of `𝕂`. -/
theorem isWeakExtension_krasnerTwo_hyperKUp3 : IsWeakExtension KrasnerTwo HyperKUp3 :=
  isWeakExtension_iff.mpr ⟨natExtK, hom_k2_inj wz_ne natExtK⟩
/-- Diagram 1 identity-on-carrier morphism `i₃ : (𝔽₂)^{↑3} → 𝕂^{↑3}` (L359). -/
def i₃ : HyperfieldHom HyperF2Up3 HyperKUp3 := mkIdHom c2_xs mem_c2_xs (by decide)
/-- `i₃` is bijective. -/
theorem i₃_bijective : Function.Bijective i₃ := ⟨mkIdHom_inj c2_xs mem_c2_xs _, fun ⟨v⟩ ↦ ⟨⟨v⟩,
  WithZeroGroupHyper.ext (by induction v using WithZero.recZeroCoe <;> simp [i₃, mkIdHom])⟩⟩
/-- `𝕂^{↑3}` is a weak hyperfield extension of `(𝔽₂)^{↑3}`. -/
theorem isWeakExtension_hyperF2Up3_hyperKUp3 : IsWeakExtension HyperF2Up3 HyperKUp3 :=
  isWeakExtension_iff.mpr ⟨i₃, i₃_bijective.1⟩
/-- **Diagram 1 (L354–363)**: commutativity `i₃ ∘ natExtF2 = natExtK ∘ f2ToKrasnerTwo`. -/
theorem diagram1_comm : i₃.comp natExtF2 = natExtK.comp f2ToKrasnerTwo := hom_from_f2_eq _ _
/-- 2-bit table family for Case 1 (`e = c2_a`) in order `3`. -/
@[expose] def c2Case1Table (b1 b2 : Bool) (g : C2) (z : WithZero C2) : Bool :=
  if g = 1 then if z = 0 then false else if z = 1 then b1 else b2 else if z = 0 then true else b1
/-- 2-bit table family for Case 2 (`e = 1`) in order `3`. -/
@[expose] def c2Case2Table (b1 b2 : Bool) (g : C2) (z : WithZero C2) : Bool :=
  if g = 1 then if z = 0 then true else if z = 1 then b1 else b2 else decide (z ≠ 0)
/-- Specification pairs `(e, t)` for the `5` order-3 classes. -/
@[expose] def c2RepSpecs : Fin 5 → C2 × (C2 → WithZero C2 → Bool)
  | 0 => (c2_a, tSign) | 1 => (c2_a, tWeakSign) | 2 => (c2_a, tF3)
  | 3 => (1, tF2Up3)   | 4 => (1, tKUp3)
/-- Canonical representative family of the `5` isomorphism classes of order `3`. -/
abbrev order3Reps (i : Fin 5) : Type :=
  WithZeroGroupHyper C2 (c2RepSpecs i).1 (tableOnePlus (c2RepSpecs i).2)
private lemma c2RepSpecs_valid (i : Fin 5) : (c2RepSpecs i).1 * (c2RepSpecs i).1 = 1 ∧
    ValidOnePlus (c2RepSpecs i).1 (tableOnePlus (c2RepSpecs i).2) := by fin_cases i <;>
  simp [c2RepSpecs, c2_props, validOnePlus_tSign, validOnePlus_tWeakSign, validOnePlus_tF3,
    validOnePlus_tF2Up3, validOnePlus_tKUp3]
private def c2Mk (b1 b2 b3 b4 b5 b6 : Bool) (g : C2) (z : WithZero C2) : Bool :=
  if g = 1 then if z = 0 then b1 else if z = 1 then b2 else b3
  else if z = 0 then b4 else if z = 1 then b5 else b6
private lemma c2_classify_bool : ∀ (e : C2) (b1 b2 b3 b4 b5 b6 : Bool),
    (!validTableBool c2_xs e (c2Mk b1 b2 b3 b4 b5 b6) || (List.finRange 5).any fun i ↦
      e == (c2RepSpecs i).1 && c2_xs.all fun g ↦ ((0 : WithZero C2) :: c2_xs.map WithZero.coe).all
        fun z ↦ c2Mk b1 b2 b3 b4 b5 b6 g z == (c2RepSpecs i).2 g z) = true := by decide
/-- **Proposition `\ref{F3}` (Pairwise non-isomorphism)**: `5` representatives are distinct. -/
theorem order3_pairwise_noniso :
    ∀ i j : Fin 5, i ≠ j → IsEmpty (KrasnerEquiv (order3Reps i) (order3Reps j)) := fun i j h ↦
  isEmpty_krasnerEquiv_of_autTableIsoBool_false c2_xs [id] (fun ψ ↦ ⟨id, List.mem_cons_self,
    fun g ↦ by rw [mulEquiv_zmod2_eq_refl ψ]; rfl⟩) (c2RepSpecs_valid i).1 (c2RepSpecs_valid j).1
    (c2RepSpecs_valid i).2 (c2RepSpecs_valid j).2 ((by decide : ∀ i j : Fin 5, i ≠ j →
      autTableIsoBool c2_xs [id] (c2RepSpecs i).1 (c2RepSpecs j).1 (c2RepSpecs i).2
        (c2RepSpecs j).2 = false) i j h)
/-- **Proposition `\ref{F3}` (Exhaustiveness)**: every order-3 hyperfield matches `order3Reps i`. -/
theorem krasnerEquiv_order_three (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 3) : ∃ i : Fin 5, Nonempty (KrasnerEquiv K (order3Reps i)) := by
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  obtain ⟨φ⟩ := commGroup_card_two_equiv (G := Kˣ) (by have := card_units_add_one K; omega)
  let t := onePlusToBool (inducedOnePlus K φ)
  let t' := c2Mk (t 1 0) (t 1 1) (t 1 c2_a) (t c2_a 0) (t c2_a 1) (t c2_a c2_a)
  have hEq : inducedOnePlus K φ = tableOnePlus t' := by
    refine (tableOnePlus_onePlusToBool _).symm.trans
      (congrArg tableOnePlus (funext₂ fun g z ↦ ?_))
    rcases c2_cases g with rfl | rfl <;> rcases wz_c2 z with rfl | rfl | rfl <;>
      simp [t, t', c2Mk, c2_props]
  obtain ⟨i, _, hi⟩ := by
    have h := c2_classify_bool (negOneImg K φ) (t 1 0) (t 1 1) (t 1 c2_a) (t c2_a 0) (t c2_a 1)
      (t c2_a c2_a)
    rwa [validTableBool_of_validOnePlus c2_xs mem_c2_xs (hEq ▸ validOnePlus_inducedOnePlus K φ),
      Bool.not_true, Bool.false_or, List.any_eq_true] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
  exact ⟨i, ⟨(equivWithZeroGroupHyper K φ).trans (equivOfOpEq (e₂ := (c2RepSpecs i).1)
    (hEq.trans (congrArg tableOnePlus (funext₂ fun g z ↦
      hi.2 g (mem_c2_xs g) z (mem_wzs c2_xs mem_c2_xs z)))))⟩⟩
/-- Explicit named-carrier form of `krasnerEquiv_order_three` (`𝕊, 𝕎, 𝔽₃, (𝔽₂)^{↑3}, 𝕂^{↑3}`). -/
theorem krasnerEquiv_order_three_cases (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 3) : Nonempty (KrasnerEquiv K SignHyperfield) ∨
      Nonempty (KrasnerEquiv K (WeakHyperfieldWithInv C2 c2_a)) ∨
      Nonempty (KrasnerEquiv K (DiscreteHyper (ZMod 3))) ∨
      Nonempty (KrasnerEquiv K HyperF2Up3) ∨ Nonempty (KrasnerEquiv K HyperKUp3) := by
  obtain ⟨i, ⟨e⟩⟩ := krasnerEquiv_order_three K hcard
  fin_cases i <;> [exact .inl ⟨e.trans signHyperfield_equiv_withZero.symm⟩;
    exact .inr (.inl ⟨e.trans weakSign_equiv_withZero.symm⟩);
    exact .inr (.inr (.inl ⟨e.trans f3_equiv_withZero.symm⟩));
    exact .inr (.inr (.inr (.inl ⟨e⟩))); exact .inr (.inr (.inr (.inr ⟨e⟩)))]
/-- **Proposition `\ref{F3}` (Counting)**: on any type of cardinality `3`, there are `5` classes. -/
theorem quotient_card_order_three (α : Type*) [Fintype α] (hcard : Fintype.card α = 3) :
    Nat.card (Quotient (krasnerEquivSetoid α)) = 5 :=
  @quotient_card_eq_of_classification α _ 5 3 hcard order3Reps (fun _ ↦ inferInstance)
    (fun i ↦ WithZeroGroupHyper.krasnerHyperfield (c2RepSpecs_valid i).1 (c2RepSpecs_valid i).2)
    (fun _ ↦ by simp) order3_pairwise_noniso fun s ↦ @krasnerEquiv_order_three α _ s hcard
end OrderThree

/-! ### Section 2.3: Finite Hyperfields of Order 4 (`Proposition \ref{F4}`, L365–536) -/
section OrderFour
/-- The cyclic group of order `3`, `C₃ = Multiplicative (ZMod 3)`. -/
abbrev C3 : Type := Multiplicative (ZMod 3)
/-- Generator `a` of `C₃`. -/
@[expose] def c3_a : C3 := Multiplicative.ofAdd 1
/-- Element `a²` of `C₃`. -/
@[expose] def c3_a2 : C3 := c3_a * c3_a
/-- Enumeration of `C₃`. -/
@[expose] def c3_xs : List C3 := [1, c3_a, c3_a2]
private lemma mem_c3_xs (g : C3) : g ∈ c3_xs := by revert g; decide
private lemma c3_cases (g : C3) : g = 1 ∨ g = c3_a ∨ g = c3_a2 := by revert g; decide
private lemma wz_c3 : ∀ z : WithZero C3, z = 0 ∨ z = 1 ∨ z = c3_a ∨ z = c3_a2 :=
  WithZero.recZeroCoe (.inl rfl) fun g ↦ .inr (by rcases c3_cases g with rfl | rfl | rfl <;> simp)
private lemma c3_ne : c3_a ≠ 1 ∧ c3_a2 ≠ 1 ∧ c3_a2 ≠ c3_a ∧ (1 : WithZero C3) ≠ 0 ∧
    (c3_a : WithZero C3) ≠ 0 ∧ (c3_a2 : WithZero C3) ≠ 0 ∧ (c3_a : WithZero C3) ≠ 1 ∧
    (c3_a2 : WithZero C3) ≠ 1 ∧ (c3_a2 : WithZero C3) ≠ (c3_a : WithZero C3) := by decide
/-- Parametrized 4-bit table `1 ⊞ g` on `C₃` (`e = 1`) for `(1∈1⊞1, a∈1⊞1, a²∈1⊞1, a²∈1⊞a)`. -/
@[expose] def c3Table (b1 b2 b3 b4 : Bool) (g : C3) (z : WithZero C3) : Bool :=
  if g = 1 then if z = 0 then true else if z = 1 then b1 else if z = c3_a then b2 else b3
  else if g = c3_a then if z = 0 then false else if z = 1 then b2 else if z = c3_a then b3 else b4
  else if z = 0 then false else if z = 1 then b3 else if z = c3_a then b4 else b2
/-- Case 1 table (`𝔽₄`: `1 ⊞ 1 = {0}`, `1 ⊞ a = {a²}`). -/
@[expose] def tF4 : C3 → WithZero C3 → Bool := c3Table false false false true
/-- Case 3.2 table (`(𝔽₂)^{↑4}`: `1 ⊞ 1 = {a, 0}`, `1 ⊞ a = {1, a²}`). -/
@[expose] def tF2Up4 : C3 → WithZero C3 → Bool := c3Table false true false true
/-- Case 4.2 table (`1 ⊞ 1 = {a², 0}`, `1 ⊞ a = {a, a²}`). -/
@[expose] def tF2Up4Alt : C3 → WithZero C3 → Bool := c3Table false false true true
/-- Case 5 table (`𝕂^{↑4}`: `1 ⊞ 1 = {1, a, 0}`, `1 ⊞ a = {1, a²}`). -/
@[expose] def tKUp4 : C3 → WithZero C3 → Bool := c3Table true true false true
/-- Case 6 table (`1 ⊞ 1 = {1, a², 0}`, `1 ⊞ a = {a, a²}`). -/
@[expose] def tKUp4Alt : C3 → WithZero C3 → Bool := c3Table true false true true
/-- Case 7a table (`(𝔽₂)^{↑^2 4}`: `1 ⊞ 1 = {a, a², 0}`, `1 ⊞ a = {1, a}`). -/
@[expose] def tF2Up24 : C3 → WithZero C3 → Bool := c3Table false true true false
/-- Case 7b table (`(𝔽₂)^{↑^2 4}_→`: `1 ⊞ 1 = {a, a², 0}`, `1 ⊞ a = {1, a, a²}`). -/
@[expose] def tF2Up24Arrow : C3 → WithZero C3 → Bool := c3Table false true true true
/-- Case 8a table (`𝕂^{↑^2 4}`: `1 ⊞ 1 = {1, a, a², 0}`, `1 ⊞ a = {1, a}`). -/
@[expose] def tKUp24 : C3 → WithZero C3 → Bool := c3Table true true true false
/-- Case 8b table (`𝕂^{↑^2 4}_→ = W(C₃, 1)`: `1 ⊞ 1 = {1, a, a², 0}`, `1 ⊞ a = {1, a, a²}`). -/
@[expose] def tKUp24Arrow : C3 → WithZero C3 → Bool := c3Table true true true true
/-- Group-hyperfield model of `𝔽₄` on `C₃`. -/
abbrev HyperF4 : Type := WithZeroGroupHyper C3 1 (tableOnePlus tF4)
/-- The order-4 hyperfield `(𝔽₂)^{↑4}` (Case 3.2). -/
abbrev HyperF2Up4 : Type := WithZeroGroupHyper C3 1 (tableOnePlus tF2Up4)
/-- The order-4 hyperfield `𝕂^{↑4}` (Case 5). -/
abbrev HyperKUp4 : Type := WithZeroGroupHyper C3 1 (tableOnePlus tKUp4)
/-- The order-4 hyperfield `(𝔽₂)^{↑^2 4}` (Case 7a). -/
abbrev HyperF2Up24 : Type := WithZeroGroupHyper C3 1 (tableOnePlus tF2Up24)
/-- The order-4 hyperfield `(𝔽₂)^{↑^2 4}_→` (Case 7b). -/
abbrev HyperF2Up24Arrow : Type := WithZeroGroupHyper C3 1 (tableOnePlus tF2Up24Arrow)
/-- The order-4 hyperfield `𝕂^{↑^2 4}` (Case 8a). -/
abbrev HyperKUp24 : Type := WithZeroGroupHyper C3 1 (tableOnePlus tKUp24)
/-- The order-4 hyperfield `𝕂^{↑^2 4}_→ = W(C₃, 1)` (Case 8b). -/
abbrev HyperKUp24Arrow : Type := WithZeroGroupHyper C3 1 (tableOnePlus tKUp24Arrow)
private def c3ValidTuples : List (Bool × Bool × Bool × Bool) :=
  [(false, false, false, true), (false, true, false, true), (false, false, true, true),
   (true, true, false, true), (true, false, true, true), (false, true, true, false),
   (false, true, true, true), (true, true, true, false), (true, true, true, true)]
private lemma c3Table_valid_iff : ∀ b1 b2 b3 b4, validTableBool c3_xs 1
    (c3Table b1 b2 b3 b4) = true ↔ (b1, b2, b3, b4) ∈ c3ValidTuples := by decide
private lemma c3Valid {b1 b2 b3 b4 : Bool} (hp : (b1, b2, b3, b4) ∈ c3ValidTuples) :
    ValidOnePlus (1 : C3) (tableOnePlus (c3Table b1 b2 b3 b4)) :=
  validOnePlus_of_validTableBool c3_xs mem_c3_xs 1 _ ((c3Table_valid_iff b1 b2 b3 b4).mpr hp)
private lemma c3Invalid {b1 b2 b3 b4 : Bool} (hp : (b1, b2, b3, b4) ∉ c3ValidTuples) :
    ¬ ValidOnePlus (1 : C3) (tableOnePlus (c3Table b1 b2 b3 b4)) := fun h ↦
  hp ((c3Table_valid_iff b1 b2 b3 b4).mp (validTableBool_of_validOnePlus c3_xs mem_c3_xs h))
/-- Validity of `tF4`. -/
theorem validOnePlus_tF4 : ValidOnePlus (1 : C3) (tableOnePlus tF4) := c3Valid (by decide)
/-- Validity of `tF2Up4`. -/
theorem validOnePlus_tF2Up4 : ValidOnePlus (1 : C3) (tableOnePlus tF2Up4) := c3Valid (by decide)
/-- Validity of `tF2Up4Alt`. -/
theorem validOnePlus_tF2Up4Alt : ValidOnePlus 1 (tableOnePlus tF2Up4Alt) := c3Valid (by decide)
/-- Validity of `tKUp4`. -/
theorem validOnePlus_tKUp4 : ValidOnePlus (1 : C3) (tableOnePlus tKUp4) := c3Valid (by decide)
/-- Validity of `tKUp4Alt`. -/
theorem validOnePlus_tKUp4Alt : ValidOnePlus 1 (tableOnePlus tKUp4Alt) := c3Valid (by decide)
/-- Validity of `tF2Up24`. -/
theorem validOnePlus_tF2Up24 : ValidOnePlus (1 : C3) (tableOnePlus tF2Up24) := c3Valid (by decide)
/-- Validity of `tF2Up24Arrow`. -/
theorem validOnePlus_tF2Up24Arrow :
    ValidOnePlus 1 (tableOnePlus tF2Up24Arrow) := c3Valid (by decide)
/-- Validity of `tKUp24`. -/
theorem validOnePlus_tKUp24 : ValidOnePlus (1 : C3) (tableOnePlus tKUp24) := c3Valid (by decide)
/-- Validity of `tKUp24Arrow`. -/
theorem validOnePlus_tKUp24Arrow : ValidOnePlus 1 (tableOnePlus tKUp24Arrow) := c3Valid (by decide)
/-- `KrasnerHyperfield` instance on `HyperF4`. -/
instance instKrasnerHyperfieldHyperF4 : KrasnerHyperfield HyperF4 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tF4
/-- `KrasnerHyperfield` instance on `HyperF2Up4`. -/
instance instKrasnerHyperfieldHyperF2Up4 : KrasnerHyperfield HyperF2Up4 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tF2Up4
/-- `KrasnerHyperfield` instance on `HyperKUp4`. -/
instance instKrasnerHyperfieldHyperKUp4 : KrasnerHyperfield HyperKUp4 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tKUp4
/-- `KrasnerHyperfield` instance on `HyperF2Up24`. -/
instance instKrasnerHyperfieldHyperF2Up24 : KrasnerHyperfield HyperF2Up24 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tF2Up24
/-- `KrasnerHyperfield` instance on `HyperF2Up24Arrow`. -/
instance instKrasnerHyperfieldHyperF2Up24Arrow : KrasnerHyperfield HyperF2Up24Arrow :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tF2Up24Arrow
/-- `KrasnerHyperfield` instance on `HyperKUp24`. -/
instance instKrasnerHyperfieldHyperKUp24 : KrasnerHyperfield HyperKUp24 :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tKUp24
/-- `KrasnerHyperfield` instance on `HyperKUp24Arrow`. -/
instance instKrasnerHyperfieldHyperKUp24Arrow : KrasnerHyperfield HyperKUp24Arrow :=
  WithZeroGroupHyper.krasnerHyperfield rfl validOnePlus_tKUp24Arrow
/-- `KrasnerHyperfield` instance on `WeakHyperfieldWithInv C3 1`. -/
instance instKrasnerHyperfieldWeakC3One : KrasnerHyperfield (WeakHyperfieldWithInv C3 1) :=
  WeakHyperfieldWithInv.krasnerHyperfield rfl
/-- Explicit isomorphism `DiscreteHyper (GaloisField 2 2) ≃ HyperF4` (Case 1 of `Prop \ref{F4}`). -/
noncomputable def f4_equiv_withZero : KrasnerEquiv (DiscreteHyper (GaloisField 2 2)) HyperF4 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let F := DiscreteHyper (GaloisField 2 2); let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  let φ : Fˣ ≃* C3 := Classical.choice (commGroup_card_three_equiv (by
    have hG : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
    have := card_units_add_one F; rw [discreteHyper_card, hG] at this; omega))
  let ψ := krasnerMulEquivWithZero F φ; let uA := φ.symm c3_a; let α := (uA : F).val
  have hchar : (1 : GaloisField 2 2) + 1 = 0 :=
    (one_add_one_eq_two (R := _)).trans (CharP.cast_eq_zero _ 2)
  have hα3 : α ^ 3 = 1 := (pow_three α).trans (congrArg (fun u : Fˣ ↦ (u : F).val)
    (show uA * (uA * uA) = 1 by rw [← map_mul, ← map_mul, show c3_a * (c3_a * c3_a) = 1 by
      decide, map_one]))
  have hα1 : α ≠ 1 := fun h ↦ c3_ne.1 (φ.symm.injective (Units.ext (DiscreteHyper.ext
    (by simpa [α, DiscreteHyper.val_one] using h))))
  have h1pα : (1 : GaloisField 2 2) + α = α ^ 2 := by
    have h0 : α ^ 2 + α + 1 = 0 := (mul_eq_zero.mp (by rw [show (α - 1) * (α ^ 2 + α + 1) =
      α ^ 3 - 1 by ring, hα3, sub_self])).resolve_left (sub_ne_zero.mpr hα1)
    rw [show (1 : GaloisField 2 2) + α = (α ^ 2 + α + 1) + α ^ 2 - (1 + 1) * α ^ 2 by ring,
      h0, hchar]; ring
  have hα2v : α ^ 2 = ((φ.symm c3_a2 : Fˣ) : F).val := by
    rw [sq α, ← show uA * uA = φ.symm c3_a2 from by rw [← map_mul]; rfl]; rfl
  have ht : ∀ z : WithZero C3, (tF4 1 z = true ↔ z = 0) ∧ (tF4 c3_a z = true ↔
      z = (c3_a2 : WithZero C3)) ∧ (tF4 c3_a2 z = true ↔ z = (c3_a : WithZero C3)) :=
    fun z ↦ by rcases wz_c3 z with rfl | rfl | rfl | rfl <;> decide
  have hψu (u : C3) (w : F) : w.val = ((φ.symm u : Fˣ) : F).val ↔ ψ w = (u : WithZero C3) := by
    rw [← DiscreteHyper.ext_iff, ← ψ.injective.eq_iff, krasnerMulEquivWithZero_coe,
      φ.apply_symm_apply]
  refine equivWithZeroOfTable tF4 (ψ ·) (ψ.symm ·) ψ.symm_apply_apply ψ.apply_symm_apply
    (krasnerMulEquivWithZero_zero F φ) (map_mul ψ) fun x y z ↦ ?_
  by_cases hx : x = 0; · subst hx; simp [wzHaddBool_eq_true_iff, ψ.injective.eq_iff]
  by_cases hy : y = 0; · subst hy; simp [wzHaddBool_eq_true_iff, ψ.injective.eq_iff]
  let u₁ : Fˣ := Units.mk0 x hx; let u₂ : Fˣ := Units.mk0 y hy
  have hmul : z.val = x.val + y.val ↔
      (((u₁⁻¹ : Fˣ) : F) * z).val = 1 + ((φ.symm ((φ u₁)⁻¹ * φ u₂) : Fˣ) : F).val := by
    rw [show φ.symm ((φ u₁)⁻¹ * φ u₂) = u₁⁻¹ * u₂ by simp, ← (mul_right_injective₀ fun h ↦
      Units.ne_zero u₁⁻¹ (DiscreteHyper.ext h)).eq_iff, DiscreteHyper.val_mul, mul_add,
      show x = (u₁ : F) from rfl, show y = (u₂ : F) from rfl]
    simp only [← DiscreteHyper.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      DiscreteHyper.val_one]
  rw [wzHaddBool_eq_true_iff, show ψ x = (φ u₁ : WithZero C3) from
      krasnerMulEquivWithZero_coe F φ u₁, show ψ y = (φ u₂ : WithZero C3) from
      krasnerMulEquivWithZero_coe F φ u₂, WithZeroGroupHyper.mem_wzHadd_coe, mem_tableOnePlus,
    show (φ u₁ : WithZero C3)⁻¹ * ψ z = ψ (((u₁⁻¹ : Fˣ) : F) * z) by rw [map_mul,
      krasnerMulEquivWithZero_coe, map_inv, WithZero.coe_inv], mem_hadd_disc_iff, hmul]
  rcases c3_cases ((φ u₁)⁻¹ * φ u₂) with hg | hg | hg <;> rw [hg]
  · rw [map_one, Units.val_one, DiscreteHyper.val_one, hchar, ← DiscreteHyper.val_zero,
      ← DiscreteHyper.ext_iff, ← ψ.injective.eq_iff, krasnerMulEquivWithZero_zero, (ht _).1]
  · rw [h1pα, hα2v, hψu, (ht _).2.1]
  · rw [← hα2v, ← h1pα, ← add_assoc, hchar, zero_add]; exact (hψu c3_a _).trans (ht _).2.2.symm
private def c3InvEquiv : C3 ≃* C3 where
  toFun := (·⁻¹); invFun := (·⁻¹); left_inv := inv_inv; right_inv := inv_inv; map_mul' := mul_inv
private lemma map_inv_table_eq {t₁ t₂ : C3 → WithZero C3 → Bool} (hb : (c3_xs.all fun g ↦
    ((0 : WithZero C3) :: c3_xs.map WithZero.coe).all fun z ↦ t₁ g z == t₂ g⁻¹
      (WithZero.recZeroCoe 0 (fun w : C3 ↦ ((w⁻¹ : C3) : WithZero C3)) z)) = true) (g : C3) :
    (WithZero.map' c3InvEquiv.toMonoidHom) '' tableOnePlus t₁ g =
      tableOnePlus t₂ (c3InvEquiv g) := by
  simp only [List.all_eq_true, beq_iff_eq] at hb
  refine image_eq_iff_mem_iff (WithZero.map' c3InvEquiv.toMonoidHom)
    (WithZero.map' c3InvEquiv.toMonoidHom) (fun z ↦ by
      rcases wz_c3 z with rfl | rfl | rfl | rfl <;>
        simp [WithZero.map'_zero, WithZero.map'_coe, c3InvEquiv]) _ _ fun z ↦ by
    have hm := hb g (mem_c3_xs g) z (mem_wzs c3_xs mem_c3_xs z)
    rcases wz_c3 z with rfl | rfl | rfl | rfl <;>
      simpa [WithZero.map'_zero, WithZero.map'_coe, c3InvEquiv] using hm
/-- **L427–429**: Case 3.2 (`HyperF2Up4`) and Case 4.2 are isomorphic via `x ↦ x⁻¹`. -/
def case3_2_equiv_case4_2 : KrasnerEquiv HyperF2Up4
    (WithZeroGroupHyper C3 1 (tableOnePlus tF2Up4Alt)) :=
  WithZeroGroupHyper.equivOfMulEquiv c3InvEquiv (map_inv_table_eq (by decide))
/-- **L462–464**: Case 5 (`HyperKUp4`) and Case 6 are isomorphic via `x ↦ x⁻¹`. -/
def case5_equiv_case6 : KrasnerEquiv HyperKUp4
    (WithZeroGroupHyper C3 1 (tableOnePlus tKUp4Alt)) :=
  WithZeroGroupHyper.equivOfMulEquiv c3InvEquiv (map_inv_table_eq (by decide))
/-- **L522**: `𝕂^{↑^2 4}_→` (`HyperKUp24Arrow`) is isomorphic to `W(C₃, 1)`. -/
def hyperKUp24Arrow_equiv_weakHyperfieldWithInv : KrasnerEquiv HyperKUp24Arrow
    (WeakHyperfieldWithInv C3 1) :=
  (weakHyperfieldWithInvEquivWithZero c3_xs mem_c3_xs 1 tKUp24Arrow (by decide)).symm
/-- **Case 2 invalid contradiction (L388–390)**: `1 ⊞ 1 = {1, 0}`, `1 ⊞ a = {a²}` is invalid. -/
theorem case2_order4_invalid :
    ¬ ValidOnePlus (1 : C3) (tableOnePlus (c3Table true false false true)) := c3Invalid (by decide)
/-- **Case 3.1 invalid contradiction (L392–394)**: `1 ⊞ 1 = {a, 0}`, `1 ⊞ a = {1}` is invalid. -/
theorem case3_1_order4_invalid :
    ¬ ValidOnePlus (1 : C3) (tableOnePlus (c3Table false true false false)) := c3Invalid (by decide)
/-- **Case 4.1 invalid contradiction (L410–412)**: `1 ⊞ 1 = {a², 0}`, `1 ⊞ a = {a}` is invalid. -/
theorem case4_1_order4_invalid :
    ¬ ValidOnePlus (1 : C3) (tableOnePlus (c3Table false false true false)) := c3Invalid (by decide)

/-! #### Diagram 2 (L525–536): 12 Morphisms, Extensions, and Commutativity -/

private lemma tMem {G : Type*} {t : G → WithZero G → Bool} {g : G} {z : WithZero G}
    (h : t g z = true) : z ∈ tableOnePlus t g := (mem_tableOnePlus t g z).mpr h
private def c3H {t₁ t₂ : C3 → WithZero C3 → Bool}
    (hb : tableHomSubsetBool c3_xs (MonoidHom.id C3) t₁ t₂ = true := by decide) :
    HyperfieldHom (WithZeroGroupHyper C3 1 (tableOnePlus t₁))
      (WithZeroGroupHyper C3 1 (tableOnePlus t₂)) := mkIdHom c3_xs mem_c3_xs hb
private lemma c3E {t₁ t₂ : C3 → WithZero C3 → Bool}
    (hb : tableHomSubsetBool c3_xs (MonoidHom.id C3) t₁ t₂ = true := by decide) :
    IsWeakExtension (WithZeroGroupHyper C3 1 (tableOnePlus t₁))
      (WithZeroGroupHyper C3 1 (tableOnePlus t₂)) :=
  isWeakExtension_iff.mpr ⟨c3H hb, mkIdHom_inj c3_xs mem_c3_xs hb⟩
private lemma c3H_comp {t₁ t₂ t₃ t₄ : C3 → WithZero C3 → Bool} {h₁ h₂ h₃ h₄} :
    (c3H (t₁ := t₂) (t₂ := t₄) h₁).comp (c3H (t₁ := t₁) (t₂ := t₂) h₂) =
      (c3H (t₁ := t₃) (t₂ := t₄) h₃).comp (c3H (t₁ := t₁) (t₂ := t₃) h₄) := by
  ext x; simp [c3H, mkIdHom]
/-- Diagram 2 morphism `𝔽₂ → 𝔽₄`. -/
noncomputable def hom_f2_f4 : HyperfieldHom (DiscreteHyper (ZMod 2))
    (DiscreteHyper (GaloisField 2 2)) :=
  HyperfieldHom.ofUnitalKrasnerHom (algebraMap (ZMod 2) (GaloisField 2 2)).toUnitalKrasnerHom
/-- `𝔽₄` is a weak hyperfield extension of `𝔽₂`. -/
theorem isWeakExtension_f2_f4 : IsWeakExtension (DiscreteHyper (ZMod 2))
    (DiscreteHyper (GaloisField 2 2)) := isStrongExtension_f2_f4.isWeakExtension
/-- Diagram 2 morphism `𝔽₂ → (𝔽₂)^{↑^2 4}`. -/
def hom_f2_f2Up24 : HyperfieldHom (DiscreteHyper (ZMod 2)) HyperF2Up24 :=
  mkHomFromF2 (tMem (by decide))
/-- `(𝔽₂)^{↑^2 4}` is a weak hyperfield extension of `𝔽₂`. -/
theorem isWeakExtension_f2_hyperF2Up24 : IsWeakExtension (DiscreteHyper (ZMod 2)) HyperF2Up24 :=
  isWeakExtension_iff.mpr ⟨hom_f2_f2Up24, hom_f2_inj wz_ne hom_f2_f2Up24⟩
/-- Diagram 2 morphism `𝔽₄ → (𝔽₂)^{↑4}`. -/
noncomputable def hom_f4_f2Up4 : HyperfieldHom (DiscreteHyper (GaloisField 2 2)) HyperF2Up4 :=
  (c3H : HyperfieldHom HyperF4 HyperF2Up4).comp
    (homOfEquiv f4_equiv_withZero f4_equiv_withZero.map_one)
/-- `(𝔽₂)^{↑4}` is a weak hyperfield extension of `𝔽₄`. -/
theorem isWeakExtension_f4_hyperF2Up4 :
    IsWeakExtension (DiscreteHyper (GaloisField 2 2)) HyperF2Up4 :=
  isWeakExtension_iff.mpr ⟨hom_f4_f2Up4, fun _ _ hab ↦ by
    simp only [hom_f4_f2Up4, c3H, HyperfieldHom.comp_apply, homOfEquiv_apply] at hab
    exact f4_equiv_withZero.injective (mkIdHom_inj c3_xs mem_c3_xs _ hab)⟩
/-- **L429**: `(𝔽₂)^{↑4}` is a weak hyperfield extension of `𝔽₂`. -/
theorem isWeakExtension_f2_hyperF2Up4 : IsWeakExtension (DiscreteHyper (ZMod 2)) HyperF2Up4 :=
  isWeakExtension_iff.mpr ⟨mkHomFromF2 (tMem (by decide)), hom_f2_inj wz_ne _⟩
/-- Diagram 2 morphism `(𝔽₂)^{↑4} → 𝕂^{↑4}`. -/
def hom_f2Up4_kUp4 : HyperfieldHom HyperF2Up4 HyperKUp4 := c3H
/-- `𝕂^{↑4}` is a weak hyperfield extension of `(𝔽₂)^{↑4}`. -/
theorem isWeakExtension_hyperF2Up4_hyperKUp4 : IsWeakExtension HyperF2Up4 HyperKUp4 := c3E
/-- Diagram 2 morphism `(𝔽₂)^{↑4} → (𝔽₂)^{↑^2 4}_→`. -/
def hom_f2Up4_f2Up24Arrow : HyperfieldHom HyperF2Up4 HyperF2Up24Arrow := c3H
/-- `(𝔽₂)^{↑^2 4}_→` is a weak hyperfield extension of `(𝔽₂)^{↑4}`. -/
theorem isWeakExtension_hyperF2Up4_hyperF2Up24Arrow :
    IsWeakExtension HyperF2Up4 HyperF2Up24Arrow := c3E
/-- **L493 erratum witness**: `(𝔽₂)^{↑^2 4}` is NOT a weak hyperfield extension of `(𝔽₂)^{↑4}`. -/
theorem not_isWeakExtension_hyperF2Up4_hyperF2Up24 :
    ¬ IsWeakExtension HyperF2Up4 HyperF2Up24 := fun h ↦ by
  obtain ⟨f, _⟩ := isWeakExtension_iff.mp h
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp fun h0 ↦
    f.map_ne_zero (x := (⟨(c3_a : WithZero C3)⟩ : HyperF2Up4))
      (fun h1 ↦ WithZero.coe_ne_zero (congrArg WithZeroGroupHyper.val h1))
      (WithZeroGroupHyper.ext h0)
  have hfa : f ⟨(c3_a : WithZero C3)⟩ = ⟨(u : WithZero C3)⟩ := WithZeroGroupHyper.ext hu.symm
  have hm := f.mem_hadd_map ((WithZeroGroupHyper.mem_hadd_one_coe c3_a2 ⟨c3_a⟩).mpr
    (tMem (t := tF2Up4) (g := c3_a2) (z := c3_a) (by decide)))
  rw [show (⟨(c3_a2 : WithZero C3)⟩ : HyperF2Up4) = ⟨(c3_a : WithZero C3)⟩ * ⟨c3_a⟩ from
    WithZeroGroupHyper.ext (WithZero.coe_mul c3_a c3_a).symm, f.map_mul, f.map_one,
    hfa, show (⟨(u : WithZero C3)⟩ * ⟨(u : WithZero C3)⟩ : HyperF2Up24) =
      ⟨((u * u : C3) : WithZero C3)⟩ from WithZeroGroupHyper.ext (WithZero.coe_mul u u).symm,
    WithZeroGroupHyper.mem_hadd_one_coe, mem_tableOnePlus] at hm
  rcases c3_cases u with rfl | rfl | rfl <;> exact absurd hm (by decide)
/-- Diagram 2 morphism `(𝔽₂)^{↑^2 4} → (𝔽₂)^{↑^2 4}_→`. -/
def hom_f2Up24_f2Up24Arrow : HyperfieldHom HyperF2Up24 HyperF2Up24Arrow := c3H
/-- `(𝔽₂)^{↑^2 4}_→` is a weak hyperfield extension of `(𝔽₂)^{↑^2 4}` (L493). -/
theorem isWeakExtension_hyperF2Up24_hyperF2Up24Arrow :
    IsWeakExtension HyperF2Up24 HyperF2Up24Arrow := c3E
/-- Diagram 2 morphism `(𝔽₂)^{↑^2 4} → 𝕂^{↑^2 4}`. -/
def hom_f2Up24_kUp24 : HyperfieldHom HyperF2Up24 HyperKUp24 := c3H
/-- `𝕂^{↑^2 4}` is a weak hyperfield extension of `(𝔽₂)^{↑^2 4}`. -/
theorem isWeakExtension_hyperF2Up24_hyperKUp24 : IsWeakExtension HyperF2Up24 HyperKUp24 := c3E
/-- Diagram 2 morphism `(𝔽₂)^{↑^2 4}_→ → 𝕂^{↑^2 4}_→`. -/
def hom_f2Up24Arrow_kUp24Arrow : HyperfieldHom HyperF2Up24Arrow HyperKUp24Arrow := c3H
/-- `𝕂^{↑^2 4}_→` is a weak hyperfield extension of `(𝔽₂)^{↑^2 4}_→`. -/
theorem isWeakExtension_hyperF2Up24Arrow_hyperKUp24Arrow :
    IsWeakExtension HyperF2Up24Arrow HyperKUp24Arrow := c3E
/-- Diagram 2 morphism `𝕂 → 𝕂^{↑^2 4}`. -/
def hom_k2_kUp24 : HyperfieldHom KrasnerTwo HyperKUp24 :=
  mkHomFromK2 (tMem (by decide)) (tMem (by decide))
/-- `𝕂^{↑^2 4}` is a weak hyperfield extension of `𝕂`. -/
theorem isWeakExtension_krasnerTwo_hyperKUp24 : IsWeakExtension KrasnerTwo HyperKUp24 :=
  isWeakExtension_iff.mpr ⟨hom_k2_kUp24, hom_k2_inj wz_ne hom_k2_kUp24⟩
/-- Diagram 2 morphism `𝕂^{↑^2 4} → 𝕂^{↑^2 4}_→`. -/
def hom_kUp24_kUp24Arrow : HyperfieldHom HyperKUp24 HyperKUp24Arrow := c3H
/-- `𝕂^{↑^2 4}_→` is a weak hyperfield extension of `𝕂^{↑^2 4}` (L522). -/
theorem isWeakExtension_hyperKUp24_hyperKUp24Arrow :
    IsWeakExtension HyperKUp24 HyperKUp24Arrow := c3E
/-- Diagram 2 morphism `𝕂^{↑4} → 𝕂^{↑^2 4}_→`. -/
def hom_kUp4_kUp24Arrow : HyperfieldHom HyperKUp4 HyperKUp24Arrow := c3H
/-- `𝕂^{↑^2 4}_→` is a weak hyperfield extension of `𝕂^{↑4}`. -/
theorem isWeakExtension_hyperKUp4_hyperKUp24Arrow :
    IsWeakExtension HyperKUp4 HyperKUp24Arrow := c3E
/-- Additional extension noted in L464: `𝕂^{↑4}` is a weak hyperfield extension of `𝕂`. -/
theorem isWeakExtension_krasnerTwo_hyperKUp4 : IsWeakExtension KrasnerTwo HyperKUp4 :=
  isWeakExtension_iff.mpr ⟨mkHomFromK2 (tMem (by decide)) (tMem (by decide)), hom_k2_inj wz_ne _⟩
/-- **Diagram 2 left square**: `𝔽₂ → (𝔽₂)^{↑^2 4} → 𝕂^{↑^2 4}` equals `𝔽₂ → 𝕂 → 𝕂^{↑^2 4}`. -/
theorem diagram2_left_square :
    hom_f2Up24_kUp24.comp hom_f2_f2Up24 = hom_k2_kUp24.comp f2ToKrasnerTwo := hom_from_f2_eq _ _
/-- **Diagram 2 middle-right square**: `(𝔽₂)^{↑^2 4} → (𝔽₂)^{↑^2 4}_→ → 𝕂^{↑^2 4}_→`. -/
theorem diagram2_right_square : hom_f2Up24Arrow_kUp24Arrow.comp hom_f2Up24_f2Up24Arrow =
    hom_kUp24_kUp24Arrow.comp hom_f2Up24_kUp24 := c3H_comp
/-- **Diagram 2 right diamond**: `(𝔽₂)^{↑4} → (𝔽₂)^{↑^2 4}_→ → 𝕂^{↑^2 4}_→`. -/
theorem diagram2_right_diamond : hom_f2Up24Arrow_kUp24Arrow.comp hom_f2Up4_f2Up24Arrow =
    hom_kUp4_kUp24Arrow.comp hom_f2Up4_kUp4 := c3H_comp
/-- **Diagram 2 top pentagon**: `𝔽₂ → 𝔽₄ → (𝔽₂)^{↑4} → (𝔽₂)^{↑^2 4}_→`. -/
theorem diagram2_top_pentagon : hom_f2Up4_f2Up24Arrow.comp (hom_f4_f2Up4.comp hom_f2_f4) =
    hom_f2Up24_f2Up24Arrow.comp hom_f2_f2Up24 := hom_from_f2_eq _ _

private lemma validOnePlus_c3_eq_c3Table (op : C3 → Set (WithZero C3)) (hv : ValidOnePlus 1 op) :
    ∃ b1 b2 b3 b4 : Bool, op = tableOnePlus (c3Table b1 b2 b3 b4) := by
  let M (x y : C3) : Prop := (y : WithZero C3) ∈ op x
  let mb (x y : C3) : Bool := @decide (M x y) (Classical.propDecidable _)
  have hmb {x y} : mb x y = true ↔ M x y :=
    eq_iff_iff.mp (@decide_eq_true_eq (M x y) (Classical.propDecidable _))
  refine ⟨mb 1 1, mb 1 c3_a, mb 1 c3_a2, mb c3_a c3_a2, ?_⟩
  have hc {x y x' y' : C3} (h : M x y) (hx : x⁻¹ = x' := by decide)
      (hy : x⁻¹ * y = y' := by decide) : M x' y' := hx ▸ hy ▸ hv.comm x y h
  have hr {x y x' y' : C3} (h : M x y) (hx : x * y⁻¹ = x' := by decide)
      (hy : y⁻¹ = y' := by decide) : M x' y' := hx ▸ hy ▸ (by simpa [M] using hv.rev x y h)
  have haa : M c3_a c3_a ↔ M 1 c3_a2 := ⟨hr, hr⟩
  have h1a : M c3_a 1 ↔ M 1 c3_a :=
    ⟨fun h ↦ hr (hc (x' := c3_a2) (y' := c3_a2) h), fun h ↦ hc (hr (x' := c3_a2) (y' := c3_a2) h)⟩
  have h1a2 : M c3_a2 1 ↔ M 1 c3_a2 := ⟨fun h ↦ haa.mp (hc h), fun h ↦ hc (haa.mpr h)⟩
  have haa2 : M c3_a2 c3_a ↔ M c3_a c3_a2 := ⟨hc, hc⟩
  have ha2a2 : M c3_a2 c3_a2 ↔ M 1 c3_a := ⟨fun h ↦ h1a.mp (hc h), fun h ↦ hc (h1a.mpr h)⟩
  simp only [M, WithZero.coe_one] at h1a haa h1a2 haa2 ha2a2 hmb
  ext g z; rw [mem_tableOnePlus]; rcases c3_cases g with rfl | rfl | rfl <;>
    rcases wz_c3 z with rfl | rfl | rfl | rfl <;>
    simp [hv.zero_mem_iff, c3Table, c3_ne, hmb, h1a, haa, h1a2, haa2, ha2a2]
/-- Specification tables for the `7` isomorphism classes of order `4`. -/
@[expose] def c3RepTables : Fin 7 → (C3 → WithZero C3 → Bool)
  | 0 => tF4 | 1 => tF2Up4 | 2 => tKUp4 | 3 => tF2Up24
  | 4 => tF2Up24Arrow | 5 => tKUp24 | 6 => tKUp24Arrow
/-- Canonical representative family of the `7` isomorphism classes of order `4`. -/
abbrev order4Reps (i : Fin 7) : Type := WithZeroGroupHyper C3 1 (tableOnePlus (c3RepTables i))
private lemma c3RepTables_valid (i : Fin 7) : ValidOnePlus (1 : C3)
    (tableOnePlus (c3RepTables i)) := by fin_cases i <;> exact c3Valid (by decide)
/-- **Proposition `\ref{F4}` (Pairwise non-isomorphism)**: `7` representatives are distinct. -/
theorem order4_pairwise_noniso :
    ∀ i j : Fin 7, i ≠ j → IsEmpty (KrasnerEquiv (order4Reps i) (order4Reps j)) := by
  have hL {a b : Fin 7} (h : a < b) : IsEmpty (KrasnerEquiv (order4Reps a) (order4Reps b)) :=
    isEmpty_krasnerEquiv_of_autTableIsoBool_false c3_xs zmod3AutMaps mem_zmod3AutMaps rfl rfl
      (c3RepTables_valid a) (c3RepTables_valid b) ((by decide : ∀ x y : Fin 7, x < y →
        autTableIsoBool c3_xs zmod3AutMaps 1 1 (c3RepTables x) (c3RepTables y) = false) a b h)
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h; exacts [hL h, ⟨fun e ↦ (hL h).false e.symm⟩]
/-- **Proposition `\ref{F4}` (Exhaustiveness)**: every order-4 hyperfield matches `order4Reps i`. -/
theorem krasnerEquiv_order_four (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 4) : ∃ i : Fin 7, Nonempty (KrasnerEquiv K (order4Reps i)) := by
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  have hneg1 : (1 : K) = -1 := by_contra fun hne ↦ by
    have hodd := odd_card_of_one_ne_neg_one hne; rw [hcard] at hodd; exact absurd hodd (by decide)
  obtain ⟨φ⟩ := commGroup_card_three_equiv (G := Kˣ) (by have := card_units_add_one K; omega)
  let e₁ := equivWithZeroGroupHyper K φ; have hv₀ := validOnePlus_inducedOnePlus K φ
  have h0mem : (0 : WithZero C3) ∈ inducedOnePlus K φ 1 := by
    change (0 : WithZeroGroupHyper C3 (negOneImg K φ) (inducedOnePlus K φ)).val ∈
      inducedOnePlus K φ 1
    rw [← WithZeroGroupHyper.mem_hadd_one_coe,
      show (⟨((1 : C3) : WithZero C3)⟩ : WithZeroGroupHyper C3 (negOneImg K φ)
        (inducedOnePlus K φ)) = 1 from WithZeroGroupHyper.ext WithZero.coe_one,
      ← e₁.map_one, ← e₁.image_hadd 1 1]
    exact ⟨0, by simp [← hneg1], e₁.map_zero⟩
  have hv : ValidOnePlus (1 : C3) (inducedOnePlus K φ) :=
    ((hv₀.zero_mem_iff 1).mp h0mem).symm ▸ hv₀
  obtain ⟨b1, b2, b3, b4, hop⟩ := validOnePlus_c3_eq_c3Table (inducedOnePlus K φ) hv
  have hmem := (c3Table_valid_iff b1 b2 b3 b4).mp
    (validTableBool_of_validOnePlus c3_xs mem_c3_xs (hop ▸ hv))
  let b := e₁.trans (equivOfOpEq (e₂ := 1) hop)
  simp only [c3ValidTuples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨0, ⟨b⟩⟩
  · exact ⟨1, ⟨b⟩⟩
  · exact ⟨1, ⟨b.trans case3_2_equiv_case4_2.symm⟩⟩
  · exact ⟨2, ⟨b⟩⟩
  · exact ⟨2, ⟨b.trans case5_equiv_case6.symm⟩⟩
  · exact ⟨3, ⟨b⟩⟩
  · exact ⟨4, ⟨b⟩⟩
  · exact ⟨5, ⟨b⟩⟩
  · exact ⟨6, ⟨b⟩⟩
/-- Explicit named-carrier form of `krasnerEquiv_order_four` (`𝔽₄` plus the 6 non-field classes). -/
theorem krasnerEquiv_order_four_cases (K : Type*) [Fintype K] [KrasnerHyperfield K]
    (hcard : Fintype.card K = 4) : Nonempty (KrasnerEquiv K (DiscreteHyper (GaloisField 2 2))) ∨
      Nonempty (KrasnerEquiv K HyperF2Up4) ∨ Nonempty (KrasnerEquiv K HyperKUp4) ∨
      Nonempty (KrasnerEquiv K HyperF2Up24) ∨ Nonempty (KrasnerEquiv K HyperF2Up24Arrow) ∨
      Nonempty (KrasnerEquiv K HyperKUp24) ∨ Nonempty (KrasnerEquiv K HyperKUp24Arrow) := by
  obtain ⟨i, ⟨e⟩⟩ := krasnerEquiv_order_four K hcard
  fin_cases i <;> [exact .inl ⟨e.trans f4_equiv_withZero.symm⟩; exact .inr (.inl ⟨e⟩);
    exact .inr (.inr (.inl ⟨e⟩)); exact .inr (.inr (.inr (.inl ⟨e⟩))); exact .inr (.inr (.inr
    (.inr (.inl ⟨e⟩)))); exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e⟩))))); exact .inr (.inr (.inr
    (.inr (.inr (.inr ⟨e⟩)))))]
/-- **Proposition `\ref{F4}` (Counting)**: on any type of cardinality `4`, there are `7` classes. -/
theorem quotient_card_order_four (α : Type*) [Fintype α] (hcard : Fintype.card α = 4) :
    Nat.card (Quotient (krasnerEquivSetoid α)) = 7 :=
  @quotient_card_eq_of_classification α _ 7 4 hcard order4Reps (fun _ ↦ inferInstance)
    (fun i ↦ WithZeroGroupHyper.krasnerHyperfield rfl (c3RepTables_valid i))
    (fun _ ↦ by simp) order4_pairwise_noniso fun s ↦ @krasnerEquiv_order_four α _ s hcard
end OrderFour

end Papers.arxiv_2004_07241
end
