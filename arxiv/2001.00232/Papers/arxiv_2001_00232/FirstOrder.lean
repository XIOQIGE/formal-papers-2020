module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "A Characterization
   Result for Non-Distributive Logics", arXiv:2001.00232v1, https://arxiv.org/abs/2001.00232.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00232.Defs
public import PaperLib.ModelTheory.MultiSorted.Defs
public import PaperLib.ModelTheory.MultiSorted.Syntax
public import PaperLib.ModelTheory.MultiSorted.Compactness
public import PaperLib.ModelTheory.ManySorted.Unification.Syntax

import PaperLib.ModelTheory.ManySorted.Unification.Recovery
import Mathlib.ModelTheory.Skolem
import Mathlib.Basic.Countable.Small
import Mathlib.Basic.Countable.Basic

/-!
# Sorted First-Order Language, Compactness, and Standard Translation

Formalizes Section 4.1–4.2 of Chrysafis Hartonas, *A Characterization Result for Non-Distributive
Logics* (`arXiv:2001.00232v1`): the two-sorted relational language `sortedLang τ` on
`FirstOrder.MSLanguage Sort2`, the bijection between `SortedModel.{u} τ` and
`(sortedLang τ).MSStructure M`, sort-reduction and compactness (Theorem 4.1), Downward
Löwenheim–Skolem universe invariance, and the standard translation `stdTrans` (Table 4) with
semantic preservation (Proposition 4.2).
-/

public section

namespace Papers.arxiv_2001_00232

open FirstOrder
open scoped FirstOrder FirstOrder.MSLanguage

variable {τ : SimilarityType}

/-! ### Two-Sorted First-Order Language `sortedLang τ` -/

/-- Relation symbols of `sortedLang τ`: incidence `I`, accessibility `R_idx`, and unary
valuation predicates `P_i` (sort `1`) and `Q_i` (sort `∂`). -/
inductive SortedRel (τ : SimilarityType) : (n : ℕ) → (Fin n → Sort2) → Type
  /-- Polarity incidence predicate `I` of sorting type `(1, ∂)`. -/
  | inc : SortedRel τ 2 ![Sort2.one, Sort2.partial_]
  /-- Accessibility predicate `R_idx` of arity `(τ.dist idx).arity + 1`. -/
  | opRel (idx : Fin τ.numOps) :
      SortedRel τ ((τ.dist idx).arity + 1)
        (Fin.cons (α := fun _ ↦ Sort2) (τ.dist idx).outSort (τ.dist idx).argSort)
  /-- Unary valuation predicate (`P_i` at sort `1`, `Q_i` at sort `∂`). -/
  | prop (s : Sort2) (i : ℕ) : SortedRel τ 1 ![s]

/-- The canonical two-sorted relational first-order language `ℒ¹_{s,τ}` on `Sort2`. -/
abbrev sortedLang (τ : SimilarityType) : MSLanguage.{0, 0, 0} Sort2 where
  Functions _ _ _ := PEmpty
  Relations := SortedRel τ

/-- `sortedLang τ` has no function symbols of any signature. -/
theorem isRelational_sortedLang (τ : SimilarityType) : (sortedLang τ).IsRelational :=
  fun _ _ _ ↦ ⟨PEmpty.elim⟩

private def sortedRelCode {n : ℕ} {σ : Fin n → Sort2} :
    SortedRel τ n σ → Unit ⊕ Fin τ.numOps ⊕ Sort2 × ℕ
  | .inc => .inl ()
  | .opRel idx => .inr (.inl idx)
  | .prop s i => .inr (.inr (s, i))

private lemma sortedRelCode_sigma_injective (τ : SimilarityType) :
    Function.Injective (fun p : Σ (n : ℕ) (σ : Fin n → Sort2), SortedRel τ n σ ↦
      sortedRelCode p.2.2) := by
  rintro ⟨_, _, R₁⟩ ⟨_, _, R₂⟩ h
  cases R₁ <;> cases R₂ <;>
    simp only [sortedRelCode, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

private def unifySortsSymbolCode :
    (sortedLang τ).unifySorts.Symbols → Sort2 ⊕ Unit ⊕ Fin τ.numOps ⊕ Sort2 × ℕ
  | .inl ⟨_, f⟩ | .inr ⟨_, .funGraph f⟩ => PEmpty.elim f
  | .inr ⟨_, .sortPred s⟩ => .inl s
  | .inr ⟨_, .rel R⟩ => .inr (sortedRelCode R)

private lemma unifySortsSymbolCode_injective (τ : SimilarityType) :
    Function.Injective (unifySortsSymbolCode (τ := τ)) := by
  rintro (⟨_, f⟩ | ⟨_, r₁⟩) (⟨_, g⟩ | ⟨_, r₂⟩) h
  · exact PEmpty.elim f
  · exact PEmpty.elim f
  · exact PEmpty.elim g
  cases r₁ with
  | funGraph f => exact PEmpty.elim f
  | sortPred s₁ =>
    cases r₂ with
    | sortPred s₂ => simp only [unifySortsSymbolCode, Sum.inl.injEq] at h; subst h; rfl
    | rel _ => simp [unifySortsSymbolCode] at h
    | funGraph f => exact PEmpty.elim f
  | rel R₁ =>
    cases r₂ with
    | sortPred _ => simp [unifySortsSymbolCode] at h
    | funGraph f => exact PEmpty.elim f
    | rel R₂ =>
      simp only [unifySortsSymbolCode, Sum.inr.injEq] at h
      have hp : (⟨_, _, R₁⟩ : Σ (n : ℕ) (σ : Fin n → Sort2), SortedRel τ n σ) = ⟨_, _, R₂⟩ :=
        sortedRelCode_sigma_injective τ h
      cases hp; rfl

/-- The unified single-sorted language `(sortedLang τ).unifySorts` has countably many symbols. -/
instance instCountableUnifySortsSymbols (τ : SimilarityType) :
    Countable (sortedLang τ).unifySorts.Symbols :=
  Function.Injective.countable (unifySortsSymbolCode_injective τ)

/-! ### Exact Bijection Between `SortedModel` and `(sortedLang τ).MSStructure` -/

private abbrev s2ToFun.{u} {M : Sort2 → Type u} :
    ∀ {s : Sort2}, (match s with | .one => M .one | .partial_ => M .partial_) → M s
  | .one, x | .partial_, x => x
private abbrev s2OfFun.{u} {M : Sort2 → Type u} :
    ∀ {s : Sort2}, M s → (match s with | .one => M .one | .partial_ => M .partial_)
  | .one, x | .partial_, x => x
private lemma s2ToFun_polarity.{u} {P : Polarity.{u}} :
    ∀ {s : Sort2} (x : P.carrier s), s2ToFun (M := P.carrier) x = x
  | .one, _ | .partial_, _ => rfl

namespace SortedModel

/-- Canonical `(sortedLang τ)`-structure on `M.frame.toPolarity.carrier` associated to `M`. -/
@[instance_reducible]
def toMSStructure.{u} (M : SortedModel.{u} τ) :
    (sortedLang τ).MSStructure M.frame.toPolarity.carrier where
  funMap {_ _ _} f := PEmpty.elim f
  relMap {_ _} R :=
    match R with
    | .inc => { v | M.frame.inc (v 0) (v 1) }
    | .opRel idx => { v | M.frame.rel idx (v 0) (fun j ↦ v j.succ) }
    | .prop .one i => { v | v 0 ∈ M.valOne i }
    | .prop .partial_ i => { v | v 0 ∈ M.valPartial i }

/-- Interpretation of `SortedRel.inc` in `M.toMSStructure`. -/
@[simp, grind =] lemma toMSStructure_relMap_inc.{u} (M : SortedModel.{u} τ)
    (v : ∀ i : Fin 2, M.frame.toPolarity.carrier (![Sort2.one, Sort2.partial_] i)) :
    v ∈ M.toMSStructure.relMap .inc ↔ M.frame.inc (v 0) (v 1) := by rfl
/-- Interpretation of `SortedRel.opRel idx` in `M.toMSStructure`. -/
@[simp, grind =] lemma toMSStructure_relMap_opRel.{u} (M : SortedModel.{u} τ) (idx : Fin τ.numOps)
    (v : ∀ i : Fin ((τ.dist idx).arity + 1),
      M.frame.toPolarity.carrier
        (Fin.cons (α := fun _ ↦ Sort2) (τ.dist idx).outSort (τ.dist idx).argSort i)) :
    v ∈ M.toMSStructure.relMap (.opRel idx) ↔ M.frame.rel idx (v 0) (fun j ↦ v j.succ) := by rfl
/-- Interpretation of `SortedRel.prop .one i` in `M.toMSStructure`. -/
@[simp, grind =] lemma toMSStructure_relMap_prop_one.{u} (M : SortedModel.{u} τ) (i : ℕ)
    (v : ∀ j : Fin 1, M.frame.toPolarity.carrier (![Sort2.one] j)) :
    v ∈ M.toMSStructure.relMap (.prop .one i) ↔ v 0 ∈ M.valOne i := by rfl
/-- Interpretation of `SortedRel.prop .partial_ i` in `M.toMSStructure`. -/
@[simp, grind =] lemma toMSStructure_relMap_prop_partial.{u} (M : SortedModel.{u} τ) (i : ℕ)
    (v : ∀ j : Fin 1, M.frame.toPolarity.carrier (![Sort2.partial_] j)) :
    v ∈ M.toMSStructure.relMap (.prop .partial_ i) ↔ v 0 ∈ M.valPartial i := by rfl

end SortedModel

/-- Recovers a `SortedModel.{u} τ` from a `(sortedLang τ)`-structure on `M : Sort2 → Type u`. -/
def ofMSStructure.{u} (M : Sort2 → Type u) [inst : (sortedLang τ).MSStructure M] :
    SortedModel.{u} τ where
  frame :=
    { A := M .one, B := M .partial_
      inc := fun a b ↦
        (Fin.cons (α := fun i : Fin 2 ↦ M (![Sort2.one, Sort2.partial_] i)) a
          (Fin.cons b fun i ↦ i.elim0)) ∈ inst.relMap SortedRel.inc
      rel := fun idx x ws ↦
        (Fin.cons (α := fun i ↦
            M (Fin.cons (α := fun _ ↦ Sort2) (τ.dist idx).outSort (τ.dist idx).argSort i))
          (s2ToFun (M := M) x) (fun j ↦ s2ToFun (M := M) (ws j))) ∈
          inst.relMap (SortedRel.opRel idx) }
  valOne := fun i ↦
    { a : M .one | (Fin.cons (α := fun j : Fin 1 ↦ M (![Sort2.one] j)) a fun j ↦ j.elim0) ∈
        inst.relMap (SortedRel.prop .one i) }
  valPartial := fun i ↦
    { b : M .partial_ |
        (Fin.cons (α := fun j : Fin 1 ↦ M (![Sort2.partial_] j)) b fun j ↦ j.elim0) ∈
        inst.relMap (SortedRel.prop .partial_ i) }

/-- First-sort carrier of `ofMSStructure M` is `M .one`. -/
lemma ofMSStructure_frame_A.{u} (M : Sort2 → Type u) [(sortedLang τ).MSStructure M] :
    (ofMSStructure (τ := τ) M).frame.A = M .one := by rfl
/-- Dual-sort carrier of `ofMSStructure M` is `M .partial_`. -/
lemma ofMSStructure_frame_B.{u} (M : Sort2 → Type u) [(sortedLang τ).MSStructure M] :
    (ofMSStructure (τ := τ) M).frame.B = M .partial_ := by rfl
/-- The sorted carrier family of `ofMSStructure M` equals `M`. -/
theorem ofMSStructure_toMSStructure_carrier.{u} (M : Sort2 → Type u)
    [(sortedLang τ).MSStructure M] : (ofMSStructure (τ := τ) M).frame.toPolarity.carrier = M := by
  funext s; cases s <;> rfl

/-- Canonical `(sortedLang τ)`-isomorphism between `(ofMSStructure M).toMSStructure` and `M`. -/
def ofMSStructureEquiv.{u} (M : Sort2 → Type u) [inst : (sortedLang τ).MSStructure M] :
    @MSLanguage.Equiv Sort2 (sortedLang τ)
      (ofMSStructure (τ := τ) M).frame.toPolarity.carrier M
      (ofMSStructure (τ := τ) M).toMSStructure inst :=
  let _ := (ofMSStructure (τ := τ) M).toMSStructure
  { toEquiv := fun s ↦
      { toFun := s2ToFun (M := M) (s := s), invFun := s2OfFun (M := M) (s := s)
        left_inv := fun _ ↦ by cases s <;> rfl, right_inv := fun _ ↦ by cases s <;> rfl }
    map_fun' := fun {_ _ _} f _ ↦ PEmpty.elim f
    map_rel' := fun {_ _} R x ↦ by
      cases R with
      | inc =>
        exact Iff.of_eq (congrArg (· ∈ inst.relMap .inc)
          (funext fun i ↦ Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0) i))
      | opRel idx =>
        exact Iff.of_eq (congrArg (· ∈ inst.relMap (.opRel idx))
          (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))
      | prop s i =>
        cases s <;> exact Iff.of_eq (congrArg (· ∈ inst.relMap (.prop _ i))
          (funext fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j)) }

private lemma eq_rec_pi_apply.{u} {α : Type*} {f g : α → Type u} (h : f = g)
    {ι : Type*} {σ : ι → α} (v : ∀ i, f (σ i)) (i : ι) :
    (h ▸ v : ∀ i, g (σ i)) i = cast (congrFun h (σ i)) (v i) := by subst h; rfl

private lemma msStructure_eq_of_carrier_eq.{u} {N₁ N₂ : Sort2 → Type u} (h : N₁ = N₂)
    (s₁ : (sortedLang τ).MSStructure N₁) (s₂ : (sortedLang τ).MSStructure N₂)
    (hrel : ∀ n σ (R : SortedRel τ n σ) (v : ∀ i, N₁ (σ i)),
      (h ▸ v) ∈ s₂.relMap R ↔ v ∈ s₁.relMap R) : h ▸ s₁ = s₂ := by
  subst h
  exact MSLanguage.MSStructure.ext (by funext _ _ _ f; exact PEmpty.elim f)
    (by funext n σ R; ext v; exact (hrel n σ R v).symm)

/-- Converting an `MSStructure` to a `SortedModel` and back recovers the original `MSStructure`
up to the canonical carrier equality `ofMSStructure_toMSStructure_carrier`. -/
theorem ofMSStructure_toMSStructure_eq.{u} (M : Sort2 → Type u)
    [inst : (sortedLang τ).MSStructure M] :
    ofMSStructure_toMSStructure_carrier (τ := τ) M ▸ (ofMSStructure (τ := τ) M).toMSStructure =
      inst := by
  refine msStructure_eq_of_carrier_eq (ofMSStructure_toMSStructure_carrier (τ := τ) M) _ _
    fun n σ R v ↦ ?_
  have hcast : (ofMSStructure_toMSStructure_carrier (τ := τ) M ▸ v : ∀ i, M (σ i)) =
      fun i ↦ s2ToFun (M := M) (v i) := by
    have hfun : ∀ (s : Sort2) (x : (ofMSStructure (τ := τ) M).frame.toPolarity.carrier s),
        cast (congrFun (ofMSStructure_toMSStructure_carrier (τ := τ) M) s) x =
          s2ToFun (M := M) x := fun s _ ↦ by cases s <;> rfl
    funext i; rw [eq_rec_pi_apply, hfun]
  rw [hcast]
  let _ := (ofMSStructure (τ := τ) M).toMSStructure
  exact (ofMSStructureEquiv (τ := τ) M).map_rel' R v

/-- Converting a `SortedModel` to an `MSStructure` and back recovers the exact `SortedModel`. -/
theorem ofMSStructure_toMSStructure.{u} (M : SortedModel.{u} τ) :
    @ofMSStructure τ M.frame.toPolarity.carrier M.toMSStructure = M := by
  rcases M with ⟨⟨⟨A, B, inc⟩, rel⟩, valOne, valPartial⟩
  let P : Polarity.{u} := ⟨A, B, inc⟩
  dsimp [ofMSStructure, SortedModel.toMSStructure]; congr 2; funext idx x ws
  exact congrArg₂ (rel idx) (s2ToFun_polarity (P := P) x)
    (funext fun j ↦ s2ToFun_polarity (P := P) (ws j))

private abbrev uliftDown.{v, u} {P : Polarity.{u}} :
    ∀ {s : Sort2}, (match s with | .one => ULift.{v} P.A | .partial_ => ULift.{v} P.B) → P.carrier s
  | .one, a | .partial_, a => a.down
private abbrev uliftUp.{v, u} {P : Polarity.{u}} :
    ∀ {s : Sort2}, P.carrier s → (match s with | .one => ULift.{v} P.A | .partial_ => ULift.{v} P.B)
  | .one, a | .partial_, a => ULift.up a
private lemma uliftDown_uliftUp.{v, u} {P : Polarity.{u}} :
    ∀ {s : Sort2} (x : P.carrier s), uliftDown.{v, u} (P := P) (uliftUp.{v, u} (P := P) x) = x
  | .one, _ | .partial_, _ => rfl
private lemma uliftUp_uliftDown.{v, u} {P : Polarity.{u}} :
    ∀ {s : Sort2} (x : (match s with | .one => ULift.{v} P.A | .partial_ => ULift.{v} P.B)),
      uliftUp.{v, u} (P := P) (uliftDown.{v, u} (P := P) x) = x
  | .one, ⟨_⟩ | .partial_, ⟨_⟩ => rfl

namespace SortedModel

/-- Universe lift of a sorted modal model `M : SortedModel.{u} τ` to `SortedModel.{max u v} τ`. -/
def ulift.{v, u} (M : SortedModel.{u} τ) : SortedModel.{max u v} τ where
  frame :=
    { A := ULift.{v} M.frame.A, B := ULift.{v} M.frame.B
      inc := fun a b ↦ M.frame.inc a.down b.down
      rel := fun idx x ws ↦ M.frame.rel idx (uliftDown.{v, u} (P := M.frame.toPolarity) x)
        (fun j ↦ uliftDown.{v, u} (P := M.frame.toPolarity) (ws j)) }
  valOne := fun i ↦ { a | a.down ∈ M.valOne i }
  valPartial := fun i ↦ { b | b.down ∈ M.valPartial i }

/-- Structure isomorphism between `M.toMSStructure` and `(M.ulift.{v}).toMSStructure`. -/
def uliftEquiv.{v, u} (M : SortedModel.{u} τ) :
    @MSLanguage.Equiv Sort2 (sortedLang τ)
      M.frame.toPolarity.carrier (M.ulift.{v}).frame.toPolarity.carrier
      M.toMSStructure (M.ulift.{v}).toMSStructure :=
  let _ := M.toMSStructure; let _ := (M.ulift.{v}).toMSStructure
  { toEquiv := fun s ↦
      { toFun := uliftUp.{v, u} (P := M.frame.toPolarity) (s := s)
        invFun := uliftDown.{v, u} (P := M.frame.toPolarity) (s := s)
        left_inv := fun x ↦ uliftDown_uliftUp.{v, u} (P := M.frame.toPolarity) x
        right_inv := fun x ↦ uliftUp_uliftDown.{v, u} (P := M.frame.toPolarity) x }
    map_fun' := fun {_ _ _} f _ ↦ PEmpty.elim f
    map_rel' := fun {_ _} R x ↦ by
      cases R with
      | inc => rfl
      | opRel idx =>
        exact Iff.of_eq (congrArg₂ (M.frame.rel idx)
          (uliftDown_uliftUp.{v, u} (P := M.frame.toPolarity) (x 0))
          (funext fun j ↦ uliftDown_uliftUp.{v, u} (P := M.frame.toPolarity) (x j.succ)))
      | prop s _ => cases s <;> rfl }

end SortedModel

/-! ### Unary Free-Variable Family `SingleVar`, Pointed Realization, and Formula Equivalence -/

/-- Unary sorted free-variable family having a single variable `.self` of sort `s`. -/
inductive SingleVar (s : Sort2) : Sort2 → Type
  /-- The unique free variable of sort `s`. -/
  | self : SingleVar s s

namespace SingleVar
/-- Sorted valuation assigning `x : M s` to `SingleVar.self`. -/
def val.{u} {M : Sort2 → Type u} {s : Sort2} (x : M s) : ∀ r : Sort2, SingleVar s r → M r
  | _, .self => x
/-- Evaluating `SingleVar.val x` at `.self` returns `x`. -/
@[simp, grind =] lemma val_self.{u} {M : Sort2 → Type u} {s : Sort2} (x : M s) :
    SingleVar.val x s .self = x := by rfl
/-- Canonical equivalence between valuations of `SingleVar s` in `M` and elements of `M s`. -/
def equivPi.{u} (M : Sort2 → Type u) (s : Sort2) : (∀ r, SingleVar s r → M r) ≃ M s where
  toFun v := v s .self
  invFun x := SingleVar.val x
  left_inv _ := funext fun _ ↦ funext fun w ↦ by cases w; rfl
  right_inv _ := rfl
/-- Forward evaluation of `SingleVar.equivPi`. -/
@[simp] lemma equivPi_apply.{u} (M : Sort2 → Type u) (s : Sort2) (v : ∀ r, SingleVar s r → M r) :
    equivPi M s v = v s .self := by rfl
/-- Inverse evaluation of `SingleVar.equivPi`. -/
@[simp] lemma equivPi_symm_apply.{u} (M : Sort2 → Type u) (s : Sort2) (x : M s) :
    (equivPi M s).symm x = SingleVar.val x := by rfl
end SingleVar

/-- Realization of a unary sorted first-order formula `Φ` at a point `x` of `M`. -/
def RealizeSingle.{u} (M : SortedModel.{u} τ) {s : Sort2}
    (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : M.frame.toPolarity.carrier s) : Prop :=
  @MSLanguage.MSFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
    M.toMSStructure (SingleVar s) Φ (SingleVar.val x)

section RealizeSingleAPI
universe u
variable (M : SortedModel.{u} τ) {s : Sort2}
  (Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)) (x : M.frame.toPolarity.carrier s)

/-- Definitional unfolding of `RealizeSingle`. -/
lemma realizeSingle_def : RealizeSingle M Φ x =
    @MSLanguage.MSFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
      M.toMSStructure (SingleVar s) Φ (SingleVar.val x) := by rfl
/-- Characterization of `RealizeSingle` via `MSBoundedFormula.Realize`. -/
lemma realizeSingle_iff : RealizeSingle M Φ x ↔
    @MSLanguage.MSBoundedFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
      M.toMSStructure (SingleVar s) [] Φ (SingleVar.val x) MSLanguage.BVar.elimNil := by rfl
/-- `RealizeSingle` of `⊥` is `False`. -/
@[simp, grind =] lemma realizeSingle_bot :
    RealizeSingle M (⊥ : (sortedLang τ).MSFormula (SingleVar s)) x ↔ False := by rfl
/-- `RealizeSingle` of `⊤` is `True`. -/
@[simp, grind =] lemma realizeSingle_top :
    RealizeSingle M (⊤ : (sortedLang τ).MSFormula (SingleVar s)) x ↔ True := by
  let _ := M.toMSStructure; exact MSLanguage.MSBoundedFormula.realize_top
/-- `RealizeSingle` commutes with negation `∼`. -/
@[simp, grind =] lemma realizeSingle_not : RealizeSingle M (∼Φ) x ↔ ¬ RealizeSingle M Φ x := by rfl
/-- `RealizeSingle` commutes with implication `⟹`. -/
@[simp, grind =] lemma realizeSingle_imp :
    RealizeSingle M (Φ ⟹ Ψ) x ↔ (RealizeSingle M Φ x → RealizeSingle M Ψ x) := by rfl
/-- `RealizeSingle` commutes with conjunction `⊓`. -/
@[simp, grind =] lemma realizeSingle_inf :
    RealizeSingle M (Φ ⊓ Ψ) x ↔ RealizeSingle M Φ x ∧ RealizeSingle M Ψ x := by
  let _ := M.toMSStructure; exact MSLanguage.MSBoundedFormula.realize_inf
/-- `RealizeSingle` commutes with disjunction `⊔`. -/
@[simp, grind =] lemma realizeSingle_sup :
    RealizeSingle M (Φ ⊔ Ψ) x ↔ RealizeSingle M Φ x ∨ RealizeSingle M Ψ x := by
  let _ := M.toMSStructure; exact MSLanguage.MSBoundedFormula.realize_sup
/-- `RealizeSingle` commutes with bi-implication `⇔`. -/
@[simp, grind =] lemma realizeSingle_iff_formula :
    RealizeSingle M (Φ ⇔ Ψ) x ↔ (RealizeSingle M Φ x ↔ RealizeSingle M Ψ x) := by
  let _ := M.toMSStructure; exact MSLanguage.MSBoundedFormula.realize_iff
end RealizeSingleAPI

private lemma realize_single_of_msEquiv.{w₁, w₂} {N₁ : Sort2 → Type w₁} {N₂ : Sort2 → Type w₂}
    [inst₁ : (sortedLang τ).MSStructure N₁] [inst₂ : (sortedLang τ).MSStructure N₂]
    (g : @MSLanguage.Equiv Sort2 (sortedLang τ) N₁ N₂ inst₁ inst₂) {s : Sort2}
    (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : N₁ s) :
    Φ.Realize (SingleVar.val (g s x)) ↔ Φ.Realize (SingleVar.val x) := by
  have h := g.realize_boundedFormula Φ (SingleVar.val x) MSLanguage.BVar.elimNil
  have hv : (fun r a ↦ g r (SingleVar.val x r a)) = SingleVar.val (g s x) := by
    funext _ a; cases a; rfl
  rw [hv, MSLanguage.BVar.eq_elimNil (fun ⦃r⦄ u ↦ g r (MSLanguage.BVar.elimNil u))] at h
  exact h

/-- Multi-sorted structure isomorphisms preserve and reflect `RealizeSingle`. -/
theorem realizeSingle_of_equiv.{u, v} {M : SortedModel.{u} τ} {N : SortedModel.{v} τ}
    (g : @MSLanguage.Equiv Sort2 (sortedLang τ)
      M.frame.toPolarity.carrier N.frame.toPolarity.carrier M.toMSStructure N.toMSStructure)
    {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s))
    (x : M.frame.toPolarity.carrier s) : RealizeSingle N Φ (g s x) ↔ RealizeSingle M Φ x := by
  let _ := M.toMSStructure; let _ := N.toMSStructure
  exact realize_single_of_msEquiv g Φ x

/-- Universe lifting preserves and reflects `RealizeSingle`. -/
theorem SortedModel.realizeSingle_ulift_iff.{v, u} (M : SortedModel.{u} τ) {s : Sort2}
    (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : M.frame.toPolarity.carrier s) :
    RealizeSingle (M.ulift.{v}) Φ (M.uliftEquiv.{v} s x) ↔ RealizeSingle M Φ x :=
  realizeSingle_of_equiv (M.uliftEquiv.{v}) Φ x

/-- Semantic equivalence of unary sorted first-order formulas across all models in universe `u`. -/
def FormulaEquiv.{u} {s : Sort2} (Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)) : Prop :=
  ∀ (M : SortedModel.{u} τ) (x : M.frame.toPolarity.carrier s),
    RealizeSingle M Φ x ↔ RealizeSingle M Ψ x

/-- Definitional unfolding of `FormulaEquiv`. -/
lemma formulaEquiv_def.{u} {s : Sort2} (Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)) :
    FormulaEquiv.{u} Φ Ψ =
      (∀ (M : SortedModel.{u} τ) (x : M.frame.toPolarity.carrier s),
        RealizeSingle M Φ x ↔ RealizeSingle M Ψ x) := by rfl
/-- Characterization of `FormulaEquiv`. -/
lemma formulaEquiv_iff.{u} {s : Sort2} {Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)} :
    FormulaEquiv.{u} Φ Ψ ↔
      ∀ (M : SortedModel.{u} τ) (x : M.frame.toPolarity.carrier s),
        RealizeSingle M Φ x ↔ RealizeSingle M Ψ x := by rfl
/-- Reflexivity of `FormulaEquiv`. -/
lemma FormulaEquiv.refl.{u} {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    FormulaEquiv.{u} Φ Φ := fun _ _ ↦ Iff.rfl
/-- Symmetry of `FormulaEquiv`. -/
lemma FormulaEquiv.symm.{u} {s : Sort2} {Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)}
    (h : FormulaEquiv.{u} Φ Ψ) : FormulaEquiv.{u} Ψ Φ := fun M x ↦ (h M x).symm
/-- Transitivity of `FormulaEquiv`. -/
lemma FormulaEquiv.trans.{u} {s : Sort2} {Φ Ψ Χ : (sortedLang τ).MSFormula (SingleVar s)}
    (h₁ : FormulaEquiv.{u} Φ Ψ) (h₂ : FormulaEquiv.{u} Ψ Χ) : FormulaEquiv.{u} Φ Χ :=
  fun M x ↦ (h₁ M x).trans (h₂ M x)

/-! ### Theorem 4.1 (Sort-Reduction and Compactness) and Universe Invariance -/

/-- Sort-reduction for two-sorted first-order logic over `Sort2` (`arXiv:2001.00232v1`, Theorem 4.1
part 1). -/
theorem sorted_sort_reduction.{u, v, w, z} {L : MSLanguage.{u, v, 0} Sort2} {M : Sort2 → Type w}
    [L.MSStructure M] {α : Sort2 → Type z} {Γ : List Sort2} (φ : L.MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, MSLanguage.BVar Γ s → M s) :
    φ.Realize v xs ↔
      @Language.BoundedFormula.Realize L.unifySorts (Σ s, M s)
        (MSLanguage.MSStructure.unifySorts L M) (Σ s, α s) Γ.length φ.unifySorts
        (fun p ↦ ⟨p.1, v p.1 p.2⟩)
        (fun i ↦ ⟨(MSLanguage.BVar.finRevToSigma Γ i).1,
          xs (MSLanguage.BVar.finRevToSigma Γ i).2⟩) :=
  MSLanguage.MSBoundedFormula.realize_unifySorts_iff φ v xs

private lemma realize_unifySorts_single.{w} {N : Sort2 → Type w} [(sortedLang τ).MSStructure N]
    {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : N s) :
    Φ.Realize (SingleVar.val x) ↔
      @Language.Formula.Realize (sortedLang τ).unifySorts (Σ r, N r)
        (MSLanguage.MSStructure.unifySorts (sortedLang τ) N)
        (Σ r, SingleVar s r) Φ.unifySorts (fun _ ↦ ⟨s, x⟩) := by
  rw [MSLanguage.MSFormula.realize_iff, sorted_sort_reduction]
  have hv : (fun p : Σ r, SingleVar s r ↦ (⟨p.1, SingleVar.val x p.1 p.2⟩ : Σ r, N r)) =
      fun _ ↦ ⟨s, x⟩ := by funext ⟨_, w⟩; cases w; rfl
  rw [hv]
  exact Language.Formula.boundedFormula_realize_eq_realize
    (L := (sortedLang τ).unifySorts) (M := Σ r, N r) Φ.unifySorts (fun _ ↦ ⟨s, x⟩) _

/-- Sort-reduction specialized to a unary formula `Φ` and a pointed `SortedModel`. -/
theorem sortedModel_sort_reduction.{u} (M : SortedModel.{u} τ) {s : Sort2}
    (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : M.frame.toPolarity.carrier s) :
    RealizeSingle M Φ x ↔
      @Language.Formula.Realize (sortedLang τ).unifySorts (Σ r, M.frame.toPolarity.carrier r)
        (@MSLanguage.MSStructure.unifySorts Sort2 (sortedLang τ) M.frame.toPolarity.carrier
          M.toMSStructure)
        (Σ r, SingleVar s r) Φ.unifySorts (fun _ ↦ ⟨s, x⟩) := by
  let _ := M.toMSStructure; exact realize_unifySorts_single Φ x

/-- Multi-sorted compactness theorem for any two-sorted first-order language over `Sort2`
(`arXiv:2001.00232v1`, Theorem 4.1 part 2). -/
theorem sorted_compactness.{u, v} {L : MSLanguage.{u, v, 0} Sort2} {T : L.MSTheory} :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable :=
  MSLanguage.MSTheory.isSatisfiable_iff_isFinitelySatisfiable

/-- Compactness for `sortedLang τ` stated directly on `SortedModel.{0} τ`. -/
theorem sortedModel_compactness {T : (sortedLang τ).MSTheory} :
    (∃ M : SortedModel.{0} τ,
        @MSLanguage.MSTheory.Models Sort2 (sortedLang τ) M.frame.toPolarity.carrier
          M.toMSStructure T) ↔
      ∀ T₀ : Finset (sortedLang τ).MSSentence, (T₀ : Set (sortedLang τ).MSSentence) ⊆ T →
        ∃ M : SortedModel.{0} τ,
          @MSLanguage.MSTheory.Models Sort2 (sortedLang τ) M.frame.toPolarity.carrier
            M.toMSStructure (T₀ : Set (sortedLang τ).MSSentence) := by
  have hbridge : ∀ U : (sortedLang τ).MSTheory,
      (∃ M : SortedModel.{0} τ,
          @MSLanguage.MSTheory.Models Sort2 (sortedLang τ) M.frame.toPolarity.carrier
            M.toMSStructure U) ↔ U.IsSatisfiable := fun U ↦
    ⟨fun ⟨M, hM⟩ ↦ ⟨M.frame.toPolarity.carrier, M.toMSStructure, hM⟩,
      fun ⟨N, instN, hN⟩ ↦ ⟨@ofMSStructure τ N instN, fun φ hφ ↦ by
        let _ := (@ofMSStructure τ N instN).toMSStructure
        exact (@ofMSStructureEquiv τ N instN).realize_sentence φ |>.mpr (hN φ hφ)⟩⟩
  rw [hbridge T, sorted_compactness]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ (hbridge _).symm

/-- Downward Löwenheim–Skolem universe reduction for pointed `SortedModel`s: any unary
`sortedLang τ`-formula realized in some universe `u` is realized in `Type 0`. -/
theorem exists_sortedModel_type0_of_realizeSingle.{u} {s : Sort2}
    {Φ : (sortedLang τ).MSFormula (SingleVar s)} (M : SortedModel.{u} τ)
    (x : M.frame.toPolarity.carrier s) (hx : RealizeSingle M Φ x) :
    ∃ (M₀ : SortedModel.{0} τ) (x₀ : M₀.frame.toPolarity.carrier s), RealizeSingle M₀ Φ x₀ := by
  let L := sortedLang τ; let L₀ := L.unifySorts; let L₁ := L₀.withConstants Unit
  let W : Type u := Σ r : Sort2, M.frame.toPolarity.carrier r
  let _ : L.MSStructure M.frame.toPolarity.carrier := M.toMSStructure
  let instL₀W : L₀.Structure W := MSLanguage.MSStructure.unifySorts L M.frame.toPolarity.carrier
  let instCW : (Language.constantsOn Unit).Structure W :=
    Language.constantsOn.structure (fun _ : Unit ↦ (⟨s, x⟩ : W))
  let instL₁W : L₁.Structure W :=
    @Language.sumStructure L₀ (Language.constantsOn Unit) W instL₀W instCW
  obtain ⟨S, hsmall⟩ := @Language.exists_small_elementarySubstructure L₁ W instL₁W
  have hmem : (⟨s, x⟩ : W) ∈ (S : Set W) :=
    S.toSubstructure.fun_mem (L₀.con ()) Fin.elim0 (fun i ↦ i.elim0)
  let w₀ : S := ⟨⟨s, x⟩, hmem⟩
  let instL₀S : L₀.Structure S :=
    { funMap := fun e _ ↦ PEmpty.elim e
      RelMap := fun sym a ↦ @Language.Structure.RelMap L₀ W instL₀W _ sym (Subtype.val ∘ a) }
  have hS : @MSLanguage.IsSortTyped Sort2 L S instL₀S :=
    ⟨fun w ↦ ⟨w.1.1, rfl, fun _ hs' ↦ hs'.symm⟩,
      fun R a ha i ↦ (MSLanguage.isSortTyped_unifySorts L M.frame.toPolarity.carrier).2.1 R
        (Subtype.val ∘ a) ha i, fun f ↦ PEmpty.elim f⟩
  have hΦS : @Language.Formula.Realize L₀ S instL₀S (Σ r, SingleVar s r) Φ.unifySorts
      (fun _ ↦ w₀) := by
    let _ := instL₁W
    have hW₁ : Language.Formula.Realize ((L₀.lhomWithConstants Unit).onFormula Φ.unifySorts)
        (Subtype.val ∘ fun _ : Σ r, SingleVar s r ↦ w₀) := by
      let _ := instL₀W
      have _ : (L₀.lhomWithConstants Unit).IsExpansionOn W :=
        @Language.LHom.sumInl_isExpansionOn L₀ (Language.constantsOn Unit) W instL₀W instCW
      exact ((L₀.lhomWithConstants Unit).realize_onFormula Φ.unifySorts).mpr
        ((sortedModel_sort_reduction M Φ x).mp hx)
    have hS₁ := (S.subtype.map_formula ((L₀.lhomWithConstants Unit).onFormula Φ.unifySorts)
      (fun _ ↦ w₀)).mp hW₁
    let _ := instL₀S
    have _ : (L₀.lhomWithConstants Unit).IsExpansionOn S :=
      ⟨fun e _ ↦ PEmpty.elim e, fun _ _ ↦ rfl⟩
    exact ((L₀.lhomWithConstants Unit).realize_onFormula Φ.unifySorts).mp hS₁
  let instRec : L.MSStructure (@MSLanguage.RecoverSort Sort2 L S instL₀S) := hS.recoverMSStructure
  let xRec : @MSLanguage.RecoverSort Sort2 L S instL₀S s := ⟨w₀, rfl⟩
  have hΦRec : @MSLanguage.MSFormula.Realize Sort2 L _ instRec (SingleVar s) Φ
      (SingleVar.val xRec) := by
    let _ := instRec
    refine (realize_unifySorts_single Φ xRec).mpr ?_
    let _ := instL₀S; let _ := @MSLanguage.MSStructure.unifySorts Sort2 L _ instRec
    exact (Language.StrongHomClass.realize_formula hS.recoverUnifyEquiv Φ.unifySorts
      (v := fun _ ↦ (⟨s, xRec⟩ : Σ r, @MSLanguage.RecoverSort Sort2 L S instL₀S r))).mp hΦS
  have _ : ∀ r : Sort2, Small.{0} (@MSLanguage.RecoverSort Sort2 L S instL₀S r) := fun r ↦ by
    have _ : Small.{0} S := hsmall
    rw [MSLanguage.recoverSort_def]; exact small_subtype (α := S) _
  let N₀ : Sort2 → Type 0 := fun r ↦ Shrink.{0} (@MSLanguage.RecoverSort Sort2 L S instL₀S r)
  let eShrink : ∀ r : Sort2, @MSLanguage.RecoverSort Sort2 L S instL₀S r ≃ N₀ r :=
    fun r ↦ equivShrink.{0} _
  let instN₀ : L.MSStructure N₀ := @MSLanguage.Equiv.inducedStructure Sort2 L _ N₀ instRec eShrink
  let eqShrink := @MSLanguage.Equiv.ofEquiv Sort2 L _ N₀ instRec eShrink
  let M₀ : SortedModel.{0} τ := @ofMSStructure τ N₀ instN₀
  let eqM₀ := @ofMSStructureEquiv τ N₀ instN₀
  let _ := M₀.toMSStructure; let _ := instRec; let _ := instN₀
  exact ⟨M₀, eqM₀.symm s (eShrink s xRec),
    (realize_single_of_msEquiv eqM₀.symm Φ (eShrink s xRec)).mpr
      ((realize_single_of_msEquiv eqShrink Φ xRec).mpr hΦRec)⟩

/-- Semantic equivalence of unary `sortedLang τ`-formulas is universe-invariant. -/
theorem formulaEquiv_univ_iff.{u} {s : Sort2} {Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)} :
    FormulaEquiv.{u} Φ Ψ ↔ FormulaEquiv.{0} Φ Ψ := by
  refine ⟨fun h M₀ x₀ ↦ ?_, fun h₀ M x ↦ ?_⟩
  · simpa only [SortedModel.realizeSingle_ulift_iff] using h (M₀.ulift.{u}) (M₀.uliftEquiv.{u} s x₀)
  · by_contra hne
    have hneg : RealizeSingle M (∼(Φ ⇔ Ψ)) x := by
      simpa only [realizeSingle_not, realizeSingle_iff_formula] using hne
    obtain ⟨M₀, x₀, hM₀⟩ := exists_sortedModel_type0_of_realizeSingle M x hneg
    simp only [realizeSingle_not, realizeSingle_iff_formula] at hM₀
    exact hM₀ (h₀ M₀ x₀)

/-! ### Standard Translation `stdTrans` (Table 4) and Proposition 4.2 -/

private def prependSorts : (n : ℕ) → (Fin n → Sort2) → List Sort2 → List Sort2
  | 0, _, Γ => Γ
  | n + 1, σ, Γ => σ 0 :: prependSorts n (fun j ↦ σ j.succ) Γ
private def shiftBVar : ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2} {r : Sort2},
    MSLanguage.BVar Γ r → MSLanguage.BVar (prependSorts n σ Γ) r
  | 0, _, _, _, u => u
  | _ + 1, _, _, _, u => .succ (shiftBVar u)
private def argBVar : ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2} (j : Fin n),
    MSLanguage.BVar (prependSorts n σ Γ) (σ j)
  | 0, _, _, j => j.elim0
  | _ + 1, _, _, j => Fin.cases .zero (fun k ↦ .succ (argBVar k)) j
private def exMany {α : Sort2 → Type} : ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2},
    (sortedLang τ).MSBoundedFormula α (prependSorts n σ Γ) → (sortedLang τ).MSBoundedFormula α Γ
  | 0, _, _, ψ => ψ
  | _ + 1, σ, _, ψ => exMany (ψ.ex (σ 0))
private def consMany.{u} {N : Sort2 → Type u} : ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2},
    (∀ j : Fin n, N (σ j)) → (∀ ⦃r⦄, MSLanguage.BVar Γ r → N r) →
      ∀ ⦃r⦄, MSLanguage.BVar (prependSorts n σ Γ) r → N r
  | 0, _, _, _, xs => xs
  | _ + 1, _, _, ws, xs => MSLanguage.BVar.cons (ws 0) (consMany (fun j ↦ ws j.succ) xs)
private lemma consMany_shiftBVar.{u} {N : Sort2 → Type u} :
    ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2} (ws : ∀ j : Fin n, N (σ j))
      (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → N r) {r : Sort2} (u : MSLanguage.BVar Γ r),
      consMany ws xs (shiftBVar u) = xs u
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ws, xs, _, u => consMany_shiftBVar (fun j ↦ ws j.succ) xs u
private lemma consMany_argBVar.{u} {N : Sort2 → Type u} :
    ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2} (ws : ∀ j : Fin n, N (σ j))
      (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → N r) (j : Fin n), consMany ws xs (argBVar j) = ws j
  | 0, _, _, _, _, j => j.elim0
  | _ + 1, _, _, ws, xs, j => Fin.cases rfl (fun k ↦ consMany_argBVar (fun i ↦ ws i.succ) xs k) j
private def conjFin {α : Sort2 → Type} {Γ : List Sort2} :
    ∀ {n : ℕ}, (Fin n → (sortedLang τ).MSBoundedFormula α Γ) → (sortedLang τ).MSBoundedFormula α Γ
  | 0, _ => ⊤
  | _ + 1, ψs => ψs 0 ⊓ conjFin (fun j ↦ ψs j.succ)

private lemma realize_exMany.{u} {N : Sort2 → Type u} [(sortedLang τ).MSStructure N]
    {α : Sort2 → Type} : ∀ {n : ℕ} {σ : Fin n → Sort2} {Γ : List Sort2}
      (ψ : (sortedLang τ).MSBoundedFormula α (prependSorts n σ Γ))
      (v : ∀ r, α r → N r) (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → N r),
      (exMany ψ).Realize v xs ↔ ∃ ws : ∀ j : Fin n, N (σ j), ψ.Realize v (consMany ws xs)
  | 0, _, _, _, _, _ => ⟨fun h ↦ ⟨fun j ↦ j.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | n + 1, σ, Γ, ψ, v, xs => by
    have ih := realize_exMany (N := N) (n := n) (σ := fun j ↦ σ j.succ) (Γ := Γ) (ψ.ex (σ 0)) v xs
    change (exMany (n := n) (σ := fun j ↦ σ j.succ) (ψ.ex (σ 0))).Realize v xs ↔ _
    rw [ih]
    refine ⟨fun ⟨ws', h⟩ ↦ ?_, fun ⟨ws, h⟩ ↦
      ⟨fun j ↦ ws j.succ, MSLanguage.MSBoundedFormula.realize_ex.mpr ⟨ws 0, h⟩⟩⟩
    obtain ⟨w₀, hw₀⟩ := MSLanguage.MSBoundedFormula.realize_ex.mp h
    exact ⟨Fin.cons w₀ ws', hw₀⟩

private lemma realize_conjFin.{u} {N : Sort2 → Type u} [(sortedLang τ).MSStructure N]
    {α : Sort2 → Type} {Γ : List Sort2} :
    ∀ {n : ℕ} (ψs : Fin n → (sortedLang τ).MSBoundedFormula α Γ)
      (v : ∀ r, α r → N r) (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → N r),
      (conjFin ψs).Realize v xs ↔ ∀ j : Fin n, (ψs j).Realize v xs
  | 0, _, _, _ => by simp [conjFin]
  | n + 1, ψs, v, xs => by
    simp only [conjFin, MSLanguage.MSBoundedFormula.realize_inf,
      realize_conjFin (N := N) (n := n) (fun j ↦ ψs j.succ) v xs]
    exact ⟨fun ⟨h0, hs⟩ j ↦ Fin.cases h0 hs j, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

private lemma realize_relabel_shift.{u} {N : Sort2 → Type u} [(sortedLang τ).MSStructure N]
    {α : Sort2 → Type} {Γ Δ : List Sort2} {s : Sort2}
    (f : ∀ ⦃r⦄, MSLanguage.BVar Γ r → MSLanguage.BVar Δ r)
    (t : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) s)
    (v : ∀ r, α r → N r) (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → N r)
    (ys : ∀ ⦃r⦄, MSLanguage.BVar Δ r → N r)
    (hf : ∀ ⦃r⦄ (u : MSLanguage.BVar Γ r), ys (f u) = xs u) :
    (t.relabel fun ⦃r⦄ ↦ Sum.map id (@f r)).realize (fun r ↦ Sum.elim (v r) (@ys r)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  rw [MSLanguage.MSTerm.realize_relabel]
  congr 1; funext r x; cases x with
  | inl _ => rfl
  | inr u => exact hf u

private def stdTransCore {α : Sort2 → Type} : {s : Sort2} → ModalFormula τ s →
    ∀ {Γ : List Sort2}, (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) s →
      (sortedLang τ).MSBoundedFormula α Γ
  | _, .var s i, _, t =>
    .rel (.prop s i)
      (Fin.cons (α := fun j : Fin 1 ↦ (sortedLang τ).MSTerm _ (![s] j)) t fun j ↦ j.elim0)
  | _, .neg φ, _, t => ∼(stdTransCore φ t)
  | _, .imp φ ψ, _, t => (stdTransCore φ t).imp (stdTransCore ψ t)
  | _, .box (s := .one) β, _, t =>
    let t' := t.relabel fun ⦃_⦄ ↦ Sum.map id MSLanguage.BVar.succ
    let relI := MSLanguage.MSBoundedFormula.rel (L := sortedLang τ) SortedRel.inc
      (Fin.cons (α := fun i : Fin 2 ↦ (sortedLang τ).MSTerm _ (![.one, .partial_] i))
        t' (Fin.cons (.var (.inr .zero)) fun i ↦ i.elim0))
    (relI.imp (stdTransCore β (.var (.inr .zero)))).all .partial_
  | _, .box (s := .partial_) α', _, t =>
    let t' := t.relabel fun ⦃_⦄ ↦ Sum.map id MSLanguage.BVar.succ
    let relI := MSLanguage.MSBoundedFormula.rel (L := sortedLang τ) SortedRel.inc
      (Fin.cons (α := fun i : Fin 2 ↦ (sortedLang τ).MSTerm _ (![.one, .partial_] i))
        (.var (.inr .zero)) (Fin.cons t' fun i ↦ i.elim0))
    (relI.imp (stdTransCore α' (.var (.inr .zero)))).all .one
  | _, .dia idx args, _, t =>
    let n := (τ.dist idx).arity; let σ := (τ.dist idx).argSort
    let t' := t.relabel fun ⦃_⦄ ↦ Sum.map id (shiftBVar (n := n) (σ := σ))
    let relR := MSLanguage.MSBoundedFormula.rel (L := sortedLang τ) (SortedRel.opRel idx)
      (Fin.cons
        (α := fun i ↦
          (sortedLang τ).MSTerm _ (Fin.cons (α := fun _ ↦ Sort2) (τ.dist idx).outSort σ i))
        t' (fun j ↦ .var (.inr (argBVar j))))
    exMany (relR ⊓ conjFin (fun j ↦ stdTransCore (args j) (.var (.inr (argBVar j)))))

/-- Auxiliary standard translation of `φ : ModalFormula τ s` at term `t` in context `(α, Γ)`. -/
def stdTransAux {α : Sort2 → Type} {Γ : List Sort2} {s : Sort2}
    (t : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) s)
    (φ : ModalFormula τ s) : (sortedLang τ).MSBoundedFormula α Γ := stdTransCore φ t

/-- Standard translation `ST_u(φ)` (sort `1`) and `ST_v(φ)` (sort `∂`) mapping sorted modal
formulas into unary two-sorted first-order formulas (Table 4). -/
def stdTrans (τ : SimilarityType) {s : Sort2} (φ : ModalFormula τ s) :
    (sortedLang τ).MSFormula (SingleVar s) := stdTransAux (.var (.inl .self)) φ

/-- Definitional unfolding of `stdTrans`. -/
lemma stdTrans_def (τ : SimilarityType) {s : Sort2} (φ : ModalFormula τ s) :
    stdTrans τ φ = stdTransAux (.var (.inl .self)) φ := by rfl
/-- `stdTrans` commutes with negation. -/
@[simp] lemma stdTrans_neg (τ : SimilarityType) {s : Sort2} (φ : ModalFormula τ s) :
    stdTrans τ (.neg φ) = ∼(stdTrans τ φ) := by rfl
/-- `stdTrans` commutes with implication. -/
@[simp] lemma stdTrans_imp (τ : SimilarityType) {s : Sort2} (φ ψ : ModalFormula τ s) :
    stdTrans τ (.imp φ ψ) = (stdTrans τ φ) ⟹ (stdTrans τ ψ) := by rfl

/-- Semantic preservation for `stdTransAux` at any term `t` and variable assignments `(v, xs)`. -/
theorem realize_stdTransAux_iff.{u} (M : SortedModel.{u} τ) {α : Sort2 → Type} {Γ : List Sort2}
    {s : Sort2} (t : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) s)
    (φ : ModalFormula τ s) (v : ∀ r, α r → M.frame.toPolarity.carrier r)
    (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → M.frame.toPolarity.carrier r) :
    @MSLanguage.MSBoundedFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
      M.toMSStructure α Γ (stdTransAux t φ) v xs ↔
      M.Sat (@MSLanguage.MSTerm.realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
        M.toMSStructure _ (fun r ↦ Sum.elim (v r) (@xs r)) s t) φ := by
  let _ := M.toMSStructure
  dsimp only [stdTransAux]
  induction φ generalizing Γ with
  | var s i => cases s <;> simp only [SortedModel.sat_var_one, SortedModel.sat_var_partial] <;> rfl
  | neg φ ih =>
    simp only [stdTransCore, MSLanguage.MSBoundedFormula.realize_not, SortedModel.sat_neg, ih]
  | imp φ ψ ih₁ ih₂ =>
    simp only [stdTransCore, MSLanguage.MSBoundedFormula.realize_imp, SortedModel.sat_imp, ih₁, ih₂]
  | @box s φ ih =>
    cases s with
    | one =>
      simp only [stdTransCore, MSLanguage.MSBoundedFormula.realize_all,
        MSLanguage.MSBoundedFormula.realize_imp, SortedModel.sat_box_one]
      exact forall_congr' fun b ↦ imp_congr
        (Iff.of_eq (congrArg₂ M.frame.inc (realize_relabel_shift (fun ⦃_⦄ ↦ MSLanguage.BVar.succ)
          t v xs (MSLanguage.BVar.cons b xs) (fun _ _ ↦ rfl)) rfl))
        (ih (.var (.inr .zero)) (MSLanguage.BVar.cons b xs))
    | partial_ =>
      simp only [stdTransCore, MSLanguage.MSBoundedFormula.realize_all,
        MSLanguage.MSBoundedFormula.realize_imp, SortedModel.sat_box_partial]
      exact forall_congr' fun a ↦ imp_congr
        (Iff.of_eq (congrArg₂ M.frame.inc rfl (realize_relabel_shift
          (fun ⦃_⦄ ↦ MSLanguage.BVar.succ) t v xs (MSLanguage.BVar.cons a xs) (fun _ _ ↦ rfl))))
        (ih (.var (.inr .zero)) (MSLanguage.BVar.cons a xs))
  | dia idx args ih =>
    simp only [stdTransCore, realize_exMany, MSLanguage.MSBoundedFormula.realize_inf,
      realize_conjFin, SortedModel.sat_dia]
    refine exists_congr fun ws ↦ and_congr
      (Iff.of_eq (congrArg₂ (M.frame.rel idx)
        (realize_relabel_shift (fun ⦃_⦄ ↦ shiftBVar (n := (τ.dist idx).arity)
          (σ := (τ.dist idx).argSort)) t v xs (consMany ws xs)
          (fun _ u ↦ consMany_shiftBVar ws xs u))
        (funext fun j ↦ consMany_argBVar ws xs j)))
      (forall_congr' fun j ↦ by
        simpa only [MSLanguage.MSTerm.realize_var, Sum.elim_inr, consMany_argBVar] using
          ih j (.var (.inr (argBVar j))) (consMany ws xs))

/-- Semantic preservation of the standard translation (`arXiv:2001.00232v1`, Proposition 4.2):
a pointed sorted model satisfies `φ` iff it realizes `stdTrans τ φ` at `x`. -/
theorem realize_stdTrans_iff.{u} (M : SortedModel.{u} τ) {s : Sort2} (φ : ModalFormula τ s)
    (x : M.frame.toPolarity.carrier s) : RealizeSingle M (stdTrans τ φ) x ↔ M.Sat x φ := by
  let _ := M.toMSStructure
  simpa only [realizeSingle_iff, stdTrans_def, MSLanguage.MSTerm.realize_var, Sum.elim_inl,
    SingleVar.val_self] using
    realize_stdTransAux_iff M (α := SingleVar s) (.var (.inl .self)) φ
      (SingleVar.val x) MSLanguage.BVar.elimNil

/-- Universe lifting preserves and reflects sorted modal satisfaction. -/
theorem SortedModel.sat_ulift_iff.{v, u} (M : SortedModel.{u} τ) {s : Sort2}
    (x : M.frame.toPolarity.carrier s) (φ : ModalFormula τ s) :
    (M.ulift.{v}).Sat (M.uliftEquiv.{v} s x) φ ↔ M.Sat x φ := by
  rw [← realize_stdTrans_iff, ← realize_stdTrans_iff, SortedModel.realizeSingle_ulift_iff]

/-- Semantic equivalence of sorted modal formulas coincides with first-order equivalence of their
standard translations. -/
theorem modalSemEquiv_iff_stdTrans_formulaEquiv.{u} {s : Sort2} {φ ψ : ModalFormula τ s} :
    ModalFormula.SemEquiv.{u} φ ψ ↔ FormulaEquiv.{u} (stdTrans τ φ) (stdTrans τ ψ) := by
  rw [ModalFormula.semEquiv_iff, formulaEquiv_iff]
  exact forall_congr' fun M ↦ forall_congr' fun x ↦
    iff_congr (realize_stdTrans_iff M φ x).symm (realize_stdTrans_iff M ψ x).symm

/-- Semantic equivalence of sorted modal formulas is universe-invariant. -/
theorem modalSemEquiv_univ_iff.{u} {s : Sort2} {φ ψ : ModalFormula τ s} :
    ModalFormula.SemEquiv.{u} φ ψ ↔ ModalFormula.SemEquiv.{0} φ ψ := by
  rw [modalSemEquiv_iff_stdTrans_formulaEquiv, modalSemEquiv_iff_stdTrans_formulaEquiv,
    formulaEquiv_univ_iff]

end Papers.arxiv_2001_00232
