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
public import Papers.arxiv_2001_00232.FirstOrder
public import Papers.arxiv_2001_00232.ModalTranslation
public import Papers.arxiv_2001_00232.Bisimulation

import PaperLib.ModelTheory.MultiSorted.WithConstants
import Mathlib.Data.Finset.Basic

/-!
# Van Benthem Characterization for Sorted Modal and Non-Distributive Logics

This module establishes the main characterization results of Chrysafis Hartonas, *A
Characterization Result for Non-Distributive Logics* (`arXiv:2001.00232v1`, Section 5.2):
the van Benthem characterization for two-sorted residuated modal logic, first-order formula
stability (proving the equivalence of the Introduction and Section 5.2 syntactic formulations),
and the van Benthem characterization for the logics of normal lattice expansions, together with
intended-domain non-vacuity and hypothesis-independence witnesses.

## Main declarations

- `sorted_van_benthem`: a unary sorted first-order formula `Φ` of sort `1` or `∂` is equivalent to
  the standard translation `stdTrans τ φ` of a sorted modal formula `φ` if and only if `Φ` is
  invariant under sorted model bisimulations (Theorem 5.5).
- `stabilizeFormula`, `stabilizeFormulaPrenex`, `stabilizeFormula_equiv_prenex`,
  `IsStableFormula`, `isStableFormula_iff_prenex`: first-order stability
  `Φ(u) ≡ ∀^∂ v (I(u, v) → ∃^1 z (I(z, v) ∧ Φ(z)))`, proved equivalent to the prenex formulation
  `∀^∂ v ∃^1 z (I(u, v) → I(z, v) ∧ Φ(z))` (Section 1 & Definition 5.6).
- `stdTransBullet`, `stdTransCirc`: combined standard translations `ST^•_π(φ) = ST_u(T^•_π(φ))`
  and `ST^∘_π(φ) = ST_v(T^∘_π(φ))` of normal lattice expansion formulas into sorted FOL.
- `van_benthem_characterization`, `van_benthem_characterization_default`,
  `van_benthem_characterization_partial`: van Benthem characterization for logics of normal
  lattice expansions of similarity type `τ` (Theorem 5.7 and its dual sort-`∂`
  counterpart).
- `exists_nontrivial_stable_bisimulationInvariant`,
  `not_isStableFormula_stdTrans_var_one`, `exists_stable_not_bisimulationInvariant`:
  intended-domain non-vacuity and sharpness witnesses showing joint satisfiability and
  independence of bisimulation invariance and stability.

## Source correspondence

- `main.tex` (`arXiv:2001.00232v1`):
  - Section 5.2, Theorem 5.5 (lines 703–710): `sorted_van_benthem` (building on bidirectional
    atomic harmony in `Bisimulation.lean`).
  - Section 1 (line 174) & Section 5.2, Definition 5.6 (lines 714–716): `stabilizeFormula`,
    `stabilizeFormulaPrenex`, `stabilizeFormula_equiv_prenex`, `IsStableFormula`,
    `isStableFormula_iff_prenex`.
  - Section 5.2, Theorem 5.7 (lines 718–725): `van_benthem_characterization`,
    `van_benthem_characterization_default`, `van_benthem_characterization_partial`.
-/

public section

namespace Papers.arxiv_2001_00232

open FirstOrder
open scoped FirstOrder.MSLanguage

universe u

variable {τ : SimilarityType}

/-! ### Theorem 5.5: Sorted van Benthem Characterization -/

/-- **Sorted van Benthem Characterization** (Theorem 5.5): a unary sorted first-order
formula `Φ` of sort `s ∈ {1, ∂}` is equivalent to the standard translation `stdTrans τ φ` of some
sorted modal formula `φ : ModalFormula τ s` if and only if `Φ` is bisimulation invariant. -/
theorem sorted_van_benthem {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    (∃ φ : ModalFormula τ s, FormulaEquiv.{u} Φ (stdTrans τ φ)) ↔
      IsBisimulationInvariant.{u} Φ := by
  constructor
  · rintro ⟨φ, heq⟩
    exact IsBisimulationInvariant.of_formulaEquiv heq (isBisimulationInvariant_stdTrans φ)
  · intro hinv
    classical
    let L := sortedLang τ
    let σΦ : L[[SingleVar s]].MSSentence := MSLanguage.MSSentence.constantsVarsEquiv.symm Φ
    let toSent : ModalFormula τ s → L[[SingleVar s]].MSSentence :=
      fun φ ↦ MSLanguage.MSSentence.constantsVarsEquiv.symm (stdTrans τ φ)
    let T : L[[SingleVar s]].MSTheory :=
      insert (∼σΦ) (toSent '' modalConseq.{u} Φ)
    have hunsat : ¬ T.IsSatisfiable := by
      rintro ⟨N₀, inst₀, hN₀⟩
      let strL : L.MSStructure N₀ := (L.lhomWithConstants (SingleVar s)).reduct N₀
      let y₀ : N₀ s :=
        @MSLanguage.constantMap Sort2 L[[SingleVar s]] N₀ inst₀ s (MSLanguage.con .self)
      have hstr :
          @MSLanguage.MSStructure.withConstants Sort2 L N₀ strL (SingleVar s) (SingleVar.val y₀) =
            inst₀ := by
        have hvy : SingleVar.val y₀ =
            fun r (w : SingleVar s r) ↦
              @MSLanguage.constantMap Sort2 L[[SingleVar s]] N₀ inst₀ r (MSLanguage.con w) := by
          funext _ w; cases w; rw [SingleVar.val_self]
        rw [hvy]; exact MSLanguage.MSStructure.withConstants_constantMap inst₀
      let M₀ : SortedModel.{0} τ := @ofMSStructure τ N₀ strL
      let _ := strL; let _ := M₀.toMSStructure
      let eqM₀ := @ofMSStructureEquiv τ N₀ strL
      let x₀ : M₀.frame.toPolarity.carrier s := eqM₀.symm s y₀
      have hreal : ∀ ψ : L.MSFormula (SingleVar s),
          @MSLanguage.MSSentence.Realize Sort2 L[[SingleVar s]] N₀ inst₀
            (MSLanguage.MSSentence.constantsVarsEquiv.symm ψ) ↔ RealizeSingle M₀ ψ x₀ := by
        intro ψ
        have h1 := @MSLanguage.MSSentence.realize_constantsVarsEquiv Sort2 L (SingleVar s) N₀
          strL (SingleVar.val y₀) (MSLanguage.MSSentence.constantsVarsEquiv.symm ψ)
        rw [show MSLanguage.MSSentence.constantsVarsEquiv
            (MSLanguage.MSSentence.constantsVarsEquiv.symm ψ) = ψ from
            _root_.Equiv.apply_symm_apply _ _] at h1
        have h1' : @MSLanguage.MSSentence.Realize Sort2 L[[SingleVar s]] N₀ inst₀
            (MSLanguage.MSSentence.constantsVarsEquiv.symm ψ) ↔ ψ.Realize (SingleVar.val y₀) := by
          rw [← hstr]; exact h1.symm
        have h2 := eqM₀.symm.realize_boundedFormula ψ (SingleVar.val y₀) MSLanguage.BVar.elimNil
        have hv2 : (fun r w ↦ eqM₀.symm r (SingleVar.val y₀ r w)) = SingleVar.val x₀ := by
          funext _ w; cases w; rw [SingleVar.val_self, SingleVar.val_self]
        rw [hv2,
          MSLanguage.BVar.eq_elimNil (fun ⦃r⦄ u ↦ eqM₀.symm r (MSLanguage.BVar.elimNil u))] at h2
        exact h1'.trans (h2.symm.trans (realizeSingle_iff M₀ ψ x₀).symm)
      have hnotΦ0 : ¬ RealizeSingle M₀ Φ x₀ := by
        have h := hN₀ (∼σΦ) (Set.mem_insert _ _)
        rw [MSLanguage.MSSentence.realize_not] at h
        exact fun hΦ ↦ h ((hreal Φ).mpr hΦ)
      let M : SortedModel.{u} τ := M₀.ulift.{u, 0}
      let x : M.frame.toPolarity.carrier s := M₀.uliftEquiv.{u, 0} s x₀
      have hconseq : ∀ φ ∈ modalConseq.{u} Φ, M.Sat x φ := by
        intro φ hφ
        have hsent := hN₀ (toSent φ) (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩)
        have h0 : RealizeSingle M₀ (stdTrans τ φ) x₀ := (hreal (stdTrans τ φ)).mp hsent
        have hu : RealizeSingle M (stdTrans τ φ) x :=
          (SortedModel.realizeSingle_ulift_iff M₀ (stdTrans τ φ) x₀).mpr h0
        exact (realize_stdTrans_iff M φ x).mp hu
      have hΦu : RealizeSingle M Φ x :=
        realizeSingle_of_modalConseq_of_bisimulationInvariant hinv M x hconseq
      exact hnotΦ0 ((SortedModel.realizeSingle_ulift_iff M₀ Φ x₀).mp hΦu)
    have hnotfin : ¬ T.IsFinitelySatisfiable := by
      rwa [← sorted_compactness]
    rw [MSLanguage.MSTheory.isFinitelySatisfiable_iff] at hnotfin
    push Not at hnotfin
    rcases hnotfin with ⟨T₀, hT₀sub, hT₀unsat⟩
    let S₀ : Finset L[[SingleVar s]].MSSentence := T₀.erase (∼σΦ)
    have hS₀ : ∀ ξ ∈ S₀, ∃ φ ∈ modalConseq.{u} Φ, toSent φ = ξ := by
      intro ξ hξ
      have hmem := hT₀sub (Finset.mem_of_mem_erase hξ)
      rcases Set.mem_insert_iff.mp hmem with hne | ⟨φ, hφ, rfl⟩
      · exact False.elim ((Finset.ne_of_mem_erase hξ) hne)
      · exact ⟨φ, hφ, rfl⟩
    let l : List (ModalFormula τ s) :=
      S₀.attach.toList.map fun p ↦ (hS₀ p.1 p.2).choose
    have hl_mem : ∀ φ ∈ l, φ ∈ modalConseq.{u} Φ := by
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨p, _, rfl⟩
      exact (hS₀ p.1 p.2).choose_spec.1
    let η : ModalFormula τ s := ModalFormula.listAnd l
    refine ⟨η, ?_⟩
    rw [formulaEquiv_univ_iff.{u}, formulaEquiv_iff]
    intro M x
    constructor
    · intro hΦ
      rw [realize_stdTrans_iff, SortedModel.sat_listAnd]
      intro φ hφ
      have h0 : φ ∈ modalConseq.{0} Φ := by
        rw [← modalConseq_univ_eq.{u} Φ]; exact hl_mem φ hφ
      exact (mem_modalConseq.mp h0) M x hΦ
    · intro hη
      by_contra hnotΦ
      apply hT₀unsat
      let instC : L[[SingleVar s]].MSStructure M.frame.toPolarity.carrier :=
        @MSLanguage.MSStructure.withConstants Sort2 L M.frame.toPolarity.carrier
          M.toMSStructure (SingleVar s) (SingleVar.val x)
      refine ⟨M.frame.toPolarity.carrier, instC, fun ξ hξ ↦ ?_⟩
      by_cases hEq : ξ = ∼σΦ
      · subst hEq
        rw [MSLanguage.MSSentence.realize_not]
        intro hsat
        have h1 := (@MSLanguage.MSSentence.realize_constantsVarsEquiv Sort2 L (SingleVar s)
          M.frame.toPolarity.carrier M.toMSStructure (SingleVar.val x) σΦ).mpr hsat
        rw [show MSLanguage.MSSentence.constantsVarsEquiv σΦ = Φ from
          _root_.Equiv.apply_symm_apply _ _] at h1
        exact hnotΦ ((realizeSingle_iff M Φ x).mpr h1)
      · have hmemS₀ : ξ ∈ S₀ := Finset.mem_erase.mpr ⟨hEq, hξ⟩
        let φ : ModalFormula τ s := (hS₀ ξ hmemS₀).choose
        have hφ_eq : toSent φ = ξ := (hS₀ ξ hmemS₀).choose_spec.2
        have hφ_l : φ ∈ l := by
          rw [List.mem_map]
          exact ⟨⟨ξ, hmemS₀⟩, Finset.mem_toList.mpr (Finset.mem_attach S₀ ⟨ξ, hmemS₀⟩), rfl⟩
        have hsat_φ : M.Sat x φ := by
          have hη' := (realize_stdTrans_iff M η x).mp hη
          rw [SortedModel.sat_listAnd] at hη'
          exact hη' φ hφ_l
        have hreal_φ : RealizeSingle M (stdTrans τ φ) x :=
          (realize_stdTrans_iff M φ x).mpr hsat_φ
        rw [← hφ_eq]
        have hconv := @MSLanguage.MSSentence.realize_constantsVarsEquiv Sort2 L (SingleVar s)
          M.frame.toPolarity.carrier M.toMSStructure (SingleVar.val x) (toSent φ)
        rw [show MSLanguage.MSSentence.constantsVarsEquiv (toSent φ) = stdTrans τ φ from
          _root_.Equiv.apply_symm_apply _ _] at hconv
        exact hconv.mp ((realizeSingle_iff M (stdTrans τ φ) x).mp hreal_φ)

/-! ### Definition 5.6: Stability of Sorted First-Order Formulas -/

private def liftSingleToBVar0_fn {s r : Sort2} {Γ : List Sort2}
    (x : SingleVar s r) : SingleVar s r ⊕ MSLanguage.BVar (s :: Γ) r :=
  match x with
  | .self => .inr .zero

private def liftSingleToBVar0 {s : Sort2} {Γ : List Sort2}
    (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    (sortedLang τ).MSBoundedFormula (SingleVar s) (s :: Γ) :=
  Φ.mapVars fun {_} x ↦
    match x with
    | .inl v => liftSingleToBVar0_fn v
    | .inr v => nomatch v

private lemma realize_liftSingleToBVar0 {s : Sort2} {Γ : List Sort2}
    (M : SortedModel.{u} τ) (Φ : (sortedLang τ).MSFormula (SingleVar s))
    (x y : M.frame.toPolarity.carrier s)
    (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → M.frame.toPolarity.carrier r) :
    @MSLanguage.MSBoundedFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
      M.toMSStructure (SingleVar s) (s :: Γ) (liftSingleToBVar0 Φ)
      (SingleVar.val x) (MSLanguage.BVar.cons y xs) ↔ RealizeSingle M Φ y := by
  let _ := M.toMSStructure
  rw [liftSingleToBVar0, MSLanguage.MSBoundedFormula.realize_mapVars, realizeSingle_iff]
  have hv : (fun r (a : SingleVar s r) ↦
      Sum.elim (SingleVar.val x r) (@MSLanguage.BVar.cons Sort2 _ s Γ y xs r)
        (liftSingleToBVar0_fn (Γ := Γ) a)) = SingleVar.val y := by
    funext r v; cases v; rw [SingleVar.val_self]; rfl
  have hxs : (fun ⦃r⦄ (u : MSLanguage.BVar [] r) ↦
      Sum.elim (SingleVar.val x r) (@MSLanguage.BVar.cons Sort2 _ s Γ y xs r)
        (match (Sum.inr u : SingleVar s r ⊕ MSLanguage.BVar [] r) with
        | .inl v => liftSingleToBVar0_fn v
        | .inr v => nomatch v)) = MSLanguage.BVar.elimNil := by
    funext r v; nomatch v
  exact Iff.of_eq (by dsimp only; rw [hv, hxs])

private def incRel {α : Sort2 → Type} {Γ : List Sort2}
    (t₁ : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) .one)
    (t₂ : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) .partial_) :
    (sortedLang τ).MSBoundedFormula α Γ :=
  MSLanguage.MSBoundedFormula.rel SortedRel.inc
    (Fin.cons (α := fun i : Fin 2 ↦ (sortedLang τ).MSTerm _ (![.one, .partial_] i))
      t₁ (Fin.cons t₂ fun i ↦ i.elim0))

private lemma realize_incRel (M : SortedModel.{u} τ) {α : Sort2 → Type} {Γ : List Sort2}
    (t₁ : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) .one)
    (t₂ : (sortedLang τ).MSTerm (fun r ↦ α r ⊕ MSLanguage.BVar Γ r) .partial_)
    (v : ∀ r, α r → M.frame.toPolarity.carrier r)
    (xs : ∀ ⦃r⦄, MSLanguage.BVar Γ r → M.frame.toPolarity.carrier r) :
    @MSLanguage.MSBoundedFormula.Realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
      M.toMSStructure α Γ (incRel t₁ t₂) v xs ↔
      M.frame.inc
        (@MSLanguage.MSTerm.realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
          M.toMSStructure _ (fun r ↦ Sum.elim (v r) (@xs r)) .one t₁)
        (@MSLanguage.MSTerm.realize Sort2 (sortedLang τ) M.frame.toPolarity.carrier
          M.toMSStructure _ (fun r ↦ Sum.elim (v r) (@xs r)) .partial_ t₂) := by
  let _ := M.toMSStructure
  rw [incRel, MSLanguage.MSBoundedFormula.realize_rel]
  exact M.toMSStructure_relMap_inc _

/-- The Galois-closure stabilization `∀^∂ v (I(u, v) → ∃^1 z (I(z, v) ∧ Φ(z)))` of a sort-`1`
unary sorted first-order formula `Φ(u)` (Introduction, line 174). -/
def stabilizeFormula (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    (sortedLang τ).MSFormula (SingleVar .one) :=
  let incUV : (sortedLang τ).MSBoundedFormula (SingleVar .one) [.partial_] :=
    incRel (.var (.inl .self)) (.var (.inr .zero))
  let incZV : (sortedLang τ).MSBoundedFormula (SingleVar .one) [.one, .partial_] :=
    incRel (.var (.inr .zero)) (.var (.inr (.succ .zero)))
  let body : (sortedLang τ).MSBoundedFormula (SingleVar .one) [.partial_] :=
    incUV.imp ((incZV ⊓ liftSingleToBVar0 Φ).ex .one)
  body.all .partial_

/-- The prenex stabilization `∀^∂ v ∃^1 z (I(u, v) → I(z, v) ∧ Φ(z))` of a sort-`1` unary sorted
first-order formula `Φ(u)` (Section 5.2, Definition 5.6, line 715). -/
def stabilizeFormulaPrenex (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    (sortedLang τ).MSFormula (SingleVar .one) :=
  let incUV : (sortedLang τ).MSBoundedFormula (SingleVar .one) [.one, .partial_] :=
    incRel (.var (.inl .self)) (.var (.inr (.succ .zero)))
  let incZV : (sortedLang τ).MSBoundedFormula (SingleVar .one) [.one, .partial_] :=
    incRel (.var (.inr .zero)) (.var (.inr (.succ .zero)))
  ((incUV.imp (incZV ⊓ liftSingleToBVar0 Φ)).ex .one).all .partial_

/-- Semantic characterization of `stabilizeFormula Φ`. -/
theorem realizeSingle_stabilizeFormula_iff (M : SortedModel.{u} τ)
    (Φ : (sortedLang τ).MSFormula (SingleVar .one)) (a : M.frame.A) :
    RealizeSingle M (stabilizeFormula Φ) a ↔
      ∀ b : M.frame.B, M.frame.inc a b →
        ∃ z : M.frame.A, M.frame.inc z b ∧ RealizeSingle M Φ z := by
  let _ := M.toMSStructure
  rw [realizeSingle_iff, stabilizeFormula]
  simp only [MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_imp,
    MSLanguage.MSBoundedFormula.realize_ex, MSLanguage.MSBoundedFormula.realize_inf,
    realize_incRel, MSLanguage.MSTerm.realize_var, Sum.elim_inl, Sum.elim_inr, SingleVar.val_self]
  exact forall_congr' fun b ↦ imp_congr_right fun _ ↦ exists_congr fun z ↦
    and_congr_right fun _ ↦ realize_liftSingleToBVar0 M Φ a z _

/-- Semantic characterization of `stabilizeFormulaPrenex Φ`. -/
theorem realizeSingle_stabilizeFormulaPrenex_iff (M : SortedModel.{u} τ)
    (Φ : (sortedLang τ).MSFormula (SingleVar .one)) (a : M.frame.A) :
    RealizeSingle M (stabilizeFormulaPrenex Φ) a ↔
      ∀ b : M.frame.B, ∃ z : M.frame.A,
        M.frame.inc a b → M.frame.inc z b ∧ RealizeSingle M Φ z := by
  let _ := M.toMSStructure
  rw [realizeSingle_iff, stabilizeFormulaPrenex]
  simp only [MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_ex,
    MSLanguage.MSBoundedFormula.realize_imp, MSLanguage.MSBoundedFormula.realize_inf,
    realize_incRel, MSLanguage.MSTerm.realize_var, Sum.elim_inl, Sum.elim_inr, SingleVar.val_self]
  exact forall_congr' fun b ↦ exists_congr fun z ↦ imp_congr_right fun _ ↦
    and_congr_right fun _ ↦ realize_liftSingleToBVar0 M Φ a z _

/-- The Introduction formulation `∀^∂ v (I(u, v) → ∃^1 z (I(z, v) ∧ Φ(z)))` and the Section 5.2
prenex formulation `∀^∂ v ∃^1 z (I(u, v) → I(z, v) ∧ Φ(z))` are semantically equivalent on every
sorted model, since evaluating at `a : A` witnesses nonemptiness of sort `1`. -/
theorem stabilizeFormula_equiv_prenex (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    FormulaEquiv.{u} (stabilizeFormula Φ) (stabilizeFormulaPrenex Φ) := by
  rw [formulaEquiv_iff]
  intro M a
  rw [realizeSingle_stabilizeFormula_iff, realizeSingle_stabilizeFormulaPrenex_iff]
  refine forall_congr' fun b ↦ ⟨fun h ↦ ?_, fun ⟨z, hz⟩ hab ↦ ⟨z, hz hab⟩⟩
  by_cases hab : M.frame.inc a b
  · obtain ⟨z, hz⟩ := h hab
    exact ⟨z, fun _ ↦ hz⟩
  · exact ⟨a, fun h' ↦ False.elim (hab h')⟩

/-- A sort-`1` unary sorted first-order formula `Φ(u)` is *stable* if it is equivalent to its
Galois-closure stabilization `∀^∂ v (I(u, v) → ∃^1 z (I(z, v) ∧ Φ(z)))`. -/
def IsStableFormula (Φ : (sortedLang τ).MSFormula (SingleVar .one)) : Prop :=
  FormulaEquiv.{u} Φ (stabilizeFormula Φ)

/-- Definitional unfolding of `IsStableFormula`. -/
lemma isStableFormula_def (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    IsStableFormula.{u} Φ = FormulaEquiv.{u} Φ (stabilizeFormula Φ) := by rfl

/-- Characterization of `IsStableFormula`. -/
lemma isStableFormula_iff {Φ : (sortedLang τ).MSFormula (SingleVar .one)} :
    IsStableFormula.{u} Φ ↔ FormulaEquiv.{u} Φ (stabilizeFormula Φ) := by rfl

/-- `IsStableFormula Φ` is equivalent to the prenex stability definition of Section 5.2. -/
theorem isStableFormula_iff_prenex {Φ : (sortedLang τ).MSFormula (SingleVar .one)} :
    IsStableFormula.{u} Φ ↔ FormulaEquiv.{u} Φ (stabilizeFormulaPrenex Φ) :=
  ⟨fun h ↦ h.trans (stabilizeFormula_equiv_prenex Φ),
    fun h ↦ h.trans (stabilizeFormula_equiv_prenex Φ).symm⟩

/-- Stability is preserved under semantic equivalence of sorted first-order formulas. -/
theorem IsStableFormula.of_formulaEquiv {Φ Ψ : (sortedLang τ).MSFormula (SingleVar .one)}
    (heq : FormulaEquiv.{u} Φ Ψ) (hΦ : IsStableFormula.{u} Φ) :
    IsStableFormula.{u} Ψ := by
  rw [isStableFormula_iff, formulaEquiv_iff]
  intro M a
  rw [← (formulaEquiv_iff.mp heq) M a, (formulaEquiv_iff.mp (isStableFormula_iff.mp hΦ)) M a,
    realizeSingle_stabilizeFormula_iff, realizeSingle_stabilizeFormula_iff]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ exists_congr fun z ↦ ?_
  rw [(formulaEquiv_iff.mp heq) M z]

/-- Applying `stabilizeFormula` to any formula yields a stable formula (idempotence of closure). -/
theorem isStableFormula_stabilizeFormula (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    IsStableFormula.{u} (stabilizeFormula Φ) := by
  rw [isStableFormula_iff, formulaEquiv_iff]
  intro M a
  rw [realizeSingle_stabilizeFormula_iff (M := M) (Φ := stabilizeFormula Φ) a,
    realizeSingle_stabilizeFormula_iff (M := M) (Φ := Φ) a]
  constructor
  · intro h b hab
    exact ⟨a, hab, (realizeSingle_stabilizeFormula_iff M Φ a).mpr h⟩
  · intro h b hab
    obtain ⟨z, hzb, hz⟩ := h b hab
    exact (realizeSingle_stabilizeFormula_iff M Φ z).mp hz b hzb

/-- Stabilizing the standard translation `ST_u(α)` yields a formula equivalent to
`ST_u(⊞ ◇ α)`. -/
theorem stabilizeFormula_stdTrans_equiv (α : ModalFormula τ .one) :
    FormulaEquiv.{u} (stabilizeFormula (stdTrans τ α))
      (stdTrans τ (ModalFormula.box (s := .one) (ModalFormula.diaI (s := .partial_) α))) := by
  rw [formulaEquiv_iff]
  intro M a
  rw [realizeSingle_stabilizeFormula_iff, realize_stdTrans_iff, SortedModel.sat_box_one]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [SortedModel.sat_diaI_partial]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ realize_stdTrans_iff M α z

/-- A sort-`1` modal formula `α` is stable (`α ≡ ⊞ ◇ α`) if and only if its standard translation
`ST_u(α)` is a stable first-order formula. -/
theorem isStableFormula_stdTrans_iff (α : ModalFormula τ .one) :
    IsStableFormula.{u} (stdTrans τ α) ↔ ModalFormula.IsStableModal.{u} α := by
  rw [isStableFormula_iff, ModalFormula.isStableModal_iff, modalSemEquiv_iff_stdTrans_formulaEquiv]
  exact ⟨fun h ↦ h.trans (stabilizeFormula_stdTrans_equiv α),
    fun h ↦ h.trans (stabilizeFormula_stdTrans_equiv α).symm⟩

/-! ### Dual Sort-`∂` Co-Stability -/

/-- The Galois co-closure co-stabilization `∀^1 u (I(u, v) → ∃^∂ w (I(u, w) ∧ Ψ(w)))` of a
sort-`∂` unary sorted first-order formula `Ψ(v)`. -/
def coStabilizeFormula (Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)) :
    (sortedLang τ).MSFormula (SingleVar .partial_) :=
  let incUV : (sortedLang τ).MSBoundedFormula (SingleVar .partial_) [.one] :=
    incRel (.var (.inr .zero)) (.var (.inl .self))
  let incUW : (sortedLang τ).MSBoundedFormula (SingleVar .partial_) [.partial_, .one] :=
    incRel (.var (.inr (.succ .zero))) (.var (.inr .zero))
  let body : (sortedLang τ).MSBoundedFormula (SingleVar .partial_) [.one] :=
    incUV.imp ((incUW ⊓ liftSingleToBVar0 Ψ).ex .partial_)
  body.all .one

/-- Semantic characterization of `coStabilizeFormula Ψ`. -/
theorem realizeSingle_coStabilizeFormula_iff (M : SortedModel.{u} τ)
    (Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)) (b : M.frame.B) :
    RealizeSingle M (coStabilizeFormula Ψ) b ↔
      ∀ a : M.frame.A, M.frame.inc a b →
        ∃ w : M.frame.B, M.frame.inc a w ∧ RealizeSingle M Ψ w := by
  let _ := M.toMSStructure
  rw [realizeSingle_iff, coStabilizeFormula]
  simp only [MSLanguage.MSBoundedFormula.realize_all, MSLanguage.MSBoundedFormula.realize_imp,
    MSLanguage.MSBoundedFormula.realize_ex, MSLanguage.MSBoundedFormula.realize_inf,
    realize_incRel, MSLanguage.MSTerm.realize_var, Sum.elim_inl, Sum.elim_inr, SingleVar.val_self]
  exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ exists_congr fun w ↦
    and_congr_right fun _ ↦ realize_liftSingleToBVar0 M Ψ b w _

/-- A sort-`∂` unary sorted first-order formula `Ψ(v)` is *co-stable* if it is equivalent to its
Galois co-closure `∀^1 u (I(u, v) → ∃^∂ w (I(u, w) ∧ Ψ(w)))`. -/
def IsCoStableFormula (Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)) : Prop :=
  FormulaEquiv.{u} Ψ (coStabilizeFormula Ψ)

/-- Characterization of `IsCoStableFormula`. -/
lemma isCoStableFormula_iff {Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)} :
    IsCoStableFormula.{u} Ψ ↔ FormulaEquiv.{u} Ψ (coStabilizeFormula Ψ) := by rfl

/-- Co-stability is preserved under semantic equivalence. -/
theorem IsCoStableFormula.of_formulaEquiv {Φ Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)}
    (heq : FormulaEquiv.{u} Φ Ψ) (hΦ : IsCoStableFormula.{u} Φ) :
    IsCoStableFormula.{u} Ψ := by
  rw [isCoStableFormula_iff, formulaEquiv_iff]
  intro M b
  rw [← (formulaEquiv_iff.mp heq) M b, (formulaEquiv_iff.mp (isCoStableFormula_iff.mp hΦ)) M b,
    realizeSingle_coStabilizeFormula_iff, realizeSingle_coStabilizeFormula_iff]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [(formulaEquiv_iff.mp heq) M w]

/-- Co-stabilizing `ST_v(β)` yields a formula equivalent to `ST_v(□ ◆ β)`. -/
theorem coStabilizeFormula_stdTrans_equiv (β : ModalFormula τ .partial_) :
    FormulaEquiv.{u} (coStabilizeFormula (stdTrans τ β))
      (stdTrans τ (ModalFormula.box (s := .partial_) (ModalFormula.diaI (s := .one) β))) := by
  rw [formulaEquiv_iff]
  intro M b
  rw [realizeSingle_coStabilizeFormula_iff, realize_stdTrans_iff, SortedModel.sat_box_partial]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [SortedModel.sat_diaI_one]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ realize_stdTrans_iff M β w

/-- A sort-`∂` modal formula `β` is co-stable (`β ≡ □ ◆ β`) if and only if its standard translation
`ST_v(β)` is a co-stable first-order formula. -/
theorem isCoStableFormula_stdTrans_iff (β : ModalFormula τ .partial_) :
    IsCoStableFormula.{u} (stdTrans τ β) ↔ ModalFormula.IsCoStableModal.{u} β := by
  rw [isCoStableFormula_iff, ModalFormula.isCoStableModal_iff,
    modalSemEquiv_iff_stdTrans_formulaEquiv]
  exact ⟨fun h ↦ h.trans (coStabilizeFormula_stdTrans_equiv β),
    fun h ↦ h.trans (coStabilizeFormula_stdTrans_equiv β).symm⟩

/-! ### Theorem 5.7: van Benthem Characterization for Non-Distributive Logics -/

/-- Combined first-order standard translation `ST^•_π(φ) = ST_u(T^•_π(φ))` of a normal lattice
expansion formula `φ ∈ Λ_τ` into sort-`1` sorted first-order logic. -/
def stdTransBullet (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ)
    (φ : NLEFormula τ) : (sortedLang τ).MSFormula (SingleVar .one) :=
  stdTrans τ (transBullet enum π φ)

/-- Combined first-order standard co-translation `ST^∘_π(φ) = ST_v(T^∘_π(φ))` of a normal lattice
expansion formula `φ ∈ Λ_τ` into sort-`∂` sorted first-order logic. -/
def stdTransCirc (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ)
    (φ : NLEFormula τ) : (sortedLang τ).MSFormula (SingleVar .partial_) :=
  stdTrans τ (transCirc enum π φ)

/-- Definitional unfolding of `stdTransBullet`. -/
lemma stdTransBullet_def (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ)
    (φ : NLEFormula τ) :
    stdTransBullet enum π φ = stdTrans τ (transBullet enum π φ) := by rfl

/-- Definitional unfolding of `stdTransCirc`. -/
lemma stdTransCirc_def (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ)
    (φ : NLEFormula τ) :
    stdTransCirc enum π φ = stdTrans τ (transCirc enum π φ) := by rfl

/-- **van Benthem Characterization for Non-Distributive Logics** (Theorem 5.7): for any
similarity type `τ`, any surjective enumeration `enum : ℕ → ModalFormula τ .partial_`, and any
unary sort-`1` sorted first-order formula `Φ(u)`, `Φ` is equivalent to `ST^•_π(φ)` for some
permutation `π : Equiv.Perm ℕ` and formula `φ ∈ Λ_τ` if and only if `Φ` is bisimulation invariant
and stable. -/
theorem van_benthem_characterization {enum : ℕ → ModalFormula τ .partial_}
    (henum : Function.Surjective enum) (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    (∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ), FormulaEquiv.{u} Φ (stdTransBullet enum π φ)) ↔
      IsBisimulationInvariant.{u} Φ ∧ IsStableFormula.{u} Φ := by
  constructor
  · rintro ⟨π, φ, heq⟩
    have heq' : FormulaEquiv.{u} Φ (stdTrans τ (transBullet enum π φ)) := by
      rwa [← stdTransBullet_def]
    refine ⟨IsBisimulationInvariant.of_formulaEquiv heq'
      (isBisimulationInvariant_stdTrans (transBullet enum π φ)), ?_⟩
    have hst : IsStableFormula.{u} (stdTransBullet enum π φ) := by
      rw [stdTransBullet_def]
      exact (isStableFormula_stdTrans_iff (transBullet enum π φ)).mpr
        (isStableModal_transBullet enum π φ)
    exact hst.of_formulaEquiv heq.symm
  · rintro ⟨hinv, hstab⟩
    obtain ⟨α, hα⟩ := (sorted_van_benthem.{u} Φ).mpr hinv
    have hα_stab : ModalFormula.IsStableModal.{u} α :=
      (isStableFormula_stdTrans_iff α).mp (hstab.of_formulaEquiv hα)
    obtain ⟨π, φ, hφ⟩ :=
      (modal_characterization_one_iff_isStableModal.{u} henum α).mpr hα_stab
    refine ⟨π, φ, hα.trans ?_⟩
    rw [stdTransBullet_def]
    exact modalSemEquiv_iff_stdTrans_formulaEquiv.{u}.mp hφ

/-- van Benthem Characterization instantiated at the canonical enumeration
`ModalFormula.defaultPartialEnum τ`. -/
theorem van_benthem_characterization_default (Φ : (sortedLang τ).MSFormula (SingleVar .one)) :
    (∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ),
        FormulaEquiv.{u} Φ (stdTransBullet (ModalFormula.defaultPartialEnum τ) π φ)) ↔
      IsBisimulationInvariant.{u} Φ ∧ IsStableFormula.{u} Φ :=
  van_benthem_characterization.{u} (ModalFormula.defaultPartialEnum_surjective τ) Φ

/-- Dual sort-`∂` van Benthem characterization for co-translations `ST^∘_π(φ)`: a unary sort-`∂`
sorted first-order formula `Ψ(v)` is equivalent to `ST^∘_π(φ)` for some permutation `π` and
`φ ∈ Λ_τ` if and only if `Ψ` is bisimulation invariant and co-stable. -/
theorem van_benthem_characterization_partial {enum : ℕ → ModalFormula τ .partial_}
    (henum : Function.Surjective enum) (Ψ : (sortedLang τ).MSFormula (SingleVar .partial_)) :
    (∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ), FormulaEquiv.{u} Ψ (stdTransCirc enum π φ)) ↔
      IsBisimulationInvariant.{u} Ψ ∧ IsCoStableFormula.{u} Ψ := by
  constructor
  · rintro ⟨π, φ, heq⟩
    have heq' : FormulaEquiv.{u} Ψ (stdTrans τ (transCirc enum π φ)) := by
      rwa [← stdTransCirc_def]
    refine ⟨IsBisimulationInvariant.of_formulaEquiv heq'
      (isBisimulationInvariant_stdTrans (transCirc enum π φ)), ?_⟩
    have hst : IsCoStableFormula.{u} (stdTransCirc enum π φ) := by
      rw [stdTransCirc_def]
      exact (isCoStableFormula_stdTrans_iff (transCirc enum π φ)).mpr
        (isCoStableModal_transCirc enum π φ)
    exact hst.of_formulaEquiv heq.symm
  · rintro ⟨hinv, hstab⟩
    obtain ⟨β, hβ⟩ := (sorted_van_benthem.{u} Ψ).mpr hinv
    have hβ_stab : ModalFormula.IsCoStableModal.{u} β :=
      (isCoStableFormula_stdTrans_iff β).mp (hstab.of_formulaEquiv hβ)
    obtain ⟨π, φ, hφ⟩ :=
      (modal_characterization_partial_iff_isCoStableModal.{u} henum β).mpr hβ_stab
    refine ⟨π, φ, hβ.trans ?_⟩
    rw [stdTransCirc_def]
    exact modalSemEquiv_iff_stdTrans_formulaEquiv.{u}.mp hφ

/-! ### Intended-Domain Non-Vacuity and Independence Witnesses -/

/-- Positive intended-domain witness: for any similarity type `τ`, `ST_u(⊞ Q₀)` is both
bisimulation invariant and stable, and separates points of a nontrivial polarity model. -/
theorem exists_nontrivial_stable_bisimulationInvariant (τ : SimilarityType) :
    ∃ (Φ : (sortedLang τ).MSFormula (SingleVar .one)) (M : SortedModel.{0} τ)
      (a₁ a₂ : M.frame.A),
      IsBisimulationInvariant.{0} Φ ∧ IsStableFormula.{0} Φ ∧
      RealizeSingle M Φ a₁ ∧ ¬ RealizeSingle M Φ a₂ := by
  let α : ModalFormula τ .one := .box (s := .one) (.var .partial_ 0)
  let Φ : (sortedLang τ).MSFormula (SingleVar .one) := stdTrans τ α
  let F : SortedFrame.{0} τ :=
    { A := Bool, B := Bool, inc := fun a b ↦ a = b, rel := fun _ _ _ ↦ True }
  let M : SortedModel.{0} τ :=
    { frame := F, valOne := fun _ ↦ ∅, valPartial := fun _ ↦ {true} }
  refine ⟨Φ, M, true, false, isBisimulationInvariant_stdTrans α, ?_, ?_, ?_⟩
  · rw [isStableFormula_stdTrans_iff, ModalFormula.isStableModal_iff]
    exact ModalFormula.semEquiv_box_diaI_box_one (.var .partial_ 0)
  · rw [realize_stdTrans_iff, SortedModel.sat_box_one]
    intro b hb
    rw [SortedModel.sat_var_partial]
    change b = true
    exact hb.symm
  · rw [realize_stdTrans_iff, SortedModel.sat_box_one]
    intro h
    have hf : false ∈ M.valPartial 0 := (SortedModel.sat_var_partial M false 0).mp (h false rfl)
    change false = true at hf
    exact Bool.false_ne_true hf

/-- Stability sharpness witness: `ST_u(P₀)` is bisimulation invariant yet not stable, and hence not
equivalent to any translation `ST^•_π(φ)` of an NLE formula. -/
theorem not_isStableFormula_stdTrans_var_one (τ : SimilarityType) :
    IsBisimulationInvariant.{0} (stdTrans τ (.var .one 0)) ∧
      ¬ IsStableFormula.{0} (stdTrans τ (.var .one 0)) := by
  refine ⟨isBisimulationInvariant_stdTrans (.var .one 0), fun hstab ↦ ?_⟩
  let F : SortedFrame.{0} τ :=
    { A := Bool, B := Unit, inc := fun _ _ ↦ True, rel := fun _ _ _ ↦ True }
  let M : SortedModel.{0} τ :=
    { frame := F, valOne := fun _ ↦ {true}, valPartial := fun _ ↦ ∅ }
  have hiff := (formulaEquiv_iff.mp (isStableFormula_iff.mp hstab)) M false
  rw [realize_stdTrans_iff, SortedModel.sat_var_one, realizeSingle_stabilizeFormula_iff] at hiff
  have hrhs : ∀ b : M.frame.B, M.frame.inc false b →
      ∃ z : M.frame.A, M.frame.inc z b ∧ RealizeSingle M (stdTrans τ (.var .one 0)) z := by
    intro b _
    refine ⟨true, trivial, ?_⟩
    rw [realize_stdTrans_iff, SortedModel.sat_var_one]
    rfl
  have hfalse : false ∈ M.valOne 0 := hiff.mpr hrhs
  change false = true at hfalse
  exact Bool.false_ne_true hfalse

/-- Bisimulation-invariance sharpness witness: the stabilization of `∃^1 z (z ≠ u)` is stable yet
not bisimulation invariant, showing neither hypothesis of `van_benthem_characterization` implies
the other. -/
theorem exists_stable_not_bisimulationInvariant (τ : SimilarityType) :
    ∃ Φ : (sortedLang τ).MSFormula (SingleVar .one),
      IsStableFormula.{0} Φ ∧ ¬ IsBisimulationInvariant.{0} Φ := by
  let neSelf : (sortedLang τ).MSFormula (SingleVar .one) :=
    (∼(MSLanguage.MSBoundedFormula.equal
      (.var (.inr .zero) : (sortedLang τ).MSTerm
        (fun r ↦ SingleVar .one r ⊕ MSLanguage.BVar [.one] r) .one)
      (.var (.inl .self)))).ex .one
  let Φ : (sortedLang τ).MSFormula (SingleVar .one) := stabilizeFormula neSelf
  refine ⟨Φ, isStableFormula_stabilizeFormula neSelf, fun hinv ↦ ?_⟩
  let F₁ : SortedFrame.{0} τ :=
    { A := Unit, B := Unit, inc := fun _ _ ↦ True, rel := fun _ _ _ ↦ True }
  let F₂ : SortedFrame.{0} τ :=
    { A := Bool, B := Unit, inc := fun _ _ ↦ True, rel := fun _ _ _ ↦ True }
  let M₁ : SortedModel.{0} τ := { frame := F₁, valOne := fun _ ↦ ∅, valPartial := fun _ ↦ ∅ }
  let M₂ : SortedModel.{0} τ := { frame := F₂, valOne := fun _ ↦ ∅, valPartial := fun _ ↦ ∅ }
  let R : ∀ s, M₁.frame.toPolarity.carrier s → M₂.frame.toPolarity.carrier s → Prop :=
    fun _ _ _ ↦ True
  have hbisim : IsModelBisimulation M₁ M₂ R := by
    rw [isModelBisimulation_iff, isFrameBisimulation_iff]
    refine ⟨⟨?_, ?_⟩, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
    · exact ⟨fun _ _ _ _ _ ↦ ⟨(), trivial, trivial⟩, fun _ _ _ _ _ ↦ ⟨true, trivial, trivial⟩,
        fun idx _ _ _ _ _ ↦
          ⟨fun j ↦ match (τ.dist idx).argSort j with | .one => true | .partial_ => (),
            trivial, fun _ ↦ trivial⟩⟩
    · exact ⟨fun _ _ _ _ _ ↦ ⟨(), trivial, trivial⟩, fun _ _ _ _ _ ↦ ⟨(), trivial, trivial⟩,
        fun idx _ _ _ _ _ ↦
          ⟨fun j ↦ match (τ.dist idx).argSort j with | .one => () | .partial_ => (),
            trivial, fun _ ↦ trivial⟩⟩
  have hneReal : ∀ (M : SortedModel.{0} τ) (a : M.frame.A),
      RealizeSingle M neSelf a ↔ ∃ z : M.frame.A, z ≠ a := by
    intro M a
    let _ := M.toMSStructure
    rw [realizeSingle_iff]
    simp only [neSelf, MSLanguage.MSBoundedFormula.realize_ex,
      MSLanguage.MSBoundedFormula.realize_not, MSLanguage.MSBoundedFormula.realize_equal,
      MSLanguage.MSTerm.realize_var, Sum.elim_inr, Sum.elim_inl, SingleVar.val_self]
    exact exists_congr fun _ ↦ Iff.rfl
  have h1 : ¬ RealizeSingle M₁ Φ () := by
    rw [realizeSingle_stabilizeFormula_iff]
    intro h
    obtain ⟨z, _, hz⟩ := h () trivial
    obtain ⟨w, hw⟩ := (hneReal M₁ z).mp hz
    exact hw rfl
  have h2 : RealizeSingle M₂ Φ true := by
    rw [realizeSingle_stabilizeFormula_iff]
    intro b _
    refine ⟨true, trivial, (hneReal M₂ true).mpr ⟨false, Bool.false_ne_true⟩⟩
  exact h1 (((isBisimulationInvariant_iff.mp hinv) M₁ M₂ R hbisim () true trivial).mpr h2)

end Papers.arxiv_2001_00232
