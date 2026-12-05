module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "A Characterization
   Result for Non-Distributive Logics", arXiv:2001.00232 (2021-10-14 revision), https://arxiv.org/abs/2001.00232.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00232.Defs
public import Papers.arxiv_2001_00232.FirstOrder
public import Papers.arxiv_2001_00232.Ultraproducts

import PaperLib.ModelTheory.MultiSorted.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Sorted Bisimulations, Modal Invariance, and Saturation Consequences

Formalizes Section 5.1 of Chrysafis Hartonas, *A Characterization Result for Non-Distributive
Logics* (`arXiv:2001.00232`, 2021-10-14 revision, `main.tex` lines 617–699):
Definition 5.1 (`IsSortedSimulation`, `IsFrameBisimulation`, `IsModelBisimulation`, `Bisimilar`,
counterexample `counterexample_literal_oneWay_bisimulation_not_modal_invariant`),
Proposition 5.2 (`modal_invariant_of_bisimulation`, `stdTrans_invariant_of_bisimulation`),
Proposition 5.3 (`ModalEquiv`, `SortedModel.ultrapowerMSEquiv`,
`SortedModel.isMSOmegaSaturated_ultrapower_of_isCountablyIncomplete`,
`SortedModel.realizeSingle_ultrapowerConst_iff`,
`isModelBisimulation_modalEquiv_of_isMSOmegaSaturated`, `modalEquiv_ultrapower_isBisimulation`),
and Lemma 5.4 (`IsBisimulationInvariant`, `modalConseq`, `modalConseqFO`, `modalConseq_univ_eq`,
`modalConseq_models_of_bisimulationInvariant`).

## Formalization notes

- `arXiv:2001.00232` (2021-10-14 revision, `main.tex`, lines 648–649): clauses (2)–(3)
  of model bisimulation are stated as one-directional implications, under which Proposition 5.2
  does not hold (`counterexample_literal_oneWay_bisimulation_not_modal_invariant`).
  `IsModelBisimulation` uses the intended bidirectional atomic harmony.
-/

public section

namespace Papers.arxiv_2001_00232

open Filter FirstOrder.MSLanguage
open FirstOrder (MSLanguage)
open scoped FirstOrder FirstOrder.MSLanguage

universe u v w

variable {τ : SimilarityType}

/-! ### Definition 5.1: Sorted Simulations, Bisimulations, and One-Way Counterexample -/

/-- A well-sorted relation `R` between sorted frames `F` and `F'` is a *simulation*
(`arXiv:2001.00232`, Definition 5.1). -/
structure IsSortedSimulation (F : SortedFrame.{u} τ) (F' : SortedFrame.{v} τ)
    (R : ∀ s : Sort2, F.carrier s → F'.carrier s → Prop) : Prop where
  /-- Forth condition for `I` from sort `1` to sort `∂`. -/
  inc_one : ∀ a a' b, R .one a a' → F.inc a b → ∃ b' : F'.B, F'.inc a' b' ∧ R .partial_ b b'
  /-- Forth condition for `I` from sort `∂` to sort `1`. -/
  inc_partial : ∀ b b' a, R .partial_ b b' → F.inc a b → ∃ a' : F'.A, F'.inc a' b' ∧ R .one a a'
  /-- Forth condition for every sorted accessibility relation `R_idx`. -/
  rel_forth : ∀ (idx : Fin τ.numOps) (x : F.carrier (τ.dist idx).outSort)
      (x' : F'.carrier (τ.dist idx).outSort)
      (ws : ∀ j : Fin (τ.dist idx).arity, F.carrier ((τ.dist idx).argSort j)),
      R _ x x' → F.rel idx x ws →
        ∃ ws' : ∀ j : Fin (τ.dist idx).arity, F'.carrier ((τ.dist idx).argSort j),
          F'.rel idx x' ws' ∧ ∀ j, R _ (ws j) (ws' j)

/-- A well-sorted relation `R` between sorted frames `F` and `F'` is a *frame bisimulation*
(`F ~ F'`, Definition 5.1) if both `R` and its converse are simulations. -/
def IsFrameBisimulation (F : SortedFrame.{u} τ) (F' : SortedFrame.{v} τ)
    (R : ∀ s : Sort2, F.carrier s → F'.carrier s → Prop) : Prop :=
  IsSortedSimulation F F' R ∧ IsSortedSimulation F' F (fun s y x ↦ R s x y)

/-- A well-sorted relation `R` between sorted models `M` and `M'` is a *model bisimulation*
(`M ~ M'`, Definition 5.1 with bidirectional atomic harmony). -/
def IsModelBisimulation (M : SortedModel.{u} τ) (M' : SortedModel.{v} τ)
    (R : ∀ s : Sort2, M.frame.carrier s → M'.frame.carrier s → Prop) : Prop :=
  IsFrameBisimulation M.frame M'.frame R ∧
    (∀ i a a', R .one a a' → (a ∈ M.valOne i ↔ a' ∈ M'.valOne i)) ∧
    (∀ i b b', R .partial_ b b' → (b ∈ M.valPartial i ↔ b' ∈ M'.valPartial i))

/-- Pointed sorted models `(M, x)` and `(M', x')` of sort `s` are *bisimilar* (`M, x ~ M', x'`). -/
def Bisimilar (M : SortedModel.{u} τ) (M' : SortedModel.{v} τ) {s : Sort2}
    (x : M.frame.carrier s) (x' : M'.frame.carrier s) : Prop :=
  ∃ R, IsModelBisimulation M M' R ∧ R s x x'

/-- Literal one-directional model bisimulation from `arXiv:2001.00232` (2021-10-14 revision,
`main.tex:648–649`). -/
def IsLiteralOneWayModelBisimulation (M : SortedModel.{u} τ) (M' : SortedModel.{v} τ)
    (R : ∀ s : Sort2, M.frame.carrier s → M'.frame.carrier s → Prop) : Prop :=
  IsFrameBisimulation M.frame M'.frame R ∧
    (∀ i a a', a ∈ M.valOne i → R .one a a' → a' ∈ M'.valOne i) ∧
    (∀ i b b', b ∈ M.valPartial i → R .partial_ b b' → b' ∈ M'.valPartial i)

section BisimAPI
variable {F : SortedFrame.{u} τ} {F' : SortedFrame.{v} τ} {F₃ : SortedFrame.{w} τ}
  {RF : ∀ s : Sort2, F.carrier s → F'.carrier s → Prop}
  {RF' : ∀ s : Sort2, F'.carrier s → F₃.carrier s → Prop}
  {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ} {M₃ : SortedModel.{w} τ}
  {R : ∀ s : Sort2, M.frame.carrier s → M'.frame.carrier s → Prop}
  {R' : ∀ s : Sort2, M'.frame.carrier s → M₃.frame.carrier s → Prop}
  {s : Sort2} {x : M.frame.carrier s} {x' : M'.frame.carrier s} {x₃ : M₃.frame.carrier s}

/-- Identity relation is a sorted simulation on any sorted frame. -/
theorem IsSortedSimulation.refl (F : SortedFrame.{u} τ) :
    IsSortedSimulation F F (fun _ x y ↦ x = y) :=
  ⟨fun _ _ b h hi ↦ ⟨b, h ▸ hi, rfl⟩, fun _ _ a h hi ↦ ⟨a, h ▸ hi, rfl⟩,
    fun _ _ _ ws h hr ↦ ⟨ws, h ▸ hr, fun _ ↦ rfl⟩⟩

/-- Relational composition of two sorted simulations is a sorted simulation. -/
theorem IsSortedSimulation.comp (h₁ : IsSortedSimulation F F' RF)
    (h₂ : IsSortedSimulation F' F₃ RF') :
    IsSortedSimulation F F₃ (fun s x z ↦ ∃ y, RF s x y ∧ RF' s y z) where
  inc_one a a₃ b := fun ⟨a₂, h₁', h₂'⟩ hinc ↦
    let ⟨b₂, hi₂, hb₁⟩ := h₁.inc_one a a₂ b h₁' hinc
    let ⟨b₃, hi₃, hb₂⟩ := h₂.inc_one a₂ a₃ b₂ h₂' hi₂; ⟨b₃, hi₃, b₂, hb₁, hb₂⟩
  inc_partial b b₃ a := fun ⟨b₂, h₁', h₂'⟩ hinc ↦
    let ⟨a₂, hi₂, ha₁⟩ := h₁.inc_partial b b₂ a h₁' hinc
    let ⟨a₃, hi₃, ha₂⟩ := h₂.inc_partial b₂ b₃ a₂ h₂' hi₂; ⟨a₃, hi₃, a₂, ha₁, ha₂⟩
  rel_forth idx x x₃ ws := fun ⟨x₂, h₁', h₂'⟩ hrel ↦
    let ⟨ws₂, hr₂, hw₁⟩ := h₁.rel_forth idx x x₂ ws h₁' hrel
    let ⟨ws₃, hr₃, hw₂⟩ := h₂.rel_forth idx x₂ x₃ ws₂ h₂' hr₂
    ⟨ws₃, hr₃, fun j ↦ ⟨ws₂ j, hw₁ j, hw₂ j⟩⟩

/-- Definitional unfolding of `IsFrameBisimulation`. -/
lemma isFrameBisimulation_def : IsFrameBisimulation F F' RF =
    (IsSortedSimulation F F' RF ∧ IsSortedSimulation F' F (fun s y x ↦ RF s x y)) := by rfl
/-- Characterization of `IsFrameBisimulation`. -/
@[grind =] lemma isFrameBisimulation_iff : IsFrameBisimulation F F' RF ↔
    IsSortedSimulation F F' RF ∧ IsSortedSimulation F' F (fun s y x ↦ RF s x y) := by rfl
/-- Identity relation is a frame bisimulation on any sorted frame. -/
theorem IsFrameBisimulation.refl (F : SortedFrame.{u} τ) :
    IsFrameBisimulation F F (fun _ x y ↦ x = y) :=
  ⟨IsSortedSimulation.refl F,
    ⟨fun _ _ b h hi ↦ ⟨b, h.symm ▸ hi, rfl⟩, fun _ _ a h hi ↦ ⟨a, h.symm ▸ hi, rfl⟩,
     fun _ _ _ ws h hr ↦ ⟨ws, h.symm ▸ hr, fun _ ↦ rfl⟩⟩⟩
/-- The converse of a frame bisimulation is a frame bisimulation. -/
theorem IsFrameBisimulation.symm (h : IsFrameBisimulation F F' RF) :
    IsFrameBisimulation F' F (fun s y x ↦ RF s x y) := ⟨h.2, h.1⟩
/-- Composition of two frame bisimulations is a frame bisimulation. -/
theorem IsFrameBisimulation.comp (h₁ : IsFrameBisimulation F F' RF)
    (h₂ : IsFrameBisimulation F' F₃ RF') :
    IsFrameBisimulation F F₃ (fun s x z ↦ ∃ y, RF s x y ∧ RF' s y z) := by
  refine ⟨h₁.1.comp h₂.1, ?_⟩
  have heq : (fun s z x ↦ ∃ y, RF' s y z ∧ RF s x y) = (fun s z x ↦ ∃ y, RF s x y ∧ RF' s y z) := by
    funext _ _ _; exact propext (exists_congr fun _ ↦ and_comm)
  exact heq ▸ h₂.2.comp h₁.2
/-- Definitional unfolding of `IsModelBisimulation`. -/
lemma isModelBisimulation_def : IsModelBisimulation M M' R =
    (IsFrameBisimulation M.frame M'.frame R ∧
      (∀ i a a', R .one a a' → (a ∈ M.valOne i ↔ a' ∈ M'.valOne i)) ∧
      (∀ i b b', R .partial_ b b' → (b ∈ M.valPartial i ↔ b' ∈ M'.valPartial i))) := by rfl
/-- Characterization of `IsModelBisimulation`. -/
@[grind =] lemma isModelBisimulation_iff : IsModelBisimulation M M' R ↔
    IsFrameBisimulation M.frame M'.frame R ∧
      (∀ i a a', R .one a a' → (a ∈ M.valOne i ↔ a' ∈ M'.valOne i)) ∧
      (∀ i b b', R .partial_ b b' → (b ∈ M.valPartial i ↔ b' ∈ M'.valPartial i)) := by rfl
/-- Identity relation is a model bisimulation on any sorted model. -/
theorem IsModelBisimulation.refl (M : SortedModel.{u} τ) :
    IsModelBisimulation M M (fun _ x y ↦ x = y) :=
  ⟨IsFrameBisimulation.refl M.frame, fun _ _ _ h ↦ h ▸ Iff.rfl, fun _ _ _ h ↦ h ▸ Iff.rfl⟩
/-- The converse of a model bisimulation is a model bisimulation. -/
theorem IsModelBisimulation.symm (h : IsModelBisimulation M M' R) :
    IsModelBisimulation M' M (fun s y x ↦ R s x y) :=
  ⟨h.1.symm, fun i a' a hr ↦ (h.2.1 i a a' hr).symm, fun i b' b hr ↦ (h.2.2 i b b' hr).symm⟩
/-- Composition of two model bisimulations is a model bisimulation. -/
theorem IsModelBisimulation.comp (h₁ : IsModelBisimulation M M' R)
    (h₂ : IsModelBisimulation M' M₃ R') :
    IsModelBisimulation M M₃ (fun s x z ↦ ∃ y, R s x y ∧ R' s y z) :=
  ⟨h₁.1.comp h₂.1, fun i _ _ ⟨_, h₁', h₂'⟩ ↦ (h₁.2.1 i _ _ h₁').trans (h₂.2.1 i _ _ h₂'),
    fun i _ _ ⟨_, h₁', h₂'⟩ ↦ (h₁.2.2 i _ _ h₁').trans (h₂.2.2 i _ _ h₂')⟩
/-- Definitional unfolding of `Bisimilar`. -/
lemma bisimilar_def :
    Bisimilar M M' x x' = (∃ R, IsModelBisimulation M M' R ∧ R s x x') := by rfl
/-- Characterization of `Bisimilar`. -/
@[grind =] lemma bisimilar_iff :
    Bisimilar M M' x x' ↔ ∃ R, IsModelBisimulation M M' R ∧ R s x x' := by rfl
/-- Every pointed sorted model is bisimilar to itself. -/
theorem Bisimilar.refl (M : SortedModel.{u} τ) {s : Sort2} (x : M.frame.carrier s) :
    Bisimilar M M x x := ⟨fun _ u v ↦ u = v, IsModelBisimulation.refl M, rfl⟩
/-- Bisimilarity of pointed sorted models is symmetric. -/
theorem Bisimilar.symm (h : Bisimilar M M' x x') : Bisimilar M' M x' x :=
  let ⟨R, hR, hx⟩ := h; ⟨fun r y u ↦ R r u y, hR.symm, hx⟩
/-- Bisimilarity of pointed sorted models is transitive. -/
theorem Bisimilar.trans (h₁₂ : Bisimilar M M' x x') (h₂₃ : Bisimilar M' M₃ x' x₃) :
    Bisimilar M M₃ x x₃ :=
  let ⟨R₁₂, hR₁₂, hx₁₂⟩ := h₁₂; let ⟨R₂₃, hR₂₃, hx₂₃⟩ := h₂₃
  ⟨fun r u z ↦ ∃ y, R₁₂ r u y ∧ R₂₃ r y z, hR₁₂.comp hR₂₃, x', hx₁₂, hx₂₃⟩
/-- Definitional unfolding of `IsLiteralOneWayModelBisimulation`. -/
lemma isLiteralOneWayModelBisimulation_def : IsLiteralOneWayModelBisimulation M M' R =
    (IsFrameBisimulation M.frame M'.frame R ∧
      (∀ i a a', a ∈ M.valOne i → R .one a a' → a' ∈ M'.valOne i) ∧
      (∀ i b b', b ∈ M.valPartial i → R .partial_ b b' → b' ∈ M'.valPartial i)) := by rfl
/-- Characterization of `IsLiteralOneWayModelBisimulation`. -/
@[grind =] lemma isLiteralOneWayModelBisimulation_iff :
    IsLiteralOneWayModelBisimulation M M' R ↔ IsFrameBisimulation M.frame M'.frame R ∧
      (∀ i a a', a ∈ M.valOne i → R .one a a' → a' ∈ M'.valOne i) ∧
      (∀ i b b', b ∈ M.valPartial i → R .partial_ b b' → b' ∈ M'.valPartial i) := by rfl
end BisimAPI

/-- Counterexample for `arXiv:2001.00232` (2021-10-14 revision, `main.tex`,
lines 648–649): on a non-degenerate polarity frame (`A = B = Bool`, diagonal `I`), the literal
one-directional valuation clauses do not preserve modal invariance. -/
theorem counterexample_literal_oneWay_bisimulation_not_modal_invariant (τ : SimilarityType) :
    ∃ (M M' : SortedModel.{0} τ) (R : ∀ s, M.frame.carrier s → M'.frame.carrier s → Prop)
      (a : M.frame.A) (a' : M'.frame.A), Nontrivial M.frame.A ∧ Nontrivial M.frame.B ∧
      (∃ x y, M.frame.inc x y) ∧ (∃ x y, ¬ M.frame.inc x y) ∧
      IsLiteralOneWayModelBisimulation M M' R ∧ R .one a a' ∧
      ¬ (M.Sat (s := .one) a (.var .one 0) ↔ M'.Sat (s := .one) a' (.var .one 0)) := by
  let F : SortedFrame.{0} τ := ⟨⟨Bool, Bool, (· = ·)⟩, fun _ _ _ ↦ True⟩
  let M : SortedModel.{0} τ := ⟨F, fun _ ↦ ∅, fun _ ↦ ∅⟩
  let M' : SortedModel.{0} τ := ⟨F, fun _ ↦ Set.univ, fun _ ↦ Set.univ⟩
  refine ⟨M, M', fun _ x y ↦ x = y, true, true, inferInstance, inferInstance,
    ⟨true, true, rfl⟩, ⟨true, false, fun h ↦ Bool.noConfusion h⟩,
    ⟨IsFrameBisimulation.refl F, fun _ _ _ h _ ↦ False.elim h, fun _ _ _ h _ ↦ False.elim h⟩,
    rfl, ?_⟩
  simp only [SortedModel.sat_var_one, M, M', Set.mem_empty_iff_false, Set.mem_univ, false_iff,
    not_true_eq_false, not_false_eq_true]

/-! ### Proposition 5.2: Modal Invariance under Bisimulation -/

/-- Sorted modal formulas are invariant under model bisimulations (`arXiv:2001.00232`,
Proposition 5.2). -/
theorem modal_invariant_of_bisimulation {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ}
    {R : ∀ s : Sort2, M.frame.carrier s → M'.frame.carrier s → Prop}
    (hR : IsModelBisimulation M M' R) {s : Sort2} {x : M.frame.carrier s}
    {x' : M'.frame.carrier s} (hx : R s x x') (φ : ModalFormula τ s) :
    M.Sat x φ ↔ M'.Sat x' φ := by
  revert hx; revert x x'
  induction φ with
  | var s i =>
    intro x x' hx; cases s with
    | one => simp only [SortedModel.sat_var_one]; exact hR.2.1 i x x' hx
    | partial_ => simp only [SortedModel.sat_var_partial]; exact hR.2.2 i x x' hx
  | neg _ ih => intro _ _ hx; simp only [SortedModel.sat_neg, ih hx]
  | imp _ _ ih₁ ih₂ => intro _ _ hx; simp only [SortedModel.sat_imp, ih₁ hx, ih₂ hx]
  | @box s _ ih =>
    intro x x' hx; cases s with
    | one =>
      simp only [SortedModel.sat_box_one]
      exact ⟨fun h b' hi' ↦ let ⟨b, hi, hr⟩ := hR.1.2.inc_one x' x b' hx hi'; (ih hr).mp (h b hi),
        fun h' b hi ↦ let ⟨b', hi', hr⟩ := hR.1.1.inc_one x x' b hx hi; (ih hr).mpr (h' b' hi')⟩
    | partial_ =>
      simp only [SortedModel.sat_box_partial]
      exact ⟨fun h a' hi' ↦
          let ⟨a, hi, hr⟩ := hR.1.2.inc_partial x' x a' hx hi'; (ih hr).mp (h a hi),
        fun h' a hi ↦
          let ⟨a', hi', hr⟩ := hR.1.1.inc_partial x x' a hx hi; (ih hr).mpr (h' a' hi')⟩
  | dia idx _ ih =>
    intro x x' hx; simp only [SortedModel.sat_dia]
    exact ⟨fun ⟨ws, hr, hs⟩ ↦
        let ⟨ws', hr', hw⟩ := hR.1.1.rel_forth idx x x' ws hx hr
        ⟨ws', hr', fun j ↦ (ih j (hw j)).mp (hs j)⟩,
      fun ⟨ws', hr', hs'⟩ ↦
        let ⟨ws, hr, hw⟩ := hR.1.2.rel_forth idx x' x ws' hx hr'
        ⟨ws, hr, fun j ↦ (ih j (hw j)).mpr (hs' j)⟩⟩

/-- First-order standard-translation form of Proposition 5.2. -/
theorem stdTrans_invariant_of_bisimulation {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ}
    {R : ∀ s : Sort2, M.frame.carrier s → M'.frame.carrier s → Prop}
    (hR : IsModelBisimulation M M' R) {s : Sort2} {x : M.frame.carrier s}
    {x' : M'.frame.carrier s} (hx : R s x x') (φ : ModalFormula τ s) :
    RealizeSingle M (stdTrans τ φ) x ↔ RealizeSingle M' (stdTrans τ φ) x' := by
  rw [realize_stdTrans_iff, realize_stdTrans_iff]; exact modal_invariant_of_bisimulation hR hx φ

/-! ### Modal Equivalence, Ultrapower Bridge, Saturation Lemma, and Proposition 5.3 -/

/-- Points `x` in `M` and `x'` in `M'` of sort `s` are *modally equivalent* (`M, x ↭ M', x'`) if
they satisfy the exact same sorted modal formulas of sort `s`. -/
def ModalEquiv (M : SortedModel.{u} τ) (M' : SortedModel.{v} τ) (s : Sort2)
    (x : M.frame.carrier s) (x' : M'.frame.carrier s) : Prop :=
  ∀ φ : ModalFormula τ s, M.Sat x φ ↔ M'.Sat x' φ

section ModalEquivAPI
variable {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ} {M₃ : SortedModel.{w} τ} {s : Sort2}
  {x : M.frame.carrier s} {x' : M'.frame.carrier s} {x₃ : M₃.frame.carrier s}
/-- Definitional unfolding of `ModalEquiv`. -/
lemma modalEquiv_def :
    ModalEquiv M M' s x x' = (∀ φ : ModalFormula τ s, M.Sat x φ ↔ M'.Sat x' φ) := by rfl
/-- Characterization of `ModalEquiv`. -/
@[grind =] lemma modalEquiv_iff :
    ModalEquiv M M' s x x' ↔ ∀ φ : ModalFormula τ s, M.Sat x φ ↔ M'.Sat x' φ := by rfl
/-- Reflexivity of modal equivalence. -/
theorem ModalEquiv.refl (M : SortedModel.{u} τ) (s : Sort2) (x : M.frame.carrier s) :
    ModalEquiv M M s x x := fun _ ↦ Iff.rfl
/-- Symmetry of modal equivalence. -/
theorem ModalEquiv.symm (h : ModalEquiv M M' s x x') : ModalEquiv M' M s x' x :=
  fun φ ↦ (h φ).symm
/-- Transitivity of modal equivalence. -/
theorem ModalEquiv.trans (h₁₂ : ModalEquiv M M' s x x') (h₂₃ : ModalEquiv M' M₃ s x' x₃) :
    ModalEquiv M M₃ s x x₃ := fun φ ↦ (h₁₂ φ).trans (h₂₃ φ)
/-- Bisimilar points in sorted models are modally equivalent. -/
theorem modalEquiv_of_bisimilar (h : Bisimilar M M' x x') : ModalEquiv M M' s x x' :=
  let ⟨_, hR, hx⟩ := h; fun φ ↦ modal_invariant_of_bisimulation hR hx φ
private lemma modalEquiv_of_imp (h : ∀ φ : ModalFormula τ s, M.Sat x φ → M'.Sat x' φ) :
    ModalEquiv M M' s x x' :=
  fun φ ↦ ⟨h φ, fun h' ↦ by_contra fun hnot ↦
    (SortedModel.sat_neg M' x' φ).mp (h (.neg φ) ((SortedModel.sat_neg M x φ).mpr hnot)) h'⟩
end ModalEquivAPI

namespace SortedModel

/-- Canonical `(sortedLang τ)`-isomorphism between `(M.ultrapower U).toMSStructure` and
`MSUltrapower U M.frame.carrier`. -/
def ultrapowerMSEquiv {I : Type w} (U : Ultrafilter I) (M : SortedModel.{u} τ) :
    @MSLanguage.Equiv Sort2 (sortedLang τ) (M.ultrapower U).frame.carrier
      (MSUltrapower U M.frame.carrier) (M.ultrapower U).toMSStructure
      (@MSReducedProduct.instMSStructure Sort2 (sortedLang τ) I (U : Filter I)
        (fun _ ↦ M.frame.carrier) (fun _ ↦ M.toMSStructure)) :=
  let _ := M.toMSStructure; let _ := (M.ultrapower U).toMSStructure
  { toEquiv := M.ultrapowerEquiv U
    map_fun' := fun {_ _ _} f _ ↦ PEmpty.elim f
    map_rel' := fun {_ σ} R x ↦ by
      choose fs hfs using fun k ↦ M.ultrapowerMk_surjective U (σ k) (x k)
      have hx : (fun k ↦ M.ultrapowerEquiv U (σ k) (x k)) =
          fun k ↦ (fs k : MSUltrapower U M.frame.carrier (σ k)) :=
        funext fun k ↦ by rw [← hfs k]; exact M.ultrapowerEquiv_mk U (fs k)
      rw [hx, MSReducedProduct.mem_relMap_coe_iff]
      cases R with
      | inc =>
        simp only [M.toMSStructure_relMap_inc, (M.ultrapower U).toMSStructure_relMap_inc,
          ← hfs 0, ← hfs 1]
        exact (M.ultrapower_inc_iff U (fs 0) (fs 1)).symm
      | opRel idx =>
        have hxs : (fun j : Fin (τ.dist idx).arity ↦ x j.succ) =
            fun j : Fin (τ.dist idx).arity ↦ M.ultrapowerMk U (fs j.succ) :=
          funext fun j ↦ (hfs j.succ).symm
        simp only [M.toMSStructure_relMap_opRel, (M.ultrapower U).toMSStructure_relMap_opRel,
          ← hfs 0, hxs]
        exact (M.ultrapower_rel_iff U idx (fs 0) (fun j ↦ fs j.succ)).symm
      | prop s k =>
        cases s with
        | one =>
          simp only [M.toMSStructure_relMap_prop_one,
            (M.ultrapower U).toMSStructure_relMap_prop_one, ← hfs 0]
          exact (M.ultrapowerMk_mem_valOne_iff U k (fs 0)).symm
        | partial_ =>
          simp only [M.toMSStructure_relMap_prop_partial,
            (M.ultrapower U).toMSStructure_relMap_prop_partial, ← hfs 0]
          exact (M.ultrapowerMk_mem_valPartial_iff U k (fs 0)).symm }

/-- Evaluation of `SortedModel.ultrapowerMSEquiv` agrees with `SortedModel.ultrapowerEquiv`. -/
@[simp, grind =] lemma ultrapowerMSEquiv_apply {I : Type w} (U : Ultrafilter I)
    (M : SortedModel.{u} τ) (s : Sort2) (x : (M.ultrapower U).frame.carrier s) :
    M.ultrapowerMSEquiv U s x = M.ultrapowerEquiv U s x := by rfl

/-- Any countably incomplete ultrapower of a `SortedModel` is multi-sorted $\omega$-saturated. -/
theorem isMSOmegaSaturated_ultrapower_of_isCountablyIncomplete {I : Type w} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : SortedModel.{u} τ) :
    @IsMSOmegaSaturated Sort2 (sortedLang τ) (M.ultrapower U).frame.carrier
      (M.ultrapower U).toMSStructure := by
  let _ := M.toMSStructure; let _ := (M.ultrapower U).toMSStructure
  exact (msEquiv_isMSOmegaSaturated_iff (M.ultrapowerMSEquiv U)).mpr
    (isMSOmegaSaturated_msUltrapower_of_isCountablyIncomplete (sortedLang τ) hU M.frame.carrier)

/-- Corollary 4.5 for `SortedModel`: realization of any unary `sortedLang τ`-formula at a constant
section in `M.ultrapower U` agrees with realization at the original point in `M`. -/
theorem realizeSingle_ultrapowerConst_iff {I : Type w} (U : Ultrafilter I) (M : SortedModel.{u} τ)
    {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) (x : M.frame.carrier s) :
    RealizeSingle (M.ultrapower U) Φ (M.ultrapowerConst U x) ↔ RealizeSingle M Φ x := by
  let _ := M.toMSStructure; let _ := (M.ultrapower U).toMSStructure
  have h1 := (M.ultrapowerMSEquiv U).realize_boundedFormula Φ
    (SingleVar.val (M.ultrapowerConst U x)) BVar.elimNil
  have hv1 : (fun r a ↦ M.ultrapowerMSEquiv U r (SingleVar.val (M.ultrapowerConst U x) r a)) =
      fun r a ↦ MSUltrapower.const U M.frame.carrier r (SingleVar.val x r a) := by
    funext _ a; cases a
    rw [SingleVar.val_self, SingleVar.val_self, M.ultrapowerMSEquiv_apply, M.ultrapowerEquiv_const]
  rw [hv1, BVar.eq_elimNil (fun ⦃r⦄ u ↦ M.ultrapowerMSEquiv U r (BVar.elimNil u))] at h1
  rw [realizeSingle_iff, realizeSingle_def]
  exact h1.symm.trans (msUltrapower_realize_formula_const_iff U Φ (SingleVar.val x))

end SortedModel

/-! #### Saturation Induction Helpers for `ModalEquiv` -/

section SaturationHelpers

private def prependSorts' : (m : ℕ) → (Fin m → Sort2) → List Sort2 → List Sort2
  | 0, _, Γ => Γ | m + 1, σ, Γ => σ 0 :: prependSorts' m (fun t ↦ σ t.succ) Γ
private def shiftBVar' : ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2} {r : Sort2},
    BVar Γ r → BVar (prependSorts' m σ Γ) r
  | 0, _, _, _, u => u | _ + 1, _, _, _, u => .succ (shiftBVar' u)
private def argBVar' : ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2} (t : Fin m),
    BVar (prependSorts' m σ Γ) (σ t)
  | 0, _, _, t => t.elim0 | _ + 1, _, _, t => Fin.cases .zero (fun k ↦ .succ (argBVar' k)) t
private def exMany' {L : MSLanguage.{v, 0, 0} Sort2} {α : Sort2 → Type} :
    ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2},
      L.MSBoundedFormula α (prependSorts' m σ Γ) → L.MSBoundedFormula α Γ
  | 0, _, _, ψ => ψ | _ + 1, σ, _, ψ => exMany' (ψ.ex (σ 0))
private def consMany' {N : Sort2 → Type v} : ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2},
    (∀ t : Fin m, N (σ t)) → (∀ ⦃r⦄, BVar Γ r → N r) →
      ∀ ⦃r⦄, BVar (prependSorts' m σ Γ) r → N r
  | 0, _, _, _, xs => xs
  | _ + 1, _, _, ws, xs => BVar.cons (ws 0) (consMany' (fun t ↦ ws t.succ) xs)
private lemma consMany'_shiftBVar' {N : Sort2 → Type v} :
    ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2} (ws : ∀ t : Fin m, N (σ t))
      (xs : ∀ ⦃r⦄, BVar Γ r → N r) {r : Sort2} (u : BVar Γ r),
      consMany' ws xs (shiftBVar' u) = xs u
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, ws, xs, _, u => consMany'_shiftBVar' (fun t ↦ ws t.succ) xs u
private lemma consMany'_argBVar' {N : Sort2 → Type v} :
    ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2} (ws : ∀ t : Fin m, N (σ t))
      (xs : ∀ ⦃r⦄, BVar Γ r → N r) (t : Fin m), consMany' ws xs (argBVar' t) = ws t
  | 0, _, _, _, _, t => t.elim0
  | _ + 1, _, _, ws, xs, t => Fin.cases rfl (fun k ↦ consMany'_argBVar' (fun i ↦ ws i.succ) xs k) t
private def conjFin' {L : MSLanguage.{v, 0, 0} Sort2} {α : Sort2 → Type} {Γ : List Sort2} :
    ∀ {m : ℕ}, (Fin m → L.MSBoundedFormula α Γ) → L.MSBoundedFormula α Γ
  | 0, _ => ⊤ | _ + 1, ψs => ψs 0 ⊓ conjFin' (fun t ↦ ψs t.succ)

private lemma realize_exMany' {L : MSLanguage.{v, 0, 0} Sort2} {N : Sort2 → Type v}
    [L.MSStructure N] {α : Sort2 → Type} : ∀ {m : ℕ} {σ : Fin m → Sort2} {Γ : List Sort2}
      (ψ : L.MSBoundedFormula α (prependSorts' m σ Γ))
      (val : ∀ r, α r → N r) (xs : ∀ ⦃r⦄, BVar Γ r → N r),
      (exMany' ψ).Realize val xs ↔ ∃ ws : ∀ t : Fin m, N (σ t), ψ.Realize val (consMany' ws xs)
  | 0, _, _, _, _, _ => ⟨fun h ↦ ⟨fun t ↦ t.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m + 1, σ, Γ, ψ, val, xs => by
    change (exMany' (m := m) (σ := fun t ↦ σ t.succ) (ψ.ex (σ 0))).Realize val xs ↔ _
    rw [realize_exMany' (L := L) (N := N) (m := m) (σ := fun t ↦ σ t.succ) (Γ := Γ)]
    exact ⟨fun ⟨ws', h⟩ ↦ let ⟨w₀, hw₀⟩ := MSBoundedFormula.realize_ex.mp h; ⟨Fin.cons w₀ ws', hw₀⟩,
      fun ⟨ws, h⟩ ↦ ⟨fun t ↦ ws t.succ, MSBoundedFormula.realize_ex.mpr ⟨ws 0, h⟩⟩⟩

private lemma realize_conjFin' {L : MSLanguage.{v, 0, 0} Sort2} {N : Sort2 → Type v}
    [L.MSStructure N] {α : Sort2 → Type} {Γ : List Sort2} :
    ∀ {m : ℕ} (ψs : Fin m → L.MSBoundedFormula α Γ)
      (val : ∀ r, α r → N r) (xs : ∀ ⦃r⦄, BVar Γ r → N r),
      (conjFin' ψs).Realize val xs ↔ ∀ t : Fin m, (ψs t).Realize val xs
  | 0, _, _, _ => by simp only [conjFin', MSBoundedFormula.realize_top, IsEmpty.forall_iff]
  | m + 1, ψs, val, xs => by
    simp only [conjFin', MSBoundedFormula.realize_inf,
      realize_conjFin' (L := L) (N := N) (m := m) (fun t ↦ ψs t.succ) val xs]
    exact ⟨fun ⟨h0, hs⟩ t ↦ Fin.cases h0 hs t, fun h ↦ ⟨h 0, fun t ↦ h t.succ⟩⟩

private def modalBForm {M' : SortedModel.{v} τ} (C : ∀ r, Set (M'.frame.carrier r))
    {Γ : List Sort2} {s : Sort2} (u : BVar Γ s) (φ : ModalFormula τ s) :
    (sortedLang τ)[[fun r ↦ ↥(C r)]].MSBoundedFormula (fun _ ↦ Empty) Γ :=
  ((sortedLang τ).lhomWithConstants (fun r ↦ ↥(C r))).onBoundedFormula
    (stdTransAux (α := fun _ ↦ Empty) (Γ := Γ) (.var (.inr u)) φ)

private lemma realize_modalBForm (M' : SortedModel.{v} τ) (C : ∀ r, Set (M'.frame.carrier r))
    {Γ : List Sort2} {s : Sort2} (u : BVar Γ s) (φ : ModalFormula τ s)
    (xs : ∀ ⦃r⦄, BVar Γ r → M'.frame.carrier r) :
    @MSBoundedFormula.Realize Sort2 (sortedLang τ)[[fun r ↦ ↥(C r)]] M'.frame.carrier
      (@instMSStructureSetConstants Sort2 (sortedLang τ) _ M'.toMSStructure C)
      (fun _ ↦ Empty) Γ (modalBForm C u φ) (fun _ ↦ Empty.elim) xs ↔ M'.Sat (xs u) φ := by
  let _ := M'.toMSStructure
  rw [modalBForm, LHom.realize_onBoundedFormula, realize_stdTransAux_iff]; rfl

private lemma finite_sigma_of_set {M' : SortedModel.{v} τ}
    (S : Set (Σ r : Sort2, M'.frame.carrier r)) (hS : S.Finite) :
    Finite (Σ r : Sort2, ↥({ y : M'.frame.carrier r | (⟨r, y⟩ : Σ _, _) ∈ S })) := by
  have _ : Finite ↥S := hS.to_subtype
  exact Finite.of_equiv ↥S ⟨fun ⟨⟨r, y⟩, hy⟩ ↦ ⟨r, ⟨y, hy⟩⟩, fun ⟨r, ⟨y, hy⟩⟩ ↦ ⟨⟨r, y⟩, hy⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma exists_list_of_finset {α β : Type*} {P : β → Prop} {f : β → α}
    (F : Finset α) (hF : ∀ ξ ∈ F, ∃ b : β, P b ∧ f b = ξ) :
    ∃ l : List β, (∀ b ∈ l, P b) ∧ ∀ ξ ∈ F, ∃ b ∈ l, f b = ξ := by
  classical
  choose g hgP hgeq using fun p : ↥F ↦ hF p.1 p.2
  exact ⟨F.attach.toList.map g,
    fun _ hb ↦ let ⟨p, _, hp⟩ := List.mem_map.mp hb; hp ▸ hgP p,
    fun ξ hξ ↦ ⟨g ⟨ξ, hξ⟩,
      List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ ⟨ξ, hξ⟩)), hgeq ⟨ξ, hξ⟩⟩⟩

private lemma saturate_single_prop {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ}
    (hM' : @IsMSOmegaSaturated Sort2 (sortedLang τ) M'.frame.carrier M'.toMSStructure)
    (C : ∀ r, Set (M'.frame.carrier r)) (hC : Finite (Σ r, ↥(C r)))
    {s₀ : Sort2} (y : M.frame.carrier s₀) (P : M'.frame.carrier s₀ → Prop)
    (pForm : (sortedLang τ)[[fun r ↦ ↥(C r)]].MSBoundedFormula (fun _ ↦ Empty) [s₀])
    (hp : ∀ y', @MSBoundedFormula.Realize Sort2 (sortedLang τ)[[fun r ↦ ↥(C r)]] M'.frame.carrier
      (@instMSStructureSetConstants Sort2 (sortedLang τ) _ M'.toMSStructure C)
      (fun _ ↦ Empty) [s₀] pForm (fun _ ↦ Empty.elim) (BVar.cons y' BVar.elimNil) ↔ P y')
    (hdia : ∀ l : List (ModalFormula τ s₀), (∀ φ ∈ l, M.Sat y φ) →
      ∃ y', P y' ∧ M'.Sat y' (ModalFormula.listAnd l)) :
    ∃ y', P y' ∧ ModalEquiv M M' s₀ y y' := by
  let _ := M'.toMSStructure
  let Γ_type : Set ((sortedLang τ)[[fun r ↦ ↥(C r)]].MSBoundedFormula (fun _ ↦ Empty) [s₀]) :=
    insert pForm (modalBForm C .zero '' { φ : ModalFormula τ s₀ | M.Sat y φ })
  obtain ⟨y', hy'⟩ := (isMSOmegaSaturated_iff.mp hM') C hC s₀ Γ_type fun Γ₀ hΓ₀ ↦ by
    classical
    obtain ⟨l, hl_sat, hl_cov⟩ := exists_list_of_finset
      (Γ₀.filter fun ξ ↦ ∃ φ : ModalFormula τ s₀, M.Sat y φ ∧ modalBForm C .zero φ = ξ)
      fun _ hξ ↦ (Finset.mem_filter.mp hξ).2
    obtain ⟨y', hPy', hy'_sat⟩ := hdia l hl_sat
    refine ⟨y', fun ξ hξ ↦ ?_⟩
    rcases hΓ₀ hξ with rfl | ⟨φ, hφ, rfl⟩
    · exact (hp y').mpr hPy'
    · obtain ⟨φ', hφ'l, hφ'eq⟩ := hl_cov _ (Finset.mem_filter.mpr ⟨hξ, φ, hφ, rfl⟩)
      rw [← hφ'eq, realize_modalBForm, BVar.cons_zero]
      exact (SortedModel.sat_listAnd M' y' l).mp hy'_sat φ' hφ'l
  exact ⟨y', (hp y').mp (hy' pForm (Set.mem_insert _ _)), modalEquiv_of_imp fun φ hφ ↦
    (realize_modalBForm M' C .zero φ _).mp
      (hy' (modalBForm C .zero φ) (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))⟩

private lemma rel_forth_modalEquiv_of_isMSOmegaSaturated {M : SortedModel.{u} τ}
    {M' : SortedModel.{v} τ}
    (hM' : @IsMSOmegaSaturated Sort2 (sortedLang τ) M'.frame.carrier M'.toMSStructure)
    (idx : Fin τ.numOps) (x : M.frame.carrier (τ.dist idx).outSort)
    (x' : M'.frame.carrier (τ.dist idx).outSort)
    (ws : ∀ j : Fin (τ.dist idx).arity, M.frame.carrier ((τ.dist idx).argSort j))
    (hx : ModalEquiv M M' _ x x') (hrel : M.frame.rel idx x ws) :
    ∃ ws' : ∀ j : Fin (τ.dist idx).arity, M'.frame.carrier ((τ.dist idx).argSort j),
      M'.frame.rel idx x' ws' ∧ ∀ j, ModalEquiv M M' _ (ws j) (ws' j) := by
  let n := (τ.dist idx).arity; let σ := (τ.dist idx).argSort; let s_out := (τ.dist idx).outSort
  let C' := M'.frame.carrier
  suffices hstep : ∀ (k : ℕ) (_ : k ≤ n),
      ∃ us' : ∀ j : Fin n, j.1 < k → C' (σ j),
        (∀ j (hj : j.1 < k), ModalEquiv M M' (σ j) (ws j) (us' j hj)) ∧
        (∀ ψs : ∀ j : Fin n, k ≤ j.1 → ModalFormula τ (σ j),
          (∀ j (hj : k ≤ j.1), M.Sat (ws j) (ψs j hj)) →
          ∃ vs' : ∀ j : Fin n, C' (σ j), M'.frame.rel idx x' vs' ∧
            (∀ j (hj : j.1 < k), vs' j = us' j hj) ∧
            (∀ j (hj : k ≤ j.1), M'.Sat (vs' j) (ψs j hj))) by
    obtain ⟨us', heq, hcomp⟩ := hstep n (le_refl n)
    obtain ⟨vs', hrel', hagree, -⟩ := hcomp (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.isLt))
      (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.isLt))
    exact ⟨vs', hrel', fun j ↦ (hagree j j.isLt) ▸ heq j j.isLt⟩
  intro k; induction k with
  | zero =>
    intro _
    refine ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun ψs hψs ↦ ?_⟩
    obtain ⟨vs', hrel', hsat'⟩ := (SortedModel.sat_dia M' idx x' _).mp ((hx _).mp
      ((SortedModel.sat_dia M idx x _).mpr ⟨ws, hrel, fun j ↦ hψs j (Nat.zero_le _)⟩))
    exact ⟨vs', hrel', fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun j _ ↦ hsat' j⟩
  | succ k ih =>
    intro hkn; have hk : k < n := Nat.lt_of_succ_le hkn
    obtain ⟨us', heq, hcomp⟩ := ih (Nat.le_of_lt hk)
    let k₀ : Fin n := ⟨k, hk⟩
    let S : Set (Σ r : Sort2, C' r) :=
      insert ⟨s_out, x'⟩ (Set.range fun p : { j : Fin n // j.1 < k } ↦ ⟨σ p.1, us' p.1 p.2⟩)
    let C : ∀ r, Set (C' r) := fun r ↦ { y | (⟨r, y⟩ : Σ _, _) ∈ S }
    have hC : Finite (Σ r : Sort2, ↥(C r)) := finite_sigma_of_set S ((Set.finite_range _).insert _)
    let LC := (sortedLang τ)[[fun r ↦ ↥(C r)]]; let Γ := prependSorts' n σ [σ k₀]
    let relTerm (j : Fin n) : LC.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (σ j) :=
      if hlt : j.1 < k then
        conTerm (L := sortedLang τ)
          (⟨us' j hlt, Set.mem_insert_of_mem _ ⟨⟨j, hlt⟩, rfl⟩⟩ : ↥(C (σ j)))
      else if heqk : k₀ = j then
        congrArg σ heqk ▸ MSTerm.var (.inr (shiftBVar' (m := n) (σ := σ) BVar.zero))
      else MSTerm.var (.inr (argBVar' (m := n) (σ := σ) (Γ := [σ k₀]) j))
    let relForm : LC.MSBoundedFormula (fun _ ↦ Empty) Γ :=
      MSBoundedFormula.rel (((sortedLang τ).lhomWithConstants _).onRelation (SortedRel.opRel idx))
        (Fin.cons (α := fun i : Fin (n + 1) ↦ LC.MSTerm (fun r ↦ Empty ⊕ BVar Γ r)
            (Fin.cons (α := fun _ ↦ Sort2) s_out σ i))
          (conTerm (L := sortedLang τ) (⟨x', Set.mem_insert _ _⟩ : ↥(C s_out))) relTerm)
    let conjAt (ψs : ∀ j : Fin n, k + 1 ≤ j.1 → ModalFormula τ (σ j)) (j : Fin n) :
        LC.MSBoundedFormula (fun _ ↦ Empty) Γ :=
      if hge : k + 1 ≤ j.1 then
        modalBForm C (argBVar' (m := n) (σ := σ) (Γ := [σ k₀]) j) (ψs j hge) else ⊤
    let tailForm (ψs : ∀ j : Fin n, k + 1 ≤ j.1 → ModalFormula τ (σ j)) :
        LC.MSBoundedFormula (fun _ ↦ Empty) [σ k₀] :=
      exMany' (relForm ⊓ conjFin' (m := n) (conjAt ψs))
    let _ := M'.toMSStructure
    have htail_realize : ∀ (ψs : ∀ j : Fin n, k + 1 ≤ j.1 → ModalFormula τ (σ j)) (u_k : C' (σ k₀)),
        (tailForm ψs).Realize (M := C') (fun _ ↦ Empty.elim) (BVar.cons u_k BVar.elimNil) ↔
          ∃ vs' : ∀ j : Fin n, C' (σ j), M'.frame.rel idx x' vs' ∧
            (∀ j (hj : j.1 < k), vs' j = us' j hj) ∧ vs' k₀ = u_k ∧
            (∀ j (hj : k + 1 ≤ j.1), M'.Sat (vs' j) (ψs j hj)) := fun ψs u_k ↦ by
      let eval (ws' : ∀ j : Fin n, C' (σ j)) (j : Fin n) : C' (σ j) :=
        if hlt : j.1 < k then us' j hlt
        else if heqk : k₀ = j then congrArg σ heqk ▸ u_k else ws' j
      have hrel_eval : ∀ ws' : ∀ j : Fin n, C' (σ j),
          relForm.Realize (M := C') (fun _ ↦ Empty.elim)
            (consMany' ws' (BVar.cons u_k BVar.elimNil)) ↔ M'.frame.rel idx x' (eval ws') := by
        intro ws'; dsimp only [relForm]
        rw [MSBoundedFormula.realize_rel, LHom.map_onRelation, M'.toMSStructure_relMap_opRel]
        refine Eq.to_iff (congrArg (M'.frame.rel idx x') (funext fun j ↦ ?_))
        change (relTerm j).realize (M := C') _ = eval ws' j
        dsimp only [relTerm, eval]; split_ifs with hlt heqk
        · rfl
        · subst heqk
          simp only [MSTerm.realize_var, Sum.elim_inr, consMany'_shiftBVar', BVar.cons_zero]
        · exact consMany'_argBVar' ws' _ j
      have hconj_eval : ∀ ws' : ∀ j : Fin n, C' (σ j),
          (conjFin' (conjAt ψs)).Realize (M := C') (fun _ ↦ Empty.elim)
            (consMany' ws' (BVar.cons u_k BVar.elimNil)) ↔
            ∀ j (hj : k + 1 ≤ j.1), M'.Sat (ws' j) (ψs j hj) := fun ws' ↦ by
        rw [realize_conjFin']; refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
        · have hj' := h j; dsimp only [conjAt] at hj'
          rwa [dite_eq_left hj, realize_modalBForm, consMany'_argBVar'] at hj'
        · dsimp only [conjAt]; split_ifs with hge
          · rw [realize_modalBForm, consMany'_argBVar']; exact h j hge
          · exact MSBoundedFormula.realize_top.mpr trivial
      dsimp only [tailForm]; rw [realize_exMany']; constructor
      · rintro ⟨ws', h⟩; rw [MSBoundedFormula.realize_inf, hrel_eval, hconj_eval] at h
        refine ⟨eval ws', h.1, fun j hj ↦ dite_eq_left hj, ?_, fun j hj ↦ ?_⟩
        · dsimp only [eval]; rw [dite_eq_right (Nat.lt_irrefl k), dite_eq_left rfl]
        · have hne : ¬ k₀ = j := fun he ↦ by
            have hv := congrArg Fin.val he; dsimp only [k₀] at hv; omega
          dsimp only [eval]; rw [dite_eq_right (by omega), dite_eq_right hne]; exact h.2 j hj
      · rintro ⟨vs', hrel', h1, h2, h3⟩
        have hev : eval vs' = vs' := funext fun j ↦ by
          dsimp only [eval]; split_ifs with hlt heqk
          · exact (h1 j hlt).symm
          · subst heqk; exact h2.symm
          · rfl
        exact ⟨vs', MSBoundedFormula.realize_inf.mpr
          ⟨(hrel_eval vs').mpr (hev.symm ▸ hrel'), (hconj_eval vs').mpr h3⟩⟩
    let Γ₁ : Set (LC.MSBoundedFormula (fun _ ↦ Empty) [σ k₀]) :=
      modalBForm C (Γ := [σ k₀]) .zero '' { θ : ModalFormula τ (σ k₀) | M.Sat (ws k₀) θ }
    let Γ₂ : Set (LC.MSBoundedFormula (fun _ ↦ Empty) [σ k₀]) :=
      tailForm '' { ψs : ∀ j : Fin n, k + 1 ≤ j.1 → ModalFormula τ (σ j) |
        ∀ j hj, M.Sat (ws j) (ψs j hj) }
    obtain ⟨u_k, hu_k⟩ := (isMSOmegaSaturated_iff.mp hM') C hC (σ k₀) (Γ₁ ∪ Γ₂) fun Γ₀ hΓ₀ ↦ by
      classical
      obtain ⟨l₁, hl₁_sat, hl₁_cov⟩ := exists_list_of_finset (Γ₀.filter (· ∈ Γ₁))
        fun _ hξ ↦ (Finset.mem_filter.mp hξ).2
      obtain ⟨l₂, hl₂_sat, hl₂_cov⟩ := exists_list_of_finset (Γ₀.filter (· ∈ Γ₂))
        fun _ hξ ↦ (Finset.mem_filter.mp hξ).2
      let Φs : ∀ j : Fin n, k ≤ j.1 → ModalFormula τ (σ j) := fun j hj ↦
        if heqk : k₀ = j then congrArg σ heqk ▸ ModalFormula.listAnd l₁
        else
          have hge : k + 1 ≤ j.1 := by have hne : k ≠ j.1 := fun h ↦ heqk (Fin.ext h); omega
          ModalFormula.listAnd (l₂.map fun ψs ↦ ψs j hge)
      obtain ⟨vs', hrel', hagree, hsat'⟩ := hcomp Φs fun j hj ↦ by
        dsimp only [Φs]; split_ifs with heqk
        · subst heqk; exact (SortedModel.sat_listAnd M _ _).mpr hl₁_sat
        · refine (SortedModel.sat_listAnd M _ _).mpr fun _ hφ ↦ ?_
          rcases List.mem_map.mp hφ with ⟨ψs, hψs, rfl⟩; exact hl₂_sat ψs hψs j _
      refine ⟨vs' k₀, fun ξ hξ ↦ ?_⟩
      rcases hΓ₀ hξ with h₁ | h₂
      · obtain ⟨θ, hθl, rfl⟩ := hl₁_cov ξ (Finset.mem_filter.mpr ⟨hξ, h₁⟩)
        rw [realize_modalBForm, BVar.cons_zero]
        have hk_sat := hsat' k₀ (le_refl k)
        dsimp only [Φs] at hk_sat; rw [dite_eq_left rfl, SortedModel.sat_listAnd] at hk_sat
        exact hk_sat θ hθl
      · obtain ⟨ψs, hψsl, rfl⟩ := hl₂_cov ξ (Finset.mem_filter.mpr ⟨hξ, h₂⟩)
        rw [htail_realize]; refine ⟨vs', hrel', hagree, rfl, fun j hj ↦ ?_⟩
        have hne : ¬ k₀ = j := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [k₀] at hv; omega
        have hj_sat := hsat' j (Nat.le_of_succ_le hj)
        dsimp only [Φs] at hj_sat; rw [dite_eq_right hne, SortedModel.sat_listAnd] at hj_sat
        exact hj_sat (ψs j hj) (List.mem_map_of_mem hψsl)
    have hu_k_equiv : ModalEquiv M M' (σ k₀) (ws k₀) u_k := modalEquiv_of_imp fun θ hθ ↦
      (realize_modalBForm M' C .zero θ _).mp (hu_k (modalBForm C .zero θ) (Or.inl ⟨θ, hθ, rfl⟩))
    let us'' : ∀ j : Fin n, j.1 < k + 1 → C' (σ j) := fun j hj ↦
      if hlt : j.1 < k then us' j hlt
      else congrArg σ (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hj hlt).symm : k₀ = j) ▸ u_k
    refine ⟨us'', fun j hj ↦ ?_, fun ψs hψs ↦ ?_⟩
    · dsimp only [us'']; split_ifs with hlt
      · exact heq j hlt
      · cases (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hj hlt).symm : k₀ = j); exact hu_k_equiv
    · obtain ⟨vs', hrel', hagree, hvk, hsat'⟩ :=
        (htail_realize ψs u_k).mp (hu_k (tailForm ψs) (Or.inr ⟨ψs, hψs, rfl⟩))
      refine ⟨vs', hrel', fun j hj ↦ ?_, hsat'⟩
      dsimp only [us'']; split_ifs with hlt
      · exact hagree j hlt
      · cases (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hj hlt).symm : k₀ = j); exact hvk

end SaturationHelpers

/-- If `M'` is multi-sorted $\omega$-saturated, then modal equivalence `ModalEquiv M M'` is a
sorted simulation from `M.frame` to `M'.frame`. -/
theorem isSortedSimulation_modalEquiv_of_isMSOmegaSaturated {M : SortedModel.{u} τ}
    {M' : SortedModel.{v} τ}
    (hM' : @IsMSOmegaSaturated Sort2 (sortedLang τ) M'.frame.carrier M'.toMSStructure) :
    IsSortedSimulation M.frame M'.frame (ModalEquiv M M') where
  inc_one a a' b ha hinc := by
    let _ := M'.toMSStructure
    let S : Set (Σ r : Sort2, M'.frame.carrier r) := {⟨.one, a'⟩}
    let C : ∀ r, Set (M'.frame.carrier r) := fun r ↦ { y | (⟨r, y⟩ : Σ _, _) ∈ S }
    refine saturate_single_prop (s₀ := .partial_) hM' C
      (finite_sigma_of_set S (Set.finite_singleton _)) b (fun b' ↦ M'.frame.inc a' b')
      (MSBoundedFormula.rel (((sortedLang τ).lhomWithConstants _).onRelation SortedRel.inc)
        (Fin.cons (α := fun i : Fin 2 ↦ _ [[fun r ↦ ↥(C r)]].MSTerm
            (fun r ↦ Empty ⊕ BVar [.partial_] r) (![.one, .partial_] i))
          (conTerm (L := sortedLang τ) (⟨a', rfl⟩ : ↥(C .one)))
          (Fin.cons (.var (.inr .zero)) fun i ↦ i.elim0)))
      (fun _ ↦ by
        rw [MSBoundedFormula.realize_rel, LHom.map_onRelation, M'.toMSStructure_relMap_inc]; rfl)
      (fun l hl ↦ (SortedModel.sat_diaI_one M' a' _).mp ((ha _).mp
        ((SortedModel.sat_diaI_one M a _).mpr ⟨b, hinc, (SortedModel.sat_listAnd M b l).mpr hl⟩)))
  inc_partial b b' a hb hinc := by
    let _ := M'.toMSStructure
    let S : Set (Σ r : Sort2, M'.frame.carrier r) := {⟨.partial_, b'⟩}
    let C : ∀ r, Set (M'.frame.carrier r) := fun r ↦ { y | (⟨r, y⟩ : Σ _, _) ∈ S }
    refine saturate_single_prop (s₀ := .one) hM' C
      (finite_sigma_of_set S (Set.finite_singleton _)) a (fun a' ↦ M'.frame.inc a' b')
      (MSBoundedFormula.rel (((sortedLang τ).lhomWithConstants _).onRelation SortedRel.inc)
        (Fin.cons (α := fun i : Fin 2 ↦ _ [[fun r ↦ ↥(C r)]].MSTerm
            (fun r ↦ Empty ⊕ BVar [.one] r) (![.one, .partial_] i))
          (.var (.inr .zero))
          (Fin.cons (conTerm (L := sortedLang τ) (⟨b', rfl⟩ : ↥(C .partial_))) fun i ↦ i.elim0)))
      (fun _ ↦ by
        rw [MSBoundedFormula.realize_rel, LHom.map_onRelation, M'.toMSStructure_relMap_inc]; rfl)
      (fun l hl ↦ (SortedModel.sat_diaI_partial M' b' _).mp ((hb _).mp
        ((SortedModel.sat_diaI_partial M b _).mpr
          ⟨a, hinc, (SortedModel.sat_listAnd M a l).mpr hl⟩)))
  rel_forth := rel_forth_modalEquiv_of_isMSOmegaSaturated hM'

/-- Between any two multi-sorted $\omega$-saturated sorted models, modal equivalence is a model
bisimulation. -/
theorem isModelBisimulation_modalEquiv_of_isMSOmegaSaturated {M : SortedModel.{u} τ}
    {M' : SortedModel.{v} τ}
    (hM : @IsMSOmegaSaturated Sort2 (sortedLang τ) M.frame.carrier M.toMSStructure)
    (hM' : @IsMSOmegaSaturated Sort2 (sortedLang τ) M'.frame.carrier M'.toMSStructure) :
    IsModelBisimulation M M' (ModalEquiv M M') := by
  have hback : IsSortedSimulation M'.frame M.frame (fun s y x ↦ ModalEquiv M M' s x y) := by
    have heq : ModalEquiv M' M = fun s y x ↦ ModalEquiv M M' s x y := by
      funext s y x; exact propext ⟨ModalEquiv.symm, ModalEquiv.symm⟩
    exact heq ▸ isSortedSimulation_modalEquiv_of_isMSOmegaSaturated (M := M') (M' := M) hM
  exact ⟨⟨isSortedSimulation_modalEquiv_of_isMSOmegaSaturated hM', hback⟩,
    fun i a a' ha ↦ by simpa only [SortedModel.sat_var_one] using ha (.var .one i),
    fun i b b' hb ↦ by simpa only [SortedModel.sat_var_partial] using hb (.var .partial_ i)⟩

/-- If `(M, x)` and `(M', x')` are modally equivalent and `U` is a countably incomplete
ultrafilter, then their constant images in `M.ultrapower U` and `M'.ultrapower U` remain modally
equivalent and modal equivalence on the ultrapowers is a model bisimulation (`arXiv:2001.00232`,
Proposition 5.3). -/
theorem modalEquiv_ultrapower_isBisimulation {I : Type w} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ}
    {s : Sort2} {x : M.frame.carrier s} {x' : M'.frame.carrier s} (heq : ModalEquiv M M' s x x') :
    ModalEquiv (M.ultrapower U) (M'.ultrapower U) s
        (M.ultrapowerConst U x) (M'.ultrapowerConst U x') ∧
      IsModelBisimulation (M.ultrapower U) (M'.ultrapower U)
        (ModalEquiv (M.ultrapower U) (M'.ultrapower U)) :=
  ⟨fun φ ↦ by rw [M.sat_ultrapowerConst_iff, M'.sat_ultrapowerConst_iff]; exact heq φ,
   isModelBisimulation_modalEquiv_of_isMSOmegaSaturated
     (M.isMSOmegaSaturated_ultrapower_of_isCountablyIncomplete hU)
     (M'.isMSOmegaSaturated_ultrapower_of_isCountablyIncomplete hU)⟩

/-- Modally equivalent pointed sorted models become bisimilar in any countably incomplete
ultrafilter ultrapower. -/
theorem bisimilar_ultrapowerConst_of_modalEquiv {I : Type w} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) {M : SortedModel.{u} τ} {M' : SortedModel.{v} τ}
    {s : Sort2} {x : M.frame.carrier s} {x' : M'.frame.carrier s} (heq : ModalEquiv M M' s x x') :
    Bisimilar (M.ultrapower U) (M'.ultrapower U)
      (M.ultrapowerConst U x) (M'.ultrapowerConst U x') :=
  let ⟨heqU, hbisim⟩ := modalEquiv_ultrapower_isBisimulation hU heq
  ⟨ModalEquiv (M.ultrapower U) (M'.ultrapower U), hbisim, heqU⟩

/-! ### Lemma 5.4: Bisimulation-Invariant Formulas Are Entailed by Their Modal Consequences -/

/-- A unary sorted first-order formula `Φ` of sort `s` is *bisimulation invariant* in universe `u`
if every model bisimulation between models in `SortedModel.{u} τ` preserves and reflects `Φ`. -/
def IsBisimulationInvariant {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) : Prop :=
  ∀ (M M' : SortedModel.{u} τ) (R : ∀ r : Sort2, M.frame.carrier r → M'.frame.carrier r → Prop),
    IsModelBisimulation M M' R → ∀ (x : M.frame.carrier s) (x' : M'.frame.carrier s),
      R s x x' → (RealizeSingle M Φ x ↔ RealizeSingle M' Φ x')

/-- The set of sorted modal consequences of `Φ` across models in universe `u`. -/
def modalConseq {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    Set (ModalFormula τ s) :=
  { φ | ∀ (M : SortedModel.{u} τ) (x : M.frame.carrier s), RealizeSingle M Φ x → M.Sat x φ }

/-- The set `m¹_s(Φ)` of first-order standard translations of modal `s`-consequences of `Φ`
(`arXiv:2001.00232`, Section 5.1, line 674). -/
def modalConseqFO {s : Sort2} (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    Set ((sortedLang τ).MSFormula (SingleVar s)) :=
  stdTrans τ '' modalConseq.{u} Φ

section ConseqAPI
variable {s : Sort2} {Φ Ψ : (sortedLang τ).MSFormula (SingleVar s)}
/-- Definitional unfolding of `IsBisimulationInvariant`. -/
lemma isBisimulationInvariant_def : IsBisimulationInvariant.{u} Φ =
    (∀ (M M' : SortedModel.{u} τ) (R : ∀ r, M.frame.carrier r → M'.frame.carrier r → Prop),
      IsModelBisimulation M M' R → ∀ (x : M.frame.carrier s) (x' : M'.frame.carrier s),
        R s x x' → (RealizeSingle M Φ x ↔ RealizeSingle M' Φ x')) := by rfl
/-- Characterization of `IsBisimulationInvariant`. -/
@[grind =] lemma isBisimulationInvariant_iff : IsBisimulationInvariant.{u} Φ ↔
    ∀ (M M' : SortedModel.{u} τ) (R : ∀ r, M.frame.carrier r → M'.frame.carrier r → Prop),
      IsModelBisimulation M M' R → ∀ (x : M.frame.carrier s) (x' : M'.frame.carrier s),
        R s x x' → (RealizeSingle M Φ x ↔ RealizeSingle M' Φ x') := by rfl
/-- The standard translation of any sorted modal formula is bisimulation invariant. -/
theorem isBisimulationInvariant_stdTrans (φ : ModalFormula τ s) :
    IsBisimulationInvariant.{u} (stdTrans τ φ) :=
  fun _ _ _ hR _ _ hx ↦ stdTrans_invariant_of_bisimulation hR hx φ
/-- Bisimulation invariance is preserved under semantic equivalence `FormulaEquiv`. -/
theorem IsBisimulationInvariant.of_formulaEquiv (heq : FormulaEquiv.{u} Φ Ψ)
    (hΨ : IsBisimulationInvariant.{u} Ψ) : IsBisimulationInvariant.{u} Φ :=
  fun M M' R hR x x' hx ↦ (formulaEquiv_iff.mp heq M x).trans
    ((hΨ M M' R hR x x' hx).trans (formulaEquiv_iff.mp heq M' x').symm)
/-- Definitional unfolding of `modalConseq`. -/
lemma modalConseq_def : modalConseq.{u} Φ =
    { φ | ∀ (M : SortedModel.{u} τ) (x : M.frame.carrier s), RealizeSingle M Φ x → M.Sat x φ } := by
  rfl
/-- Membership characterization of `modalConseq`. -/
@[simp, grind =] lemma mem_modalConseq {φ : ModalFormula τ s} :
    φ ∈ modalConseq.{u} Φ ↔
      ∀ (M : SortedModel.{u} τ) (x : M.frame.carrier s), RealizeSingle M Φ x → M.Sat x φ := by rfl
/-- Definitional unfolding of `modalConseqFO`. -/
lemma modalConseqFO_def : modalConseqFO.{u} Φ = stdTrans τ '' modalConseq.{u} Φ := by rfl
/-- Membership characterization of `modalConseqFO`. -/
@[simp, grind =] lemma mem_modalConseqFO :
    Ψ ∈ modalConseqFO.{u} Φ ↔ ∃ φ ∈ modalConseq.{u} Φ, stdTrans τ φ = Ψ := by rfl
/-- The set of modal consequences `modalConseq.{u} Φ` is universe-invariant. -/
theorem modalConseq_univ_eq (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    modalConseq.{u} Φ = modalConseq.{0} Φ := by
  ext φ; simp only [mem_modalConseq]
  refine ⟨fun h M₀ x₀ hΦ₀ ↦ (M₀.sat_ulift_iff x₀ φ).mp
      (h (M₀.ulift.{u}) (M₀.uliftEquiv.{u} s x₀) ((M₀.realizeSingle_ulift_iff Φ x₀).mpr hΦ₀)),
    fun h₀ M x hΦ ↦ by_contra fun hnot ↦ ?_⟩
  have hconj : RealizeSingle M (Φ ⊓ ∼(stdTrans τ φ)) x := by
    simp only [realizeSingle_inf, realizeSingle_not, realize_stdTrans_iff]; exact ⟨hΦ, hnot⟩
  obtain ⟨M₀, x₀, hM₀⟩ := exists_sortedModel_type0_of_realizeSingle M x hconj
  simp only [realizeSingle_inf, realizeSingle_not, realize_stdTrans_iff] at hM₀
  exact hM₀.2 (h₀ M₀ x₀ hM₀.1)
/-- The first-order consequence set `modalConseqFO.{u} Φ` is universe-invariant. -/
theorem modalConseqFO_univ_eq (Φ : (sortedLang τ).MSFormula (SingleVar s)) :
    modalConseqFO.{u} Φ = modalConseqFO.{0} Φ := by
  simp only [modalConseqFO_def, modalConseq_univ_eq]
end ConseqAPI

private lemma realize_constantsVarsEquiv_symm {s : Sort2} {N : Sort2 → Type u}
    [strL : (sortedLang τ).MSStructure N] (y : N s) (Ψ : (sortedLang τ).MSFormula (SingleVar s)) :
    @MSSentence.Realize Sort2 (sortedLang τ)[[SingleVar s]] N
      (@MSStructure.withConstants Sort2 (sortedLang τ) N strL (SingleVar s) (SingleVar.val y))
      (MSSentence.constantsVarsEquiv.symm Ψ) ↔ Ψ.Realize (SingleVar.val y) := by
  have h := MSSentence.realize_constantsVarsEquiv (L := sortedLang τ) (M := N)
    (SingleVar.val y) (MSSentence.constantsVarsEquiv.symm Ψ)
  rw [show MSSentence.constantsVarsEquiv (MSSentence.constantsVarsEquiv.symm Ψ) = Ψ from
    _root_.Equiv.apply_symm_apply _ _] at h
  exact h.symm

/-- If a unary sorted first-order formula `Φ` of sort `s` is invariant under bisimulation, then
its set `m¹_s(Φ)` of modal `s`-consequences semantically entails `Φ` (`arXiv:2001.00232`,
Lemma 5.4). -/
theorem modalConseq_models_of_bisimulationInvariant {s : Sort2}
    {Φ : (sortedLang τ).MSFormula (SingleVar s)} (hinv : IsBisimulationInvariant.{u} Φ)
    (M : SortedModel.{u} τ) (x : M.frame.carrier s)
    (hconseq : ∀ ψ ∈ modalConseqFO.{u} Φ, RealizeSingle M ψ x) : RealizeSingle M Φ x := by
  let L := sortedLang τ; let L₁ := L[[SingleVar s]]
  let toSent : L.MSFormula (SingleVar s) → L₁.MSSentence := MSSentence.constantsVarsEquiv.symm
  let T : L₁.MSTheory :=
    insert (toSent Φ) ((fun φ ↦ toSent (stdTrans τ φ)) '' { φ : ModalFormula τ s | M.Sat x φ })
  have hTsat : T.IsSatisfiable := by
    rw [sorted_compactness]; intro T₀ hT₀; classical
    obtain ⟨l, hl_sat, hl_cov⟩ := exists_list_of_finset
      (T₀.filter fun σ ↦ ∃ φ : ModalFormula τ s, M.Sat x φ ∧ toSent (stdTrans τ φ) = σ)
      fun _ hσ ↦ (Finset.mem_filter.mp hσ).2
    let η : ModalFormula τ s := ModalFormula.listAnd l
    have hex : ∃ (N : SortedModel.{0} τ) (y : N.frame.carrier s),
        RealizeSingle N Φ y ∧ N.Sat y η := by
      by_contra hno; push Not at hno
      have hneg : ModalFormula.neg η ∈ modalConseq.{u} Φ := by
        rw [modalConseq_univ_eq]; exact fun N y hNΦ ↦ (SortedModel.sat_neg N y η).mpr (hno N y hNΦ)
      exact (SortedModel.sat_neg M x η).mp ((realize_stdTrans_iff M (.neg η) x).mp
        (hconseq (stdTrans τ (.neg η)) ⟨.neg η, hneg, rfl⟩))
        ((SortedModel.sat_listAnd M x l).mpr hl_sat)
    obtain ⟨N, y, hNΦ, hNη⟩ := hex; let _ := N.toMSStructure
    refine ⟨N.frame.carrier, MSStructure.withConstants (SingleVar.val y), fun σ hσ ↦ ?_⟩
    rcases hT₀ hσ with rfl | ⟨φ, hφ, rfl⟩
    · exact (realize_constantsVarsEquiv_symm y Φ).mpr ((realizeSingle_iff N Φ y).mp hNΦ)
    · obtain ⟨φ', hφ'l, hφ'eq⟩ := hl_cov _ (Finset.mem_filter.mpr ⟨hσ, φ, hφ, rfl⟩)
      rw [← hφ'eq, realize_constantsVarsEquiv_symm, ← realizeSingle_def, realize_stdTrans_iff]
      exact (SortedModel.sat_listAnd N y l).mp hNη φ' hφ'l
  obtain ⟨N, instN, hN⟩ := hTsat
  let strL : L.MSStructure N := (L.lhomWithConstants (SingleVar s)).reduct N
  let y : N s := @constantMap Sort2 L₁ N instN s (con .self)
  have hstr :
      @MSStructure.withConstants Sort2 L N strL (SingleVar s) (SingleVar.val y) = instN := by
    have hvy : SingleVar.val y =
        fun r (w : SingleVar s r) ↦ @constantMap Sort2 L₁ N instN r (con w) := by
      funext _ w; cases w; rw [SingleVar.val_self]
    rw [hvy]; exact MSStructure.withConstants_constantMap instN
  let M₀' : SortedModel.{0} τ := @ofMSStructure τ N strL
  let _ := strL; let _ := M₀'.toMSStructure; let eqM₀' := @ofMSStructureEquiv τ N strL
  let x₀' : M₀'.frame.carrier s := eqM₀'.symm s y
  have hN_to_M₀' : ∀ Ψ : L.MSFormula (SingleVar s),
      @MSSentence.Realize Sort2 L₁ N instN (toSent Ψ) → RealizeSingle M₀' Ψ x₀' := fun Ψ hΨ ↦ by
    have h1 : Ψ.Realize (SingleVar.val y) :=
      (realize_constantsVarsEquiv_symm (strL := strL) y Ψ).mp (hstr.symm ▸ hΨ)
    have h2 := eqM₀'.symm.realize_boundedFormula Ψ (SingleVar.val y) BVar.elimNil
    have hv2 : (fun r w ↦ eqM₀'.symm r (SingleVar.val y r w)) = SingleVar.val x₀' := by
      funext _ w; cases w; rw [SingleVar.val_self, SingleVar.val_self]
    rw [hv2, BVar.eq_elimNil (fun ⦃r⦄ u ↦ eqM₀'.symm r (BVar.elimNil u))] at h2
    exact (realizeSingle_iff M₀' Ψ x₀').mpr (h2.mpr h1)
  let M' : SortedModel.{u} τ := M₀'.ulift.{u}
  let x' : M'.frame.carrier s := M₀'.uliftEquiv.{u} s x₀'
  have hΦ' : RealizeSingle M' Φ x' :=
    (M₀'.realizeSingle_ulift_iff Φ x₀').mpr (hN_to_M₀' Φ (hN (toSent Φ) (Set.mem_insert _ _)))
  have hmeq : ModalEquiv M M' s x x' := modalEquiv_of_imp fun φ hφ ↦
    (M₀'.sat_ulift_iff x₀' φ).mpr ((realize_stdTrans_iff M₀' φ x₀').mp
      (hN_to_M₀' (stdTrans τ φ) (hN _ (Set.mem_insert_of_mem _ ⟨φ, hφ, rfl⟩))))
  obtain ⟨U, hU⟩ := Ultrafilter.exists_isCountablyIncomplete_nat
  obtain ⟨heqU, hbisimU⟩ := modalEquiv_ultrapower_isBisimulation hU hmeq
  exact (M.realizeSingle_ultrapowerConst_iff U Φ x).mp
    ((hinv (M.ultrapower U) (M'.ultrapower U) _ hbisimU _ _ heqU).mpr
      ((M'.realizeSingle_ultrapowerConst_iff U Φ x').mpr hΦ'))

/-- Modal-formula form of Lemma 5.4: if `Φ` is bisimulation invariant and
`(M, x)` satisfies every modal consequence in `modalConseq.{u} Φ`, then `RealizeSingle M Φ x`. -/
theorem realizeSingle_of_modalConseq_of_bisimulationInvariant {s : Sort2}
    {Φ : (sortedLang τ).MSFormula (SingleVar s)} (hinv : IsBisimulationInvariant.{u} Φ)
    (M : SortedModel.{u} τ) (x : M.frame.carrier s)
    (hconseq : ∀ φ ∈ modalConseq.{u} Φ, M.Sat x φ) : RealizeSingle M Φ x :=
  modalConseq_models_of_bisimulationInvariant hinv M x fun _ ⟨φ, hφ, hψ⟩ ↦
    hψ ▸ (realize_stdTrans_iff M φ x).mpr (hconseq φ hφ)

end Papers.arxiv_2001_00232
