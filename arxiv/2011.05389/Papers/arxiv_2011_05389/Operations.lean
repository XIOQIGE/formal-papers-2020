module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Papers.arxiv_2011_05389.SpecialForms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Complexity of Standard Automata Procedures for General SFAs (Section 5.1)

This module formalizes Section 5.1 (Tables 1 and 2) of `arXiv:2011.05389` (`main.tex:421-531`):

- **Product construction** (`SFA.product`, `SFA.inter`, `SFA.union`, Table 1 Row 1,
  `main.tex:442, 495-498`) with size bounds `⟨n₁ · n₂, m₁ · m₂, 1 + l₁ + l₂⟩`.
- **Completion and complementation** (`SFA.complete`, `SFA.complComplete`, `SFA.compl`,
  Table 1 Row 2, `main.tex:446-447, 501-503`) with size bounds `⟨n₁ + 1, m₁ + 1, size⟩`
  (and `⟨n₁, m₁, l₁⟩` when complete).
- **Determinization** (`SFA.determinize`, Table 1 Row 3, `main.tex:449-451, 506-511`) with the
  repaired out-degree bound `2^(n₁ · m₁)` (the concrete counterexample to `2^m₁` is proved in
  `DetCounterexample.lean`).
- **Minimization** (`SFA.minimize`, Table 1 Row 4, `main.tex:453-455, 514-515`) via
  `Cslib.Computability.Languages.MyhillNerode`, achieving minimal state count
  `Nat.card M.language.NerodeQuotient` while preserving determinism, completeness, feasibility,
  neatness, and `m' ≤ m`, `l' ≤ l`.
- **Decision procedures** (Table 2, `main.tex:465-489, 518-531`): emptiness (graph reachability),
  emptiness + feasibility (`≤ n · m` `sat` checks), membership (`SFA.acceptsDecide`), and
  inclusion (`M₁.language ≤ M₂.language ↔ (M₁.inter M₂.complComplete).language = 0`).
-/

public section

namespace Papers.arxiv_2011_05389

open Cslib Cslib.Automata

/-! ### Table 1, Row 1: Product Construction (`main.tex:442, 495-498`) -/

section Product

variable {D P Q₁ Q₂ : Type*} {A : EffectiveBooleanAlgebra D P}

/-- Product construction on two SFAs over the same effective Boolean algebra with customizable
accepting set (`main.tex:495-498`). -/
def SFA.product [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) (acc : Finset (Q₁ × Q₂)) : SFA A (Q₁ × Q₂) where
  start := (M₁.start, M₂.start)
  transitions :=
    (M₁.transitions ×ˢ M₂.transitions).image (fun p ↦
      Transition.mk (p.1.src, p.2.src) (A.and p.1.pred p.2.pred) (p.1.dst, p.2.dst))
  accept := acc

/-- Intersection SFA `M₁ ∩ M₂` via the product construction. -/
def SFA.inter [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) : SFA A (Q₁ × Q₂) :=
  M₁.product M₂ (M₁.accept ×ˢ M₂.accept)

/-- Union SFA `M₁ ∪ M₂` via the product construction (for complete SFAs). -/
def SFA.union [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) : SFA A (Q₁ × Q₂) :=
  M₁.product M₂ (M₁.accept ×ˢ Finset.univ ∪ Finset.univ ×ˢ M₂.accept)

/-- Transitions of a product SFA. -/
@[simp] theorem SFA.product_transitions [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) (acc : Finset (Q₁ × Q₂)) :
    (M₁.product M₂ acc).transitions =
      (M₁.transitions ×ˢ M₂.transitions).image (fun p ↦
        Transition.mk (p.1.src, p.2.src) (A.and p.1.pred p.2.pred) (p.1.dst, p.2.dst)) := by rfl

/-- Transitions of an intersection SFA coincide with the product transitions. -/
@[simp] theorem SFA.inter_transitions [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) :
    (M₁.inter M₂).transitions = (M₁.product M₂ (M₁.accept ×ˢ M₂.accept)).transitions := by rfl

/-- Transitions of a union SFA coincide with the product transitions. -/
@[simp] theorem SFA.union_transitions [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq P] (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) :
    (M₁.union M₂).transitions =
      (M₁.product M₂ (M₁.accept ×ˢ Finset.univ ∪ Finset.univ ×ˢ M₂.accept)).transitions := by rfl

/-- Runs in `M₁.product M₂ acc` correspond bijectively to pairs of runs in `M₁` and `M₂`. -/
theorem SFA.product_runFrom_iff [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) (acc : Finset (Q₁ × Q₂))
    (q₁ p₁ : Q₁) (q₂ p₂ : Q₂) (w : List D) :
    (M₁.product M₂ acc).RunFrom (q₁, q₂) w (p₁, p₂) ↔
      M₁.RunFrom q₁ w p₁ ∧ M₂.RunFrom q₂ w p₂ := by
  induction w generalizing q₁ q₂ with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨.nil p₁, .nil p₂⟩
    · rintro ⟨h₁, h₂⟩; cases h₁; cases h₂; exact .nil (p₁, p₂)
  | cons d w ih =>
    constructor
    · intro h
      cases h with
      | @cons _ r _ _ _ ψ ht hd hrest =>
        simp only [product, Finset.mem_image, Finset.mem_product, Transition.ext_iff] at ht
        obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hsrc, hpred, hdst⟩ := ht
        rcases r with ⟨r₁, r₂⟩
        have hs1 : t₁.src = q₁ := congrArg Prod.fst hsrc
        have hs2 : t₂.src = q₂ := congrArg Prod.snd hsrc
        have hd1 : t₁.dst = r₁ := congrArg Prod.fst hdst
        have hd2 : t₂.dst = r₂ := congrArg Prod.snd hdst
        subst hpred
        simp only [EffectiveBooleanAlgebra.denote_and, Set.mem_inter_iff] at hd
        obtain ⟨hr₁, hr₂⟩ := (ih r₁ r₂).mp hrest
        cases t₁; cases t₂
        dsimp only at hs1 hs2 hd1 hd2
        subst hs1; subst hs2; subst hd1; subst hd2
        exact ⟨.cons ht₁ hd.1 hr₁, .cons ht₂ hd.2 hr₂⟩
    · rintro ⟨h₁, h₂⟩
      cases h₁ with
      | @cons _ r₁ _ _ _ ψ₁ ht₁ hd₁ hrest₁ =>
        cases h₂ with
        | @cons _ r₂ _ _ _ ψ₂ ht₂ hd₂ hrest₂ =>
          refine .cons (q₁ := (r₁, r₂)) (ψ := A.and ψ₁ ψ₂) ?_ ?_ ((ih r₁ r₂).mpr ⟨hrest₁, hrest₂⟩)
          · simp only [product, Finset.mem_image, Finset.mem_product]
            exact ⟨(⟨q₁, ψ₁, r₁⟩, ⟨q₂, ψ₂, r₂⟩), ⟨ht₁, ht₂⟩, rfl⟩
          · simp only [EffectiveBooleanAlgebra.denote_and, Set.mem_inter_iff]
            exact ⟨hd₁, hd₂⟩

/-- Correctness of intersection: `ℒ(M₁ ∩ M₂) = ℒ(M₁) ∩ ℒ(M₂)`. -/
theorem SFA.inter_language [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) :
    (M₁.inter M₂).language = M₁.language ⊓ M₂.language := by
  ext w
  simp only [SFA.mem_language_iff, Language.mem_inf, inter, product, Finset.mem_product]
  constructor
  · rintro ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hrun⟩
    obtain ⟨h₁, h₂⟩ := (M₁.product_runFrom_iff M₂ (M₁.accept ×ˢ M₂.accept)
      M₁.start p₁ M₂.start p₂ w).mp hrun
    exact ⟨⟨p₁, hp₁, h₁⟩, ⟨p₂, hp₂, h₂⟩⟩
  · rintro ⟨⟨p₁, hp₁, h₁⟩, ⟨p₂, hp₂, h₂⟩⟩
    exact ⟨(p₁, p₂), ⟨hp₁, hp₂⟩,
      (M₁.product_runFrom_iff M₂ (M₁.accept ×ˢ M₂.accept) M₁.start p₁ M₂.start p₂ w).mpr ⟨h₁, h₂⟩⟩

/-- Correctness of union for complete SFAs: `ℒ(M₁ ∪ M₂) = ℒ(M₁) + ℒ(M₂)`. -/
theorem SFA.union_language [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    [DecidableEq P] {M₁ : SFA A Q₁} {M₂ : SFA A Q₂}
    (hComp₁ : M₁.IsComplete) (hComp₂ : M₂.IsComplete) :
    (M₁.union M₂).language = M₁.language + M₂.language := by
  ext w
  simp only [SFA.mem_language_iff, Language.mem_add, union, product, Finset.mem_union,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨⟨p₁, p₂⟩, hp₁ | hp₂, hrun⟩
    · obtain ⟨h₁, _⟩ := (M₁.product_runFrom_iff M₂ _ M₁.start p₁ M₂.start p₂ w).mp hrun
      exact Or.inl ⟨p₁, hp₁, h₁⟩
    · obtain ⟨_, h₂⟩ := (M₁.product_runFrom_iff M₂ _ M₁.start p₁ M₂.start p₂ w).mp hrun
      exact Or.inr ⟨p₂, hp₂, h₂⟩
  · rintro (⟨p₁, hp₁, h₁⟩ | ⟨p₂, hp₂, h₂⟩)
    · obtain ⟨p₂, h₂⟩ := SFA.exists_runFrom_of_complete hComp₂ M₂.start w
      exact ⟨(p₁, p₂), Or.inl hp₁,
        (M₁.product_runFrom_iff M₂ _ M₁.start p₁ M₂.start p₂ w).mpr ⟨h₁, h₂⟩⟩
    · obtain ⟨p₁, h₁⟩ := SFA.exists_runFrom_of_complete hComp₁ M₁.start w
      exact ⟨(p₁, p₂), Or.inr hp₂,
        (M₁.product_runFrom_iff M₂ _ M₁.start p₁ M₂.start p₂ w).mpr ⟨h₁, h₂⟩⟩

/-- The product of deterministic SFAs is deterministic. -/
theorem SFA.product_isDeterministic [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    {M₁ : SFA A Q₁} {M₂ : SFA A Q₂} (acc : Finset (Q₁ × Q₂))
    (hDet₁ : M₁.IsDeterministic) (hDet₂ : M₂.IsDeterministic) :
    (M₁.product M₂ acc).IsDeterministic := by
  rw [SFA.isDeterministic_iff] at hDet₁ hDet₂ ⊢
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  simp only [product, Finset.mem_image, Finset.mem_product] at ht₁ ht₂
  obtain ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ := ht₁
  obtain ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ := ht₂
  simp only [EffectiveBooleanAlgebra.denote_and, Set.mem_inter_iff] at hd₁ hd₂
  have h1 : u₁ = u₂ := hDet₁ u₁ hu₁ u₂ hu₂ (congrArg Prod.fst hsrc) d hd₁.1 hd₂.1
  have h2 : v₁ = v₂ := hDet₂ v₁ hv₁ v₂ hv₂ (congrArg Prod.snd hsrc) d hd₁.2 hd₂.2
  subst h1; subst h2
  rfl

/-- The product of complete SFAs is complete. -/
theorem SFA.product_isComplete [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq P]
    {M₁ : SFA A Q₁} {M₂ : SFA A Q₂} (acc : Finset (Q₁ × Q₂))
    (hComp₁ : M₁.IsComplete) (hComp₂ : M₂.IsComplete) :
    (M₁.product M₂ acc).IsComplete := by
  rw [SFA.isComplete_iff] at hComp₁ hComp₂ ⊢
  rintro ⟨q₁, q₂⟩ d
  obtain ⟨t₁, ht₁, hs₁, hd₁⟩ := hComp₁ q₁ d
  obtain ⟨t₂, ht₂, hs₂, hd₂⟩ := hComp₂ q₂ d
  refine ⟨⟨(t₁.src, t₂.src), A.and t₁.pred t₂.pred, (t₁.dst, t₂.dst)⟩, ?_,
    Prod.ext hs₁ hs₂, by simp [hd₁, hd₂]⟩
  simp only [product, Finset.mem_image, Finset.mem_product]
  exact ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, rfl⟩

/-- Table 1, Row 1 (`main.tex:442`): size bounds `⟨n₁ · n₂, m₁ · m₂, 1 + l₁ + l₂⟩` for the
product construction. -/
theorem SFA.product_size [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    {Atom : Type*} [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hAnd : ∀ φ ψ, A.and φ ψ = .and φ ψ)
    (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) (acc : Finset (Q₁ × Q₂)) :
    (M₁.product M₂ acc).stateCount = M₁.stateCount * M₂.stateCount ∧
    (M₁.product M₂ acc).maxOutDegree ≤ M₁.maxOutDegree * M₂.maxOutDegree ∧
    (M₁.product M₂ acc).maxPredSize ≤ 1 + M₁.maxPredSize + M₂.maxPredSize := by
  refine ⟨by simp [SFA.stateCount_eq], ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    rintro ⟨q₁, q₂⟩
    rw [SFA.outDegree_eq]
    have hsub : (M₁.product M₂ acc).outTransitions (q₁, q₂) ⊆
        (M₁.outTransitions q₁ ×ˢ M₂.outTransitions q₂).image (fun p ↦
          Transition.mk (p.1.src, p.2.src) (A.and p.1.pred p.2.pred) (p.1.dst, p.2.dst)) := by
      intro t ht
      simp only [SFA.mem_outTransitions, product, Finset.mem_image, Finset.mem_product] at ht ⊢
      obtain ⟨⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩, hsrc⟩ := ht
      exact ⟨(t₁, t₂), ⟨⟨ht₁, congrArg Prod.fst hsrc⟩, ⟨ht₂, congrArg Prod.snd hsrc⟩⟩, rfl⟩
    calc ((M₁.product M₂ acc).outTransitions (q₁, q₂)).card
        ≤ ((M₁.outTransitions q₁ ×ˢ M₂.outTransitions q₂).image _).card := Finset.card_le_card hsub
      _ ≤ (M₁.outTransitions q₁ ×ˢ M₂.outTransitions q₂).card := Finset.card_image_le
      _ = M₁.outDegree q₁ * M₂.outDegree q₂ := by simp [SFA.outDegree_eq]
      _ ≤ M₁.maxOutDegree * M₂.maxOutDegree :=
          Nat.mul_le_mul (M₁.outDegree_le_maxOutDegree q₁) (M₂.outDegree_le_maxOutDegree q₂)
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [product, Finset.mem_image, Finset.mem_product] at ht
    obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩ := ht
    dsimp only at ht₁ ht₂ ⊢
    rw [hAnd, BoolFormula.size_and]
    have h1 := M₁.pred_size_le_maxPredSize ht₁
    have h2 := M₂.pred_size_le_maxPredSize ht₂
    omega

end Product

/-! ### Table 1, Row 2: Completion & Complementation (`main.tex:446-447, 501-503`) -/

section Complementation

variable {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}

/-- Complementation of a deterministic complete SFA simply flips accepting and non-accepting
states, preserving `⟨n₁, m₁, l₁⟩` (`main.tex:503`). -/
def SFA.complComplete [Fintype Q] [DecidableEq Q] (M : SFA A Q) : SFA A Q where
  start := M.start
  transitions := M.transitions
  accept := Finset.univ \ M.accept

/-- `SFA.complComplete` accepts the complement language for deterministic complete SFAs. -/
theorem SFA.complComplete_language [Fintype Q] [DecidableEq Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    M.complComplete.language = M.languageᶜ := by
  have hrun : ∀ q q' w, M.complComplete.RunFrom q w q' ↔ M.RunFrom q w q' := by
    intro q q' w
    constructor <;> intro h <;> induction h with
    | nil q => exact .nil q
    | cons ht hd _ ih => exact .cons ht hd ih
  ext w
  change w ∈ M.complComplete.language ↔ w ∉ M.language
  simp only [SFA.mem_language_iff, complComplete, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hqn, hrun'⟩ ⟨q', hq', hrunM⟩
    have heq := hrunM.unique_of_det hDet ((hrun M.start q w).mp hrun')
    exact hqn (heq ▸ hq')
  · intro hnot
    obtain ⟨q, hq⟩ := SFA.exists_runFrom_of_complete hComp M.start w
    exact ⟨q, fun hacc ↦ hnot ⟨q, hacc, hq⟩, (hrun M.start q w).mpr hq⟩

/-- `SFA.complComplete` preserves determinism, completeness, normalization, feasibility, and exact
state count and out-degree (`main.tex:503`). -/
theorem SFA.complComplete_preserves [Fintype Q] [DecidableEq Q] (M : SFA A Q) :
    (M.IsDeterministic → M.complComplete.IsDeterministic) ∧
    (M.IsComplete → M.complComplete.IsComplete) ∧
    (M.IsNormalized → M.complComplete.IsNormalized) ∧
    (M.IsFeasible → M.complComplete.IsFeasible) ∧
    M.complComplete.stateCount = M.stateCount ∧
    M.complComplete.maxOutDegree = M.maxOutDegree := by
  have hout : ∀ q, M.complComplete.outDegree q = M.outDegree q := by
    intro q
    simp only [SFA.outDegree_eq]
    congr 1
    ext t
    simp [SFA.mem_outTransitions, complComplete]
  have hmax : M.complComplete.maxOutDegree = M.maxOutDegree := by
    apply le_antisymm
    · rw [SFA.maxOutDegree_le_iff]
      intro q; rw [hout q]; exact M.outDegree_le_maxOutDegree q
    · rw [SFA.maxOutDegree_le_iff]
      intro q; rw [← hout q]; exact M.complComplete.outDegree_le_maxOutDegree q
  refine ⟨fun h ↦ by simpa [SFA.isDeterministic_iff, complComplete] using h,
    fun h ↦ by simpa [SFA.isComplete_iff, complComplete] using h,
    fun h ↦ by simpa [SFA.isNormalized_iff, complComplete] using h,
    fun h ↦ by simpa [SFA.isFeasible_iff, complComplete] using h,
    by simp [SFA.stateCount_eq], hmax⟩

/-- `SFA.complComplete` preserves neatness and `maxPredSize`. -/
theorem SFA.complComplete_neat_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)} (M : SFA A Q) :
    (M.IsNeat → M.complComplete.IsNeat) ∧ M.complComplete.maxPredSize = M.maxPredSize := by
  refine ⟨fun h ↦ by simpa [SFA.isNeat_iff, complComplete] using h, le_antisymm ?_ ?_⟩
  · rw [SFA.maxPredSize_le_iff]
    intro t ht; exact M.pred_size_le_maxPredSize ht
  · rw [SFA.maxPredSize_le_iff]
    intro t ht; exact M.complComplete.pred_size_le_maxPredSize ht

/-- Complete a general SFA by adding a non-accepting sink `none` and at most one negated
disjunction transition from each original state to `none` (`main.tex:501-502`). -/
noncomputable def SFA.complete [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    SFA A (Option Q) :=
  let lifted : Finset (Transition (Option Q) P) :=
    M.transitions.image (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))
  let toSink : Finset (Transition (Option Q) P) :=
    Finset.univ.image (fun q : Q ↦
      Transition.mk (some q) (A.not (A.orList ((M.outTransitions q).image Transition.pred).toList))
        none)
  { start := some M.start
    transitions := insert (Transition.mk none A.top none) (lifted ∪ toSink)
    accept := M.accept.image some }

/-- `SFA.complete` is complete. -/
theorem SFA.complete_isComplete [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    M.complete.IsComplete := by
  rw [SFA.isComplete_iff]
  intro q d
  cases q with
  | none =>
    exact ⟨⟨none, A.top, none⟩, by simp [complete], rfl, by simp⟩
  | some q =>
    by_cases h : ∃ t ∈ M.outTransitions q, d ∈ A.denote t.pred
    · obtain ⟨t, ht, hd⟩ := h
      obtain ⟨htM, hsrc⟩ := (M.mem_outTransitions q t).mp ht
      refine ⟨⟨some t.src, t.pred, some t.dst⟩, ?_, congrArg some hsrc, hd⟩
      simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨t, htM, rfl⟩)
    · refine ⟨⟨some q, A.not (A.orList ((M.outTransitions q).image Transition.pred).toList),
        none⟩, ?_, rfl, ?_⟩
      · simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨q, Finset.mem_univ q, rfl⟩)
      · rw [EffectiveBooleanAlgebra.denote_not, Set.mem_compl_iff,
          EffectiveBooleanAlgebra.mem_denote_orList]
        rintro ⟨φ, hφ, hdφ⟩
        simp only [Finset.mem_toList, Finset.mem_image] at hφ
        obtain ⟨t, ht, rfl⟩ := hφ
        exact h ⟨t, ht, hdφ⟩

/-- `SFA.complete` preserves determinism. -/
theorem SFA.complete_isDeterministic [Fintype Q] [DecidableEq Q] [DecidableEq P] {M : SFA A Q}
    (hDet : M.IsDeterministic) : M.complete.IsDeterministic := by
  rw [SFA.isDeterministic_iff] at hDet ⊢
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at ht₁ ht₂
  rcases ht₁ with rfl | ⟨u₁, hu₁, rfl⟩ | ⟨q₁, rfl⟩ <;>
    rcases ht₂ with rfl | ⟨u₂, hu₂, rfl⟩ | ⟨q₂, rfl⟩
  · rfl
  · cases hsrc
  · cases hsrc
  · cases hsrc
  · have heq := hDet u₁ hu₁ u₂ hu₂ (Option.some.inj hsrc) d hd₁ hd₂
    subst heq; rfl
  · exfalso
    have hq : u₁.src = q₂ := Option.some.inj hsrc
    rw [EffectiveBooleanAlgebra.denote_not, Set.mem_compl_iff,
      EffectiveBooleanAlgebra.mem_denote_orList] at hd₂
    refine hd₂ ⟨u₁.pred, ?_, hd₁⟩
    simp only [Finset.mem_toList, Finset.mem_image, SFA.mem_outTransitions]
    exact ⟨u₁, ⟨hu₁, hq⟩, rfl⟩
  · cases hsrc
  · exfalso
    have hq : q₁ = u₂.src := Option.some.inj hsrc
    rw [EffectiveBooleanAlgebra.denote_not, Set.mem_compl_iff,
      EffectiveBooleanAlgebra.mem_denote_orList] at hd₁
    refine hd₁ ⟨u₂.pred, ?_, hd₂⟩
    simp only [Finset.mem_toList, Finset.mem_image, SFA.mem_outTransitions]
    exact ⟨u₂, ⟨hu₂, hq.symm⟩, rfl⟩
  · have hq : q₁ = q₂ := Option.some.inj hsrc
    subst hq; rfl

/-- `SFA.complete` preserves the accepted language. -/
theorem SFA.complete_language [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    M.complete.language = M.language := by
  have hsink : ∀ (s : Option Q) (w : List D) (q' : Option Q),
      M.complete.RunFrom s w q' → s = none → q' = none := by
    intro s w q' hrun
    induction hrun with
    | nil _ => exact id
    | cons ht _ _ ih =>
      intro hs
      subst hs
      simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Transition.ext_iff] at ht
      rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩
      · exact ih rfl
      · cases h
      · cases h
  have hfwd : ∀ (s : Option Q) (w : List D) (s' : Option Q),
      M.complete.RunFrom s w s' → ∀ q q', s = some q → s' = some q' → M.RunFrom q w q' := by
    intro s w s' hrun
    induction hrun with
    | nil _ =>
      intro q q' h1 h2
      have : q = q' := Option.some.inj (h1.symm.trans h2)
      subst this
      exact .nil q
    | @cons s s₁ s₂ d w ψ ht hd hrest ih =>
      intro q q' h1 h2
      subst h1; subst h2
      simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Transition.ext_iff] at ht
      rcases ht with ⟨h, _, _⟩ | ⟨u, hu, h1', h2', h3'⟩ | ⟨_, _, _, _, h3'⟩
      · cases h
      · cases u with
        | mk us up ud =>
          dsimp only at h1' h2' h3'
          have hq : us = q := Option.some.inj h1'
          subst hq; subst h2'; subst h3'
          exact .cons hu hd (ih ud q' rfl rfl)
      · subst h3'
        have := hsink none w (some q') hrest rfl
        cases this
  have hbwd : ∀ q q' w, M.RunFrom q w q' → M.complete.RunFrom (some q) w (some q') := by
    intro q q' w h
    induction h with
    | nil q => exact .nil (some q)
    | @cons q q₁ q₂ d w ψ ht hd _ ih =>
      refine .cons ?_ hd ih
      simp only [complete, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨⟨q, ψ, q₁⟩, ht, rfl⟩)
  ext w
  simp only [SFA.mem_language_iff, complete, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
    exact ⟨q, hq, hfwd _ w _ h M.start q rfl rfl⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨some q, ⟨q, hq, rfl⟩, hbwd M.start q w h⟩

/-- Complementation of a general deterministic SFA via completion + flipping accepting states
(Table 1, Row 2, `main.tex:446-447, 501-503`). -/
noncomputable def SFA.compl [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    SFA A (Option Q) :=
  M.complete.complComplete

/-- Correctness of `SFA.compl` for deterministic SFAs: `ℒ(M.compl) = ℒ(M)ᶜ`. -/
theorem SFA.compl_language [Fintype Q] [DecidableEq Q] [DecidableEq P] {M : SFA A Q}
    (hDet : M.IsDeterministic) : M.compl.language = M.languageᶜ := by
  rw [compl, SFA.complComplete_language (M.complete_isDeterministic hDet) M.complete_isComplete,
    M.complete_language]

/-- Table 1, Row 2 (`main.tex:446-447`): size bounds `⟨n₁ + 1, m₁ + 1, 1 + size_{∨^{m₁}}(l₁)⟩`
for `SFA.compl`. -/
theorem SFA.compl_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} [DecidableEq Atom] {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hBot : A.bot = .bot) (hTop : A.top = .top)
    (hOr : ∀ φ ψ, A.or φ ψ = .or φ ψ) (hNot : ∀ φ, A.not φ = .not φ) (M : SFA A Q) :
    M.compl.stateCount = M.stateCount + 1 ∧
    M.compl.maxOutDegree ≤ M.maxOutDegree + 1 ∧
    M.compl.maxPredSize ≤ 1 + max 1 (M.maxOutDegree * (M.maxPredSize + 1)) := by
  have hst : M.compl.stateCount = M.stateCount + 1 := by
    simp [SFA.stateCount_eq, Fintype.card_option]
  refine ⟨hst, ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    cases q with
    | none =>
      have hsub : M.compl.outTransitions none ⊆ {Transition.mk none A.top none} := by
        intro t ht
        simp only [SFA.mem_outTransitions, compl, complComplete, complete, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨rfl | ⟨u, _, rfl⟩ | ⟨q', _, rfl⟩, hsrc⟩
        · rfl
        · cases hsrc
        · cases hsrc
      calc (M.compl.outTransitions none).card
          ≤ ({Transition.mk none A.top none} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ M.maxOutDegree + 1 := Nat.le_add_left 1 _
    | some q =>
      let sinkTr : Transition (Option Q) (BoolFormula Atom) :=
        ⟨some q, A.not (A.orList ((M.outTransitions q).image Transition.pred).toList), none⟩
      have hsub : M.compl.outTransitions (some q) ⊆
          insert sinkTr ((M.outTransitions q).image
            (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))) := by
        intro t ht
        simp only [SFA.mem_outTransitions, compl, complComplete, complete, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
        rcases ht with ⟨rfl | ⟨u, hu, rfl⟩ | ⟨q', rfl⟩, hsrc⟩
        · cases hsrc
        · exact Or.inr ⟨u, ⟨hu, Option.some.inj hsrc⟩, rfl⟩
        · have hq : q' = q := Option.some.inj hsrc
          subst hq
          exact Or.inl rfl
      calc (M.compl.outTransitions (some q)).card
          ≤ (insert sinkTr ((M.outTransitions q).image
              (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst)))).card :=
            Finset.card_le_card hsub
        _ ≤ ((M.outTransitions q).image
              (fun t ↦ Transition.mk (some t.src) t.pred (some t.dst))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (M.outTransitions q).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = M.outDegree q + 1 := by simp [SFA.outDegree_eq]
        _ ≤ M.maxOutDegree + 1 := Nat.add_le_add_right (M.outDegree_le_maxOutDegree q) 1
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [compl, complComplete, complete, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩ | ⟨q, rfl⟩
    · dsimp only
      rw [hTop, BoolFormula.size_top]
      omega
    · dsimp only
      have hout : 1 ≤ M.maxOutDegree := by
        have hmem : u ∈ M.outTransitions u.src := (M.mem_outTransitions u.src u).mpr ⟨hu, rfl⟩
        exact le_trans (Finset.one_le_card.mpr ⟨u, hmem⟩)
          ((SFA.outDegree_eq M u.src).symm ▸ M.outDegree_le_maxOutDegree u.src)
      have huM := M.pred_size_le_maxPredSize hu
      have hmul : M.maxPredSize + 1 ≤ M.maxOutDegree * (M.maxPredSize + 1) :=
        Nat.le_mul_of_pos_left _ hout
      have hmax : M.maxOutDegree * (M.maxPredSize + 1) ≤
          max 1 (M.maxOutDegree * (M.maxPredSize + 1)) := le_max_right _ _
      omega
    · dsimp only
      rw [hNot, BoolFormula.size_not]
      refine Nat.add_le_add_left ?_ 1
      refine le_trans (BoolFormula.size_orList_le A hBot hOr _ (s := M.maxPredSize) ?_) ?_
      · intro φ hφ
        simp only [Finset.mem_toList, Finset.mem_image, SFA.mem_outTransitions] at hφ
        obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hφ
        exact M.pred_size_le_maxPredSize hu
      · refine max_le_max_left 1 (Nat.mul_le_mul_right _ ?_)
        rw [Finset.length_toList]
        exact le_trans Finset.card_image_le
          ((SFA.outDegree_eq M q).symm ▸ M.outDegree_le_maxOutDegree q)

end Complementation

/-! ### Table 1, Row 3: Determinization (`main.tex:449-451, 506-511`) -/

section Determinization

variable {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}

/-- Subset-construction determinization of a general SFA using full minterms over outgoing
transitions from each subset state `S : Finset Q` (`main.tex:449-451, 506-511`). -/
noncomputable def SFA.determinize [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    SFA A (Finset Q) :=
  let outOf (S : Finset Q) : Finset (Transition Q P) :=
    M.transitions.filter (fun t ↦ t.src ∈ S)
  let minterm (S : Finset Q) (U : Finset (Transition Q P)) : P :=
    A.andList ((outOf S).toList.map (fun t ↦ if t ∈ U then t.pred else A.not t.pred))
  { start := {M.start}
    transitions :=
      Finset.univ.biUnion (fun S : Finset Q ↦
        (outOf S).powerset.image (fun U ↦
          Transition.mk S (minterm S U) (U.image Transition.dst)))
    accept := Finset.univ.filter (fun S : Finset Q ↦ (S ∩ M.accept).Nonempty) }

/-- Helper: exact characterization of membership in a minterm predicate. -/
private theorem mem_denote_minterm [DecidableEq Q] [DecidableEq P] (M : SFA A Q)
    (S : Finset Q) (U : Finset (Transition Q P))
    (hU : U ⊆ M.transitions.filter (fun t ↦ t.src ∈ S)) (d : D) :
    d ∈ A.denote (A.andList ((M.transitions.filter (fun t ↦ t.src ∈ S)).toList.map
      (fun t ↦ if t ∈ U then t.pred else A.not t.pred))) ↔
      U = (M.transitions.filter (fun t ↦ t.src ∈ S)).filter
        (fun t ↦ A.evalMem d t.pred = true) := by
  rw [EffectiveBooleanAlgebra.mem_denote_andList]
  constructor
  · intro h
    ext t
    simp only [Finset.mem_filter, EffectiveBooleanAlgebra.evalMem_eq_true]
    constructor
    · intro htU
      have htS := hU htU
      have hmem := h (if t ∈ U then t.pred else A.not t.pred)
        (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr htS, rfl⟩)
      simp only [htU, ↓reduceIte] at hmem
      exact ⟨Finset.mem_filter.mp htS, hmem⟩
    · rintro ⟨⟨htM, hsrc⟩, hd⟩
      have htS : t ∈ M.transitions.filter (fun t ↦ t.src ∈ S) :=
        Finset.mem_filter.mpr ⟨htM, hsrc⟩
      by_contra htU
      have hmem := h (if t ∈ U then t.pred else A.not t.pred)
        (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr htS, rfl⟩)
      simp only [htU, ↓reduceIte, EffectiveBooleanAlgebra.denote_not] at hmem
      exact hmem hd
  · intro heq φ hφ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hφ
    have htS := Finset.mem_toList.mp ht
    split_ifs with htU
    · rw [heq, Finset.mem_filter, EffectiveBooleanAlgebra.evalMem_eq_true] at htU
      exact htU.2
    · rw [EffectiveBooleanAlgebra.denote_not, Set.mem_compl_iff]
      intro hd
      apply htU
      rw [heq, Finset.mem_filter, EffectiveBooleanAlgebra.evalMem_eq_true]
      exact ⟨htS, hd⟩

/-- `SFA.determinize` is deterministic. -/
theorem SFA.determinize_isDeterministic [Fintype Q] [DecidableEq Q] [DecidableEq P]
    (M : SFA A Q) : M.determinize.IsDeterministic := by
  rw [SFA.isDeterministic_iff]
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  simp only [determinize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powerset] at ht₁ ht₂
  obtain ⟨S₁, U₁, hU₁, rfl⟩ := ht₁
  obtain ⟨S₂, U₂, hU₂, rfl⟩ := ht₂
  dsimp only at hsrc hd₁ hd₂
  subst hsrc
  have h1 := (mem_denote_minterm M S₁ U₁ hU₁ d).mp hd₁
  have h2 := (mem_denote_minterm M S₁ U₂ hU₂ d).mp hd₂
  have hU : U₁ = U₂ := h1.trans h2.symm
  subst hU
  rfl

/-- `SFA.determinize` is complete. -/
theorem SFA.determinize_isComplete [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    M.determinize.IsComplete := by
  rw [SFA.isComplete_iff]
  intro S d
  let outS := M.transitions.filter (fun t ↦ t.src ∈ S)
  let U := outS.filter (fun t ↦ A.evalMem d t.pred = true)
  have hU : U ⊆ outS := Finset.filter_subset _ _
  refine ⟨⟨S, A.andList (outS.toList.map (fun t ↦ if t ∈ U then t.pred else A.not t.pred)),
    U.image Transition.dst⟩, ?_, rfl, ?_⟩
  · simp only [determinize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    exact ⟨S, U, hU, rfl⟩
  · exact (mem_denote_minterm M S U hU d).mpr rfl

/-- Exact subset-tracking invariant of `SFA.determinize`. -/
theorem SFA.determinize_runFrom_iff [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q)
    (S T : Finset Q) (w : List D) :
    M.determinize.RunFrom S w T ↔ ∀ q' : Q, q' ∈ T ↔ ∃ q ∈ S, M.RunFrom q w q' := by
  induction w generalizing S with
  | nil =>
    constructor
    · intro h q'
      cases h
      constructor
      · intro hq'; exact ⟨q', hq', .nil q'⟩
      · rintro ⟨q, hq, hr⟩; cases hr; exact hq
    · intro h
      have heq : S = T := by
        ext q
        rw [h q]
        constructor
        · intro hq; exact ⟨q, hq, .nil q⟩
        · rintro ⟨q₀, hq₀, hr⟩; cases hr; exact hq₀
      subst heq
      exact .nil S
  | cons d w ih =>
    let outS := M.transitions.filter (fun t ↦ t.src ∈ S)
    let U := outS.filter (fun t ↦ A.evalMem d t.pred = true)
    have hU : U ⊆ outS := Finset.filter_subset _ _
    let S' : Finset Q := U.image Transition.dst
    have hS' : ∀ q₁ : Q, q₁ ∈ S' ↔ ∃ q ∈ S, ∃ ψ, ⟨q, ψ, q₁⟩ ∈ M.transitions ∧ d ∈ A.denote ψ := by
      intro q₁
      simp only [S', U, outS, Finset.mem_image, Finset.mem_filter,
        EffectiveBooleanAlgebra.evalMem_eq_true]
      constructor
      · rintro ⟨t, ⟨⟨htM, hsrc⟩, hd⟩, rfl⟩
        exact ⟨t.src, hsrc, t.pred, by cases t; exact htM, hd⟩
      · rintro ⟨q, hq, ψ, htM, hd⟩
        exact ⟨⟨q, ψ, q₁⟩, ⟨⟨htM, hq⟩, hd⟩, rfl⟩
    constructor
    · intro h q'
      cases h with
      | @cons _ S₁ _ _ _ ψ ht hd hrest =>
        simp only [determinize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powerset, Transition.ext_iff] at ht
        obtain ⟨S₀, U₀, hU₀, h1, h2, h3⟩ := ht
        subst h1; subst h2; subst h3
        have hUeq : U₀ = U := (mem_denote_minterm M S₀ U₀ hU₀ d).mp hd
        subst hUeq
        rw [(ih S').mp hrest q']
        constructor
        · rintro ⟨q₁, hq₁, hrun⟩
          obtain ⟨q, hq, χ, htM, hdχ⟩ := (hS' q₁).mp hq₁
          exact ⟨q, hq, .cons htM hdχ hrun⟩
        · rintro ⟨q, hq, hrun⟩
          cases hrun with
          | @cons _ q₁ _ _ _ χ htM hdχ htail =>
            exact ⟨q₁, (hS' q₁).mpr ⟨q, hq, χ, htM, hdχ⟩, htail⟩
    · intro h
      have hstep : ⟨S, A.andList (outS.toList.map (fun t ↦ if t ∈ U then t.pred else A.not t.pred)),
          S'⟩ ∈ M.determinize.transitions := by
        simp only [determinize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_powerset]
        exact ⟨S, U, hU, rfl⟩
      have hd : d ∈ A.denote (A.andList (outS.toList.map
          (fun t ↦ if t ∈ U then t.pred else A.not t.pred))) :=
        (mem_denote_minterm M S U hU d).mpr rfl
      refine .cons hstep hd ((ih S').mpr ?_)
      intro q'
      rw [h q']
      constructor
      · rintro ⟨q, hq, hrun⟩
        cases hrun with
        | @cons _ q₁ _ _ _ χ htM hdχ htail =>
          exact ⟨q₁, (hS' q₁).mpr ⟨q, hq, χ, htM, hdχ⟩, htail⟩
      · rintro ⟨q₁, hq₁, htail⟩
        obtain ⟨q, hq, χ, htM, hdχ⟩ := (hS' q₁).mp hq₁
        exact ⟨q, hq, .cons htM hdχ htail⟩

/-- Correctness of determinization: `ℒ(M.determinize) = ℒ(M)`. -/
theorem SFA.determinize_language [Fintype Q] [DecidableEq Q] [DecidableEq P] (M : SFA A Q) :
    M.determinize.language = M.language := by
  ext w
  simp only [SFA.mem_language_iff, determinize, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, ⟨q, hq⟩, hrun⟩
    simp only [Finset.mem_inter] at hq
    have hinv := (M.determinize_runFrom_iff {M.start} T w).mp hrun q
    obtain ⟨q₀, hq₀, hrunM⟩ := hinv.mp hq.1
    simp only [Finset.mem_singleton] at hq₀
    subst hq₀
    exact ⟨q, hq.2, hrunM⟩
  · rintro ⟨q, hq, hrunM⟩
    obtain ⟨T, hrun⟩ := SFA.exists_runFrom_of_complete M.determinize_isComplete {M.start} w
    refine ⟨T, ⟨q, Finset.mem_inter.mpr ⟨?_, hq⟩⟩, hrun⟩
    exact ((M.determinize_runFrom_iff {M.start} T w).mp hrun q).mpr ⟨M.start, by simp, hrunM⟩

/-- Repaired Table 1, Row 3 (`main.tex:449-451`): `SFA.determinize` has state count `2^n`,
out-degree at most `2^(n · m)` (correcting Table 1's `2^m`; see `DetCounterexample.lean`), and
predicate size at most `max 1 ((n · m) · (l + 2))`. -/
theorem SFA.determinize_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} [DecidableEq Atom] {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hTop : A.top = .top) (hAnd : ∀ φ ψ, A.and φ ψ = .and φ ψ)
    (hNot : ∀ φ, A.not φ = .not φ) (M : SFA A Q) :
    M.determinize.stateCount = 2 ^ M.stateCount ∧
    M.determinize.maxOutDegree ≤ 2 ^ (M.stateCount * M.maxOutDegree) ∧
    M.determinize.maxPredSize ≤
      max 1 ((M.stateCount * M.maxOutDegree) * (M.maxPredSize + 2)) := by
  refine ⟨by simp [SFA.stateCount_eq, Fintype.card_finset], ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    intro S
    rw [SFA.outDegree_eq]
    let outS := M.transitions.filter (fun t ↦ t.src ∈ S)
    have hsub : M.determinize.outTransitions S ⊆
        outS.powerset.image (fun U ↦
          Transition.mk S
            (A.andList (outS.toList.map (fun t ↦ if t ∈ U then t.pred else A.not t.pred)))
            (U.image Transition.dst)) := by
      intro t ht
      simp only [SFA.mem_outTransitions, determinize, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Finset.mem_powerset] at ht ⊢
      obtain ⟨⟨S₀, U, hU, rfl⟩, hsrc⟩ := ht
      dsimp only at hsrc
      subst hsrc
      exact ⟨U, hU, rfl⟩
    calc (M.determinize.outTransitions S).card
        ≤ (outS.powerset.image _).card := Finset.card_le_card hsub
      _ ≤ outS.powerset.card := Finset.card_image_le
      _ = 2 ^ outS.card := Finset.card_powerset _
      _ ≤ 2 ^ M.transitions.card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ 2 ^ (M.stateCount * M.maxOutDegree) :=
          Nat.pow_le_pow_right (by omega) M.card_transitions_le
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [determinize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset] at ht
    obtain ⟨S, U, _, rfl⟩ := ht
    dsimp only
    refine le_trans (BoolFormula.size_andList_le A hTop hAnd _ (s := M.maxPredSize + 1) ?_) ?_
    · intro φ hφ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ
      have huM : u ∈ M.transitions := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).1
      have hsz := M.pred_size_le_maxPredSize huM
      split_ifs
      · omega
      · rw [hNot, BoolFormula.size_not]; omega
    · refine max_le_max_left 1 (Nat.mul_le_mul_right _ ?_)
      rw [List.length_map, Finset.length_toList]
      exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) M.card_transitions_le

end Determinization

/-! ### Table 1, Row 4: Minimization via `Cslib` Myhill–Nerode (`main.tex:453-455, 514-515`) -/

section Minimization

variable {D : Type} {P : Type*} {A : EffectiveBooleanAlgebra D P} {Q : Type}

/-- Representative-based Myhill–Nerode minimization of a deterministic complete SFA `M`
(Table 1, Row 4, `main.tex:453-455, 514-515`), using `Cslib.Computability.Languages.MyhillNerode`.
Every transition predicate in `M.minimize` is taken directly from `M.toFeasible`, so minimization
preserves neatness, feasibility, determinism, completeness, and satisfies `n' ≤ n`, `m' ≤ m`,
`l' ≤ l`. -/
noncomputable def SFA.minimize [Fintype Q] [DecidableEq Q]
    (M : SFA A Q) (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    SFA A M.language.NerodeQuotient := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  have : Fintype M.language.NerodeQuotient := Fintype.ofFinite _
  let da := M.toDA hDet hComp
  let rep : M.language.NerodeQuotient → Q := fun c ↦ da.mtr M.start (Quotient.out c)
  let classOf : Q → M.language.NerodeQuotient :=
    fun q ↦ ⟦Classical.epsilon (fun w : List D ↦ da.mtr M.start w = q)⟧
  exact
    { start := ⟦[]⟧
      transitions :=
        Finset.univ.biUnion (fun c : M.language.NerodeQuotient ↦
          (M.toFeasible.outTransitions (rep c)).image (fun t ↦
            Transition.mk c t.pred (classOf t.dst)))
      accept := Finset.univ.filter (fun c : M.language.NerodeQuotient ↦ rep c ∈ M.accept) }

/-- Helper: `classOf` agrees with the Nerode quotient on every reachable state. -/
private theorem minimize_classOf_mtr {M : SFA A Q} (hDet : M.IsDeterministic)
    (hComp : M.IsComplete) (w : List D) :
    (⟦Classical.epsilon (fun u : List D ↦ (M.toDA hDet hComp).mtr M.start u =
      (M.toDA hDet hComp).mtr M.start w)⟧ : M.language.NerodeQuotient) = ⟦w⟧ := by
  apply Quotient.sound
  have hspec := @Classical.epsilon_spec _
    (fun u : List D ↦ (M.toDA hDet hComp).mtr M.start u = (M.toDA hDet hComp).mtr M.start w)
    ⟨w, rfl⟩
  change (M.language.NerodeCongruence).r _ w
  rw [← SFA.language_toDA hDet hComp, Language.da_nerodeCongruence_iff]
  intro z
  rw [SFA.toDA_start, hspec]

/-- Start state of `SFA.minimize` is the Nerode class of the empty word. -/
@[simp] theorem SFA.minimize_start [Fintype Q] [DecidableEq Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    (M.minimize hDet hComp).start = (⟦[]⟧ : M.language.NerodeQuotient) := by rfl

/-- Accepting states of `SFA.minimize` match membership of `c.out` in `M.language`. -/
theorem SFA.minimize_mem_accept [Fintype Q] [DecidableEq Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) (c : M.language.NerodeQuotient) :
    c ∈ (M.minimize hDet hComp).accept ↔ Quotient.out c ∈ M.language := by
  classical
  simp only [SFA.minimize, Finset.mem_filter, Finset.mem_univ, true_and]
  let w : List D := Quotient.out c
  change (M.toDA hDet hComp).mtr M.start w ∈ M.accept ↔ w ∈ M.language
  rw [← SFA.language_toDA hDet hComp]
  simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
    Finset.mem_coe]

/-- One-step transition of `M.minimize` agrees with `NerodeCongruenceDA`. -/
theorem SFA.minimize_step_eq [Fintype Q] [DecidableEq Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (c c' : M.language.NerodeQuotient) (d : D) :
    (∃ ψ, ⟨c, ψ, c'⟩ ∈ (M.minimize hDet hComp).transitions ∧ d ∈ A.denote ψ) ↔
      c' = (M.language.NerodeCongruenceDA).tr c d := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  let da := M.toDA hDet hComp
  have htr_c : (M.language.NerodeCongruenceDA).tr c d = ⟦Quotient.out c ++ [d]⟧ := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have htr_rep : ∀ (t : Transition Q P),
      t ∈ M.toFeasible.outTransitions (da.mtr M.start (Quotient.out c)) →
      d ∈ A.denote t.pred →
      (⟦Classical.epsilon (fun u : List D ↦ da.mtr M.start u = t.dst)⟧ :
        M.language.NerodeQuotient) = (M.language.NerodeCongruenceDA).tr c d := by
    intro t ht hd
    obtain ⟨htF, hsrc⟩ := (M.toFeasible.mem_outTransitions _ t).mp ht
    have htM := (M.mem_toFeasible_transitions t).mp htF |>.1
    have hstep : da.tr (da.mtr M.start (Quotient.out c)) d = t.dst := by
      refine (SFA.toDA_tr_eq_iff hDet hComp _ t.dst d).mpr ⟨t.pred, ?_, hd⟩
      cases t; dsimp only at hsrc; subst hsrc; exact htM
    have hmtr : da.mtr M.start (Quotient.out c ++ [d]) = t.dst := by
      rw [FLTS.mtr_concat_eq, hstep]
    rw [← hmtr, minimize_classOf_mtr hDet hComp (Quotient.out c ++ [d]), htr_c]
  constructor
  · rintro ⟨ψ, ht, hd⟩
    simp only [SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Transition.ext_iff] at ht
    obtain ⟨c₀, t, ht', h1, h2, h3⟩ := ht
    subst h1; subst h2; subst h3
    exact htr_rep t ht' hd
  · rintro rfl
    have hCompF : M.toFeasible.IsComplete := M.toFeasible_preserves.2.1 hComp
    obtain ⟨t, htF, hsrc, hd⟩ := (SFA.isComplete_iff M.toFeasible).mp hCompF
      (da.mtr M.start (Quotient.out c)) d
    have htOut : t ∈ M.toFeasible.outTransitions (da.mtr M.start (Quotient.out c)) :=
      (M.toFeasible.mem_outTransitions _ t).mpr ⟨htF, hsrc⟩
    refine ⟨t.pred, ?_, hd⟩
    rw [← htr_rep t htOut hd]
    simp only [SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨c, t, htOut, rfl⟩

/-- `SFA.minimize` is deterministic, complete, feasible, and accepts `M.language`. -/
theorem SFA.minimize_spec [Fintype Q] [DecidableEq Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    let M' := M.minimize hDet hComp
    M'.IsDeterministic ∧ M'.IsComplete ∧ M'.IsFeasible ∧ M'.language = M.language := by
  classical
  have hReg : M.language.IsRegular := SFA.isRegular_language_of_det_complete hDet hComp
  have : Finite M.language.NerodeQuotient :=
    Language.IsRegular.iff_finite_nerodeQuotient.mp hReg
  intro M'
  have hDet' : M'.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    simp only [M', SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at ht₁ ht₂
    obtain ⟨c₁, u₁, hu₁, rfl⟩ := ht₁
    obtain ⟨c₂, u₂, hu₂, rfl⟩ := ht₂
    dsimp only at hsrc hd₁ hd₂
    subst hsrc
    have hu₁' := (M.toFeasible.mem_outTransitions _ u₁).mp hu₁
    have hu₂' := (M.toFeasible.mem_outTransitions _ u₂).mp hu₂
    have hDetF := M.toFeasible_preserves.1 hDet
    have heq := (SFA.isDeterministic_iff M.toFeasible).mp hDetF u₁ hu₁'.1 u₂ hu₂'.1
      (hu₁'.2.trans hu₂'.2.symm) d hd₁ hd₂
    subst heq
    rfl
  have hComp' : M'.IsComplete := by
    rw [SFA.isComplete_iff]
    intro c d
    obtain ⟨ψ, ht, hd⟩ := (SFA.minimize_step_eq hDet hComp c _ d).mpr rfl
    exact ⟨⟨c, ψ, _⟩, ht, rfl, hd⟩
  have hFeas' : M'.IsFeasible := by
    rw [SFA.isFeasible_iff]
    intro t ht
    simp only [M', SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at ht
    obtain ⟨_, u, hu, rfl⟩ := ht
    exact (M.mem_toFeasible_transitions u).mp ((M.toFeasible.mem_outTransitions _ u).mp hu).1 |>.2
  have hlang : M'.language = M.language := by
    have htr : ∀ c d, (M'.toDA hDet' hComp').tr c d = (M.language.NerodeCongruenceDA).tr c d := by
      intro c d
      rw [SFA.toDA_tr_eq_iff hDet' hComp']
      exact (SFA.minimize_step_eq hDet hComp c _ d).mpr rfl
    have hmtr : ∀ w, (M'.toDA hDet' hComp').mtr M'.start w = ⟦w⟧ := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih =>
        rw [FLTS.mtr_concat_eq, ih, htr]
        rfl
    rw [← SFA.language_toDA hDet' hComp']
    ext w
    simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
      Finset.mem_coe, hmtr]
    simp only [M', SFA.minimize, Finset.mem_filter, Finset.mem_univ, true_and]
    have hqeq : (⟦Quotient.out (⟦w⟧ : M.language.NerodeQuotient)⟧ :
        M.language.NerodeQuotient) = ⟦w⟧ := Quotient.out_eq ⟦w⟧
    have hrel := Quotient.exact hqeq []
    simp only [List.append_nil] at hrel
    rw [← hrel, ← SFA.language_toDA hDet hComp]
    simp only [Acceptor.mem_language, Acceptor.Accepts, SFA.toDA_start, SFA.toDA_accept,
      Finset.mem_coe]
  exact ⟨hDet', hComp', hFeas', hlang⟩

/-- `SFA.minimize` achieves the Myhill–Nerode state lower bound over all deterministic complete
SFAs accepting `M.language` (using `Cslib.Computability.Languages.MyhillNerode.dfa_num_state_min`).
-/
theorem SFA.minimize_state_minimal {M : SFA A Q}
    {Q' : Type} [Finite Q'] {M' : SFA A Q'}
    (hDet' : M'.IsDeterministic) (hComp' : M'.IsComplete) (hLang : M'.language = M.language) :
    Nat.card M.language.NerodeQuotient ≤ Nat.card Q' := by
  have h := Language.dfa_num_state_min (M := M'.toDA hDet' hComp')
  rwa [SFA.language_toDA hDet' hComp', hLang] at h

/-- `SFA.minimize` preserves neatness unconditionally (Section 5.2.1, `main.tex:546-551`). -/
theorem SFA.minimize_isNeat [Fintype Q] [DecidableEq Q]
    {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete) (hNeat : M.IsNeat) :
    (M.minimize hDet hComp).IsNeat := by
  classical
  rw [SFA.isNeat_iff]
  intro t ht
  simp only [SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
  obtain ⟨_, u, hu, rfl⟩ := ht
  have huM :=
    (M.mem_toFeasible_transitions u).mp ((M.toFeasible.mem_outTransitions _ u).mp hu).1 |>.1
  exact (SFA.isNeat_iff M).mp hNeat u huM

/-- Table 1, Row 4 (`main.tex:453-455`): size bounds `n' ≤ n`, `m' ≤ m`, `l' ≤ l` for
`SFA.minimize`. -/
theorem SFA.minimize_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    [Fintype M.language.NerodeQuotient] [DecidableEq M.language.NerodeQuotient] :
    (M.minimize hDet hComp).stateCount ≤ M.stateCount ∧
    (M.minimize hDet hComp).maxOutDegree ≤ M.maxOutDegree ∧
    (M.minimize hDet hComp).maxPredSize ≤ M.maxPredSize := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SFA.stateCount_eq]
    have hmin := SFA.minimize_state_minimal (M := M) hDet hComp rfl
    simpa [Nat.card_eq_fintype_card] using hmin
  · rw [SFA.maxOutDegree_le_iff]
    intro c
    rw [SFA.outDegree_eq]
    classical
    let da := M.toDA hDet hComp
    let rep : M.language.NerodeQuotient → Q := fun c' ↦ da.mtr M.start (Quotient.out c')
    let classOf : Q → M.language.NerodeQuotient :=
      fun q ↦ ⟦Classical.epsilon (fun w : List D ↦ da.mtr M.start w = q)⟧
    have hsub : (M.minimize hDet hComp).outTransitions c ⊆
        (M.toFeasible.outTransitions (rep c)).image
          (fun t ↦ Transition.mk c t.pred (classOf t.dst)) := by
      intro t ht
      simp only [SFA.mem_outTransitions, SFA.minimize, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image] at ht ⊢
      obtain ⟨⟨c₀, u, hu, rfl⟩, hsrc⟩ := ht
      dsimp only at hsrc
      subst hsrc
      exact ⟨u, hu, rfl⟩
    calc ((M.minimize hDet hComp).outTransitions c).card
        ≤ ((M.toFeasible.outTransitions (rep c)).image _).card := Finset.card_le_card hsub
      _ ≤ (M.toFeasible.outTransitions (rep c)).card := Finset.card_image_le
      _ = M.toFeasible.outDegree (rep c) := (SFA.outDegree_eq _ _).symm
      _ ≤ M.toFeasible.maxOutDegree := M.toFeasible.outDegree_le_maxOutDegree (rep c)
      _ ≤ M.maxOutDegree := (M.toFeasible_size).2.1
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    classical
    simp only [SFA.minimize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
    obtain ⟨_, u, hu, rfl⟩ := ht
    have huM :=
      (M.mem_toFeasible_transitions u).mp ((M.toFeasible.mem_outTransitions _ u).mp hu).1 |>.1
    exact M.pred_size_le_maxPredSize huM

end Minimization

/-! ### Table 2: Decision Procedures (Emptiness, Membership, Inclusion, `main.tex:465-489`) -/

section DecisionProcedures

variable {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}

/-- One step of graph reachability in the underlying state graph of `M`. -/
def SFA.stepReach [DecidableEq Q] (M : SFA A Q) (S : Finset Q) : Finset Q :=
  S ∪ (M.transitions.filter (fun t ↦ t.src ∈ S)).image Transition.dst

/-- Computable set of states graph-reachable from `M.start` in at most `|Q|` steps
(Table 2, Row 1, `main.tex:470, 518-520`). -/
def SFA.reachableStates [Fintype Q] [DecidableEq Q] (M : SFA A Q) : Finset Q :=
  (M.stepReach)^[Fintype.card Q] {M.start}

/-- Graph reachability relation ignoring predicate satisfiability. -/
def SFA.GraphReach (M : SFA A Q) : Q → Q → Prop :=
  Relation.ReflTransGen (fun q q' ↦ ∃ ψ, ⟨q, ψ, q'⟩ ∈ M.transitions)

/-- Helper: every state in `(stepReach^[k]) {M.start}` is `GraphReach`-reachable from `M.start`. -/
private theorem graphReach_of_mem_iter_stepReach [DecidableEq Q] (M : SFA A Q) (k : ℕ) {q : Q}
    (hq : q ∈ (M.stepReach)^[k] {M.start}) : M.GraphReach M.start q := by
  induction k generalizing q with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hq
    subst hq
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hq
    simp only [SFA.stepReach, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hq
    rcases hq with hq | ⟨t, ⟨htM, hsrc⟩, rfl⟩
    · exact ih hq
    · exact Relation.ReflTransGen.tail (ih hsrc) ⟨t.pred, by cases t; exact htM⟩

/-- Helper: monotonicity of `stepReach`. -/
private theorem stepReach_subset [DecidableEq Q] (M : SFA A Q) (S : Finset Q) :
    S ⊆ M.stepReach S := Finset.subset_union_left

/-- Helper: `stepReach` reaches a fixed point within `|Q|` iterations. -/
private theorem stepReach_fixed_point [Fintype Q] [DecidableEq Q] (M : SFA A Q) :
    M.stepReach M.reachableStates = M.reachableStates := by
  have hmono : ∀ k, (M.stepReach)^[k] {M.start} ⊆ (M.stepReach)^[k + 1] {M.start} := by
    intro k
    rw [Function.iterate_succ_apply']
    exact stepReach_subset M _
  have hstrict : ∀ k, (∀ j < k, (M.stepReach)^[j] {M.start} ≠ (M.stepReach)^[j + 1] {M.start}) →
      k + 1 ≤ ((M.stepReach)^[k] {M.start}).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hne
      have hk := ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
      have hss : (M.stepReach)^[k] {M.start} ⊂ (M.stepReach)^[k + 1] {M.start} :=
        ssubset_iff_subset_ne.mpr ⟨hmono k, hne k (Nat.lt_succ_self k)⟩
      have hlt := Finset.card_lt_card hss
      omega
  have hex : ∃ j < Fintype.card Q,
      (M.stepReach)^[j] {M.start} = (M.stepReach)^[j + 1] {M.start} := by
    by_contra hall
    push Not at hall
    have hcard := hstrict (Fintype.card Q) hall
    have hle : ((M.stepReach)^[Fintype.card Q] {M.start}).card ≤ Fintype.card Q :=
      Finset.card_le_univ _
    omega
  obtain ⟨j, hj, heq⟩ := hex
  have hconst : ∀ m, (M.stepReach)^[j + m] {M.start} = (M.stepReach)^[j] {M.start} := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [← add_assoc, Function.iterate_succ_apply' M.stepReach, ihm,
        ← Function.iterate_succ_apply' M.stepReach, ← heq]
  have h1 : M.reachableStates = (M.stepReach)^[j] {M.start} := by
    rw [SFA.reachableStates, ← Nat.add_sub_of_le (le_of_lt hj), hconst]
  rw [h1, ← Function.iterate_succ_apply' M.stepReach, ← heq]

/-- `M.reachableStates` equals the exact set of `GraphReach`-reachable states from `M.start`. -/
theorem SFA.mem_reachableStates_iff [Fintype Q] [DecidableEq Q] (M : SFA A Q) (q : Q) :
    q ∈ M.reachableStates ↔ M.GraphReach M.start q := by
  constructor
  · exact graphReach_of_mem_iter_stepReach M (Fintype.card Q)
  · intro h
    induction h with
    | refl =>
      have hsub : ∀ k, {M.start} ⊆ (M.stepReach)^[k] {M.start} := by
        intro k
        induction k with
        | zero => exact Finset.Subset.refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact Finset.Subset.trans ih (stepReach_subset M _)
      exact hsub (Fintype.card Q) (Finset.mem_singleton_self _)
    | @tail b c _ hstep ih =>
      obtain ⟨ψ, ht⟩ := hstep
      rw [← stepReach_fixed_point M]
      simp only [SFA.stepReach, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨⟨b, ψ, c⟩, ⟨ht, ih⟩, rfl⟩

/-- Table 2, Row 1 (`main.tex:470, 518-520`): for a feasible SFA, nonemptiness is equivalent to
graph reachability of an accepting state (requiring zero `sat` calls). -/
theorem SFA.nonempty_language_iff_feasible [Fintype Q] [DecidableEq Q]
    {M : SFA A Q} (hFeas : M.IsFeasible) :
    M.language ≠ 0 ↔ (M.reachableStates ∩ M.accept).Nonempty := by
  have hrun_iff : ∀ q₁ q₂, (∃ w, M.RunFrom q₁ w q₂) ↔ M.GraphReach q₁ q₂ := by
    intro q₁ q₂
    constructor
    · rintro ⟨w, hrun⟩
      induction hrun with
      | nil q => exact Relation.ReflTransGen.refl
      | @cons q q' _ d w ψ ht _ _ ih =>
        exact Relation.ReflTransGen.head ⟨ψ, ht⟩ ih
    · intro hg
      induction hg with
      | refl => exact ⟨[], .nil q₁⟩
      | @tail b c _ hstep ih =>
        obtain ⟨w, hw⟩ := ih
        obtain ⟨ψ, ht⟩ := hstep
        obtain ⟨d, hd⟩ := (SFA.isFeasible_iff M).mp hFeas ⟨b, ψ, c⟩ ht
        exact ⟨w ++ [d], hw.append (.cons ht hd (.nil c))⟩
  constructor
  · intro hne
    have hex : ∃ w, w ∈ M.language := by
      by_contra h
      push Not at h
      apply hne
      ext w
      simp [h w]
    obtain ⟨w, hw⟩ := hex
    obtain ⟨q, hq, hrun⟩ := (SFA.mem_language_iff M w).mp hw
    exact ⟨q, Finset.mem_inter.mpr
      ⟨(M.mem_reachableStates_iff q).mpr ((hrun_iff M.start q).mp ⟨w, hrun⟩), hq⟩⟩
  · rintro ⟨q, hq⟩
    simp only [Finset.mem_inter] at hq
    obtain ⟨w, hrun⟩ := (hrun_iff M.start q).mpr ((M.mem_reachableStates_iff q).mp hq.1)
    intro hzero
    have hw : w ∈ M.language := (SFA.mem_language_iff M w).mpr ⟨q, hq.2, hrun⟩
    rw [hzero] at hw
    exact hw

/-- Table 2, Row 2 (`main.tex:472, 519`): for a general SFA, emptiness + feasibility is decided
by testing satisfiability on `M.transitions.card ≤ n · m` predicates of size `≤ l` (forming
`M.toFeasible`) and checking graph reachability. -/
theorem SFA.nonempty_language_iff [Fintype Q] [DecidableEq Q] (M : SFA A Q) :
    (M.language ≠ 0 ↔ (M.toFeasible.reachableStates ∩ M.accept).Nonempty) ∧
    M.transitions.card ≤ M.stateCount * M.maxOutDegree := by
  refine ⟨?_, M.card_transitions_le⟩
  rw [← M.toFeasible_language, ← M.toFeasible_accept]
  exact SFA.nonempty_language_iff_feasible M.toFeasible_isFeasible

/-- Computable frontier propagation for membership testing (`main.tex:475-476, 523-526`). -/
def SFA.stepStates [DecidableEq Q] (M : SFA A Q) (S : Finset Q) (d : D) : Finset Q :=
  (M.transitions.filter (fun t ↦ t.src ∈ S ∧ A.evalMem d t.pred = true)).image Transition.dst

/-- Computable membership decision procedure for any SFA (`main.tex:475-476, 523-526`). -/
def SFA.acceptsDecide [DecidableEq Q] (M : SFA A Q) (w : List D) : Bool :=
  decide ((w.foldl M.stepStates {M.start} ∩ M.accept).Nonempty)

/-- Soundness and completeness of `SFA.acceptsDecide`: `M.acceptsDecide w = true ↔ w ∈ M.language`.
-/
theorem SFA.acceptsDecide_eq_true [DecidableEq Q] (M : SFA A Q) (w : List D) :
    M.acceptsDecide w = true ↔ w ∈ M.language := by
  have hfold : ∀ (S : Finset Q) (u : List D) (q' : Q),
      q' ∈ u.foldl M.stepStates S ↔ ∃ q ∈ S, M.RunFrom q u q' := by
    intro S u
    induction u generalizing S with
    | nil =>
      intro q'
      simp only [List.foldl_nil]
      constructor
      · intro h; exact ⟨q', h, .nil q'⟩
      · rintro ⟨q, hq, hrun⟩; cases hrun; exact hq
    | cons d u ih =>
      intro q'
      simp only [List.foldl_cons, ih, stepStates, Finset.mem_image, Finset.mem_filter,
        EffectiveBooleanAlgebra.evalMem_eq_true]
      constructor
      · rintro ⟨q₁, ⟨t, ⟨htM, hsrc, hd⟩, rfl⟩, hrun⟩
        exact ⟨t.src, hsrc, .cons (by cases t; exact htM) hd hrun⟩
      · rintro ⟨q, hq, hrun⟩
        cases hrun with
        | @cons _ q₁ _ _ _ ψ htM hd htail =>
          exact ⟨q₁, ⟨⟨q, ψ, q₁⟩, ⟨htM, hq, hd⟩, rfl⟩, htail⟩
  simp only [acceptsDecide, decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter,
    SFA.mem_language_iff]
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨q₀, hq₀, hrun⟩ := (hfold {M.start} w q).mp h1
    simp only [Finset.mem_singleton] at hq₀
    subst hq₀
    exact ⟨q, h2, hrun⟩
  · rintro ⟨q, hq, hrun⟩
    exact ⟨q, (hfold {M.start} w q).mpr ⟨M.start, by simp, hrun⟩, hq⟩

/-- Table 2, Row 4 (`main.tex:478-480, 529-531`): inclusion `ℒ(M₁) ⊆ ℒ(M₂)` for deterministic
complete SFAs reduces to emptiness + feasibility of `M₁ ∩ M₂.complComplete`, which has at most
`(n₁ · n₂) · (m₁ · m₂)` transitions of predicate size at most `1 + l₁ + l₂`. -/
theorem SFA.inclusion_iff_and_size {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    [DecidableEq Q₁] [DecidableEq Q₂]
    {Atom : Type*} [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hAnd : ∀ φ ψ, A.and φ ψ = .and φ ψ)
    {M₁ : SFA A Q₁} {M₂ : SFA A Q₂}
    (hDet₂ : M₂.IsDeterministic) (hComp₂ : M₂.IsComplete) :
    let P := M₁.inter M₂.complComplete
    (M₁.language ≤ M₂.language ↔ ¬ (P.toFeasible.reachableStates ∩ P.accept).Nonempty) ∧
    P.transitions.card ≤ (M₁.stateCount * M₂.stateCount) * (M₁.maxOutDegree * M₂.maxOutDegree) ∧
    P.maxPredSize ≤ 1 + M₁.maxPredSize + M₂.maxPredSize := by
  intro P
  have hlang : P.language = M₁.language ⊓ M₂.languageᶜ := by
    rw [SFA.inter_language, SFA.complComplete_language hDet₂ hComp₂]
  have hsub : M₁.language ≤ M₂.language ↔ P.language = 0 := by
    rw [hlang]
    constructor
    · intro hle
      ext w
      change (w ∈ M₁.language ∧ w ∉ M₂.language) ↔ False
      simp only [iff_false, not_and, not_not]
      exact fun hw ↦ hle hw
    · intro hzero w hw
      by_contra hnot
      have hmem : w ∈ M₁.language ⊓ M₂.languageᶜ := ⟨hw, hnot⟩
      rw [hzero] at hmem
      exact hmem
  have hsz := SFA.product_size hAnd M₁ M₂.complComplete (M₁.accept ×ˢ M₂.complComplete.accept)
  have hcomp_pres := M₂.complComplete_preserves
  have hcomp_l := (M₂.complComplete_neat_size).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, ← not_iff_not, not_not]
    exact (SFA.nonempty_language_iff P).1
  · dsimp only [P, SFA.inter]
    calc (M₁.product M₂.complComplete (M₁.accept ×ˢ M₂.complComplete.accept)).transitions.card
        ≤ (M₁.product M₂.complComplete (M₁.accept ×ˢ M₂.complComplete.accept)).stateCount *
            (M₁.product M₂.complComplete (M₁.accept ×ˢ M₂.complComplete.accept)).maxOutDegree :=
          SFA.card_transitions_le _
      _ ≤ (M₁.stateCount * M₂.complComplete.stateCount) *
            (M₁.maxOutDegree * M₂.complComplete.maxOutDegree) := by
          rw [hsz.1]
          exact Nat.mul_le_mul_left _ hsz.2.1
      _ = (M₁.stateCount * M₂.stateCount) * (M₁.maxOutDegree * M₂.maxOutDegree) := by
          rw [hcomp_pres.2.2.2.2.1, hcomp_pres.2.2.2.2.2]
  · dsimp only [P, SFA.inter]
    calc (M₁.product M₂.complComplete (M₁.accept ×ˢ M₂.complComplete.accept)).maxPredSize
        ≤ 1 + M₁.maxPredSize + M₂.complComplete.maxPredSize := hsz.2.2
      _ = 1 + M₁.maxPredSize + M₂.maxPredSize := by rw [hcomp_l]

end DecisionProcedures

end Papers.arxiv_2011_05389
