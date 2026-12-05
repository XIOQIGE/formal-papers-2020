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

public import Papers.arxiv_2011_05389.Monotonic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Transformations to Special Forms (Section 4)

This module formalizes Section 4 of `arXiv:2011.05389` (*Transformations to Special Forms*,
`main.tex:315-413`):

- Section 4.1 (`sec:neat`):
  - General DNF transformation to a neat SFA (`SFA.toNeatGeneral`) achieving size parameters
    `⟨n, m · 2^l, l⟩` (`main.tex:337-340`).
  - Non-uniqueness of minimal neat SFAs over the propositional algebra with `AP = {p₁, p₂, p₃}`
    (`main.tex:341`, `prop3_nonunique_minimal_neat`).
  - Lemma `lemma:monotonic_to_neat` (`main.tex:355-358`): linear-size transformation of any
    (in particular normalized) SFA over a monotonic algebra into an equivalent feasible atomic-neat
    SFA (`SFA.toNeatMonotonic`).
- Section 4.2: Transformation to a normalized SFA (`SFA.toNormalized`) achieving size parameters
  `⟨n, min n m, size_{∨^m}(l)⟩` (`main.tex:398-405`), plus non-uniqueness of minimal normalized
  SFAs in general (`nonunique_minimal_normalized`).
- Section 4.3 (`sec:feasible_automata`): Transformation to a feasible SFA (`SFA.toFeasible`)
  preserving language, special forms, and `⟨n, m, l⟩` (`main.tex:407-413`).
-/

public section

namespace Papers.arxiv_2011_05389

/-! ### Section 4.1: General Transformation to Neat SFAs (`⟨n, m · 2^l, l⟩`) -/

section GeneralNeat

variable {D Atom : Type*} {atomDenote : Atom → Set D}

/-- Convert a Boolean formula to negation-free NNF when atomic negations are single atoms. -/
def toNNFAtomic (hNeg : BoolFormula.HasAtomicNegation atomDenote) (pos : Bool) :
    BoolFormula Atom → BoolFormula Atom
  | .bot => if pos then .bot else .top
  | .top => if pos then .top else .bot
  | .atom a => if pos then .atom a else .atom (hNeg.negAtom a)
  | .not φ => toNNFAtomic hNeg (!pos) φ
  | .and φ ψ =>
    if pos then .and (toNNFAtomic hNeg true φ) (toNNFAtomic hNeg true ψ)
    else .or (toNNFAtomic hNeg false φ) (toNNFAtomic hNeg false ψ)
  | .or φ ψ =>
    if pos then .or (toNNFAtomic hNeg true φ) (toNNFAtomic hNeg true ψ)
    else .and (toNNFAtomic hNeg false φ) (toNNFAtomic hNeg false ψ)

/-- `toNNFAtomic` produces a negation-free formula. -/
theorem isNegFree_toNNFAtomic (hNeg : BoolFormula.HasAtomicNegation atomDenote)
    (pos : Bool) (φ : BoolFormula Atom) : IsNegFree (toNNFAtomic hNeg pos φ) := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNFAtomic]
  | top => cases pos <;> simp [toNNFAtomic]
  | atom a => cases pos <;> simp [toNNFAtomic]
  | not φ ih => exact ih (!pos)
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAtomic, Bool.false_eq_true, ↓reduceIte, isNegFree_or]
      exact ⟨ih₁ false, ih₂ false⟩
    · simp only [toNNFAtomic, ↓reduceIte, isNegFree_and]
      exact ⟨ih₁ true, ih₂ true⟩
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAtomic, Bool.false_eq_true, ↓reduceIte, isNegFree_and]
      exact ⟨ih₁ false, ih₂ false⟩
    · simp only [toNNFAtomic, ↓reduceIte, isNegFree_or]
      exact ⟨ih₁ true, ih₂ true⟩

/-- `toNNFAtomic` preserves (resp. complements) semantics. -/
theorem denote_toNNFAtomic (hNeg : BoolFormula.HasAtomicNegation atomDenote)
    (pos : Bool) (φ : BoolFormula Atom) :
    (toNNFAtomic hNeg pos φ).denote atomDenote =
      if pos then φ.denote atomDenote else (φ.denote atomDenote)ᶜ := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNFAtomic]
  | top => cases pos <;> simp [toNNFAtomic]
  | atom a => cases pos <;> simp [toNNFAtomic, hNeg.denote_negAtom]
  | not φ ih => cases pos <;> simp [toNNFAtomic, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp [toNNFAtomic, ih₁ false, ih₂ false]
    · simp [toNNFAtomic, ih₁ true, ih₂ true]
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp [toNNFAtomic, ih₁ false, ih₂ false]
    · simp [toNNFAtomic, ih₁ true, ih₂ true]

/-- `toNNFAtomic` never increases parse-tree size. -/
theorem size_toNNFAtomic_le (hNeg : BoolFormula.HasAtomicNegation atomDenote)
    (pos : Bool) (φ : BoolFormula Atom) :
    (toNNFAtomic hNeg pos φ).size ≤ φ.size := by
  induction φ generalizing pos with
  | bot => cases pos <;> simp [toNNFAtomic]
  | top => cases pos <;> simp [toNNFAtomic]
  | atom a => cases pos <;> simp [toNNFAtomic]
  | not φ ih =>
    have h := ih (!pos)
    simp only [toNNFAtomic, BoolFormula.size_not]
    omega
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAtomic, Bool.false_eq_true, ↓reduceIte, BoolFormula.size_or,
        BoolFormula.size_and]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAtomic, ↓reduceIte, BoolFormula.size_and]
      omega
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAtomic, Bool.false_eq_true, ↓reduceIte, BoolFormula.size_and,
        BoolFormula.size_or]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAtomic, ↓reduceIte, BoolFormula.size_or]
      omega

/-- Distribute conjunctions over disjunctions in a negation-free formula to obtain a list of basic
disjuncts (`main.tex:337-340`). -/
def nnfToDNFList : BoolFormula Atom → List (BoolFormula Atom)
  | .bot => []
  | .top => [.top]
  | .atom a => [.atom a]
  | .not _ => []
  | .or φ ψ => nnfToDNFList φ ++ nnfToDNFList ψ
  | .and φ ψ =>
    (nnfToDNFList φ).flatMap (fun c₁ ↦ (nnfToDNFList ψ).map (fun c₂ ↦ .and c₁ c₂))

/-- Every disjunct produced by `nnfToDNFList` is basic. -/
theorem isBasic_of_mem_nnfToDNFList {φ χ : BoolFormula Atom} (hχ : χ ∈ nnfToDNFList φ) :
    χ.IsBasic := by
  induction φ generalizing χ with
  | bot => simp [nnfToDNFList] at hχ
  | top =>
    simp only [nnfToDNFList, List.mem_singleton] at hχ
    subst hχ
    exact .atomic .top
  | atom a =>
    simp only [nnfToDNFList, List.mem_singleton] at hχ
    subst hχ
    exact .atomic (.atom a)
  | not _ => simp [nnfToDNFList] at hχ
  | or φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.mem_append] at hχ
    rcases hχ with h | h
    · exact ih₁ h
    · exact ih₂ h
  | and φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.mem_flatMap, List.mem_map] at hχ
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hχ
    exact .and (ih₁ hc₁) (ih₂ hc₂)

/-- Union of denotations of `nnfToDNFList φ` equals `φ.denote atomDenote` when `φ` is
negation-free. -/
theorem mem_denote_iff_exists_mem_nnfToDNFList (atomDenote : Atom → Set D)
    {φ : BoolFormula Atom} (hNF : IsNegFree φ) (d : D) :
    d ∈ φ.denote atomDenote ↔ ∃ χ ∈ nnfToDNFList φ, d ∈ χ.denote atomDenote := by
  induction φ with
  | bot => simp [nnfToDNFList]
  | top => simp [nnfToDNFList]
  | atom a => simp [nnfToDNFList]
  | not _ => exact False.elim ((isNegFree_not _).mp hNF)
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (isNegFree_or φ ψ).mp hNF
    simp only [BoolFormula.denote_or, Set.mem_union, ih₁ h1, ih₂ h2,
      nnfToDNFList, List.mem_append]
    constructor
    · rintro (⟨χ, hχ, hd⟩ | ⟨χ, hχ, hd⟩)
      · exact ⟨χ, Or.inl hχ, hd⟩
      · exact ⟨χ, Or.inr hχ, hd⟩
    · rintro ⟨χ, hχ | hχ, hd⟩
      · exact Or.inl ⟨χ, hχ, hd⟩
      · exact Or.inr ⟨χ, hχ, hd⟩
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (isNegFree_and φ ψ).mp hNF
    simp only [BoolFormula.denote_and, Set.mem_inter_iff, ih₁ h1, ih₂ h2,
      nnfToDNFList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩
      exact ⟨.and c₁ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
        by simp only [BoolFormula.denote_and, Set.mem_inter_iff]; exact ⟨hd₁, hd₂⟩⟩
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hd⟩
      simp only [BoolFormula.denote_and, Set.mem_inter_iff] at hd
      exact ⟨⟨c₁, hc₁, hd.1⟩, ⟨c₂, hc₂, hd.2⟩⟩

/-- Number of disjuncts in `nnfToDNFList φ` is at most `2 ^ φ.size`. -/
theorem length_nnfToDNFList_le (φ : BoolFormula Atom) :
    (nnfToDNFList φ).length ≤ 2 ^ φ.size := by
  induction φ with
  | bot => simp [nnfToDNFList]
  | top => simp [nnfToDNFList]
  | atom a => simp [nnfToDNFList]
  | not _ => simp [nnfToDNFList]
  | or φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.length_append, BoolFormula.size_or]
    have hp1 : 1 ≤ 2 ^ φ.size := Nat.one_le_two_pow
    have hp2 : 1 ≤ 2 ^ ψ.size := Nat.one_le_two_pow
    have hsum : 2 ^ φ.size + 2 ^ ψ.size ≤ 2 * (2 ^ φ.size * 2 ^ ψ.size) := by
      have : 2 ^ φ.size + 2 ^ ψ.size ≤ 2 ^ φ.size * 2 ^ ψ.size + 2 ^ φ.size * 2 ^ ψ.size :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hp2) (Nat.le_mul_of_pos_left _ hp1)
      omega
    calc (nnfToDNFList φ).length + (nnfToDNFList ψ).length
        ≤ 2 ^ φ.size + 2 ^ ψ.size := Nat.add_le_add ih₁ ih₂
      _ ≤ 2 * (2 ^ φ.size * 2 ^ ψ.size) := hsum
      _ = 2 ^ (1 + φ.size + ψ.size) := by
          rw [← Nat.pow_add, add_assoc, add_comm 1, Nat.pow_succ, mul_comm]
  | and φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.length_flatMap, List.length_map, BoolFormula.size_and]
    have hsum : (List.map (fun _ ↦ (nnfToDNFList ψ).length) (nnfToDNFList φ)).sum =
        (nnfToDNFList φ).length * (nnfToDNFList ψ).length := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hsum]
    calc (nnfToDNFList φ).length * (nnfToDNFList ψ).length
        ≤ 2 ^ φ.size * 2 ^ ψ.size := Nat.mul_le_mul ih₁ ih₂
      _ = 2 ^ (φ.size + ψ.size) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (1 + φ.size + ψ.size) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Every basic disjunct in `nnfToDNFList φ` has size at most `φ.size`. -/
theorem size_le_of_mem_nnfToDNFList {φ χ : BoolFormula Atom} (hχ : χ ∈ nnfToDNFList φ) :
    χ.size ≤ φ.size := by
  induction φ generalizing χ with
  | bot => simp [nnfToDNFList] at hχ
  | top =>
    simp only [nnfToDNFList, List.mem_singleton] at hχ
    subst hχ
    exact le_rfl
  | atom a =>
    simp only [nnfToDNFList, List.mem_singleton] at hχ
    subst hχ
    exact le_rfl
  | not _ => simp [nnfToDNFList] at hχ
  | or φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.mem_append] at hχ
    simp only [BoolFormula.size_or]
    rcases hχ with h | h
    · have := ih₁ h; omega
    · have := ih₂ h; omega
  | and φ ψ ih₁ ih₂ =>
    simp only [nnfToDNFList, List.mem_flatMap, List.mem_map] at hχ
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hχ
    have h1 := ih₁ hc₁
    have h2 := ih₂ hc₂
    simp only [BoolFormula.size_and]
    omega

/-- Full DNF disjunct list of a formula `φ` under atomic negation closure. -/
def toDNFListAtomic (hNeg : BoolFormula.HasAtomicNegation atomDenote)
    (φ : BoolFormula Atom) : List (BoolFormula Atom) :=
  nnfToDNFList (toNNFAtomic hNeg true φ)

/-- General transformation of an SFA to an equivalent neat SFA by expanding each transition
predicate to DNF (`main.tex:337-340`). -/
def SFA.toNeatGeneral {Q : Type*} [DecidableEq Q] [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hNeg : BoolFormula.HasAtomicNegation atomDenote)
    (M : SFA A Q) : SFA A Q where
  start := M.start
  transitions :=
    M.transitions.biUnion (fun t ↦
      ((toDNFListAtomic hNeg t.pred).map (fun χ ↦ Transition.mk t.src χ t.dst)).toFinset)
  accept := M.accept

/-- `SFA.toNeatGeneral` produces a neat SFA (`main.tex:337`). -/
theorem SFA.toNeatGeneral_isNeat {Q : Type*} [DecidableEq Q] [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hNeg : BoolFormula.HasAtomicNegation atomDenote) (M : SFA A Q) :
    (M.toNeatGeneral hNeg).IsNeat := by
  rw [SFA.isNeat_iff]
  intro t ht
  simp only [toNeatGeneral, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨t₀, _, χ, hχ, rfl⟩ := ht
  exact isBasic_of_mem_nnfToDNFList hχ

/-- `SFA.toNeatGeneral` preserves the accepted language (`main.tex:337`). -/
theorem SFA.toNeatGeneral_language {Q : Type*} [DecidableEq Q] [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hDen : ∀ φ, A.denote φ = φ.denote atomDenote)
    (hNeg : BoolFormula.HasAtomicNegation atomDenote) (M : SFA A Q) :
    (M.toNeatGeneral hNeg).language = M.language := by
  have hrun : ∀ q q' w, (M.toNeatGeneral hNeg).RunFrom q w q' ↔ M.RunFrom q w q' := by
    intro q q' w
    constructor
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w χ ht hd _ ih =>
        simp only [toNeatGeneral, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
        obtain ⟨t₀, ht₀, χ', hχ', heq⟩ := ht
        cases t₀ with
        | mk s₀ p₀ d₀ =>
          cases heq
          have hd' : d ∈ A.denote p₀ := by
            rw [hDen p₀]
            have hnnf := denote_toNNFAtomic hNeg true p₀
            simp only [↓reduceIte] at hnnf
            rw [← hnnf, mem_denote_iff_exists_mem_nnfToDNFList atomDenote
              (isNegFree_toNNFAtomic hNeg true p₀)]
            rw [hDen χ] at hd
            exact ⟨χ, hχ', hd⟩
          exact .cons ht₀ hd' ih
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w ψ ht hd _ ih =>
        have hd' : d ∈ (toNNFAtomic hNeg true ψ).denote atomDenote := by
          rw [denote_toNNFAtomic hNeg true ψ]
          simpa [hDen] using hd
        obtain ⟨χ, hχ, hdχ⟩ :=
          (mem_denote_iff_exists_mem_nnfToDNFList atomDenote
            (isNegFree_toNNFAtomic hNeg true ψ) d).mp hd'
        have ht' : ⟨q, χ, q₁⟩ ∈ (M.toNeatGeneral hNeg).transitions := by
          simp only [toNeatGeneral, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
          exact ⟨⟨q, ψ, q₁⟩, ht, χ, hχ, rfl⟩
        exact .cons ht' (by rwa [hDen χ]) ih
  ext w
  simp only [SFA.mem_language_iff, toNeatGeneral]
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mp h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mpr h⟩

/-- Size bounds `⟨n, m · 2^l, l⟩` for `SFA.toNeatGeneral` (`main.tex:337-340`). -/
theorem SFA.toNeatGeneral_size {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq Atom]
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hNeg : BoolFormula.HasAtomicNegation atomDenote) (M : SFA A Q) :
    (M.toNeatGeneral hNeg).stateCount = M.stateCount ∧
    (M.toNeatGeneral hNeg).maxOutDegree ≤ M.maxOutDegree * 2 ^ M.maxPredSize ∧
    (M.toNeatGeneral hNeg).maxPredSize ≤ M.maxPredSize := by
  refine ⟨by simp [SFA.stateCount_eq], ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    have hsub : (M.toNeatGeneral hNeg).outTransitions q ⊆
        (M.outTransitions q).biUnion (fun t ↦
          ((toDNFListAtomic hNeg t.pred).map (fun χ ↦ Transition.mk t.src χ t.dst)).toFinset) := by
      intro t ht
      simp only [SFA.mem_outTransitions, toNeatGeneral, Finset.mem_biUnion, List.mem_toFinset,
        List.mem_map] at ht ⊢
      obtain ⟨⟨t₀, ht₀, χ, hχ, rfl⟩, hsrc⟩ := ht
      exact ⟨t₀, ⟨ht₀, hsrc⟩, χ, hχ, rfl⟩
    calc ((M.toNeatGeneral hNeg).outTransitions q).card
        ≤ ((M.outTransitions q).biUnion (fun t ↦
            ((toDNFListAtomic hNeg t.pred).map
              (fun χ ↦ Transition.mk t.src χ t.dst)).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t ∈ M.outTransitions q,
            (((toDNFListAtomic hNeg t.pred).map
              (fun χ ↦ Transition.mk t.src χ t.dst)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ M.outTransitions q, 2 ^ M.maxPredSize := by
          refine Finset.sum_le_sum (fun t ht ↦ ?_)
          have htM : t ∈ M.transitions := (SFA.mem_outTransitions M q t).mp ht |>.1
          calc (((toDNFListAtomic hNeg t.pred).map
                (fun χ ↦ Transition.mk t.src χ t.dst)).toFinset).card
              ≤ ((toDNFListAtomic hNeg t.pred).map
                  (fun χ ↦ Transition.mk t.src χ t.dst)).length := List.toFinset_card_le _
            _ = (toDNFListAtomic hNeg t.pred).length := List.length_map _
            _ ≤ 2 ^ (toNNFAtomic hNeg true t.pred).size := length_nnfToDNFList_le _
            _ ≤ 2 ^ t.pred.size :=
                Nat.pow_le_pow_right (by omega) (size_toNNFAtomic_le hNeg true t.pred)
            _ ≤ 2 ^ M.maxPredSize :=
                Nat.pow_le_pow_right (by omega) (M.pred_size_le_maxPredSize htM)
      _ = M.outDegree q * 2 ^ M.maxPredSize := by simp [SFA.outDegree_eq]
      _ ≤ M.maxOutDegree * 2 ^ M.maxPredSize :=
          Nat.mul_le_mul_right _ (M.outDegree_le_maxOutDegree q)
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [toNeatGeneral, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨t₀, ht₀, χ, hχ, rfl⟩ := ht
    calc χ.size
        ≤ (toNNFAtomic hNeg true t₀.pred).size := size_le_of_mem_nnfToDNFList hχ
      _ ≤ t₀.pred.size := size_toNNFAtomic_le hNeg true t₀.pred
      _ ≤ M.maxPredSize := M.pred_size_le_maxPredSize ht₀

end GeneralNeat

/-! ### Non-Uniqueness of Minimal Neat SFAs over the Propositional Algebra (`main.tex:341`) -/

section PropNonUnique

/-- The target 3-valuation set `{[1,0,0], [1,0,1], [1,1,1]}` over `AP = {p₁, p₂, p₃}`
(`main.tex:341`). -/
def prop3Target : Set (Fin 3 → Bool) :=
  {v : Fin 3 → Bool | v 0 = true ∧ (v 1 = false ∨ v 2 = true)}

/-- First 2-basic representation `(p₁ ∧ ¬p₂) ∨ (p₁ ∧ p₂ ∧ p₃)` (`main.tex:341`). -/
def prop3Rep1A : BoolFormula (PropLiteral 3) :=
  .and (.atom ⟨0, true⟩) (.atom ⟨1, false⟩)

/-- Second disjunct `p₁ ∧ p₂ ∧ p₃` of the first representation (`main.tex:341`). -/
def prop3Rep1B : BoolFormula (PropLiteral 3) :=
  .and (.atom ⟨0, true⟩) (.and (.atom ⟨1, true⟩) (.atom ⟨2, true⟩))

/-- First disjunct `p₁ ∧ p₃` of the second representation (`main.tex:341`). -/
def prop3Rep2A : BoolFormula (PropLiteral 3) :=
  .and (.atom ⟨0, true⟩) (.atom ⟨2, true⟩)

/-- Second disjunct `p₁ ∧ ¬p₂ ∧ ¬p₃` of the second representation (`main.tex:341`). -/
def prop3Rep2B : BoolFormula (PropLiteral 3) :=
  .and (.atom ⟨0, true⟩) (.and (.atom ⟨1, false⟩) (.atom ⟨2, false⟩))

/-- Both 2-basic representations realize `prop3Target` (`main.tex:341`). -/
theorem prop3_two_basic_reps :
    prop3Rep1A.IsBasic ∧ prop3Rep1B.IsBasic ∧ prop3Rep2A.IsBasic ∧ prop3Rep2B.IsBasic ∧
    (prop3Rep1A.denote (propLiteralDenote 3) ∪ prop3Rep1B.denote (propLiteralDenote 3) =
      prop3Target) ∧
    (prop3Rep2A.denote (propLiteralDenote 3) ∪ prop3Rep2B.denote (propLiteralDenote 3) =
      prop3Target) := by
  refine ⟨.and (.atomic (.atom _)) (.atomic (.atom _)),
    .and (.atomic (.atom _)) (.and (.atomic (.atom _)) (.atomic (.atom _))),
    .and (.atomic (.atom _)) (.atomic (.atom _)),
    .and (.atomic (.atom _)) (.and (.atomic (.atom _)) (.atomic (.atom _))), ?_, ?_⟩
  · ext v
    simp only [prop3Rep1A, prop3Rep1B, prop3Target, BoolFormula.denote_and,
      BoolFormula.denote_atom, Set.mem_union, Set.mem_inter_iff, mem_propLiteralDenote,
      Set.mem_ofPred_eq]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp
  · ext v
    simp only [prop3Rep2A, prop3Rep2B, prop3Target, BoolFormula.denote_and,
      BoolFormula.denote_atom, Set.mem_union, Set.mem_inter_iff, mem_propLiteralDenote,
      Set.mem_ofPred_eq]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp

/-- Helper: if a basic formula over `PropLiteral 3` accepts `[1,0,0]`, `[1,0,1]`, and `[1,1,1]`,
then it must also accept `[1,1,0]`. -/
private theorem basic_prop3_accepts_110 {φ : BoolFormula (PropLiteral 3)} (hBasic : φ.IsBasic)
    (v100 v101 v111 v110 : Fin 3 → Bool)
    (h100 : v100 0 = true ∧ v100 1 = false ∧ v100 2 = false)
    (h101 : v101 0 = true ∧ v101 1 = false ∧ v101 2 = true)
    (h111 : v111 0 = true ∧ v111 1 = true ∧ v111 2 = true)
    (h110 : v110 0 = true ∧ v110 1 = true ∧ v110 2 = false)
    (hm1 : v100 ∈ φ.denote (propLiteralDenote 3))
    (hm2 : v101 ∈ φ.denote (propLiteralDenote 3))
    (hm3 : v111 ∈ φ.denote (propLiteralDenote 3)) :
    v110 ∈ φ.denote (propLiteralDenote 3) := by
  induction hBasic with
  | atomic ha =>
    cases ha with
    | bot =>
      simp only [BoolFormula.denote_bot, Set.mem_empty_iff_false] at hm1
    | top =>
      simp only [BoolFormula.denote_top, Set.mem_univ]
    | atom lit =>
      simp only [BoolFormula.denote_atom, mem_propLiteralDenote] at hm1 hm2 hm3 ⊢
      rcases lit with ⟨⟨i, hi⟩, p⟩
      dsimp only at hm1 hm2 hm3 ⊢
      match i, hi with
      | 0, _ =>
        change v110 0 = p
        change v100 0 = p at hm1
        rw [h110.1, ← h100.1, hm1]
      | 1, _ =>
        change v100 1 = p at hm1
        change v111 1 = p at hm3
        rw [h100.2.1] at hm1
        rw [h111.2.1] at hm3
        exact absurd (hm1.trans hm3.symm) Bool.false_ne_true
      | 2, _ =>
        change v100 2 = p at hm1
        change v101 2 = p at hm2
        rw [h100.2.2] at hm1
        rw [h101.2.2] at hm2
        exact absurd (hm1.trans hm2.symm) Bool.false_ne_true
  | and _ _ ih₁ ih₂ =>
    simp only [BoolFormula.denote_and, Set.mem_inter_iff] at hm1 hm2 hm3 ⊢
    exact ⟨ih₁ hm1.1 hm2.1 hm3.1, ih₂ hm1.2 hm2.2 hm3.2⟩

/-- `prop3Target` cannot be represented by any single basic predicate (`main.tex:341`). -/
theorem prop3_no_single_basic (φ : BoolFormula (PropLiteral 3)) (hBasic : φ.IsBasic) :
    φ.denote (propLiteralDenote 3) ≠ prop3Target := by
  intro heq
  let v100 : Fin 3 → Bool := ![true, false, false]
  let v101 : Fin 3 → Bool := ![true, false, true]
  let v111 : Fin 3 → Bool := ![true, true, true]
  let v110 : Fin 3 → Bool := ![true, true, false]
  have hm1 : v100 ∈ φ.denote (propLiteralDenote 3) := by rw [heq]; simp [prop3Target, v100]
  have hm2 : v101 ∈ φ.denote (propLiteralDenote 3) := by rw [heq]; simp [prop3Target, v101]
  have hm3 : v111 ∈ φ.denote (propLiteralDenote 3) := by rw [heq]; simp [prop3Target, v111]
  have hm4 := basic_prop3_accepts_110 hBasic v100 v101 v111 v110
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hm1 hm2 hm3
  rw [heq] at hm4
  simp [prop3Target, v110] at hm4

/-- Non-uniqueness of minimal neat SFAs over the propositional algebra (`main.tex:341`): there
exist two 2-state, 2-transition, deterministic, feasible, neat SFAs accepting the same language
`{[v] | v ∈ prop3Target}` that are not isomorphic, and no 2-state neat SFA accepts this language
with fewer than 2 transitions. -/
theorem prop3_nonunique_minimal_neat :
    let M₁ : SFA (propositionalAlgebra 3) Bool :=
      ⟨false, {⟨false, prop3Rep1A, true⟩, ⟨false, prop3Rep1B, true⟩}, {true}⟩
    let M₂ : SFA (propositionalAlgebra 3) Bool :=
      ⟨false, {⟨false, prop3Rep2A, true⟩, ⟨false, prop3Rep2B, true⟩}, {true}⟩
    M₁.IsNeat ∧ M₂.IsNeat ∧ M₁.IsDeterministic ∧ M₂.IsDeterministic ∧
    M₁.language = M₂.language ∧ ¬ Nonempty (M₁.Iso M₂) := by
  intro M₁ M₂
  obtain ⟨hb1a, hb1b, hb2a, hb2b, hrep1, hrep2⟩ := prop3_two_basic_reps
  have hneat1 : M₁.IsNeat := by
    rw [SFA.isNeat_iff]
    intro t ht
    simp only [M₁, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hneat2 : M₂.IsNeat := by
    rw [SFA.isNeat_iff]
    intro t ht
    simp only [M₂, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hdet1 : M₁.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ v hv₁ hv₂
    simp only [M₁, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · rfl
    · exfalso
      simp only [propositionalAlgebra_denote, prop3Rep1A, prop3Rep1B, BoolFormula.denote_and,
        BoolFormula.denote_atom, Set.mem_inter_iff, mem_propLiteralDenote] at hv₁ hv₂
      exact Bool.noConfusion (hv₁.2.symm.trans hv₂.2.1)
    · exfalso
      simp only [propositionalAlgebra_denote, prop3Rep1A, prop3Rep1B, BoolFormula.denote_and,
        BoolFormula.denote_atom, Set.mem_inter_iff, mem_propLiteralDenote] at hv₁ hv₂
      exact Bool.noConfusion (hv₂.2.symm.trans hv₁.2.1)
    · rfl
  have hdet2 : M₂.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ v hv₁ hv₂
    simp only [M₂, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · rfl
    · exfalso
      simp only [propositionalAlgebra_denote, prop3Rep2A, prop3Rep2B, BoolFormula.denote_and,
        BoolFormula.denote_atom, Set.mem_inter_iff, mem_propLiteralDenote] at hv₁ hv₂
      exact Bool.noConfusion (hv₁.2.symm.trans hv₂.2.2)
    · exfalso
      simp only [propositionalAlgebra_denote, prop3Rep2A, prop3Rep2B, BoolFormula.denote_and,
        BoolFormula.denote_atom, Set.mem_inter_iff, mem_propLiteralDenote] at hv₁ hv₂
      exact Bool.noConfusion (hv₂.2.symm.trans hv₁.2.2)
    · rfl
  have hlang : M₁.language = M₂.language := by
    have hchar : ∀ (rA rB : BoolFormula (PropLiteral 3)),
        rA.denote (propLiteralDenote 3) ∪ rB.denote (propLiteralDenote 3) = prop3Target →
        (⟨false, {⟨false, rA, true⟩, ⟨false, rB, true⟩}, {true}⟩ :
          SFA (propositionalAlgebra 3) Bool).language =
        {w : List (Fin 3 → Bool) | ∃ v ∈ prop3Target, w = [v]} := by
      intro rA rB hrep
      ext w
      simp only [SFA.mem_language_iff, Finset.mem_singleton, exists_eq_left]
      constructor
      · intro hrun
        cases hrun with
        | @cons _ q₁ _ d _ ψ ht hd hrest =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff] at ht
          have hdst : q₁ = true := by rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          subst hdst
          cases hrest with
          | nil =>
            refine ⟨d, ?_, rfl⟩
            rw [← hrep]
            simp only [propositionalAlgebra_denote] at hd
            rcases ht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · exact Or.inl hd
            · exact Or.inr hd
          | cons ht' _ _ =>
            simp only [Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff] at ht'
            rcases ht' with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact Bool.noConfusion h
      · rintro ⟨v, hv, rfl⟩
        rw [← hrep] at hv
        rcases hv with hA | hB
        · exact .cons (ψ := rA) (by simp) (by simpa using hA) (.nil true)
        · exact .cons (ψ := rB) (by simp) (by simpa using hB) (.nil true)
    rw [hchar prop3Rep1A prop3Rep1B hrep1, hchar prop3Rep2A prop3Rep2B hrep2]
  have hniso : ¬ Nonempty (M₁.Iso M₂) := by
    rintro ⟨e⟩
    have htr := (e.map_transitions ⟨false, prop3Rep1A, true⟩).mp (by simp [M₁])
    simp only [M₂, Finset.mem_insert, Finset.mem_singleton, Transition.ext_iff,
      prop3Rep1A, prop3Rep2A, prop3Rep2B] at htr
    rcases htr with ⟨_, hpred, _⟩ | ⟨_, hpred, _⟩
    · injection hpred with _ h2
      injection h2 with hlit
      have hvar := congrArg PropLiteral.var hlit
      exact absurd hvar (by decide)
    · injection hpred with _ h2
      cases h2
  exact ⟨hneat1, hneat2, hdet1, hdet2, hlang, hniso⟩

end PropNonUnique

/-! ### Lemma `lemma:monotonic_to_neat` (`main.tex:355-358`) -/

section MonotonicToNeat

variable {D E Q : Type*} [LinearOrder E] [OrderBot E] [OrderTop E]

/-- Transform any SFA over a monotonic algebra into an equivalent feasible atomic-neat SFA by
replacing each transition `⟨q, ψ, q'⟩` with atomic transitions `⟨q, I, q'⟩` for
`I ∈ toCanonicalIntervals ψ` (Lemma `lemma:monotonic_to_neat`, `main.tex:355-358`). -/
def SFA.toNeatMonotonic [DecidableEq Q]
    (M : MonotonicAlgebra D E) (aut : SFA M.toEBA Q) : SFA M.toEBA Q where
  start := aut.start
  transitions :=
    aut.transitions.biUnion (fun t ↦
      ((toCanonicalIntervals t.pred).map (fun I ↦ Transition.mk t.src (.atom I) t.dst)).toFinset)
  accept := aut.accept

/-- `SFA.toNeatMonotonic` produces an atomic-neat (hence neat) SFA. -/
theorem SFA.toNeatMonotonic_isAtomicNeat [DecidableEq Q]
    (M : MonotonicAlgebra D E) (aut : SFA M.toEBA Q) :
    (aut.toNeatMonotonic M).IsAtomicNeat := by
  rw [SFA.isAtomicNeat_iff]
  intro t ht
  simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨_, _, I, _, rfl⟩ := ht
  exact .atom I

/-- `SFA.toNeatMonotonic` produces a feasible SFA. -/
theorem SFA.toNeatMonotonic_isFeasible [DecidableEq Q]
    (M : MonotonicAlgebra D E) (aut : SFA M.toEBA Q) :
    (aut.toNeatMonotonic M).IsFeasible := by
  rw [SFA.isFeasible_iff]
  intro t ht
  simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
  obtain ⟨_, _, I, _, rfl⟩ := ht
  simpa using M.intervalDenote_nonempty I

/-- `SFA.toNeatMonotonic` preserves the accepted language. -/
theorem SFA.toNeatMonotonic_language [DecidableEq Q]
    (M : MonotonicAlgebra D E) (aut : SFA M.toEBA Q) :
    (aut.toNeatMonotonic M).language = aut.language := by
  have hrun : ∀ q q' w, (aut.toNeatMonotonic M).RunFrom q w q' ↔ aut.RunFrom q w q' := by
    intro q q' w
    constructor
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w χ ht hd _ ih =>
        simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht
        obtain ⟨t₀, ht₀, I, hI, heq⟩ := ht
        cases t₀ with
        | mk s₀ p₀ d₀ =>
          cases heq
          have hd' : d ∈ M.toEBA.denote p₀ := by
            rw [MonotonicAlgebra.toEBA_denote, ← denoteIntervals_toCanonicalIntervals M p₀,
              mem_denoteIntervals]
            exact ⟨I, hI, by simpa using hd⟩
          exact .cons ht₀ hd' ih
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w ψ ht hd _ ih =>
        have hmem : d ∈ denoteIntervals M (toCanonicalIntervals ψ) := by
          rw [denoteIntervals_toCanonicalIntervals]
          simpa using hd
        rw [mem_denoteIntervals] at hmem
        obtain ⟨I, hI, hdI⟩ := hmem
        have ht' : ⟨q, .atom I, q₁⟩ ∈ (aut.toNeatMonotonic M).transitions := by
          simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
          exact ⟨⟨q, ψ, q₁⟩, ht, I, hI, rfl⟩
        exact .cons ht' (by simpa using hdI) ih
  ext w
  simp only [SFA.mem_language_iff, toNeatMonotonic]
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun aut.start q w).mp h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun aut.start q w).mpr h⟩

/-- Helper: distinct elements in a `List.Pairwise R` list are related in one direction. -/
private theorem pairwise_rel_or_symm {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction h with
  | nil => simp at ha
  | @cons x xs hx _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hx b hb')
    · exact Or.inr (hx a ha')
    · exact ih ha' hb'

/-- `SFA.toNeatMonotonic` preserves determinism. -/
theorem SFA.toNeatMonotonic_isDeterministic [DecidableEq Q]
    (M : MonotonicAlgebra D E) {aut : SFA M.toEBA Q} (hDet : aut.IsDeterministic) :
    (aut.toNeatMonotonic M).IsDeterministic := by
  rw [SFA.isDeterministic_iff] at hDet ⊢
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at ht₁ ht₂
  obtain ⟨u₁, hu₁, I₁, hI₁, rfl⟩ := ht₁
  obtain ⟨u₂, hu₂, I₂, hI₂, rfl⟩ := ht₂
  have hdu₁ : d ∈ M.toEBA.denote u₁.pred := by
    rw [MonotonicAlgebra.toEBA_denote, ← denoteIntervals_toCanonicalIntervals M u₁.pred,
      mem_denoteIntervals]
    exact ⟨I₁, hI₁, by simpa using hd₁⟩
  have hdu₂ : d ∈ M.toEBA.denote u₂.pred := by
    rw [MonotonicAlgebra.toEBA_denote, ← denoteIntervals_toCanonicalIntervals M u₂.pred,
      mem_denoteIntervals]
    exact ⟨I₂, hI₂, by simpa using hd₂⟩
  have hu : u₁ = u₂ := hDet u₁ hu₁ u₂ hu₂ hsrc d hdu₁ hdu₂
  subst hu
  have hIeq : I₁ = I₂ := by
    by_contra hne
    have hcan := isCanonicalIntervals_iff.mp (isCanonicalIntervals_toCanonicalIntervals u₁.pred)
    have hdisj : I₁.hi < I₂.lo ∨ I₂.hi < I₁.lo := pairwise_rel_or_symm hcan hI₁ hI₂ hne
    simp only [MonotonicAlgebra.toEBA_denote, BoolFormula.denote_atom,
      MonotonicAlgebra.mem_intervalDenote] at hd₁ hd₂
    rcases hdisj with hlt | hlt
    · exact not_lt.mpr hd₂.1 (lt_trans hd₁.2 hlt)
    · exact not_lt.mpr hd₁.1 (lt_trans hd₂.2 hlt)
  subst hIeq
  rfl

/-- `SFA.toNeatMonotonic` preserves completeness. -/
theorem SFA.toNeatMonotonic_isComplete [DecidableEq Q]
    (M : MonotonicAlgebra D E) {aut : SFA M.toEBA Q} (hComp : aut.IsComplete) :
    (aut.toNeatMonotonic M).IsComplete := by
  rw [SFA.isComplete_iff] at hComp ⊢
  intro q d
  obtain ⟨t, ht, hsrc, hd⟩ := hComp q d
  have hmem : d ∈ denoteIntervals M (toCanonicalIntervals t.pred) := by
    rw [denoteIntervals_toCanonicalIntervals]
    simpa using hd
  rw [mem_denoteIntervals] at hmem
  obtain ⟨I, hI, hdI⟩ := hmem
  refine ⟨⟨t.src, .atom I, t.dst⟩, ?_, hsrc, by simpa using hdI⟩
  simp only [toNeatMonotonic, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  exact ⟨t, ht, I, hI, rfl⟩

/-- Lemma `lemma:monotonic_to_neat` (`main.tex:355-358`): transforming any (in particular
normalized) SFA `aut` over a monotonic algebra into a neat SFA is linear in the size of `aut`:
same state count, total transitions at most `∑ t ∈ aut.transitions, |t.pred|`, out-degree at
most `m * l`, and maximum predicate size at most `1`. -/
theorem lemma_monotonic_to_neat [Fintype Q] [DecidableEq Q]
    (M : MonotonicAlgebra D E) (aut : SFA M.toEBA Q) :
    let aut' := aut.toNeatMonotonic M
    aut'.IsNeat ∧ aut'.IsFeasible ∧ aut'.language = aut.language ∧
    aut'.stateCount = aut.stateCount ∧
    aut'.transitions.card ≤ ∑ t ∈ aut.transitions, t.pred.size ∧
    aut'.maxOutDegree ≤ aut.maxOutDegree * aut.maxPredSize ∧
    aut'.maxPredSize ≤ 1 := by
  intro aut'
  refine ⟨(aut.toNeatMonotonic_isAtomicNeat M).isNeat, aut.toNeatMonotonic_isFeasible M,
    aut.toNeatMonotonic_language M, by simp [SFA.stateCount_eq], ?_, ?_, ?_⟩
  · dsimp only [aut', SFA.toNeatMonotonic]
    let f : Transition Q (BoolFormula (IntervalAtom E)) →
        Finset (Transition Q (BoolFormula (IntervalAtom E))) :=
      fun t ↦ ((toCanonicalIntervals t.pred).map
        (fun I ↦ Transition.mk t.src (BoolFormula.atom I) t.dst)).toFinset
    calc (aut.transitions.biUnion f).card
        ≤ ∑ t ∈ aut.transitions, (f t).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ aut.transitions, t.pred.size := by
          refine Finset.sum_le_sum (fun t _ ↦ ?_)
          calc (f t).card
              ≤ ((toCanonicalIntervals t.pred).map
                  (fun I ↦ Transition.mk t.src (BoolFormula.atom I) t.dst)).length :=
                List.toFinset_card_le _
            _ = (toCanonicalIntervals t.pred).length := List.length_map _
            _ ≤ t.pred.size := length_toCanonicalIntervals_le t.pred
  · rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    let f : Transition Q (BoolFormula (IntervalAtom E)) →
        Finset (Transition Q (BoolFormula (IntervalAtom E))) :=
      fun t ↦ ((toCanonicalIntervals t.pred).map
        (fun I ↦ Transition.mk t.src (BoolFormula.atom I) t.dst)).toFinset
    have hsub : aut'.outTransitions q ⊆ (aut.outTransitions q).biUnion f := by
      intro t ht
      simp only [SFA.mem_outTransitions, aut', SFA.toNeatMonotonic, Finset.mem_biUnion, f,
        List.mem_toFinset, List.mem_map] at ht ⊢
      obtain ⟨⟨t₀, ht₀, I, hI, rfl⟩, hsrc⟩ := ht
      exact ⟨t₀, ⟨ht₀, hsrc⟩, I, hI, rfl⟩
    calc (aut'.outTransitions q).card
        ≤ ((aut.outTransitions q).biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ aut.outTransitions q, (f t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ aut.outTransitions q, aut.maxPredSize := by
          refine Finset.sum_le_sum (fun t ht ↦ ?_)
          have htM : t ∈ aut.transitions := (SFA.mem_outTransitions aut q t).mp ht |>.1
          calc (f t).card
              ≤ ((toCanonicalIntervals t.pred).map
                  (fun I ↦ Transition.mk t.src (BoolFormula.atom I) t.dst)).length :=
                List.toFinset_card_le _
            _ = (toCanonicalIntervals t.pred).length := List.length_map _
            _ ≤ t.pred.size := length_toCanonicalIntervals_le t.pred
            _ ≤ aut.maxPredSize := aut.pred_size_le_maxPredSize htM
      _ = aut.outDegree q * aut.maxPredSize := by simp [SFA.outDegree_eq]
      _ ≤ aut.maxOutDegree * aut.maxPredSize :=
          Nat.mul_le_mul_right _ (aut.outDegree_le_maxOutDegree q)
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    have hat := (SFA.isAtomicNeat_iff aut').mp (aut.toNeatMonotonic_isAtomicNeat M) t ht
    exact le_of_eq hat.size_eq_one

end MonotonicToNeat

/-! ### Section 4.2: Normalized Automata (`main.tex:398-405`) -/

section Normalized

variable {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}

/-- Transform an SFA into an equivalent normalized SFA by merging all transitions between each
ordered state pair `(q, q')` into their disjunction (`main.tex:400`). -/
noncomputable def SFA.toNormalized [DecidableEq Q] (M : SFA A Q) : SFA A Q := by
  classical
  exact
    { start := M.start
      transitions :=
        (M.transitions.image (fun t ↦ (t.src, t.dst))).image (fun p ↦
          let preds := ((M.transitions.filter (fun t ↦ t.src = p.1 ∧ t.dst = p.2)).image
            Transition.pred).toList
          Transition.mk p.1 (A.orList preds) p.2)
      accept := M.accept }

/-- `SFA.toNormalized` produces a normalized SFA (`main.tex:400`). -/
theorem SFA.toNormalized_isNormalized [DecidableEq Q] (M : SFA A Q) :
    M.toNormalized.IsNormalized := by
  classical
  rw [SFA.isNormalized_iff]
  intro t₁ ht₁ t₂ ht₂ hsrc hdst
  simp only [toNormalized, Finset.mem_image] at ht₁ ht₂
  obtain ⟨p₁, _, rfl⟩ := ht₁
  obtain ⟨p₂, _, rfl⟩ := ht₂
  dsimp only at hsrc hdst
  have hp : p₁ = p₂ := Prod.ext hsrc hdst
  subst hp
  rfl

/-- Single-step transition equivalence for `SFA.toNormalized`. -/
theorem SFA.toNormalized_step_iff [DecidableEq Q] (M : SFA A Q) (q q' : Q) (d : D) :
    (∃ ψ, ⟨q, ψ, q'⟩ ∈ M.toNormalized.transitions ∧ d ∈ A.denote ψ) ↔
      (∃ ψ, ⟨q, ψ, q'⟩ ∈ M.transitions ∧ d ∈ A.denote ψ) := by
  classical
  constructor
  · rintro ⟨ψ, ht, hd⟩
    simp only [toNormalized, Finset.mem_image, Transition.ext_iff] at ht
    obtain ⟨⟨s, r⟩, _, h1, hpred, h2⟩ := ht
    dsimp only at h1 h2 hpred
    subst h1; subst h2; subst hpred
    rw [EffectiveBooleanAlgebra.mem_denote_orList] at hd
    obtain ⟨χ, hχ, hdχ⟩ := hd
    simp only [Finset.mem_toList, Finset.mem_image, Finset.mem_filter] at hχ
    obtain ⟨t, ⟨htM, hts, htd⟩, rfl⟩ := hχ
    cases t
    dsimp only at hts htd
    subst hts; subst htd
    exact ⟨_, htM, hdχ⟩
  · rintro ⟨ψ, ht, hd⟩
    let preds :=
      ((M.transitions.filter (fun t ↦ t.src = q ∧ t.dst = q')).image Transition.pred).toList
    refine ⟨A.orList preds, ?_, ?_⟩
    · simp only [toNormalized, Finset.mem_image]
      exact ⟨(q, q'), ⟨⟨q, ψ, q'⟩, ht, rfl⟩, rfl⟩
    · rw [EffectiveBooleanAlgebra.mem_denote_orList]
      refine ⟨ψ, ?_, hd⟩
      simp only [preds, Finset.mem_toList, Finset.mem_image, Finset.mem_filter]
      exact ⟨⟨q, ψ, q'⟩, ⟨ht, rfl, rfl⟩, rfl⟩

/-- `SFA.toNormalized` preserves the accepted language (`main.tex:400`). -/
theorem SFA.toNormalized_language [DecidableEq Q] (M : SFA A Q) :
    M.toNormalized.language = M.language := by
  have hrun : ∀ q q' w, M.toNormalized.RunFrom q w q' ↔ M.RunFrom q w q' := by
    intro q q' w
    constructor
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w ψ ht hd _ ih =>
        obtain ⟨χ, ht', hd'⟩ := (M.toNormalized_step_iff q q₁ d).mp ⟨ψ, ht, hd⟩
        exact .cons ht' hd' ih
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w ψ ht hd _ ih =>
        obtain ⟨χ, ht', hd'⟩ := (M.toNormalized_step_iff q q₁ d).mpr ⟨ψ, ht, hd⟩
        exact .cons ht' hd' ih
  ext w
  simp only [SFA.mem_language_iff]
  change (∃ q ∈ M.accept, M.toNormalized.RunFrom M.start w q) ↔
    (∃ q ∈ M.accept, M.RunFrom M.start w q)
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mp h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mpr h⟩

/-- `SFA.toNormalized` preserves determinism. -/
theorem SFA.toNormalized_isDeterministic [DecidableEq Q] {M : SFA A Q} (hDet : M.IsDeterministic) :
    M.toNormalized.IsDeterministic := by
  rw [SFA.isDeterministic_iff] at hDet ⊢
  intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
  have hnorm := (SFA.isNormalized_iff M.toNormalized).mp M.toNormalized_isNormalized
  obtain ⟨ψ₁, hu₁, hdu₁⟩ :=
    (M.toNormalized_step_iff t₁.src t₁.dst d).mp ⟨t₁.pred, by cases t₁; exact ht₁, hd₁⟩
  obtain ⟨ψ₂, hu₂, hdu₂⟩ :=
    (M.toNormalized_step_iff t₂.src t₂.dst d).mp ⟨t₂.pred, by cases t₂; exact ht₂, hd₂⟩
  have heq := hDet ⟨t₁.src, ψ₁, t₁.dst⟩ hu₁ ⟨t₂.src, ψ₂, t₂.dst⟩ hu₂ hsrc d hdu₁ hdu₂
  have hdst : t₁.dst = t₂.dst := (Transition.ext_iff.mp heq).2.2
  exact hnorm t₁ ht₁ t₂ ht₂ hsrc hdst

/-- `SFA.toNormalized` preserves completeness. -/
theorem SFA.toNormalized_isComplete [DecidableEq Q] {M : SFA A Q} (hComp : M.IsComplete) :
    M.toNormalized.IsComplete := by
  rw [SFA.isComplete_iff] at hComp ⊢
  intro q d
  obtain ⟨t, ht, hsrc, hd⟩ := hComp q d
  obtain ⟨ψ, ht', hd'⟩ := (M.toNormalized_step_iff q t.dst d).mpr ⟨t.pred, by
    cases t; dsimp only at hsrc; subst hsrc; exact ht, hd⟩
  exact ⟨⟨q, ψ, t.dst⟩, ht', rfl, hd'⟩

/-- `SFA.toNormalized` preserves feasibility. -/
theorem SFA.toNormalized_isFeasible [DecidableEq Q] {M : SFA A Q} (hFeas : M.IsFeasible) :
    M.toNormalized.IsFeasible := by
  classical
  rw [SFA.isFeasible_iff] at hFeas ⊢
  intro t ht
  simp only [toNormalized, Finset.mem_image] at ht
  obtain ⟨⟨q, q'⟩, ⟨u, hu, hup⟩, rfl⟩ := ht
  obtain ⟨d, hd⟩ := hFeas u hu
  refine ⟨d, ?_⟩
  rw [EffectiveBooleanAlgebra.mem_denote_orList]
  refine ⟨u.pred, ?_, hd⟩
  simp only [Finset.mem_toList, Finset.mem_image, Finset.mem_filter]
  exact ⟨u, ⟨hu, congrArg Prod.fst hup, congrArg Prod.snd hup⟩, rfl⟩

/-- Size bounds `⟨n, min n m, size_{∨^m}(l)⟩` for `SFA.toNormalized` (`main.tex:400`). -/
theorem SFA.toNormalized_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (hBot : A.bot = .bot) (hOr : ∀ φ ψ, A.or φ ψ = .or φ ψ) (M : SFA A Q) :
    M.toNormalized.stateCount = M.stateCount ∧
    M.toNormalized.maxOutDegree ≤ min M.stateCount M.maxOutDegree ∧
    M.toNormalized.maxPredSize ≤ max 1 (M.maxOutDegree * (M.maxPredSize + 1)) := by
  classical
  refine ⟨by simp [SFA.stateCount_eq], ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    have hnorm := (SFA.isNormalized_iff M.toNormalized).mp M.toNormalized_isNormalized
    have hinj : Set.InjOn (fun t : Transition Q (BoolFormula Atom) ↦ t.dst)
        (M.toNormalized.outTransitions q : Set (Transition Q (BoolFormula Atom))) := by
      intro t₁ ht₁ t₂ ht₂ hdst
      simp only [Finset.mem_coe, SFA.mem_outTransitions] at ht₁ ht₂
      exact hnorm t₁ ht₁.1 t₂ ht₂.1 (ht₁.2.trans ht₂.2.symm) hdst
    refine le_min ?_ ?_
    · calc (M.toNormalized.outTransitions q).card
          = ((M.toNormalized.outTransitions q).image Transition.dst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Q).card := Finset.card_le_card (Finset.subset_univ _)
        _ = M.stateCount := (SFA.stateCount_eq M).symm
    · have hsub : (M.toNormalized.outTransitions q).image Transition.dst ⊆
          (M.outTransitions q).image Transition.dst := by
        intro q' hq'
        simp only [Finset.mem_image, SFA.mem_outTransitions, toNormalized] at hq' ⊢
        obtain ⟨t, ⟨⟨⟨s, r⟩, ⟨u, hu, hup⟩, rfl⟩, hs⟩, hdst⟩ := hq'
        dsimp only at hs hdst
        subst hs; subst hdst
        exact ⟨u, ⟨hu, congrArg Prod.fst hup⟩, congrArg Prod.snd hup⟩
      calc (M.toNormalized.outTransitions q).card
          = ((M.toNormalized.outTransitions q).image Transition.dst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((M.outTransitions q).image Transition.dst).card := Finset.card_le_card hsub
        _ ≤ (M.outTransitions q).card := Finset.card_image_le
        _ = M.outDegree q := (SFA.outDegree_eq M q).symm
        _ ≤ M.maxOutDegree := M.outDegree_le_maxOutDegree q
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    simp only [toNormalized, Finset.mem_image] at ht
    obtain ⟨⟨q, q'⟩, _, rfl⟩ := ht
    dsimp only
    refine le_trans (BoolFormula.size_orList_le A hBot hOr _ (s := M.maxPredSize) ?_) ?_
    · intro φ hφ
      simp only [Finset.mem_toList, Finset.mem_image, Finset.mem_filter] at hφ
      obtain ⟨u, ⟨hu, _, _⟩, rfl⟩ := hφ
      exact M.pred_size_le_maxPredSize hu
    · refine max_le_max_left 1 (Nat.mul_le_mul_right _ ?_)
      rw [Finset.length_toList]
      refine le_trans (@Finset.card_image_le _ _ _ _ (fun a b ↦ Classical.propDecidable (a = b))) ?_
      refine le_trans (Finset.card_le_card (fun u hu ↦ ?_))
        ((SFA.outDegree_eq M q).symm ▸ M.outDegree_le_maxOutDegree q)
      simp only [Finset.mem_filter, SFA.mem_outTransitions] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩

/-- Non-uniqueness of minimal normalized SFAs in general (`main.tex:400`): two 1-state normalized
SFAs over the propositional algebra using distinct equivalent formulas `⊤` and `⊤ ∨ ⊤` accept the
same language yet are not isomorphic. -/
theorem nonunique_minimal_normalized :
    let M₁ : SFA (propositionalAlgebra 1) Unit := ⟨(), {⟨(), .top, ()⟩}, {()}⟩
    let M₂ : SFA (propositionalAlgebra 1) Unit := ⟨(), {⟨(), .or .top .top, ()⟩}, {()}⟩
    M₁.IsNormalized ∧ M₂.IsNormalized ∧ M₁.IsDeterministic ∧ M₂.IsDeterministic ∧
    M₁.IsComplete ∧ M₂.IsComplete ∧ M₁.language = M₂.language ∧ ¬ Nonempty (M₁.Iso M₂) := by
  intro M₁ M₂
  have hnorm1 : M₁.IsNormalized := by
    rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ _ _
    simp only [M₁, Finset.mem_singleton] at ht₁ ht₂
    exact ht₁.trans ht₂.symm
  have hnorm2 : M₂.IsNormalized := by
    rw [SFA.isNormalized_iff]
    intro t₁ ht₁ t₂ ht₂ _ _
    simp only [M₂, Finset.mem_singleton] at ht₁ ht₂
    exact ht₁.trans ht₂.symm
  have hdet1 : M₁.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ _ _ _
    simp only [M₁, Finset.mem_singleton] at ht₁ ht₂
    exact ht₁.trans ht₂.symm
  have hdet2 : M₂.IsDeterministic := by
    rw [SFA.isDeterministic_iff]
    intro t₁ ht₁ t₂ ht₂ _ _ _ _
    simp only [M₂, Finset.mem_singleton] at ht₁ ht₂
    exact ht₁.trans ht₂.symm
  have hcomp1 : M₁.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q d
    exact ⟨⟨(), .top, ()⟩, by simp [M₁], by cases q; rfl, by simp⟩
  have hcomp2 : M₂.IsComplete := by
    rw [SFA.isComplete_iff]
    intro q d
    exact ⟨⟨(), .or .top .top, ()⟩, by simp [M₂], by cases q; rfl, by simp⟩
  have hlang : M₁.language = M₂.language := by
    ext w
    simp only [SFA.mem_language_iff, M₁, M₂, Finset.mem_singleton]
    constructor <;> intro _
    · obtain ⟨q, hq⟩ := SFA.exists_runFrom_of_complete hcomp2 () w
      cases q; exact ⟨(), trivial, hq⟩
    · obtain ⟨q, hq⟩ := SFA.exists_runFrom_of_complete hcomp1 () w
      cases q; exact ⟨(), trivial, hq⟩
  have hniso : ¬ Nonempty (M₁.Iso M₂) := by
    rintro ⟨e⟩
    have htr := (e.map_transitions ⟨(), .top, ()⟩).mp (by simp [M₁])
    simp only [M₂, Finset.mem_singleton, Transition.ext_iff] at htr
    cases htr.2.1
  exact ⟨hnorm1, hnorm2, hdet1, hdet2, hcomp1, hcomp2, hlang, hniso⟩

end Normalized

/-! ### Section 4.3: Feasible Automata (`main.tex:407-413`) -/

section Feasible

variable {D P Q : Type*} {A : EffectiveBooleanAlgebra D P}

/-- Transform an SFA into an equivalent feasible SFA by removing unsatisfiable transitions
(§4.3, `main.tex:407-413`). -/
def SFA.toFeasible (M : SFA A Q) : SFA A Q where
  start := M.start
  transitions := M.transitions.filter (fun t ↦ A.isSat t.pred = true)
  accept := M.accept

/-- Membership in `M.toFeasible.transitions`. -/
@[simp]
theorem SFA.mem_toFeasible_transitions (M : SFA A Q) (t : Transition Q P) :
    t ∈ M.toFeasible.transitions ↔ t ∈ M.transitions ∧ (A.denote t.pred).Nonempty := by
  simp [toFeasible]

@[simp] theorem SFA.toFeasible_accept (M : SFA A Q) :
    M.toFeasible.accept = M.accept := by rfl

/-- `SFA.toFeasible` produces a feasible SFA (`main.tex:408`). -/
theorem SFA.toFeasible_isFeasible (M : SFA A Q) : M.toFeasible.IsFeasible := by
  rw [SFA.isFeasible_iff]
  intro t ht
  exact ((M.mem_toFeasible_transitions t).mp ht).2

/-- `SFA.toFeasible` preserves the accepted language (`main.tex:408`). -/
theorem SFA.toFeasible_language (M : SFA A Q) : M.toFeasible.language = M.language := by
  have hrun : ∀ q q' w, M.toFeasible.RunFrom q w q' ↔ M.RunFrom q w q' := by
    intro q q' w
    constructor
    · intro h
      induction h with
      | nil q => exact .nil q
      | cons ht hd _ ih => exact .cons ((M.mem_toFeasible_transitions _).mp ht).1 hd ih
    · intro h
      induction h with
      | nil q => exact .nil q
      | @cons q q₁ q₂ d w ψ ht hd _ ih =>
        exact .cons ((M.mem_toFeasible_transitions _).mpr ⟨ht, ⟨d, hd⟩⟩) hd ih
  ext w
  simp only [SFA.mem_language_iff, toFeasible]
  constructor
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mp h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, hq, (hrun M.start q w).mpr h⟩

/-- `SFA.toFeasible` preserves determinism, completeness, normalization, neatness, and size bounds
`⟨n, m, l⟩` (`main.tex:409-410`). -/
theorem SFA.toFeasible_preserves (M : SFA A Q) :
    (M.IsDeterministic → M.toFeasible.IsDeterministic) ∧
    (M.IsComplete → M.toFeasible.IsComplete) ∧
    (M.IsNormalized → M.toFeasible.IsNormalized) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hDet
    rw [SFA.isDeterministic_iff] at hDet ⊢
    intro t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    exact hDet t₁ ((M.mem_toFeasible_transitions t₁).mp ht₁).1
      t₂ ((M.mem_toFeasible_transitions t₂).mp ht₂).1 hsrc d hd₁ hd₂
  · intro hComp
    rw [SFA.isComplete_iff] at hComp ⊢
    intro q d
    obtain ⟨t, ht, hsrc, hd⟩ := hComp q d
    exact ⟨t, (M.mem_toFeasible_transitions t).mpr ⟨ht, ⟨d, hd⟩⟩, hsrc, hd⟩
  · intro hNorm
    rw [SFA.isNormalized_iff] at hNorm ⊢
    intro t₁ ht₁ t₂ ht₂ hsrc hdst
    exact hNorm t₁ ((M.mem_toFeasible_transitions t₁).mp ht₁).1
      t₂ ((M.mem_toFeasible_transitions t₂).mp ht₂).1 hsrc hdst

/-- `SFA.toFeasible` preserves neatness. -/
theorem SFA.toFeasible_isNeat {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    {M : SFA A Q} (hNeat : M.IsNeat) : M.toFeasible.IsNeat := by
  rw [SFA.isNeat_iff] at hNeat ⊢
  intro t ht
  exact hNeat t ((M.mem_toFeasible_transitions t).mp ht).1

/-- Size bounds `⟨n, m, l⟩` for `SFA.toFeasible` (`main.tex:409-410`). -/
theorem SFA.toFeasible_size [Fintype Q] [DecidableEq Q]
    {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)} (M : SFA A Q) :
    M.toFeasible.stateCount = M.stateCount ∧
    M.toFeasible.maxOutDegree ≤ M.maxOutDegree ∧
    M.toFeasible.maxPredSize ≤ M.maxPredSize := by
  refine ⟨by simp [SFA.stateCount_eq], ?_, ?_⟩
  · rw [SFA.maxOutDegree_le_iff]
    intro q
    rw [SFA.outDegree_eq]
    calc (M.toFeasible.outTransitions q).card
        ≤ (M.outTransitions q).card := by
          refine Finset.card_le_card (fun t ht ↦ ?_)
          simp only [SFA.mem_outTransitions, M.mem_toFeasible_transitions] at ht ⊢
          exact ⟨ht.1.1, ht.2⟩
      _ = M.outDegree q := (SFA.outDegree_eq M q).symm
      _ ≤ M.maxOutDegree := M.outDegree_le_maxOutDegree q
  · rw [SFA.maxPredSize_le_iff]
    intro t ht
    exact M.pred_size_le_maxPredSize ((M.mem_toFeasible_transitions t).mp ht).1

end Feasible

end Papers.arxiv_2011_05389
