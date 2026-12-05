module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On some representations
   of context-free languages", arXiv:2010.04823, https://arxiv.org/abs/2010.04823. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2010_04823.GraphRep

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Nondeterministic Finite Automata — Generators of Context-Free Languages (Section 3)

This module formalizes Section 3 (Theorem 2, Definitions 2–4, and Theorem 3) of Krasimir Yordzhev,
*On some representations of context-free languages* (`arXiv:2010.04823`).

Main contents:
* `diagramToCNFGrammar`: reconstruction of a Chomsky normal form grammar `Γ` from a finite
  transition diagram `H` (`main.tex:217-222`), with `diagramLanguage_eq_cnfLanguageFrom_of_isValid`
  and `grammarDiagram_diagramToCNFGrammar_eq_of_isMatched` (`G_Γ = H`);
* `theorem2_diagramLanguage_isContextFree` (Theorem 2, , `main.tex:203-215`), proved
  universe-polymorphically for any finite `T` and `N` under `IsValidDiagram` (strictly generalizing
  both `IsMatchedDiagram` and the literal universal reading `IsStrictTheorem2Diagram`);
* `CFGAutomaton` (Definition 2, , `main.tex:227-258`), `CFGAutomaton.GeneratesWord`
  (Definition 3, , `main.tex:260-274`), `CFGAutomaton.language` (Definition 4,
  , `main.tex:276-278`), and `CFGAutomaton.nil_notMem_language` (`main.tex:280`);
* `theorem3_automaton_language_isContextFree` (Theorem 3, `main.tex:282-284`);
* `CFGAutomaton.languageFreeEnd` and `theorem3_freeEnd_isContextFree`: analysis of Definition 3
  without the final-state constraint `A_k = Z`, proving that the resulting language is still
  `ε`-free and context-free, while differing from `L(G_Y, S)` on Example 1
  (`exampleAutomaton_freeEnd_ne_language`);
* Non-degenerate intended-domain witnesses (`exampleAutomaton`, `binaryPlusGrammar`,
  `strictWitness_nonvacuous`).
-/

public section

namespace Papers.arxiv_2010_04823

section Reindexing

/-- Reindex a transition diagram along a bijection `e : N ≃ N'` of nonterminals. -/
private def reindexDiagram {T N N' : Type*} (e : N ≃ N')
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) :
    Cslib.LTS (Option N') (LabelMonoid T N') where
  Tr u w v := H.Tr (u.map e.symm) ((labelCongr e).symm w) (v.map e.symm)

private lemma reindexDiagram_isValid {T N N' : Type*} (e : N ≃ N')
    {H : Cslib.LTS (Option N) (LabelMonoid T N)} (hvalid : IsValidDiagram H) :
    IsValidDiagram (reindexDiagram e H) := by
  rw [isValidDiagram_iff] at hvalid ⊢
  intro u w v htr
  rcases hvalid _ _ _ htr with
    ⟨A, a, hu, hv, hw⟩ | ⟨A, B, C, hu, hv, hw⟩ | ⟨C, hu, hv, hw⟩
  · have hu' : u = some (e A) := by
      cases u with
      | none => cases hu
      | some x =>
        have hx : e.symm x = A := Option.some.inj hu
        exact congrArg some (by rw [← hx, e.apply_symm_apply])
    have hv' : v = none := by
      cases v with
      | none => rfl
      | some _ => cases hv
    have hw' : w = termLabel a := by
      have h1 := congrArg (labelCongr e) hw
      rw [MulEquiv.apply_symm_apply, labelCongr_termLabel] at h1
      exact h1
    exact Or.inl ⟨e A, a, hu', hv', hw'⟩
  · have hu' : u = some (e A) := by
      cases u with
      | none => cases hu
      | some x =>
        have hx : e.symm x = A := Option.some.inj hu
        exact congrArg some (by rw [← hx, e.apply_symm_apply])
    have hv' : v = some (e B) := by
      cases v with
      | none => cases hv
      | some x =>
        have hx : e.symm x = B := Option.some.inj hv
        exact congrArg some (by rw [← hx, e.apply_symm_apply])
    have hw' : w = pushLabel (e C) := by
      have h1 := congrArg (labelCongr e) hw
      rw [MulEquiv.apply_symm_apply, labelCongr_pushLabel] at h1
      exact h1
    exact Or.inr (Or.inl ⟨e A, e B, e C, hu', hv', hw'⟩)
  · have hu' : u = none := by
      cases u with
      | none => rfl
      | some _ => cases hu
    have hv' : v = some (e C) := by
      cases v with
      | none => cases hv
      | some x =>
        have hx : e.symm x = C := Option.some.inj hv
        exact congrArg some (by rw [← hx, e.apply_symm_apply])
    have hw' : w = popLabel (e C) := by
      have h1 := congrArg (labelCongr e) hw
      rw [MulEquiv.apply_symm_apply, labelCongr_popLabel] at h1
      exact h1
    exact Or.inr (Or.inr ⟨e C, hu', hv', hw'⟩)

private lemma reindexDiagram_mtr_iff {T N N' : Type*} (e : N ≃ N')
    (H : Cslib.LTS (Option N) (LabelMonoid T N))
    (u v : Option N') (μs : List (LabelMonoid T N')) :
    (reindexDiagram e H).MTr u μs v ↔
      H.MTr (u.map e.symm) (μs.map (labelCongr e).symm) (v.map e.symm) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | stepL htr _ ih => exact .stepL htr ih
  · intro h
    induction μs generalizing u with
    | nil =>
      have heq := Cslib.LTS.MTr.nil_eq H h
      have huv : u = v := by
        cases u with
        | none =>
          cases v with
          | none => rfl
          | some _ => cases heq
        | some a =>
          cases v with
          | none => cases heq
          | some b => exact congrArg some (e.symm.injective (Option.some.inj heq))
      subst huv
      exact .refl
    | cons m rest ih =>
      rw [List.map_cons, Cslib.LTS.MTr.cons_iff] at h
      obtain ⟨x, htr, hrest⟩ := h
      refine .stepL (s2 := x.map e) ?_ ?_
      · have hx : (x.map e).map e.symm = x := by
          cases x <;> simp
        change H.Tr (u.map e.symm) ((labelCongr e).symm m) ((x.map e).map e.symm)
        rwa [hx]
      · apply ih
        have hx : (x.map e).map e.symm = x := by
          cases x <;> simp
        rwa [hx]

private lemma reindexDiagram_hasWalk_iff {T N N' : Type*} (e : N ≃ N')
    (H : Cslib.LTS (Option N) (LabelMonoid T N))
    (u v : Option N') (m : LabelMonoid T N') :
    HasWalkWithLabel (reindexDiagram e H) u v m ↔
      HasWalkWithLabel H (u.map e.symm) (v.map e.symm) ((labelCongr e).symm m) := by
  rw [hasWalkWithLabel_iff, hasWalkWithLabel_iff]
  constructor
  · rintro ⟨μs, hmtr, rfl⟩
    refine ⟨μs.map (labelCongr e).symm, (reindexDiagram_mtr_iff e H u v μs).mp hmtr, ?_⟩
    exact (map_list_prod (labelCongr e).symm μs).symm
  · rintro ⟨μs, hmtr, hprod⟩
    refine ⟨μs.map (labelCongr e), ?_, ?_⟩
    · rw [reindexDiagram_mtr_iff, List.map_map]
      have hid : ((labelCongr (T := T) e).symm ∘ labelCongr e) = id := by
        funext x
        exact (labelCongr e).symm_apply_apply x
      rw [hid, List.map_id]
      exact hmtr
    · rw [← map_list_prod (labelCongr e) μs, hprod, MulEquiv.apply_symm_apply]

private lemma diagramLanguage_reindex {T N N' : Type*} (e : N ≃ N')
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) :
    diagramLanguage (reindexDiagram e H) (e S) = diagramLanguage H S := by
  ext α
  rw [mem_diagramLanguage_iff, mem_diagramLanguage_iff, reindexDiagram_hasWalk_iff]
  have h1 : (some (e S)).map e.symm = some S := by simp
  have h2 : (none : Option N').map e.symm = none := rfl
  rw [h1, h2, labelCongr_symm_pair_one]

end Reindexing

section Theorem2

/-- The finite list of Chomsky normal form rules extracted from a transition diagram `H` over
finite types `T` and `N` (`main.tex:219-220`):
* `A → a` iff `H` has arc `A --⟨a, ε⟩--> Z`;
* `A → BC` iff `H` has arcs `A --⟨ε, C⟩--> B` and `Z --⟨ε, C'⟩--> C`. -/
noncomputable def diagramRules {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) :
    List (Cslib.ChomskyNormalFormRule T N) := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite N
  let leaves : List (Cslib.ChomskyNormalFormRule T N) :=
    ((Finset.univ.product Finset.univ).filter
      (fun p : N × T ↦ H.Tr (some p.1) (termLabel p.2) none)).toList.map
      (fun p ↦ .leaf p.1 p.2)
  let nodes : List (Cslib.ChomskyNormalFormRule T N) :=
    (((Finset.univ.product Finset.univ).product Finset.univ).filter
      (fun p : (N × N) × N ↦
        H.Tr (some p.1.1) (pushLabel p.2) (some p.1.2) ∧
        H.Tr none (popLabel p.2) (some p.2))).toList.map
      (fun p ↦ .node p.1.1 p.1.2 p.2)
  exact leaves ++ nodes

/-- Membership characterization for leaf rules `A → a` in `diagramRules H` (`main.tex:219`). -/
theorem mem_diagramRules_leaf_iff {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (A : N) (a : T) :
    Cslib.ChomskyNormalFormRule.leaf A a ∈ diagramRules H ↔
      H.Tr (some A) (termLabel a) none := by
  classical
  simp [diagramRules]

/-- Membership characterization for node rules `A → BC` in `diagramRules H` (`main.tex:220`). -/
theorem mem_diagramRules_node_iff {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (A B C : N) :
    Cslib.ChomskyNormalFormRule.node A B C ∈ diagramRules H ↔
      H.Tr (some A) (pushLabel C) (some B) ∧ H.Tr none (popLabel C) (some C) := by
  classical
  simp [diagramRules]

/-- The `ε`-free Chomsky normal form grammar `Γ = ⟨N, Σ, P⟩` constructed from a finite
transition diagram `H` with start vertex `S : N` in the proof of Theorem 2 (`main.tex:217-222`). -/
noncomputable abbrev diagramToCNFGrammar {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) :
    Cslib.ChomskyNormalFormGrammar T where
  NT := N
  initial := S
  rules := diagramRules H
  nilRule := false
  initial_notMem_output := fun h ↦ Bool.noConfusion h

/-- For any finite valid transition diagram `H` and any `S A : N`, the language `L(H, A)` equals
`L(Γ, A)` for `Γ = diagramToCNFGrammar H S` (`main.tex:222`). -/
theorem diagramLanguage_eq_cnfLanguageFrom_of_isValid {T : Type*} {N : Type}
    [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hvalid : IsValidDiagram H) (S A : N) :
    diagramLanguage H A = cnfLanguageFrom (diagramToCNFGrammar H S) A := by
  ext α
  rw [mem_diagramLanguage_iff]
  constructor
  · rintro ⟨-, hwalk⟩
    exact (mem_cnfLanguageFrom_of_walk_of_isValid (diagramToCNFGrammar H S) H hvalid
      (fun X a htr ↦ (mem_diagramRules_leaf_iff H X a).mpr htr)
      (fun X B C htr₁ htr₂ ↦ (mem_diagramRules_node_iff H X B C).mpr ⟨htr₁, htr₂⟩)
      hwalk).2
  · intro hmem
    have hα : α ≠ [] := by
      intro hnil
      subst hnil
      exact (isEpsilonFree_iff_nilRule_false (diagramToCNFGrammar H S)).mpr rfl A hmem
    refine ⟨hα, hasWalkWithLabel_of_mem_cnfLanguageFrom (diagramToCNFGrammar H S) H ?_ ?_ ?_
      hα hmem⟩
    · intro X a hr
      exact (mem_diagramRules_leaf_iff H X a).mp hr
    · intro X B C hr
      exact ((mem_diagramRules_node_iff H X B C).mp hr).1
    · intro X B C hr
      exact ((mem_diagramRules_node_iff H X B C).mp hr).2

/-- For any matched transition diagram `H`, the grammar `Γ = diagramToCNFGrammar H S` satisfies
`G_Γ = H` identically (`main.tex:222`). -/
theorem grammarDiagram_diagramToCNFGrammar_eq_of_isMatched {T : Type*} {N : Type}
    [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hmatched : IsMatchedDiagram H) (S : N) :
    grammarDiagram (diagramToCNFGrammar H S) = H := by
  rw [isMatchedDiagram_iff, isValidDiagram_iff] at hmatched
  ext u w v
  rw [grammarDiagram_tr_iff]
  constructor
  · rintro (⟨A, a, rfl, rfl, rfl, hr⟩ | ⟨A, B, C, rfl, rfl, rfl, hr⟩ |
      ⟨A, B, C, rfl, rfl, rfl, hr⟩)
    · exact (mem_diagramRules_leaf_iff H A a).mp hr
    · exact ((mem_diagramRules_node_iff H A B C).mp hr).1
    · exact ((mem_diagramRules_node_iff H A B C).mp hr).2
  · intro htr
    rcases hmatched.1 u w v htr with
      ⟨A, a, rfl, rfl, rfl⟩ | ⟨A, B, C, rfl, rfl, rfl⟩ | ⟨C, rfl, rfl, rfl⟩
    · exact Or.inl ⟨A, a, rfl, rfl, rfl, (mem_diagramRules_leaf_iff H A a).mpr htr⟩
    · have hpop : H.Tr none (popLabel C) (some C) := (hmatched.2 C).mp ⟨A, B, htr⟩
      exact Or.inr (Or.inl ⟨A, B, C, rfl, rfl, rfl,
        (mem_diagramRules_node_iff H A B C).mpr ⟨htr, hpop⟩⟩)
    · obtain ⟨A, B, hpush⟩ := (hmatched.2 C).mpr htr
      exact Or.inr (Or.inr ⟨A, B, C, rfl, rfl, rfl,
        (mem_diagramRules_node_iff H A B C).mpr ⟨hpush, htr⟩⟩)

/-- **Theorem 2** (, `main.tex:203-215`): for finite `T` and `N`, any transition
diagram `H` satisfying `IsValidDiagram H` and any starting vertex `S : N`, the generated language
`L(H, S)` is context-free. This strictly generalizes both `IsMatchedDiagram` and the literal
universal condition `IsStrictTheorem2Diagram`. -/
theorem theorem2_diagramLanguage_isContextFree {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hvalid : IsValidDiagram H) (S : N) :
    (diagramLanguage H S).IsContextFree := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
  let H' := reindexDiagram e H
  have hvalid' : IsValidDiagram H' := reindexDiagram_isValid e hvalid
  refine ⟨(diagramToCNFGrammar H' (e S)).toCFG, ?_⟩
  rw [← cnfLanguageFrom_initial,
    ← diagramLanguage_eq_cnfLanguageFrom_of_isValid H' hvalid' (e S) (e S)]
  exact diagramLanguage_reindex e H S

/-- Specialization of **Theorem 2** to matched transition diagrams (`IsMatchedDiagram H`). -/
theorem theorem2_diagramLanguage_isContextFree_of_matched {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hmatched : IsMatchedDiagram H) (S : N) :
    (diagramLanguage H S).IsContextFree :=
  theorem2_diagramLanguage_isContextFree H hmatched.isValid S

/-- Specialization of **Theorem 2** to the literal universal reading of condition (b)
(`IsStrictTheorem2Diagram H`). -/
theorem theorem2_diagramLanguage_isContextFree_of_strict {T N : Type*} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hstrict : IsStrictTheorem2Diagram H) (S : N) :
    (diagramLanguage H S).IsContextFree := by
  have : Nonempty N := ⟨S⟩
  exact theorem2_diagramLanguage_isContextFree_of_matched H hstrict.isMatched S

end Theorem2

section AutomataDefinitions

/-- Definition 2 (, `main.tex:227-258`): a non-deterministic finite automaton
generator of context-free languages `Y = ⟨Σ, N, Z, V, S, W, δ, λ⟩`, where `V = Option N`
(`some A` for `A ∈ N`, `none` for final state `Z ∉ N`) and `W = LabelMonoid T N`.

We require Conditions 1 and 3 (`mem_delta_final_iff` and `label_valid`), which strictly generalize
both the existential pairing condition (`CFGAutomaton.IsMatched`) and the literal universal reading
of Condition 2 (`CFGAutomaton.IsStrictDef2`). -/
@[ext]
structure CFGAutomaton (T N : Type*) where
  /-- The start state `S ∈ N`. -/
  start : N
  /-- The transition function `δ : V → P(V)`. -/
  delta : Option N → Set (Option N)
  /-- The output / labeling function `λ : V × V → P(W)` (defined for `v ∈ δ(u)`). -/
  label : Option N → Option N → Set (LabelMonoid T N)
  /-- Condition 1 (, `main.tex:252`): `Z ∈ δ(u)` iff `u = some A` (`A ∈ N`) and
  there exists `a ∈ Σ` with `⟨a, ε⟩ ∈ λ(A, Z)`. -/
  mem_delta_final_iff : ∀ u : Option N,
    none ∈ delta u ↔ ∃ (A : N) (a : T), u = some A ∧ termLabel a ∈ label (some A) none
  /-- Condition 3 (, `main.tex:256`): every defined transition label has one of
  the three permitted forms `⟨a, ε⟩` (`A → Z`), `⟨ε, C⟩` (`A → B`), or `⟨ε, C'⟩` (`Z → C`). -/
  label_valid : ∀ u v w, v ∈ delta u → w ∈ label u v →
    (∃ (A : N) (a : T), u = some A ∧ v = none ∧ w = termLabel a) ∨
    (∃ (A B C : N), u = some A ∧ v = some B ∧ w = pushLabel C) ∨
    (∃ (C : N), u = none ∧ v = some C ∧ w = popLabel C)

/-- Existential pairing condition on a `CFGAutomaton`: push label `⟨ε, C⟩` appears on some
nonterminal transition iff `C ∈ δ(Z)` with `⟨ε, C'⟩ ∈ λ(Z, C)`. -/
def CFGAutomaton.IsMatched {T N : Type*} (Y : CFGAutomaton T N) : Prop :=
  ∀ C : N,
    (∃ A B : N, some B ∈ Y.delta (some A) ∧ pushLabel C ∈ Y.label (some A) (some B)) ↔
      (some C ∈ Y.delta none ∧ popLabel C ∈ Y.label none (some C))

/-- Literal universal reading of Definition 2 Condition 2 (, `main.tex:254`):
for all `A, B, C ∈ N` with `B ∈ δ(A)`, `⟨ε, C⟩ ∈ λ(A, B)` iff `C ∈ δ(Z)` and `⟨ε, C'⟩ ∈ λ(Z, C)`. -/
def CFGAutomaton.IsStrictDef2 {T N : Type*} (Y : CFGAutomaton T N) : Prop :=
  ∀ A B C : N, some B ∈ Y.delta (some A) →
    (pushLabel C ∈ Y.label (some A) (some B) ↔
      some C ∈ Y.delta none ∧ popLabel C ∈ Y.label none (some C))

/-- The transition diagram `G_Y = ⟨V, E, l⟩` associated with an automaton `Y` in the proof of
Theorem 3 (`main.tex:286`): `u --w--> v` iff `v ∈ δ(u)` and `w ∈ λ(u, v)`. -/
def CFGAutomaton.toDiagram {T N : Type*} (Y : CFGAutomaton T N) :
    Cslib.LTS (Option N) (LabelMonoid T N) where
  Tr u w v := v ∈ Y.delta u ∧ w ∈ Y.label u v

/-- The transition diagram `Y.toDiagram` always satisfies `IsValidDiagram`. -/
theorem CFGAutomaton.toDiagram_isValid {T N : Type*} (Y : CFGAutomaton T N) :
    IsValidDiagram Y.toDiagram := by
  rw [isValidDiagram_iff]
  intro u w v htr
  exact Y.label_valid u v w htr.1 htr.2

/-- If `Y.IsMatched`, then `Y.toDiagram` satisfies `IsMatchedDiagram`. -/
theorem CFGAutomaton.toDiagram_isMatched {T N : Type*} {Y : CFGAutomaton T N}
    (hm : Y.IsMatched) : IsMatchedDiagram Y.toDiagram := by
  rw [isMatchedDiagram_iff]
  exact ⟨Y.toDiagram_isValid, hm⟩

/-- Construct a `CFGAutomaton` directly from a Chomsky normal form grammar `G`. -/
def CFGAutomaton.ofCNFGrammar {T : Type*} (G : Cslib.ChomskyNormalFormGrammar T) :
    CFGAutomaton T G.NT where
  start := G.initial
  delta u := { v | ∃ w, (grammarDiagram G).Tr u w v }
  label u v := { w | (grammarDiagram G).Tr u w v }
  mem_delta_final_iff u := by
    have hval := (isValidDiagram_iff _).mp (grammarDiagram_isValid G)
    constructor
    · rintro ⟨w, htr⟩
      rcases hval u w none htr with
        ⟨A, a, rfl, -, rfl⟩ | ⟨_, _, _, _, hnone, _⟩ | ⟨_, _, hnone, _⟩
      · exact ⟨A, a, rfl, htr⟩
      · cases hnone
      · cases hnone
    · rintro ⟨A, a, rfl, htr⟩
      exact ⟨termLabel a, htr⟩
  label_valid u v w _ hw := (isValidDiagram_iff _).mp (grammarDiagram_isValid G) u w v hw

/-- The transition diagram of `CFGAutomaton.ofCNFGrammar G` coincides with `grammarDiagram G`. -/
theorem CFGAutomaton.toDiagram_ofCNFGrammar {T : Type*}
    (G : Cslib.ChomskyNormalFormGrammar T) :
    (CFGAutomaton.ofCNFGrammar G).toDiagram = grammarDiagram G := by
  ext u w v
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨⟨w, h⟩, h⟩

/-- `CFGAutomaton.ofCNFGrammar G` always satisfies `CFGAutomaton.IsMatched`. -/
theorem CFGAutomaton.ofCNFGrammar_isMatched {T : Type*}
    (G : Cslib.ChomskyNormalFormGrammar T) :
    (CFGAutomaton.ofCNFGrammar G).IsMatched := by
  intro C
  have h := ((isMatchedDiagram_iff _).mp (grammarDiagram_isMatched G)).2 C
  simpa [← CFGAutomaton.toDiagram_ofCNFGrammar G, CFGAutomaton.toDiagram] using h

/-- Definition 3 (, `main.tex:260-274`): a nonempty word `α ∈ Σ⁺` is generated by
the automaton `Y` if there exist `k ≥ 1`, a state sequence `A_0, …, A_k` with `A_0 = S`,
`A_k = Z`, and `A_i ∈ δ(A_{i-1})`, and labels `w_i ∈ λ(A_{i-1}, A_i)` whose product is
`w_1 ∘ ⋯ ∘ w_k = ⟨α, ε⟩`. -/
def CFGAutomaton.GeneratesWord {T N : Type*} (Y : CFGAutomaton T N) (α : List T) : Prop :=
  α ≠ [] ∧
    ∃ (k : ℕ) (_ : 0 < k) (A : Fin (k + 1) → Option N) (w : Fin k → LabelMonoid T N),
      A 0 = some Y.start ∧
      A ⟨k, Nat.lt_succ_self k⟩ = none ∧
      (∀ i : Fin k, A i.succ ∈ Y.delta (A i.castSucc)) ∧
      (∀ i : Fin k, w i ∈ Y.label (A i.castSucc) (A i.succ)) ∧
      (List.ofFn w).prod = (FreeMonoid.ofList α, 1)

/-- Definition 4 (, `main.tex:276-278`): the language `L(Y)` generated by the
automaton `Y`. -/
def CFGAutomaton.language {T N : Type*} (Y : CFGAutomaton T N) : Language T :=
  { α : List T | Y.GeneratesWord α }

/-- Membership characterization for `CFGAutomaton.language`. -/
theorem CFGAutomaton.mem_language_iff {T N : Type*} (Y : CFGAutomaton T N) (α : List T) :
    α ∈ Y.language ↔ Y.GeneratesWord α :=
  Iff.rfl

/-- Remark (`main.tex:280`): `ε ∉ L(Y)`, i.e. `L(Y)` is `ε`-free for every automaton `Y`. -/
theorem CFGAutomaton.nil_notMem_language {T N : Type*} (Y : CFGAutomaton T N) :
    [] ∉ Y.language :=
  fun h ↦ h.1 rfl

private lemma mtr_iff_exists_run {V M : Type*} (H : Cslib.LTS V M)
    (u v : V) (μs : List M) :
    H.MTr u μs v ↔
      ∃ A : Fin (μs.length + 1) → V,
        A 0 = u ∧
        A ⟨μs.length, Nat.lt_succ_self _⟩ = v ∧
        ∀ i : Fin μs.length, H.Tr (A i.castSucc) (μs.get i) (A i.succ) := by
  induction μs generalizing u with
  | nil =>
    constructor
    · intro h
      have huv := Cslib.LTS.MTr.nil_eq H h
      subst huv
      exact ⟨fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨A, h0, hlast, -⟩
      have huv : u = v := h0.symm.trans hlast
      subst huv
      exact .refl
  | cons m rest ih =>
    constructor
    · intro h
      rw [Cslib.LTS.MTr.cons_iff] at h
      obtain ⟨s, htr, hrest⟩ := h
      obtain ⟨A', hA0, hAlast, hAstep⟩ := (ih s).mp hrest
      refine ⟨Fin.cons u A', rfl, hAlast, fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa [hA0] using htr
      · intro j
        simpa using hAstep j
    · rintro ⟨A, h0, hlast, hstep⟩
      rw [Cslib.LTS.MTr.cons_iff]
      refine ⟨A ⟨1, by simp⟩, ?_, (ih (A ⟨1, by simp⟩)).mpr ?_⟩
      · have hs := hstep 0
        simpa [h0] using hs
      · refine ⟨fun j ↦ A j.succ, rfl, hlast, fun j ↦ ?_⟩
        simpa using hstep j.succ

/-- Equivalence of `CFGAutomaton.language` and `diagramLanguage Y.toDiagram Y.start`
(`main.tex:286`). -/
theorem CFGAutomaton.language_eq_diagramLanguage {T N : Type*} (Y : CFGAutomaton T N) :
    Y.language = diagramLanguage Y.toDiagram Y.start := by
  ext α
  rw [CFGAutomaton.mem_language_iff, mem_diagramLanguage_iff, hasWalkWithLabel_iff]
  constructor
  · rintro ⟨hα, k, -, A, w, h0, hlast, hδ, hlab, hprod⟩
    refine ⟨hα, List.ofFn w, ?_, hprod⟩
    rw [mtr_iff_exists_run]
    refine ⟨fun i ↦ A ⟨i.val, by simpa using i.isLt⟩, h0, ?_, fun i ↦ ?_⟩
    · simp [hlast]
    · have hi : i.val < k := by simpa using i.isLt
      have h1 := hδ ⟨i.val, hi⟩
      have h2 := hlab ⟨i.val, hi⟩
      simpa [CFGAutomaton.toDiagram] using And.intro h1 h2
  · rintro ⟨hα, μs, hmtr, hprod⟩
    have hpos : 0 < μs.length := by
      cases μs with
      | nil => exact absurd (Cslib.LTS.MTr.nil_eq Y.toDiagram hmtr) (Option.some_ne_none Y.start)
      | cons _ _ => exact Nat.succ_pos _
    obtain ⟨A, h0, hlast, hstep⟩ := (mtr_iff_exists_run Y.toDiagram (some Y.start) none μs).mp hmtr
    refine ⟨hα, μs.length, hpos, A, fun i ↦ μs.get i, h0, hlast,
      fun i ↦ (hstep i).1, fun i ↦ (hstep i).2, ?_⟩
    simpa [List.ofFn_get] using hprod

/-- **Theorem 3** (`main.tex:282-284`): for finite `T` and `N`, the language `L(Y)` generated by
any non-deterministic finite automaton generator `Y : CFGAutomaton T N` is context-free. -/
theorem theorem3_automaton_language_isContextFree {T N : Type*} [Finite T] [Finite N]
    (Y : CFGAutomaton T N) :
    Y.language.IsContextFree := by
  rw [CFGAutomaton.language_eq_diagramLanguage]
  exact theorem2_diagramLanguage_isContextFree Y.toDiagram Y.toDiagram_isValid Y.start

end AutomataDefinitions

section FreeEndVariant

/-- Free-end variant of Definition 3 (`main.tex:260-274`) without the final-state constraint
`A_k = Z`, retaining `w_1 ∘ ⋯ ∘ w_k = ⟨α, ε⟩` and `α ∈ Σ⁺`. -/
def CFGAutomaton.GeneratesWordFreeEnd {T N : Type*} (Y : CFGAutomaton T N) (α : List T) : Prop :=
  α ≠ [] ∧
    ∃ (k : ℕ) (_ : 0 < k) (A : Fin (k + 1) → Option N) (w : Fin k → LabelMonoid T N),
      A 0 = some Y.start ∧
      (∀ i : Fin k, A i.succ ∈ Y.delta (A i.castSucc)) ∧
      (∀ i : Fin k, w i ∈ Y.label (A i.castSucc) (A i.succ)) ∧
      (List.ofFn w).prod = (FreeMonoid.ofList α, 1)

/-- The language generated by `Y` when the final state `A_k` is left unconstrained. -/
def CFGAutomaton.languageFreeEnd {T N : Type*} (Y : CFGAutomaton T N) : Language T :=
  { α : List T | Y.GeneratesWordFreeEnd α }

/-- `Y.languageFreeEnd` is also `ε`-free. -/
theorem CFGAutomaton.nil_notMem_languageFreeEnd {T N : Type*} (Y : CFGAutomaton T N) :
    [] ∉ Y.languageFreeEnd :=
  fun h ↦ h.1 rfl

/-- Every word in `Y.language` also belongs to `Y.languageFreeEnd`. -/
theorem CFGAutomaton.language_le_languageFreeEnd {T N : Type*} (Y : CFGAutomaton T N) :
    Y.language ≤ Y.languageFreeEnd := by
  rintro α ⟨hα, k, hk, A, w, h0, -, hδ, hlab, hprod⟩
  exact ⟨hα, k, hk, A, w, h0, hδ, hlab, hprod⟩

/-- Free-end diagram language: nonempty words labeling walks from `some S` to any vertex `v` with
`DyckMonoid` product `1`. -/
private def diagramLanguageFreeEnd {T N : Type*}
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) : Language T :=
  { α : List T | α ≠ [] ∧ ∃ v : Option N, HasWalkWithLabel H (some S) v (FreeMonoid.ofList α, 1) }

private lemma languageFreeEnd_eq_diagramLanguageFreeEnd {T N : Type*} (Y : CFGAutomaton T N) :
    Y.languageFreeEnd = diagramLanguageFreeEnd Y.toDiagram Y.start := by
  ext α
  change Y.GeneratesWordFreeEnd α ↔
    α ≠ [] ∧ ∃ v : Option N, HasWalkWithLabel Y.toDiagram (some Y.start) v (FreeMonoid.ofList α, 1)
  constructor
  · rintro ⟨hα, k, -, A, w, h0, hδ, hlab, hprod⟩
    refine ⟨hα, A ⟨k, Nat.lt_succ_self k⟩, ?_⟩
    rw [hasWalkWithLabel_iff]
    refine ⟨List.ofFn w, ?_, hprod⟩
    rw [mtr_iff_exists_run]
    refine ⟨fun i ↦ A ⟨i.val, by simpa using i.isLt⟩, h0, by simp, fun i ↦ ?_⟩
    have hi : i.val < k := by simpa using i.isLt
    simpa [CFGAutomaton.toDiagram] using And.intro (hδ ⟨i.val, hi⟩) (hlab ⟨i.val, hi⟩)
  · rintro ⟨hα, v, hwalk⟩
    rw [hasWalkWithLabel_iff] at hwalk
    rcases hwalk with ⟨μs, hmtr, hprod⟩
    have hpos : 0 < μs.length := by
      cases μs with
      | nil =>
        have hf := congrArg Prod.fst hprod
        have htl : α = [] := by
          simpa using (congrArg FreeMonoid.toList hf).symm
        exact absurd htl hα
      | cons _ _ => exact Nat.succ_pos _
    obtain ⟨A, h0, -, hstep⟩ := (mtr_iff_exists_run Y.toDiagram (some Y.start) v μs).mp hmtr
    refine ⟨hα, μs.length, hpos, A, fun i ↦ μs.get i, h0,
      fun i ↦ (hstep i).1, fun i ↦ (hstep i).2, ?_⟩
    simpa [List.ofFn_get] using hprod

private lemma diagramLanguageFreeEnd_reindex {T N N' : Type*} (e : N ≃ N')
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) :
    diagramLanguageFreeEnd (reindexDiagram e H) (e S) = diagramLanguageFreeEnd H S := by
  ext α
  constructor
  · rintro ⟨hα, v, hw⟩
    rw [reindexDiagram_hasWalk_iff] at hw
    have h1 : (some (e S)).map e.symm = some S := by simp
    rw [h1, labelCongr_symm_pair_one] at hw
    exact ⟨hα, v.map e.symm, hw⟩
  · rintro ⟨hα, v, hw⟩
    refine ⟨hα, v.map e, ?_⟩
    rw [reindexDiagram_hasWalk_iff]
    have h1 : (some (e S)).map e.symm = some S := by simp
    have h2 : (v.map e).map e.symm = v := by cases v <;> simp
    rw [h1, h2, labelCongr_symm_pair_one]
    exact hw

/-- Lift a `Symbol T N` into `Symbol T (N ⊕ N)` via `Sum.inl`. -/
private def liftInlSym {T N : Type*} : Symbol T N → Symbol T (N ⊕ N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (.inl A)

private lemma liftInlSym_injective {T N : Type*} :
    Function.Injective (liftInlSym (T := T) (N := N)) := by
  intro x y h
  cases x with
  | terminal a =>
    cases y with
    | terminal b => exact congrArg Symbol.terminal (Symbol.terminal.inj h)
    | nonterminal _ => cases h
  | nonterminal A =>
    cases y with
    | terminal _ => cases h
    | nonterminal B => exact congrArg Symbol.nonterminal (Sum.inl.inj (Symbol.nonterminal.inj h))

/-- Finite rule set for `freeEndCFG`. -/
private noncomputable def freeEndRules {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) : Finset (ContextFreeRule T (N ⊕ N)) := by
  classical
  have := Fintype.ofFinite N
  let rs := diagramRules H
  let rInl : Finset (ContextFreeRule T (N ⊕ N)) :=
    (rs.map fun r ↦ ⟨.inl r.input, r.output.map liftInlSym⟩).toFinset
  let rUnit : Finset (ContextFreeRule T (N ⊕ N)) :=
    Finset.univ.image fun A : N ↦ ⟨.inr A, [.nonterminal (.inl A)]⟩
  let rStop : Finset (ContextFreeRule T (N ⊕ N)) :=
    (rs.filterMap fun r ↦ match r with
      | .leaf _ _ => none
      | .node A B _ => some ⟨.inr A, [.nonterminal (.inl B)]⟩).toFinset
  let rCont : Finset (ContextFreeRule T (N ⊕ N)) :=
    (rs.filterMap fun r ↦ match r with
      | .leaf _ _ => none
      | .node A B C => some ⟨.inr A, [.nonterminal (.inl B), .nonterminal (.inr C)]⟩).toFinset
  exact rInl ∪ rUnit ∪ rStop ∪ rCont

/-- Context-free grammar generating `diagramLanguageFreeEnd H S` for `N : Type`. -/
private noncomputable abbrev freeEndCFG {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) : ContextFreeGrammar T where
  NT := N ⊕ N
  initial := .inr S
  rules := freeEndRules H

private lemma mem_freeEndRules_iff {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (r : ContextFreeRule T (N ⊕ N)) :
    r ∈ freeEndRules H ↔
      (∃ r' ∈ diagramRules H, r = ⟨.inl r'.input, r'.output.map liftInlSym⟩) ∨
      (∃ A : N, r = ⟨.inr A, [.nonterminal (.inl A)]⟩) ∨
      (∃ A B C : N, .node A B C ∈ diagramRules H ∧ r = ⟨.inr A, [.nonterminal (.inl B)]⟩) ∨
      (∃ A B C : N, .node A B C ∈ diagramRules H ∧
        r = ⟨.inr A, [.nonterminal (.inl B), .nonterminal (.inr C)]⟩) := by
  classical
  simp only [freeEndRules, Finset.mem_union, List.mem_toFinset, List.mem_map,
    Finset.mem_image, Finset.mem_univ, true_and, List.mem_filterMap]
  constructor
  · rintro (((⟨r', hr', rfl⟩ | ⟨A, rfl⟩) | ⟨r', hr', heq⟩) | ⟨r', hr', heq⟩)
    · exact Or.inl ⟨r', hr', rfl⟩
    · exact Or.inr (Or.inl ⟨A, rfl⟩)
    · cases r' with
      | leaf _ _ => cases heq
      | node A B C =>
        cases Option.some.inj heq
        exact Or.inr (Or.inr (Or.inl ⟨A, B, C, hr', rfl⟩))
    · cases r' with
      | leaf _ _ => cases heq
      | node A B C =>
        cases Option.some.inj heq
        exact Or.inr (Or.inr (Or.inr ⟨A, B, C, hr', rfl⟩))
  · rintro (⟨r', hr', rfl⟩ | ⟨A, rfl⟩ | ⟨A, B, C, hr', rfl⟩ | ⟨A, B, C, hr', rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨r', hr', rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨A, rfl⟩))
    · exact Or.inl (Or.inr ⟨.node A B C, hr', rfl⟩)
    · exact Or.inr ⟨.node A B C, hr', rfl⟩

private lemma mem_freeEndRules_inl {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N))
    {r : ContextFreeRule T (N ⊕ N)} (hr : r ∈ freeEndRules H)
    {A : N} (hA : r.input = .inl A) :
    ∃ r' ∈ diagramRules H, r'.input = A ∧ r.output = r'.output.map liftInlSym := by
  rcases (mem_freeEndRules_iff H r).mp hr with
    ⟨r', hr', rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨r', hr', Sum.inl.inj hA, rfl⟩
  · cases hA
  · cases hA
  · cases hA

private lemma mem_freeEndRules_inr {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N))
    {r : ContextFreeRule T (N ⊕ N)} (hr : r ∈ freeEndRules H)
    {A : N} (hA : r.input = .inr A) :
    r.output = [.nonterminal (.inl A)] ∨
    (∃ B C : N, .node A B C ∈ diagramRules H ∧ r.output = [.nonterminal (.inl B)]) ∨
    (∃ B C : N, .node A B C ∈ diagramRules H ∧
      r.output = [.nonterminal (.inl B), .nonterminal (.inr C)]) := by
  rcases (mem_freeEndRules_iff H r).mp hr with
    ⟨_, _, rfl⟩ | ⟨X, rfl⟩ | ⟨X, B, C, hr', rfl⟩ | ⟨X, B, C, hr', rfl⟩
  · cases hA
  · cases Sum.inr.inj hA; exact Or.inl rfl
  · cases Sum.inr.inj hA; exact Or.inr (Or.inl ⟨B, C, hr', rfl⟩)
  · cases Sum.inr.inj hA; exact Or.inr (Or.inr ⟨B, C, hr', rfl⟩)

private lemma freeEndCFG_produces_inl_iff {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N)
    {u : List (Symbol T N)} {v : List (Symbol T (N ⊕ N))} :
    (freeEndCFG H S).Produces (u.map liftInlSym) v ↔
      ∃ v' : List (Symbol T N),
        (diagramToCNFGrammar H S).toCFG.Produces u v' ∧ v = v'.map liftInlSym := by
  constructor
  · rintro ⟨r, hr, hrw⟩
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    have hmem_in : Symbol.nonterminal r.input ∈ u.map liftInlSym := by
      rw [hpq]
      simp
    rcases List.mem_map.mp hmem_in with ⟨s, _, hs⟩
    have ⟨A, hA⟩ : ∃ A : N, r.input = .inl A := by
      cases s with
      | terminal _ => simp [liftInlSym] at hs
      | nonterminal X =>
        simp only [liftInlSym, Symbol.nonterminal.injEq] at hs
        exact ⟨X, hs.symm⟩
    obtain ⟨r', hr', hA', hout⟩ := mem_freeEndRules_inl H hr hA
    let p' := u.take p.length
    let q' := u.drop (p.length + 1)
    have hp_eq : p'.map liftInlSym = p := by
      have h1 := congrArg (List.take p.length) hpq
      rw [← List.map_take] at h1
      simpa [p'] using h1
    have hq_eq : q'.map liftInlSym = q := by
      have h1 := congrArg (List.drop (p.length + 1)) hpq
      rw [← List.map_drop] at h1
      have hlen1 : (p ++ [Symbol.nonterminal r.input]).length = p.length + 1 := by simp
      rw [← hlen1, List.drop_left] at h1
      simpa [q', hlen1] using h1
    have hsplit_u : u = p' ++ [Symbol.nonterminal A] ++ q' := by
      have hmap_eq : (p' ++ [Symbol.nonterminal A] ++ q').map liftInlSym = u.map liftInlSym := by
        rw [hpq]
        simp [List.map_append, hp_eq, hq_eq, liftInlSym, hA]
      exact List.map_injective_iff.mpr liftInlSym_injective hmap_eq.symm
    refine ⟨p' ++ r'.output ++ q', ⟨r'.toContextFreeRule, ?_, ?_⟩, ?_⟩
    · rw [Cslib.ChomskyNormalFormGrammar.mem_toCFG_rules]
      exact Or.inl ⟨r', hr', rfl⟩
    · rw [hsplit_u, ← hA']
      exact ContextFreeRule.rewrites_of_exists_parts r'.toContextFreeRule p' q'
    · simp [List.map_append, hp_eq, hq_eq, hout]
  · rintro ⟨v', ⟨r, hr, hrw⟩, rfl⟩
    rw [Cslib.ChomskyNormalFormGrammar.mem_toCFG_rules] at hr
    rcases hr with ⟨r', hr', rfl⟩ | ⟨hfalse, _⟩
    · obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ⟨⟨.inl r'.input, r'.output.map liftInlSym⟩, ?_, ?_⟩
      · exact (mem_freeEndRules_iff H _).mpr (Or.inl ⟨r', hr', rfl⟩)
      · simpa [List.map_append, liftInlSym] using
          ContextFreeRule.rewrites_of_exists_parts
            ⟨.inl r'.input, r'.output.map liftInlSym⟩
            (p.map liftInlSym) (q.map liftInlSym)
    · cases hfalse

private lemma freeEndCFG_derives_inl_iff {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (S : N) (A : N) (w : List T) :
    (freeEndCFG H S).Derives [.nonterminal (.inl A)] (w.map .terminal) ↔
      w ∈ cnfLanguageFrom (diagramToCNFGrammar H S) A := by
  have hmap_t : w.map (Symbol.terminal (N := N ⊕ N)) = (w.map .terminal).map liftInlSym := by
    rw [List.map_map]
    rfl
  rw [hmap_t, mem_cnfLanguageFrom_iff]
  constructor
  · intro h
    suffices ∀ (u : List (Symbol T N)) (v : List (Symbol T (N ⊕ N))),
        (freeEndCFG H S).Derives (u.map liftInlSym) v →
        ∃ v' : List (Symbol T N),
          (diagramToCNFGrammar H S).toCFG.Derives u v' ∧ v = v'.map liftInlSym by
      obtain ⟨v', hder, hv'⟩ := this [.nonterminal A] _ h
      have heq : v' = w.map .terminal := List.map_injective_iff.mpr liftInlSym_injective hv'.symm
      rwa [← heq]
    intro u v hder
    induction hder with
    | refl => exact ⟨u, .refl _, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨v₁, hv₁, rfl⟩ := ih
      obtain ⟨v₂, hv₂, rfl⟩ := (freeEndCFG_produces_inl_iff H S).mp hstep
      exact ⟨v₂, hv₁.trans_produces hv₂, rfl⟩
  · intro h
    suffices ∀ (u v : List (Symbol T N)),
        (diagramToCNFGrammar H S).toCFG.Derives u v →
        (freeEndCFG H S).Derives (u.map liftInlSym) (v.map liftInlSym) from
      this [.nonterminal A] (w.map .terminal) h
    intro u v hder
    induction hder with
    | refl => exact .refl _
    | tail _ hstep ih =>
      exact ih.trans_produces ((freeEndCFG_produces_inl_iff H S).mpr ⟨_, hstep, rfl⟩)

private lemma freeEndCFG_derives_inr_of_walk {T : Type*} {N : Type} [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hvalid : IsValidDiagram H) (S : N) :
    ∀ (n : ℕ) (A : N) (v : Option N) (w : List T) (μs : List (LabelMonoid T N)),
      μs.length ≤ n → w ≠ [] → H.MTr (some A) μs v →
      μs.prod = (FreeMonoid.ofList w, 1) →
      (freeEndCFG H S).Derives [.nonterminal (.inr A)] (w.map .terminal) := by
  have hval := (isValidDiagram_iff H).mp hvalid
  intro n
  induction n with
  | zero =>
    intro A v w μs hlen hw _ hprod
    have hnil : μs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    have hf := congrArg Prod.fst hprod
    have htl : w = [] := by
      simpa using (congrArg FreeMonoid.toList hf).symm
    exact absurd htl hw
  | succ n ih =>
    intro A v w μs hlen hw hmtr hprod
    cases v with
    | none =>
      have hw_mem : w ∈ cnfLanguageFrom (diagramToCNFGrammar H S) A :=
        (mem_cnfLanguageFrom_of_walk_of_isValid (diagramToCNFGrammar H S) H hvalid
          (fun X a htr ↦ (mem_diagramRules_leaf_iff H X a).mpr htr)
          (fun X B C htr₁ htr₂ ↦ (mem_diagramRules_node_iff H X B C).mpr ⟨htr₁, htr₂⟩)
          ((hasWalkWithLabel_iff _ _ _ _).mpr ⟨μs, hmtr, hprod⟩)).2
      have hrule : (⟨.inr A, [.nonterminal (.inl A)]⟩ : ContextFreeRule T (N ⊕ N)) ∈
          (freeEndCFG H S).rules :=
        (mem_freeEndRules_iff H _).mpr (Or.inr (Or.inl ⟨A, rfl⟩))
      exact (ContextFreeGrammar.Produces.single
        ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩).trans
        ((freeEndCFG_derives_inl_iff H S A w).mpr hw_mem)
    | some D =>
      cases μs with
      | nil =>
        have hf := congrArg Prod.fst hprod
        have htl : w = [] := by
          simpa using (congrArg FreeMonoid.toList hf).symm
        exact absurd htl hw
      | cons m rest =>
        rw [Cslib.LTS.MTr.cons_iff] at hmtr
        obtain ⟨x, htr, hrest⟩ := hmtr
        rcases hval (some A) m x htr with
          ⟨A', a, -, rfl, rfl⟩ | ⟨A', B, C, hA, rfl, rfl⟩ | ⟨_, hnone, _, _⟩
        · exfalso
          cases rest with
          | nil => exact Option.some_ne_none D (Cslib.LTS.MTr.nil_eq H hrest).symm
          | cons m' rest' =>
            rw [Cslib.LTS.MTr.cons_iff] at hrest
            obtain ⟨x', htr', _⟩ := hrest
            rcases hval none m' x' htr' with
              ⟨_, _, hnone, _, _⟩ | ⟨_, _, _, hnone, _, _⟩ | ⟨C, -, -, rfl⟩
            · cases hnone
            · cases hnone
            · have hs := congrArg Prod.snd hprod
              simp only [List.prod_cons, Prod.snd_mul, termLabel_snd, popLabel_snd, one_mul] at hs
              exact dyckPop_mul_ne_one C rest'.prod.2 hs
        · cases Option.some.inj hA
          have hpl : ∀ l : List (LabelMonoid T N), l.prod.2 = (l.map Prod.snd).prod := by
            intro l
            induction l with
            | nil => rfl
            | cons a l' ihl => simp [List.prod_cons, ihl]
          have hsnd : dyckPush C * (rest.map Prod.snd).prod = 1 := by
            have hs := congrArg Prod.snd hprod
            rw [List.prod_cons, Prod.snd_mul, pushLabel_snd, hpl] at hs
            exact hs
          have hel : ∀ y ∈ rest, IsElementaryDyck y.2 := by
            intro y hy
            have htr_mem : ∀ {u₁ u₂} {l}, H.MTr u₁ l u₂ → ∀ z ∈ l, ∃ p q, H.Tr p z q := by
              intro u₁ u₂ l hl
              induction hl with
              | refl => intro _ hz; cases hz
              | stepL ht _ iht =>
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ⟨_, _, ht⟩
                · exact iht z hz'
            obtain ⟨p, q, hpq⟩ := htr_mem hrest y hy
            rcases hval p y q hpq with
              ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, E, rfl, rfl, rfl⟩ | ⟨E, rfl, rfl, rfl⟩
            · rw [termLabel_snd]; exact isElementaryDyck_one
            · rw [pushLabel_snd]; exact isElementaryDyck_dyckPush E
            · rw [popLabel_snd]; exact isElementaryDyck_dyckPop E
          obtain ⟨μs₁, μs₂, e, hsplit, he2, h1, h2⟩ := dyck_first_return_split C rest hel hsnd
          subst hsplit
          have hrest' : H.MTr (some B) (μs₁ ++ (e :: μs₂)) (some D) := by
            simpa [List.append_assoc] using hrest
          obtain ⟨p, hmtr₁, htail⟩ := Cslib.LTS.MTr.split hrest'
          rw [Cslib.LTS.MTr.cons_iff] at htail
          obtain ⟨q, htre, hmtr₂⟩ := htail
          have he_pop : p = none ∧ q = some C ∧ e = popLabel C := by
            rcases hval p e q htre with
              ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, E, rfl, rfl, rfl⟩ | ⟨E, rfl, rfl, rfl⟩
            · rw [termLabel_snd] at he2; exact absurd he2.symm (dyckPop_ne_one C)
            · rw [pushLabel_snd] at he2; exact absurd he2 (dyckPush_ne_dyckPop E C)
            · rw [popLabel_snd] at he2
              cases dyckPop_injective he2
              exact ⟨rfl, rfl, rfl⟩
          rcases he_pop with ⟨rfl, rfl, rfl⟩
          have hnode : Cslib.ChomskyNormalFormRule.node A B C ∈ diagramRules H :=
            (mem_diagramRules_node_iff H A B C).mpr ⟨htr, htre⟩
          let α₁ : List T := FreeMonoid.toList μs₁.prod.1
          let α₂ : List T := FreeMonoid.toList μs₂.prod.1
          have hprod₁ : μs₁.prod = (FreeMonoid.ofList α₁, 1) := by
            ext
            · rfl
            · rw [hpl]; exact h1
          have hprod₂ : μs₂.prod = (FreeMonoid.ofList α₂, 1) := by
            ext
            · rfl
            · rw [hpl]; exact h2
          have hα₁_mem : α₁ ∈ cnfLanguageFrom (diagramToCNFGrammar H S) B :=
            (mem_cnfLanguageFrom_of_walk_of_isValid (diagramToCNFGrammar H S) H hvalid
              (fun X a htx ↦ (mem_diagramRules_leaf_iff H X a).mpr htx)
              (fun X Y Z htx₁ htx₂ ↦ (mem_diagramRules_node_iff H X Y Z).mpr ⟨htx₁, htx₂⟩)
              ((hasWalkWithLabel_iff _ _ _ _).mpr ⟨μs₁, hmtr₁, hprod₁⟩)).2
          have hw_eq : w = α₁ ++ α₂ := by
            have hf := congrArg Prod.fst hprod
            simp only [List.prod_cons, List.prod_append, Prod.fst_mul,
              pushLabel_fst, popLabel_fst, one_mul] at hf
            have htl := congrArg FreeMonoid.toList hf
            simpa [α₁, α₂, FreeMonoid.toList_mul] using htl.symm
          subst hw_eq
          by_cases hα₂ : α₂ = []
          · rw [hα₂, List.append_nil]
            have hrule : (⟨.inr A, [.nonterminal (.inl B)]⟩ : ContextFreeRule T (N ⊕ N)) ∈
                (freeEndCFG H S).rules :=
              (mem_freeEndRules_iff H _).mpr (Or.inr (Or.inr (Or.inl ⟨A, B, C, hnode, rfl⟩)))
            exact (ContextFreeGrammar.Produces.single
              ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩).trans
              ((freeEndCFG_derives_inl_iff H S B α₁).mpr hα₁_mem)
          · have hlen2 : μs₂.length ≤ n := by
              simp only [List.length_cons, List.length_append] at hlen
              omega
            have hder₂ := ih C (some D) α₂ μs₂ hlen2 hα₂ hmtr₂ hprod₂
            have hder₁ := (freeEndCFG_derives_inl_iff H S B α₁).mpr hα₁_mem
            have hrule : (⟨.inr A, [.nonterminal (.inl B), .nonterminal (.inr C)]⟩ :
                ContextFreeRule T (N ⊕ N)) ∈ (freeEndCFG H S).rules :=
              (mem_freeEndRules_iff H _).mpr (Or.inr (Or.inr (Or.inr ⟨A, B, C, hnode, rfl⟩)))
            refine (ContextFreeGrammar.Produces.single
              ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩).trans ?_
            rw [List.map_append]
            exact hder₁.append hder₂
        · cases hnone

private lemma mem_diagramLanguageFreeEnd_of_freeEndCFG {T : Type*} {N : Type}
    [Finite T] [Finite N]
    (H : Cslib.LTS (Option N) (LabelMonoid T N)) (hvalid : IsValidDiagram H) (S : N) :
    ∀ (n : ℕ) (A : N) (w : List T), w.length ≤ n →
      (freeEndCFG H S).Derives [.nonterminal (.inr A)] (w.map .terminal) →
      w ∈ diagramLanguageFreeEnd H A := by
  intro n
  induction n with
  | zero =>
    intro A w hlen hder
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [ContextFreeGrammar.derives_nonterminal_iff] at hder
    rcases hder with hbad | ⟨r, hr, hA, hrest⟩
    · simp at hbad
    · rcases mem_freeEndRules_inr H hr hA with h3 | ⟨B, C, -, h4⟩ | ⟨B, C, -, h5⟩
      · rw [h3] at hrest
        have hmem := (freeEndCFG_derives_inl_iff H S A []).mp hrest
        exact absurd hmem ((isEpsilonFree_iff_nilRule_false (diagramToCNFGrammar H S)).mpr rfl A)
      · rw [h4] at hrest
        have hmem := (freeEndCFG_derives_inl_iff H S B []).mp hrest
        exact absurd hmem ((isEpsilonFree_iff_nilRule_false (diagramToCNFGrammar H S)).mpr rfl B)
      · rw [h5] at hrest
        obtain ⟨x, y, hx, -, hxy⟩ :=
          (show (freeEndCFG H S).Derives ([.nonterminal (.inl B)] ++ [.nonterminal (.inr C)]) _
            from hrest).append_split
        have hxnil : x = [] := by
          simp only [List.map_nil, List.nil_eq, List.append_eq_nil_iff] at hxy
          exact hxy.1
        subst hxnil
        have hmem := (freeEndCFG_derives_inl_iff H S B []).mp hx
        exact absurd hmem ((isEpsilonFree_iff_nilRule_false (diagramToCNFGrammar H S)).mpr rfl B)
  | succ n ih =>
    intro A w hlen hder
    rw [ContextFreeGrammar.derives_nonterminal_iff] at hder
    rcases hder with hbad | ⟨r, hr, hA, hrest⟩
    · exfalso
      obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp hbad
      cases ha
    · rcases mem_freeEndRules_inr H hr hA with h3 | ⟨B, C, hnode, h4⟩ | ⟨B, C, hnode, h5⟩
      · rw [h3] at hrest
        have hmem := (freeEndCFG_derives_inl_iff H S A w).mp hrest
        have hdl : w ∈ diagramLanguage H A := by
          rw [diagramLanguage_eq_cnfLanguageFrom_of_isValid H hvalid S A]
          exact hmem
        rw [mem_diagramLanguage_iff] at hdl
        exact ⟨hdl.1, none, hdl.2⟩
      · rw [h4] at hrest
        have hmem := (freeEndCFG_derives_inl_iff H S B w).mp hrest
        have hdl : w ∈ diagramLanguage H B := by
          rw [diagramLanguage_eq_cnfLanguageFrom_of_isValid H hvalid S B]
          exact hmem
        rw [mem_diagramLanguage_iff] at hdl
        obtain ⟨hpush, hpop⟩ := (mem_diagramRules_node_iff H A B C).mp hnode
        refine ⟨hdl.1, some C, ?_⟩
        have hw1 := (HasWalkWithLabel.single hpush).comp hdl.2
        have hw2 := hw1.comp (HasWalkWithLabel.single hpop)
        have hprod : pushLabel (T := T) C * (FreeMonoid.ofList w, 1) * popLabel C =
            (FreeMonoid.ofList w, 1) := by
          apply Prod.ext
          · simp [pushLabel_fst, popLabel_fst]
          · simp [pushLabel_snd, popLabel_snd]
        rwa [hprod] at hw2
      · rw [h5] at hrest
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show (freeEndCFG H S).Derives ([.nonterminal (.inl B)] ++ [.nonterminal (.inr C)]) _
            from hrest).append_split
        obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
        have hu_mem := (freeEndCFG_derives_inl_iff H S B u).mp hx
        have hu_dl : u ∈ diagramLanguage H B := by
          rw [diagramLanguage_eq_cnfLanguageFrom_of_isValid H hvalid S B]
          exact hu_mem
        rw [mem_diagramLanguage_iff] at hu_dl
        have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_dl.1
        have hv_len : v.length ≤ n := by
          rw [List.length_append] at hlen
          omega
        obtain ⟨-, dest, hv_walk⟩ := ih C v hv_len hy
        obtain ⟨hpush, hpop⟩ := (mem_diagramRules_node_iff H A B C).mp hnode
        refine ⟨List.append_ne_nil_of_left_ne_nil hu_dl.1 v, dest, ?_⟩
        have hwalk := (((HasWalkWithLabel.single hpush).comp hu_dl.2).comp
          (HasWalkWithLabel.single hpop)).comp hv_walk
        have hprod :
            pushLabel (T := T) C * (FreeMonoid.ofList u, 1) *
              popLabel C * (FreeMonoid.ofList v, 1) =
            (FreeMonoid.ofList (u ++ v), 1) := by
          apply Prod.ext
          · simp [pushLabel_fst, popLabel_fst]
          · simp [pushLabel_snd, popLabel_snd]
        rwa [hprod] at hwalk

/-- Even if the final-state requirement `A_k = Z` is omitted from Definition 3 (`main.tex:262`),
the resulting free-end language `Y.languageFreeEnd` is still context-free for finite `T` and `N`. -/
theorem theorem3_freeEnd_isContextFree {T N : Type*} [Finite T] [Finite N]
    (Y : CFGAutomaton T N) :
    Y.languageFreeEnd.IsContextFree := by
  rw [languageFreeEnd_eq_diagramLanguageFreeEnd]
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin N
  let H' := reindexDiagram e Y.toDiagram
  have hvalid' : IsValidDiagram H' := reindexDiagram_isValid e Y.toDiagram_isValid
  rw [← diagramLanguageFreeEnd_reindex e Y.toDiagram Y.start]
  refine ⟨freeEndCFG H' (e Y.start), ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change (freeEndCFG H' (e Y.start)).Derives [.nonterminal (.inr (e Y.start))] (w.map .terminal) ↔ _
  constructor
  · intro hder
    exact mem_diagramLanguageFreeEnd_of_freeEndCFG H' hvalid' (e Y.start) w.length (e Y.start) w
      le_rfl hder
  · rintro ⟨hw_ne, dest, hwalk⟩
    rw [hasWalkWithLabel_iff] at hwalk
    rcases hwalk with ⟨μs, hmtr, hprod⟩
    exact freeEndCFG_derives_inr_of_walk H' hvalid' (e Y.start) μs.length (e Y.start) dest w μs
      le_rfl hw_ne hmtr hprod

end FreeEndVariant

section Witnesses

/-- The automaton `CFGAutomaton.ofCNFGrammar exampleGrammar` corresponding to Example 1
(`main.tex:188-197`), serving as a concrete non-degenerate intended-domain witness whose
generated language is the non-regular context-free language `{0^n 1^n | n ≥ 1}`. -/
def exampleAutomaton : CFGAutomaton (Fin 2) ExampleNT :=
  CFGAutomaton.ofCNFGrammar exampleGrammar

/-- `exampleAutomaton` generates `{0^n 1^n | n ≥ 1}`. -/
theorem exampleAutomaton_language :
    exampleAutomaton.language = zeroOneLanguage := by
  rw [CFGAutomaton.language_eq_diagramLanguage]
  change diagramLanguage (CFGAutomaton.ofCNFGrammar exampleGrammar).toDiagram .S = zeroOneLanguage
  rw [CFGAutomaton.toDiagram_ofCNFGrammar]
  exact exampleGrammar_diagramLanguage

/-- Separation witness for Definition 3 (`main.tex:262`, `main.tex:286`): on `exampleAutomaton`,
omitting the final-state constraint `A_k = Z` admits `[0]` via the 3-step run
`S --⟨ε, C⟩--> A --⟨0, ε⟩--> Z --⟨ε, C'⟩--> C`, whereas `[0] ∉ L(G_Y, S) = {0^n 1^n | n ≥ 1}`. -/
theorem exampleAutomaton_freeEnd_ne_language :
    ([0] : List (Fin 2)) ∈ exampleAutomaton.languageFreeEnd ∧
      ([0] : List (Fin 2)) ∉ exampleAutomaton.language := by
  constructor
  · rw [languageFreeEnd_eq_diagramLanguageFreeEnd]
    refine ⟨List.cons_ne_nil 0 [], some .C, ?_⟩
    have h1 : exampleAutomaton.toDiagram.Tr (some .S) (pushLabel .C) (some .A) := by
      change (CFGAutomaton.ofCNFGrammar exampleGrammar).toDiagram.Tr _ _ _
      rw [CFGAutomaton.toDiagram_ofCNFGrammar, grammarDiagram_tr_push_iff]
      exact exampleGrammar_rule_S_AC
    have h2 : exampleAutomaton.toDiagram.Tr (some .A) (termLabel 0) none := by
      change (CFGAutomaton.ofCNFGrammar exampleGrammar).toDiagram.Tr _ _ _
      rw [CFGAutomaton.toDiagram_ofCNFGrammar, grammarDiagram_tr_term_iff]
      exact exampleGrammar_rule_A_0
    have h3 : exampleAutomaton.toDiagram.Tr none (popLabel .C) (some .C) := by
      change (CFGAutomaton.ofCNFGrammar exampleGrammar).toDiagram.Tr _ _ _
      rw [CFGAutomaton.toDiagram_ofCNFGrammar, grammarDiagram_tr_pop_iff]
      exact ⟨.S, .A, exampleGrammar_rule_S_AC⟩
    have hw := ((HasWalkWithLabel.single h1).comp (HasWalkWithLabel.single h2)).comp
      (HasWalkWithLabel.single h3)
    have hprod :
        pushLabel (T := Fin 2) ExampleNT.C * termLabel 0 * popLabel ExampleNT.C =
          (FreeMonoid.ofList [0], 1) := by
      apply Prod.ext
      · simp only [Prod.fst_mul, pushLabel_fst, termLabel_fst, popLabel_fst, one_mul, mul_one]
        rfl
      · simp [pushLabel_snd, termLabel_snd, popLabel_snd]
    rwa [hprod] at hw
  · rw [exampleAutomaton_language, mem_zeroOneLanguage_iff]
    rintro ⟨n, -, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_singleton, List.length_append, List.length_replicate] at hlen
    omega

/-- Non-degenerate witness for `IsStrictTheorem2Diagram` and `CFGAutomaton.IsStrictDef2`:
a two-nonterminal grammar over `{0, 1}` with nonterminals `Fin 2`, all binary productions
`A → BC` (`A, B, C : Fin 2`), and terminal rules `0 → 0`, `1 → 1`. -/
abbrev binaryPlusGrammar : Cslib.ChomskyNormalFormGrammar (Fin 2) where
  NT := Fin 2
  initial := 0
  rules := [
    .node 0 0 0, .node 0 0 1, .node 0 1 0, .node 0 1 1,
    .node 1 0 0, .node 1 0 1, .node 1 1 0, .node 1 1 1,
    .leaf 0 0, .leaf 1 1
  ]
  nilRule := false
  initial_notMem_output := fun h ↦ Bool.noConfusion h

/-- `grammarDiagram binaryPlusGrammar` satisfies the literal universal condition
`IsStrictTheorem2Diagram`, its automaton satisfies `CFGAutomaton.IsStrictDef2`, and it generates
nonempty words of arbitrary length (witnessed by `[0, 1]`). -/
theorem strictWitness_nonvacuous :
    IsStrictTheorem2Diagram (grammarDiagram binaryPlusGrammar) ∧
      (CFGAutomaton.ofCNFGrammar binaryPlusGrammar).IsStrictDef2 ∧
      ([0, 1] : List (Fin 2)) ∈ (CFGAutomaton.ofCNFGrammar binaryPlusGrammar).language := by
  have hnode_all : ∀ A B C : Fin 2,
      Cslib.ChomskyNormalFormRule.node A B C ∈ binaryPlusGrammar.rules := by
    rintro ⟨_ | _ | _, hA⟩ ⟨_ | _ | _, hB⟩ ⟨_ | _ | _, hC⟩ <;>
      first | omega | simp [binaryPlusGrammar]
  refine ⟨?_, ?_, ?_⟩
  · rw [isStrictTheorem2Diagram_iff]
    refine ⟨grammarDiagram_isValid binaryPlusGrammar, fun A B C ↦ ?_⟩
    rw [grammarDiagram_tr_push_iff, grammarDiagram_tr_pop_iff]
    exact ⟨fun _ ↦ ⟨A, B, hnode_all A B C⟩, fun _ ↦ hnode_all A B C⟩
  · intro A B C _
    change (grammarDiagram binaryPlusGrammar).Tr (some A) (pushLabel C) (some B) ↔
      (∃ w, (grammarDiagram binaryPlusGrammar).Tr none w (some C)) ∧
        (grammarDiagram binaryPlusGrammar).Tr none (popLabel C) (some C)
    rw [grammarDiagram_tr_push_iff, grammarDiagram_tr_pop_iff]
    constructor
    · intro h
      have hpop : (grammarDiagram binaryPlusGrammar).Tr none (popLabel C) (some C) :=
        (grammarDiagram_tr_pop_iff _ C).mpr ⟨A, B, h⟩
      exact ⟨⟨popLabel C, hpop⟩, ⟨A, B, h⟩⟩
    · intro _
      exact hnode_all A B C
  · rw [CFGAutomaton.language_eq_diagramLanguage, CFGAutomaton.toDiagram_ofCNFGrammar]
    change ([0, 1] : List (Fin 2)) ∈ diagramLanguage (grammarDiagram binaryPlusGrammar)
      binaryPlusGrammar.initial
    rw [← theorem1_language_eq_diagramLanguage binaryPlusGrammar rfl, ← cnfLanguageFrom_initial,
      mem_cnfLanguageFrom_iff,
      Cslib.ChomskyNormalFormGrammar.derives_iff_of_ne_nil (by simp)]
    refine Or.inr ⟨0, 1, [0], [1], hnode_all 0 0 1, by simp, by simp, rfl, ?_, ?_⟩
    · rw [Cslib.ChomskyNormalFormGrammar.derives_iff_of_ne_nil (by simp)]
      exact Or.inl ⟨0, rfl, by simp [binaryPlusGrammar]⟩
    · rw [Cslib.ChomskyNormalFormGrammar.derives_iff_of_ne_nil (by simp)]
      exact Or.inl ⟨1, rfl, by simp [binaryPlusGrammar]⟩

end Witnesses

end Papers.arxiv_2010_04823

end
