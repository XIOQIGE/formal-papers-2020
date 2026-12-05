module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Document Conflict, Compatibility, and Tree Consensus

Formalizes Section 3.2 and Section 3.2.1 of *Tree Automata for Extracting Consensus from Partial
Replicas of a Structured Document* (`arXiv:2009.00867`, `paper.md`):

- **Admits consensus (`AdmitsConsensus`, $t_1 \curlywedge t_2$) & Conflict (`TreeConflict`,
  `AddrConflict`, $t_1 \curlyvee t_2$, Formula 3)** (`paper.md:214-237`): structural and
  Dewey-address conflict relations and their equivalence `treeConflict_iff_addrConflict`.
- **Compatibility (`TreeCompat`, $t_1 \cong t_2$) & literal Definition 6 (`LiteralMutualUpdate`)**
  (`paper.md:208, 266-268`): showing that `LiteralMutualUpdate` is irreflexive while conflict-free
  compatibility `TreeCompat` captures "possibly updates each for other".
- **Binary tree consensus (`binaryTreeConsensus`, $t_1 \otimes t_2$, Formula 4)**
  (`paper.md:243-255`): commutativity, idempotence, bud identity, Formula (4) address
  characterization, join property on conflict-free trees, and counterexample
  `binaryTreeConsensus_not_associative`.
- **$k$-ary tree consensus (`kAryTreeConsensus`, $\bigotimes_{i=1}^k t_i$)**: symmetric,
  well-typed $k$-way consensus agreeing with `binaryTreeConsensus` at `k = 2`.
-/

public section

namespace Papers.arxiv_2009_00867

universe u

private theorem isWellTypedExtTree_cases {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : IsWellTypedExtTree x t) :
    t = budTree x ∨
      ∃ (p : Production S) (cs : List (LTree (ExtProd S))),
        t = .node (.prod p) cs ∧ p.lhs = x ∧ List.Forall₂ IsWellTypedExtTree p.rhs cs := by
  cases ht with
  | bud => exact Or.inl rfl
  | @prod p cs hcs => exact Or.inr ⟨p, cs, rfl, rfl, hcs⟩

private theorem isExtAST_cases {S : Type u} {G : AbstractCFG S} {x : S} {t : LTree (ExtProd S)}
    (ht : IsExtAST G x t) :
    t = budTree x ∨
      ∃ (p : Production S) (cs : List (LTree (ExtProd S))),
        t = .node (.prod p) cs ∧ p.lhs = x ∧ p ∈ G.productions ∧
          List.Forall₂ (IsExtAST G) p.rhs cs := by
  cases ht with
  | bud => exact Or.inl rfl
  | @prod p cs hp hcs => exact Or.inr ⟨p, cs, rfl, rfl, hp, hcs⟩

/-! ### Admits Consensus and Conflict (Formula 3) -/

/-- Two extended ASTs admit a consensus (`t₁ ⋏ t₂`, `paper.md:214-215`) iff their roots have the
same sort. -/
public def AdmitsConsensus {S : Type u} (t₁ t₂ : LTree (ExtProd S)) : Prop :=
  t₁.root.typeNode = t₂.root.typeNode

/-- Structural conflict relation `t₁ ⋎ t₂` on extended ASTs (`paper.md:215`): two trees of the same
root sort conflict iff at some matching path neither is a bud and their productions differ. -/
public inductive TreeConflict {S : Type u} : LTree (ExtProd S) → LTree (ExtProd S) → Prop
  | root {p₁ p₂ : Production S} {cs₁ cs₂ : List (LTree (ExtProd S))}
      (htype : p₁.lhs = p₂.lhs) (hne : p₁ ≠ p₂) :
      TreeConflict (.node (.prod p₁) cs₁) (.node (.prod p₂) cs₂)
  | child {p : Production S} {cs₁ cs₂ : List (LTree (ExtProd S))}
      {i : ℕ} (hi₁ : i < cs₁.length) (hi₂ : i < cs₂.length)
      (hc : TreeConflict cs₁[i] cs₂[i]) :
      TreeConflict (.node (.prod p) cs₁) (.node (.prod p) cs₂)

/-- Dewey-address conflict relation (`paper.md:215, 229-236`, Formula 3 with intersection domain):
`t₁` and `t₂` admit a consensus and share an address `w ∈ Dom(t₁) ∩ Dom(t₂)` carrying two distinct
non-bud productions of the same sort. -/
public def AddrConflict {S : Type u} (t₁ t₂ : LTree (ExtProd S)) : Prop :=
  AdmitsConsensus t₁ t₂ ∧
    ∃ (w : List ℕ) (p₁ p₂ : Production S),
      t₁.labelAt w = some (.prod p₁) ∧ t₂.labelAt w = some (.prod p₂) ∧
      p₁.lhs = p₂.lhs ∧ p₁ ≠ p₂

/-- Structural conflict is symmetric. -/
public theorem TreeConflict.symm {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreeConflict t₁ t₂) : TreeConflict t₂ t₁ := by
  induction h with
  | root htype hne => exact .root htype.symm hne.symm
  | child hi₁ hi₂ _ ih => exact .child hi₂ hi₁ ih

/-- Structural conflict is irreflexive. -/
public theorem TreeConflict.irrefl {S : Type u} (t : LTree (ExtProd S)) :
    ¬ TreeConflict t t := by
  induction t using LTree.recOn' with
  | hnode e cs ih =>
    intro h
    cases h with
    | root _ hne => exact hne rfl
    | child hi₁ _ hc => exact ih cs[_] (List.getElem_mem hi₁) hc

/-- A bud never conflicts with any tree on the left. -/
public theorem not_treeConflict_budTree_left {S : Type u} (x : S) (t : LTree (ExtProd S)) :
    ¬ TreeConflict (budTree x) t := by
  intro h; cases h

/-- A bud never conflicts with any tree on the right. -/
public theorem not_treeConflict_budTree_right {S : Type u} (t : LTree (ExtProd S)) (x : S) :
    ¬ TreeConflict t (budTree x) := by
  intro h; cases h

/-- Conflicting trees have the same root sort. -/
public theorem TreeConflict.admitsConsensus {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreeConflict t₁ t₂) : AdmitsConsensus t₁ t₂ := by
  cases h with
  | root htype _ => exact htype
  | child _ _ _ => rfl

/-- Structural conflict implies Dewey-address conflict (Formula 3). -/
public theorem TreeConflict.to_addrConflict {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreeConflict t₁ t₂) : AddrConflict t₁ t₂ := by
  refine ⟨h.admitsConsensus, ?_⟩
  induction h with
  | @root p₁ p₂ _ _ htype hne =>
    exact ⟨[], p₁, p₂, rfl, rfl, htype, hne⟩
  | @child p cs₁ cs₂ i hi₁ hi₂ _ ih =>
    rcases ih with ⟨w, q₁, q₂, hw₁, hw₂, hlhs, hne⟩
    refine ⟨(i + 1) :: w, q₁, q₂, ?_, ?_, hlhs, hne⟩
    · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₁]
      exact hw₁
    · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₂]
      exact hw₂

/-- On well-typed extended trees of the same sort, structural conflict `TreeConflict` is
equivalent to the Dewey-address Formula (3) characterization `AddrConflict` (`paper.md:215-236`). -/
public theorem treeConflict_iff_addrConflict {S : Type u} {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    TreeConflict t₁ t₂ ↔ AddrConflict t₁ t₂ := by
  constructor
  · exact TreeConflict.to_addrConflict
  · rintro ⟨hadm, w, q₁, q₂, hw₁, hw₂, hlhs, hne⟩
    clear hadm hlhs
    induction w generalizing x t₁ t₂ with
    | nil =>
      rcases isWellTypedExtTree_cases ht₁ with rfl | ⟨p₁, cs₁, rfl, hp₁, _⟩
      · simp at hw₁
      · rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, _⟩
        · simp at hw₂
        · simp only [LTree.labelAt_nil, LTree.root_node, Option.some.injEq,
            ExtProd.prod.injEq] at hw₁ hw₂
          subst hw₁; subst hw₂
          exact .root (hp₁.trans hp₂.symm) hne
    | cons k u ih =>
      rcases isWellTypedExtTree_cases ht₁ with rfl | ⟨p₁, cs₁, rfl, hp₁, hcs₁⟩
      · simp at hw₁
      · rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
        · simp at hw₂
        · by_cases hp : p₁ = p₂
          · subst hp
            cases k with
            | zero => simp at hw₁
            | succ i =>
              rw [LTree.labelAt_succ] at hw₁ hw₂
              cases hc₁ : cs₁[i]? with
              | none => simp [hc₁] at hw₁
              | some c₁ =>
                cases hc₂ : cs₂[i]? with
                | none => simp [hc₂] at hw₂
                | some c₂ =>
                  simp only [hc₁, Option.bind_some] at hw₁
                  simp only [hc₂, Option.bind_some] at hw₂
                  have hi₁ : i < cs₁.length := by
                    by_contra hge
                    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc₁
                  have hi₂ : i < cs₂.length := by
                    by_contra hge
                    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc₂
                  have hlen₁ := hcs₁.length_eq
                  have hlen₂ := hcs₂.length_eq
                  have heq₁ : cs₁[i] = c₁ :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hi₁, hc₁])
                  have heq₂ : cs₂[i] = c₂ :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hi₂, hc₂])
                  have hwt₁ : IsWellTypedExtTree (p₁.rhs[i]'(by omega)) c₁ := by
                    have h := (List.forall₂_iff_get.mp hcs₁).2 i (by omega) hi₁
                    simpa [heq₁] using h
                  have hwt₂ : IsWellTypedExtTree (p₁.rhs[i]'(by omega)) c₂ := by
                    have h := (List.forall₂_iff_get.mp hcs₂).2 i (by omega) hi₂
                    simpa [heq₂] using h
                  have hconf := ih hwt₁ hwt₂ hw₁ hw₂
                  exact .child hi₁ hi₂ (by rw [heq₁, heq₂]; exact hconf)
          · exact .root (hp₁.trans hp₂.symm) hp

/-! ### Compatibility (`t₁ ≅ t₂`) and Literal Definition 6 -/

/-- Compatibility (`t₁ ≅ t₂`, "possibly updates each for other", `paper.md:208, 266`): `t₁` and
`t₂` have the same root sort and are not in conflict. -/
public def TreeCompat {S : Type u} (t₁ t₂ : LTree (ExtProd S)) : Prop :=
  AdmitsConsensus t₁ t₂ ∧ ¬ TreeConflict t₁ t₂

/-- Literal prose wording of Definition 6 (`paper.md:268`), requiring both a bud of `t₁` expanded
in `t₂` and a bud of `t₂` expanded in `t₁`. -/
public def LiteralMutualUpdate {S : Type u} (t₁ t₂ : LTree (ExtProd S)) : Prop :=
  TreeCompat t₁ t₂ ∧
    (∃ w x p, t₁.labelAt w = some (.bud x) ∧ t₂.labelAt w = some (.prod p)) ∧
    (∃ w' x' p', t₂.labelAt w' = some (.bud x') ∧ t₁.labelAt w' = some (.prod p'))

/-- Characterization of `LiteralMutualUpdate`. -/
public theorem literalMutualUpdate_iff {S : Type u} (t₁ t₂ : LTree (ExtProd S)) :
    LiteralMutualUpdate t₁ t₂ ↔
      TreeCompat t₁ t₂ ∧
        (∃ w x p, t₁.labelAt w = some (.bud x) ∧ t₂.labelAt w = some (.prod p)) ∧
        (∃ w' x' p', t₂.labelAt w' = some (.bud x') ∧ t₁.labelAt w' = some (.prod p')) := Iff.rfl

/-- `TreeCompat` is reflexive. -/
public theorem TreeCompat.refl {S : Type u} (t : LTree (ExtProd S)) : TreeCompat t t :=
  ⟨rfl, TreeConflict.irrefl t⟩

/-- `TreeCompat` is symmetric. -/
public theorem TreeCompat.symm {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreeCompat t₁ t₂) : TreeCompat t₂ t₁ :=
  ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩

/-- Any bud of sort `x` is compatible with any tree of root sort `x`. -/
public theorem TreeCompat.bud_left {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : t.root.typeNode = x) : TreeCompat (budTree x) t :=
  ⟨ht.symm, not_treeConflict_budTree_left x t⟩

/-- Any tree of root sort `x` is compatible with the bud of sort `x`. -/
public theorem TreeCompat.bud_right {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : t.root.typeNode = x) : TreeCompat t (budTree x) :=
  (TreeCompat.bud_left ht).symm

/-- Prefix ordering implies compatibility: if `t₁ ≤ t₂`, then `t₁ ≅ t₂`. -/
public theorem TreeCompat.of_treePrefix {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreePrefix t₁ t₂) : TreeCompat t₁ t₂ := by
  refine ⟨h.root_typeNode_eq, ?_⟩
  induction t₁ using LTree.recOn' generalizing t₂ with
  | hnode e cs₁ ih =>
    intro hc
    cases h with
    | bud _ => exact not_treeConflict_budTree_left _ _ hc
    | @prod p _ cs₂ hcs =>
      cases hc with
      | root _ hne => exact hne rfl
      | child hi₁ hi₂ hci =>
        exact ih cs₁[_] (List.getElem_mem hi₁)
          ((List.forall₂_iff_get.mp hcs).2 _ hi₁ hi₂) hci

/-- Compatibility of two production nodes with identical production `p` reduces pointwise to their
children. -/
public theorem treeCompat_prod_iff {S : Type u} {p : Production S}
    {cs₁ cs₂ : List (LTree (ExtProd S))}
    (hwt₁ : List.Forall₂ IsWellTypedExtTree p.rhs cs₁)
    (hwt₂ : List.Forall₂ IsWellTypedExtTree p.rhs cs₂) :
    TreeCompat (.node (.prod p) cs₁) (.node (.prod p) cs₂) ↔
      ∀ (i : ℕ) (hi₁ : i < cs₁.length) (hi₂ : i < cs₂.length), TreeCompat cs₁[i] cs₂[i] := by
  constructor
  · intro ⟨_, hnc⟩ i hi₁ hi₂
    have hlen₁ := hwt₁.length_eq
    have hlen₂ := hwt₂.length_eq
    have hr₁ := ((List.forall₂_iff_get.mp hwt₁).2 i (by omega) hi₁).root_typeNode
    have hr₂ := ((List.forall₂_iff_get.mp hwt₂).2 i (by omega) hi₂).root_typeNode
    exact ⟨hr₁.trans hr₂.symm, fun hc ↦ hnc (.child hi₁ hi₂ hc)⟩
  · intro hall
    refine ⟨rfl, fun hc ↦ ?_⟩
    cases hc with
    | root _ hne => exact hne rfl
    | child hi₁ hi₂ hci => exact (hall _ hi₁ hi₂).2 hci

/-- Literal Definition 6 implies compatibility, but is strictly stronger (irreflexive). -/
public theorem LiteralMutualUpdate.to_treeCompat {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : LiteralMutualUpdate t₁ t₂) : TreeCompat t₁ t₂ := h.1

/-- Literal Definition 6 is irreflexive (`¬ LiteralMutualUpdate t t`), showing that closed or
identical documents do not satisfy the literal two-bud existential clause of `paper.md:268`. -/
public theorem not_literalMutualUpdate_self {S : Type u} (t : LTree (ExtProd S)) :
    ¬ LiteralMutualUpdate t t := by
  rintro ⟨_, ⟨w, x, p, h₁, h₂⟩, _⟩
  rw [h₁] at h₂
  cases h₂

/-! ### Binary Tree Consensus `t₁ ⊗ t₂` (Formula 4) -/

/-- Binary tree consensus `t₁ ⊗ t₂` (`paper.md:243-255`, Formula 4): preserves agreed productions,
adopts non-bud subtrees over buds, and prunes conflicting non-bud productions to a bud `X_ω`. -/
@[expose]
public def binaryTreeConsensus {S : Type u} [DecidableEq S] :
    LTree (ExtProd S) → LTree (ExtProd S) → LTree (ExtProd S)
  | .node (.bud _) _, t₂ => t₂
  | t₁, .node (.bud _) _ => t₁
  | .node (.prod p₁) cs₁, .node (.prod p₂) cs₂ =>
    if p₁ = p₂ then .node (.prod p₁) (zipConsensus cs₁ cs₂)
    else budTree p₁.lhs
where
  /-- Pointwise binary tree consensus over two child lists. -/
  zipConsensus : List (LTree (ExtProd S)) → List (LTree (ExtProd S)) → List (LTree (ExtProd S))
    | [], _ => []
    | _, [] => []
    | a :: as, b :: bs => binaryTreeConsensus a b :: zipConsensus as bs

@[simp]
private theorem zipConsensus_eq_zipWith {S : Type u} [DecidableEq S]
    (cs₁ cs₂ : List (LTree (ExtProd S))) :
    binaryTreeConsensus.zipConsensus cs₁ cs₂ = List.zipWith binaryTreeConsensus cs₁ cs₂ := by
  induction cs₁ generalizing cs₂ with
  | nil => cases cs₂ <;> rfl
  | cons a as ih =>
    cases cs₂ with
    | nil => rfl
    | cons b bs => simp [binaryTreeConsensus.zipConsensus, ih]

/-- Equation lemma for `binaryTreeConsensus` with a bud node on the left. -/
@[simp]
public theorem binaryTreeConsensus_bud_node_left {S : Type u} [DecidableEq S] (x : S)
    (cs : List (LTree (ExtProd S))) (t : LTree (ExtProd S)) :
    binaryTreeConsensus (.node (.bud x) cs) t = t := rfl

/-- Equation lemma for `binaryTreeConsensus` with left bud. -/
@[simp]
public theorem binaryTreeConsensus_bud_left {S : Type u} [DecidableEq S] (x : S)
    (t : LTree (ExtProd S)) :
    binaryTreeConsensus (budTree x) t = t := rfl

/-- Equation lemma for `binaryTreeConsensus` with right bud on a production node. -/
@[simp]
public theorem binaryTreeConsensus_prod_bud_right {S : Type u} [DecidableEq S]
    (p : Production S) (cs₁ : List (LTree (ExtProd S))) (x : S)
    (cs₂ : List (LTree (ExtProd S))) :
    binaryTreeConsensus (.node (.prod p) cs₁) (.node (.bud x) cs₂) = .node (.prod p) cs₁ := rfl

/-- Equation lemma for `binaryTreeConsensus` with right bud on a well-typed tree. -/
public theorem binaryTreeConsensus_bud_right {S : Type u} [DecidableEq S] {x : S}
    {t : LTree (ExtProd S)} (ht : IsWellTypedExtTree x t) :
    binaryTreeConsensus t (budTree x) = t := by
  cases ht <;> rfl

/-- Equation lemma for `binaryTreeConsensus` on two production nodes. -/
public theorem binaryTreeConsensus_prod {S : Type u} [DecidableEq S]
    (p₁ p₂ : Production S) (cs₁ cs₂ : List (LTree (ExtProd S))) :
    binaryTreeConsensus (.node (.prod p₁) cs₁) (.node (.prod p₂) cs₂) =
      if p₁ = p₂ then .node (.prod p₁) (List.zipWith binaryTreeConsensus cs₁ cs₂)
      else budTree p₁.lhs := by
  simp [binaryTreeConsensus]

/-- Binary tree consensus preserves structural well-typing. -/
public theorem binaryTreeConsensus_wellTyped {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    IsWellTypedExtTree x (binaryTreeConsensus t₁ t₂) := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left]
      exact ht₂
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · exact IsWellTypedExtTree.prod hcs₁
      · rw [binaryTreeConsensus_prod]
        split_ifs with hp
        · subst hp
          have hlen₁ := hcs₁.length_eq
          have hlen₂ := hcs₂.length_eq
          refine .prod
            (List.forall₂_of_length_eq_of_get (by simp; omega) fun i hi₁ hi₂ ↦ ?_)
          have hi_c₁ : i < cs₁.length := by omega
          have hi_c₂ : i < cs₂.length := by omega
          simp only [List.get_eq_getElem, List.getElem_zipWith]
          exact ih cs₁[i] (List.getElem_mem hi_c₁)
            ((List.forall₂_iff_get.mp hcs₁).2 i hi₁ hi_c₁)
            ((List.forall₂_iff_get.mp hcs₂).2 i hi₁ hi_c₂)
        · exact .bud p₁.lhs

/-- Binary tree consensus preserves membership in `IsExtAST G x`. -/
public theorem binaryTreeConsensus_extAST {S : Type u} [DecidableEq S] {G : AbstractCFG S} {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsExtAST G x t₁) (ht₂ : IsExtAST G x t₂) :
    IsExtAST G x (binaryTreeConsensus t₁ t₂) := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isExtAST_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁_lhs, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left]
      exact ht₂
    · cases hEq
      subst hp₁_lhs
      rcases isExtAST_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂_lhs, hp₂, hcs₂⟩
      · exact IsExtAST.prod hp₁ hcs₁
      · rw [binaryTreeConsensus_prod]
        split_ifs with hp
        · subst hp
          have hlen₁ := hcs₁.length_eq
          have hlen₂ := hcs₂.length_eq
          refine .prod hp₁
            (List.forall₂_of_length_eq_of_get (by simp; omega) fun i hi₁ hi₂ ↦ ?_)
          have hi_c₁ : i < cs₁.length := by omega
          have hi_c₂ : i < cs₂.length := by omega
          simp only [List.get_eq_getElem, List.getElem_zipWith]
          exact ih cs₁[i] (List.getElem_mem hi_c₁)
            ((List.forall₂_iff_get.mp hcs₁).2 i hi₁ hi_c₁)
            ((List.forall₂_iff_get.mp hcs₂).2 i hi₁ hi_c₂)
        · exact .bud p₁.lhs

/-- Binary tree consensus is commutative on well-typed trees of the same sort. -/
public theorem binaryTreeConsensus_comm {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    binaryTreeConsensus t₁ t₂ = binaryTreeConsensus t₂ t₁ := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left, binaryTreeConsensus_bud_right ht₂]
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_left, binaryTreeConsensus_bud_right (.prod hcs₁)]
      · rw [binaryTreeConsensus_prod, binaryTreeConsensus_prod]
        by_cases hp : p₁ = p₂
        · subst hp
          simp only [↓reduceIte]
          congr 1
          have hlen₁ := hcs₁.length_eq
          have hlen₂ := hcs₂.length_eq
          refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
          have hi_c₁ : i < cs₁.length := by simp at hi₁; omega
          have hi_c₂ : i < cs₂.length := by omega
          simp only [List.getElem_zipWith]
          exact ih cs₁[i] (List.getElem_mem hi_c₁)
            ((List.forall₂_iff_get.mp hcs₁).2 i (by omega) hi_c₁)
            ((List.forall₂_iff_get.mp hcs₂).2 i (by omega) hi_c₂)
        · have hp' : p₂ ≠ p₁ := Ne.symm hp
          simp [hp, hp', hp₂]

/-- Binary tree consensus is idempotent on well-typed trees. -/
public theorem binaryTreeConsensus_idem {S : Type u} [DecidableEq S] {x : S}
    {t : LTree (ExtProd S)} (ht : IsWellTypedExtTree x t) :
    binaryTreeConsensus t t = t := by
  induction t using LTree.recOn' generalizing x with
  | hnode e cs ih =>
    cases ht with
    | bud _ => rfl
    | @prod p _ hcs =>
      rw [binaryTreeConsensus_prod]
      simp only [↓reduceIte]
      congr 1
      have hlen := hcs.length_eq
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_zipWith]
      exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i (by omega) hi₂)

/-- The consensus `t₁ ⊗ t₂` is always compatible (conflict-free) with `t₁` (`paper.md:266`). -/
public theorem treeCompat_left_binaryTreeConsensus {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    TreeCompat t₁ (binaryTreeConsensus t₁ t₂) := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left]
      exact TreeCompat.bud_left ht₂.root_typeNode
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_right (.prod hcs₁)]
        exact TreeCompat.refl _
      · rw [binaryTreeConsensus_prod]
        split_ifs with hp
        · subst hp
          have hwt_c := binaryTreeConsensus_wellTyped (.prod hcs₁) (.prod hcs₂)
          rw [binaryTreeConsensus_prod] at hwt_c
          simp only [↓reduceIte] at hwt_c
          rcases isWellTypedExtTree_cases hwt_c with hbud_c | ⟨_, _, hEq_c, _, hcs_c⟩
          · cases hbud_c
          · cases hEq_c
            refine (treeCompat_prod_iff hcs₁ hcs_c).mpr fun i hi₁ hi₂ ↦ ?_
            have hlen₁ := hcs₁.length_eq
            have hlen₂ := hcs₂.length_eq
            have hi_c₂ : i < cs₂.length := by omega
            simp only [List.getElem_zipWith]
            exact ih cs₁[i] (List.getElem_mem hi₁)
              ((List.forall₂_iff_get.mp hcs₁).2 i (by omega) hi₁)
              ((List.forall₂_iff_get.mp hcs₂).2 i (by omega) hi_c₂)
        · exact TreeCompat.bud_right rfl

/-- The consensus `t₁ ⊗ t₂` is always compatible (conflict-free) with `t₂` (`paper.md:266`). -/
public theorem treeCompat_right_binaryTreeConsensus {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    TreeCompat t₂ (binaryTreeConsensus t₁ t₂) := by
  rw [binaryTreeConsensus_comm ht₁ ht₂]
  exact treeCompat_left_binaryTreeConsensus ht₂ ht₁

/-- When `t₁` and `t₂` are conflict-free (`TreeCompat`), `t₁ ⊗ t₂` is their exact join (least upper
bound) under the update/prefix order `TreePrefix`. -/
public theorem treePrefix_left_binaryTreeConsensus_of_compat {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂)
    (hc : TreeCompat t₁ t₂) :
    TreePrefix t₁ (binaryTreeConsensus t₁ t₂) := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left]
      exact .bud ht₂.root_typeNode
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_right (.prod hcs₁)]
        exact TreePrefix.refl_of_wellTyped (.prod hcs₁)
      · have hp : p₁ = p₂ := by
          by_contra hne
          exact hc.2 (.root hp₂.symm hne)
        subst hp
        rw [binaryTreeConsensus_prod]
        simp only [↓reduceIte]
        have hlen₁ := hcs₁.length_eq
        have hlen₂ := hcs₂.length_eq
        refine .prod (List.forall₂_of_length_eq_of_get (by simp; omega) fun i hi₁ hi₂ ↦ ?_)
        have hi_c₂ : i < cs₂.length := by omega
        simp only [List.get_eq_getElem, List.getElem_zipWith]
        exact ih cs₁[i] (List.getElem_mem hi₁)
          ((List.forall₂_iff_get.mp hcs₁).2 i (by omega) hi₁)
          ((List.forall₂_iff_get.mp hcs₂).2 i (by omega) hi_c₂)
          ((treeCompat_prod_iff hcs₁ hcs₂).mp hc i hi₁ hi_c₂)

/-- Universal property of the join: if `t₁ ≤ u` and `t₂ ≤ u`, then `t₁ ⊗ t₂ ≤ u`. -/
public theorem binaryTreeConsensus_treePrefix_of_le {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ u : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂)
    (h₁ : TreePrefix t₁ u) (h₂ : TreePrefix t₂ u) :
    TreePrefix (binaryTreeConsensus t₁ t₂) u := by
  induction t₁ using LTree.recOn' generalizing x t₂ u with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left]
      exact h₂
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · simpa [binaryTreeConsensus_bud_right (.prod hcs₁)] using h₁
      · cases h₁ with
        | @prod _ _ cu hcu₁ =>
          cases h₂ with
          | @prod _ _ _ hcu₂ =>
            rw [binaryTreeConsensus_prod]
            simp only [↓reduceIte]
            have hlen₁ := hcu₁.length_eq
            have hlen₂ := hcu₂.length_eq
            have hlen_rhs := hcs₁.length_eq
            refine .prod
              (List.forall₂_of_length_eq_of_get (by simp [hlen₁, hlen₂]) fun i hi₁ hi₂ ↦ ?_)
            have hi_c₁ : i < cs₁.length := by omega
            have hi_c₂ : i < cs₂.length := by omega
            simp only [List.get_eq_getElem, List.getElem_zipWith]
            exact ih cs₁[i] (List.getElem_mem hi_c₁)
              ((List.forall₂_iff_get.mp hcs₁).2 i (by omega) hi_c₁)
              ((List.forall₂_iff_get.mp hcs₂).2 i (by omega) hi_c₂)
              ((List.forall₂_iff_get.mp hcu₁).2 i hi_c₁ hi₂)
              ((List.forall₂_iff_get.mp hcu₂).2 i hi_c₂ hi₂)

/-- Formula (4) (`paper.md:245-254`) verification at every Dewey address `w ∈ Dom(t₁ ⊗ t₂)`:
every node in `t₁ ⊗ t₂` arises from one of the six cases of Formula (4). -/
public theorem binaryTreeConsensus_formula4 {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂)
    {w : List ℕ} {e : ExtProd S}
    (hw : (binaryTreeConsensus t₁ t₂).labelAt w = some e) :
    (t₁.labelAt w = some e ∧ t₂.labelAt w = some e) ∨
    (∃ y, t₁.labelAt w = some e ∧ t₂.labelAt w = some (.bud y) ∧ e.typeNode = y) ∨
    (∃ y, t₁.labelAt w = some (.bud y) ∧ t₂.labelAt w = some e ∧ e.typeNode = y) ∨
    (t₁.labelAt w = some e ∧ t₂.labelAt w = none ∧
      ∃ u v y, w = u ++ v ∧ t₂.labelAt u = some (.bud y) ∧
        ∃ e₁, t₁.labelAt u = some e₁ ∧ e₁.typeNode = y) ∨
    (t₁.labelAt w = none ∧ t₂.labelAt w = some e ∧
      ∃ u v y, w = u ++ v ∧ t₁.labelAt u = some (.bud y) ∧
        ∃ e₂, t₂.labelAt u = some e₂ ∧ e₂.typeNode = y) ∨
    (∃ (y : S) (p₁ p₂ : Production S), e = .bud y ∧
      t₁.labelAt w = some (.prod p₁) ∧ t₂.labelAt w = some (.prod p₂) ∧
      p₁.lhs = y ∧ p₂.lhs = y ∧ p₁ ≠ p₂) := by
  induction w generalizing x t₁ t₂ with
  | nil =>
    rcases isWellTypedExtTree_cases ht₁ with rfl | ⟨p₁, cs₁, rfl, hp₁, hcs₁⟩
    · rw [binaryTreeConsensus_bud_left] at hw
      simp only [LTree.labelAt_nil, Option.some.injEq] at hw
      subst hw
      exact Or.inr <| Or.inr <| Or.inl ⟨x, rfl, rfl, ht₂.root_typeNode⟩
    · subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_right (.prod hcs₁)] at hw
        simp only [LTree.labelAt_nil, LTree.root_node, Option.some.injEq] at hw
        subst hw
        exact Or.inr <| Or.inl ⟨p₁.lhs, rfl, rfl, rfl⟩
      · rw [binaryTreeConsensus_prod] at hw
        split_ifs at hw with hp
        · subst hp
          simp only [LTree.labelAt_nil, LTree.root_node, Option.some.injEq] at hw
          subst hw
          exact Or.inl ⟨rfl, rfl⟩
        · simp only [LTree.labelAt_budTree_nil, Option.some.injEq] at hw
          subst hw
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
            ⟨p₁.lhs, p₁, p₂, rfl, rfl, rfl, rfl, hp₂, hp⟩
  | cons k u ih =>
    rcases isWellTypedExtTree_cases ht₁ with rfl | ⟨p₁, cs₁, rfl, hp₁, hcs₁⟩
    · rw [binaryTreeConsensus_bud_left] at hw
      have hnone : (budTree x).labelAt (k :: u) = none := LTree.labelAt_budTree_cons x k u
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨hnone, hw, [], k :: u, x, rfl, rfl, t₂.root, rfl, ht₂.root_typeNode⟩
    · subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_right (.prod hcs₁)] at hw
        have hnone : (budTree p₁.lhs).labelAt (k :: u) = none :=
          LTree.labelAt_budTree_cons p₁.lhs k u
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨hw, hnone, [], k :: u, p₁.lhs, rfl, rfl, .prod p₁, rfl, rfl⟩
      · rw [binaryTreeConsensus_prod] at hw
        split_ifs at hw with hp
        · subst hp
          cases k with
          | zero => simp at hw
          | succ i =>
            rw [LTree.labelAt_succ] at hw
            have hlen₁ := hcs₁.length_eq
            have hlen₂ := hcs₂.length_eq
            by_cases hi : i < p₁.rhs.length
            · have hi₁ : i < cs₁.length := by omega
              have hi₂ : i < cs₂.length := by omega
              have hget : (List.zipWith binaryTreeConsensus cs₁ cs₂)[i]? =
                  some (binaryTreeConsensus cs₁[i] cs₂[i]) := by
                rw [List.getElem?_eq_getElem (by simp [hi₁, hi₂]), List.getElem_zipWith]
              rw [hget, Option.bind_some] at hw
              have hrec := ih ((List.forall₂_iff_get.mp hcs₁).2 i hi hi₁)
                ((List.forall₂_iff_get.mp hcs₂).2 i hi hi₂) hw
              have hl₁ : ∀ v, (LTree.node (.prod p₁) cs₁).labelAt ((i + 1) :: v) =
                  cs₁[i].labelAt v := fun v ↦ by
                rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₁, Option.bind_some]
              have hl₂ : ∀ v, (LTree.node (.prod p₁) cs₂).labelAt ((i + 1) :: v) =
                  cs₂[i].labelAt v := fun v ↦ by
                rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₂, Option.bind_some]
              rcases hrec with h1 | h2 | h3 | h4 | h5 | h6
              · exact Or.inl ⟨by rw [hl₁]; exact h1.1, by rw [hl₂]; exact h1.2⟩
              · rcases h2 with ⟨y, ha, hb, hy⟩
                exact Or.inr <| Or.inl ⟨y, by rw [hl₁]; exact ha, by rw [hl₂]; exact hb, hy⟩
              · rcases h3 with ⟨y, ha, hb, hy⟩
                exact Or.inr <| Or.inr <| Or.inl
                  ⟨y, by rw [hl₁]; exact ha, by rw [hl₂]; exact hb, hy⟩
              · rcases h4 with ⟨ha, hb, u', v', y, huv, hu₂, e₁, hu₁, he₁⟩
                exact Or.inr <| Or.inr <| Or.inr <| Or.inl
                  ⟨by rw [hl₁]; exact ha, by rw [hl₂]; exact hb,
                    (i + 1) :: u', v', y, by simp [huv], by rw [hl₂]; exact hu₂,
                    e₁, by rw [hl₁]; exact hu₁, he₁⟩
              · rcases h5 with ⟨ha, hb, u', v', y, huv, hu₁, e₂, hu₂, he₂⟩
                exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                  ⟨by rw [hl₁]; exact ha, by rw [hl₂]; exact hb,
                    (i + 1) :: u', v', y, by simp [huv], by rw [hl₁]; exact hu₁,
                    e₂, by rw [hl₂]; exact hu₂, he₂⟩
              · rcases h6 with ⟨y, q₁, q₂, he, ha, hb, hq₁, hq₂, hne⟩
                exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
                  ⟨y, q₁, q₂, he, by rw [hl₁]; exact ha, by rw [hl₂]; exact hb, hq₁, hq₂, hne⟩
            · have hnone : (List.zipWith binaryTreeConsensus cs₁ cs₂)[i]? = none := by
                rw [List.getElem?_eq_none]
                simp [hlen₁.symm, hlen₂.symm]
                omega
              rw [hnone] at hw
              simp at hw
        · simp at hw

/-- Counterexample showing that binary tree consensus `t₁ ⊗ t₂` (Formula 4, `paper.md:245-254`)
is **not associative** (contrasting with the claim at `paper.md:61, 203`): with two distinct
productions `P₁ : true → ε` and `P₂ : true → false`, `(t₁ ⊗ t₂) ⊗ t₂ = t₂` whereas
`t₁ ⊗ (t₂ ⊗ t₂) = true_ω[]`. -/
public theorem binaryTreeConsensus_not_associative :
    ∃ (S : Type) (_ : DecidableEq S) (G : AbstractCFG S) (t₁ t₂ t₃ : LTree (ExtProd S)),
      IsExtAST G G.axiomSym t₁ ∧ IsExtAST G G.axiomSym t₂ ∧ IsExtAST G G.axiomSym t₃ ∧
      binaryTreeConsensus (binaryTreeConsensus t₁ t₂) t₃ ≠
        binaryTreeConsensus t₁ (binaryTreeConsensus t₂ t₃) := by
  let p₁ : Production Bool := ⟨true, []⟩
  let p₂ : Production Bool := ⟨true, [false]⟩
  let p₃ : Production Bool := ⟨false, []⟩
  let G : AbstractCFG Bool := ⟨true, {p₁, p₂, p₃}⟩
  let t₁ : LTree (ExtProd Bool) := .node (.prod p₁) []
  let t₂ : LTree (ExtProd Bool) := .node (.prod p₂) [.node (.prod p₃) []]
  have hp₁ : p₁ ∈ G.productions := by simp [G]
  have hp₂ : p₂ ∈ G.productions := by simp [G]
  have hp₃ : p₃ ∈ G.productions := by simp [G]
  have ht₁ : IsExtAST G G.axiomSym t₁ := IsExtAST.prod hp₁ .nil
  have ht₂ : IsExtAST G G.axiomSym t₂ :=
    IsExtAST.prod hp₂ (.cons (IsExtAST.prod hp₃ .nil) .nil)
  refine ⟨Bool, inferInstance, G, t₁, t₂, t₂, ht₁, ht₂, ht₂, fun h ↦ ?_⟩
  have h12 : binaryTreeConsensus t₁ t₂ = budTree true := by
    dsimp only [t₁, t₂]
    rw [binaryTreeConsensus_prod]
    simp [p₁, p₂]
  have h22 : binaryTreeConsensus t₂ t₂ = t₂ := binaryTreeConsensus_idem ht₂.isWellTyped
  rw [h12, binaryTreeConsensus_bud_left, h22, h12] at h
  exact prod_ne_budTree p₂ [.node (.prod p₃) []] true h

/-! ### `k`-ary Tree Consensus `⊗_{i=1}^k t_i` -/

private theorem nonBudCount_lt_of_getElem? {S : Type u} {p : Production S}
    {cs : List (LTree (ExtProd S))} {m : ℕ} {c : LTree (ExtProd S)} (hc : cs[m]? = some c) :
    c.nonBudCount < (LTree.node (.prod p) cs).nonBudCount := by
  have hmem : c ∈ cs := List.mem_of_getElem? hc
  have hle : c.nonBudCount ≤ (cs.map LTree.nonBudCount).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hmem)
  rw [LTree.nonBudCount_prod]
  omega

/-- Child family extracted from a `k`-tuple of trees at child position `m` for production `p`,
supplying a bud of sort `p.rhs[m]` for any asleep (bud) component. -/
@[expose]
public def childFamily {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) : Fin k → LTree (ExtProd S) :=
  fun i ↦ match ts i with
    | .node (.prod _) cs => (cs[m.val]?).getD (budTree p.rhs[m.val])
    | .node (.bud _) _ => budTree p.rhs[m.val]

/-- Evaluation of `childFamily` on a bud-rooted component. -/
public theorem childFamily_bud {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) {i : Fin k} {y : S}
    {cs : List (LTree (ExtProd S))} (h : ts i = .node (.bud y) cs) :
    childFamily p ts m i = budTree p.rhs[m.val] := by
  simp [childFamily, h]

/-- Evaluation of `childFamily` on a `budTree` component. -/
public theorem childFamily_budTree {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) {i : Fin k} {y : S}
    (h : ts i = budTree y) :
    childFamily p ts m i = budTree p.rhs[m.val] :=
  childFamily_bud p ts m h

/-- Evaluation of `childFamily` on a production-rooted component. -/
public theorem childFamily_prod {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length) {i : Fin k} {q : Production S}
    {cs : List (LTree (ExtProd S))} (h : ts i = .node (.prod q) cs) :
    childFamily p ts m i = (cs[m.val]?).getD (budTree p.rhs[m.val]) := by
  simp [childFamily, h]

private theorem sum_nonBudCount_childFamily_lt {S : Type u} {k : ℕ} (p : Production S)
    (ts : Fin k → LTree (ExtProd S)) (m : Fin p.rhs.length)
    (i₀ : Fin k) (hi₀ : ∃ q cs, ts i₀ = .node (.prod q) cs) :
    (∑ i : Fin k, (childFamily p ts m i).nonBudCount) <
      ∑ i : Fin k, (ts i).nonBudCount := by
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · cases hti : ts i with
    | node e cs =>
      cases e with
      | bud y =>
        rw [childFamily_bud p ts m hti]
        simp
      | prod q =>
        rw [childFamily_prod p ts m hti]
        cases hc : cs[m.val]? with
        | none => simp
        | some c =>
          simp only [Option.getD_some]
          exact Nat.le_of_lt (nonBudCount_lt_of_getElem? hc)
  · rcases hi₀ with ⟨q, cs, hti₀⟩
    rw [childFamily_prod p ts m hti₀, hti₀]
    cases hc : cs[m.val]? with
    | none => simp
    | some c =>
      simp only [Option.getD_some]
      exact nonBudCount_lt_of_getElem? hc

/-- Symmetric `k`-ary tree consensus `⊗_{i : Fin k} ts i` for a `k`-tuple of extended ASTs of root
sort `x`: if all trees are buds or two non-bud trees disagree at the root, returns `budTree x`; if
all non-bud trees share a common root production `p`, recurses on each child slot (treating buds as
asleep). -/
public noncomputable def kAryTreeConsensus {S : Type u} {k : ℕ} (x : S)
    (ts : Fin k → LTree (ExtProd S)) : LTree (ExtProd S) := by
  classical
  exact
    if h : ∃ p : Production S,
        (∃ i : Fin k, (ts i).root = .prod p) ∧
        (∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true) then
      let p := Classical.choose h
      have hp := Classical.choose_spec h
      have hex : ∃ i₀ : Fin k, ∃ q cs, ts i₀ = .node (.prod q) cs := by
        rcases hp.1 with ⟨i₀, hi₀⟩
        cases hti₀ : ts i₀ with
        | node e cs =>
          simp only [hti₀, LTree.root_node] at hi₀
          exact ⟨i₀, p, cs, by rw [hti₀, hi₀]⟩
      .node (.prod p) ((List.finRange p.rhs.length).map fun (m : Fin p.rhs.length) ↦
        have hlt : (∑ i : Fin k, (childFamily p ts m i).nonBudCount) <
            ∑ i : Fin k, (ts i).nonBudCount := by
          rcases hex with ⟨i₀, q, cs, hi₀⟩
          exact sum_nonBudCount_childFamily_lt p ts m i₀ ⟨q, cs, hi₀⟩
        kAryTreeConsensus p.rhs[m.val] (childFamily p ts m))
    else
      budTree x
termination_by ∑ i : Fin k, (ts i).nonBudCount

/-- If all components are buds, `kAryTreeConsensus` returns `budTree x`. -/
public theorem kAryTreeConsensus_all_bud {S : Type u} {k : ℕ} (x : S)
    (ts : Fin k → LTree (ExtProd S)) (h : ∀ i, (ts i).root.isBud = true) :
    kAryTreeConsensus x ts = budTree x := by
  rw [kAryTreeConsensus]
  have hneg : ¬ ∃ p : Production S,
      (∃ i : Fin k, (ts i).root = .prod p) ∧
      (∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true) := by
    rintro ⟨p, ⟨i, hi⟩, _⟩
    have hb := h i
    rw [hi] at hb
    simp at hb
  simp [hneg]

/-- If two components have different non-bud root productions, `kAryTreeConsensus` prunes to
`budTree x`. -/
public theorem kAryTreeConsensus_conflict {S : Type u} {k : ℕ} (x : S)
    (ts : Fin k → LTree (ExtProd S)) {i j : Fin k} {p₁ p₂ : Production S}
    (hi : (ts i).root = .prod p₁) (hj : (ts j).root = .prod p₂) (hne : p₁ ≠ p₂) :
    kAryTreeConsensus x ts = budTree x := by
  rw [kAryTreeConsensus]
  have hneg : ¬ ∃ p : Production S,
      (∃ r : Fin k, (ts r).root = .prod p) ∧
      (∀ r : Fin k, (ts r).root = .prod p ∨ (ts r).root.isBud = true) := by
    rintro ⟨p, _, hall⟩
    have hp₁ : p₁ = p := by
      rcases hall i with h1 | h2
      · rw [hi] at h1; exact ExtProd.prod.inj h1
      · rw [hi] at h2; simp at h2
    have hp₂ : p₂ = p := by
      rcases hall j with h1 | h2
      · rw [hj] at h1; exact ExtProd.prod.inj h1
      · rw [hj] at h2; simp at h2
    exact hne (hp₁.trans hp₂.symm)
  simp [hneg]

/-- When at least one component has root production `p` and every other component either has root
production `p` or is a bud, `kAryTreeConsensus` unfolds recursively on `p`'s children. -/
public theorem kAryTreeConsensus_agree {S : Type u} {k : ℕ} (x : S)
    (ts : Fin k → LTree (ExtProd S)) {p : Production S}
    (hex : ∃ i : Fin k, (ts i).root = .prod p)
    (hall : ∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true) :
    kAryTreeConsensus x ts =
      .node (.prod p) ((List.finRange p.rhs.length).map fun m ↦
        kAryTreeConsensus p.rhs[m.val] (childFamily p ts m)) := by
  rw [kAryTreeConsensus]
  have hcond : ∃ q : Production S,
      (∃ i : Fin k, (ts i).root = .prod q) ∧
      (∀ i : Fin k, (ts i).root = .prod q ∨ (ts i).root.isBud = true) := ⟨p, hex, hall⟩
  simp only [hcond, ↓reduceDIte]
  have hp_eq : Classical.choose hcond = p := by
    have hspec := Classical.choose_spec hcond
    rcases hex with ⟨i, hi⟩
    rcases hspec.2 i with h1 | h2
    · rw [hi] at h1; exact (ExtProd.prod.inj h1).symm
    · rw [hi] at h2; simp at h2
  generalize_proofs _
  congr 1
  · exact congrArg ExtProd.prod hp_eq
  · subst hp_eq; rfl

private theorem childFamily_wellTyped {S : Type u} {k : ℕ} {x : S} {p : Production S}
    {ts : Fin k → LTree (ExtProd S)}
    (hwt : ∀ i, IsWellTypedExtTree x (ts i))
    (hall : ∀ i, (ts i).root = .prod p ∨ (ts i).root.isBud = true)
    (m : Fin p.rhs.length) (i : Fin k) :
    IsWellTypedExtTree p.rhs[m.val] (childFamily p ts m i) := by
  cases hti : ts i with
  | node e cs =>
    cases e with
    | bud y =>
      simp only [childFamily, hti]
      exact .bud _
    | prod q =>
      have hqp : q = p := by
        rcases hall i with h1 | h2
        · rw [hti, LTree.root_node] at h1
          exact ExtProd.prod.inj h1
        · rw [hti, LTree.root_node] at h2
          simp at h2
      subst hqp
      have hwti := hwt i
      rw [hti] at hwti
      cases hwti with
      | prod hcs =>
        have hlen := hcs.length_eq
        have hm : m.val < cs.length := by omega
        simp only [childFamily, hti, List.getElem?_eq_getElem hm, Option.getD_some]
        exact (List.forall₂_iff_get.mp hcs).2 m.val m.isLt hm

/-- `k`-ary tree consensus preserves structural well-typing. -/
public theorem kAryTreeConsensus_wellTyped {S : Type u} {k : ℕ} {x : S}
    {ts : Fin k → LTree (ExtProd S)} (hwt : ∀ i, IsWellTypedExtTree x (ts i)) :
    IsWellTypedExtTree x (kAryTreeConsensus x ts) := by
  induction hn : (∑ i : Fin k, (ts i).nonBudCount) using Nat.strong_induction_on
      generalizing x ts with
  | ind n ih =>
    by_cases hcond : ∃ p : Production S,
        (∃ i : Fin k, (ts i).root = .prod p) ∧
        (∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true)
    · rcases hcond with ⟨p, hex, hall⟩
      rw [kAryTreeConsensus_agree x ts hex hall]
      have hplhs : p.lhs = x := by
        rcases hex with ⟨i, hi⟩
        have hr := (hwt i).root_typeNode
        rw [hi] at hr
        exact hr
      subst hplhs
      refine .prod (List.forall₂_of_length_eq_of_get (by simp) fun j hj₁ hj₂ ↦ ?_)
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hlt : (∑ i : Fin k, (childFamily p ts ⟨j, hj₁⟩ i).nonBudCount) < n := by
        rw [← hn]
        rcases hex with ⟨i₀, hi₀⟩
        cases hti₀ : ts i₀ with
        | node e cs =>
          rw [hti₀, LTree.root_node] at hi₀
          subst hi₀
          exact sum_nonBudCount_childFamily_lt p ts ⟨j, hj₁⟩ i₀ ⟨p, cs, hti₀⟩
      exact ih _ hlt (childFamily_wellTyped hwt hall ⟨j, hj₁⟩) rfl
    · rw [kAryTreeConsensus]
      simp only [hcond, ↓reduceDIte]
      exact .bud x

/-- `k`-ary tree consensus is compatible (conflict-free) with every input tree `ts i`. -/
public theorem treeCompat_kAryTreeConsensus {S : Type u} {k : ℕ} {x : S}
    {ts : Fin k → LTree (ExtProd S)} (hwt : ∀ i, IsWellTypedExtTree x (ts i)) (i : Fin k) :
    TreeCompat (ts i) (kAryTreeConsensus x ts) := by
  induction hn : (∑ j : Fin k, (ts j).nonBudCount) using Nat.strong_induction_on
      generalizing x ts with
  | ind n ih =>
    by_cases hcond : ∃ p : Production S,
        (∃ r : Fin k, (ts r).root = .prod p) ∧
        (∀ r : Fin k, (ts r).root = .prod p ∨ (ts r).root.isBud = true)
    · rcases hcond with ⟨p, hex, hall⟩
      rw [kAryTreeConsensus_agree x ts hex hall]
      have hplhs : p.lhs = x := by
        rcases hex with ⟨r, hr⟩
        have h := (hwt r).root_typeNode
        rw [hr] at h
        exact h
      subst hplhs
      rcases isWellTypedExtTree_cases (hwt i) with hbud | ⟨q, cs, hti, _, hcs⟩
      · rw [hbud]
        exact TreeCompat.bud_left rfl
      · have hqp : q = p := by
          rcases hall i with h1 | h2
          · rw [hti, LTree.root_node] at h1; exact ExtProd.prod.inj h1
          · rw [hti, LTree.root_node] at h2; simp at h2
        subst hqp
        have hwt_res := kAryTreeConsensus_wellTyped hwt
        rw [kAryTreeConsensus_agree q.lhs ts hex hall] at hwt_res
        rcases isWellTypedExtTree_cases hwt_res with hbud_res | ⟨p', cs', hEq_res, _, hcs_res⟩
        · cases hbud_res
        · cases hEq_res
          rw [hti]
          refine (treeCompat_prod_iff hcs hcs_res).mpr fun j hj₁ hj₂ ↦ ?_
          have hj_rhs : j < q.rhs.length := by simpa using hj₂
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hlt : (∑ r : Fin k, (childFamily q ts ⟨j, hj_rhs⟩ r).nonBudCount) < n := by
            rw [← hn]
            exact sum_nonBudCount_childFamily_lt q ts ⟨j, hj_rhs⟩ i ⟨q, cs, hti⟩
          have hrec := ih _ hlt (childFamily_wellTyped hwt hall ⟨j, hj_rhs⟩) rfl
          have hcf : childFamily q ts ⟨j, hj_rhs⟩ i = cs[j] := by
            simp [childFamily, hti, List.getElem?_eq_getElem hj₁]
          rwa [hcf] at hrec
    · rw [kAryTreeConsensus]
      simp only [hcond, ↓reduceDIte]
      exact TreeCompat.bud_right (hwt i).root_typeNode

/-- `k`-ary tree consensus is invariant under any permutation of the `k` input trees. -/
public theorem kAryTreeConsensus_perm {S : Type u} {k : ℕ} (x : S)
    (ts : Fin k → LTree (ExtProd S)) (e : Fin k ≃ Fin k) :
    kAryTreeConsensus x (ts ∘ e) = kAryTreeConsensus x ts := by
  induction hn : (∑ i : Fin k, (ts i).nonBudCount) using Nat.strong_induction_on
      generalizing x ts with
  | ind n ih =>
    by_cases hcond : ∃ p : Production S,
        (∃ i : Fin k, (ts i).root = .prod p) ∧
        (∀ i : Fin k, (ts i).root = .prod p ∨ (ts i).root.isBud = true)
    · rcases hcond with ⟨p, ⟨i₀, hi₀⟩, hall⟩
      have hex' : ∃ i : Fin k, ((ts ∘ e) i).root = .prod p :=
        ⟨e.symm i₀, by simp [hi₀]⟩
      have hall' : ∀ i : Fin k, ((ts ∘ e) i).root = .prod p ∨ ((ts ∘ e) i).root.isBud = true :=
        fun i ↦ hall (e i)
      rw [kAryTreeConsensus_agree x (ts ∘ e) hex' hall',
        kAryTreeConsensus_agree x ts ⟨i₀, hi₀⟩ hall]
      congr 1
      refine List.map_congr_left fun m _ ↦ ?_
      have hlt : (∑ i : Fin k, (childFamily p ts m i).nonBudCount) < n := by
        rw [← hn]
        cases hti₀ : ts i₀ with
        | node lbl cs =>
          rw [hti₀, LTree.root_node] at hi₀
          subst hi₀
          exact sum_nonBudCount_childFamily_lt p ts m i₀ ⟨p, cs, hti₀⟩
      have hcf : childFamily p (ts ∘ e) m = (childFamily p ts m) ∘ e := by
        funext i
        rfl
      rw [hcf]
      exact ih _ hlt p.rhs[m.val] (childFamily p ts m) rfl
    · have hcond' : ¬ ∃ p : Production S,
          (∃ i : Fin k, (ts (e i)).root = .prod p) ∧
          (∀ i : Fin k, (ts (e i)).root = .prod p ∨ (ts (e i)).root.isBud = true) := by
        rintro ⟨p, ⟨i, hi⟩, hall⟩
        refine hcond ⟨p, ⟨e i, hi⟩, fun j ↦ ?_⟩
        simpa using hall (e.symm j)
      rw [kAryTreeConsensus, kAryTreeConsensus]
      simp only [Function.comp_apply, hcond, hcond', ↓reduceDIte]

private theorem kAryTreeConsensus_two_bud_left {S : Type u} {x : S}
    {t : LTree (ExtProd S)} (ht : IsWellTypedExtTree x t) :
    kAryTreeConsensus x ![budTree x, t] = t := by
  induction t using LTree.recOn' generalizing x with
  | hnode e cs ih =>
    rcases isWellTypedExtTree_cases ht with hbud | ⟨p, cs', hEq, hp, hcs⟩
    · rw [hbud]
      exact kAryTreeConsensus_all_bud x ![budTree x, budTree x] (fun i ↦ by fin_cases i <;> rfl)
    · cases hEq
      subst hp
      rw [kAryTreeConsensus_agree p.lhs ![budTree p.lhs, .node (.prod p) cs] (p := p)
        ⟨1, rfl⟩ (fun i ↦ by fin_cases i <;> simp)]
      congr 1
      have hlen := hcs.length_eq
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      have hi_rhs : i < p.rhs.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hcf : childFamily p ![budTree p.lhs, .node (.prod p) cs] ⟨i, hi_rhs⟩ =
          ![budTree p.rhs[i], cs[i]] := by
        funext j
        fin_cases j
        · rfl
        · simp [childFamily, List.getElem?_eq_getElem hi₂]
      rw [hcf]
      exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i hi_rhs hi₂)

private theorem kAryTreeConsensus_two_bud_right {S : Type u} {x : S}
    {t : LTree (ExtProd S)} (ht : IsWellTypedExtTree x t) :
    kAryTreeConsensus x ![t, budTree x] = t := by
  let swap : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hcomp : ![budTree x, t] ∘ swap = ![t, budTree x] := by
    funext i
    fin_cases i <;> rfl
  rw [← hcomp, kAryTreeConsensus_perm, kAryTreeConsensus_two_bud_left ht]

/-- For `k = 2`, `kAryTreeConsensus` agrees identically with `binaryTreeConsensus` on well-typed
extended ASTs. -/
public theorem kAryTreeConsensus_two_eq_binary {S : Type u} [DecidableEq S] {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₁ : IsWellTypedExtTree x t₁) (ht₂ : IsWellTypedExtTree x t₂) :
    kAryTreeConsensus x ![t₁, t₂] = binaryTreeConsensus t₁ t₂ := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e₁ cs₁ ih =>
    rcases isWellTypedExtTree_cases ht₁ with hbud | ⟨p₁, cs₁', hEq, hp₁, hcs₁⟩
    · rw [hbud, binaryTreeConsensus_bud_left, kAryTreeConsensus_two_bud_left ht₂]
    · cases hEq
      subst hp₁
      rcases isWellTypedExtTree_cases ht₂ with rfl | ⟨p₂, cs₂, rfl, hp₂, hcs₂⟩
      · rw [binaryTreeConsensus_bud_right (.prod hcs₁),
          kAryTreeConsensus_two_bud_right (.prod hcs₁)]
      · rw [binaryTreeConsensus_prod]
        split_ifs with hp
        · subst hp
          rw [kAryTreeConsensus_agree p₁.lhs ![.node (.prod p₁) cs₁, .node (.prod p₁) cs₂] (p := p₁)
            ⟨0, rfl⟩ (fun i ↦ by fin_cases i <;> simp)]
          congr 1
          have hlen₁ := hcs₁.length_eq
          have hlen₂ := hcs₂.length_eq
          refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
          have hi_rhs : i < p₁.rhs.length := by simpa using hi₁
          have hi_c₁ : i < cs₁.length := by omega
          have hi_c₂ : i < cs₂.length := by omega
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_zipWith]
          have hcf : childFamily p₁ ![.node (.prod p₁) cs₁, .node (.prod p₁) cs₂] ⟨i, hi_rhs⟩ =
              ![cs₁[i], cs₂[i]] := by
            funext j
            fin_cases j <;> simp [childFamily, List.getElem?_eq_getElem hi_c₁,
              List.getElem?_eq_getElem hi_c₂]
          rw [hcf]
          exact ih cs₁[i] (List.getElem_mem hi_c₁)
            ((List.forall₂_iff_get.mp hcs₁).2 i hi_rhs hi_c₁)
            ((List.forall₂_iff_get.mp hcs₂).2 i hi_rhs hi_c₂)
        · exact kAryTreeConsensus_conflict p₁.lhs ![.node (.prod p₁) cs₁, .node (.prod p₂) cs₂]
            (i := 0) (j := 1) rfl rfl hp

end Papers.arxiv_2009_00867
