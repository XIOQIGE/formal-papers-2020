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

public import Mathlib.Data.Finset.Basic
public import Mathlib.SetTheory.Descriptive.Tree
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions: Abstract Grammars, Indexed Trees, ASTs, Buds, and Views

Formalizes Section 2 of *Tree Automata for Extracting Consensus from Partial Replicas of a
Structured Document* (`arXiv:2009.00867`, `paper.md`):

- **Definition 1** (`paper.md:84`): Abstract context-free grammars `AbstractCFG` and productions
  `Production`.
- **Definition 2** (`paper.md:88`): Ordered labelled trees `LTree` ($a[t_1, \dots, t_n]$) with
  1-based Dewey addressing (`LTree.labelAt`, `LTree.dom`, `LTree.domTree : Descriptive.tree ℕ`)
  and equivalence `ltreeEquivIndexedTree` with finite prefix-closed partial maps `IndexedTree`.
- **Derivation trees & Definition 3** (`paper.md:90-106`): `IsDerivationTree`, `Conforms`,
  `IsAST`, and the canonical bijection `astEquivDerivationTree`.
- **Extended grammar with buds & update prefix order** (`paper.md:108, 165`): `ExtProd`,
  `IsWellTypedExtTree`, `IsExtAST`, `TreePrefix` ($\le$), `StrictTreePrefix` ($<$), and
  minimal-disagreement address extraction.
- **Views, projection, and reverse projection** (`paper.md:153-173`): `projectDerivTree`,
  `projectAST`, and `reverseProjection`.
-/

public section

namespace Papers.arxiv_2009_00867

universe u v

/-! ### Definition 1: Abstract Context-Free Grammars -/

/-- A grammar production `P : lhs → rhs` over a sort alphabet `S` (`paper.md:84`, Def. 1). -/
@[ext]
public structure Production (S : Type u) where
  /-- Left-hand side sort `X_{P(0)}`. -/
  lhs : S
  /-- Right-hand side sequence of sorts `[X_{P(1)}, ..., X_{P(n)}]`. -/
  rhs : List S
  deriving DecidableEq, Repr

/-- The arity `|P|` of a production `P`, i.e., the length of its right-hand side (`paper.md:84`). -/
@[expose]
public def Production.arity {S : Type u} (p : Production S) : ℕ :=
  p.rhs.length

/-- Predicate stating that `p` is an `x`-production, having left-hand side `x` (`paper.md:84`). -/
@[expose]
public def Production.IsFor {S : Type u} (p : Production S) (x : S) : Prop :=
  p.lhs = x

/-- An abstract context-free grammar `𝔾 = (S, 𝒫, A)` (`paper.md:84`, Def. 1).
The sort alphabet `S` is carried as a type parameter; finiteness of `S` is added via `[Fintype S]`
when required. -/
@[ext]
public structure AbstractCFG (S : Type u) where
  /-- Distinguished axiom sort `A ∈ S`. -/
  axiomSym : S
  /-- Finite set of productions `𝒫 ⊆ S × S*`. -/
  productions : Finset (Production S)

/-! ### Definition 2: Ordered Labelled Trees and Dewey Addressing -/

/-- A finite ordered rooted tree with node labels in `α`, corresponding to the constructor form
`a[t₁, ..., tₙ]` of Definition 2 (`paper.md:88`). -/
public inductive LTree (α : Type u) : Type u
  | node (label : α) (children : List (LTree α)) : LTree α

/-- Root label of a tree (`t(ε)`). -/
@[expose]
public def LTree.root {α : Type u} : LTree α → α
  | .node a _ => a

/-- List of immediate subtrees of a tree. -/
@[expose]
public def LTree.children {α : Type u} : LTree α → List (LTree α)
  | .node _ cs => cs

@[simp]
public theorem LTree.root_node {α : Type u} (a : α) (cs : List (LTree α)) :
    (LTree.node a cs).root = a := rfl

@[simp]
public theorem LTree.children_node {α : Type u} (a : α) (cs : List (LTree α)) :
    (LTree.node a cs).children = cs := rfl

mutual
  /-- Computable decidable equality on `LTree α`. -/
  @[expose]
  public def decEqLTree {α : Type u} [DecidableEq α] :
      (t₁ t₂ : LTree α) → Decidable (t₁ = t₂)
    | .node a₁ cs₁, .node a₂ cs₂ =>
      if ha : a₁ = a₂ then
        match decEqLTreeList cs₁ cs₂ with
        | isTrue hcs => isTrue (by subst ha; subst hcs; rfl)
        | isFalse hcs => isFalse (fun h ↦ hcs (by cases h; rfl))
      else
        isFalse (fun h ↦ ha (by cases h; rfl))

  /-- Computable decidable equality on `List (LTree α)`. -/
  @[expose]
  public def decEqLTreeList {α : Type u} [DecidableEq α] :
      (l₁ l₂ : List (LTree α)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], a :: l => isFalse (List.cons_ne_nil a l).symm
    | a :: l, [] => isFalse (List.cons_ne_nil a l)
    | t₁ :: l₁, t₂ :: l₂ =>
      match decEqLTree t₁ t₂ with
      | isTrue ht =>
        match decEqLTreeList l₁ l₂ with
        | isTrue hl => isTrue (by subst ht; subst hl; rfl)
        | isFalse hl => isFalse (fun h ↦ hl (by cases h; rfl))
      | isFalse ht => isFalse (fun h ↦ ht (by cases h; rfl))
end

public instance instDecidableEqLTree {α : Type u} [DecidableEq α] : DecidableEq (LTree α) :=
  decEqLTree

/-- Number of nodes in a tree. -/
@[expose]
public def LTree.size {α : Type u} : LTree α → ℕ
  | .node _ cs => 1 + sizeList cs
where
  /-- Sum of node counts over a list of trees. -/
  sizeList : List (LTree α) → ℕ
    | [] => 0
    | t :: ts => t.size + sizeList ts

/-- Node count of a list of trees equals the sum of individual node counts. -/
public theorem LTree.sizeList_eq_sum {α : Type u} (cs : List (LTree α)) :
    LTree.size.sizeList cs = (cs.map LTree.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [LTree.size.sizeList, ih]

/-- Every tree has at least one node. -/
public theorem LTree.size_pos {α : Type u} (t : LTree α) : 0 < t.size := by
  cases t
  simp [LTree.size]

/-- Functorial label map on `LTree`. -/
@[expose]
public def LTree.map {α : Type u} {β : Type v} (f : α → β) : LTree α → LTree β
  | .node a cs => .node (f a) (mapList f cs)
where
  /-- Map over a list of subtrees. -/
  mapList (f : α → β) : List (LTree α) → List (LTree β)
    | [] => []
    | t :: ts => t.map f :: mapList f ts

/-- `LTree.map.mapList` agrees with `List.map (LTree.map f)`. -/
@[simp]
public theorem LTree.mapList_eq {α : Type u} {β : Type v} (f : α → β) (cs : List (LTree α)) :
    LTree.map.mapList f cs = cs.map (LTree.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [LTree.map.mapList, ih]

/-- Equation lemma for `LTree.map` on `node`. -/
@[simp]
public theorem LTree.map_node {α : Type u} {β : Type v} (f : α → β) (a : α)
    (cs : List (LTree α)) :
    (LTree.node a cs).map f = .node (f a) (cs.map (LTree.map f)) := by
  simp [LTree.map]

/-- Root label after mapping labels. -/
@[simp]
public theorem LTree.root_map {α : Type u} {β : Type v} (f : α → β) (t : LTree α) :
    (t.map f).root = f t.root := by
  cases t; rfl

/-- Custom structural induction principle for `LTree`. -/
public theorem LTree.recOn' {α : Type u} {motive : LTree α → Prop}
    (hnode : ∀ a cs, (∀ c ∈ cs, motive c) → motive (.node a cs)) :
    ∀ t, motive t
  | .node a cs => hnode a cs (fun c hc ↦
      have : sizeOf c < sizeOf (LTree.node a cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]
        omega
      LTree.recOn' hnode c)
termination_by t => sizeOf t

private theorem list_map_eq_self_of_forall {α : Type u} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]

/-- Mapping the identity function fixes every tree. -/
@[simp]
public theorem LTree.map_id {α : Type u} (t : LTree α) : t.map id = t := by
  induction t using LTree.recOn' with
  | hnode a cs ih =>
    simp only [LTree.map_node, id_eq]
    congr 1
    exact list_map_eq_self_of_forall ih

/-- Composition law for `LTree.map`. -/
public theorem LTree.map_comp {α : Type u} {β : Type v} {γ : Type*} (g : β → γ) (f : α → β)
    (t : LTree α) : (t.map f).map g = t.map (g ∘ f) := by
  induction t using LTree.recOn' with
  | hnode a cs ih =>
    simp only [LTree.map_node, Function.comp_apply, List.map_map]
    congr 1
    exact List.map_congr_left fun c hc ↦ ih c hc

/-- Subtree at a 1-based Dewey address `w : List ℕ` (`paper.md:88`, Def. 2). -/
@[expose]
public def LTree.subtreeAt {α : Type u} : LTree α → List ℕ → Option (LTree α)
  | t, [] => some t
  | .node _ _, 0 :: _ => none
  | .node _ cs, (i + 1) :: u =>
    match cs[i]? with
    | some c => c.subtreeAt u
    | none => none

/-- Node label at a 1-based Dewey address `w : List ℕ` (`paper.md:88`, Def. 2). -/
@[expose]
public def LTree.labelAt {α : Type u} (t : LTree α) (w : List ℕ) : Option α :=
  (t.subtreeAt w).map LTree.root

@[simp]
public theorem LTree.subtreeAt_nil {α : Type u} (t : LTree α) :
    t.subtreeAt [] = some t := rfl

@[simp]
public theorem LTree.labelAt_nil {α : Type u} (t : LTree α) :
    t.labelAt [] = some t.root := rfl

@[simp]
public theorem LTree.subtreeAt_zero {α : Type u} (a : α) (cs : List (LTree α)) (u : List ℕ) :
    (LTree.node a cs).subtreeAt (0 :: u) = none := rfl

@[simp]
public theorem LTree.labelAt_zero {α : Type u} (a : α) (cs : List (LTree α)) (u : List ℕ) :
    (LTree.node a cs).labelAt (0 :: u) = none := rfl

/-- Equation lemma for `subtreeAt` on a positive child index `i + 1`. -/
public theorem LTree.subtreeAt_succ {α : Type u} (a : α) (cs : List (LTree α)) (i : ℕ)
    (u : List ℕ) :
    (LTree.node a cs).subtreeAt ((i + 1) :: u) = (cs[i]?).bind (fun c ↦ c.subtreeAt u) := by
  cases h : cs[i]? <;> simp [LTree.subtreeAt, h]

/-- Equation lemma for `labelAt` on a positive child index `i + 1`. -/
public theorem LTree.labelAt_succ {α : Type u} (a : α) (cs : List (LTree α)) (i : ℕ)
    (u : List ℕ) :
    (LTree.node a cs).labelAt ((i + 1) :: u) = (cs[i]?).bind (fun c ↦ c.labelAt u) := by
  cases h : cs[i]? <;> simp [LTree.labelAt, LTree.subtreeAt, h]

/-- `subtreeAt` along a concatenated address `u ++ v`. -/
public theorem LTree.subtreeAt_append {α : Type u} (t : LTree α) (u v : List ℕ) :
    t.subtreeAt (u ++ v) = (t.subtreeAt u).bind (fun s ↦ s.subtreeAt v) := by
  induction u generalizing t with
  | nil => simp
  | cons k u ih =>
    cases t with
    | node a cs =>
      cases k with
      | zero => simp
      | succ i =>
        simp only [List.cons_append, LTree.subtreeAt_succ]
        cases h : cs[i]? with
        | none => rfl
        | some c => exact ih c

/-- `labelAt` along a concatenated address `u ++ v`. -/
public theorem LTree.labelAt_append {α : Type u} (t : LTree α) (u v : List ℕ) :
    t.labelAt (u ++ v) = (t.subtreeAt u).bind (fun s ↦ s.labelAt v) := by
  rw [LTree.labelAt, LTree.subtreeAt_append]
  cases t.subtreeAt u <;> rfl

/-- Domain `Dom(t) ⊆ ℕ*` of a labelled tree (`paper.md:88`, Def. 2). -/
public def LTree.dom {α : Type u} (t : LTree α) : Set (List ℕ) :=
  { w | (t.labelAt w).isSome }

/-- Membership in `t.dom` means `t.labelAt w` is `some`. -/
public theorem LTree.mem_dom_iff {α : Type u} (t : LTree α) (w : List ℕ) :
    w ∈ t.dom ↔ (t.labelAt w).isSome := Iff.rfl

/-- Membership in `t.dom` is equivalent to `t.subtreeAt w` being `some`. -/
public theorem LTree.mem_dom_iff_subtreeAt {α : Type u} (t : LTree α) (w : List ℕ) :
    w ∈ t.dom ↔ (t.subtreeAt w).isSome := by
  simp [LTree.mem_dom_iff, LTree.labelAt]

/-- The root address `[]` (`ε`) belongs to the domain of every tree. -/
@[simp]
public theorem LTree.nil_mem_dom {α : Type u} (t : LTree α) : [] ∈ t.dom := by
  simp [LTree.mem_dom_iff]

/-- The domain of a tree is prefix-closed (`paper.md:88`, Def. 2). -/
public theorem LTree.dom_prefix_closed {α : Type u} (t : LTree α) {u v : List ℕ}
    (huv : u <+: v) (hv : v ∈ t.dom) : u ∈ t.dom := by
  rcases huv with ⟨w, rfl⟩
  rw [LTree.mem_dom_iff_subtreeAt, LTree.subtreeAt_append] at hv
  rw [LTree.mem_dom_iff_subtreeAt]
  cases hu : t.subtreeAt u with
  | none => simp [hu] at hv
  | some s => simp

/-- The domain of `t` viewed as a canonical Mathlib `Descriptive.tree ℕ`. -/
public def LTree.domTree {α : Type u} (t : LTree α) : Descriptive.tree ℕ :=
  ⟨t.dom, fun _ y hxy ↦ t.dom_prefix_closed ⟨[y], rfl⟩ hxy⟩

@[simp]
public theorem LTree.mem_domTree {α : Type u} (t : LTree α) (w : List ℕ) :
    w ∈ t.domTree ↔ w ∈ t.dom := Iff.rfl

/-- Characterization of child addresses of any node `u ∈ t.dom`: the valid child indices form
the integer interval `1 ≤ i ≤ s.children.length` (`paper.md:88`, Def. 2). -/
public theorem LTree.child_mem_dom_iff {α : Type u} (t : LTree α) {u : List ℕ}
    {s : LTree α} (hs : t.subtreeAt u = some s) (i : ℕ) :
    u ++ [i] ∈ t.dom ↔ 1 ≤ i ∧ i ≤ s.children.length := by
  rw [LTree.mem_dom_iff_subtreeAt, LTree.subtreeAt_append, hs]
  cases s with
  | node a cs =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [Option.bind_some, LTree.subtreeAt_succ, LTree.children_node]
      constructor
      · intro h
        cases hc : cs[k]? with
        | none => simp [hc] at h
        | some c =>
          have hlt : k < cs.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
          omega
      · intro ⟨_, hle⟩
        have hlt : k < cs.length := by omega
        simp [List.getElem?_eq_getElem hlt]

/-- Explicit finite list of all Dewey addresses in `t`. -/
private def LTree.domList {α : Type u} : LTree α → List (List ℕ)
  | .node _ cs => [] :: go 1 cs
where
  go (idx : ℕ) : List (LTree α) → List (List ℕ)
    | [] => []
    | c :: cs => (c.domList.map (idx :: ·)) ++ go (idx + 1) cs

private theorem LTree.mem_domList_go_iff {α : Type u} (idx : ℕ) (cs : List (LTree α))
    (w : List ℕ) :
    w ∈ LTree.domList.go idx cs ↔
      ∃ k u, w = (idx + k) :: u ∧ ∃ c, cs[k]? = some c ∧ u ∈ c.domList := by
  induction cs generalizing idx with
  | nil => simp [LTree.domList.go]
  | cons c cs ih =>
    simp only [LTree.domList.go, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨k, u, rfl, c', hc', hu'⟩)
      · exact ⟨0, u, by simp, c, rfl, hu⟩
      · exact ⟨k + 1, u, by congr 1; omega, c', hc', hu'⟩
    · rintro ⟨k, u, rfl, c', hc', hu'⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        exact Or.inl ⟨u, hu', by simp⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hc'
        exact Or.inr ⟨k, u, by congr 1; omega, c', hc', hu'⟩

private theorem LTree.mem_domList_iff {α : Type u} (t : LTree α) (w : List ℕ) :
    w ∈ t.domList ↔ w ∈ t.dom := by
  induction t using LTree.recOn' generalizing w with
  | hnode a cs ih =>
    cases w with
    | nil => simp [LTree.domList]
    | cons k u =>
      simp only [LTree.domList, List.mem_cons, reduceCtorEq, false_or,
        LTree.mem_domList_go_iff]
      cases k with
      | zero =>
        simp only [LTree.mem_dom_iff, LTree.labelAt_zero, Option.isSome_none, Bool.false_eq_true,
          iff_false, not_exists, not_and]
        intro j v h
        have h0 : 0 = 1 + j := (List.cons.inj h).1
        omega
      | succ i =>
        rw [LTree.mem_dom_iff_subtreeAt, LTree.subtreeAt_succ]
        constructor
        · rintro ⟨j, v, hEq, c, hc, hv⟩
          have hj : i = j := by
            have := (List.cons.inj hEq).1
            omega
          have hv' : u = v := (List.cons.inj hEq).2
          subst hj; subst hv'
          rw [hc]
          have hmem : c ∈ cs := List.mem_of_getElem? hc
          exact (LTree.mem_dom_iff_subtreeAt c u).mp ((ih c hmem u).mp hv)
        · intro h
          cases hc : cs[i]? with
          | none => simp [hc] at h
          | some c =>
            simp only [hc, Option.bind_some] at h
            have hmem : c ∈ cs := List.mem_of_getElem? hc
            refine ⟨i, u, by congr 1; omega, c, hc, (ih c hmem u).mpr ?_⟩
            exact (LTree.mem_dom_iff_subtreeAt c u).mpr h

/-- Every finite tree `LTree α` has finite domain. -/
public theorem LTree.dom_finite {α : Type u} (t : LTree α) : t.dom.Finite := by
  have h : t.dom = { w | w ∈ t.domList } := Set.ext fun w ↦ (t.mem_domList_iff w).symm
  rw [h]
  exact t.domList.finite_toSet

/-- Extensionality for `LTree`: two trees with identical Dewey-address labellings are equal. -/
public theorem LTree.ext_labelAt {α : Type u} {t₁ t₂ : LTree α}
    (h : ∀ w, t₁.labelAt w = t₂.labelAt w) : t₁ = t₂ := by
  induction t₁ using LTree.recOn' generalizing t₂ with
  | hnode a₁ cs₁ ih =>
    cases t₂ with
    | node a₂ cs₂ =>
      have ha : a₁ = a₂ := Option.some.inj (h [])
      subst ha
      congr 1
      have hlen : cs₁.length = cs₂.length := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := h [cs₁.length + 1]
          rw [LTree.labelAt_succ, LTree.labelAt_succ] at h1
          rw [List.getElem?_eq_none (le_refl _), List.getElem?_eq_getElem hlt] at h1
          simp at h1
        · have h1 := h [cs₂.length + 1]
          rw [LTree.labelAt_succ, LTree.labelAt_succ] at h1
          rw [List.getElem?_eq_getElem hgt, List.getElem?_eq_none (le_refl _)] at h1
          simp at h1
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      apply ih cs₁[i] (List.getElem_mem hi₁)
      intro u
      have hiu := h ((i + 1) :: u)
      rw [LTree.labelAt_succ, LTree.labelAt_succ,
        List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hiu
      simpa using hiu

/-- Direct partial-map formulation of a finite indexed tree (`paper.md:88`, Def. 2): a partial map
`ℕ* ⇀ α` with finite prefix-closed domain containing `ε` and contiguous 1-based child intervals
`[1, ..., n]` (`n ≥ 0`, allowing leaves `n = 0`). -/
@[ext]
public structure IndexedTree (α : Type u) where
  /-- Partial labelling `t : ℕ* ⇀ α`. -/
  val : List ℕ → Option α
  /-- Finiteness of `Dom(t)`. -/
  finite_dom : { w | (val w).isSome }.Finite
  /-- Root `ε` belongs to `Dom(t)`. -/
  root_mem : (val []).isSome
  /-- Prefix-closure of `Dom(t)`. -/
  prefix_closed : ∀ {u v : List ℕ}, u <+: v → (val v).isSome → (val u).isSome
  /-- Contiguous 1-based child index intervals `[1, ..., n]` for each node `u ∈ Dom(t)`. -/
  children_interval : ∀ u, (val u).isSome →
    ∃ n : ℕ, ∀ i : ℕ, (val (u ++ [i])).isSome ↔ 1 ≤ i ∧ i ≤ n

/-- Convert an inductive `LTree α` to an `IndexedTree α`. -/
public def LTree.toIndexedTree {α : Type u} (t : LTree α) : IndexedTree α where
  val := t.labelAt
  finite_dom := t.dom_finite
  root_mem := t.nil_mem_dom
  prefix_closed huv hv := t.dom_prefix_closed huv hv
  children_interval u hu := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((t.mem_dom_iff_subtreeAt u).mp hu)
    exact ⟨s.children.length, fun i ↦ t.child_mem_dom_iff hs i⟩

/-- Subtree restriction of an `IndexedTree` at a valid address `u`. -/
private noncomputable def IndexedTree.subAt {α : Type u} (t : IndexedTree α) (u : List ℕ)
    (hu : (t.val u).isSome) : IndexedTree α where
  val w := t.val (u ++ w)
  finite_dom := by
    refine t.finite_dom.preimage (f := fun w ↦ u ++ w) ?_
    intro a _ b _ hab
    exact List.append_cancel_left hab
  root_mem := by simpa using hu
  prefix_closed hvw hv := by
    rcases hvw with ⟨r, rfl⟩
    exact t.prefix_closed ⟨r, List.append_assoc u _ r⟩ hv
  children_interval w hw := by
    simpa [List.append_assoc] using t.children_interval (u ++ w) hw

private theorem IndexedTree.subAt_card_lt {α : Type u} (t : IndexedTree α) {i : ℕ}
    (hi : (t.val [i]).isSome) :
    (t.subAt [i] hi).finite_dom.toFinset.card < t.finite_dom.toFinset.card := by
  have hsub : (t.subAt [i] hi).finite_dom.toFinset.image (fun w ↦ i :: w) ⊂
      t.finite_dom.toFinset := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨w, hw, rfl⟩
      rw [Set.Finite.mem_toFinset] at hw ⊢
      exact hw
    · intro hEq
      have hnil : [] ∈ t.finite_dom.toFinset := (Set.Finite.mem_toFinset _).mpr t.root_mem
      rw [← hEq, Finset.mem_image] at hnil
      rcases hnil with ⟨w, _, hw⟩
      exact List.cons_ne_nil i w hw
  have hinj : Function.Injective (fun w : List ℕ ↦ i :: w) := fun _ _ h ↦ (List.cons.inj h).2
  calc
    (t.subAt [i] hi).finite_dom.toFinset.card
        = ((t.subAt [i] hi).finite_dom.toFinset.image (fun w ↦ i :: w)).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ < t.finite_dom.toFinset.card := Finset.card_lt_card hsub

/-- Convert an `IndexedTree α` back into an inductive `LTree α`. -/
public noncomputable def IndexedTree.toLTree {α : Type u} (t : IndexedTree α) : LTree α :=
  let a := (t.val []).get t.root_mem
  let n := Classical.choose (t.children_interval [] t.root_mem)
  let hn := Classical.choose_spec (t.children_interval [] t.root_mem)
  let cs : List (LTree α) := (List.finRange n).map fun (j : Fin n) ↦
    have hj : (t.val [j.val + 1]).isSome := (hn (j.val + 1)).mpr ⟨by omega, j.isLt⟩
    have hcard : (t.subAt [j.val + 1] hj).finite_dom.toFinset.card < t.finite_dom.toFinset.card :=
      t.subAt_card_lt hj
    (t.subAt [j.val + 1] hj).toLTree
  .node a cs
termination_by t.finite_dom.toFinset.card

private theorem IndexedTree.labelAt_toLTree {α : Type u} (t : IndexedTree α) (w : List ℕ) :
    t.toLTree.labelAt w = t.val w := by
  induction hn : t.finite_dom.toFinset.card using Nat.strong_induction_on generalizing t w with
  | ind card ih =>
    rw [IndexedTree.toLTree]
    dsimp only
    cases w with
    | nil =>
      simp only [LTree.labelAt_nil, LTree.root_node, Option.some_get]
    | cons k u =>
      cases k with
      | zero =>
        simp only [LTree.labelAt_zero]
        symm
        by_contra hne
        have hsome : (t.val (0 :: u)).isSome := Option.isSome_iff_ne_none.mpr hne
        have h0 : (t.val [0]).isSome := t.prefix_closed ⟨u, rfl⟩ hsome
        have hspec := Classical.choose_spec (t.children_interval [] t.root_mem) 0
        have h1 : 1 ≤ 0 := (hspec.mp (by simpa using h0)).1
        omega
      | succ i =>
        rw [LTree.labelAt_succ]
        set m := Classical.choose (t.children_interval [] t.root_mem)
        have hm := Classical.choose_spec (t.children_interval [] t.root_mem)
        by_cases hilt : i < m
        · have hi1 : (t.val [i + 1]).isSome := (hm (i + 1)).mpr ⟨by omega, hilt⟩
          have hget : ((List.finRange m).map fun (j : Fin m) ↦
              (t.subAt [j.val + 1] ((hm (j.val + 1)).mpr ⟨by omega, j.isLt⟩)).toLTree)[i]? =
              some (t.subAt [i + 1] hi1).toLTree := by
            rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [hilt])]
            simp
          rw [hget, Option.bind_some]
          have hlt_card : (t.subAt [i + 1] hi1).finite_dom.toFinset.card < card := by
            rw [← hn]; exact t.subAt_card_lt hi1
          exact ih _ hlt_card (t.subAt [i + 1] hi1) u rfl
        · have hnone : ((List.finRange m).map fun (j : Fin m) ↦
              (t.subAt [j.val + 1] ((hm (j.val + 1)).mpr ⟨by omega, j.isLt⟩)).toLTree)[i]? =
              none := by
            rw [List.getElem?_eq_none]
            simp [Nat.le_of_not_lt hilt]
          rw [hnone, Option.bind_none]
          symm
          by_contra hne
          have hsome : (t.val ((i + 1) :: u)).isSome := Option.isSome_iff_ne_none.mpr hne
          have hi1 : (t.val [i + 1]).isSome := t.prefix_closed ⟨u, rfl⟩ hsome
          have hle : i + 1 ≤ m := ((hm (i + 1)).mp (by simpa using hi1)).2
          omega

/-- Canonical equivalence between constructor-form ordered trees `LTree α` and Definition 2's
partial-map indexed trees `IndexedTree α` (`paper.md:88`). -/
public noncomputable def ltreeEquivIndexedTree (α : Type u) : LTree α ≃ IndexedTree α where
  toFun := LTree.toIndexedTree
  invFun := IndexedTree.toLTree
  left_inv t := LTree.ext_labelAt fun w ↦ IndexedTree.labelAt_toLTree t.toIndexedTree w
  right_inv t := IndexedTree.ext (funext fun w ↦ IndexedTree.labelAt_toLTree t w)

/-! ### Derivation Trees and Definition 3: Abstract Syntax Trees -/

/-- `IsDerivationTree G x t` holds when `t` is a derivation tree of `G` rooted at sort `x`
(`paper.md:90-101`, written `t ∈ ℒ(𝔾, x)`). -/
public inductive IsDerivationTree {S : Type u} (G : AbstractCFG S) : S → LTree S → Prop
  | node {x : S} {cs : List (LTree S)}
      (hmem : Production.mk x (cs.map LTree.root) ∈ G.productions)
      (hcs : ∀ c ∈ cs, IsDerivationTree G c.root c) :
      IsDerivationTree G x (.node x cs)

/-- A document `t` conforms to grammar `G` (`t ∴ 𝔾` or `t ∈ ℒ(𝔾, A)`, `paper.md:101`). -/
public def Conforms {S : Type u} (G : AbstractCFG S) (t : LTree S) : Prop :=
  IsDerivationTree G G.axiomSym t

/-- Every derivation tree of sort `x` has root label `x`. -/
public theorem IsDerivationTree.root_eq {S : Type u} {G : AbstractCFG S} {x : S} {t : LTree S}
    (ht : IsDerivationTree G x t) : t.root = x := by
  cases ht; rfl

/-- `IsAST G x t` holds when `t ∈ AST(𝔾, x)` is an abstract syntax tree of `G` for sort `x`
(`paper.md:105`, Def. 3). -/
public inductive IsAST {S : Type u} (G : AbstractCFG S) : S → LTree (Production S) → Prop
  | node {p : Production S} {cs : List (LTree (Production S))}
      (hp : p ∈ G.productions)
      (hcs : List.Forall₂ (IsAST G) p.rhs cs) :
      IsAST G p.lhs (.node p cs)

/-- Every AST of sort `x` has root production of left-hand side `x`. -/
public theorem IsAST.root_lhs_eq {S : Type u} {G : AbstractCFG S} {x : S}
    {t : LTree (Production S)} (ht : IsAST G x t) : t.root.lhs = x := by
  cases ht; rfl

/-- Project an AST to its derivation tree by replacing each production label with its LHS sort. -/
@[expose]
public def astToDerivTree {S : Type u} (t : LTree (Production S)) : LTree S :=
  t.map Production.lhs

/-- Reconstruct an AST from a derivation tree by labelling each node with the production
`(node sort, child root sorts)`. -/
@[expose]
public def derivTreeToAST {S : Type u} : LTree S → LTree (Production S)
  | .node x cs => .node ⟨x, cs.map LTree.root⟩ (mapAux cs)
where
  /-- Map `derivTreeToAST` over children. -/
  mapAux : List (LTree S) → List (LTree (Production S))
    | [] => []
    | c :: cs => derivTreeToAST c :: mapAux cs

@[simp]
private theorem derivTreeToAST_mapAux_eq {S : Type u} (cs : List (LTree S)) :
    derivTreeToAST.mapAux cs = cs.map derivTreeToAST := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [derivTreeToAST.mapAux, ih]

/-- Equation lemma for `derivTreeToAST`. -/
@[simp]
public theorem derivTreeToAST_node {S : Type u} (x : S) (cs : List (LTree S)) :
    derivTreeToAST (.node x cs) = .node ⟨x, cs.map LTree.root⟩ (cs.map derivTreeToAST) := by
  simp [derivTreeToAST]

private theorem map_root_astToDerivTree {S : Type u} {G : AbstractCFG S} {ys : List S}
    {cs : List (LTree (Production S))} (hcs : List.Forall₂ (IsAST G) ys cs) :
    (cs.map (LTree.map Production.lhs)).map LTree.root = ys := by
  rw [List.map_map]
  induction hcs with
  | nil => rfl
  | cons ha _ ih =>
    simp only [List.map_cons, Function.comp_apply, LTree.root_map, ha.root_lhs_eq, ih]

/-- `astToDerivTree` sends every AST of sort `x` to a derivation tree of sort `x`. -/
public theorem astToDerivTree_isDerivationTree {S : Type u} {G : AbstractCFG S} {x : S}
    {t : LTree (Production S)} (ht : IsAST G x t) :
    IsDerivationTree G x (astToDerivTree t) := by
  induction t using LTree.recOn' generalizing x with
  | hnode p cs ih =>
    cases ht with
    | node hp hcs =>
      have hroots := map_root_astToDerivTree hcs
      refine IsDerivationTree.node ?_ ?_
      · simpa [astToDerivTree, hroots] using hp
      · intro c hc
        rw [LTree.mapList_eq, List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        have hlen := hcs.length_eq
        have hd_ast : IsAST G (p.rhs[i]'(by omega)) cs[i] :=
          (List.forall₂_iff_get.mp hcs).2 i (by omega) hi
        have hder := ih cs[i] (List.getElem_mem hi) hd_ast
        have hroot : (cs[i].map Production.lhs).root = p.rhs[i]'(by omega) := by
          rw [LTree.root_map, hd_ast.root_lhs_eq]
        simpa [astToDerivTree, hroot] using hder

/-- `derivTreeToAST` sends every derivation tree of sort `x` to an AST of sort `x`. -/
public theorem derivTreeToAST_isAST {S : Type u} {G : AbstractCFG S} {x : S} {t : LTree S}
    (ht : IsDerivationTree G x t) :
    IsAST G x (derivTreeToAST t) := by
  induction t using LTree.recOn' generalizing x with
  | hnode y cs ih =>
    cases ht with
    | node hmem hcs =>
      rw [derivTreeToAST_node]
      refine IsAST.node (p := ⟨y, cs.map LTree.root⟩) hmem ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun c hc ↦ ih c hc (hcs c hc)

/-- `astToDerivTree` is a left inverse of `derivTreeToAST`. -/
public theorem astToDerivTree_derivTreeToAST {S : Type u} (t : LTree S) :
    astToDerivTree (derivTreeToAST t) = t := by
  induction t using LTree.recOn' with
  | hnode x cs ih =>
    simp only [derivTreeToAST_node, astToDerivTree, LTree.map_node, List.map_map]
    congr 1
    exact list_map_eq_self_of_forall fun c hc ↦ ih c hc

/-- `derivTreeToAST` is a left inverse of `astToDerivTree` on well-typed ASTs. -/
public theorem derivTreeToAST_astToDerivTree {S : Type u} {G : AbstractCFG S} {x : S}
    {t : LTree (Production S)} (ht : IsAST G x t) :
    derivTreeToAST (astToDerivTree t) = t := by
  induction t using LTree.recOn' generalizing x with
  | hnode p cs ih =>
    cases ht with
    | node _ hcs =>
      have hroots := map_root_astToDerivTree hcs
      simp only [astToDerivTree, LTree.map_node, derivTreeToAST_node, hroots, List.map_map]
      cases p with
      | mk lhs rhs =>
        congr 1
        refine list_map_eq_self_of_forall fun c hc ↦ ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have hlen : rhs.length = cs.length := hcs.length_eq
        have hi_rhs : i < rhs.length := by omega
        have hc_ast : IsAST G rhs[i] cs[i] :=
          (List.forall₂_iff_get.mp hcs).2 i hi_rhs hi
        exact ih cs[i] (List.getElem_mem hi) hc_ast

/-- Bijective correspondence between ASTs and derivation trees of a grammar (`paper.md:103`). -/
public def astEquivDerivationTree {S : Type u} (G : AbstractCFG S) (x : S) :
    { t : LTree (Production S) // IsAST G x t } ≃ { t : LTree S // IsDerivationTree G x t } where
  toFun t := ⟨astToDerivTree t.val, astToDerivTree_isDerivationTree t.property⟩
  invFun t := ⟨derivTreeToAST t.val, derivTreeToAST_isAST t.property⟩
  left_inv t := Subtype.ext (derivTreeToAST_astToDerivTree t.property)
  right_inv t := Subtype.ext (astToDerivTree_derivTreeToAST t.val)

/-! ### Extended Grammar `𝔾_Ω` with Buds and Prefix/Update Order -/

/-- Node labels for ASTs of the extended grammar `𝔾_Ω` (`paper.md:108`): either an ordinary
production `p ∈ 𝒫` or a bud production `x_ω : x → ε` of sort `x ∈ S`. -/
public inductive ExtProd (S : Type u) : Type u
  | prod (p : Production S) : ExtProd S
  | bud (x : S) : ExtProd S
  deriving DecidableEq, Repr

/-- The sort (`typeNode`, `paper.md:224`) of an extended production label. -/
@[expose]
public def ExtProd.typeNode {S : Type u} : ExtProd S → S
  | .prod p => p.lhs
  | .bud x => x

/-- `typeNode` of a production label is its left-hand side sort. -/
@[simp]
public theorem ExtProd.typeNode_prod {S : Type u} (p : Production S) :
    (ExtProd.prod p).typeNode = p.lhs := rfl

/-- `typeNode` of a bud label is its sort. -/
@[simp]
public theorem ExtProd.typeNode_bud {S : Type u} (x : S) :
    (ExtProd.bud x).typeNode = x := rfl

/-- The right-hand side sorts of an extended production (empty for buds). -/
@[expose]
public def ExtProd.rhs {S : Type u} : ExtProd S → List S
  | .prod p => p.rhs
  | .bud _ => []

/-- `rhs` of a production label is its right-hand side sort list. -/
@[simp]
public theorem ExtProd.rhs_prod {S : Type u} (p : Production S) :
    (ExtProd.prod p).rhs = p.rhs := rfl

/-- `rhs` of a bud label is empty. -/
@[simp]
public theorem ExtProd.rhs_bud {S : Type u} (x : S) :
    (ExtProd.bud x).rhs = [] := rfl

/-- Arity of an extended production (`0` for buds). -/
@[expose]
public def ExtProd.arity {S : Type u} (e : ExtProd S) : ℕ :=
  e.rhs.length

/-- Boolean test for whether an extended label is a bud `X_ω`. -/
@[expose]
public def ExtProd.isBud {S : Type u} : ExtProd S → Bool
  | .prod _ => false
  | .bud _ => true

/-- `isBud` is `false` on production labels. -/
@[simp]
public theorem ExtProd.isBud_prod {S : Type u} (p : Production S) :
    (ExtProd.prod p).isBud = false := rfl

/-- `isBud` is `true` on bud labels. -/
@[simp]
public theorem ExtProd.isBud_bud {S : Type u} (x : S) :
    (ExtProd.bud x).isBud = true := rfl

/-- Single-node AST reduced to a bud `X_ω[]` of sort `x` (`paper.md:108, 172`). -/
@[expose]
public def budTree {S : Type u} (x : S) : LTree (ExtProd S) :=
  .node (.bud x) []

/-- The root label of `budTree x` is `.bud x`. -/
@[simp]
public theorem root_budTree {S : Type u} (x : S) : (budTree x).root = .bud x := rfl

/-- The root sort of `budTree x` is `x`. -/
public theorem typeNode_root_budTree {S : Type u} (x : S) :
    (budTree x).root.typeNode = x := rfl

/-- A bud tree is never equal to a production-rooted tree. -/
@[simp]
public theorem budTree_ne_prod {S : Type u} (x : S) (p : Production S)
    (cs : List (LTree (ExtProd S))) :
    budTree x ≠ .node (.prod p) cs := by
  intro h; cases h

/-- A production-rooted tree is never equal to a bud tree. -/
@[simp]
public theorem prod_ne_budTree {S : Type u} (p : Production S)
    (cs : List (LTree (ExtProd S))) (x : S) :
    LTree.node (.prod p) cs ≠ budTree x := by
  intro h; cases h

/-- `budTree` is injective in its sort. -/
public theorem budTree_inj {S : Type u} {x y : S} (h : budTree x = budTree y) : x = y := by
  cases h; rfl

/-- Root label lookup on `budTree x`. -/
@[simp]
public theorem LTree.labelAt_budTree_nil {S : Type u} (x : S) :
    (budTree x).labelAt [] = some (.bud x) := rfl

/-- Non-root address lookup on `budTree x` returns `none`. -/
@[simp]
public theorem LTree.labelAt_budTree_cons {S : Type u} (x : S) (k : ℕ) (u : List ℕ) :
    (budTree x).labelAt (k :: u) = none := by
  cases k <;> rfl

/-- Embed a closed AST (without buds) into an extended AST. -/
@[expose]
public def astToExtAST {S : Type u} (t : LTree (Production S)) : LTree (ExtProd S) :=
  t.map ExtProd.prod

/-- Grammar-independent structural well-typing for extended ASTs: every bud is a leaf, and every
production node `p` has children matching `p.rhs` in length and root sort. -/
public inductive IsWellTypedExtTree {S : Type u} : S → LTree (ExtProd S) → Prop
  | bud (x : S) : IsWellTypedExtTree x (budTree x)
  | prod {p : Production S} {cs : List (LTree (ExtProd S))}
      (hcs : List.Forall₂ IsWellTypedExtTree p.rhs cs) :
      IsWellTypedExtTree p.lhs (.node (.prod p) cs)

/-- Every well-typed extended tree of sort `x` has root sort `x`. -/
public theorem IsWellTypedExtTree.root_typeNode {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : IsWellTypedExtTree x t) : t.root.typeNode = x := by
  cases ht <;> rfl

/-- Every subtree of a well-typed extended tree is well-typed of its own root sort. -/
public theorem IsWellTypedExtTree.subtreeAt {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : IsWellTypedExtTree x t) {w : List ℕ} {s : LTree (ExtProd S)}
    (hs : t.subtreeAt w = some s) : IsWellTypedExtTree s.root.typeNode s := by
  induction w generalizing x t with
  | nil =>
    simp only [LTree.subtreeAt_nil, Option.some.injEq] at hs
    subst hs
    simpa [ht.root_typeNode] using ht
  | cons k u ih =>
    cases ht with
    | bud y =>
      cases k <;> simp [budTree, LTree.subtreeAt] at hs
    | @prod p cs hcs =>
      cases k with
      | zero => simp at hs
      | succ i =>
        rw [LTree.subtreeAt_succ] at hs
        cases hc : cs[i]? with
        | none => simp [hc] at hs
        | some c =>
          simp only [hc, Option.bind_some] at hs
          have hlen := hcs.length_eq
          have hi : i < cs.length := by
            by_contra hge
            simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc
          have hci : cs[i] = c := Option.some.inj (by rw [← List.getElem?_eq_getElem hi, hc])
          have hwt : IsWellTypedExtTree (p.rhs[i]'(by omega)) c := by
            rw [← hci]
            exact (List.forall₂_iff_get.mp hcs).2 i (by omega) hi
          exact ih hwt hs

/-- Extended ASTs of the bud-extended grammar `𝔾_Ω` for sort `x` (`paper.md:108`). -/
public inductive IsExtAST {S : Type u} (G : AbstractCFG S) : S → LTree (ExtProd S) → Prop
  | bud (x : S) : IsExtAST G x (budTree x)
  | prod {p : Production S} {cs : List (LTree (ExtProd S))}
      (hp : p ∈ G.productions)
      (hcs : List.Forall₂ (IsExtAST G) p.rhs cs) :
      IsExtAST G p.lhs (.node (.prod p) cs)

/-- Every `IsExtAST G x t` is structurally well-typed of sort `x`. -/
public theorem IsExtAST.isWellTyped {S : Type u} {G : AbstractCFG S} {x : S}
    {t : LTree (ExtProd S)} (ht : IsExtAST G x t) : IsWellTypedExtTree x t := by
  induction t using LTree.recOn' generalizing x with
  | hnode e cs ih =>
    cases ht with
    | bud => exact .bud x
    | prod _ hcs =>
      refine .prod (List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_)
      exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)

/-- Closed ASTs embed into extended ASTs. -/
public theorem IsAST.toExtAST {S : Type u} {G : AbstractCFG S} {x : S}
    {t : LTree (Production S)} (ht : IsAST G x t) : IsExtAST G x (astToExtAST t) := by
  induction t using LTree.recOn' generalizing x with
  | hnode p cs ih =>
    cases ht with
    | node hp hcs =>
      simp only [astToExtAST, LTree.map_node]
      refine .prod hp (List.forall₂_map_right_iff.mpr ?_)
      refine List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_
      exact ih cs[i] (List.getElem_mem hi₂) ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)

/-- Number of non-bud (production) nodes in an extended AST. Strictly increases under proper
bud updates (`StrictTreePrefix`). -/
@[expose]
public def LTree.nonBudCount {S : Type u} : LTree (ExtProd S) → ℕ
  | .node (.bud _) _ => 0
  | .node (.prod _) cs => 1 + countList cs
where
  /-- Sum of `nonBudCount` over a list of extended trees. -/
  countList : List (LTree (ExtProd S)) → ℕ
    | [] => 0
    | t :: ts => t.nonBudCount + countList ts

@[simp]
private theorem LTree.nonBudCount_countList_eq {S : Type u} (cs : List (LTree (ExtProd S))) :
    LTree.nonBudCount.countList cs = (cs.map LTree.nonBudCount).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [LTree.nonBudCount.countList, ih]

/-- `nonBudCount` of a bud-rooted tree is `0`. -/
@[simp]
public theorem LTree.nonBudCount_bud {S : Type u} (x : S) (cs : List (LTree (ExtProd S))) :
    (LTree.node (.bud x) cs).nonBudCount = 0 := rfl

/-- `nonBudCount` of `budTree x` is `0`. -/
@[simp]
public theorem LTree.nonBudCount_budTree {S : Type u} (x : S) :
    (budTree x).nonBudCount = 0 := rfl

/-- `nonBudCount` of a production-rooted tree is `1` plus the sum of its children's counts. -/
@[simp]
public theorem LTree.nonBudCount_prod {S : Type u} (p : Production S)
    (cs : List (LTree (ExtProd S))) :
    (LTree.node (.prod p) cs).nonBudCount = 1 + (cs.map LTree.nonBudCount).sum := by
  simp [LTree.nonBudCount]

/-- Update / prefix order `t₁ ≤ t₂` on extended ASTs (`paper.md:165`): `t₂` is obtained from `t₁`
by replacing zero or more buds `X_ω` of `t₁` with trees of root sort `X`. -/
public inductive TreePrefix {S : Type u} : LTree (ExtProd S) → LTree (ExtProd S) → Prop
  | bud {x : S} {t : LTree (ExtProd S)} (ht : t.root.typeNode = x) :
      TreePrefix (budTree x) t
  | prod {p : Production S} {cs₁ cs₂ : List (LTree (ExtProd S))}
      (hcs : List.Forall₂ TreePrefix cs₁ cs₂) :
      TreePrefix (.node (.prod p) cs₁) (.node (.prod p) cs₂)

/-- Strict prefix order `t₁ < t₂` (`TreePrefix t₁ t₂ ∧ t₁ ≠ t₂`). -/
public def StrictTreePrefix {S : Type u} (t₁ t₂ : LTree (ExtProd S)) : Prop :=
  TreePrefix t₁ t₂ ∧ t₁ ≠ t₂

/-- Characterization of `StrictTreePrefix`. -/
public theorem strictTreePrefix_iff {S : Type u} (t₁ t₂ : LTree (ExtProd S)) :
    StrictTreePrefix t₁ t₂ ↔ TreePrefix t₁ t₂ ∧ t₁ ≠ t₂ := Iff.rfl

/-- `TreePrefix` preserves root sort. -/
public theorem TreePrefix.root_typeNode_eq {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreePrefix t₁ t₂) : t₁.root.typeNode = t₂.root.typeNode := by
  cases h with
  | bud ht => exact ht.symm
  | prod _ => rfl

/-- `TreePrefix` is reflexive on well-typed extended trees. -/
public theorem TreePrefix.refl_of_wellTyped {S : Type u} {x : S} {t : LTree (ExtProd S)}
    (ht : IsWellTypedExtTree x t) : TreePrefix t t := by
  induction t using LTree.recOn' generalizing x with
  | hnode e cs ih =>
    cases ht with
    | bud y => exact .bud rfl
    | @prod p _ hcs =>
      refine .prod (List.forall₂_same.mpr fun c hc ↦ ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hlen := hcs.length_eq
      exact ih cs[i] (List.getElem_mem hi)
        ((List.forall₂_iff_get.mp hcs).2 i (by omega) hi)

/-- `TreePrefix` is transitive. -/
public theorem TreePrefix.trans {S : Type u} {t₁ t₂ t₃ : LTree (ExtProd S)}
    (h₁₂ : TreePrefix t₁ t₂) (h₂₃ : TreePrefix t₂ t₃) : TreePrefix t₁ t₃ := by
  induction t₁ using LTree.recOn' generalizing t₂ t₃ with
  | hnode e cs₁ ih =>
    cases h₁₂ with
    | bud ht =>
      exact .bud (h₂₃.root_typeNode_eq.symm.trans ht)
    | @prod p _ cs₂ hcs₁₂ =>
      cases h₂₃ with
      | @prod _ _ cs₃ hcs₂₃ =>
        have hlen₁₂ := hcs₁₂.length_eq
        have hlen₂₃ := hcs₂₃.length_eq
        refine .prod (List.forall₂_of_length_eq_of_get (hlen₁₂.trans hlen₂₃) fun i hi₁ hi₃ ↦ ?_)
        have hi₂ : i < cs₂.length := by omega
        exact ih cs₁[i] (List.getElem_mem hi₁)
          ((List.forall₂_iff_get.mp hcs₁₂).2 i hi₁ hi₂)
          ((List.forall₂_iff_get.mp hcs₂₃).2 i hi₂ hi₃)

/-- `TreePrefix` is antisymmetric. -/
public theorem TreePrefix.antisymm {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h₁₂ : TreePrefix t₁ t₂) (h₂₁ : TreePrefix t₂ t₁) : t₁ = t₂ := by
  induction t₁ using LTree.recOn' generalizing t₂ with
  | hnode e cs₁ ih =>
    cases h₁₂ with
    | bud ht =>
      cases h₂₁ with
      | bud _ =>
        simp only [typeNode_root_budTree] at ht
        subst ht; rfl
    | @prod p _ cs₂ hcs₁₂ =>
      cases h₂₁ with
      | @prod _ _ _ hcs₂₁ =>
        congr 1
        refine List.ext_getElem hcs₁₂.length_eq fun i hi₁ hi₂ ↦ ?_
        exact ih cs₁[i] (List.getElem_mem hi₁)
          ((List.forall₂_iff_get.mp hcs₁₂).2 i hi₁ hi₂)
          ((List.forall₂_iff_get.mp hcs₂₁).2 i hi₂ hi₁)

private theorem list_sum_map_le {α : Type u} {f : α → ℕ} {l₁ l₂ : List α}
    (h : List.Forall₂ (fun a b ↦ f a ≤ f b) l₁ l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- If `t₁ ≤ t₂`, then `t₁.nonBudCount ≤ t₂.nonBudCount`. -/
public theorem TreePrefix.nonBudCount_le {S : Type u} {t₁ t₂ : LTree (ExtProd S)}
    (h : TreePrefix t₁ t₂) : t₁.nonBudCount ≤ t₂.nonBudCount := by
  induction t₁ using LTree.recOn' generalizing t₂ with
  | hnode e cs₁ ih =>
    cases h with
    | bud _ => exact Nat.zero_le _
    | @prod p _ cs₂ hcs =>
      simp only [LTree.nonBudCount, LTree.nonBudCount_countList_eq]
      have hle : List.Forall₂ (fun a b ↦ a.nonBudCount ≤ b.nonBudCount) cs₁ cs₂ :=
        List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦
          ih cs₁[i] (List.getElem_mem hi₁) ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)
      have hsum := list_sum_map_le hle
      omega

private theorem list_sum_map_lt {α : Type u} {f : α → ℕ} {l₁ l₂ : List α}
    (hle : List.Forall₂ (fun a b ↦ f a ≤ f b) l₁ l₂)
    (hlt : ∃ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), f l₁[i] < f l₂[i]) :
    (l₁.map f).sum < (l₂.map f).sum := by
  induction hle with
  | nil =>
    rcases hlt with ⟨i, hi₁, _⟩
    simp at hi₁
  | @cons a b as bs hab hrest ih =>
    rcases hlt with ⟨i, hi₁, hi₂, hlti⟩
    simp only [List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      have hsum := list_sum_map_le hrest
      simp only [List.getElem_cons_zero] at hlti
      omega
    | succ j =>
      simp only [List.getElem_cons_succ] at hlti
      have hsub := ih ⟨j, Nat.lt_of_succ_lt_succ hi₁, Nat.lt_of_succ_lt_succ hi₂, hlti⟩
      omega

/-- A strict prefix `t₁ < t₂` of a well-typed tree `t₂` has strictly fewer non-bud nodes than
`t₂`. -/
public theorem StrictTreePrefix.nonBudCount_lt {S : Type u} {x : S} {t₁ t₂ : LTree (ExtProd S)}
    (ht₂ : IsWellTypedExtTree x t₂) (h : StrictTreePrefix t₁ t₂) :
    t₁.nonBudCount < t₂.nonBudCount := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e cs₁ ih =>
    rcases h with ⟨hle, hne⟩
    cases hle with
    | @bud y _ ht =>
      cases ht₂ with
      | bud z =>
        simp only [typeNode_root_budTree] at ht
        subst ht
        exact absurd rfl hne
      | prod _ =>
        simp [LTree.nonBudCount]
    | @prod p _ cs₂ hcs =>
      cases ht₂ with
      | @prod _ _ hwt =>
        have hne_cs : cs₁ ≠ cs₂ := fun hEq ↦ hne (by rw [hEq])
        have hex : ∃ (i : ℕ) (hi₁ : i < cs₁.length) (hi₂ : i < cs₂.length),
            cs₁[i] ≠ cs₂[i] := by
          by_contra hall
          push Not at hall
          exact hne_cs (List.ext_getElem hcs.length_eq fun i hi₁ hi₂ ↦ hall i hi₁ hi₂)
        rcases hex with ⟨i, hi₁, hi₂, hnei⟩
        have hlen_rhs := hwt.length_eq
        have hwti : IsWellTypedExtTree (p.rhs[i]'(by omega)) cs₂[i] :=
          (List.forall₂_iff_get.mp hwt).2 i (by omega) hi₂
        have hlt_i : cs₁[i].nonBudCount < cs₂[i].nonBudCount :=
          ih cs₁[i] (List.getElem_mem hi₁) hwti
            ⟨(List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂, hnei⟩
        have hle_all : List.Forall₂ (fun a b ↦ a.nonBudCount ≤ b.nonBudCount) cs₁ cs₂ :=
          List.forall₂_of_length_eq_of_get hcs.length_eq fun j hj₁ hj₂ ↦
            ((List.forall₂_iff_get.mp hcs).2 j hj₁ hj₂).nonBudCount_le
        have hsum := list_sum_map_lt hle_all ⟨i, hi₁, hi₂, hlt_i⟩
        simp only [LTree.nonBudCount, LTree.nonBudCount_countList_eq]
        omega

/-- Any strict prefix `t₁ < t₂` of a well-typed tree `t₂` admits a Dewey address `w` where `t₁`
has a bud `x_ω`, `t₂` has a non-bud production `p` of sort `x`, and `t₁` and `t₂` agree on all
strict prefixes of `w`. -/
public theorem StrictTreePrefix.exists_bud_expansion {S : Type u} {x : S}
    {t₁ t₂ : LTree (ExtProd S)} (ht₂ : IsWellTypedExtTree x t₂) (h : StrictTreePrefix t₁ t₂) :
    ∃ (w : List ℕ) (y : S) (p : Production S),
      p.lhs = y ∧
      t₁.labelAt w = some (.bud y) ∧
      t₂.labelAt w = some (.prod p) ∧
      ∀ u, u <+: w → u ≠ w → t₁.labelAt u = t₂.labelAt u := by
  induction t₁ using LTree.recOn' generalizing x t₂ with
  | hnode e cs₁ ih =>
    rcases h with ⟨hle, hne⟩
    cases hle with
    | @bud y _ ht =>
      cases ht₂ with
      | bud z =>
        simp only [typeNode_root_budTree] at ht
        subst ht
        exact absurd rfl hne
      | @prod p _ _ =>
        simp only [LTree.root_node, ExtProd.typeNode] at ht
        refine ⟨[], y, p, ht, rfl, rfl, fun u hu hne' ↦ ?_⟩
        exact absurd (List.eq_nil_of_prefix_nil hu) hne'
    | @prod p _ cs₂ hcs =>
      cases ht₂ with
      | @prod _ _ hwt =>
        have hne_cs : cs₁ ≠ cs₂ := fun hEq ↦ hne (by rw [hEq])
        have hex : ∃ (i : ℕ) (hi₁ : i < cs₁.length) (hi₂ : i < cs₂.length),
            cs₁[i] ≠ cs₂[i] := by
          by_contra hall
          push Not at hall
          exact hne_cs (List.ext_getElem hcs.length_eq fun i hi₁ hi₂ ↦ hall i hi₁ hi₂)
        rcases hex with ⟨i, hi₁, hi₂, hnei⟩
        have hlen_rhs := hwt.length_eq
        have hwti : IsWellTypedExtTree (p.rhs[i]'(by omega)) cs₂[i] :=
          (List.forall₂_iff_get.mp hwt).2 i (by omega) hi₂
        obtain ⟨w, y, q, hqlhs, hw₁, hw₂, hpref⟩ :=
          ih cs₁[i] (List.getElem_mem hi₁) hwti
            ⟨(List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂, hnei⟩
        refine ⟨(i + 1) :: w, y, q, hqlhs, ?_, ?_, ?_⟩
        · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₁]
          exact hw₁
        · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hi₂]
          exact hw₂
        · intro u hu hne'
          cases u with
          | nil => rfl
          | cons k v =>
            have hk : k = i + 1 := by
              rcases hu with ⟨r, hr⟩
              exact (List.cons.inj hr).1
            subst hk
            have hv_pref : v <+: w := by
              rcases hu with ⟨r, hr⟩
              exact ⟨r, (List.cons.inj hr).2⟩
            have hv_ne : v ≠ w := fun hEq ↦ hne' (by rw [hEq])
            rw [LTree.labelAt_succ, LTree.labelAt_succ,
              List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
            exact hpref v hv_pref hv_ne

/-! ### Section 2.2: Views, Projection, and Reverse Projection -/

/-- Projection `π_𝒱(t)` of a derivation tree `t` onto a view `V ⊆ S` (`paper.md:153-157`):
deletes all nodes whose sort is outside `V`, returning the resulting forest. -/
@[expose]
public def projectDerivTree {S : Type u} (V : Set S) [DecidablePred (· ∈ V)] :
    LTree S → List (LTree S)
  | .node x cs =>
    let projected := projectList cs
    if x ∈ V then [.node x projected] else projected
where
  /-- Concatenate projections of a list of subtrees. -/
  projectList : List (LTree S) → List (LTree S)
    | [] => []
    | c :: cs => projectDerivTree V c ++ projectList cs

@[simp]
private theorem projectDerivTree_projectList_eq {S : Type u} (V : Set S) [DecidablePred (· ∈ V)]
    (cs : List (LTree S)) :
    projectDerivTree.projectList V cs = cs.flatMap (projectDerivTree V) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [projectDerivTree.projectList, ih]

/-- Equation lemma for `projectDerivTree`. -/
public theorem projectDerivTree_node {S : Type u} (V : Set S) [DecidablePred (· ∈ V)]
    (x : S) (cs : List (LTree S)) :
    projectDerivTree V (.node x cs) =
      if x ∈ V then [.node x (cs.flatMap (projectDerivTree V))]
      else cs.flatMap (projectDerivTree V) := by
  simp [projectDerivTree]

/-- Projection of an AST onto a view `V ⊆ S` via its underlying derivation tree. -/
@[expose]
public def projectAST {S : Type u} (V : Set S) [DecidablePred (· ∈ V)]
    (t : LTree (Production S)) : List (LTree S) :=
  projectDerivTree V (astToDerivTree t)

/-- Reverse projection (expansion) `T_{iS}^{maj}` of a partial replica forest `tv` relative to
grammar `G` and view `V` (`paper.md:169`). -/
public def reverseProjection {S : Type u} (G : AbstractCFG S) (V : Set S)
    [DecidablePred (· ∈ V)] (tv : List (LTree S)) : Set (LTree S) :=
  { t | Conforms G t ∧ projectDerivTree V t = tv }

/-- AST form of the reverse projection of a partial replica `tv` (`paper.md:169-172`). -/
public def reverseProjectionAST {S : Type u} (G : AbstractCFG S) (V : Set S)
    [DecidablePred (· ∈ V)] (tv : List (LTree S)) : Set (LTree (Production S)) :=
  { t | IsAST G G.axiomSym t ∧ projectAST V t = tv }

end Papers.arxiv_2009_00867
