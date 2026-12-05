module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.Reduction
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Subtree
import Mathlib.Tactic.Push

/-!
# Treewidth-Aware Encoding of `B_ss` (Section 3.2): Definitions and Semantics

This module formalizes the definitions and semantic equivalence results of Section 3.2 of
Bichler, Morak, and Woltran (`arXiv:2001.01089`), while treewidth upper/lower bounds and
witnesses live in `Papers.arxiv_2001_01089.TreewidthBounds`:

* **Definition 8** (`primalGraph`): the primal graph `G_Π` of an ELP `Π`.
* **Definition 9** (`ruleGraph`): the rule graph `G_r` of a non-ground ASP rule `r`.
* **Tree-decomposition encoding of `B_ss`** (`bSsTreeDecomp`) and the resulting `B_red` rule
  (`bRedTreeDecompRule`): bottom-up post-order evaluation of the proper-subset test along a rooted
  tree decomposition `R` of `primalGraph P`, keeping all predicates at arity at most 3
  (`bRedTreeDecompRule_maxArity`).
* **Semantic equivalence** (`bSsTreeDecomp_iff`, `bSsTreeDecomp_equiv_bSsAtoms`): `bSsTreeDecomp R`
  encodes the exact proper-subset condition `{a | Y a = true} ⊂ {a | X a = true}`, equivalent to
  the chain-based `bSsAtoms` from Section 3.1.

## Main definitions

* `Papers.arxiv_2001_01089.primalGraph`
* `Papers.arxiv_2001_01089.ruleGraph`
* `Papers.arxiv_2001_01089.TDNodeVar`, `Papers.arxiv_2001_01089.TDVar`
* `Papers.arxiv_2001_01089.bSsTreeDecomp`
* `Papers.arxiv_2001_01089.bRedTreeDecompRule`

## Main results

* `Papers.arxiv_2001_01089.primalGraph_isClique_rule_atoms`
* `Papers.arxiv_2001_01089.bRedTreeDecompRule_maxArity`
* `Papers.arxiv_2001_01089.bSsTreeDecomp_sound`
* `Papers.arxiv_2001_01089.bSsTreeDecomp_complete`
* `Papers.arxiv_2001_01089.bSsTreeDecomp_iff`
* `Papers.arxiv_2001_01089.bSsTreeDecomp_equiv_bSsAtoms`
-/

public section

namespace Papers.arxiv_2001_01089

universe u v w

/-! ### Definitions 8 & 9: Primal Graph and Rule Graph -/

/-- **Definition 8** (Section 3.2, lines 1062–1066): the *primal graph* `G_Π` of an ELP `P` has
vertices `A` and an edge between distinct atoms `a, b` iff `a` and `b` occur together in some rule
`r ∈ P.rules`. -/
def primalGraph {A : Type u} (P : ELP A) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ r ∈ P.rules, a ∈ r.atoms ∧ b ∈ r.atoms
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨r, hr, ha, hb⟩ := h.2; ⟨r, hr, hb, ha⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `primalGraph`. -/
theorem primalGraph_adj_iff {A : Type u} (P : ELP A) (a b : A) :
    (primalGraph P).Adj a b ↔ a ≠ b ∧ ∃ r ∈ P.rules, a ∈ r.atoms ∧ b ∈ r.atoms :=
  Iff.rfl

/-- Every rule's atom set forms a clique in `primalGraph P`. -/
theorem primalGraph_isClique_rule_atoms {A : Type u} [DecidableEq A] (P : ELP A) {r : ElpRule A}
    (hr : r ∈ P.rules) : (primalGraph P).IsClique (r.atoms.toFinset : Set A) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, List.mem_toFinset] at ha hb
  exact ⟨hab, r, hr, ha, hb⟩

/-- **Definition 9** (Section 3.2, lines 1070–1075): the *rule graph* `G_r` of a non-ground ASP
rule `r` has vertex set `{v // v ∈ r.vars}` and an edge between distinct variables `u, v` iff they
occur together in some atom of `r`. -/
def ruleGraph {P : Type u} {D : Type v} {V : Type w} (r : NGRule P D V) :
    SimpleGraph { v : V // v ∈ r.vars } where
  Adj u v := u ≠ v ∧ ∃ a ∈ r.atoms, u.1 ∈ a.vars ∧ v.1 ∈ a.vars
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨a, ha, hu, hv⟩ := h.2; ⟨a, ha, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `ruleGraph`. -/
theorem ruleGraph_adj_iff {P : Type u} {D : Type v} {V : Type w} (r : NGRule P D V)
    (u v : { v : V // v ∈ r.vars }) :
    (ruleGraph r).Adj u v ↔ u ≠ v ∧ ∃ a ∈ r.atoms, u.1 ∈ a.vars ∧ v.1 ∈ a.vars :=
  Iff.rfl

/-- The vertex type `{v // v ∈ r.vars}` of any rule graph is finite. -/
theorem ruleGraph_finite {P : Type u} {D : Type v} {V : Type w} (r : NGRule P D V) :
    Finite { v : V // v ∈ r.vars } :=
  Set.Finite.to_subtype r.vars.finite_toSet

/-! ### Variable Renaming Functor for Non-Ground Terms and Atoms -/

section MapVars

variable {P : Type u} {D : Type v} {V : Type w} {V' : Type*}

/-- Rename variables inside a non-ground term along `f : V → V'`. -/
@[expose] def NGTerm.mapVars (f : V → V') : NGTerm D V → NGTerm D V'
  | .const d => .const d
  | .var x => .var (f x)
  | .oneSub t => .oneSub (t.mapVars f)
  | .bitSub t₁ t₂ => .bitSub (t₁.mapVars f) (t₂.mapVars f)

/-- Rename variables inside a non-ground atom along `f : V → V'`. -/
@[expose] def NGAtom.mapVars (f : V → V') (a : NGAtom P D V) : NGAtom P D V' :=
  { pred := a.pred, args := a.args.map (NGTerm.mapVars f) }

@[simp] theorem NGTerm.vars_mapVars (f : V → V') (t : NGTerm D V) :
    (t.mapVars f).vars = t.vars.map f := by
  induction t with
  | const _ => simp [mapVars]
  | var _ => simp [mapVars]
  | oneSub t ih => simp [mapVars, ih]
  | bitSub t₁ t₂ ih₁ ih₂ => simp [mapVars, ih₁, ih₂]

@[simp] theorem NGAtom.vars_mapVars (f : V → V') (a : NGAtom P D V) :
    (a.mapVars f).vars = a.vars.map f := by
  cases a
  simp [mapVars, List.flatMap_map, List.map_flatMap]

@[simp] theorem NGAtom.arity_mapVars (f : V → V') (a : NGAtom P D V) :
    (a.mapVars f).arity = a.arity := by
  cases a
  simp [mapVars]

end MapVars

/-! ### Tree-Decomposition Encoding of `B_ss` and `B_red` (Section 3.2) -/

/-- Auxiliary variables introduced by the tree-decomposition `B_ss` construction over a rooted tree
decomposition with `m + 1` nodes (`Fin (m + 1)`). -/
inductive TDNodeVar (m : ℕ) where
  /-- Node flag `N^t`: `1` iff the proper-subset witness holds in the subtree rooted at `t`. -/
  | nodeFlag (t : Fin (m + 1))
  /-- Bag-pass accumulator `N^t_j` scanning atoms `a ∈ χ(t)`. -/
  | bagAcc (t : Fin (m + 1)) (j : ℕ)
  /-- Child-disjunction accumulator combining `N^t_{|χ(t)|}` with child flags `N^c`. -/
  | childAcc (t : Fin (m + 1)) (j : ℕ)
  deriving DecidableEq

/-- Variable type for the tree-decomposition `B_red` rule: original reduction variables plus
per-node tree-decomposition variables. -/
abbrev TDVar (A : Type u) (m : ℕ) := RedVar A ⊕ TDNodeVar m

/-- Non-ground term over `TDVar A m`. -/
abbrev TDTerm (A : Type u) (m : ℕ) := NGTerm (RedDom A) (TDVar A m)

/-- Non-ground atom over `TDVar A m`. -/
abbrev TDNGAtom (A : Type u) (m : ℕ) := NGAtom (RedPred A) (RedDom A) (TDVar A m)

/-- Non-ground rule over `TDVar A m`. -/
abbrev TDNGRule (A : Type u) (m : ℕ) := NGRule (RedPred A) (RedDom A) (TDVar A m)

section TDConstruction

variable {A : Type u} {m : ℕ}

/-- Constant Boolean term `0` or `1` over `TDVar A m`. -/
def bitTermTD (b : Bool) : TDTerm A m := .const (.bit b)

@[simp] theorem bitTermTD_vars (b : Bool) : (bitTermTD (A := A) (m := m) b).vars = [] := by
  simp [bitTermTD]

/-- Non-ground `leq(t₁, t₂)` atom over `TDVar A m`. -/
def ngLeqTD (t₁ t₂ : TDTerm A m) : TDNGAtom A m := ⟨.leq, [t₁, t₂]⟩

@[simp] theorem ngLeqTD_arity (t₁ t₂ : TDTerm A m) : (ngLeqTD t₁ t₂).arity = 2 := by
  simp [ngLeqTD]

@[simp] theorem ngLeqTD_vars (t₁ t₂ : TDTerm A m) :
    (ngLeqTD t₁ t₂).vars = t₁.vars ++ t₂.vars := by
  simp [ngLeqTD]

/-- Non-ground `or(t₁, t₂, t₃)` atom over `TDVar A m`. -/
def ngOrTD (t₁ t₂ t₃ : TDTerm A m) : TDNGAtom A m := ⟨.or, [t₁, t₂, t₃]⟩

@[simp] theorem ngOrTD_arity (t₁ t₂ t₃ : TDTerm A m) : (ngOrTD t₁ t₂ t₃).arity = 3 := by
  simp [ngOrTD]

@[simp] theorem ngOrTD_vars (t₁ t₂ t₃ : TDTerm A m) :
    (ngOrTD t₁ t₂ t₃).vars = t₁.vars ++ (t₂.vars ++ t₃.vars) := by
  simp [ngOrTD]

/-- Bag-pass chain for node `t` over a list `L` of bag atoms: at each step `j`, emits
`leq(Y_a, X_a)` and `or(prev, X_a - Y_a, N^t_{j+1})` (lines 1107–1114). -/
def bSsBagChainAux (t : Fin (m + 1)) : ℕ → TDTerm A m → List A → List (TDNGAtom A m)
  | _, _, [] => []
  | j, prev, a :: rest =>
      let next : TDTerm A m := .var (.inr (.bagAcc t (j + 1)))
      [ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a))),
       ngOrTD prev (.bitSub (.var (.inl (.x a))) (.var (.inl (.y a)))) next] ++
        bSsBagChainAux t (j + 1) next rest

@[simp] theorem bSsBagChainAux_nil (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m) :
    bSsBagChainAux t j prev [] = [] := by rfl

@[simp] theorem bSsBagChainAux_cons (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m)
    (a : A) (rest : List A) :
    bSsBagChainAux t j prev (a :: rest) =
      [ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a))),
       ngOrTD prev (.bitSub (.var (.inl (.x a))) (.var (.inl (.y a))))
         (.var (.inr (.bagAcc t (j + 1))))] ++
        bSsBagChainAux t (j + 1) (.var (.inr (.bagAcc t (j + 1)))) rest := by rfl

/-- For every `a ∈ L`, `leq(Y_a, X_a)` occurs in `bSsBagChainAux t j prev L`. -/
theorem mem_bSsBagChainAux_leq (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m)
    {L : List A} {a : A} (ha : a ∈ L) :
    ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a))) ∈ bSsBagChainAux t j prev L := by
  induction L generalizing j prev with
  | nil => cases ha
  | cons x rest ih =>
    rw [bSsBagChainAux_cons, List.mem_append]
    rcases List.mem_cons.1 ha with rfl | hrest
    · exact Or.inl (by simp)
    · exact Or.inr (ih (j + 1) _ hrest)

/-- Output term `N^t_{|L|}` of the bag pass at node `t` (`0` when the bag is empty). -/
def bSsBagOut (t : Fin (m + 1)) (L : List A) : TDTerm A m :=
  if L.length = 0 then bitTermTD false else .var (.inr (.bagAcc t L.length))

/-- Variable membership characterization for `bSsBagOut`. -/
theorem mem_bSsBagOut_vars_iff (t : Fin (m + 1)) (L : List A) (v : TDVar A m) :
    v ∈ (bSsBagOut t L).vars ↔ L.length ≠ 0 ∧ v = .inr (.bagAcc t L.length) := by
  unfold bSsBagOut
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Child-disjunction chain for node `t`, combining `prev` with child flags `N^c` (`c ∈ cs`) into
`target` via ternary `or` atoms (lines 1116–1133). -/
def bSsChildChainAux (t : Fin (m + 1)) (target : TDTerm A m) :
    ℕ → TDTerm A m → List (Fin (m + 1)) → List (TDNGAtom A m)
  | _, prev, [] =>
      [ngOrTD prev (bitTermTD false) target]
  | _, prev, [c] =>
      [ngOrTD prev (.var (.inr (.nodeFlag c))) target]
  | k, prev, c :: c' :: rest =>
      let next : TDTerm A m := .var (.inr (.childAcc t (k + 1)))
      ngOrTD prev (.var (.inr (.nodeFlag c))) next ::
        bSsChildChainAux t target (k + 1) next (c' :: rest)

@[simp] theorem bSsChildChainAux_nil (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ)
    (prev : TDTerm A m) :
    bSsChildChainAux t target k prev [] = [ngOrTD prev (bitTermTD false) target] := by rfl

@[simp] theorem bSsChildChainAux_singleton (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ)
    (prev : TDTerm A m) (c : Fin (m + 1)) :
    bSsChildChainAux t target k prev [c] =
      [ngOrTD prev (.var (.inr (.nodeFlag c))) target] := by rfl

@[simp] theorem bSsChildChainAux_cons_cons (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ)
    (prev : TDTerm A m) (c c' : Fin (m + 1)) (rest : List (Fin (m + 1))) :
    bSsChildChainAux t target k prev (c :: c' :: rest) =
      ngOrTD prev (.var (.inr (.nodeFlag c))) (.var (.inr (.childAcc t (k + 1)))) ::
        bSsChildChainAux t target (k + 1) (.var (.inr (.childAcc t (k + 1)))) (c' :: rest) := by
  rfl

/-- Output target term for node `t`: constant `1` at the root `t = 0`, and `N^t` otherwise. -/
def bSsNodeTarget (t : Fin (m + 1)) : TDTerm A m :=
  if t = 0 then bitTermTD true else .var (.inr (.nodeFlag t))

/-- Variable membership characterization for `bSsNodeTarget`. -/
theorem mem_bSsNodeTarget_vars_iff (t : Fin (m + 1)) (v : TDVar A m) :
    v ∈ (bSsNodeTarget t).vars ↔ t ≠ 0 ∧ v = .inr (.nodeFlag t) := by
  unfold bSsNodeTarget
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Atoms emitted by the tree-decomposition `B_ss` construction at node `t`. -/
def bSsNodeAtoms (t : Fin (m + 1)) (bagL : List A) (childL : List (Fin (m + 1))) :
    List (TDNGAtom A m) :=
  bSsBagChainAux t 0 (bitTermTD false) bagL ++
    bSsChildChainAux t (bSsNodeTarget t) 0 (bSsBagOut t bagL) childL

/-- Membership characterization for `bSsNodeAtoms`. -/
theorem mem_bSsNodeAtoms_iff (t : Fin (m + 1)) (bagL : List A) (childL : List (Fin (m + 1)))
    (a : TDNGAtom A m) :
    a ∈ bSsNodeAtoms t bagL childL ↔
      a ∈ bSsBagChainAux t 0 (bitTermTD false) bagL ∨
      a ∈ bSsChildChainAux t (bSsNodeTarget t) 0 (bSsBagOut t bagL) childL := by
  simp [bSsNodeAtoms]

/-- Tree-decomposition-based `B_ss(X, Y)` formula constructed along a rooted tree decomposition `R`
of `primalGraph P` (Section 3.2, lines 1095–1135). -/
noncomputable def bSsTreeDecomp {P : ELP A}
    (R : (primalGraph P).RootedTreeDecomposition m) : List (TDNGAtom A m) :=
  (List.finRange (m + 1)).flatMap fun t ↦ bSsNodeAtoms t (R.bag t).toList (R.children t).toList

/-- Membership characterization for `bSsTreeDecomp`. -/
theorem mem_bSsTreeDecomp_iff {P : ELP A}
    (R : (primalGraph P).RootedTreeDecomposition m) (a : TDNGAtom A m) :
    a ∈ bSsTreeDecomp R ↔
      ∃ t : Fin (m + 1), a ∈ bSsNodeAtoms t (R.bag t).toList (R.children t).toList := by
  simp [bSsTreeDecomp]

/-- The `B_red^C` constraint rule obtained by replacing the linear chain `B_ss` with the
tree-decomposition formula `bSsTreeDecomp R` (Section 3.2, lines 1077–1145). -/
noncomputable def bRedTreeDecompRule {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A)
    (P : ELP A) (R : (primalGraph P).RootedTreeDecomposition m) : TDNGRule A m :=
  { head := []
    posBody :=
      (bValAtoms e ctx).map (NGAtom.mapVars Sum.inl) ++
      bSsTreeDecomp R ++
      (P.rules.zipIdx).flatMap fun ⟨r, idx⟩ ↦
        (bSatAtoms idx RedVar.x RedVar.y (bitTerm true) r).map (NGAtom.mapVars Sum.inl)
    negBody := [] }

/-- Atom membership characterization for `bRedTreeDecompRule`. -/
theorem mem_bRedTreeDecompRule_atoms_iff {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A)
    (P : ELP A) (R : (primalGraph P).RootedTreeDecomposition m) (a : TDNGAtom A m) :
    a ∈ (bRedTreeDecompRule e ctx P R).atoms ↔
      (∃ a₀ ∈ bValAtoms e ctx, a = a₀.mapVars Sum.inl) ∨
      a ∈ bSsTreeDecomp R ∨
      (∃ p ∈ P.rules.zipIdx,
        ∃ a₀ ∈ bSatAtoms p.2 RedVar.x RedVar.y (bitTerm true) p.1, a = a₀.mapVars Sum.inl) := by
  simp only [bRedTreeDecompRule, NGRule.atoms_mk, List.nil_append, List.append_nil,
    List.mem_append, List.mem_map, List.mem_flatMap, eq_comm]
  constructor
  · rintro ((h1 | h2) | ⟨⟨r, idx⟩, hp, a₀, ha₀, hEq⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨(r, idx), hp, a₀, ha₀, hEq⟩)
  · rintro (h1 | h2 | ⟨⟨r, idx⟩, hp, a₀, ha₀, hEq⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨(r, idx), hp, a₀, ha₀, hEq⟩

end TDConstruction

/-! ### Arity Bound (`≤ 3`) for the Tree-Decomposition `B_red` Rule -/

section Arity

variable {A : Type u} {m : ℕ}

private theorem bSsBagChainAux_arity_le (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m)
    (L : List A) : ∀ a ∈ bSsBagChainAux t j prev L, a.arity ≤ 3 := by
  induction L generalizing j prev with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    rw [bSsBagChainAux_cons, List.mem_append] at ha
    rcases ha with h1 | hxs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp
    · exact ih (j + 1) _ a hxs

private theorem bSsChildChainAux_arity_le (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ)
    (prev : TDTerm A m) (cs : List (Fin (m + 1))) :
    ∀ a ∈ bSsChildChainAux t target k prev cs, a.arity ≤ 3 := by
  induction cs generalizing k prev with
  | nil =>
    intro a ha
    simp only [bSsChildChainAux_nil, List.mem_singleton] at ha
    subst ha; simp
  | cons c rest ih =>
    cases rest with
    | nil =>
      intro a ha
      simp only [bSsChildChainAux_singleton, List.mem_singleton] at ha
      subst ha; simp
    | cons c' rest' =>
      intro a ha
      simp only [bSsChildChainAux_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp
      · exact ih (k + 1) _ a hrest

/-- Every atom occurring in `bRedTreeDecompRule e ctx P R` has arity at most 3, preserving the
arity bound of Theorem 7. -/
theorem bRedTreeDecompRule_maxArity {n : ℕ} (e : Fin n ≃ A) (ctx : RedCtx A) (P : ELP A)
    (R : (primalGraph P).RootedTreeDecomposition m) :
    (bRedTreeDecompRule e ctx P R).maxArity ≤ 3 := by
  rw [NGRule.maxArity_le_iff]
  intro a ha
  rw [mem_bRedTreeDecompRule_atoms_iff] at ha
  rcases ha with ⟨a₀, ha₀, rfl⟩ | hss | ⟨⟨r, idx⟩, _, a₀, ha₀, rfl⟩
  · simp only [NGAtom.arity_mapVars]
    exact Nat.le_trans (bValAtoms_arity_le e ctx a₀ ha₀) (by omega)
  · rw [mem_bSsTreeDecomp_iff] at hss
    rcases hss with ⟨t, ht⟩
    rw [mem_bSsNodeAtoms_iff] at ht
    rcases ht with h1 | h2
    · exact bSsBagChainAux_arity_le t 0 _ _ a h1
    · exact bSsChildChainAux_arity_le t _ 0 _ _ a h2
  · simp only [NGAtom.arity_mapVars]
    exact bSatAtoms_arity_le idx RedVar.x RedVar.y (bitTerm true) r a₀ ha₀

end Arity

/-! ### Semantic Soundness and Completeness of `bSsTreeDecomp` -/

section Semantics

variable {A : Type u} {m : ℕ}

private theorem eval_bitTermTD (θ : TDVar A m → RedDom A) (b : Bool) :
    (bitTermTD b).eval RedDom.ofBit RedDom.asBit θ = some (.bit b) := by
  simp [bitTermTD]

private theorem list_mapM_append_eq_some_iff {α β : Type*} (f : α → Option β)
    (l₁ l₂ : List α) (bs : List β) :
    (l₁ ++ l₂).mapM f = some bs ↔
      ∃ b₁ b₂, l₁.mapM f = some b₁ ∧ l₂.mapM f = some b₂ ∧ bs = b₁ ++ b₂ := by
  induction l₁ generalizing bs with
  | nil =>
    simp only [List.nil_append, List.mapM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · intro h; exact ⟨[], bs, rfl, h, rfl⟩
    · rintro ⟨_, b₂, rfl, h2, rfl⟩; exact h2
  | cons x xs ih =>
    simp only [List.cons_append, List.mapM_cons]
    constructor
    · intro h
      cases hx : f x with
      | none => simp [hx] at h
      | some y =>
        cases hxs : (xs ++ l₂).mapM f with
        | none => simp [hx, hxs] at h
        | some ys =>
          simp only [hx, hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          obtain ⟨b₁, b₂, hb1, hb2, rfl⟩ := (ih ys).1 hxs
          exact ⟨y :: b₁, b₂, by simp [hb1], hb2, rfl⟩
    · rintro ⟨b₁, b₂, hb1, hb2, rfl⟩
      cases hx : f x with
      | none => simp [hx] at hb1
      | some y =>
        cases hxs : xs.mapM f with
        | none => simp [hx, hxs] at hb1
        | some ys =>
          simp only [hx, hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hb1
          subst hb1
          have hcat : (xs ++ l₂).mapM f = some (ys ++ b₂) :=
            (ih (ys ++ b₂)).2 ⟨ys, b₂, hxs, hb2, rfl⟩
          simp [hcat]

private theorem list_mapM_flatMap_split {α β γ : Type*} {f : α → Option β}
    {l : List γ} {g : γ → List α} {bs : List β}
    (h : (l.flatMap g).mapM f = some bs) :
    ∀ x ∈ l, ∃ bx, (g x).mapM f = some bx ∧ ∀ b ∈ bx, b ∈ bs := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨b₁, b₂, hb1, hb2, rfl⟩ := (list_mapM_append_eq_some_iff f (g y) (ys.flatMap g) bs).1 h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hys
    · exact ⟨b₁, hb1, fun b hb ↦ List.mem_append_left _ hb⟩
    · obtain ⟨bx, hbx, hsub⟩ := ih hb2 x hys
      exact ⟨bx, hbx, fun b hb ↦ List.mem_append_right _ (hsub b hb)⟩

private theorem list_mapM_flatMap_combine {α β γ : Type*} {f : α → Option β}
    {l : List γ} {g : γ → List α} {I : Set β}
    (h : ∀ x ∈ l, ∃ bx, (g x).mapM f = some bx ∧ ∀ b ∈ bx, b ∈ I) :
    ∃ bs, (l.flatMap g).mapM f = some bs ∧ ∀ b ∈ bs, b ∈ I := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨b₁, hb1, hb1I⟩ := h y (List.mem_cons_self ..)
    obtain ⟨b₂, hb2, hb2I⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    refine ⟨b₁ ++ b₂, ?_, fun b hb ↦ (List.mem_append.1 hb).elim (hb1I b) (hb2I b)⟩
    rw [List.flatMap_cons, list_mapM_append_eq_some_iff]
    exact ⟨b₁, b₂, hb1, hb2, rfl⟩

private theorem bSsBagChainAux_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hBase : HasBaseTables P Φ I)
    {θ : TDVar A m → RedDom A} {X Y : A → Bool}
    (hX : ∀ a, θ (.inl (.x a)) = .bit (X a)) (hY : ∀ a, θ (.inl (.y a)) = .bit (Y a))
    (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m) (bprev : Bool)
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit bprev))
    (L : List A) {gs : List (RedGroundAtom A)}
    (hgs : (bSsBagChainAux t j prev L).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hI : ∀ g ∈ gs, g ∈ I) :
    (∀ a ∈ L, Y a = true → X a = true) ∧
    ((if L.length = 0 then prev else .var (.inr (.bagAcc t (j + L.length)))).eval
      RedDom.ofBit RedDom.asBit θ =
        some (.bit (bprev || L.any fun a ↦ X a && !Y a))) := by
  induction L generalizing j prev bprev gs with
  | nil =>
    simp only [List.length_nil, ↓reduceIte, List.any_nil, Bool.or_false]
    exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, hprev⟩
  | cons a rest ih =>
    simp only [bSsBagChainAux, List.cons_append, List.nil_append] at hgs
    obtain ⟨g1, g2, gr, hg1, hg2, hgr, rfl⟩ : ∃ g1 g2 gr,
        (ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a)))).eval RedDom.ofBit RedDom.asBit θ =
          some g1 ∧
        (ngOrTD prev (.bitSub (.var (.inl (.x a))) (.var (.inl (.y a))))
          (.var (.inr (.bagAcc t (j + 1))))).eval RedDom.ofBit RedDom.asBit θ = some g2 ∧
        (bSsBagChainAux t (j + 1) (.var (.inr (.bagAcc t (j + 1)))) rest).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gr ∧
        gs = g1 :: g2 :: gr := by
      cases h1 : (ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a)))).eval
          RedDom.ofBit RedDom.asBit θ with
      | none => simp [h1] at hgs
      | some g1 =>
        cases h2 : (ngOrTD prev (.bitSub (.var (.inl (.x a))) (.var (.inl (.y a))))
            (.var (.inr (.bagAcc t (j + 1))))).eval RedDom.ofBit RedDom.asBit θ with
        | none => simp [h1, h2] at hgs
        | some g2 =>
          cases h3 : (bSsBagChainAux t (j + 1) (.var (.inr (.bagAcc t (j + 1)))) rest).mapM
              (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
          | none => simp [h1, h2, h3] at hgs
          | some gr =>
            simp [h1, h2, h3] at hgs
            exact ⟨g1, g2, gr, rfl, rfl, rfl, hgs.symm⟩
    have hg1Eq : g1 = ⟨.leq, [.bit (Y a), .bit (X a)]⟩ := Option.some.inj
      (hg1.symm.trans (NGAtom.eval_pair (by simp [hY a]) (by simp [hX a])))
    obtain ⟨b₁, b₂, e1, e2, hle⟩ := (hBase.leq_iff _ _).1 (hg1Eq ▸ hI g1 (by simp))
    cases e1; cases e2
    have hsub : (NGTerm.bitSub (.var (.inl (.x a))) (.var (.inl (.y a)))).eval
        RedDom.ofBit RedDom.asBit θ = some (.bit (X a && !Y a)) := by
      simpa [RedDom.ofBit_eq] using NGTerm.eval_bitSub_of_asBit (ofBit := RedDom.ofBit)
        (asBit := RedDom.asBit) (θ := θ) (d₁ := .bit (X a)) (d₂ := .bit (Y a))
        (b₁ := X a) (b₂ := Y a) (by simp [hX a]) (by simp [hY a])
        (RedDom.asBit_bit _) (RedDom.asBit_bit _) hle
    have hg2Eq : g2 = ⟨.or, [.bit bprev, .bit (X a && !Y a), θ (.inr (.bagAcc t (j + 1)))]⟩ :=
      Option.some.inj (hg2.symm.trans (NGAtom.eval_triple hprev hsub (NGTerm.eval_var ..)))
    obtain ⟨o1, o2, o3, eo1, eo2, eo3, hor⟩ := (hBase.or_iff _ _ _).1 (hg2Eq ▸ hI g2 (by simp))
    cases eo1; cases eo2
    have hnext : (NGTerm.var (.inr (.bagAcc t (j + 1)))).eval RedDom.ofBit RedDom.asBit θ =
        some (.bit (bprev || (X a && !Y a))) := by
      simp [eo3, hor]
    obtain ⟨hrestLe, hrestOut⟩ := ih (j + 1) _ (bprev || (X a && !Y a)) hnext hgr
      (fun g hg ↦ hI g (by simp [hg]))
    constructor
    · intro x hx hy
      rcases List.mem_cons.1 hx with rfl | hx'
      · rw [hy] at hle; cases hxa : X x <;> simp_all
      · exact hrestLe x hx' hy
    · cases rest with
      | nil => simpa using hnext
      | cons r' rs' =>
        have hlen : (a :: r' :: rs').length ≠ 0 := by simp
        have hlen' : (r' :: rs').length ≠ 0 := by simp
        have hadd : j + (a :: r' :: rs').length = j + 1 + (r' :: rs').length := by
          simp only [List.length_cons]; omega
        simp only [hlen, ↓reduceIte, hadd, List.any_cons]
        simpa [hlen', Bool.or_assoc] using hrestOut

private theorem bSsBagChainAux_complete {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hBase : HasBaseTables P Φ I)
    {θ : TDVar A m → RedDom A} {X Y : A → Bool}
    (hX : ∀ a, θ (.inl (.x a)) = .bit (X a)) (hY : ∀ a, θ (.inl (.y a)) = .bit (Y a))
    (t : Fin (m + 1)) (j : ℕ) (prev : TDTerm A m) (bprev : Bool)
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit bprev))
    (L : List A) (hLe : ∀ a ∈ L, Y a = true → X a = true)
    (hAcc : ∀ k, k < L.length →
      θ (.inr (.bagAcc t (j + k + 1))) =
        .bit (bprev || (L.take (k + 1)).any fun a ↦ X a && !Y a)) :
    ∃ gs, (bSsBagChainAux t j prev L).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  induction L generalizing j prev bprev with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a rest ih =>
    have hleA : (!Y a || X a) = true := by
      cases hy : Y a
      · rfl
      · simp [hLe a (List.mem_cons_self ..) hy]
    have hg1 : (ngLeqTD (.var (.inl (.y a))) (.var (.inl (.x a)))).eval
        RedDom.ofBit RedDom.asBit θ = some ⟨.leq, [.bit (Y a), .bit (X a)]⟩ :=
      NGAtom.eval_pair (by simp [hY a]) (by simp [hX a])
    have hg1I : (⟨.leq, [.bit (Y a), .bit (X a)]⟩ : RedGroundAtom A) ∈ I :=
      (hBase.leq_iff ..).2 ⟨Y a, X a, rfl, rfl, hleA⟩
    have hsub : (NGTerm.bitSub (.var (.inl (.x a))) (.var (.inl (.y a)))).eval
        RedDom.ofBit RedDom.asBit θ = some (.bit (X a && !Y a)) := by
      simpa [RedDom.ofBit_eq] using NGTerm.eval_bitSub_of_asBit (ofBit := RedDom.ofBit)
        (asBit := RedDom.asBit) (θ := θ) (d₁ := .bit (X a)) (d₂ := .bit (Y a))
        (b₁ := X a) (b₂ := Y a) (by simp [hX a]) (by simp [hY a])
        (RedDom.asBit_bit _) (RedDom.asBit_bit _) hleA
    have hAcc0 : θ (.inr (.bagAcc t (j + 1))) = .bit (bprev || (X a && !Y a)) := by
      simpa using hAcc 0 (by simp)
    have hg2 : (ngOrTD prev (.bitSub (.var (.inl (.x a))) (.var (.inl (.y a))))
        (.var (.inr (.bagAcc t (j + 1))))).eval RedDom.ofBit RedDom.asBit θ =
        some ⟨.or, [.bit bprev, .bit (X a && !Y a), .bit (bprev || (X a && !Y a))]⟩ :=
      NGAtom.eval_triple hprev hsub (by simp [hAcc0])
    have hg2I : (⟨.or, [.bit bprev, .bit (X a && !Y a), .bit (bprev || (X a && !Y a))]⟩ :
        RedGroundAtom A) ∈ I :=
      (hBase.or_iff ..).2 ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    have hnext : (NGTerm.var (.inr (.bagAcc t (j + 1)))).eval RedDom.ofBit RedDom.asBit θ =
        some (.bit (bprev || (X a && !Y a))) := by simp [hAcc0]
    obtain ⟨gr, hgr, hgrI⟩ := ih (j + 1) _ (bprev || (X a && !Y a)) hnext
      (fun x hx ↦ hLe x (List.mem_cons_of_mem _ hx)) (fun k hk ↦ by
        have h' := hAcc (k + 1) (by simp only [List.length_cons]; omega)
        have hidx : j + (k + 1) + 1 = j + 1 + k + 1 := by omega
        rw [hidx] at h'
        simpa [List.take_succ_cons, List.any_cons, Bool.or_assoc] using h')
    refine ⟨⟨.leq, [.bit (Y a), .bit (X a)]⟩ ::
      ⟨.or, [.bit bprev, .bit (X a && !Y a), .bit (bprev || (X a && !Y a))]⟩ :: gr, ?_, ?_⟩
    · simp [bSsBagChainAux, hg1, hg2, hgr]
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | hg'
      · exact hg1I
      · exact hg2I
      · exact hgrI g hg'

private theorem bSsChildChainAux_sound {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hBase : HasBaseTables P Φ I)
    {θ : TDVar A m → RedDom A} {F : Fin (m + 1) → Bool}
    (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ) (prev : TDTerm A m) (bprev : Bool)
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit bprev))
    (cs : List (Fin (m + 1))) (hF : ∀ c ∈ cs, θ (.inr (.nodeFlag c)) = .bit (F c))
    {gs : List (RedGroundAtom A)}
    (hgs : (bSsChildChainAux t target k prev cs).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hI : ∀ g ∈ gs, g ∈ I) :
    target.eval RedDom.ofBit RedDom.asBit θ = some (.bit (bprev || cs.any F)) := by
  induction cs generalizing k prev bprev gs with
  | nil =>
    simp only [bSsChildChainAux, List.mapM_cons, List.mapM_nil] at hgs
    cases h1 : (ngOrTD prev (bitTermTD false) target).eval RedDom.ofBit RedDom.asBit θ with
    | none => simp [h1] at hgs
    | some g =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at hgs
      subst hgs
      obtain ⟨_, hargs⟩ := (NGAtom.eval_eq_some_iff ..).1 h1
      cases ht : target.eval RedDom.ofBit RedDom.asBit θ with
      | none => simp [ngOrTD, hprev, eval_bitTermTD, ht] at hargs
      | some dt =>
        have hgEq : g = ⟨.or, [.bit bprev, .bit false, dt]⟩ := Option.some.inj
          (h1.symm.trans (NGAtom.eval_triple hprev (eval_bitTermTD θ false) ht))
        obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (hBase.or_iff ..).1 (hgEq ▸ hI g (by simp))
        cases e1; cases e2
        simp [e3, ← hor]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [bSsChildChainAux, List.mapM_cons, List.mapM_nil] at hgs
      cases h1 : (ngOrTD prev (.var (.inr (.nodeFlag c))) target).eval
          RedDom.ofBit RedDom.asBit θ with
      | none => simp [h1] at hgs
      | some g =>
        simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at hgs
        subst hgs
        obtain ⟨_, hargs⟩ := (NGAtom.eval_eq_some_iff ..).1 h1
        have hc : (NGTerm.var (.inr (.nodeFlag c))).eval RedDom.ofBit RedDom.asBit θ =
            some (.bit (F c)) := by simp [hF c (by simp)]
        cases ht : target.eval RedDom.ofBit RedDom.asBit θ with
        | none => simp [ngOrTD, hprev, hc, ht] at hargs
        | some dt =>
          have hgEq : g = ⟨.or, [.bit bprev, .bit (F c), dt]⟩ := Option.some.inj
            (h1.symm.trans (NGAtom.eval_triple hprev hc ht))
          obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (hBase.or_iff ..).1 (hgEq ▸ hI g (by simp))
          cases e1; cases e2
          simp [e3, ← hor]
    | cons c' rest' =>
      simp only [bSsChildChainAux, List.mapM_cons] at hgs
      cases h1 : (ngOrTD prev (.var (.inr (.nodeFlag c)))
          (.var (.inr (.childAcc t (k + 1))))).eval RedDom.ofBit RedDom.asBit θ with
      | none => simp [h1] at hgs
      | some g1 =>
        cases h2 : (bSsChildChainAux t target (k + 1) (.var (.inr (.childAcc t (k + 1))))
            (c' :: rest')).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
        | none => simp [h1, h2] at hgs
        | some gr =>
          simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hgs
          subst hgs
          have hc : (NGTerm.var (.inr (.nodeFlag c))).eval RedDom.ofBit RedDom.asBit θ =
              some (.bit (F c)) := by simp [hF c (by simp)]
          have hg1Eq : g1 = ⟨.or, [.bit bprev, .bit (F c), θ (.inr (.childAcc t (k + 1)))]⟩ :=
            Option.some.inj (h1.symm.trans (NGAtom.eval_triple hprev hc (NGTerm.eval_var ..)))
          obtain ⟨b₁, b₂, b₃, e1, e2, e3, hor⟩ := (hBase.or_iff ..).1 (hg1Eq ▸ hI g1 (by simp))
          cases e1; cases e2
          have hnext : (NGTerm.var (.inr (.childAcc t (k + 1)))).eval
              RedDom.ofBit RedDom.asBit θ = some (.bit (bprev || F c)) := by
            simp [e3, hor]
          have hres := ih (k + 1) _ (bprev || F c) hnext
            (fun x hx ↦ hF x (List.mem_cons_of_mem _ hx)) h2 (fun g hg ↦ hI g (by simp [hg]))
          simpa [List.any_cons, Bool.or_assoc] using hres

private theorem bSsChildChainAux_complete {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (hBase : HasBaseTables P Φ I)
    {θ : TDVar A m → RedDom A} {F : Fin (m + 1) → Bool}
    (t : Fin (m + 1)) (target : TDTerm A m) (k : ℕ) (prev : TDTerm A m) (bprev : Bool)
    (hprev : prev.eval RedDom.ofBit RedDom.asBit θ = some (.bit bprev))
    (cs : List (Fin (m + 1))) (hF : ∀ c ∈ cs, θ (.inr (.nodeFlag c)) = .bit (F c))
    (htarget : target.eval RedDom.ofBit RedDom.asBit θ = some (.bit (bprev || cs.any F)))
    (hAcc : ∀ j, j + 1 < cs.length →
      θ (.inr (.childAcc t (k + j + 1))) = .bit (bprev || (cs.take (j + 1)).any F)) :
    ∃ gs, (bSsChildChainAux t target k prev cs).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I := by
  induction cs generalizing k prev bprev with
  | nil =>
    have ht' : target.eval RedDom.ofBit RedDom.asBit θ = some (.bit bprev) := by
      simpa using htarget
    have hg : (ngOrTD prev (bitTermTD false) target).eval RedDom.ofBit RedDom.asBit θ =
        some ⟨.or, [.bit bprev, .bit false, .bit bprev]⟩ :=
      NGAtom.eval_triple hprev (eval_bitTermTD θ false) ht'
    refine ⟨[⟨.or, [.bit bprev, .bit false, .bit bprev]⟩], by simp [bSsChildChainAux, hg], ?_⟩
    intro g hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    subst hg'
    exact (hBase.or_iff ..).2 ⟨bprev, false, bprev, rfl, rfl, rfl, by simp⟩
  | cons c rest ih =>
    cases rest with
    | nil =>
      have ht' : target.eval RedDom.ofBit RedDom.asBit θ = some (.bit (bprev || F c)) := by
        simpa using htarget
      have hc : (NGTerm.var (.inr (.nodeFlag c))).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit (F c)) := by simp [hF c (by simp)]
      have hg : (ngOrTD prev (.var (.inr (.nodeFlag c))) target).eval
          RedDom.ofBit RedDom.asBit θ =
          some ⟨.or, [.bit bprev, .bit (F c), .bit (bprev || F c)]⟩ :=
        NGAtom.eval_triple hprev hc ht'
      refine ⟨[⟨.or, [.bit bprev, .bit (F c), .bit (bprev || F c)]⟩],
        by simp [bSsChildChainAux, hg], ?_⟩
      intro g hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      subst hg'
      exact (hBase.or_iff ..).2 ⟨bprev, F c, bprev || F c, rfl, rfl, rfl, rfl⟩
    | cons c' rest' =>
      have hc : (NGTerm.var (.inr (.nodeFlag c))).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit (F c)) := by simp [hF c (by simp)]
      have hAcc0 : θ (.inr (.childAcc t (k + 1))) = .bit (bprev || F c) := by
        simpa using hAcc 0 (by simp)
      have hg1 : (ngOrTD prev (.var (.inr (.nodeFlag c)))
          (.var (.inr (.childAcc t (k + 1))))).eval RedDom.ofBit RedDom.asBit θ =
          some ⟨.or, [.bit bprev, .bit (F c), .bit (bprev || F c)]⟩ :=
        NGAtom.eval_triple hprev hc (by simp [hAcc0])
      have hnext : (NGTerm.var (.inr (.childAcc t (k + 1)))).eval
          RedDom.ofBit RedDom.asBit θ = some (.bit (bprev || F c)) := by simp [hAcc0]
      obtain ⟨gr, hgr, hgrI⟩ := ih (k + 1) _ (bprev || F c) hnext
        (fun x hx ↦ hF x (List.mem_cons_of_mem _ hx))
        (by simpa [List.any_cons, Bool.or_assoc] using htarget)
        (fun j hj ↦ by
          have h' := hAcc (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
          have hidx : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
          rw [hidx] at h'
          simpa [List.take_succ_cons, List.any_cons, Bool.or_assoc] using h')
      refine ⟨⟨.or, [.bit bprev, .bit (F c), .bit (bprev || F c)]⟩ :: gr,
        by simp [bSsChildChainAux, hg1, hgr], ?_⟩
      intro g hg'
      rcases List.mem_cons.1 hg' with rfl | hg''
      · exact (hBase.or_iff ..).2 ⟨bprev, F c, bprev || F c, rfl, rfl, rfl, rfl⟩
      · exact hgrI g hg''

/-- Soundness of `bSsTreeDecomp R`: any grounding into a base interpretation `I` forces
`{a | Y a = true} ⊂ {a | X a = true}`. -/
theorem bSsTreeDecomp_sound {P : ELP A} {Φ : Set (EpistemicLit A)} {I : Set (RedGroundAtom A)}
    (R : (primalGraph P).RootedTreeDecomposition m) (hBase : HasBaseTables P Φ I)
    {θ : TDVar A m → RedDom A} {X Y : A → Bool}
    (hX : ∀ a, θ (.inl (.x a)) = .bit (X a)) (hY : ∀ a, θ (.inl (.y a)) = .bit (Y a))
    {gs : List (RedGroundAtom A)}
    (hgs : (bSsTreeDecomp R).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs)
    (hI : ∀ g ∈ gs, g ∈ I) :
    { a | Y a = true } ⊂ { a | X a = true } := by
  classical
  have hNode : ∀ t : Fin (m + 1), ∃ gt,
      (bSsNodeAtoms t (R.bag t).toList (R.children t).toList).mapM
        (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gt ∧ ∀ g ∈ gt, g ∈ I := fun t ↦ by
    obtain ⟨gt, hgt, hsub⟩ := list_mapM_flatMap_split hgs t (List.mem_finRange t)
    exact ⟨gt, hgt, fun g hg ↦ hI g (hsub g hg)⟩
  let F : Fin (m + 1) → Bool := fun t ↦ decide (∃ a ∈ R.subtreeVerts t, X a = true ∧ Y a = false)
  have hF_iff : ∀ t, F t = true ↔ ∃ a ∈ R.subtreeVerts t, X a = true ∧ Y a = false := by
    intro t; simp [F]
  have hDown : ∀ d : ℕ, ∀ t : Fin (m + 1), m - t.val = d →
      (∀ a ∈ R.bag t, Y a = true → X a = true) ∧
      (bSsNodeTarget t).eval RedDom.ofBit RedDom.asBit θ = some (.bit (F t)) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro t htd
      obtain ⟨gt, hgt, hgtI⟩ := hNode t
      unfold bSsNodeAtoms at hgt
      obtain ⟨g1, g2, hg1, hg2, rfl⟩ := (list_mapM_append_eq_some_iff ..).1 hgt
      obtain ⟨hBagLe, hBagOut⟩ := bSsBagChainAux_sound hBase hX hY t 0 (bitTermTD false) false
        (eval_bitTermTD θ false) (R.bag t).toList hg1
        (fun g hg ↦ hgtI g (List.mem_append_left _ hg))
      have hBagOut' : (bSsBagOut t (R.bag t).toList).eval RedDom.ofBit RedDom.asBit θ =
          some (.bit ((R.bag t).toList.any fun a ↦ X a && !Y a)) := by
        simpa [bSsBagOut] using hBagOut
      have hChildren : ∀ c ∈ (R.children t).toList, θ (.inr (.nodeFlag c)) = .bit (F c) := by
        intro c hc
        have hcMem : c ∈ R.children t := Finset.mem_toList.1 hc
        have hlt : t < c := R.lt_of_mem_children hcMem
        have hcNe : c ≠ 0 := (R.mem_children.1 hcMem).1
        have hltD : m - c.val < d := by have := c.isLt; omega
        have hTargetC := (ih (m - c.val) hltD c rfl).2
        simpa [bSsNodeTarget, hcNe] using hTargetC
      have hTarget := bSsChildChainAux_sound hBase t (bSsNodeTarget t) 0 _ _ hBagOut'
        (R.children t).toList hChildren hg2 (fun g hg ↦ hgtI g (List.mem_append_right _ hg))
      have hEqF : (((R.bag t).toList.any fun a ↦ X a && !Y a) ||
          (R.children t).toList.any F) = F t := by
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          Finset.mem_toList, hF_iff]
        constructor
        · rintro (⟨a, ha, hx, hy⟩ | ⟨c, hc, a, ha, hx, hy⟩)
          · exact ⟨a, R.bag_subset_subtreeVerts t ha, hx, hy⟩
          · exact ⟨a, R.subtreeVerts_subset_of_mem_children hc ha, hx, hy⟩
        · rintro ⟨a, ha, hx, hy⟩
          by_cases hab : a ∈ R.bag t
          · exact Or.inl ⟨a, hab, hx, hy⟩
          · obtain ⟨c, hc, hac⟩ := R.exists_mem_children_of_mem_subtreeVerts ha hab
            exact Or.inr ⟨c, hc, a, hac, hx, hy⟩
      refine ⟨fun a ha ↦ hBagLe a (Finset.mem_toList.2 ha), ?_⟩
      simpa [hEqF] using hTarget
  have hSub : { a | Y a = true } ⊆ { a | X a = true } := by
    intro a ha
    obtain ⟨t, ht⟩ := R.exists_mem_bag a
    exact (hDown (m - t.val) t rfl).1 a ht ha
  have hRoot := (hDown (m - (0 : Fin (m + 1)).val) 0 rfl).2
  have hF0 : F 0 = true := by
    have h1 : (bitTermTD (A := A) (m := m) true).eval RedDom.ofBit RedDom.asBit θ =
        some (.bit (F 0)) := by simpa [bSsNodeTarget] using hRoot
    rw [eval_bitTermTD, Option.some.injEq, RedDom.bit.injEq] at h1
    exact h1.symm
  obtain ⟨a, _, hXa, hYa⟩ := (hF_iff 0).1 hF0
  refine ⟨hSub, fun hXsubY ↦ ?_⟩
  have : Y a = true := hXsubY hXa
  rw [this] at hYa; cases hYa

/-- Witness substitution for `bSsTreeDecomp R` given `(X, Y)` with `Y ⊂ X`. -/
noncomputable def bSsTDWitnessSubst {P : ELP A} (R : (primalGraph P).RootedTreeDecomposition m)
    (base : RedVar A → RedDom A) (X Y : A → Bool) : TDVar A m → RedDom A
  | .inl v => base v
  | .inr (.nodeFlag t) =>
      .bit (decide (∃ a ∈ R.subtreeVerts t, X a = true ∧ Y a = false))
  | .inr (.bagAcc t j) =>
      .bit (((R.bag t).toList.take j).any fun a ↦ X a && !Y a)
  | .inr (.childAcc t k) =>
      .bit ((((R.bag t).toList).any fun a ↦ X a && !Y a) ||
        (((R.children t).toList.take k).any fun c ↦
          decide (∃ a ∈ R.subtreeVerts c, X a = true ∧ Y a = false)))

/-- Completeness of `bSsTreeDecomp R`: whenever `{a | Y a = true} ⊂ {a | X a = true}`, the
witness substitution grounds `bSsTreeDecomp R` into any base interpretation `I`. -/
theorem bSsTreeDecomp_complete {P : ELP A} {Φ : Set (EpistemicLit A)} {I : Set (RedGroundAtom A)}
    (R : (primalGraph P).RootedTreeDecomposition m) (hBase : HasBaseTables P Φ I)
    {base : RedVar A → RedDom A} {X Y : A → Bool}
    (hX : ∀ a, base (.x a) = .bit (X a)) (hY : ∀ a, base (.y a) = .bit (Y a))
    (hStrict : { a | Y a = true } ⊂ { a | X a = true }) :
    ∃ gs, (bSsTreeDecomp R).mapM
      (NGAtom.eval RedDom.ofBit RedDom.asBit (bSsTDWitnessSubst R base X Y)) = some gs ∧
      ∀ g ∈ gs, g ∈ I := by
  classical
  let θ := bSsTDWitnessSubst R base X Y
  let F : Fin (m + 1) → Bool := fun t ↦ decide (∃ a ∈ R.subtreeVerts t, X a = true ∧ Y a = false)
  have hF_iff : ∀ t, F t = true ↔ ∃ a ∈ R.subtreeVerts t, X a = true ∧ Y a = false := by
    intro t; simp [F]
  have hLe : ∀ a, Y a = true → X a = true := fun a ha ↦ hStrict.1 ha
  have hF0 : F 0 = true := by
    rw [hF_iff]
    by_contra hnone
    push Not at hnone
    apply hStrict.2
    intro a ha
    have hYa := hnone a (R.mem_subtreeVerts_zero a) ha
    cases hy : Y a
    · exact (hYa hy).elim
    · exact hy
  apply list_mapM_flatMap_combine
  intro t _
  obtain ⟨g1, hg1, hg1I⟩ := bSsBagChainAux_complete hBase (θ := θ) hX hY t 0 (bitTermTD false)
    false (eval_bitTermTD θ false) (R.bag t).toList (fun a _ ↦ hLe a) (fun k _ ↦ by
      simp [θ, bSsTDWitnessSubst])
  have hBagOut : (bSsBagOut t (R.bag t).toList).eval RedDom.ofBit RedDom.asBit θ =
      some (.bit ((R.bag t).toList.any fun a ↦ X a && !Y a)) := by
    unfold bSsBagOut
    split_ifs with hlen
    · have hnil : (R.bag t).toList = [] := List.eq_nil_of_length_eq_zero hlen
      simp [hnil, eval_bitTermTD]
    · simp only [NGTerm.eval_var, θ, bSsTDWitnessSubst, List.take_length]
  have hEqF : (((R.bag t).toList.any fun a ↦ X a && !Y a) ||
      (R.children t).toList.any F) = F t := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Finset.mem_toList, hF_iff]
    constructor
    · rintro (⟨a, ha, hx, hy⟩ | ⟨c, hc, a, ha, hx, hy⟩)
      · exact ⟨a, R.bag_subset_subtreeVerts t ha, hx, hy⟩
      · exact ⟨a, R.subtreeVerts_subset_of_mem_children hc ha, hx, hy⟩
    · rintro ⟨a, ha, hx, hy⟩
      by_cases hab : a ∈ R.bag t
      · exact Or.inl ⟨a, hab, hx, hy⟩
      · obtain ⟨c, hc, hac⟩ := R.exists_mem_children_of_mem_subtreeVerts ha hab
        exact Or.inr ⟨c, hc, a, hac, hx, hy⟩
  have hTarget : (bSsNodeTarget t).eval RedDom.ofBit RedDom.asBit θ =
      some (.bit (((R.bag t).toList.any fun a ↦ X a && !Y a) ||
        (R.children t).toList.any F)) := by
    rw [hEqF]
    unfold bSsNodeTarget
    split_ifs with ht0
    · subst ht0; simp [eval_bitTermTD, hF0]
    · simp [θ, bSsTDWitnessSubst, F]
  obtain ⟨g2, hg2, hg2I⟩ := bSsChildChainAux_complete hBase (θ := θ) (F := F) t
    (bSsNodeTarget t) 0 _ _ hBagOut (R.children t).toList (fun c _ ↦ by
      simp [θ, bSsTDWitnessSubst, F]) hTarget (fun j _ ↦ by
      simp [θ, bSsTDWitnessSubst, F])
  refine ⟨g1 ++ g2, NGRule.list_mapM_eval_append hg1 hg2, fun g hg ↦ ?_⟩
  exact (List.mem_append.1 hg).elim (hg1I g) (hg2I g)

/-- **Semantic Equivalence of Tree-Decomposition `B_ss`** (Section 3.2, lines 1137–1141):
`bSsTreeDecomp R` is groundable into `I` (for fixed `X, Y`) iff
`{a | Y a = true} ⊂ {a | X a = true}`. -/
theorem bSsTreeDecomp_iff {P : ELP A} {Φ : Set (EpistemicLit A)} {I : Set (RedGroundAtom A)}
    (R : (primalGraph P).RootedTreeDecomposition m) (hBase : HasBaseTables P Φ I)
    (X Y : A → Bool) :
    (∃ θ : TDVar A m → RedDom A,
      (∀ a, θ (.inl (.x a)) = .bit (X a)) ∧
      (∀ a, θ (.inl (.y a)) = .bit (Y a)) ∧
      ∃ gs, (bSsTreeDecomp R).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I) ↔
      ({ a | Y a = true } ⊂ { a | X a = true }) := by
  constructor
  · rintro ⟨θ, hX, hY, gs, hgs, hI⟩
    exact bSsTreeDecomp_sound R hBase hX hY hgs hI
  · intro hStrict
    let base : RedVar A → RedDom A
      | .x a => .bit (X a)
      | .y a => .bit (Y a)
      | _ => .bit false
    obtain ⟨gs, hgs, hI⟩ := bSsTreeDecomp_complete R hBase (base := base)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hStrict
    exact ⟨bSsTDWitnessSubst R base X Y, fun _ ↦ rfl, fun _ ↦ rfl, gs, hgs, hI⟩

/-- Direct equivalence between `bSsTreeDecomp R` (Section 3.2) and the chain-based `bSsAtoms e`
(Section 3.1). -/
theorem bSsTreeDecomp_equiv_bSsAtoms {n : ℕ} {P : ELP A} {Φ : Set (EpistemicLit A)}
    {I : Set (RedGroundAtom A)} (e : Fin n ≃ A)
    (R : (primalGraph P).RootedTreeDecomposition m) (hBase : HasBaseTables P Φ I)
    (X Y : A → Bool) :
    (∃ θ : TDVar A m → RedDom A,
      (∀ a, θ (.inl (.x a)) = .bit (X a)) ∧
      (∀ a, θ (.inl (.y a)) = .bit (Y a)) ∧
      ∃ gs, (bSsTreeDecomp R).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I) ↔
    (∃ θ : RedVar A → RedDom A,
      (∀ a, θ (.x a) = .bit (X a)) ∧
      (∀ a, θ (.y a) = .bit (Y a)) ∧
      ∃ gs, (bSsAtoms e).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I) := by
  rw [bSsTreeDecomp_iff R hBase X Y]
  constructor
  · intro hStrict
    obtain ⟨gs, hgs, hI⟩ := bSsAtoms_complete e (Φb := fun _ ↦ false) hBase hStrict
    exact ⟨redWitnessSubst e P (fun _ ↦ false) X Y, fun _ ↦ by simp, fun _ ↦ by simp, gs, hgs, hI⟩
  · rintro ⟨θ, hX, hY, gs, hgs, hI⟩
    exact bSsAtoms_sound e hBase hX hY hgs hI

end Semantics

end Papers.arxiv_2001_01089
