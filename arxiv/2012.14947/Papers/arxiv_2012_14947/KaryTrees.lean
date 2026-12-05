module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac DeJager, Madeleine Naquin, Frank
   Seidl, Paul Drube, "Colored Motzkin Paths of Higher Order", arXiv:2012.14947,
   https://arxiv.org/abs/2012.14947. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Papers.arxiv_2012_14947.ColoredMotzkin

import Mathlib.Tactic.Linarith

/-!
# Higher-Order Colored Motzkin Paths and Rooted $k$-ary Trees

This module formalizes rooted ordered plane trees on canonical `OrderedTree Unit`, $k$-ary trees
$\mathcal{T}_n^k$ with $n$ edges, and degree-restricted $k$-ary trees $\mathcal{T}_n^{k,S}$ under
standard Lean axioms, and establishes the depth-first edge-preorder bijections with higher-order
colored Motzkin paths.

## Main declarations

- `treeEdgeCount`, `isKaryTree`, `isRestrictedKaryTree`: edge counts and out-degree constraints on
  `OrderedTree Unit`.
- `KaryTree`, `RestrictedKaryTree`, `karyTreeCount`, `restrictedKaryTreeCount`:
  finite types and cardinalities of $n$-edge $k$-ary and $(k, S)$-restricted trees.
- `orderedTreeToSteps`, `karyTreeEquivMotzkin`, `karyTreeCount_eq_coloredMotzkinCount`:
  depth-first traversal bijection between $\mathcal{T}_n^k$ and
  $\mathcal{M}_{n,0}^{k-1}(\vec{1}, \vec{1})$ for $k \ge 2$.
- `treeRestrictedAlpha`, `restrictedKaryTreeEquivMotzkin`,
  `restrictedKaryTreeCount_eq_coloredMotzkinCount`: restriction bijection between
  $\mathcal{T}_n^{k,S}$ and $\mathcal{M}_{n,0}^{k-1}(\vec{\alpha}_S, \vec{\alpha}_S)$ for
  $S \subseteq \{0, \dots, k - 1\}$ with $0 \in S$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2012.14947`):
- Section , Proposition : `KaryTree`, `karyTreeCount`, `orderedTreeToSteps`, `karyTreeEquivMotzkin`,
  `karyTreeCount_eq_coloredMotzkinCount`.
- Section , Corollary : `RestrictedKaryTree`, `restrictedKaryTreeCount`, `treeRestrictedAlpha`,
  `restrictedKaryTreeEquivMotzkin`, `restrictedKaryTreeCount_eq_coloredMotzkinCount`.
  Note that a non-leaf vertex with $m \in \{1, \dots, k - 1\}$ children produces down step
  $D_{m-1}$, so $D_i$ ($0 \le i < k - 1$) corresponds to $i + 1 \in S$, while leaves have $0$
  children and require $0 \in S$.
-/

public section

namespace Papers.arxiv_2012_14947

open Finset

/-! ### Rooted Ordered Trees and $k$-ary Trees on `OrderedTree Unit` -/

@[simp]
theorem orderedTree_unit_node_children (t : OrderedTree Unit) :
    OrderedTree.node () t.children = t := by
  rcases t with ⟨⟨⟩, cs⟩
  rfl

/-- Total number of edges in an unlabeled rooted ordered tree (`t.nodeCount - 1`). -/
@[expose] def treeEdgeCount (t : OrderedTree Unit) : ℕ :=
  t.nodeCount - 1

/-- Defining formula for `treeEdgeCount`. -/
theorem treeEdgeCount_def (t : OrderedTree Unit) :
    treeEdgeCount t = t.nodeCount - 1 :=
  rfl

@[simp]
theorem treeEdgeCount_node_nil (l : Unit) :
    treeEdgeCount (OrderedTree.node l []) = 0 := by
  simp [treeEdgeCount]

@[simp]
theorem treeEdgeCount_node_cons (l : Unit) (c : OrderedTree Unit)
    (cs : List (OrderedTree Unit)) :
    treeEdgeCount (OrderedTree.node l (c :: cs)) =
      1 + treeEdgeCount c + treeEdgeCount (OrderedTree.node l cs) := by
  have hc := c.one_le_nodeCount
  simp only [treeEdgeCount, OrderedTree.nodeCount_node, List.map_cons, List.sum_cons]
  omega

theorem treeEdgeCount_node_unit (l : Unit) (cs : List (OrderedTree Unit)) :
    treeEdgeCount (OrderedTree.node l cs) = treeEdgeCount (OrderedTree.node () cs) := by
  rcases l with ⟨⟩
  rfl

theorem treeEdgeCount_node (l : Unit) (cs : List (OrderedTree Unit)) :
    treeEdgeCount (OrderedTree.node l cs) = (cs.map fun c ↦ 1 + treeEdgeCount c).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [treeEdgeCount_node_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The root degree of any `OrderedTree Unit` is bounded by its total number of edges. -/
theorem children_length_le_treeEdgeCount (t : OrderedTree Unit) :
    t.children.length ≤ treeEdgeCount t := by
  rcases t with ⟨⟨⟩, cs⟩
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [OrderedTree.children_node, List.length_cons, treeEdgeCount_node_cons] at ih ⊢
    omega

/-- `isKaryTree k t` holds when every vertex of `t : OrderedTree Unit` has at most `k`
children. -/
@[expose] def isKaryTree (k : ℕ) : OrderedTree Unit → Prop
  | .node _ children => children.length ≤ k ∧ ∀ c ∈ children, isKaryTree k c

@[simp]
theorem isKaryTree_node_nil (k : ℕ) (l : Unit) : isKaryTree k (OrderedTree.node l []) := by
  simp [isKaryTree]

theorem isKaryTree_node (k : ℕ) (l : Unit) (children : List (OrderedTree Unit)) :
    isKaryTree k (OrderedTree.node l children) ↔
      children.length ≤ k ∧ ∀ c ∈ children, isKaryTree k c := by
  simp [isKaryTree]

@[simp]
theorem isKaryTree_node_cons (k : ℕ) (l : Unit) (c : OrderedTree Unit)
    (cs : List (OrderedTree Unit)) :
    isKaryTree k (OrderedTree.node l (c :: cs)) ↔
      1 + cs.length ≤ k ∧ isKaryTree k c ∧ ∀ d ∈ cs, isKaryTree k d := by
  simp only [isKaryTree, List.length_cons, List.mem_cons, forall_eq_or_imp]
  rw [Nat.add_comm cs.length 1]

/-- Decidability of `isKaryTree k`. -/
def decIsKaryTree (k : ℕ) : (t : OrderedTree Unit) → Decidable (isKaryTree k t)
  | .node l [] => isTrue (isKaryTree_node_nil k l)
  | .node l (c :: cs) =>
    match inferInstanceAs (Decidable (1 + cs.length ≤ k)), decIsKaryTree k c,
      decIsKaryTreeList k cs with
    | isTrue h1, isTrue h2, isTrue h3 =>
      isTrue ((isKaryTree_node_cons k l c cs).mpr ⟨h1, h2, h3⟩)
    | isFalse h1, _, _ => isFalse (fun h ↦ h1 ((isKaryTree_node_cons k l c cs).mp h).1)
    | _, isFalse h2, _ => isFalse (fun h ↦ h2 ((isKaryTree_node_cons k l c cs).mp h).2.1)
    | _, _, isFalse h3 => isFalse (fun h ↦ h3 ((isKaryTree_node_cons k l c cs).mp h).2.2)
where
  decIsKaryTreeList (k : ℕ) :
      (cs : List (OrderedTree Unit)) → Decidable (∀ d ∈ cs, isKaryTree k d)
    | [] => isTrue (by simp)
    | d :: ds =>
      match decIsKaryTree k d, decIsKaryTreeList k ds with
      | isTrue h1, isTrue h2 => isTrue fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact h2 x hx
      | isFalse h1, _ => isFalse (fun h ↦ h1 (h d List.mem_cons_self))
      | _, isFalse h2 => isFalse (fun h ↦ h2 (fun x hx ↦ h x (List.mem_cons_of_mem d hx)))

instance instDecidableIsKaryTree (k : ℕ) : DecidablePred (isKaryTree k) := decIsKaryTree k

/-- Monotonicity of `isKaryTree` in the arity bound `k`. -/
theorem isKaryTree_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ {t : OrderedTree Unit}, isKaryTree k₁ t → isKaryTree k₂ t
  | .node l [], _ => isKaryTree_node_nil k₂ l
  | .node l (c :: cs), h => by
    rw [isKaryTree_node_cons] at h ⊢
    exact ⟨le_trans h.1 hk, isKaryTree_mono hk h.2.1, fun d hd ↦ isKaryTree_mono hk (h.2.2 d hd)⟩

private theorem treeEdgeCount_mem_le (l : Unit) :
    ∀ {d : OrderedTree Unit} {cs : List (OrderedTree Unit)},
      d ∈ cs → treeEdgeCount d ≤ treeEdgeCount (OrderedTree.node l cs)
  | _, [], hd => by simp at hd
  | d, x :: xs, hd => by
    simp only [List.mem_cons] at hd
    simp only [treeEdgeCount_node_cons]
    rcases hd with rfl | hd
    · omega
    · have := treeEdgeCount_mem_le l hd; omega

/-- Every `n`-edge ordered tree is `(max n 2)`-ary. -/
theorem isKaryTree_max_two_of_edgeCount_eq : ∀ {t : OrderedTree Unit} {n : ℕ},
    treeEdgeCount t = n → isKaryTree (max n 2) t
  | .node l [], _, _ => isKaryTree_node_nil _ l
  | .node l (c :: cs), n, hn => by
    have hlen := children_length_le_treeEdgeCount (OrderedTree.node l (c :: cs))
    rw [hn] at hlen
    simp only [OrderedTree.children_node, List.length_cons] at hlen
    have hc : isKaryTree (max n 2) c := by
      have h1 := isKaryTree_max_two_of_edgeCount_eq (t := c) rfl
      have hle : max (treeEdgeCount c) 2 ≤ max n 2 := by
        simp only [treeEdgeCount_node_cons] at hn; omega
      exact isKaryTree_mono hle h1
    have hcs : ∀ d ∈ cs, isKaryTree (max n 2) d := by
      intro d hd
      have h1 := isKaryTree_max_two_of_edgeCount_eq (t := d) rfl
      have hdle := treeEdgeCount_mem_le l hd
      have hle : max (treeEdgeCount d) 2 ≤ max n 2 := by
        simp only [treeEdgeCount_node_cons] at hn; omega
      exact isKaryTree_mono hle h1
    rw [isKaryTree_node_cons]
    exact ⟨by omega, hc, hcs⟩

/-- `isRestrictedKaryTree k S t` holds when every vertex of `t : OrderedTree Unit` has either `k`
children or `i` children for some `i ∈ S`. -/
@[expose] def isRestrictedKaryTree (k : ℕ) (S : Finset ℕ) : OrderedTree Unit → Prop
  | .node _ children =>
    (children.length = k ∨ children.length ∈ S) ∧
      ∀ c ∈ children, isRestrictedKaryTree k S c

@[simp]
theorem isRestrictedKaryTree_node_nil (k : ℕ) (S : Finset ℕ) (l : Unit) :
    isRestrictedKaryTree k S (OrderedTree.node l []) ↔ 0 = k ∨ 0 ∈ S := by
  simp [isRestrictedKaryTree]

@[simp]
theorem isRestrictedKaryTree_node_cons (k : ℕ) (S : Finset ℕ) (l : Unit)
    (c : OrderedTree Unit) (cs : List (OrderedTree Unit)) :
    isRestrictedKaryTree k S (OrderedTree.node l (c :: cs)) ↔
      (1 + cs.length = k ∨ 1 + cs.length ∈ S) ∧
        isRestrictedKaryTree k S c ∧ ∀ d ∈ cs, isRestrictedKaryTree k S d := by
  simp only [isRestrictedKaryTree, List.length_cons, List.mem_cons, forall_eq_or_imp]
  have h1 : cs.length + 1 = 1 + cs.length := Nat.add_comm _ _
  rw [h1]

/-- Decidability of `isRestrictedKaryTree k S`. -/
def decIsRestrictedKaryTree (k : ℕ) (S : Finset ℕ) :
    (t : OrderedTree Unit) → Decidable (isRestrictedKaryTree k S t)
  | .node l [] =>
    decidable_of_iff (0 = k ∨ 0 ∈ S) (isRestrictedKaryTree_node_nil k S l).symm
  | .node l (c :: cs) =>
    match inferInstanceAs (Decidable (1 + cs.length = k ∨ 1 + cs.length ∈ S)),
      decIsRestrictedKaryTree k S c, decIsRestrictedKaryTreeList k S cs with
    | isTrue h1, isTrue h2, isTrue h3 =>
      isTrue ((isRestrictedKaryTree_node_cons k S l c cs).mpr ⟨h1, h2, h3⟩)
    | isFalse h1, _, _ =>
      isFalse (fun h ↦ h1 ((isRestrictedKaryTree_node_cons k S l c cs).mp h).1)
    | _, isFalse h2, _ =>
      isFalse (fun h ↦ h2 ((isRestrictedKaryTree_node_cons k S l c cs).mp h).2.1)
    | _, _, isFalse h3 =>
      isFalse (fun h ↦ h3 ((isRestrictedKaryTree_node_cons k S l c cs).mp h).2.2)
where
  decIsRestrictedKaryTreeList (k : ℕ) (S : Finset ℕ) :
      (cs : List (OrderedTree Unit)) → Decidable (∀ d ∈ cs, isRestrictedKaryTree k S d)
    | [] => isTrue (by simp)
    | d :: ds =>
      match decIsRestrictedKaryTree k S d, decIsRestrictedKaryTreeList k S ds with
      | isTrue h1, isTrue h2 => isTrue fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1
        · exact h2 x hx
      | isFalse h1, _ => isFalse (fun h ↦ h1 (h d List.mem_cons_self))
      | _, isFalse h2 => isFalse (fun h ↦ h2 (fun x hx ↦ h x (List.mem_cons_of_mem d hx)))

instance instDecidableIsRestrictedKaryTree (k : ℕ) (S : Finset ℕ) :
    DecidablePred (isRestrictedKaryTree k S) :=
  decIsRestrictedKaryTree k S

/-- When `S ⊆ Finset.range k`, every `(k, S)`-restricted tree is a `k`-ary tree. -/
theorem isKaryTree_of_isRestrictedKaryTree {k : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range k) :
    ∀ {t : OrderedTree Unit}, isRestrictedKaryTree k S t → isKaryTree k t
  | .node l [], _ => isKaryTree_node_nil k l
  | .node l (c :: cs), h => by
    rw [isRestrictedKaryTree_node_cons] at h
    rw [isKaryTree_node_cons]
    refine ⟨?_, isKaryTree_of_isRestrictedKaryTree hS h.2.1,
      fun d hd ↦ isKaryTree_of_isRestrictedKaryTree hS (h.2.2 d hd)⟩
    rcases h.1 with heq | hmem
    · omega
    · have hlt := Finset.mem_range.mp (hS hmem)
      omega

/-- The subtype of rooted ordered `k`-ary trees on `OrderedTree Unit` with precisely `n` edges
($\mathcal{T}_n^k$). -/
abbrev KaryTree (k n : ℕ) : Type :=
  { T : OrderedTree Unit // isKaryTree k T ∧ treeEdgeCount T = n }

/-- The subtype of rooted ordered `(k, S)`-restricted `k`-ary trees on `OrderedTree Unit` with
precisely `n` edges ($\mathcal{T}_n^{k,S}$). -/
abbrev RestrictedKaryTree (k : ℕ) (S : Finset ℕ) (n : ℕ) : Type :=
  { T : OrderedTree Unit // isRestrictedKaryTree k S T ∧ treeEdgeCount T = n }

/-! ### Depth-First Edge-Preorder Traversal -/

mutual

/-- Depth-first left-to-right edge-preorder walk of a `k`-ary tree (`k ≥ 2`) in
`MotzkinStep (k - 1)`: each non-rightmost child edge emits `U` followed by its subtree walk, and
the rightmost child edge of an `m`-child vertex emits `D_{m - 1}` followed by its subtree walk. -/
@[expose] def orderedTreeToSteps {k : ℕ} (hk : 2 ≤ k) :
    OrderedTree Unit → List (MotzkinStep (k - 1))
  | .node _ [] => []
  | .node _ (c :: cs) =>
    if h : 1 + cs.length ≤ k then
      childrenToSteps hk ⟨cs.length, by omega⟩ (c :: cs)
    else
      []

/-- Helper encoding a non-empty sibling list whose rightmost child emits `.down idx`. -/
@[expose] def childrenToSteps {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1)) :
    List (OrderedTree Unit) → List (MotzkinStep (k - 1))
  | [] => []
  | [c] => .down idx :: orderedTreeToSteps hk c
  | c :: d :: rest => .up :: orderedTreeToSteps hk c ++ childrenToSteps hk idx (d :: rest)

end

@[simp]
theorem orderedTreeToSteps_node_nil {k : ℕ} (hk : 2 ≤ k) (l : Unit) :
    orderedTreeToSteps hk (OrderedTree.node l []) = [] := by
  simp [orderedTreeToSteps]

theorem orderedTreeToSteps_node_cons {k : ℕ} (hk : 2 ≤ k) (l : Unit) (c : OrderedTree Unit)
    (cs : List (OrderedTree Unit)) (h : 1 + cs.length ≤ k) :
    orderedTreeToSteps hk (OrderedTree.node l (c :: cs)) =
      childrenToSteps hk ⟨cs.length, by omega⟩ (c :: cs) := by
  simp [orderedTreeToSteps, h]

@[simp]
theorem childrenToSteps_nil {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1)) :
    childrenToSteps hk idx [] = [] := by
  simp [childrenToSteps]

@[simp]
theorem childrenToSteps_singleton {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1))
    (c : OrderedTree Unit) :
    childrenToSteps hk idx [c] = .down idx :: orderedTreeToSteps hk c := by
  simp [childrenToSteps]

@[simp]
theorem childrenToSteps_cons_cons {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1))
    (c d : OrderedTree Unit) (rest : List (OrderedTree Unit)) :
    childrenToSteps hk idx (c :: d :: rest) =
      .up :: orderedTreeToSteps hk c ++ childrenToSteps hk idx (d :: rest) := by
  simp [childrenToSteps]

/-- Length of `orderedTreeToSteps` equals the edge count of a `k`-ary tree. -/
theorem length_orderedTreeToSteps {k : ℕ} (hk : 2 ≤ k) :
    ∀ {t : OrderedTree Unit}, isKaryTree k t → (orderedTreeToSteps hk t).length = treeEdgeCount t
  | .node l [], _ => by simp
  | .node l (c :: cs), h => by
    rw [isKaryTree_node_cons] at h
    rw [orderedTreeToSteps_node_cons hk l c cs h.1, treeEdgeCount_node_unit l]
    refine length_childrenToSteps hk ⟨cs.length, by omega⟩ (c :: cs) ?_
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact h.2.1
    · exact h.2.2 d hd
where
  length_childrenToSteps {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1)) :
      ∀ (L : List (OrderedTree Unit)), (∀ c ∈ L, isKaryTree k c) →
        (childrenToSteps hk idx L).length = treeEdgeCount (OrderedTree.node () L)
    | [], _ => by simp
    | [c], hL => by
      simp only [childrenToSteps_singleton, List.length_cons, treeEdgeCount_node_cons,
        treeEdgeCount_node_nil]
      rw [length_orderedTreeToSteps hk (hL c (List.mem_singleton_self c))]
      omega
    | c :: d :: rest, hL => by
      simp only [childrenToSteps_cons_cons, List.length_append, List.length_cons,
        treeEdgeCount_node_cons]
      have hc_len := length_orderedTreeToSteps hk (hL c List.mem_cons_self)
      have hrest_len := length_childrenToSteps hk idx (d :: rest)
        (fun x hx ↦ hL x (List.mem_cons_of_mem c hx))
      simp only [treeEdgeCount_node_cons] at hrest_len
      omega

private theorem validOrderMotzkinFrom_append {ℓ : ℕ} (p q : List (MotzkinStep ℓ)) :
    ∀ {y z m : ℕ}, validOrderMotzkinFrom y z p → validOrderMotzkinFrom z m q →
      validOrderMotzkinFrom y m (p ++ q) := by
  induction p with
  | nil =>
    intro y z m hp hq
    simp only [validOrderMotzkinFrom_nil] at hp
    subst hp
    exact hq
  | cons s rest ih =>
    intro y z m hp hq
    cases s with
    | up => exact ih hp hq
    | down i => exact ⟨hp.1, ih hp.2 hq⟩

private theorem validOrderMotzkinFrom_end_unique {ℓ : ℕ} :
    ∀ (s : List (MotzkinStep ℓ)) {y m₁ m₂ : ℕ},
      validOrderMotzkinFrom y m₁ s → validOrderMotzkinFrom y m₂ s → m₁ = m₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | .up :: rest, y, _, _, h1, h2 =>
    validOrderMotzkinFrom_end_unique rest (y := y + 1) h1 h2
  | .down i :: rest, y, _, _, h1, h2 =>
    validOrderMotzkinFrom_end_unique rest (y := y - i.val) h1.2 h2.2

/-- Starting at any height `y : ℕ`, the walk `orderedTreeToSteps hk t` stays weakly above `0` and
returns to height `y`. -/
theorem validOrderMotzkinFrom_orderedTreeToSteps {k : ℕ} (hk : 2 ≤ k) :
    ∀ {t : OrderedTree Unit}, isKaryTree k t →
      ∀ (y : ℕ), validOrderMotzkinFrom y y (orderedTreeToSteps hk t)
  | .node l [], _, y => by simp
  | .node l (c :: cs), h, y => by
    rw [isKaryTree_node_cons] at h
    rw [orderedTreeToSteps_node_cons hk l c cs h.1]
    have hmem : ∀ d ∈ c :: cs, isKaryTree k d := by
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact h.2.1
      · exact h.2.2 d hd
    have haux := validOrderMotzkinFrom_childrenToSteps hk ⟨cs.length, by omega⟩
      (c :: cs) (List.cons_ne_nil _ _) hmem 0 (by simp) y
    simpa using haux
where
  validOrderMotzkinFrom_childrenToSteps {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1)) :
      ∀ (L : List (OrderedTree Unit)), L ≠ [] → (∀ c ∈ L, isKaryTree k c) →
        ∀ (j : ℕ), j + L.length = idx.val + 1 →
          ∀ (y : ℕ), validOrderMotzkinFrom (y + j) y (childrenToSteps hk idx L)
    | [], hne, _, _, _, _ => absurd rfl hne
    | [c], _, hL, j, hj, y => by
      simp only [List.length_cons, List.length_nil] at hj
      have hj_eq : j = idx.val := by omega
      subst hj_eq
      simp only [childrenToSteps_singleton, validOrderMotzkinFrom_cons_down]
      refine ⟨by omega, ?_⟩
      have hsub : y + idx.val - idx.val = y := Nat.add_sub_cancel y idx.val
      rw [hsub]
      exact validOrderMotzkinFrom_orderedTreeToSteps hk (hL c (List.mem_singleton_self c)) y
    | c :: d :: rest, _, hL, j, hj, y => by
      simp only [childrenToSteps_cons_cons]
      have hc :=
        validOrderMotzkinFrom_orderedTreeToSteps hk (hL c List.mem_cons_self) (y + j + 1)
      have hrest := validOrderMotzkinFrom_childrenToSteps hk idx (d :: rest)
        (List.cons_ne_nil _ _) (fun x hx ↦ hL x (List.mem_cons_of_mem c hx)) (j + 1)
        (by simp only [List.length_cons] at hj ⊢; omega) y
      have h1 : validOrderMotzkinFrom (y + j) (y + j + 1)
          (.up :: orderedTreeToSteps hk c) := hc
      have h2 : validOrderMotzkinFrom (y + j + 1) y (childrenToSteps hk idx (d :: rest)) := by
        simpa [Nat.add_assoc] using hrest
      exact validOrderMotzkinFrom_append (.up :: orderedTreeToSteps hk c)
        (childrenToSteps hk idx (d :: rest)) h1 h2

/-! ### Inverse Traversal and Bijection for $\mathcal{T}_n^k$ -/

private def parseChildrenFuel {k : ℕ} :
    ℕ → ℕ → List (MotzkinStep (k - 1)) →
      List (OrderedTree Unit) × List (MotzkinStep (k - 1))
  | 0, _, w => ([], w)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, j, .up :: rest =>
    let r₁ := parseChildrenFuel fuel 0 rest
    let r₂ := parseChildrenFuel fuel (j + 1) r₁.2
    if r₂.1.isEmpty then
      ([], .up :: rest)
    else
      (OrderedTree.node () r₁.1 :: r₂.1, r₂.2)
  | fuel + 1, j, .down i :: rest =>
    if i.val = j then
      let r := parseChildrenFuel fuel 0 rest
      ([OrderedTree.node () r.1], r.2)
    else
      ([], .down i :: rest)

private theorem parseChildrenFuel_length_le {k : ℕ} :
    ∀ (fuel j : ℕ) (w : List (MotzkinStep (k - 1))),
      (parseChildrenFuel fuel j w).2.length ≤ w.length
  | 0, _, _ => le_rfl
  | _ + 1, _, [] => le_rfl
  | fuel + 1, j, .up :: rest => by
    simp only [parseChildrenFuel]
    split_ifs
    · exact le_rfl
    · simp only [List.length_cons]
      have h1 := parseChildrenFuel_length_le fuel 0 rest
      have h2 := parseChildrenFuel_length_le fuel (j + 1) (parseChildrenFuel fuel 0 rest).2
      omega
  | fuel + 1, j, .down i :: rest => by
    simp only [parseChildrenFuel]
    split_ifs with h
    · simp only [List.length_cons]
      have h1 := parseChildrenFuel_length_le fuel 0 rest
      omega
    · exact le_rfl

private theorem parseChildrenFuel_nil {k : ℕ} (fuel j : ℕ) :
    parseChildrenFuel (k := k) fuel j [] = ([], []) := by
  cases fuel <;> rfl

private theorem parseChildrenFuel_congr {k : ℕ} :
    ∀ (fuel₁ fuel₂ j : ℕ) (w : List (MotzkinStep (k - 1))),
      w.length ≤ fuel₁ → w.length ≤ fuel₂ →
        parseChildrenFuel fuel₁ j w = parseChildrenFuel fuel₂ j w
  | _, _, _, [], _, _ => by simp only [parseChildrenFuel_nil]
  | 0, _, _, _ :: _, h1, _ => by simp at h1
  | _, 0, _, _ :: _, _, h2 => by simp at h2
  | fuel₁ + 1, fuel₂ + 1, j, .up :: rest, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [parseChildrenFuel]
    have e1 := parseChildrenFuel_congr fuel₁ fuel₂ 0 rest (by omega) (by omega)
    have hlen1 := parseChildrenFuel_length_le fuel₁ 0 rest
    rw [e1]
    have e2 := parseChildrenFuel_congr fuel₁ fuel₂ (j + 1)
      (parseChildrenFuel fuel₂ 0 rest).2
      (by rw [← e1]; omega) (by rw [← e1]; omega)
    rw [e2]
  | fuel₁ + 1, fuel₂ + 1, j, .down i :: rest, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [parseChildrenFuel]
    split_ifs with hij
    · have e1 := parseChildrenFuel_congr fuel₁ fuel₂ 0 rest (by omega) (by omega)
      rw [e1]
    · rfl

/-- Decode a valid Motzkin walk after `j` pending unmatched `U` steps into the list of sibling
subtrees at that level together with the unconsumed suffix of steps. -/
def parseChildren {k : ℕ} (j : ℕ) (w : List (MotzkinStep (k - 1))) :
    List (OrderedTree Unit) × List (MotzkinStep (k - 1)) :=
  parseChildrenFuel w.length j w

private theorem parseChildren_eq_of_le {k : ℕ} {fuel j : ℕ} {w : List (MotzkinStep (k - 1))}
    (hw : w.length ≤ fuel) : parseChildren j w = parseChildrenFuel fuel j w :=
  parseChildrenFuel_congr w.length fuel j w le_rfl hw

/-! #### Roundtrip Inverses for `parseChildren` -/

private def ValidRem {k : ℕ} (hk : 2 ≤ k) (rem : List (MotzkinStep (k - 1))) : Prop :=
  rem = [] ∨
    ∃ (idx : Fin (k - 1 + 1)) (L : List (OrderedTree Unit)) (j_rem : ℕ)
      (rem' : List (MotzkinStep (k - 1))),
      L ≠ [] ∧ (∀ c ∈ L, isKaryTree k c) ∧ 1 ≤ j_rem ∧
        j_rem + L.length = idx.val + 1 ∧ rem = childrenToSteps hk idx L ++ rem'

private theorem validRem_nil {k : ℕ} (hk : 2 ≤ k) : ValidRem hk [] :=
  Or.inl rfl

private theorem parseChildren_roundtrip_strong {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ),
      (∀ (idx : Fin (k - 1 + 1)) (L : List (OrderedTree Unit)) (j j_rem : ℕ)
          (rem' : List (MotzkinStep (k - 1))),
        (childrenToSteps hk idx L ++ rem').length ≤ n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j < j_rem → 1 ≤ j_rem →
        j_rem + L.length = idx.val + 1 →
        parseChildren j (childrenToSteps hk idx L ++ rem') =
          ([], childrenToSteps hk idx L ++ rem')) ∧
      (∀ (idx : Fin (k - 1 + 1)) (L : List (OrderedTree Unit)) (j : ℕ)
          (rem' : List (MotzkinStep (k - 1))),
        (childrenToSteps hk idx L ++ rem').length ≤ n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j + L.length = idx.val + 1 →
        ValidRem hk rem' →
        parseChildren j (childrenToSteps hk idx L ++ rem') = (L, rem')) ∧
      (∀ (t : OrderedTree Unit) (rem : List (MotzkinStep (k - 1))),
        (orderedTreeToSteps hk t ++ rem).length ≤ n →
        isKaryTree k t → ValidRem hk rem →
        parseChildren 0 (orderedTreeToSteps hk t ++ rem) =
          (t.children, rem)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ihLt : ∀ {idx L j j_rem rem'},
        (childrenToSteps hk idx L ++ rem').length < n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j < j_rem → 1 ≤ j_rem →
        j_rem + L.length = idx.val + 1 →
        parseChildren j (childrenToSteps hk idx L ++ rem') =
          ([], childrenToSteps hk idx L ++ rem') :=
      fun hlen ↦ (ih _ hlen).1 _ _ _ _ _ le_rfl
    have ihEq : ∀ {idx L j rem'},
        (childrenToSteps hk idx L ++ rem').length < n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j + L.length = idx.val + 1 →
        ValidRem hk rem' →
        parseChildren j (childrenToSteps hk idx L ++ rem') = (L, rem') :=
      fun hlen ↦ (ih _ hlen).2.1 _ _ _ _ le_rfl
    have ihTree : ∀ {t rem},
        (orderedTreeToSteps hk t ++ rem).length < n →
        isKaryTree k t → ValidRem hk rem →
        parseChildren 0 (orderedTreeToSteps hk t ++ rem) =
          (t.children, rem) :=
      fun hlen ↦ (ih _ hlen).2.2 _ _ le_rfl
    have thisLt : ∀ (idx : Fin (k - 1 + 1)) (L : List (OrderedTree Unit)) (j j_rem : ℕ)
        (rem' : List (MotzkinStep (k - 1))),
        (childrenToSteps hk idx L ++ rem').length ≤ n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j < j_rem → 1 ≤ j_rem →
        j_rem + L.length = idx.val + 1 →
        parseChildren j (childrenToSteps hk idx L ++ rem') =
          ([], childrenToSteps hk idx L ++ rem') := by
      intro idx L j j_rem rem' hlen hne hL hjlt hj1 hsum
      cases L with
      | nil => exact absurd rfl hne
      | cons d rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton] at hsum
          simp only [childrenToSteps_singleton, List.cons_append] at hlen ⊢
          rw [parseChildren_eq_of_le (fuel := n) hlen]
          have hnpos : 1 ≤ n := by
            have : 1 ≤ (MotzkinStep.down idx :: (orderedTreeToSteps hk d ++ rem')).length := by
              simp
            omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
          simp only [parseChildrenFuel]
          have hne_idx : idx.val ≠ j := by omega
          simp [hne_idx]
        | cons d₂ rest₂ =>
          simp only [childrenToSteps_cons_cons, List.cons_append, List.append_assoc] at hlen ⊢
          rw [parseChildren_eq_of_le (fuel := n) hlen]
          have hnpos : 1 ≤ n := by
            have : 1 ≤ (MotzkinStep.up :: (orderedTreeToSteps hk d ++
              (childrenToSteps hk idx (d₂ :: rest₂) ++ rem'))).length := by simp
            omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
          simp only [parseChildrenFuel]
          have hrem1 : ValidRem hk (childrenToSteps hk idx (d₂ :: rest₂) ++ rem') :=
            Or.inr ⟨idx, d₂ :: rest₂, j_rem + 1, rem', List.cons_ne_nil _ _,
              fun x hx ↦ hL x (List.mem_cons_of_mem d hx), by omega,
              by simp only [List.length_cons] at hsum ⊢; omega, rfl⟩
          have hr1_len : (orderedTreeToSteps hk d ++
              (childrenToSteps hk idx (d₂ :: rest₂) ++ rem')).length ≤ n' := by
            simp only [List.length_cons] at hlen; omega
          have hr1_eq := parseChildren_eq_of_le (k := k) (fuel := n') (j := 0)
            (w := orderedTreeToSteps hk d ++ (childrenToSteps hk idx (d₂ :: rest₂) ++ rem'))
            hr1_len
          rw [← hr1_eq, ihTree (by simp only [List.length_cons] at hlen; omega)
            (hL d List.mem_cons_self) hrem1]
          dsimp only
          have hr2_len : (childrenToSteps hk idx (d₂ :: rest₂) ++ rem').length ≤ n' := by
            simp only [List.length_cons, List.length_append] at hlen ⊢
            omega
          have hr2_eq := parseChildren_eq_of_le (k := k) (fuel := n') (j := j + 1)
            (w := childrenToSteps hk idx (d₂ :: rest₂) ++ rem') hr2_len
          rw [← hr2_eq, ihLt (j_rem := j_rem + 1)
            (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
            (List.cons_ne_nil _ _) (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))
            (by omega) (by omega) (by simp only [List.length_cons] at hsum ⊢; omega)]
          simp
    have thisEq : ∀ (idx : Fin (k - 1 + 1)) (L : List (OrderedTree Unit)) (j : ℕ)
        (rem' : List (MotzkinStep (k - 1))),
        (childrenToSteps hk idx L ++ rem').length ≤ n →
        L ≠ [] → (∀ c ∈ L, isKaryTree k c) → j + L.length = idx.val + 1 →
        ValidRem hk rem' →
        parseChildren j (childrenToSteps hk idx L ++ rem') = (L, rem') := by
      intro idx L j rem' hlen hne hL hsum hrem
      cases L with
      | nil => exact absurd rfl hne
      | cons d rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton] at hsum
          simp only [childrenToSteps_singleton, List.cons_append] at hlen ⊢
          rw [parseChildren_eq_of_le (fuel := n) hlen]
          have hnpos : 1 ≤ n := by
            have : 1 ≤ (MotzkinStep.down idx :: (orderedTreeToSteps hk d ++ rem')).length := by
              simp
            omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
          simp only [parseChildrenFuel]
          have hij : idx.val = j := by omega
          simp only [hij, ↓reduceIte]
          have hr_len : (orderedTreeToSteps hk d ++ rem').length ≤ n' := by
            simp only [List.length_cons] at hlen; omega
          have hr_eq := parseChildren_eq_of_le (k := k) (fuel := n') (j := 0)
            (w := orderedTreeToSteps hk d ++ rem') hr_len
          rw [← hr_eq, ihTree (by simp only [List.length_cons] at hlen; omega)
            (hL d (List.mem_singleton_self d)) hrem]
          rcases d with ⟨⟨⟩, _⟩
          rfl
        | cons d₂ rest₂ =>
          simp only [childrenToSteps_cons_cons, List.cons_append, List.append_assoc] at hlen ⊢
          rw [parseChildren_eq_of_le (fuel := n) hlen]
          have hnpos : 1 ≤ n := by
            have : 1 ≤ (MotzkinStep.up :: (orderedTreeToSteps hk d ++
              (childrenToSteps hk idx (d₂ :: rest₂) ++ rem'))).length := by simp
            omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
          simp only [parseChildrenFuel]
          have hrem1 : ValidRem hk (childrenToSteps hk idx (d₂ :: rest₂) ++ rem') :=
            Or.inr ⟨idx, d₂ :: rest₂, j + 1, rem', List.cons_ne_nil _ _,
              fun x hx ↦ hL x (List.mem_cons_of_mem d hx), by omega,
              by simp only [List.length_cons] at hsum ⊢; omega, rfl⟩
          have hr1_len : (orderedTreeToSteps hk d ++
              (childrenToSteps hk idx (d₂ :: rest₂) ++ rem')).length ≤ n' := by
            simp only [List.length_cons] at hlen; omega
          have hr1_eq := parseChildren_eq_of_le (k := k) (fuel := n') (j := 0)
            (w := orderedTreeToSteps hk d ++ (childrenToSteps hk idx (d₂ :: rest₂) ++ rem'))
            hr1_len
          rw [← hr1_eq, ihTree (by simp only [List.length_cons] at hlen; omega)
            (hL d List.mem_cons_self) hrem1]
          dsimp only
          have hr2_len : (childrenToSteps hk idx (d₂ :: rest₂) ++ rem').length ≤ n' := by
            simp only [List.length_cons, List.length_append] at hlen ⊢
            omega
          have hr2_eq := parseChildren_eq_of_le (k := k) (fuel := n') (j := j + 1)
            (w := childrenToSteps hk idx (d₂ :: rest₂) ++ rem') hr2_len
          rw [← hr2_eq, ihEq (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
            (List.cons_ne_nil _ _) (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))
            (by simp only [List.length_cons] at hsum ⊢; omega) hrem]
          rcases d with ⟨⟨⟩, _⟩
          rfl
    have thisTree : ∀ (t : OrderedTree Unit) (rem : List (MotzkinStep (k - 1))),
        (orderedTreeToSteps hk t ++ rem).length ≤ n →
        isKaryTree k t → ValidRem hk rem →
        parseChildren 0 (orderedTreeToSteps hk t ++ rem) =
          (t.children, rem) := by
      intro t rem hlen ht hrem
      cases t with
      | node l cs =>
        rcases l with ⟨⟩
        cases cs with
        | nil =>
          rw [orderedTreeToSteps_node_nil, List.nil_append] at hlen ⊢
          rcases hrem with rfl | ⟨idx, L, j_rem, rem', hne, hL, hj1, hsum, rfl⟩
          · exact parseChildren_eq_of_le (fuel := 0) le_rfl
          · exact thisLt idx L 0 j_rem rem' hlen hne hL hj1 hj1 hsum
        | cons c cs' =>
          rw [isKaryTree_node_cons] at ht
          have hmem : ∀ d ∈ c :: cs', isKaryTree k d := by
            intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact ht.2.1
            · exact ht.2.2 d hd
          rw [orderedTreeToSteps_node_cons hk () c cs' ht.1] at hlen ⊢
          exact thisEq ⟨cs'.length, by omega⟩ (c :: cs') 0 rem hlen
            (List.cons_ne_nil _ _) hmem (by simp only [List.length_cons, zero_add]) hrem
    exact ⟨thisLt, thisEq, thisTree⟩

/-- Left-inverse property of `parseChildren 0` on `orderedTreeToSteps hk t`. -/
theorem parseChildren_orderedTreeToSteps {k : ℕ} (hk : 2 ≤ k) {t : OrderedTree Unit}
    (ht : isKaryTree k t) :
    parseChildren (k := k) 0 (orderedTreeToSteps hk t) = (t.children, []) := by
  have h := (parseChildren_roundtrip_strong hk (orderedTreeToSteps hk t).length).2.2 t []
    (by simp) ht (validRem_nil hk)
  simpa using h

/-- `orderedTreeToSteps hk` is injective on `k`-ary trees. -/
theorem orderedTreeToSteps_injective {k : ℕ} (hk : 2 ≤ k) {t₁ t₂ : OrderedTree Unit}
    (h1 : isKaryTree k t₁) (h2 : isKaryTree k t₂)
    (heq : orderedTreeToSteps hk t₁ = orderedTreeToSteps hk t₂) : t₁ = t₂ := by
  have p1 := parseChildren_orderedTreeToSteps hk h1
  have p2 := parseChildren_orderedTreeToSteps hk h2
  rw [heq, p2] at p1
  rcases t₁ with ⟨⟨⟩, cs₁⟩
  rcases t₂ with ⟨⟨⟩, cs₂⟩
  simp only [OrderedTree.children_node] at p1
  have hcs : cs₁ = cs₂ := (Prod.mk.inj p1).1.symm
  rw [hcs]

/-! #### Surjectivity of `orderedTreeToSteps` via Zero-Return Splits -/

private def prefixToSteps {k : ℕ} (hk : 2 ≤ k) :
    List (OrderedTree Unit) → List (MotzkinStep (k - 1))
  | [] => []
  | [c] => orderedTreeToSteps hk c
  | c :: d :: rest => orderedTreeToSteps hk c ++ .up :: prefixToSteps hk (d :: rest)

private theorem prefixToSteps_cons_cons {k : ℕ} (hk : 2 ≤ k) (c d : OrderedTree Unit)
    (rest : List (OrderedTree Unit)) :
    prefixToSteps hk (c :: d :: rest) =
      orderedTreeToSteps hk c ++ .up :: prefixToSteps hk (d :: rest) :=
  rfl

private theorem up_prefixToSteps_append_down {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1))
    (c_last : OrderedTree Unit) :
    ∀ (L : List (OrderedTree Unit)), L ≠ [] →
      .up :: prefixToSteps hk L ++ .down idx :: orderedTreeToSteps hk c_last =
        childrenToSteps hk idx (L ++ [c_last])
  | [], h => absurd rfl h
  | [c], _ => by
    simp [prefixToSteps, childrenToSteps_cons_cons, childrenToSteps_singleton]
  | c :: d :: rest, _ => by
    have ih := up_prefixToSteps_append_down hk idx c_last (d :: rest) (List.cons_ne_nil _ _)
    simp only [prefixToSteps_cons_cons, List.cons_append, List.append_assoc] at ih ⊢
    rw [childrenToSteps_cons_cons, List.cons_append, ih]

private theorem firstZeroReturnAux {ℓ : ℕ} :
    ∀ (w : List (MotzkinStep ℓ)) (y : ℕ),
      0 < y → validOrderMotzkinFrom y 0 w →
        ∃ (p : List (MotzkinStep ℓ)) (idx : Fin (ℓ + 1)) (q : List (MotzkinStep ℓ)),
          w = p ++ .down idx :: q ∧
          validOrderMotzkinFrom (y - 1) (idx.val - 1) p ∧
          1 ≤ idx.val ∧
          validOrderMotzkinFrom 0 0 q
  | [], y, hy, hv => by
    simp only [validOrderMotzkinFrom_nil] at hv
    omega
  | .up :: rest, y, hy, hv => by
    simp only [validOrderMotzkinFrom_cons_up] at hv
    obtain ⟨p, idx, q, rfl, hp, hidx, hq⟩ := firstZeroReturnAux rest (y + 1) (by omega) hv
    refine ⟨.up :: p, idx, q, rfl, ?_, hidx, hq⟩
    simp only [validOrderMotzkinFrom_cons_up]
    have hy1 : y - 1 + 1 = y := by omega
    rw [hy1]
    exact hp
  | .down i :: rest, y, hy, hv => by
    simp only [validOrderMotzkinFrom_cons_down] at hv
    by_cases hzero : y - i.val = 0
    · have hieq : i.val = y := by omega
      have hq : validOrderMotzkinFrom 0 0 rest := by
        have h2 := hv.2
        rwa [hzero] at h2
      refine ⟨[], i, rest, rfl, ?_, by omega, hq⟩
      simp only [validOrderMotzkinFrom_nil]
      omega
    · obtain ⟨p, idx, q, rfl, hp, hidx, hq⟩ :=
        firstZeroReturnAux rest (y - i.val) (by omega) hv.2
      refine ⟨.down i :: p, idx, q, rfl, ?_, hidx, hq⟩
      simp only [validOrderMotzkinFrom_cons_down]
      refine ⟨by omega, ?_⟩
      have hsub : y - 1 - i.val = y - i.val - 1 := by omega
      rw [hsub]
      exact hp

private theorem firstZeroReturn {ℓ : ℕ} (w : List (MotzkinStep ℓ)) (hne : w ≠ [])
    (hv : validOrderMotzkinFrom 0 0 w) :
    ∃ (p : List (MotzkinStep ℓ)) (idx : Fin (ℓ + 1)) (q : List (MotzkinStep ℓ)),
      w = p ++ .down idx :: q ∧
      validOrderMotzkinFrom 0 0 q ∧
      ((p = [] ∧ idx.val = 0) ∨
        ∃ p', p = .up :: p' ∧ 1 ≤ idx.val ∧ validOrderMotzkinFrom 0 (idx.val - 1) p') := by
  cases w with
  | nil => exact absurd rfl hne
  | cons s rest =>
    cases s with
    | up =>
      simp only [validOrderMotzkinFrom_cons_up] at hv
      obtain ⟨p', idx, q, rfl, hp', hidx, hq⟩ := firstZeroReturnAux rest 1 (by omega) hv
      exact ⟨.up :: p', idx, q, rfl, hq, Or.inr ⟨p', rfl, hidx, hp'⟩⟩
    | down i =>
      simp only [validOrderMotzkinFrom_cons_down] at hv
      have hi0 : i.val = 0 := by omega
      rw [hi0, Nat.sub_zero] at hv
      exact ⟨[], i, rest, rfl, hv.2, Or.inl ⟨rfl, hi0⟩⟩

private theorem lastZeroSplitAux {ℓ : ℕ} :
    ∀ (n : ℕ) (w : List (MotzkinStep ℓ)) (y m : ℕ),
      w.length ≤ n → 0 < m → validOrderMotzkinFrom y m w →
        (∃ (pre post : List (MotzkinStep ℓ)),
          w = pre ++ .up :: post ∧
          validOrderMotzkinFrom y 0 pre ∧
          validOrderMotzkinFrom 0 (m - 1) post) ∨
        (0 < y ∧ validOrderMotzkinFrom (y - 1) (m - 1) w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w y m hlen hm hv
    cases w with
    | nil =>
      simp only [validOrderMotzkinFrom_nil] at hv
      right
      refine ⟨by omega, ?_⟩
      simp only [validOrderMotzkinFrom_nil]
      omega
    | cons s rest =>
      simp only [List.length_cons] at hlen
      cases s with
      | up =>
        simp only [validOrderMotzkinFrom_cons_up] at hv
        rcases ih rest.length (by omega) rest (y + 1) m le_rfl hm hv with
          ⟨pre, post, rfl, hpre, hpost⟩ | ⟨_, hshift⟩
        · left
          exact ⟨.up :: pre, post, rfl, hpre, hpost⟩
        · by_cases hy : y = 0
          · subst hy
            left
            exact ⟨[], rest, rfl, rfl, hshift⟩
          · right
            refine ⟨by omega, ?_⟩
            simp only [validOrderMotzkinFrom_cons_up]
            have hy1 : y - 1 + 1 = y := by omega
            rwa [hy1]
      | down i =>
        simp only [validOrderMotzkinFrom_cons_down] at hv
        rcases ih rest.length (by omega) rest (y - i.val) m le_rfl hm hv.2 with
          ⟨pre, post, rfl, hpre, hpost⟩ | ⟨hpos, hshift⟩
        · left
          exact ⟨.down i :: pre, post, rfl, ⟨hv.1, hpre⟩, hpost⟩
        · right
          refine ⟨by omega, ?_⟩
          simp only [validOrderMotzkinFrom_cons_down]
          refine ⟨by omega, ?_⟩
          have hsub : y - 1 - i.val = y - i.val - 1 := by omega
          rwa [hsub]

private theorem lastZeroSplit {ℓ : ℕ} (w : List (MotzkinStep ℓ)) {m : ℕ} (hm : 0 < m)
    (hv : validOrderMotzkinFrom 0 m w) :
    ∃ (pre post : List (MotzkinStep ℓ)),
      w = pre ++ .up :: post ∧
      validOrderMotzkinFrom 0 0 pre ∧
      validOrderMotzkinFrom 0 (m - 1) post := by
  rcases lastZeroSplitAux w.length w 0 m le_rfl hm hv with h | ⟨hpos, _⟩
  · exact h
  · omega

private theorem exists_prefixToSteps_of_validOrderMotzkinFrom {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n m : ℕ) (w : List (MotzkinStep (k - 1))),
      w.length ≤ n → validOrderMotzkinFrom 0 m w →
        ∃ L : List (OrderedTree Unit),
          L.length = m + 1 ∧ (∀ c ∈ L, isKaryTree k c) ∧ prefixToSteps hk L = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m w hlen hv
    cases m with
    | zero =>
      cases w with
      | nil =>
        exact ⟨[OrderedTree.node () []], rfl, by simp, rfl⟩
      | cons s rest =>
        obtain ⟨p, idx, q, heq, hq, hcase⟩ :=
          firstZeroReturn (s :: rest) (List.cons_ne_nil _ _) hv
        have hlen_sr : (s :: rest).length = p.length + 1 + q.length := by
          rw [heq]
          simp only [List.length_append, List.length_cons]
          omega
        have hq_len : q.length < (s :: rest).length := by omega
        obtain ⟨L_q, hLq_len, hLq_kary, hLq_steps⟩ :=
          ih q.length (by omega) 0 q le_rfl hq
        rcases L_q with _ | ⟨c_last, _ | _⟩ <;> simp at hLq_len
        have hc_last_kary : isKaryTree k c_last := hLq_kary c_last (List.mem_singleton_self _)
        have hc_last_steps : orderedTreeToSteps hk c_last = q := by
          simpa [prefixToSteps] using hLq_steps
        rcases hcase with ⟨rfl, hi0⟩ | ⟨p', rfl, hidx, hp'⟩
        · refine ⟨[OrderedTree.node () [c_last]], rfl, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            rw [isKaryTree_node_cons]
            exact ⟨by simp; omega, hc_last_kary, by simp⟩
          · simp only [prefixToSteps]
            rw [orderedTreeToSteps_node_cons hk () c_last [] (by simp; omega)]
            simp only [childrenToSteps_singleton, hc_last_steps]
            have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hidx0] at heq ⊢
            simpa only [List.nil_append, List.length_nil] using heq.symm
        · have hp_len : (.up :: p' : List (MotzkinStep (k - 1))).length = p'.length + 1 := rfl
          have hp'_len : p'.length < (s :: rest).length := by omega
          obtain ⟨L', hL'_len, hL'_kary, hL'_steps⟩ :=
            ih p'.length (by omega) (idx.val - 1) p' le_rfl hp'
          have hL'_ne : L' ≠ [] := by intro h0; simp [h0] at hL'_len
          have hidx_lt : idx.val < k - 1 + 1 := idx.isLt
          have hT_len : (L' ++ [c_last]).length ≤ k := by
            simp only [List.length_append, List.length_singleton]
            omega
          have hT_kary : isKaryTree k (OrderedTree.node () (L' ++ [c_last])) := by
            rw [isKaryTree_node]
            refine ⟨hT_len, fun c hc ↦ ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hL'_kary c hc
            · exact hc_last_kary
          have hT_steps : orderedTreeToSteps hk (OrderedTree.node () (L' ++ [c_last])) =
              .up :: p' ++ .down idx :: q := by
            cases hL_eq : L' with
            | nil => exact absurd hL_eq hL'_ne
            | cons d ds =>
              simp only [List.cons_append]
              have hlen_eq : (ds ++ [c_last]).length = idx.val := by
                have := congrArg List.length hL_eq
                simp only [List.length_cons] at this
                simp only [List.length_append, List.length_singleton]
                omega
              have hle_k : 1 + (ds ++ [c_last]).length ≤ k := by omega
              rw [orderedTreeToSteps_node_cons hk () d (ds ++ [c_last]) hle_k]
              have hidx_eq : (⟨(ds ++ [c_last]).length, by omega⟩ : Fin (k - 1 + 1)) = idx := by
                ext; exact hlen_eq
              rw [hidx_eq]
              have hup :=
                up_prefixToSteps_append_down hk idx c_last (d :: ds) (List.cons_ne_nil _ _)
              simp only [List.cons_append] at hup
              rw [← hup, ← hL_eq, hL'_steps, hc_last_steps]
          refine ⟨[OrderedTree.node () (L' ++ [c_last])], rfl, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx
            exact hT_kary
          · simp only [prefixToSteps]
            rw [hT_steps]
            exact heq.symm
    | succ m' =>
      obtain ⟨pre, post, heq, hpre, hpost⟩ := lastZeroSplit w (Nat.succ_pos m') hv
      have hpre_len : pre.length < w.length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      have hpost_len : post.length < w.length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      obtain ⟨L_pre, hpre_L, hpre_kary, hpre_steps⟩ :=
        ih pre.length (by omega) 0 pre le_rfl hpre
      rcases L_pre with _ | ⟨c₀, _ | _⟩ <;> simp at hpre_L
      have hc0_kary : isKaryTree k c₀ := hpre_kary c₀ (List.mem_singleton_self _)
      have hc0_steps : orderedTreeToSteps hk c₀ = pre := by
        simpa [prefixToSteps] using hpre_steps
      obtain ⟨L_post, hpost_L, hpost_kary, hpost_steps⟩ :=
        ih post.length (by omega) m' post le_rfl (by simpa using hpost)
      have hL_post_ne : L_post ≠ [] := by intro h0; simp [h0] at hpost_L
      cases L_post with
      | nil => exact absurd rfl hL_post_ne
      | cons d₀ ds =>
        refine ⟨c₀ :: d₀ :: ds, by simp at hpost_L ⊢; omega, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx | hx
          · exact hc0_kary
          · rw [hx]; exact hpost_kary d₀ List.mem_cons_self
          · exact hpost_kary x (List.mem_cons_of_mem d₀ hx)
        · rw [prefixToSteps_cons_cons, hc0_steps, hpost_steps]
          exact heq.symm

/-- Every valid order-`(k - 1)` Motzkin walk starting and ending at height `0` is the image under
`orderedTreeToSteps hk` of a unique `k`-ary `OrderedTree Unit`. -/
theorem exists_orderedTree_of_validOrderMotzkinFrom {k : ℕ} (hk : 2 ≤ k)
    (w : List (MotzkinStep (k - 1))) (hv : validOrderMotzkinFrom 0 0 w) :
    ∃ t : OrderedTree Unit, isKaryTree k t ∧ orderedTreeToSteps hk t = w := by
  obtain ⟨L, hlen, hkary, hsteps⟩ :=
    exists_prefixToSteps_of_validOrderMotzkinFrom hk w.length 0 w le_rfl hv
  rcases L with _ | ⟨t, _ | _⟩ <;> simp at hlen
  exact ⟨t, hkary t (List.mem_singleton_self _), by simpa [prefixToSteps] using hsteps⟩

/-- Decode a candidate order-`(k - 1)` Motzkin walk `w` into an `OrderedTree Unit` via
`parseChildren (k := k) 0 w`. -/
def decodeValidSteps (k : ℕ) (w : List (MotzkinStep (k - 1))) : OrderedTree Unit :=
  OrderedTree.node () (parseChildren (k := k) 0 w).1

theorem decodeValidSteps_spec {k : ℕ} (hk : 2 ≤ k) (w : List (MotzkinStep (k - 1)))
    (hv : validOrderMotzkinFrom 0 0 w) :
    isKaryTree k (decodeValidSteps k w) ∧
      orderedTreeToSteps hk (decodeValidSteps k w) = w := by
  obtain ⟨t, ht, rfl⟩ := exists_orderedTree_of_validOrderMotzkinFrom hk w hv
  have hparse := parseChildren_orderedTreeToSteps hk ht
  have hdec : decodeValidSteps k (orderedTreeToSteps hk t) = t := by
    simp only [decodeValidSteps, hparse, orderedTree_unit_node_children]
  rw [hdec]
  exact ⟨ht, rfl⟩

/-! ### Bijection with Order-`(k - 1)` Motzkin Paths and Finiteness of $\mathcal{T}_n^k$ -/

/-- Explicit bijection between `KaryTree k n` and `OrderMotzkinPath (k - 1) n 0` for `k ≥ 2`. -/
def karyTreeEquivOrderMotzkin (k n : ℕ) (hk : 2 ≤ k) :
    KaryTree k n ≃ OrderMotzkinPath (k - 1) n 0 where
  toFun T :=
    { steps := orderedTreeToSteps hk T.1
      length_steps := by rw [length_orderedTreeToSteps hk T.2.1, T.2.2]
      valid := validOrderMotzkinFrom_orderedTreeToSteps hk T.2.1 0 }
  invFun P :=
    let hspec := decodeValidSteps_spec hk P.steps P.valid
    ⟨decodeValidSteps k P.steps, hspec.1, by
      rw [← length_orderedTreeToSteps hk hspec.1, hspec.2, P.length_steps]⟩
  left_inv T := by
    apply Subtype.ext
    have hparse := parseChildren_orderedTreeToSteps hk T.2.1
    simp only [decodeValidSteps, hparse, orderedTree_unit_node_children]
  right_inv P := by
    ext1
    exact (decodeValidSteps_spec hk P.steps P.valid).2

/-- The step list produced by `karyTreeEquivOrderMotzkin` equals `orderedTreeToSteps`. -/
@[simp]
theorem karyTreeEquivOrderMotzkin_steps (k n : ℕ) (hk : 2 ≤ k) (T : KaryTree k n) :
    (karyTreeEquivOrderMotzkin k n hk T).steps = orderedTreeToSteps hk T.1 := by
  unfold karyTreeEquivOrderMotzkin
  rfl

noncomputable instance instFintypeKaryTree (k n : ℕ) : Fintype (KaryTree k n) :=
  let _ : Fintype (KaryTree (max n 2) n) :=
    Fintype.ofEquiv (OrderMotzkinPath (max n 2 - 1) n 0)
      (karyTreeEquivOrderMotzkin (max n 2) n (le_max_right n 2)).symm
  Fintype.ofInjective
    (fun T : KaryTree k n ↦
      (⟨T.1, isKaryTree_max_two_of_edgeCount_eq T.2.2, T.2.2⟩ : KaryTree (max n 2) n))
    (fun T₁ T₂ h ↦ Subtype.ext (by
      have hv : T₁.1 = T₂.1 := congrArg (fun x : KaryTree (max n 2) n ↦ x.1) h
      exact hv))

noncomputable instance instFintypeRestrictedKaryTree (k : ℕ) (S : Finset ℕ) (n : ℕ) :
    Fintype (RestrictedKaryTree k S n) :=
  let _ : Fintype (KaryTree (max n 2) n) :=
    Fintype.ofEquiv (OrderMotzkinPath (max n 2 - 1) n 0)
      (karyTreeEquivOrderMotzkin (max n 2) n (le_max_right n 2)).symm
  Fintype.ofInjective
    (fun T : RestrictedKaryTree k S n ↦
      (⟨T.1, isKaryTree_max_two_of_edgeCount_eq T.2.2, T.2.2⟩ : KaryTree (max n 2) n))
    (fun T₁ T₂ h ↦ Subtype.ext (by
      have hv : T₁.1 = T₂.1 := congrArg (fun x : KaryTree (max n 2) n ↦ x.1) h
      exact hv))

/-- Cardinality $\vert \mathcal{T}_n^k \vert$ of $k$-ary trees with `n` edges. -/
@[expose] noncomputable def karyTreeCount (k n : ℕ) : ℕ :=
  Fintype.card (KaryTree k n)

/-- Defining formula for `karyTreeCount`. -/
theorem karyTreeCount_def (k n : ℕ) :
    karyTreeCount k n = Fintype.card (KaryTree k n) :=
  rfl

/-- Cardinality $\vert \mathcal{T}_n^{k,S} \vert$ of $(k, S)$-restricted $k$-ary trees with `n`
edges. -/
@[expose] noncomputable def restrictedKaryTreeCount (k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  Fintype.card (RestrictedKaryTree k S n)

/-- Defining formula for `restrictedKaryTreeCount`. -/
theorem restrictedKaryTreeCount_def (k : ℕ) (S : Finset ℕ) (n : ℕ) :
    restrictedKaryTreeCount k S n = Fintype.card (RestrictedKaryTree k S n) :=
  rfl

/-! ### Proposition 3.11: $\mathcal{T}_n^k$ and $\mathcal{M}_{n,0}^{k-1}(\vec{1}, \vec{1})$ -/

private def toOneColoredSteps {ℓ : ℕ} : List (MotzkinStep ℓ) → List (ColoredStep ℓ)
  | [] => []
  | .up :: rest => .up :: toOneColoredSteps rest
  | .down i :: rest => .down i 0 :: toOneColoredSteps rest

private theorem toOneColoredSteps_map {ℓ : ℕ} (w : List (MotzkinStep ℓ)) :
    (toOneColoredSteps w).map ColoredStep.toMotzkinStep = w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [toOneColoredSteps, ih]

private theorem length_toOneColoredSteps {ℓ : ℕ} (w : List (MotzkinStep ℓ)) :
    (toOneColoredSteps w).length = w.length := by
  induction w with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [toOneColoredSteps, ih]

private theorem numColors_one_one {ℓ : ℕ} (i : Fin (ℓ + 1)) (h : ℕ) :
    (MotzkinStep.down i).numColors (fun _ ↦ 1) (fun _ ↦ 1) h = 1 := by
  rw [MotzkinStep.numColors_down_def]
  split_ifs <;> rfl

private theorem validColoredMotzkinFrom_one_one_iff {ℓ : ℕ} :
    ∀ (y m : ℕ) (w : List (MotzkinStep ℓ)),
      validColoredMotzkinFrom (fun _ ↦ 1) (fun _ ↦ 1) y m (toOneColoredSteps w) ↔
        validOrderMotzkinFrom y m w
  | y, m, [] => by simp [toOneColoredSteps]
  | y, m, .up :: rest => by
    simp only [toOneColoredSteps, validColoredMotzkinFrom_cons_up, validOrderMotzkinFrom_cons_up]
    exact validColoredMotzkinFrom_one_one_iff (y + 1) m rest
  | y, m, .down i :: rest => by
    simp only [toOneColoredSteps, validColoredMotzkinFrom_cons_down,
      validOrderMotzkinFrom_cons_down, numColors_one_one, Nat.zero_lt_one, true_and]
    rw [validColoredMotzkinFrom_one_one_iff (y - i.val) m rest]

private theorem eq_toOneColoredSteps_of_valid {ℓ : ℕ} :
    ∀ (y m : ℕ) (cs : List (ColoredStep ℓ)),
      validColoredMotzkinFrom (fun _ ↦ 1) (fun _ ↦ 1) y m cs →
        toOneColoredSteps (cs.map ColoredStep.toMotzkinStep) = cs
  | _, _, [], _ => rfl
  | y, m, .up :: rest, h => by
    simp only [List.map_cons, ColoredStep.toMotzkinStep_up, toOneColoredSteps]
    congr 1
    exact eq_toOneColoredSteps_of_valid (y + 1) m rest h
  | y, m, .down i c :: rest, h => by
    simp only [validColoredMotzkinFrom_cons_down, numColors_one_one] at h
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [List.map_cons, ColoredStep.toMotzkinStep_down, toOneColoredSteps]
    congr 1
    exact eq_toOneColoredSteps_of_valid (y - i.val) m rest h.2.2

private theorem validOrderMotzkinFrom_map_toMotzkinStep {ℓ : ℕ} {α β : Fin ℓ → ℕ} :
    ∀ (y m : ℕ) (cs : List (ColoredStep ℓ)),
      validColoredMotzkinFrom α β y m cs →
        validOrderMotzkinFrom y m (cs.map ColoredStep.toMotzkinStep)
  | _, _, [], h => h
  | y, m, .up :: rest, h => validOrderMotzkinFrom_map_toMotzkinStep (y + 1) m rest h
  | _, m, .down _ _ :: rest, h =>
    ⟨h.1, validOrderMotzkinFrom_map_toMotzkinStep _ m rest h.2.2⟩

/-- Bijection between uncolored order-`ℓ` Motzkin paths and `(1, 1)`-colored order-`ℓ` Motzkin
paths. -/
def orderMotzkinEquivOneColored (ℓ n m : ℕ) :
    OrderMotzkinPath ℓ n m ≃ ColoredMotzkinPath ℓ (fun _ ↦ 1) (fun _ ↦ 1) n m where
  toFun P :=
    { steps := toOneColoredSteps P.steps
      length_steps := by rw [length_toOneColoredSteps, P.length_steps]
      valid := (validColoredMotzkinFrom_one_one_iff 0 m P.steps).mpr P.valid }
  invFun P :=
    { steps := P.steps.map ColoredStep.toMotzkinStep
      length_steps := by simp [P.length_steps]
      valid := validOrderMotzkinFrom_map_toMotzkinStep 0 m P.steps P.valid }
  left_inv P := by
    ext1
    exact toOneColoredSteps_map P.steps
  right_inv P := by
    ext1
    exact eq_toOneColoredSteps_of_valid 0 m P.steps P.valid

/-- Explicit bijection between `k`-ary trees with `n` edges ($\mathcal{T}_n^k$) and
`(1, 1)`-colored order-`(k - 1)` Motzkin paths of length `n` ending at height `0`
($\mathcal{M}_{n,0}^{k-1}(\vec{1}, \vec{1})$) for `k ≥ 2`. -/
def karyTreeEquivMotzkin (k n : ℕ) (hk : 2 ≤ k) :
    KaryTree k n ≃ ColoredMotzkinPath (k - 1) (fun _ ↦ 1) (fun _ ↦ 1) n 0 :=
  (karyTreeEquivOrderMotzkin k n hk).trans (orderMotzkinEquivOneColored (k - 1) n 0)

/-- Enumeration of `k`-ary trees with `n` edges for `k ≥ 2`:
$\vert \mathcal{T}_n^k \vert = M_{n,0}^{k-1}(\vec{1}, \vec{1})$. -/
theorem karyTreeCount_eq_coloredMotzkinCount (k n : ℕ) (hk : 2 ≤ k) :
    karyTreeCount k n = coloredMotzkinCount (k - 1) (fun _ ↦ 1) (fun _ ↦ 1) n 0 := by
  rw [karyTreeCount_def, coloredMotzkinCount_def]
  exact Fintype.card_congr (karyTreeEquivMotzkin k n hk)

/-! ### Corollary 3.12 (Repaired): Degree-Restricted $k$-ary Trees -/

/-- Repaired `{0, 1}`-color indicator tuple $\vec{\alpha}_S$ of length `k - 1` for
degree-restricted `k`-ary trees: entry `i : Fin (k - 1)` equals `1` if `i.val + 1 ∈ S` and `0`
otherwise, since a non-leaf vertex with `m` children ($1 \le m \le k - 1$) produces down step
$D_{m - 1}$. -/
@[expose] def treeRestrictedAlpha (k : ℕ) (S : Finset ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ if i.val + 1 ∈ S then 1 else 0

@[simp]
theorem treeRestrictedAlpha_apply (k : ℕ) (S : Finset ℕ) (i : Fin (k - 1)) :
    treeRestrictedAlpha k S i = if i.val + 1 ∈ S then 1 else 0 :=
  rfl

private theorem numColors_treeRestricted_eq {k : ℕ} (S : Finset ℕ)
    (i : Fin (k - 1 + 1)) (h : ℕ) :
    (MotzkinStep.down i).numColors (treeRestrictedAlpha k S) (treeRestrictedAlpha k S) h =
      if i.val < k - 1 then if i.val + 1 ∈ S then 1 else 0 else 1 := by
  rw [MotzkinStep.numColors_down_def]
  split_ifs with _ hh <;> simp [treeRestrictedAlpha_apply] <;> simp_all

private theorem valid_treeRestricted_iff_valid_and_mem {k : ℕ} (S : Finset ℕ) :
    ∀ (y m : ℕ) (w : List (MotzkinStep (k - 1))),
      validColoredMotzkinFrom (treeRestrictedAlpha k S) (treeRestrictedAlpha k S) y m
          (toOneColoredSteps w) ↔
        validOrderMotzkinFrom y m w ∧
          ∀ i : Fin (k - 1 + 1), MotzkinStep.down i ∈ w → i.val = k - 1 ∨ i.val + 1 ∈ S := by
  intro y m w
  induction w generalizing y with
  | nil =>
    simp [toOneColoredSteps]
  | cons s rest ih =>
    cases s with
    | up =>
      simp only [toOneColoredSteps, validColoredMotzkinFrom_cons_up,
        validOrderMotzkinFrom_cons_up, List.mem_cons, reduceCtorEq, false_or]
      exact ih (y + 1)
    | down i =>
      simp only [toOneColoredSteps, validColoredMotzkinFrom_cons_down,
        validOrderMotzkinFrom_cons_down, numColors_treeRestricted_eq]
      rw [ih (y - i.val)]
      constructor
      · intro ⟨hiy, hcol, hrest, hmem⟩
        refine ⟨⟨hiy, hrest⟩, fun j hj ↦ ?_⟩
        simp only [List.mem_cons, MotzkinStep.down.injEq] at hj
        rcases hj with rfl | hj
        · by_cases hilt : j.val < k - 1
          · right
            simp only [hilt, ↓reduceIte] at hcol
            by_contra hnot
            simp [hnot] at hcol
          · left
            have hjlt := j.isLt
            omega
        · exact hmem j hj
      · intro ⟨⟨hiy, hrest⟩, hmem⟩
        refine ⟨hiy, ?_, hrest, fun j hj ↦ hmem j (List.mem_cons_of_mem _ hj)⟩
        have h1 := hmem i List.mem_cons_self
        split_ifs with hilt hmem_i
        · exact Nat.zero_lt_one
        · exfalso
          rcases h1 with heq | hmem_i'
          · omega
          · exact hmem_i hmem_i'
        · exact Nat.zero_lt_one

private theorem eq_toOneColoredSteps_of_valid_treeRestricted {k : ℕ} (S : Finset ℕ) :
    ∀ (y m : ℕ) (cs : List (ColoredStep (k - 1))),
      validColoredMotzkinFrom (treeRestrictedAlpha k S) (treeRestrictedAlpha k S) y m cs →
        toOneColoredSteps (cs.map ColoredStep.toMotzkinStep) = cs
  | _, _, [], _ => rfl
  | y, m, .up :: rest, h => by
    simp only [List.map_cons, ColoredStep.toMotzkinStep_up, toOneColoredSteps]
    congr 1
    exact eq_toOneColoredSteps_of_valid_treeRestricted S (y + 1) m rest h
  | y, m, .down i c :: rest, h => by
    simp only [validColoredMotzkinFrom_cons_down, numColors_treeRestricted_eq] at h
    have hle1 : (if i.val < k - 1 then if i.val + 1 ∈ S then 1 else 0 else 1) ≤ 1 := by
      split_ifs <;> omega
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [List.map_cons, ColoredStep.toMotzkinStep_down, toOneColoredSteps]
    congr 1
    exact eq_toOneColoredSteps_of_valid_treeRestricted S (y - i.val) m rest h.2.2

private theorem mem_down_childrenToSteps_iff {k : ℕ} (hk : 2 ≤ k) (idx : Fin (k - 1 + 1))
    (j : Fin (k - 1 + 1)) :
    ∀ (L : List (OrderedTree Unit)),
      (MotzkinStep.down j ∈ childrenToSteps hk idx L ↔
        L ≠ [] ∧ (j = idx ∨ ∃ c ∈ L, MotzkinStep.down j ∈ orderedTreeToSteps hk c))
  | [] => by simp
  | [c] => by
    simp only [childrenToSteps_singleton, List.mem_cons, MotzkinStep.down.injEq, ne_eq,
      List.cons_ne_nil, not_false_eq_true, true_and]
    constructor
    · intro h
      rcases h with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr ⟨c, by simp, hc⟩
    · intro h
      rcases h with rfl | ⟨x, hx, hxj⟩
      · exact Or.inl rfl
      · simp only [List.not_mem_nil, or_false] at hx
        subst hx
        exact Or.inr hxj
  | c :: d :: rest => by
    have ih := mem_down_childrenToSteps_iff hk idx j (d :: rest)
    simp only [childrenToSteps_cons_cons, List.cons_append, List.mem_cons, reduceCtorEq,
      List.mem_append, false_or, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and] at ih ⊢
    rw [ih]
    constructor
    · rintro (hc | (rfl | ⟨x, hx, hxj⟩))
      · right; exact ⟨c, Or.inl rfl, hc⟩
      · left; rfl
      · right; exact ⟨x, Or.inr hx, hxj⟩
    · rintro (rfl | ⟨x, rfl | hx, hxj⟩)
      · right; left; rfl
      · left; exact hxj
      · right; right; exact ⟨x, hx, hxj⟩

private theorem isRestrictedKaryTree_iff_down_mem {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (hS : S ⊆ Finset.range k) (h0 : 0 ∈ S) :
    ∀ {t : OrderedTree Unit}, isKaryTree k t →
      (isRestrictedKaryTree k S t ↔
        ∀ j : Fin (k - 1 + 1), MotzkinStep.down j ∈ orderedTreeToSteps hk t →
          j.val = k - 1 ∨ j.val + 1 ∈ S)
  | .node _ [], _ => by simp [h0]
  | .node l (c :: cs), ht => by
    rw [isKaryTree_node_cons] at ht
    rw [isRestrictedKaryTree_node_cons, orderedTreeToSteps_node_cons hk l c cs ht.1]
    have ihc := isRestrictedKaryTree_iff_down_mem hk S hS h0 ht.2.1
    have ihcs : ∀ d ∈ cs,
        (isRestrictedKaryTree k S d ↔
          ∀ j : Fin (k - 1 + 1), MotzkinStep.down j ∈ orderedTreeToSteps hk d →
            j.val = k - 1 ∨ j.val + 1 ∈ S) :=
      fun d hd ↦ isRestrictedKaryTree_iff_down_mem hk S hS h0 (ht.2.2 d hd)
    constructor
    · rintro ⟨hdeg, hc_r, hcs_r⟩ j hj
      rw [mem_down_childrenToSteps_iff] at hj
      rcases hj with ⟨_, rfl | ⟨x, hx, hxj⟩⟩
      · rcases hdeg with heq | hmem
        · left; dsimp; omega
        · right; dsimp; rwa [Nat.add_comm]
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ihc.mp hc_r j hxj
        · exact (ihcs x hx).mp (hcs_r x hx) j hxj
    · intro hmem
      refine ⟨?_, ?_, ?_⟩
      · have hidx := hmem ⟨cs.length, by omega⟩
          ((mem_down_childrenToSteps_iff hk ⟨cs.length, by omega⟩
            ⟨cs.length, by omega⟩ (c :: cs)).mpr ⟨List.cons_ne_nil _ _, Or.inl rfl⟩)
        rcases hidx with heq | hmemS
        · left; dsimp at heq; omega
        · right; dsimp at hmemS; rwa [Nat.add_comm] at hmemS
      · rw [ihc]
        intro j hj
        exact hmem j ((mem_down_childrenToSteps_iff hk ⟨cs.length, by omega⟩ j (c :: cs)).mpr
          ⟨List.cons_ne_nil _ _, Or.inr ⟨c, List.mem_cons_self, hj⟩⟩)
      · intro d hd
        rw [ihcs d hd]
        intro j hj
        exact hmem j ((mem_down_childrenToSteps_iff hk ⟨cs.length, by omega⟩ j (c :: cs)).mpr
          ⟨List.cons_ne_nil _ _, Or.inr ⟨d, List.mem_cons_of_mem _ hd, hj⟩⟩)

/-- Explicit bijection between `(k, S)`-restricted `k`-ary trees with `n` edges
($\mathcal{T}_n^{k,S}$) and $(\vec{\alpha}_S, \vec{\alpha}_S)$-colored order-`(k - 1)` Motzkin
paths of length `n` ending at height `0`, for `k ≥ 2`, `S ⊆ {0, ..., k - 1}`, and `0 ∈ S`,
where `treeRestrictedAlpha k S i = 1` iff `i.val + 1 ∈ S`. -/
def restrictedKaryTreeEquivMotzkin (k : ℕ) (S : Finset ℕ) (n : ℕ) (hk : 2 ≤ k)
    (hS : S ⊆ Finset.range k) (h0 : 0 ∈ S) :
    RestrictedKaryTree k S n ≃
      ColoredMotzkinPath (k - 1) (treeRestrictedAlpha k S) (treeRestrictedAlpha k S) n 0 where
  toFun T :=
    have hkary : isKaryTree k T.1 := isKaryTree_of_isRestrictedKaryTree hS T.2.1
    have hsteps := (isRestrictedKaryTree_iff_down_mem hk S hS h0 hkary).mp T.2.1
    have hord := validOrderMotzkinFrom_orderedTreeToSteps hk hkary 0
    { steps := toOneColoredSteps (orderedTreeToSteps hk T.1)
      length_steps := by
        rw [length_toOneColoredSteps, length_orderedTreeToSteps hk hkary, T.2.2]
      valid := (valid_treeRestricted_iff_valid_and_mem S 0 0 (orderedTreeToSteps hk T.1)).mpr
        ⟨hord, hsteps⟩ }
  invFun P :=
    have hord : validOrderMotzkinFrom 0 0 (P.steps.map ColoredStep.toMotzkinStep) :=
      validOrderMotzkinFrom_map_toMotzkinStep 0 0 P.steps P.valid
    have hspec := decodeValidSteps_spec hk (P.steps.map ColoredStep.toMotzkinStep) hord
    have hsteps_eq : toOneColoredSteps (P.steps.map ColoredStep.toMotzkinStep) = P.steps :=
      eq_toOneColoredSteps_of_valid_treeRestricted S 0 0 P.steps P.valid
    have hvalid_ord : validOrderMotzkinFrom 0 0 (P.steps.map ColoredStep.toMotzkinStep) ∧
        ∀ j : Fin (k - 1 + 1),
          MotzkinStep.down j ∈ P.steps.map ColoredStep.toMotzkinStep →
            j.val = k - 1 ∨ j.val + 1 ∈ S :=
      (valid_treeRestricted_iff_valid_and_mem S 0 0
        (P.steps.map ColoredStep.toMotzkinStep)).mp (hsteps_eq.symm ▸ P.valid)
    have hmem_restr : ∀ j : Fin (k - 1 + 1),
        MotzkinStep.down j ∈ orderedTreeToSteps hk
          (decodeValidSteps k (P.steps.map ColoredStep.toMotzkinStep)) →
            j.val = k - 1 ∨ j.val + 1 ∈ S := by
      rw [hspec.2]
      exact hvalid_ord.2
    ⟨decodeValidSteps k (P.steps.map ColoredStep.toMotzkinStep),
      (isRestrictedKaryTree_iff_down_mem hk S hS h0 hspec.1).mpr hmem_restr, by
        rw [← length_orderedTreeToSteps hk hspec.1, hspec.2, List.length_map, P.length_steps]⟩
  left_inv T := by
    apply Subtype.ext
    have hkary : isKaryTree k T.1 := isKaryTree_of_isRestrictedKaryTree hS T.2.1
    have hmap := toOneColoredSteps_map (orderedTreeToSteps hk T.1)
    have hparse := parseChildren_orderedTreeToSteps hk hkary
    change OrderedTree.node ()
      (parseChildren (k := k) 0 (List.map ColoredStep.toMotzkinStep
        (toOneColoredSteps (orderedTreeToSteps hk T.1)))).1 = T.1
    rw [hmap, hparse, orderedTree_unit_node_children]
  right_inv P := by
    ext1
    have hord : validOrderMotzkinFrom 0 0 (P.steps.map ColoredStep.toMotzkinStep) :=
      validOrderMotzkinFrom_map_toMotzkinStep 0 0 P.steps P.valid
    have hspec := decodeValidSteps_spec hk (P.steps.map ColoredStep.toMotzkinStep) hord
    change toOneColoredSteps (orderedTreeToSteps hk
      (decodeValidSteps k (List.map ColoredStep.toMotzkinStep P.steps))) = P.steps
    rw [hspec.2]
    exact eq_toOneColoredSteps_of_valid_treeRestricted S 0 0 P.steps P.valid

/-- Enumeration of `(k, S)`-restricted `k`-ary trees with `n` edges for `k ≥ 2`,
`S ⊆ {0, ..., k - 1}`, and `0 ∈ S`:
$\vert \mathcal{T}_n^{k,S} \vert = M_{n,0}^{k-1}(\vec{\alpha}_S, \vec{\alpha}_S)$. -/
theorem restrictedKaryTreeCount_eq_coloredMotzkinCount (k : ℕ) (S : Finset ℕ) (n : ℕ)
    (hk : 2 ≤ k) (hS : S ⊆ Finset.range k) (h0 : 0 ∈ S) :
    restrictedKaryTreeCount k S n =
      coloredMotzkinCount (k - 1) (treeRestrictedAlpha k S) (treeRestrictedAlpha k S) n 0 := by
  rw [restrictedKaryTreeCount_def, coloredMotzkinCount_def]
  exact Fintype.card_congr (restrictedKaryTreeEquivMotzkin k S n hk hS h0)

/-! ### Source Discrepancy Counterexamples for Corollary 3.12 -/

private theorem card_restrictedKaryTree_two_singleton_one_zero :
    restrictedKaryTreeCount 2 {1} 0 = 0 := by
  rw [restrictedKaryTreeCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨t, hr, he⟩ ↦ ?_⟩
  rcases t with ⟨⟨⟩, _ | ⟨_, _⟩⟩
  · simp only [isRestrictedKaryTree_node_nil, Finset.mem_singleton] at hr; omega
  · simp only [treeEdgeCount_node_cons] at he; omega

private theorem card_restrictedKaryTree_three_zero_two_one :
    restrictedKaryTreeCount 3 {0, 2} 1 = 0 := by
  rw [restrictedKaryTreeCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨t, hr, he⟩ ↦ ?_⟩
  rcases t with ⟨⟨⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · simp only [treeEdgeCount_node_nil] at he; omega
  · simp only [isRestrictedKaryTree_node_cons, List.length_nil, add_zero, Finset.mem_insert,
      Finset.mem_singleton] at hr
    omega
  · simp only [treeEdgeCount_node_cons] at he; omega

/-- **Erratum Counterexample 1**:
The source statement omits the hypothesis `0 ∈ S` needed for leaves when `n = 0`. At `k = 2`,
`S = {1} ⊆ {0, 1}`, `n = 0`, there are no `({1})`-restricted `2`-ary `0`-edge trees
(`restrictedKaryTreeCount 2 {1} 0 = 0`), whereas the un-repaired right-hand side evaluates to
`1`. -/
theorem erratum_cor_3_12_missing_zero_counterexample :
    restrictedKaryTreeCount 2 {1} 0 = 0 ∧
      coloredMotzkinCount 1 (fun i : Fin 1 ↦ if i.val ∈ ({1} : Finset ℕ) then 1 else 0)
        (fun i : Fin 1 ↦ if i.val ∈ ({1} : Finset ℕ) then 1 else 0) 0 0 = 1 := by
  refine ⟨card_restrictedKaryTree_two_singleton_one_zero, ?_⟩
  exact coloredMotzkinCount_zero_zero 1 _ _

/-- **Erratum Counterexample 2**:
The source paper defines `α_i = 1` iff `i ∈ S` (without index shift `+ 1` and writing a
`(k - 1)`-tuple indexed `0, ..., k - 1`). Even when `0 ∈ S` holds (`k = 3`, `S = {0, 2}`, `n = 1`),
a single-edge tree has root out-degree `1 ∉ {0, 2, 3}`, so `restrictedKaryTreeCount 3 {0, 2} 1 = 0`,
whereas the un-shifted `α_i = 1 ↔ i ∈ S` formula yields `α_0 = 1` and gives
`M_{1,0}^2((1, 0), (1, 0)) = 1`. -/
theorem erratum_cor_3_12_index_shift_counterexample :
    restrictedKaryTreeCount 3 {0, 2} 1 = 0 ∧
      coloredMotzkinCount 2 (fun i : Fin 2 ↦ if i.val ∈ ({0, 2} : Finset ℕ) then 1 else 0)
        (fun i : Fin 2 ↦ if i.val ∈ ({0, 2} : Finset ℕ) then 1 else 0) 1 0 = 1 := by
  refine ⟨card_restrictedKaryTree_three_zero_two_one, ?_⟩
  rw [coloredMotzkinCount_succ_zero, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Finset.mem_insert, Finset.mem_singleton, ↓reduceIte,
    one_ne_zero, OfNat.one_ne_ofNat, or_self]
  rw [coloredMotzkinCount_zero_zero, coloredMotzkinCount_zero_succ, coloredMotzkinCount_zero_succ]
  norm_num

end Papers.arxiv_2012_14947
