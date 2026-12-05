module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Trahtman's DFA Algorithms and Road Coloring (`arXiv:2011.05575`)

This module formalizes the foundational definitions from Section 1 (*Preliminary*) and Section 3
(*The algorithm for synchronizing coloring* / *$k$-synchronizing coloring*) of Avraham N. Trahtman,
*Some new Features and Algorithms for the Study of DFA* (`arXiv:2011.05575`).

## Main definitions

- `Papers.arxiv_2011_05575.Multidigraph`: finite directed multigraph `(V, E, src, tgt)`, bridging
  to `Cslib.Multidigraph.toDigraph`.
- `Papers.arxiv_2011_05575.Multidigraph.Walk`, `IsStronglyConnected`, `IsSinkSCC`,
  `HasConstantOutdegree`, `cycleGcd`, `IsAGWGraph`: paths, cycles, strong connectivity, sink SCCs,
  uniform outdegree, cycle-length gcd, and Adler–Goodwyn–Weiss (AGW) graphs.
- `Papers.arxiv_2011_05575.Multidigraph.CompleteColoring`: deterministic complete edge colorings
  and their induced `Cslib.FLTS` and Mathlib `DFA`.
- `Papers.arxiv_2011_05575.IsSynchronizingWord`, `IsKSynchronizingWord`,
  `HasSynchronizingColoring`, `HasKSynchronizingColoring`: synchronizing and $k$-synchronizing
  words and colorings.
- `Papers.arxiv_2011_05575.StablePair`, `stabilityClosure`, `IsCongruence`,
  `quotientMultidigraph`: stability relation, reflexive-transitive closure $\rho$, automaton
  congruences, and quotient multigraph $\Gamma/\rho$.
- `Papers.arxiv_2011_05575.PartialDFA`: partial deterministic finite automata for non-complete
  transition graphs (Section 2.1 and Section 5).

## Main results

- `Papers.arxiv_2011_05575.Multidigraph.dvd_cycleGcd_iff`: universal characterization of the
  cycle-length gcd.
- `Papers.arxiv_2011_05575.Multidigraph.dvd_cycleGcd_iff_simple`: equivalence between the gcd
  of all closed walk lengths and the gcd of all simple cycle lengths.
- `Papers.arxiv_2011_05575.isSynchronizingWord_iff_ncard_eq_one` and
  `Papers.arxiv_2011_05575.isKSynchronizingWord_iff_ncard_le`: cardinality characterizations
  of synchronizing and $k$-synchronizing words.
-/

public section

namespace Papers.arxiv_2011_05575

universe u v w

/-! ### Directed multigraphs, walks, cycles, and AGW graphs -/

/-- A directed multigraph with vertex type `V`, edge type `E`, source map `src`, and target map
`tgt`. Parallel edges and self-loops are permitted. -/
@[ext]
structure Multidigraph (V : Type u) (E : Type v) where
  /-- Source (start) vertex of an edge. -/
  src : E → V
  /-- Target (end) vertex of an edge. -/
  tgt : E → V

namespace Multidigraph

variable {V : Type u} {E : Type v}

/-- Underlying simple directed graph (`Digraph V`) via `Cslib.Multidigraph.toDigraph`. -/
@[expose] def toDigraph (G : Multidigraph V E) : Digraph V :=
  Cslib.Multidigraph.toDigraph G.src G.tgt

@[simp]
theorem toDigraph_adj (G : Multidigraph V E) {x y : V} :
    G.toDigraph.Adj x y ↔ ∃ e : E, G.src e = x ∧ G.tgt e = y :=
  Cslib.Multidigraph.toDigraph_adj

/-- A directed walk (path as a sequence of edges, `main.tex:116-117`) in a multidigraph `G` from
vertex `x` to vertex `y`. -/
inductive Walk (G : Multidigraph V E) : V → V → Type (max u v)
  /-- Empty walk of length `0` at vertex `x`. -/
  | nil (x : V) : Walk G x x
  /-- Prepend an edge `e` from `x` to `y` onto a walk from `y` to `z`. -/
  | cons {x y z : V} (e : E) (hsrc : G.src e = x) (htgt : G.tgt e = y)
      (p : Walk G y z) : Walk G x z

namespace Walk

variable {G : Multidigraph V E}

/-- Number of edges in a walk. -/
@[expose] def length : {x y : V} → G.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ p => p.length + 1

@[simp]
theorem length_nil (x : V) : (Walk.nil (G := G) x).length = 0 := rfl

@[simp]
theorem length_cons {x y z : V} (e : E) (hsrc : G.src e = x) (htgt : G.tgt e = y)
    (p : G.Walk y z) : (Walk.cons e hsrc htgt p).length = p.length + 1 := rfl

/-- Single-edge walk. -/
@[expose] def single (e : E) : G.Walk (G.src e) (G.tgt e) :=
  .cons e rfl rfl (.nil (G.tgt e))

@[simp]
theorem length_single (e : E) : (Walk.single (G := G) e).length = 1 := rfl

/-- Concatenation of two walks. -/
@[expose] def append : {x y z : V} → G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e hs ht p, q => .cons e hs ht (p.append q)

@[simp]
theorem length_append {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ _ _ ih => simp [append, ih, Nat.add_right_comm]

/-- List of vertices visited by a walk, starting with the start vertex and ending with the end
vertex. -/
@[expose] def support : {x y : V} → G.Walk x y → List V
  | _, _, .nil x => [x]
  | x, _, .cons _ _ _ p => x :: p.support

@[simp]
theorem support_nil (x : V) : (Walk.nil (G := G) x).support = [x] := rfl

@[simp]
theorem support_cons {x y z : V} (e : E) (hsrc : G.src e = x) (htgt : G.tgt e = y)
    (p : G.Walk y z) : (Walk.cons e hsrc htgt p).support = x :: p.support := rfl

theorem length_support {x y : V} (p : G.Walk x y) : p.support.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem support_ne_nil {x y : V} (p : G.Walk x y) : p.support ≠ [] := by
  cases p <;> simp

theorem head_support {x y : V} (p : G.Walk x y) : p.support.head p.support_ne_nil = x := by
  cases p <;> rfl

theorem start_mem_support {x y : V} (p : G.Walk x y) : x ∈ p.support := by
  cases p <;> simp

theorem end_mem_support {x y : V} (p : G.Walk x y) : y ∈ p.support := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Split a walk at any vertex appearing in its support. -/
theorem split_at_mem_support {x y z : V} (p : G.Walk x y) (hz : z ∈ p.support) :
    ∃ (p₁ : G.Walk x z) (p₂ : G.Walk z y), p₁.length + p₂.length = p.length := by
  induction p with
  | nil u =>
    simp only [support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨.nil _, .nil _, rfl⟩
  | cons e hsrc htgt q ih =>
    simp only [support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨.nil _, .cons e hsrc htgt q, by simp⟩
    · obtain ⟨q₁, q₂, hlen⟩ := ih hz
      exact ⟨.cons e hsrc htgt q₁, q₂, by simp [← hlen, Nat.add_right_comm]⟩

/-- A closed walk `p : G.Walk x x` is a simple cycle if it has positive length and no repeated
vertices other than its identical endpoints (`p.support.tail.Nodup`). -/
def IsSimpleCycle {x : V} (p : G.Walk x x) : Prop :=
  0 < p.length ∧ p.support.tail.Nodup

end Walk

/-- A multidigraph is strongly connected if for every pair of vertices `x, y` there exists a
directed walk from `x` to `y` (`main.tex:120-121`). -/
def IsStronglyConnected (G : Multidigraph V E) : Prop :=
  ∀ x y : V, Nonempty (G.Walk x y)

theorem isStronglyConnected_iff (G : Multidigraph V E) :
    G.IsStronglyConnected ↔ ∀ x y : V, Nonempty (G.Walk x y) := Iff.rfl

/-- Strong connectivity of `G` coincides with mutual reachability in `G.toDigraph`. -/
theorem isStronglyConnected_iff_reflTransGen (G : Multidigraph V E) :
    G.IsStronglyConnected ↔ ∀ x y : V, Relation.ReflTransGen G.toDigraph.Adj x y := by
  constructor
  · intro h x y
    obtain ⟨p⟩ := h x y
    induction p with
    | nil _ => exact .refl
    | cons e hsrc htgt _ ih =>
      exact Relation.ReflTransGen.head (G.toDigraph_adj.mpr ⟨e, hsrc, htgt⟩) ih
  · intro h x y
    induction h x y with
    | refl => exact ⟨.nil x⟩
    | tail _ hadj ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨e, hsrc, htgt⟩ := G.toDigraph_adj.mp hadj
      exact ⟨p.append (.cons e hsrc htgt (.nil _))⟩

/-- A strongly connected component `S` of `G` is a sink SCC if it is a nonempty SCC and from every
vertex of `G` there exists a directed walk to some vertex in `S` (`main.tex:122-124`). -/
def IsSinkSCC (G : Multidigraph V E) (S : Set V) : Prop :=
  (∃ u ∈ S, ∀ v, v ∈ S ↔ Nonempty (G.Walk u v) ∧ Nonempty (G.Walk v u)) ∧
    ∀ w : V, ∃ v ∈ S, Nonempty (G.Walk w v)

/-- Every vertex of `G` has outdegree `d` (`main.tex:126-127`, `main.tex:243-244`). -/
def HasConstantOutdegree (G : Multidigraph V E) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card {e : E // G.src e = v} = d

theorem hasConstantOutdegree_iff (G : Multidigraph V E) (d : ℕ) :
    G.HasConstantOutdegree d ↔ ∀ v : V, Nat.card {e : E // G.src e = v} = d := Iff.rfl

theorem hasConstantOutdegree_iff_card_filter [Fintype E] [DecidableEq V]
    (G : Multidigraph V E) (d : ℕ) :
    G.HasConstantOutdegree d ↔ ∀ v : V, (Finset.univ.filter fun e => G.src e = v).card = d := by
  simp only [HasConstantOutdegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Set of lengths of all directed closed walks of positive length in `G`. -/
def cycleLengths (G : Multidigraph V E) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ (x : V) (p : G.Walk x x), p.length = n}

theorem mem_cycleLengths_iff (G : Multidigraph V E) (n : ℕ) :
    n ∈ G.cycleLengths ↔ 0 < n ∧ ∃ (x : V) (p : G.Walk x x), p.length = n := Iff.rfl

/-- Set of lengths of all simple directed cycles in `G`. -/
def simpleCycleLengths (G : Multidigraph V E) : Set ℕ :=
  {n : ℕ | ∃ (x : V) (p : G.Walk x x), p.IsSimpleCycle ∧ p.length = n}

theorem mem_simpleCycleLengths_iff (G : Multidigraph V E) (n : ℕ) :
    n ∈ G.simpleCycleLengths ↔ ∃ (x : V) (p : G.Walk x x), p.IsSimpleCycle ∧ p.length = n :=
  Iff.rfl

/-- Greatest common divisor of the lengths of all cycles of `G` (`0` if `G` has no cycles). -/
noncomputable def cycleGcd (G : Multidigraph V E) : ℕ :=
  sSup {d : ℕ | ∀ n ∈ G.cycleLengths, d ∣ n}

theorem dvd_cycleGcd_iff (G : Multidigraph V E) (d : ℕ) :
    d ∣ G.cycleGcd ↔ ∀ n ∈ G.cycleLengths, d ∣ n := by
  classical
  set D : Set ℕ := {k : ℕ | ∀ n ∈ G.cycleLengths, k ∣ n}
  by_cases hne : G.cycleLengths.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hne
    have hn₀_pos : 0 < n₀ := hn₀.1
    have hD_ne : D.Nonempty := ⟨1, fun _ _ => one_dvd _⟩
    have hD_bdd : BddAbove D := ⟨n₀, fun k hk => Nat.le_of_dvd hn₀_pos (hk n₀ hn₀)⟩
    have hsup_mem : sSup D ∈ D := Nat.sSup_mem hD_ne hD_bdd
    constructor
    · intro hd n hn
      exact dvd_trans hd (hsup_mem n hn)
    · intro hd
      have hlcm_mem : Nat.lcm d (sSup D) ∈ D := fun n hn =>
        Nat.lcm_dvd (hd n hn) (hsup_mem n hn)
      have hle : Nat.lcm d (sSup D) ≤ sSup D := le_csSup hD_bdd hlcm_mem
      have hge : sSup D ≤ Nat.lcm d (sSup D) := by
        have hsup_pos : 0 < sSup D :=
          Nat.pos_of_ne_zero (fun h0 => by
            have := hsup_mem n₀ hn₀
            rw [h0, zero_dvd_iff] at this
            omega)
        by_cases hd0 : d = 0
        · exfalso
          have := hd n₀ hn₀
          rw [hd0, zero_dvd_iff] at this
          omega
        · exact Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_ne_zero hd0) hsup_pos)
            (Nat.dvd_lcm_right _ _)
      have heq : Nat.lcm d (sSup D) = sSup D := le_antisymm hle hge
      rw [cycleGcd, ← heq]
      exact Nat.dvd_lcm_left _ _
  · have hemp : G.cycleLengths = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hD_univ : D = Set.univ := by
      ext k
      simp [D, hemp]
    have hzero : G.cycleGcd = 0 := by
      rw [cycleGcd]
      change sSup D = 0
      rw [hD_univ]
      exact Nat.sSup_of_not_bddAbove fun ⟨b, hb⟩ => Nat.not_succ_le_self b (hb trivial)
    simp [hzero, hemp]

theorem cycleGcd_dvd_of_mem_cycleLengths {G : Multidigraph V E} {n : ℕ}
    (hn : n ∈ G.cycleLengths) : G.cycleGcd ∣ n :=
  (G.dvd_cycleGcd_iff G.cycleGcd).mp dvd_rfl n hn

theorem cycleGcd_pos_of_nonempty_cycleLengths {G : Multidigraph V E}
    (h : G.cycleLengths.Nonempty) : 0 < G.cycleGcd := by
  obtain ⟨n, hn⟩ := h
  exact Nat.pos_of_ne_zero fun h0 => by
    have hd := G.cycleGcd_dvd_of_mem_cycleLengths hn
    rw [h0, zero_dvd_iff] at hd
    exact Nat.ne_of_gt hn.1 hd

/-- Helper: if a walk `q : G.Walk y x` has a repeated vertex in `q.support`, then it decomposes
into a strictly shorter walk `q' : G.Walk y x` and a positive closed walk `c : G.Walk a a` with
`c.length + q'.length = q.length`. -/
private theorem peel_cycle_of_not_nodup {G : Multidigraph V E} :
    ∀ {y x : V} (q : G.Walk y x), ¬ q.support.Nodup →
      ∃ (a : V) (c : G.Walk a a) (q' : G.Walk y x),
        0 < c.length ∧ c.length + q'.length = q.length
  | _, _, .nil _, h => absurd (List.nodup_singleton _) h
  | y, x, .cons e hsrc htgt r, h => by
    simp only [Walk.support_cons, List.nodup_cons] at h
    by_cases hmem : y ∈ r.support
    · obtain ⟨r₁, r₂, hrlen⟩ := r.split_at_mem_support hmem
      exact ⟨y, .cons e hsrc htgt r₁, r₂, by simp, by simp [← hrlen]; omega⟩
    · have hrnd : ¬ r.support.Nodup := fun hr => h ⟨hmem, hr⟩
      obtain ⟨a, c, r', hc, hlen⟩ := peel_cycle_of_not_nodup r hrnd
      exact ⟨a, c, .cons e hsrc htgt r', hc, by simp [← hlen]; omega⟩

/-- The gcd of all positive closed walk lengths equals the gcd of all simple cycle lengths. -/
theorem dvd_cycleGcd_iff_simple (G : Multidigraph V E) (d : ℕ) :
    d ∣ G.cycleGcd ↔ ∀ n ∈ G.simpleCycleLengths, d ∣ n := by
  rw [G.dvd_cycleGcd_iff]
  constructor
  · intro h n ⟨x, p, hp, hlen⟩
    exact h n ⟨hlen ▸ hp.1, x, p, hlen⟩
  · intro hd n ⟨hpos, x, p, hlen⟩
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hnd : p.support.tail.Nodup
      · exact hd n ⟨x, p, ⟨hlen ▸ hpos, hnd⟩, hlen⟩
      · cases p with
        | nil _ => simp at hlen; omega
        | cons e hsrc htgt q =>
          simp only [Walk.support_cons, List.tail_cons] at hnd
          obtain ⟨a, c, q', hc_pos, hsum⟩ := peel_cycle_of_not_nodup q hnd
          have hclosed : (Walk.cons e hsrc htgt q').length = q'.length + 1 := rfl
          have htot : c.length + (Walk.cons e hsrc htgt q').length = n := by
            rw [← hlen]; simp; omega
          rw [← htot]
          exact Nat.dvd_add
            (ih c.length (by omega) hc_pos a c rfl)
            (ih (Walk.cons e hsrc htgt q').length (by omega) (by simp) x
              (Walk.cons e hsrc htgt q') rfl)

/-- An **Adler–Goodwyn–Weiss (AGW) graph** (`main.tex:126-129`): a finite directed strongly
connected multigraph with constant outdegree of all its vertices where the gcd of lengths of all
its cycles is `1`. -/
def IsAGWGraph (G : Multidigraph V E) : Prop :=
  Finite V ∧ Finite E ∧ G.IsStronglyConnected ∧
    (∃ d : ℕ, G.HasConstantOutdegree d) ∧ G.cycleGcd = 1

theorem isAGWGraph_iff (G : Multidigraph V E) :
    G.IsAGWGraph ↔
      Finite V ∧ Finite E ∧ G.IsStronglyConnected ∧
        (∃ d : ℕ, G.HasConstantOutdegree d) ∧ G.cycleGcd = 1 := Iff.rfl

end Multidigraph

/-! ### Deterministic complete edge colorings and induced automata -/

namespace Multidigraph

variable {V : Type u} {E : Type v} {α : Type w}

/-- A complete deterministic edge coloring of a multidigraph `G` with color alphabet `α`
(`main.tex:112-114`, `main.tex:131-133`): no vertex has two distinct outgoing edges of the same
color, and every vertex has an outgoing edge of every color. -/
@[ext]
structure CompleteColoring (G : Multidigraph V E) (α : Type w) where
  /-- Color (letter) assigned to each edge. -/
  color : E → α
  /-- Deterministic: distinct outgoing edges at the same vertex have distinct colors. -/
  deterministic : ∀ {e₁ e₂ : E}, G.src e₁ = G.src e₂ → color e₁ = color e₂ → e₁ = e₂
  /-- Complete: every vertex has an outgoing edge of every color. -/
  complete : ∀ (x : V) (a : α), ∃ e : E, G.src e = x ∧ color e = a

namespace CompleteColoring

variable {G : Multidigraph V E}

/-- Unique outgoing edge from `x` with color `a`. -/
noncomputable def edgeOf (c : G.CompleteColoring α) (x : V) (a : α) : E :=
  (c.complete x a).choose

theorem src_edgeOf (c : G.CompleteColoring α) (x : V) (a : α) :
    G.src (c.edgeOf x a) = x :=
  (c.complete x a).choose_spec.1

theorem color_edgeOf (c : G.CompleteColoring α) (x : V) (a : α) :
    c.color (c.edgeOf x a) = a :=
  (c.complete x a).choose_spec.2

theorem edgeOf_eq_of_src_color (c : G.CompleteColoring α) {e : E} {x : V} {a : α}
    (hsrc : G.src e = x) (hcol : c.color e = a) : c.edgeOf x a = e :=
  c.deterministic ((c.src_edgeOf x a).trans hsrc.symm) ((c.color_edgeOf x a).trans hcol.symm)

/-- The finite labeled transition system (`Cslib.FLTS V α`) determined by a complete coloring. -/
noncomputable def toFLTS (c : G.CompleteColoring α) : Cslib.FLTS V α where
  tr x a := G.tgt (c.edgeOf x a)

@[simp]
theorem toFLTS_tr (c : G.CompleteColoring α) (x : V) (a : α) :
    c.toFLTS.tr x a = G.tgt (c.edgeOf x a) := by
  rfl

theorem toFLTS_tr_eq_tgt (c : G.CompleteColoring α) {e : E} {x : V} {a : α}
    (hsrc : G.src e = x) (hcol : c.color e = a) : c.toFLTS.tr x a = G.tgt e := by
  change G.tgt (c.edgeOf x a) = G.tgt e
  rw [c.edgeOf_eq_of_src_color hsrc hcol]

/-- The Mathlib `DFA α V` determined by a complete coloring together with start and accept sets. -/
noncomputable def toDFA (c : G.CompleteColoring α) (start : V) (accept : Set V) : DFA α V where
  step := c.toFLTS.tr
  start := start
  accept := accept

theorem toDFA_evalFrom_eq_mtr (c : G.CompleteColoring α) (start : V) (accept : Set V)
    (x : V) (s : List α) : (c.toDFA start accept).evalFrom x s = c.toFLTS.mtr x s := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    rw [DFA.evalFrom_cons, ih]
    change c.toFLTS.mtr (c.toFLTS.tr x a) s = c.toFLTS.mtr x ([a] ++ s)
    rw [Cslib.FLTS.mtr_append_eq]
    rfl

/-- Bijection between outgoing edges of `x` and colors `α`. -/
noncomputable def outEquiv (c : G.CompleteColoring α) (x : V) : {e : E // G.src e = x} ≃ α where
  toFun e := c.color e.1
  invFun a := ⟨c.edgeOf x a, c.src_edgeOf x a⟩
  left_inv e := Subtype.ext (c.edgeOf_eq_of_src_color e.2 rfl)
  right_inv a := c.color_edgeOf x a

theorem hasConstantOutdegree (c : G.CompleteColoring α) :
    G.HasConstantOutdegree (Nat.card α) := fun x =>
  Nat.card_congr (c.outEquiv x)

end CompleteColoring

/-- Construct a `CompleteColoring G (Fin d)` from `HasConstantOutdegree G d`. -/
theorem exists_completeColoring_of_hasConstantOutdegree {G : Multidigraph V E} {d : ℕ}
    [Finite E] (hd : G.HasConstantOutdegree d) : Nonempty (G.CompleteColoring (Fin d)) := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have hbij : ∀ x : V, Nonempty ({e : E // G.src e = x} ≃ Fin d) := fun x =>
    ⟨Fintype.equivOfCardEq (by
      have hx := hd x
      rw [Nat.card_eq_fintype_card] at hx
      simpa using hx)⟩
  let e_bij : ∀ x : V, {e : E // G.src e = x} ≃ Fin d := fun x => Classical.choice (hbij x)
  refine ⟨⟨fun e => e_bij (G.src e) ⟨e, rfl⟩, ?_, ?_⟩⟩
  · intro e₁ e₂ hsrc hcol
    have haux : ∀ (x y : V) (hxy : x = y) (p₁ : G.src e₁ = x) (p₂ : G.src e₂ = y),
        e_bij x ⟨e₁, p₁⟩ = e_bij y ⟨e₂, p₂⟩ → e₁ = e₂ := by
      rintro x _ rfl p₁ p₂ h
      exact congrArg Subtype.val ((e_bij x).injective h)
    exact haux (G.src e₁) (G.src e₂) hsrc rfl rfl hcol
  · intro x a
    refine ⟨((e_bij x).symm a).1, ((e_bij x).symm a).2, ?_⟩
    have h3 : e_bij (G.src ((e_bij x).symm a).1) ⟨((e_bij x).symm a).1, rfl⟩ =
        e_bij x ((e_bij x).symm a) := by
      cases ((e_bij x).symm a) with
      | mk val prop =>
        subst prop
        rfl
    rw [h3]
    exact (e_bij x).apply_symm_apply a

/-- Reindex a complete coloring along an alphabet equivalence `α ≃ β`. -/
def CompleteColoring.reindex {G : Multidigraph V E} {β : Type*}
    (c : G.CompleteColoring α) (e : α ≃ β) : G.CompleteColoring β where
  color := e ∘ c.color
  deterministic hsrc hcol := c.deterministic hsrc (e.injective hcol)
  complete x b := by
    obtain ⟨ed, hs, hc⟩ := c.complete x (e.symm b)
    exact ⟨ed, hs, by simp [hc]⟩

theorem CompleteColoring.toFLTS_reindex_tr {G : Multidigraph V E} {β : Type*}
    (c : G.CompleteColoring α) (e : α ≃ β) (x : V) (b : β) :
    (c.reindex e).toFLTS.tr x b = c.toFLTS.tr x (e.symm b) :=
  (c.reindex e).toFLTS_tr_eq_tgt (e := c.edgeOf x (e.symm b)) (x := x) (a := b)
    (c.src_edgeOf x (e.symm b)) (by simp [CompleteColoring.reindex, c.color_edgeOf])

theorem CompleteColoring.toFLTS_reindex_mtr {G : Multidigraph V E} {β : Type*}
    (c : G.CompleteColoring α) (e : α ≃ β) (x : V) (s : List β) :
    (c.reindex e).toFLTS.mtr x s = c.toFLTS.mtr x (s.map e.symm) := by
  induction s generalizing x with
  | nil => rfl
  | cons b s ih =>
    change (c.reindex e).toFLTS.mtr ((c.reindex e).toFLTS.tr x b) s =
      c.toFLTS.mtr (c.toFLTS.tr x (e.symm b)) (s.map e.symm)
    rw [c.toFLTS_reindex_tr, ih]

end Multidigraph

/-! ### Word actions, synchronizing words, and $k$-synchronizing words -/

section Synchronization

variable {V : Type u} {E : Type v} {α : Type w}

/-- Image `P s` of a subset of states `P` under a word `s` (`main.tex:140-141`). -/
def subsetImage (A : Cslib.FLTS V α) (P : Set V) (s : List α) : Set V :=
  (fun x => A.mtr x s) '' P

/-- Image `Γ s` of the entire state set under a word `s` (`main.tex:141-143`). -/
def graphImage (A : Cslib.FLTS V α) (s : List α) : Set V :=
  Set.range fun x => A.mtr x s

theorem mem_graphImage_iff (A : Cslib.FLTS V α) (s : List α) (y : V) :
    y ∈ graphImage A s ↔ ∃ x : V, A.mtr x s = y := Iff.rfl

theorem graphImage_append (A : Cslib.FLTS V α) (s t : List α) :
    graphImage A (s ++ t) = subsetImage A (graphImage A s) t := by
  ext y
  simp only [graphImage, subsetImage, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A.mtr x s, ⟨x, rfl⟩, (Cslib.FLTS.mtr_append_eq (flts := A)).symm⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, Cslib.FLTS.mtr_append_eq⟩

theorem subsetImage_append (A : Cslib.FLTS V α) (P : Set V) (s t : List α) :
    subsetImage A P (s ++ t) = subsetImage A (subsetImage A P s) t := by
  ext y
  simp only [subsetImage, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨A.mtr x s, ⟨x, hx, rfl⟩, (Cslib.FLTS.mtr_append_eq (flts := A)).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Cslib.FLTS.mtr_append_eq⟩

/-- A nonempty word `s ∈ Σ⁺` is synchronizing for `A` if it maps all states to a single state
(`main.tex:145-147`: `|Γ s| = 1`). -/
def IsSynchronizingWord (A : Cslib.FLTS V α) (s : List α) : Prop :=
  s ≠ [] ∧ ∃ q : V, ∀ x : V, A.mtr x s = q

theorem isSynchronizingWord_iff (A : Cslib.FLTS V α) (s : List α) :
    IsSynchronizingWord A s ↔ s ≠ [] ∧ ∃ q : V, ∀ x : V, A.mtr x s = q := Iff.rfl

theorem isSynchronizingWord_iff_ncard_eq_one (A : Cslib.FLTS V α) (s : List α) :
    IsSynchronizingWord A s ↔ s ≠ [] ∧ (graphImage A s).ncard = 1 := by
  constructor
  · rintro ⟨hs, q, hq⟩
    refine ⟨hs, ?_⟩
    have hrange : graphImage A s = {q} := by
      ext y
      simp only [graphImage, Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ => hx.symm.trans (hq x), fun hy => ⟨q, (hq q).trans hy.symm⟩⟩
    rw [hrange, Set.ncard_singleton]
  · rintro ⟨hs, hcard⟩
    refine ⟨hs, ?_⟩
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨q, fun x => ?_⟩
    have hx : A.mtr x s ∈ graphImage A s := ⟨x, rfl⟩
    rw [hq, Set.mem_singleton_iff] at hx
    exact hx

/-- A nonempty word `s ∈ Σ⁺` is $k$-synchronizing for `A` if it maps the state set into a subset
of size at most `k` (`main.tex:270-272`, `main.tex:284-286`). -/
def IsKSynchronizingWord (A : Cslib.FLTS V α) (k : ℕ) (s : List α) : Prop :=
  s ≠ [] ∧ ∃ S : Finset V, S.card ≤ k ∧ ∀ x : V, A.mtr x s ∈ S

theorem isKSynchronizingWord_iff (A : Cslib.FLTS V α) (k : ℕ) (s : List α) :
    IsKSynchronizingWord A k s ↔
      s ≠ [] ∧ ∃ S : Finset V, S.card ≤ k ∧ ∀ x : V, A.mtr x s ∈ S := Iff.rfl

theorem isKSynchronizingWord_iff_ncard_le [Finite V] (A : Cslib.FLTS V α) (k : ℕ) (s : List α) :
    IsKSynchronizingWord A k s ↔ s ≠ [] ∧ (graphImage A s).ncard ≤ k := by
  classical
  constructor
  · rintro ⟨hs, S, hSk, hS⟩
    refine ⟨hs, ?_⟩
    have hsub : graphImage A s ⊆ (S : Set V) := by
      rintro y ⟨x, rfl⟩
      exact hS x
    calc (graphImage A s).ncard ≤ (S : Set V).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet S)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ k := hSk
  · rintro ⟨hs, hcard⟩
    have hfin : (graphImage A s).Finite := Set.toFinite _
    refine ⟨hs, hfin.toFinset, ?_, fun x => hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩
    rwa [← Set.ncard_eq_toFinset_card _ hfin]

theorem isKSynchronizingWord_one_iff [Nonempty V] (A : Cslib.FLTS V α) (s : List α) :
    IsKSynchronizingWord A 1 s ↔ IsSynchronizingWord A s := by
  constructor
  · rintro ⟨hs, S, hS1, hmem⟩
    obtain ⟨x₀⟩ := ‹Nonempty V›
    have hne : S.Nonempty := ⟨A.mtr x₀ s, hmem x₀⟩
    have hcard : S.card = 1 := le_antisymm hS1 (Finset.one_le_card.mpr hne)
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨hs, q, fun x => Finset.mem_singleton.mp (hmem x)⟩
  · rintro ⟨hs, q, hq⟩
    exact ⟨hs, {q}, by simp, fun x => by simp [hq x]⟩

/-- A complete coloring of `G` is synchronizing if its induced automaton possesses a synchronizing
word (`main.tex:149-151`). -/
def Multidigraph.CompleteColoring.IsSynchronizing {G : Multidigraph V E}
    (c : G.CompleteColoring α) : Prop :=
  ∃ s : List α, IsSynchronizingWord c.toFLTS s

theorem Multidigraph.CompleteColoring.isSynchronizing_iff {G : Multidigraph V E}
    (c : G.CompleteColoring α) :
    c.IsSynchronizing ↔ ∃ s : List α, IsSynchronizingWord c.toFLTS s := Iff.rfl

/-- A complete coloring of `G` is $k$-synchronizing if its induced automaton possesses a
$k$-synchronizing word (`main.tex:272-276`). -/
def Multidigraph.CompleteColoring.IsKSynchronizing {G : Multidigraph V E}
    (c : G.CompleteColoring α) (k : ℕ) : Prop :=
  ∃ s : List α, IsKSynchronizingWord c.toFLTS k s

theorem Multidigraph.CompleteColoring.isKSynchronizing_iff {G : Multidigraph V E}
    (c : G.CompleteColoring α) (k : ℕ) :
    c.IsKSynchronizing k ↔ ∃ s : List α, IsKSynchronizingWord c.toFLTS k s := Iff.rfl

/-- A multidigraph `G` has a synchronizing coloring if there exists a complete deterministic edge
coloring over `Fin d` possessing a synchronizing word (`main.tex:244`). -/
def Multidigraph.HasSynchronizingColoring (G : Multidigraph V E) : Prop :=
  ∃ (d : ℕ) (c : G.CompleteColoring (Fin d)), c.IsSynchronizing

theorem Multidigraph.hasSynchronizingColoring_iff (G : Multidigraph V E) :
    G.HasSynchronizingColoring ↔
      ∃ (d : ℕ) (c : G.CompleteColoring (Fin d)), c.IsSynchronizing := Iff.rfl

/-- A multidigraph `G` has a $k$-synchronizing coloring if there exists a complete deterministic
edge coloring over `Fin d` possessing a $k$-synchronizing word (`main.tex:272-276`). -/
def Multidigraph.HasKSynchronizingColoring (G : Multidigraph V E) (k : ℕ) : Prop :=
  ∃ (d : ℕ) (c : G.CompleteColoring (Fin d)), c.IsKSynchronizing k

theorem Multidigraph.hasKSynchronizingColoring_iff (G : Multidigraph V E) (k : ℕ) :
    G.HasKSynchronizingColoring k ↔
      ∃ (d : ℕ) (c : G.CompleteColoring (Fin d)), c.IsKSynchronizing k := Iff.rfl

theorem Multidigraph.hasSynchronizingColoring_iff_exists_finite_alphabet {G : Multidigraph V E} :
    G.HasSynchronizingColoring ↔
      ∃ (α : Type) (_ : Fintype α) (c : G.CompleteColoring α), c.IsSynchronizing := by
  constructor
  · rintro ⟨d, c, hs⟩
    exact ⟨Fin d, inferInstance, c, hs⟩
  · rintro ⟨α, _, c, s, hs_ne, q, hq⟩
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    refine ⟨Fintype.card α, c.reindex e, s.map e, by simpa using hs_ne, q, fun x => ?_⟩
    rw [c.toFLTS_reindex_mtr]
    have hmap : (s.map e).map e.symm = s := by simp [List.map_map]
    rw [hmap]
    exact hq x

end Synchronization

/-! ### Stability relation, automaton congruences, and quotient multigraphs -/

section Stability

variable {V : Type u} {E : Type v} {α : Type w}

/-- Two states `p, q` form a **stable pair** in the automaton `A` (`main.tex:252-253`, citing
Culik–Karhumäki–Kari 2002 and Trahtman 2008) if for every word `u` there exists a word `v`
merging `p u` and `q u`. -/
def StablePair (A : Cslib.FLTS V α) (p q : V) : Prop :=
  ∀ u : List α, ∃ v : List α, A.mtr p (u ++ v) = A.mtr q (u ++ v)

theorem stablePair_iff (A : Cslib.FLTS V α) (p q : V) :
    StablePair A p q ↔ ∀ u : List α, ∃ v : List α, A.mtr p (u ++ v) = A.mtr q (u ++ v) :=
  Iff.rfl

/-- Transitive and reflexive closure `ρ` of the stability relation on `A` (`main.tex:252-253`). -/
def stabilityClosure (A : Cslib.FLTS V α) : V → V → Prop :=
  Relation.ReflTransGen (StablePair A)

theorem stabilityClosure_iff (A : Cslib.FLTS V α) (p q : V) :
    stabilityClosure A p q ↔ Relation.ReflTransGen (StablePair A) p q := Iff.rfl

/-- An equivalence relation `r` on the state set of `A` is a **congruence relation** if it is
compatible with every letter transition (`main.tex:254`). -/
def IsCongruence (A : Cslib.FLTS V α) (r : V → V → Prop) : Prop :=
  Equivalence r ∧ ∀ {p q : V} (a : α), r p q → r (A.tr p a) (A.tr q a)

theorem isCongruence_iff (A : Cslib.FLTS V α) (r : V → V → Prop) :
    IsCongruence A r ↔
      Equivalence r ∧ ∀ {p q : V} (a : α), r p q → r (A.tr p a) (A.tr q a) := Iff.rfl

/-- The `Setoid` underlying an automaton congruence. -/
def IsCongruence.toSetoid {A : Cslib.FLTS V α} {r : V → V → Prop}
    (hr : IsCongruence A r) : Setoid V where
  r := r
  iseqv := hr.1

theorem IsCongruence.equiv {A : Cslib.FLTS V α} {r : V → V → Prop}
    (hr : IsCongruence A r) : Equivalence r := hr.1

theorem IsCongruence.tr_compat {A : Cslib.FLTS V α} {r : V → V → Prop}
    (hr : IsCongruence A r) {p q : V} (a : α) (h : r p q) : r (A.tr p a) (A.tr q a) :=
  hr.2 a h

theorem IsCongruence.mk_eq_mk_iff {A : Cslib.FLTS V α} {r : V → V → Prop}
    (hr : IsCongruence A r) {p q : V} :
    Quotient.mk hr.toSetoid p = Quotient.mk hr.toSetoid q ↔ r p q :=
  Quotient.eq'

/-- Quotient state set `V / r`. -/
abbrev QuotientState {A : Cslib.FLTS V α} {r : V → V → Prop} (hr : IsCongruence A r) : Type u :=
  Quotient hr.toSetoid

/-- Quotient transition system `A / r`. -/
def quotientFLTS (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r) :
    Cslib.FLTS (QuotientState hr) α where
  tr := Quotient.lift (fun x a => Quotient.mk hr.toSetoid (A.tr x a)) (fun _ _ h => by
    funext a
    exact Quotient.sound (hr.2 a h))

@[simp]
theorem quotientFLTS_tr_mk (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r)
    (x : V) (a : α) :
    (quotientFLTS A hr).tr (Quotient.mk hr.toSetoid x) a =
      Quotient.mk hr.toSetoid (A.tr x a) := by
  rfl

theorem quotientFLTS_mtr_mk (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r)
    (x : V) (s : List α) :
    (quotientFLTS A hr).mtr (Quotient.mk hr.toSetoid x) s =
      Quotient.mk hr.toSetoid (A.mtr x s) := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    change (quotientFLTS A hr).mtr
        ((quotientFLTS A hr).tr (Quotient.mk hr.toSetoid x) a) s =
      Quotient.mk hr.toSetoid (A.mtr (A.tr x a) s)
    rw [quotientFLTS_tr_mk, ih]

/-- Underlying quotient directed multigraph `Γ / r` of a colored automaton `A` (`main.tex:254-256`):
vertices are equivalence classes `QuotientState hr`, and edges are `(C, a)` from `C` to `C · a`,
preserving constant outdegree and parallel edges. -/
def quotientMultidigraph (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r) :
    Multidigraph (QuotientState hr) (QuotientState hr × α) where
  src e := e.1
  tgt e := (quotientFLTS A hr).tr e.1 e.2

@[simp]
theorem quotientMultidigraph_src (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r)
    (e : QuotientState hr × α) :
    (quotientMultidigraph A hr).src e = e.1 := by
  rfl

@[simp]
theorem quotientMultidigraph_tgt (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r)
    (e : QuotientState hr × α) :
    (quotientMultidigraph A hr).tgt e = (quotientFLTS A hr).tr e.1 e.2 := by
  rfl

/-- Canonical complete coloring of `quotientMultidigraph A hr` by `α`. -/
def quotientColoring (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r) :
    (quotientMultidigraph A hr).CompleteColoring α where
  color e := e.2
  deterministic := by
    rintro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ hsrc hcol
    exact Prod.ext hsrc hcol
  complete q a := ⟨(q, a), rfl, rfl⟩

theorem quotientColoring_toFLTS (A : Cslib.FLTS V α) {r : V → V → Prop} (hr : IsCongruence A r) :
    (quotientColoring A hr).toFLTS = quotientFLTS A hr := by
  have htr : (quotientColoring A hr).toFLTS.tr = (quotientFLTS A hr).tr := by
    funext q a
    exact (quotientColoring A hr).toFLTS_tr_eq_tgt (e := (q, a)) rfl rfl
  cases h1 : (quotientColoring A hr).toFLTS
  cases h2 : quotientFLTS A hr
  rw [h1, h2] at htr
  simpa using htr

end Stability

/-! ### Partial deterministic finite automata (Section 2.1 and Section 5) -/

/-- A partial (possibly non-complete) deterministic finite automaton (`main.tex:131-133`,
`main.tex:230`, `main.tex:431-441`). -/
@[ext]
structure PartialDFA (V : Type u) (α : Type w) where
  /-- Partial transition function returning `none` if no outgoing edge carries the letter. -/
  step : V → α → Option V

namespace PartialDFA

variable {V : Type u} {α : Type w}

/-- Evaluate a word from state `x` in a partial DFA, returning `none` if any transition is
undefined. -/
@[expose] def evalFrom (M : PartialDFA V α) : V → List α → Option V
  | x, [] => some x
  | x, a :: s => (M.step x a).bind fun y => M.evalFrom y s

@[simp]
theorem evalFrom_nil (M : PartialDFA V α) (x : V) : M.evalFrom x [] = some x := rfl

@[simp]
theorem evalFrom_cons (M : PartialDFA V α) (x : V) (a : α) (s : List α) :
    M.evalFrom x (a :: s) = (M.step x a).bind fun y => M.evalFrom y s := rfl

theorem evalFrom_append (M : PartialDFA V α) (x : V) (s t : List α) :
    M.evalFrom x (s ++ t) = (M.evalFrom x s).bind fun y => M.evalFrom y t := by
  induction s generalizing x with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases M.step x a with
    | none => rfl
    | some y => exact ih y

/-- Careful synchronizing word for a partial DFA: a nonempty word defined on every state that maps
every state to the same target state. -/
def IsSynchronizingWord (M : PartialDFA V α) (s : List α) : Prop :=
  s ≠ [] ∧ ∃ q : V, ∀ x : V, M.evalFrom x s = some q

theorem isSynchronizingWord_iff (M : PartialDFA V α) (s : List α) :
    M.IsSynchronizingWord s ↔ s ≠ [] ∧ ∃ q : V, ∀ x : V, M.evalFrom x s = some q := Iff.rfl

/-- Canonical embedding of a complete transition system (`Cslib.FLTS`) as a `PartialDFA`. -/
@[expose] def ofFLTS (A : Cslib.FLTS V α) : PartialDFA V α where
  step x a := some (A.tr x a)

@[simp]
theorem ofFLTS_step (A : Cslib.FLTS V α) (x : V) (a : α) :
    (ofFLTS A).step x a = some (A.tr x a) := rfl

theorem evalFrom_ofFLTS (A : Cslib.FLTS V α) (x : V) (s : List α) :
    (ofFLTS A).evalFrom x s = some (A.mtr x s) := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    simp only [evalFrom_cons, ofFLTS, Option.bind_some]
    exact ih (A.tr x a)

theorem isSynchronizingWord_ofFLTS_iff (A : Cslib.FLTS V α) (s : List α) :
    (ofFLTS A).IsSynchronizingWord s ↔ Papers.arxiv_2011_05575.IsSynchronizingWord A s := by
  simp [IsSynchronizingWord, Papers.arxiv_2011_05575.IsSynchronizingWord, evalFrom_ofFLTS]

end PartialDFA

end Papers.arxiv_2011_05575
