module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian-Ionut Gavrila, Alexandru Popa, "A
   novel algorithm for clearing financial obligations between companies -- an application within
   the Romanian Ministry of Economy", arXiv:2012.05564, https://arxiv.org/abs/2012.05564.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Papers.arxiv_2012_05564.SCCDecomp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Tarjan's Strongly Connected Components Algorithm (Algorithm 1, `main.tex:199-241`)

This module formalizes Algorithm 1 (`alg:tarjan`, `main.tex:199-241`) of `arXiv:2012.05564`,
both in its literal printed pseudocode and in its repaired single-pass Tarjan form, proving:

1. Concrete counterexamples demonstrating that the literal printed Algorithm 1 pseudocode fails
   to compute strongly connected components due to two line-level discrepancies:
   - `main.tex:212` writes `link[successor] ← min(link[V], link[successor])` instead of
     `link[V] ← min(link[V], link[successor])` (splits the 3-cycle `0 → 1 → 2 → 0`).
   - `main.tex:213` writes `if V is on the Stack` instead of `if successor is on the Stack`
     (leaves vertex `1` stranded on the 2-vertex DAG `1 → 0`).
2. Full correctness of the repaired single-pass Tarjan algorithm (`tarjan`): for any finite
   directed graph `(V, adj)` and exhaustive vertex listing `vs`, `tarjan adj vs` satisfies
   `Cslib.Algorithms.Lean.DFS.IsSCCCondensation adj (tarjan adj vs)`.

## Main definitions

- `TarjanState`: mutable DFS numbering, lowlink, stack, and emitted SCC list.
- `popUntil`: stack popping helper emitting one strongly connected component.
- `tarjanLiteral`, `tarjanLiteralLine213`: literal models of `main.tex:203-239`.
- `tarjanStrongConnect`, `tarjan`: repaired single-pass Tarjan SCC algorithm.

## Main results

- `tarjanLiteral_not_isSCCCondensation_threeCycle`: disproof of literal Algorithm 1 on `Fin 3`.
- `tarjanLiteralLine213_not_isSCCCondensation_twoDag`: disproof of literal line 213 on `Fin 2`.
- `isSCCCondensation_tarjan`: full correctness of repaired Tarjan's algorithm yielding
  `IsSCCCondensation adj (tarjan adj vs)`.
- `isSCCCondensation_tarjan_digraph`: specialization to `Digraph V`.
-/

public section

namespace Papers.arxiv_2012_05564

open Cslib.Algorithms.Lean.DFS

/-! ### Tarjan state and stack popping -/

/-- State maintained by Tarjan's single-pass DFS algorithm (`main.tex:203-239`). -/
structure TarjanState (V : Type*) where
  /-- Number of vertices discovered so far (`num`). -/
  num : ℕ
  /-- Discovery index `order[v]` (`none` if unvisited, `some k` with `1 ≤ k ≤ num` if visited). -/
  order : V → Option ℕ
  /-- Lowlink value `link[v]`. -/
  link : V → ℕ
  /-- Active Tarjan DFS stack (`Stack`, newest vertex at head). -/
  stack : List V
  /-- Completed strongly connected components emitted so far. -/
  comps : List (List V)

/-- Initial empty state of Tarjan's algorithm (`num ← 0`, empty stack, no components). -/
def TarjanState.empty (V : Type*) : TarjanState V :=
  { num := 0
    order := fun _ ↦ none
    link := fun _ ↦ 0
    stack := []
    comps := [] }

/-- Pop vertices from `stk` up to and including `v`, returning `(poppedComponent, remainingStack)`.
Corresponds to the `repeat ... until currentV = auxVertex` loop (`main.tex:222-226`). -/
def popUntil {V : Type*} [DecidableEq V] (v : V) : List V → List V × List V
  | [] => ([], [])
  | x :: xs =>
    if x = v then ([x], xs)
    else
      let r := popUntil v xs
      (x :: r.1, r.2)

/-- When `v` appears after a prefix `pref` not containing `v`, `popUntil v (pref ++ v :: suf)`
returns `(pref ++ [v], suf)`. -/
theorem popUntil_append_cons {V : Type*} [DecidableEq V] {v : V} :
    ∀ {pref suf : List V}, v ∉ pref →
      popUntil v (pref ++ v :: suf) = (pref ++ [v], suf)
  | [], suf, _ => by simp [popUntil]
  | x :: xs, suf, hnot => by
    have hxv : x ≠ v := fun h ↦ hnot (by simp [h])
    have hnot' : v ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem x h)
    simp [popUntil, hxv, popUntil_append_cons hnot']

/-! ### Literal Algorithm 1 (`main.tex:199-241`) and counterexamples -/

/-- Literal translation of `StrongConnect` from Algorithm 1 (`main.tex:203-228`), faithfully
reproducing both `main.tex:212` (`link[successor] ← min(link[V], link[successor])`) and
`main.tex:213` (`if V is on the Stack`). -/
def tarjanStrongConnectLiteral {V : Type*} [DecidableEq V] (adj : V → List V) :
    ℕ → V → TarjanState V → TarjanState V
  | 0, _, s => s
  | fuel + 1, v, s =>
    if (s.order v).isSome then s
    else
      let n := s.num + 1
      let s0 : TarjanState V :=
        { num := n
          order := Function.update s.order v (some n)
          link := Function.update s.link v n
          stack := v :: s.stack
          comps := s.comps }
      let s1 := (adj v).foldl (fun st w ↦
        match st.order w with
        | none =>
          let st' := tarjanStrongConnectLiteral adj fuel w st
          { st' with link := Function.update st'.link w (min (st'.link v) (st'.link w)) }
        | some ow =>
          if v ∈ st.stack then
            { st with link := Function.update st.link v (min (st.link v) ow) }
          else st) s0
      if s1.link v = n then
        let r := popUntil v s1.stack
        { s1 with stack := r.2, comps := r.1 :: s1.comps }
      else s1

/-- Literal Algorithm 1 (`TARJAN`, `main.tex:230-239`). -/
def tarjanLiteral {V : Type*} [DecidableEq V] (adj : V → List V) (vs : List V) :
    List (List V) :=
  (vs.foldl (fun st v ↦
    if (st.order v).isNone then tarjanStrongConnectLiteral adj vs.length v st else st)
    (TarjanState.empty V)).comps

/-- Variant of Algorithm 1 with `main.tex:212` repaired (`link[V] ← min(link[V], link[successor])`)
but retaining literal `main.tex:213` (`if V is on the Stack`). -/
def tarjanStrongConnectLiteral213 {V : Type*} [DecidableEq V] (adj : V → List V) :
    ℕ → V → TarjanState V → TarjanState V
  | 0, _, s => s
  | fuel + 1, v, s =>
    if (s.order v).isSome then s
    else
      let n := s.num + 1
      let s0 : TarjanState V :=
        { num := n
          order := Function.update s.order v (some n)
          link := Function.update s.link v n
          stack := v :: s.stack
          comps := s.comps }
      let s1 := (adj v).foldl (fun st w ↦
        match st.order w with
        | none =>
          let st' := tarjanStrongConnectLiteral213 adj fuel w st
          { st' with link := Function.update st'.link v (min (st'.link v) (st'.link w)) }
        | some ow =>
          if v ∈ st.stack then
            { st with link := Function.update st.link v (min (st.link v) ow) }
          else st) s0
      if s1.link v = n then
        let r := popUntil v s1.stack
        { s1 with stack := r.2, comps := r.1 :: s1.comps }
      else s1

/-- Driver for the line-213-only literal variant of Algorithm 1. -/
def tarjanLiteralLine213 {V : Type*} [DecidableEq V] (adj : V → List V) (vs : List V) :
    List (List V) :=
  (vs.foldl (fun st v ↦
    if (st.order v).isNone then tarjanStrongConnectLiteral213 adj vs.length v st else st)
    (TarjanState.empty V)).comps

/-- **Counterexample to literal Algorithm 1 (`main.tex:212`)**: on the directed 3-cycle
`0 → 1 → 2 → 0`, literal `tarjanLiteral` outputs `[[0], [2, 1]]`, splitting the single strongly
connected component `{0, 1, 2}` and violating `IsSCCCondensation`. -/
theorem tarjanLiteral_not_isSCCCondensation_threeCycle :
    let adj : Fin 3 → List (Fin 3) := fun
      | ⟨0, _⟩ => [1]
      | ⟨1, _⟩ => [2]
      | ⟨2, _⟩ => [0]
    tarjanLiteral adj [0, 1, 2] = [[0], [2, 1]] ∧
      ¬ IsSCCCondensation adj (tarjanLiteral adj [0, 1, 2]) := by
  intro adj
  have hval : tarjanLiteral adj [0, 1, 2] = [[0], [2, 1]] := by decide
  refine ⟨hval, ?_⟩
  intro hcond
  have hsc : StronglyConnected adj (0 : Fin 3) 1 := by
    refine ⟨Relation.ReflTransGen.single (by decide), ?_⟩
    exact (Relation.ReflTransGen.single (b := (2 : Fin 3)) (by decide)).tail (by decide)
  obtain ⟨c, hc, h0, h1⟩ := (hcond.same_comp_iff 0 1).2 hsc
  rw [hval] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp at h0 h1

/-- **Counterexample to literal Algorithm 1 line 213 (`main.tex:213`)**: even with line 212 fixed,
checking `if V is on the Stack` instead of `if successor is on the Stack` on the 2-vertex DAG
`1 → 0` causes vertex `1` to set `link[1] := 1 ≠ 2 = order[1]`, leaving `1` unemitted and
violating `IsSCCCondensation`. -/
theorem tarjanLiteralLine213_not_isSCCCondensation_twoDag :
    let adj : Fin 2 → List (Fin 2) := fun
      | ⟨0, _⟩ => []
      | ⟨1, _⟩ => [0]
    tarjanLiteralLine213 adj [0, 1] = [[0]] ∧
      ¬ IsSCCCondensation adj (tarjanLiteralLine213 adj [0, 1]) := by
  intro adj
  have hval : tarjanLiteralLine213 adj [0, 1] = [[0]] := by decide
  refine ⟨hval, ?_⟩
  intro hcond
  have hmem := hcond.mem_flatten (1 : Fin 2)
  rw [hval] at hmem
  simp at hmem

/-! ### Repaired single-pass Tarjan's algorithm and full correctness proof -/

/-- Repaired `StrongConnect` procedure of Tarjan's algorithm (`main.tex:203-228` with standard
updates `link[V] ← min(link[V], link[successor])` and `if successor ∈ Stack`). -/
def tarjanStrongConnect {V : Type*} [DecidableEq V] (adj : V → List V) :
    ℕ → V → TarjanState V → TarjanState V
  | 0, _, s => s
  | fuel + 1, v, s =>
    if (s.order v).isSome then s
    else
      let n := s.num + 1
      let s0 : TarjanState V :=
        { num := n
          order := Function.update s.order v (some n)
          link := Function.update s.link v n
          stack := v :: s.stack
          comps := s.comps }
      let s1 := (adj v).foldl (fun st w ↦
        match st.order w with
        | none =>
          let st' := tarjanStrongConnect adj fuel w st
          { st' with link := Function.update st'.link v (min (st'.link v) (st'.link w)) }
        | some ow =>
          if w ∈ st.stack then
            { st with link := Function.update st.link v (min (st.link v) ow) }
          else st) s0
      if s1.link v = n then
        let r := popUntil v s1.stack
        { s1 with stack := r.2, comps := r.1 :: s1.comps }
      else s1

/-- Repaired single-pass Tarjan's SCC algorithm (`main.tex:230-239`), returning SCCs in forward
condensation topological order. -/
def tarjan {V : Type*} [DecidableEq V] (adj : V → List V) (vs : List V) : List (List V) :=
  (vs.foldl (fun st v ↦
    if (st.order v).isNone then tarjanStrongConnect adj vs.length v st else st)
    (TarjanState.empty V)).comps

section TarjanProof

variable {V : Type*} {adj : V → List V}

/-- Global invariant of `TarjanState` maintained throughout Tarjan's single-pass DFS. -/
private structure TarjanInv (adj : V → List V) (s : TarjanState V) : Prop where
  order_bound : ∀ u k, s.order u = some k → 1 ≤ k ∧ k ≤ s.num
  order_inj : ∀ u v k, s.order u = some k → s.order v = some k → u = v
  order_surj : ∀ k, 1 ≤ k → k ≤ s.num → ∃ u, s.order u = some k
  stack_nodup : s.stack.Nodup
  comps_ne_nil : ∀ c ∈ s.comps, c ≠ []
  comps_nodup : s.comps.flatten.Nodup
  visited_iff : ∀ u, (s.order u).isSome ↔ u ∈ s.stack ∨ u ∈ s.comps.flatten
  stack_disj : ∀ u, u ∈ s.stack → u ∉ s.comps.flatten
  stack_desc : s.stack.Pairwise (fun u w ↦ ∃ ku kw, s.order u = some ku ∧ s.order w = some kw ∧
    kw < ku)
  comps_closed : ∀ u ∈ s.comps.flatten, ∀ w, Edge adj u w → w ∈ s.comps.flatten
  comps_scc : ∀ c ∈ s.comps, ∀ u ∈ c, ∀ w, w ∈ c ↔ StronglyConnected adj u w
  comps_cond : ∀ {i j : ℕ} (hi : i < s.comps.length) (hj : j < s.comps.length) {u w : V},
    u ∈ s.comps[i] → w ∈ s.comps[j] → Edge adj u w → i ≤ j
  link_reach : ∀ u ∈ s.stack, ∃ k, s.order u = some k ∧ s.link u ≤ k ∧
    ∃ w ∈ s.stack, s.order w = some (s.link u) ∧ Relation.ReflTransGen (Edge adj) u w

/-- The empty state satisfies `TarjanInv`. -/
private theorem tarjanInv_empty : TarjanInv adj (TarjanState.empty V) where
  order_bound := by simp [TarjanState.empty]
  order_inj := by simp [TarjanState.empty]
  order_surj := by intro k h1 h0; simp [TarjanState.empty] at h0; omega
  stack_nodup := List.nodup_nil
  comps_ne_nil := by simp [TarjanState.empty]
  comps_nodup := by simp [TarjanState.empty]
  visited_iff := by simp [TarjanState.empty]
  stack_disj := by simp [TarjanState.empty]
  stack_desc := List.Pairwise.nil
  comps_closed := by simp [TarjanState.empty]
  comps_scc := by simp [TarjanState.empty]
  comps_cond := by intro i j hi; simp [TarjanState.empty] at hi
  link_reach := by simp [TarjanState.empty]

/-- In a valid state, if an unvisited vertex exists, then `s.num < Fintype.card V`. -/
private theorem TarjanInv.num_lt_card_of_none [Fintype V] {s : TarjanState V}
    (h : TarjanInv adj s) {v : V} (hv : s.order v = none) : s.num < Fintype.card V := by
  let f : Option (Fin s.num) → V := fun
    | none => v
    | some i => (h.order_surj (i.val + 1) (by omega) (by omega)).choose
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        have hj := (h.order_surj (j.val + 1) (by omega) (by omega)).choose_spec
        change s.order (f (some j)) = some (j.val + 1) at hj
        rw [← hab] at hj
        simp [f, hv] at hj
    | some i =>
      cases b with
      | none =>
        have hi := (h.order_surj (i.val + 1) (by omega) (by omega)).choose_spec
        change s.order (f (some i)) = some (i.val + 1) at hi
        rw [hab] at hi
        simp [f, hv] at hi
      | some j =>
        have hi := (h.order_surj (i.val + 1) (by omega) (by omega)).choose_spec
        have hj := (h.order_surj (j.val + 1) (by omega) (by omega)).choose_spec
        change s.order (f (some i)) = some (i.val + 1) at hi
        change s.order (f (some j)) = some (j.val + 1) at hj
        rw [hab] at hi
        have heq := Option.some.inj (hi.symm.trans hj)
        exact congrArg some (Fin.ext (by omega))
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  omega

/-- State extension relation between an earlier state `s` and a later state `s'`. -/
private structure TarjanExt (s s' : TarjanState V) : Prop where
  num_le : s.num ≤ s'.num
  order_eq : ∀ u k, s.order u = some k → s'.order u = some k
  link_eq : ∀ u, (s.order u).isSome → s'.link u = s.link u
  stack_suffix : ∃ pref : List V, s'.stack = pref ++ s.stack ∧
    ∀ x ∈ pref, (s.order x).isNone
  comps_suffix : ∃ extra : List (List V), s'.comps = extra ++ s.comps

private theorem TarjanExt.refl (s : TarjanState V) : TarjanExt s s where
  num_le := le_rfl
  order_eq := fun _ _ h ↦ h
  link_eq := fun _ _ ↦ rfl
  stack_suffix := ⟨[], rfl, by simp⟩
  comps_suffix := ⟨[], rfl⟩

/-- Updating `link[v]` preserves `TarjanInv` when `w ∈ st.stack` witnesses `m` via reachability. -/
private theorem tarjanInv_update_link [DecidableEq V] {st : TarjanState V} (hinv : TarjanInv adj st)
    {v : V} (hv_stk : v ∈ st.stack) {m : ℕ}
    (hreach : ∃ w ∈ st.stack, st.order w = some m ∧ Relation.ReflTransGen (Edge adj) v w) :
    TarjanInv adj { st with link := Function.update st.link v (min (st.link v) m) } := by
  refine
    { order_bound := hinv.order_bound
      order_inj := hinv.order_inj
      order_surj := hinv.order_surj
      stack_nodup := hinv.stack_nodup
      comps_ne_nil := hinv.comps_ne_nil
      comps_nodup := hinv.comps_nodup
      visited_iff := hinv.visited_iff
      stack_disj := hinv.stack_disj
      stack_desc := hinv.stack_desc
      comps_closed := hinv.comps_closed
      comps_scc := hinv.comps_scc
      comps_cond := hinv.comps_cond
      link_reach := ?_ }
  intro u hu
  by_cases huv : u = v
  · subst huv
    obtain ⟨k, hk, hlk, w₀, hw₀_stk, hw₀_ord, hw₀_r⟩ := hinv.link_reach u hv_stk
    refine ⟨k, hk, ?_, ?_⟩
    · simp only [Function.update_self]
      exact le_trans (min_le_left _ _) hlk
    · simp only [Function.update_self]
      by_cases hle : st.link u ≤ m
      · rw [min_eq_left hle]
        exact ⟨w₀, hw₀_stk, hw₀_ord, hw₀_r⟩
      · rw [min_eq_right (le_of_not_ge hle)]
        exact hreach
  · simp only [Function.update_of_ne huv]
    exact hinv.link_reach u hu

/-- Strong induction on discovery index showing every vertex in a popped prefix `P` reaches `v`. -/
private theorem prefix_reaches_root {s1 : TarjanState V} (hinv : TarjanInv adj s1)
    {v : V} {n : ℕ}
    {P rem : List V} (hstk : s1.stack = P ++ rem)
    (hP_ord : ∀ x ∈ P, ∃ k, s1.order x = some k ∧ n ≤ k)
    (hP_lt : ∀ x ∈ P, x ≠ v → ∃ k, s1.order x = some k ∧ s1.link x < k)
    (hP_no_esc : ∀ x ∈ P, ∀ y ∈ rem, ¬ Edge adj x y)
    (hP_vis : ∀ x ∈ P, ∀ y, Edge adj x y → (s1.order y).isSome) :
    (∀ x ∈ P, ∀ y, Edge adj x y → y ∈ P ∨ y ∈ s1.comps.flatten) ∧
    (∀ x ∈ P, Relation.ReflTransGen (Edge adj) x v) := by
  have hclosed : ∀ x ∈ P, ∀ y, Edge adj x y → y ∈ P ∨ y ∈ s1.comps.flatten := by
    intro x hx y hxy
    have hvis : (s1.order y).isSome := hP_vis x hx y hxy
    rcases (hinv.visited_iff y).1 hvis with hystk | hyfin
    · rw [hstk, List.mem_append] at hystk
      rcases hystk with hyP | hyrem
      · exact Or.inl hyP
      · exact absurd hxy (hP_no_esc x hx y hyrem)
    · exact Or.inr hyfin
  have hreach_closed : ∀ x ∈ P, ∀ y, Relation.ReflTransGen (Edge adj) x y →
      y ∈ P ∨ y ∈ s1.comps.flatten := by
    intro x hx y hr
    induction hr with
    | refl => exact Or.inl hx
    | tail _ hbc ih =>
      rcases ih with hbP | hbfin
      · exact hclosed _ hbP _ hbc
      · exact Or.inr (hinv.comps_closed _ hbfin _ hbc)
  refine ⟨hclosed, ?_⟩
  have hind : ∀ k : ℕ, ∀ x ∈ P, s1.order x = some k → Relation.ReflTransGen (Edge adj) x v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hox
      by_cases hxv : x = v
      · subst hxv
        exact .refl
      · obtain ⟨kx, hox', hlk⟩ := hP_lt x hx hxv
        have hkx : kx = k := Option.some.inj (hox'.symm.trans hox)
        subst hkx
        have hx_stk : x ∈ s1.stack := by rw [hstk]; exact List.mem_append_left _ hx
        obtain ⟨_, _, _, w, hw_stk, hw_ord, hxw⟩ := hinv.link_reach x hx_stk
        have hw_P : w ∈ P := by
          rcases hreach_closed x hx w hxw with hwP | hwfin
          · exact hwP
          · exact absurd hwfin (hinv.stack_disj w hw_stk)
        exact hxw.trans (ih (s1.link x) hlk w hw_P hw_ord)
  intro x hx
  obtain ⟨k, hox, _⟩ := hP_ord x hx
  exact hind k x hx hox

/-- Main inductive specification of `tarjanStrongConnect`. -/
private theorem tarjanStrongConnect_spec [DecidableEq V] [Fintype V] :
    ∀ (fuel : ℕ) (v : V) (s : TarjanState V),
      TarjanInv adj s →
      Fintype.card V - s.num ≤ fuel →
      let s' := tarjanStrongConnect adj fuel v s
      TarjanInv adj s' ∧
      TarjanExt s s' ∧
      (s'.order v).isSome ∧
      ((s.order v).isNone → v ∉ s'.stack → s'.link v = s.num + 1) ∧
      (∀ x, (s.order x).isNone → (s'.order x).isSome →
        Relation.ReflTransGen (Edge adj) v x ∧
        (∀ y, Edge adj x y → (s'.order y).isSome)) ∧
      (∀ x, (s.order x).isNone → x ∈ s'.stack →
        ∃ k, s'.order x = some k ∧ s'.link x < k) ∧
      (∀ x, (s.order x).isNone → x ∈ s'.stack →
        ∀ y ∈ s.stack, ∀ ky, s.order y = some ky → Edge adj x y → s'.link v ≤ ky)
  | 0, v, s, hinv, hfuel => by
    dsimp only [tarjanStrongConnect]
    have hcard : Fintype.card V ≤ s.num := by omega
    have hvis : (s.order v).isSome := by
      cases hv : s.order v with
      | some _ => rfl
      | none =>
        have hlt := hinv.num_lt_card_of_none hv
        omega
    refine ⟨hinv, TarjanExt.refl s, hvis, ?_, ?_, ?_, ?_⟩
    · intro hnone _
      exact absurd (Option.isNone_iff_eq_none.1 hnone) (Option.isSome_iff_ne_none.1 hvis)
    · intro x hnone hsome; simp [Option.isNone_iff_eq_none.1 hnone] at hsome
    · intro x hnone hstk
      have hsome := (hinv.visited_iff x).2 (Or.inl hstk)
      simp [Option.isNone_iff_eq_none.1 hnone] at hsome
    · intro x hnone hstk
      have hsome := (hinv.visited_iff x).2 (Or.inl hstk)
      simp [Option.isNone_iff_eq_none.1 hnone] at hsome
  | fuel + 1, v, s, hinv, hfuel => by
    dsimp only [tarjanStrongConnect]
    by_cases hvis : (s.order v).isSome
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hvis h)]
      refine ⟨hinv, TarjanExt.refl s, hvis, ?_, ?_, ?_, ?_⟩
      · intro hnone _
        exact absurd (Option.isNone_iff_eq_none.1 hnone) (Option.isSome_iff_ne_none.1 hvis)
      · intro x hnone hsome; simp [Option.isNone_iff_eq_none.1 hnone] at hsome
      · intro x hnone hstk
        have hsome := (hinv.visited_iff x).2 (Or.inl hstk)
        simp [Option.isNone_iff_eq_none.1 hnone] at hsome
      · intro x hnone hstk
        have hsome := (hinv.visited_iff x).2 (Or.inl hstk)
        simp [Option.isNone_iff_eq_none.1 hnone] at hsome
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hvis)]
      have hv_none : s.order v = none := Option.not_isSome_iff_eq_none.1 hvis
      have hv_not_stk : v ∉ s.stack := fun h ↦ hvis ((hinv.visited_iff v).2 (Or.inl h))
      have hv_not_fin : v ∉ s.comps.flatten := fun h ↦ hvis ((hinv.visited_iff v).2 (Or.inr h))
      set n := s.num + 1
      set s0 : TarjanState V :=
        { num := n
          order := Function.update s.order v (some n)
          link := Function.update s.link v n
          stack := v :: s.stack
          comps := s.comps }
      have hinv0 : TarjanInv adj s0 := by
        refine
          { order_bound := ?_
            order_inj := ?_
            order_surj := ?_
            stack_nodup := List.nodup_cons.2 ⟨hv_not_stk, hinv.stack_nodup⟩
            comps_ne_nil := hinv.comps_ne_nil
            comps_nodup := hinv.comps_nodup
            visited_iff := ?_
            stack_disj := ?_
            stack_desc := ?_
            comps_closed := hinv.comps_closed
            comps_scc := hinv.comps_scc
            comps_cond := hinv.comps_cond
            link_reach := ?_ }
        · intro u k hu
          by_cases huv : u = v
          · subst huv
            simp only [s0, Function.update_self, Option.some.injEq] at hu
            subst hu; exact ⟨by omega, le_rfl⟩
          · simp only [s0, Function.update_of_ne huv] at hu
            have hb := hinv.order_bound u k hu
            exact ⟨hb.1, by change k ≤ s.num + 1; omega⟩
        · intro u₁ u₂ k h₁ h₂
          by_cases h1v : u₁ = v <;> by_cases h2v : u₂ = v
          · exact h1v.trans h2v.symm
          · subst h1v
            simp only [s0, Function.update_self, Option.some.injEq] at h₁
            simp only [s0, Function.update_of_ne h2v] at h₂
            have hb := hinv.order_bound u₂ k h₂
            omega
          · subst h2v
            simp only [s0, Function.update_of_ne h1v] at h₁
            simp only [s0, Function.update_self, Option.some.injEq] at h₂
            have hb := hinv.order_bound u₁ k h₁
            omega
          · simp only [s0, Function.update_of_ne h1v] at h₁
            simp only [s0, Function.update_of_ne h2v] at h₂
            exact hinv.order_inj u₁ u₂ k h₁ h₂
        · intro k h1 hk
          change k ≤ s.num + 1 at hk
          rcases Nat.eq_or_lt_of_le hk with rfl | hlt
          · exact ⟨v, by simp [s0, n]⟩
          · obtain ⟨u, hu⟩ := hinv.order_surj k h1 (by omega)
            have huv : u ≠ v := fun h ↦ by subst h; simp [hv_none] at hu
            exact ⟨u, by simp [s0, Function.update_of_ne huv, hu]⟩
        · intro u
          by_cases huv : u = v
          · subst huv; simp [s0]
          · simp only [s0, Function.update_of_ne huv, List.mem_cons, huv, false_or]
            exact hinv.visited_iff u
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hrest
          · exact hv_not_fin
          · exact hinv.stack_disj u hrest
        · refine List.pairwise_cons.2 ⟨?_, ?_⟩
          · intro w hw
            have hws : (s.order w).isSome := (hinv.visited_iff w).2 (Or.inl hw)
            obtain ⟨kw, hkw⟩ := Option.isSome_iff_exists.1 hws
            have hwv : w ≠ v := fun h ↦ hv_not_stk (h ▸ hw)
            have hb := hinv.order_bound w kw hkw
            exact ⟨n, kw, by simp [s0], by simp [s0, Function.update_of_ne hwv, hkw], by omega⟩
          · refine hinv.stack_desc.imp_of_mem ?_
            intro a b ha hb ⟨ka, kb, hka, hkb, hlt⟩
            have hav : a ≠ v := fun h ↦ hv_not_stk (h ▸ ha)
            have hbv : b ≠ v := fun h ↦ hv_not_stk (h ▸ hb)
            exact ⟨ka, kb, by simp [s0, Function.update_of_ne hav, hka],
              by simp [s0, Function.update_of_ne hbv, hkb], hlt⟩
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hrest
          · exact ⟨n, by simp [s0], by simp [s0], u, List.mem_cons_self, by simp [s0], .refl⟩
          · have huv : u ≠ v := fun h ↦ hv_not_stk (h ▸ hrest)
            obtain ⟨k, hk, hlk, w, hw_stk, hw_ord, hxw⟩ := hinv.link_reach u hrest
            have hwv : w ≠ v := fun h ↦ hv_not_stk (h ▸ hw_stk)
            exact ⟨k, by simp [s0, Function.update_of_ne huv, hk],
              by simp [s0, Function.update_of_ne huv, hlk],
              w, List.mem_cons_of_mem v hw_stk,
              by simp [s0, Function.update_of_ne huv, Function.update_of_ne hwv, hw_ord], hxw⟩
      let stepFn : TarjanState V → V → TarjanState V := fun st w ↦
        match st.order w with
        | none =>
          let st' := tarjanStrongConnect adj fuel w st
          { st' with link := Function.update st'.link v (min (st'.link v) (st'.link w)) }
        | some ow =>
          if w ∈ st.stack then
            { st with link := Function.update st.link v (min (st.link v) ow) }
          else st
      let LoopInv (done : List V) (st : TarjanState V) : Prop :=
        TarjanInv adj st ∧
        n ≤ st.num ∧
        (∀ u k, s.order u = some k → st.order u = some k) ∧
        st.order v = some n ∧
        (∀ u, (s.order u).isSome → st.link u = s.link u) ∧
        (∃ pref : List V, st.stack = pref ++ v :: s.stack ∧
          ∀ x ∈ pref, (s.order x).isNone ∧ x ≠ v) ∧
        (∃ extra : List (List V), st.comps = extra ++ s.comps) ∧
        (∀ x, (s.order x).isNone → (st.order x).isSome →
          Relation.ReflTransGen (Edge adj) v x ∧
          (x ≠ v → ∀ y, Edge adj x y → (st.order y).isSome)) ∧
        (∀ w ∈ done, (st.order w).isSome) ∧
        (∀ x, (s.order x).isNone → x ∈ st.stack → x ≠ v →
          ∃ k, st.order x = some k ∧ st.link x < k) ∧
        (∀ x, (s.order x).isNone → x ∈ st.stack →
          ∀ y ∈ s.stack, ∀ ky, s.order y = some ky → Edge adj x y →
            (x ≠ v → st.link v ≤ ky) ∧ (x = v → y ∈ done → st.link v ≤ ky))
      have hloop_init : LoopInv [] s0 := by
        refine ⟨hinv0, le_rfl, ?_, by simp [s0], ?_, ⟨[], rfl, by simp⟩, ⟨[], rfl⟩,
          ?_, by simp, ?_, ?_⟩
        · intro u k hu
          have huv : u ≠ v := fun h ↦ by subst h; simp [hv_none] at hu
          simp [s0, Function.update_of_ne huv, hu]
        · intro u hu
          have huv : u ≠ v := fun h ↦ hvis (h ▸ hu)
          simp [s0, Function.update_of_ne huv]
        · intro x hxnone hxsome
          by_cases hxv : x = v
          · subst hxv; exact ⟨.refl, fun h ↦ absurd rfl h⟩
          · simp [s0, Function.update_of_ne hxv, Option.isNone_iff_eq_none.1 hxnone] at hxsome
        · intro x hxnone hxstk hxv
          rcases List.mem_cons.1 hxstk with rfl | hrest
          · exact absurd rfl hxv
          · have hxs := (hinv.visited_iff x).2 (Or.inl hrest)
            simp [Option.isNone_iff_eq_none.1 hxnone] at hxs
        · intro x hxnone hxstk y _ ky _ _
          constructor
          · intro hxv
            rcases List.mem_cons.1 hxstk with rfl | hrest
            · exact absurd rfl hxv
            · have hxs := (hinv.visited_iff x).2 (Or.inl hrest)
              simp [Option.isNone_iff_eq_none.1 hxnone] at hxs
          · intro _ hy; exact absurd hy List.not_mem_nil
      have hloop_step : ∀ (done : List V) (w : V) (st : TarjanState V),
          Edge adj v w → LoopInv done st → LoopInv (w :: done) (stepFn st w) := by
        intro done w st hvw hL
        rcases hL with ⟨hst_inv, hn_le, hord_ext, hord_v, hlink_old, ⟨pref, hstk_eq, hpref⟩,
          ⟨extra, hcomps_eq⟩, hreach_all, hdone_vis, hlt_nonv, hesc⟩
        have hv_stk : v ∈ st.stack := by rw [hstk_eq]; simp
        have hs_stk_sub : ∀ y ∈ s.stack, y ∈ st.stack := fun y hy ↦ by
          rw [hstk_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem v hy)
        dsimp [stepFn]
        cases hw_ord : st.order w with
        | none =>
          have hfuel_w : Fintype.card V - st.num ≤ fuel := by omega
          have hspec := tarjanStrongConnect_spec fuel w st hst_inv hfuel_w
          set st' := tarjanStrongConnect adj fuel w st
          rcases hspec with ⟨hst'_inv, hst'_ext, hw_vis', hw_pop_link, hnew_w, hlt_w, hesc_w⟩
          set st'' : TarjanState V :=
            { st' with link := Function.update st'.link v (min (st'.link v) (st'.link w)) }
          have hv_stk' : v ∈ st'.stack := by
            obtain ⟨p', hp', _⟩ := hst'_ext.stack_suffix
            rw [hp']; exact List.mem_append_right _ hv_stk
          have hord_v' : st'.order v = some n := hst'_ext.order_eq v n hord_v
          have hv_link_le_n : st'.link v ≤ n := by
            obtain ⟨kv, hkv, hlv, _⟩ := hst'_inv.link_reach v hv_stk'
            have hkn : kv = n := Option.some.inj (hkv.symm.trans hord_v')
            exact hkn ▸ hlv
          have hinv'' : TarjanInv adj st'' := by
            by_cases hw_stk' : w ∈ st'.stack
            · obtain ⟨kw, hkw, hlw, z, hz_stk, hz_ord, hwz⟩ := hst'_inv.link_reach w hw_stk'
              exact tarjanInv_update_link hst'_inv hv_stk'
                ⟨z, hz_stk, hz_ord, (Relation.ReflTransGen.single hvw).trans hwz⟩
            · have hlw_eq : st'.link w = st.num + 1 := hw_pop_link (by simp [hw_ord]) hw_stk'
              have hmin_eq : min (st'.link v) (st'.link w) = st'.link v :=
                min_eq_left (by omega)
              have hst''_eq : st'' = st' := by
                change { st' with link := Function.update st'.link v (min (st'.link v)
                  (st'.link w)) } = st'
                rw [hmin_eq, Function.update_eq_self]
              exact hst''_eq ▸ hst'_inv
          have hlink_v_eq : st'.link v = st.link v :=
            hst'_ext.link_eq v (by simp [hord_v])
          have hlink_v_le : st''.link v ≤ st.link v := by
            simp only [st'', Function.update_self, hlink_v_eq]
            exact min_le_left _ _
          have hlink_v_le_w : st''.link v ≤ st'.link w := by
            simp only [st'', Function.update_self]
            exact min_le_right _ _
          refine ⟨hinv'', le_trans hn_le hst'_ext.num_le,
            fun u k hu ↦ hst'_ext.order_eq u k (hord_ext u k hu), hord_v', ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩
          · intro u hu
            have huv : u ≠ v := fun h ↦ hvis (h ▸ hu)
            simp only [st'', Function.update_of_ne huv]
            obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hu
            have hku := hord_ext u k hk
            rw [hst'_ext.link_eq u (by simp [hku]), hlink_old u hu]
          · obtain ⟨p', hp', hp'_none⟩ := hst'_ext.stack_suffix
            refine ⟨p' ++ pref, by simp [st'', hp', hstk_eq, List.append_assoc], ?_⟩
            intro x hx
            rcases List.mem_append.1 hx with h1 | h2
            · have hxn : st.order x = none := Option.isNone_iff_eq_none.1 (hp'_none x h1)
              have hxv : x ≠ v := fun h ↦ by subst h; simp [hord_v] at hxn
              have hsnone : (s.order x).isNone := by
                cases hso : s.order x with
                | none => rfl
                | some k =>
                  have := hord_ext x k hso
                  simp [hxn] at this
              exact ⟨hsnone, hxv⟩
            · exact hpref x h2
          · obtain ⟨e', he'⟩ := hst'_ext.comps_suffix
            exact ⟨e' ++ extra, by simp [st'', he', hcomps_eq, List.append_assoc]⟩
          · intro x hxnone hxsome
            cases hstx : st.order x with
            | none =>
              have hnw := hnew_w x (by simp [hstx]) hxsome
              exact ⟨(Relation.ReflTransGen.single hvw).trans hnw.1, fun _ ↦ hnw.2⟩
            | some k =>
              have hprev := hreach_all x hxnone (by simp [hstx])
              refine ⟨hprev.1, fun hxv y hxy ↦ ?_⟩
              obtain ⟨ky, hky⟩ := Option.isSome_iff_exists.1 (hprev.2 hxv y hxy)
              simp [st'', hst'_ext.order_eq y ky hky]
          · intro u hu
            rcases List.mem_cons.1 hu with rfl | hdone
            · exact hw_vis'
            · obtain ⟨ku, hku⟩ := Option.isSome_iff_exists.1 (hdone_vis u hdone)
              simp [st'', hst'_ext.order_eq u ku hku]
          · intro x hxnone hxstk hxv
            simp only [st'', Function.update_of_ne hxv]
            cases hstx : st.order x with
            | none => exact hlt_w x (by simp [hstx]) hxstk
            | some k =>
              have hx_old_stk : x ∈ st.stack := by
                obtain ⟨p', hp', hp'_none⟩ := hst'_ext.stack_suffix
                rw [hp', List.mem_append] at hxstk
                rcases hxstk with hp1 | hp2
                · have := Option.isNone_iff_eq_none.1 (hp'_none x hp1)
                  simp [hstx] at this
                · exact hp2
              obtain ⟨k', hk', hlk'⟩ := hlt_nonv x hxnone hx_old_stk hxv
              exact ⟨k', hst'_ext.order_eq x k' hk',
                by rwa [hst'_ext.link_eq x (by simp [hk'])]⟩
          · intro x hxnone hxstk y hy ky hky hxy
            constructor
            · intro hxv
              cases hstx : st.order x with
              | none =>
                have hy_st : y ∈ st.stack := hs_stk_sub y hy
                have hy_ord : st.order y = some ky := hord_ext y ky hky
                have hle_w := hesc_w x (by simp [hstx]) hxstk y hy_st ky hy_ord hxy
                exact le_trans hlink_v_le_w hle_w
              | some k =>
                have hx_old_stk : x ∈ st.stack := by
                  obtain ⟨p', hp', hp'_none⟩ := hst'_ext.stack_suffix
                  rw [hp', List.mem_append] at hxstk
                  rcases hxstk with hp1 | hp2
                  · have := Option.isNone_iff_eq_none.1 (hp'_none x hp1)
                    simp [hstx] at this
                  · exact hp2
                exact le_trans hlink_v_le ((hesc x hxnone hx_old_stk y hy ky hky hxy).1 hxv)
            · intro hxv hy_mem
              rcases List.mem_cons.1 hy_mem with rfl | hy_done
              · -- `y = w`: impossible since `y ∈ s.stack` implies `st.order y = some ky`,
                -- contradicting `st.order w = none`!
                have := hord_ext y ky hky
                simp [hw_ord] at this
              · exact le_trans hlink_v_le
                  ((hesc x hxnone (hxv ▸ hv_stk) y hy ky hky hxy).2 hxv hy_done)
        | some ow =>
          dsimp only
          by_cases hw_stk : w ∈ st.stack
          · simp only [hw_stk, ↓reduceIte]
            set st'' : TarjanState V :=
              { st with link := Function.update st.link v (min (st.link v) ow) }
            have hinv'' : TarjanInv adj st'' :=
              tarjanInv_update_link hst_inv hv_stk
                ⟨w, hw_stk, hw_ord, Relation.ReflTransGen.single hvw⟩
            have hlink_v_le : st''.link v ≤ st.link v := by
              simp only [st'', Function.update_self]
              exact min_le_left _ _
            refine ⟨hinv'', hn_le, hord_ext, hord_v, ?_, ⟨pref, hstk_eq, hpref⟩,
              ⟨extra, hcomps_eq⟩, hreach_all, ?_, ?_, ?_⟩
            · intro u hu
              have huv : u ≠ v := fun h ↦ hvis (h ▸ hu)
              simp [st'', Function.update_of_ne huv, hlink_old u hu]
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hdone
              · simp [st'', hw_ord]
              · exact hdone_vis u hdone
            · intro x hxnone hxstk hxv
              simp only [st'', Function.update_of_ne hxv]
              exact hlt_nonv x hxnone hxstk hxv
            · intro x hxnone hxstk y hy ky hky hxy
              constructor
              · intro hxv
                exact le_trans hlink_v_le ((hesc x hxnone hxstk y hy ky hky hxy).1 hxv)
              · intro hxv hy_mem
                rcases List.mem_cons.1 hy_mem with rfl | hy_done
                · have hkow : ow = ky :=
                    Option.some.inj (hw_ord.symm.trans (hord_ext y ky hky))
                  simp only [st'', Function.update_self, hkow]
                  exact min_le_right _ _
                · exact le_trans hlink_v_le ((hesc x hxnone hxstk y hy ky hky hxy).2 hxv hy_done)
          · simp only [hw_stk, ↓reduceIte]
            refine ⟨hst_inv, hn_le, hord_ext, hord_v, hlink_old, ⟨pref, hstk_eq, hpref⟩,
              ⟨extra, hcomps_eq⟩, hreach_all, ?_, hlt_nonv, ?_⟩
            · intro u hu
              rcases List.mem_cons.1 hu with rfl | hdone
              · simp [hw_ord]
              · exact hdone_vis u hdone
            · intro x hxnone hxstk y hy ky hky hxy
              constructor
              · intro hxv; exact (hesc x hxnone hxstk y hy ky hky hxy).1 hxv
              · intro hxv hy_mem
                rcases List.mem_cons.1 hy_mem with rfl | hy_done
                · exact absurd (hs_stk_sub y hy) hw_stk
                · exact (hesc x hxnone hxstk y hy ky hky hxy).2 hxv hy_done
      -- Step 3: Induct `LoopInv` across `(adj v).foldl stepFn s0`.
      have hfold : ∀ (rem done : List V) (st : TarjanState V),
          (∀ w ∈ rem, Edge adj v w) → LoopInv done st →
          LoopInv (rem.reverse ++ done) (rem.foldl stepFn st) := by
        intro rem
        induction rem with
        | nil => intro done st _ hL; simpa using hL
        | cons w ws ih =>
          intro done st hrem hL
          rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (w :: done) (stepFn st w)
            (fun u hu ↦ hrem u (List.mem_cons_of_mem w hu))
            (hloop_step done w st (hrem w List.mem_cons_self) hL)
      have hL1 := hfold (adj v) [] s0 (fun w hw ↦ hw) hloop_init
      set s1 := (adj v).foldl stepFn s0
      rcases hL1 with ⟨hs1_inv, hn_le1, hord_ext1, hord_v1, hlink_old1, ⟨pref, hstk1, hpref1⟩,
        ⟨extra, hcomps1⟩, hreach1, hdone1, hlt1, hesc1⟩
      have hv_all_nbrs : ∀ y, Edge adj v y → (s1.order y).isSome := fun y hy ↦
        hdone1 y (List.mem_append_left _ (List.mem_reverse.2 hy))
      have hnew_all : ∀ x, (s.order x).isNone → (s1.order x).isSome →
          Relation.ReflTransGen (Edge adj) v x ∧
          (∀ y, Edge adj x y → (s1.order y).isSome) := by
        intro x hxnone hxsome
        have hr := hreach1 x hxnone hxsome
        refine ⟨hr.1, fun y hxy ↦ ?_⟩
        by_cases hxv : x = v
        · subst hxv; exact hv_all_nbrs y hxy
        · exact hr.2 hxv y hxy
      have hesc_all : ∀ x, (s.order x).isNone → x ∈ s1.stack →
          ∀ y ∈ s.stack, ∀ ky, s.order y = some ky → Edge adj x y → s1.link v ≤ ky := by
        intro x hxnone hxstk y hy ky hky hxy
        by_cases hxv : x = v
        · exact (hesc1 x hxnone hxstk y hy ky hky hxy).2 hxv
            (by subst hxv; exact List.mem_append_left _ (List.mem_reverse.2 hxy))
        · exact (hesc1 x hxnone hxstk y hy ky hky hxy).1 hxv
      -- Step 4: Branch on `s1.link v = n` (pop SCC) vs `s1.link v ≠ n`.
      by_cases hroot : s1.link v = n
      · simp only [hroot, ↓reduceIte]
        have hv_not_pref : v ∉ pref := fun h ↦ (hpref1 v h).2 rfl
        have hpop : popUntil v s1.stack = (pref ++ [v], s.stack) := by
          rw [hstk1]
          exact popUntil_append_cons hv_not_pref
        set P : List V := pref ++ [v]
        set s2 : TarjanState V := { s1 with stack := s.stack, comps := P :: s1.comps }
        have hs1_stk_eq : s1.stack = P ++ s.stack := by
          rw [hstk1]; simp [P, List.append_assoc]
        have hP_ne_nil : P ≠ [] := by simp [P]
        have hP_none : ∀ x ∈ P, (s.order x).isNone := by
          intro x hx
          simp only [P, List.mem_append, List.mem_singleton] at hx
          rcases hx with hp | rfl
          · exact (hpref1 x hp).1
          · simp [hv_none]
        have hP_ord : ∀ x ∈ P, ∃ k, s1.order x = some k ∧ n ≤ k := by
          intro x hx
          have hx_stk : x ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hx
          obtain ⟨k, hox⟩ := Option.isSome_iff_exists.1 ((hs1_inv.visited_iff x).2 (Or.inl hx_stk))
          have hge : n ≤ k := by
            by_contra hlt
            have hk_le : k ≤ s.num := by omega
            have hb := hs1_inv.order_bound x k hox
            obtain ⟨u, hu⟩ := hinv.order_surj k hb.1 hk_le
            have hu1 := hord_ext1 u k hu
            have hxu : x = u := hs1_inv.order_inj x u k hox hu1
            subst hxu
            have hnone := hP_none x hx
            simp [hu] at hnone
          exact ⟨k, hox, hge⟩
        have hP_no_esc : ∀ x ∈ P, ∀ y ∈ s.stack, ¬ Edge adj x y := by
          intro x hx y hy hxy
          have hx_stk : x ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hx
          obtain ⟨ky, hky⟩ := Option.isSome_iff_exists.1 ((hinv.visited_iff y).2 (Or.inl hy))
          have hle := hesc_all x (hP_none x hx) hx_stk y hy ky hky hxy
          have hb := hinv.order_bound y ky hky
          omega
        have hP_vis : ∀ x ∈ P, ∀ y, Edge adj x y → (s1.order y).isSome := by
          intro x hx y hxy
          have hx_stk : x ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hx
          exact (hnew_all x (hP_none x hx) ((hs1_inv.visited_iff x).2 (Or.inl hx_stk))).2 y hxy
        have hP_lt : ∀ x ∈ P, x ≠ v → ∃ k, s1.order x = some k ∧ s1.link x < k := by
          intro x hx hxv
          have hx_stk : x ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hx
          exact hlt1 x (hP_none x hx) hx_stk hxv
        obtain ⟨hP_closed, hP_to_v⟩ :=
          prefix_reaches_root hs1_inv hs1_stk_eq hP_ord hP_lt hP_no_esc hP_vis
        have hv_to_P : ∀ x ∈ P, Relation.ReflTransGen (Edge adj) v x := by
          intro x hx
          have hx_stk : x ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hx
          exact (hnew_all x (hP_none x hx) ((hs1_inv.visited_iff x).2 (Or.inl hx_stk))).1
        have hP_reach_closed : ∀ x ∈ P, ∀ y, Relation.ReflTransGen (Edge adj) x y →
            y ∈ P ∨ y ∈ s1.comps.flatten := by
          intro x hx y hr
          induction hr with
          | refl => exact Or.inl hx
          | tail _ hbc ih =>
            rcases ih with hbP | hbfin
            · exact hP_closed _ hbP _ hbc
            · exact Or.inr (hs1_inv.comps_closed _ hbfin _ hbc)
        have hP_scc : ∀ u ∈ P, ∀ w, w ∈ P ↔ StronglyConnected adj u w := by
          intro u hu w
          constructor
          · intro hw
            exact ⟨(hP_to_v u hu).trans (hv_to_P w hw), (hP_to_v w hw).trans (hv_to_P u hu)⟩
          · intro ⟨huw, hwu⟩
            rcases hP_reach_closed u hu w huw with hwP | hwfin
            · exact hwP
            · have hclosed_rt : ∀ {a b : V}, Relation.ReflTransGen (Edge adj) a b →
                  a ∈ s1.comps.flatten → b ∈ s1.comps.flatten := by
                intro a b hab
                induction hab with
                | refl => exact id
                | tail _ hbc ih => exact fun ha ↦ hs1_inv.comps_closed _ (ih ha) _ hbc
              have hu_fin : u ∈ s1.comps.flatten := hclosed_rt hwu hwfin
              have hu_stk : u ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hu
              exact absurd hu_fin (hs1_inv.stack_disj u hu_stk)
        have hinv2 : TarjanInv adj s2 := by
          have hnd_stk : (P ++ s.stack).Nodup := hs1_stk_eq ▸ hs1_inv.stack_nodup
          have hnd_split := List.nodup_append.1 hnd_stk
          refine
            { order_bound := hs1_inv.order_bound
              order_inj := hs1_inv.order_inj
              order_surj := hs1_inv.order_surj
              stack_nodup := hnd_split.2.1
              comps_ne_nil := List.forall_mem_cons.2 ⟨hP_ne_nil, hs1_inv.comps_ne_nil⟩
              comps_nodup := ?_
              visited_iff := ?_
              stack_disj := ?_
              stack_desc := ?_
              comps_closed := ?_
              comps_scc := ?_
              comps_cond := ?_
              link_reach := ?_ }
          · rw [List.flatten_cons, List.nodup_append]
            refine ⟨hnd_split.1, hs1_inv.comps_nodup, fun a ha b hb hab ↦ ?_⟩
            subst hab
            have ha_stk : a ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ ha
            exact hs1_inv.stack_disj a ha_stk hb
          · intro u
            simp only [s2, hs1_inv.visited_iff, hs1_stk_eq, List.mem_append, List.flatten_cons]
            tauto
          · intro u hu hfin
            rw [List.flatten_cons, List.mem_append] at hfin
            rcases hfin with huP | hufin1
            · exact hnd_split.2.2 u huP u hu rfl
            · exact hs1_inv.stack_disj u (by rw [hs1_stk_eq]; exact List.mem_append_right _ hu)
                hufin1
          · exact (List.pairwise_append.1 (hs1_stk_eq ▸ hs1_inv.stack_desc)).2.1
          · intro u hu w huw
            rw [List.flatten_cons, List.mem_append] at hu ⊢
            rcases hu with huP | hufin1
            · exact hP_closed u huP w huw
            · exact Or.inr (hs1_inv.comps_closed u hufin1 w huw)
          · intro c hc
            rcases List.mem_cons.1 hc with rfl | hc1
            · exact hP_scc
            · exact hs1_inv.comps_scc c hc1
          · intro i j hi hj u w hu hw huw
            rcases i with _ | i'
            · exact Nat.zero_le j
            · rcases j with _ | j'
              · simp only [s2, List.getElem_cons_succ, List.getElem_cons_zero] at hu hw
                have hu_fin : u ∈ s1.comps.flatten :=
                  List.mem_flatten.2 ⟨s1.comps[i']'(by simpa [s2] using hi),
                    List.getElem_mem _, hu⟩
                have hw_fin : w ∈ s1.comps.flatten := hs1_inv.comps_closed u hu_fin w huw
                have hw_stk : w ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_left _ hw
                exact absurd hw_fin (hs1_inv.stack_disj w hw_stk)
              · simp only [s2, List.getElem_cons_succ] at hu hw
                exact Nat.succ_le_succ
                  (hs1_inv.comps_cond (by simpa [s2] using hi) (by simpa [s2] using hj) hu hw huw)
          · intro u hu
            have hu_stk1 : u ∈ s1.stack := by rw [hs1_stk_eq]; exact List.mem_append_right _ hu
            obtain ⟨ku, hku, hlu, w, hw_stk1, hw_ord, huw⟩ := hs1_inv.link_reach u hu_stk1
            refine ⟨ku, hku, hlu, w, ?_, hw_ord, huw⟩
            rw [hs1_stk_eq, List.mem_append] at hw_stk1
            rcases hw_stk1 with hwP | hw_rem
            · -- Impossible: `order u ≤ s.num < n ≤ order w = link u ≤ order u`!
              obtain ⟨kw, hkw, hkw_ge⟩ := hP_ord w hwP
              have hkw_eq : kw = s1.link u := Option.some.inj (hkw.symm.trans hw_ord)
              obtain ⟨ku0, hku0⟩ := Option.isSome_iff_exists.1 ((hinv.visited_iff u).2 (Or.inl hu))
              have hku_eq : ku = ku0 := Option.some.inj (hku.symm.trans (hord_ext1 u ku0 hku0))
              have hb := hinv.order_bound u ku0 hku0
              omega
            · exact hw_rem
        rw [hpop]
        refine ⟨hinv2, ?_, by simp [hord_v1], ?_, hnew_all, ?_, ?_⟩
        · exact
            { num_le := by change s.num ≤ s1.num; omega
              order_eq := hord_ext1
              link_eq := hlink_old1
              stack_suffix := ⟨[], rfl, by simp⟩
              comps_suffix := ⟨P :: extra, by simp [hcomps1]⟩ }
        · intro _ _; trivial
        · intro x hxnone hxstk
          have hxs := (hinv.visited_iff x).2 (Or.inl hxstk)
          simp [Option.isNone_iff_eq_none.1 hxnone] at hxs
        · intro x hxnone hxstk
          have hxs := (hinv.visited_iff x).2 (Or.inl hxstk)
          simp [Option.isNone_iff_eq_none.1 hxnone] at hxs
      · simp only [hroot, ↓reduceIte]
        have hv_stk1 : v ∈ s1.stack := by rw [hstk1]; simp
        have hv_link_lt : s1.link v < n := by
          obtain ⟨kv, hkv, hlv, _⟩ := hs1_inv.link_reach v hv_stk1
          have hkn : kv = n := Option.some.inj (hkv.symm.trans hord_v1)
          omega
        refine ⟨hs1_inv, ?_, by simp [hord_v1], ?_, hnew_all, ?_, hesc_all⟩
        · refine
            { num_le := by omega
              order_eq := hord_ext1
              link_eq := hlink_old1
              stack_suffix := ⟨pref ++ [v], by rw [hstk1]; simp [List.append_assoc], ?_⟩
              comps_suffix := ⟨extra, hcomps1⟩ }
          intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hp | rfl
          · exact (hpref1 x hp).1
          · simp [hv_none]
        · intro _ hv_not; exact absurd hv_stk1 hv_not
        · intro x hxnone hxstk
          by_cases hxv : x = v
          · subst hxv; exact ⟨n, hord_v1, hv_link_lt⟩
          · exact hlt1 x hxnone hxstk hxv

/-- When `s.stack = []`, calling `tarjanStrongConnect` returns a state with empty stack. -/
private theorem tarjanStrongConnect_stack_nil [DecidableEq V] [Fintype V] {fuel : ℕ} {v : V}
    {s : TarjanState V}
    (hinv : TarjanInv adj s) (hstk : s.stack = []) (hfuel : Fintype.card V - s.num ≤ fuel) :
    (tarjanStrongConnect adj fuel v s).stack = [] := by
  have hspec := tarjanStrongConnect_spec (adj := adj) fuel v s hinv hfuel
  set s' := tarjanStrongConnect adj fuel v s
  rcases hspec with ⟨hinv', hext', _, _, _, hlt', _⟩
  by_contra hne
  have hmem_ne : ∃ x, x ∈ s'.stack := List.exists_mem_of_ne_nil _ hne
  obtain ⟨pref, hpref_eq, hpref_none⟩ := hext'.stack_suffix
  rw [hstk, List.append_nil] at hpref_eq
  have hall_lt : ∀ x ∈ s'.stack, ∃ k, s'.order x = some k ∧ s'.link x < k := by
    intro x hx
    exact hlt' x (hpref_none x (hpref_eq ▸ hx)) hx
  have hcontra : ∀ k : ℕ, ∀ x ∈ s'.stack, s'.order x ≠ some k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hox
      obtain ⟨kx, hox', hlk⟩ := hall_lt x hx
      have hkx : kx = k := Option.some.inj (hox'.symm.trans hox)
      subst hkx
      obtain ⟨_, _, _, w, hw_stk, hw_ord, _⟩ := hinv'.link_reach x hx
      exact ih (s'.link x) hlk w hw_stk hw_ord
  obtain ⟨x, hx⟩ := hmem_ne
  obtain ⟨k, hox, _⟩ := hall_lt x hx
  exact hcontra k x hx hox

/-- **Correctness of repaired Tarjan's algorithm (Algorithm 1, `main.tex:199-241`)**:
for any finite directed graph `(V, adj)` and exhaustive vertex listing `vs`, `tarjan adj vs`
computes an exact `IsSCCCondensation adj (tarjan adj vs)` in a single DFS pass. -/
theorem isSCCCondensation_tarjan [DecidableEq V] {vs : List V} (hvs : ∀ v, v ∈ vs) :
    IsSCCCondensation adj (tarjan adj vs) := by
  have : Fintype V := Fintype.ofList vs hvs
  have hcard_le : Fintype.card V ≤ vs.length := by
    have hsub : (Finset.univ : Finset V) ⊆ vs.toFinset := fun v _ ↦ List.mem_toFinset.2 (hvs v)
    exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le vs)
  let step : TarjanState V → V → TarjanState V := fun st v ↦
    if (st.order v).isNone then tarjanStrongConnect adj vs.length v st else st
  have houter : ∀ (l : List V) (st : TarjanState V),
      TarjanInv adj st → st.stack = [] →
      let st' := l.foldl step st
      TarjanInv adj st' ∧ st'.stack = [] ∧
      (∀ u, (st.order u).isSome → (st'.order u).isSome) ∧
      (∀ v ∈ l, (st'.order v).isSome) := by
    intro l
    induction l with
    | nil =>
      intro st hinv hstk
      exact ⟨hinv, hstk, fun _ h ↦ h, by simp⟩
    | cons v tl ih =>
      intro st hinv hstk
      rw [List.foldl_cons]
      have hstep : TarjanInv adj (step st v) ∧ (step st v).stack = [] ∧
          (∀ u, (st.order u).isSome → ((step st v).order u).isSome) ∧
          ((step st v).order v).isSome := by
        dsimp [step]
        split_ifs with hnone
        · have hfuel : Fintype.card V - st.num ≤ vs.length := by omega
          have hspec := tarjanStrongConnect_spec (adj := adj) vs.length v st hinv hfuel
          refine ⟨hspec.1, tarjanStrongConnect_stack_nil hinv hstk hfuel, ?_, hspec.2.2.1⟩
          intro u hu
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hu
          simp [hspec.2.1.order_eq u k hk]
        · have hv_some : (st.order v).isSome := by
            cases hvo : st.order v with
            | none => simp [hvo] at hnone
            | some _ => rfl
          exact ⟨hinv, hstk, fun _ h ↦ h, hv_some⟩
      obtain ⟨hinv1, hstk1, hext1, hv1⟩ := hstep
      obtain ⟨hinv2, hstk2, hext2, htl2⟩ := ih (step st v) hinv1 hstk1
      refine ⟨hinv2, hstk2, fun u hu ↦ hext2 u (hext1 u hu), ?_⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | htl
      · exact hext2 u hv1
      · exact htl2 u htl
  obtain ⟨hinv_f, hstk_f, _, hvis_f⟩ := houter vs (TarjanState.empty V) tarjanInv_empty rfl
  change IsSCCCondensation adj (vs.foldl step (TarjanState.empty V)).comps
  refine
    { ne_nil := hinv_f.comps_ne_nil
      nodup_flatten := hinv_f.comps_nodup
      mem_flatten := fun v ↦ ?_
      same_comp_iff := fun u v ↦ ?_
      condensation_le := hinv_f.comps_cond }
  · have hvis := (hinv_f.visited_iff v).1 (hvis_f v (hvs v))
    rw [hstk_f] at hvis
    exact hvis.resolve_left List.not_mem_nil
  · constructor
    · rintro ⟨c, hc, hu, hv⟩
      exact (hinv_f.comps_scc c hc u hu v).1 hv
    · intro huv
      have hu_flat : u ∈ (vs.foldl step (TarjanState.empty V)).comps.flatten := by
        have hvis := (hinv_f.visited_iff u).1 (hvis_f u (hvs u))
        rw [hstk_f] at hvis
        exact hvis.resolve_left List.not_mem_nil
      obtain ⟨c, hc, hu⟩ := List.mem_flatten.1 hu_flat
      exact ⟨c, hc, hu, (hinv_f.comps_scc c hc u hu v).2 huv⟩

/-- Specialization of `isSCCCondensation_tarjan` to any finite `Digraph V`. -/
theorem isSCCCondensation_tarjan_digraph [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {vs : List V} (hvs : ∀ v, v ∈ vs) :
    IsSCCCondensation (digraphAdjList G vs) (tarjan (digraphAdjList G vs) vs) :=
  isSCCCondensation_tarjan hvs

end TarjanProof

end Papers.arxiv_2012_05564
