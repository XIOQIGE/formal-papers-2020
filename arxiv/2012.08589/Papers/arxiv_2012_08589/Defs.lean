module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Tedja, "Sorting Lists with Equal
   Keys Using Mergesort in Linear Time", arXiv:2012.08589, https://arxiv.org/abs/2012.08589.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Linked-List Mergesort with Hop Pointers

This module defines the shared data structures, pointer invariants, cost monoid, stability
predicate, and binary stack-counter arithmetic used throughout the Lean 4 formalization of
Albert Tedja, *Sorting Lists with Equal Keys Using Mergesort in Linear Time* (`arXiv:2012.08589`).

## Main definitions

- `StepCost`: additive commutative monoid tracking both exact key comparisons and elementary
  pointer/loop operations inside `Cslib.Algorithms.Lean.TimeM`.
- `LinkState`: finite-heap singly linked list store on `Fin n` with mutable `next` and `hop`
  pointers, initialized by `initLinkState` with `hop i = i` (Section 5, `main.tex:77`).
- `NextChain`: acyclic `next`-pointer traversal predicate with frame invariance under disjoint
  pointer updates.
- `RepWeakHopChain` / `RepStrictHopChain`: linked-list representations of sorted segment lists
  with hop pointers pointing from each segment head to its segment tail; `RepStrictHopChain`
  captures the maximal equal-key segment invariant of Section 5 (`main.tex:77`).
- `distinctKeyCount`: number of distinct keys in a list.
- `IsStableSorted`: permutation, sortedness by key, and relative-order preservation on every key
  class (Section 8, `main.tex:226`).
- `trailingOnes`: number of trailing `1`-bits in a binary stack counter (Section 3, `main.tex:65`).
- `countDistinctByHops`: `O(k)` hop-pointer traversal counting distinct segments (Section 8,
  `main.tex:228`).
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Cost monoid for `TimeM` -/

/-- Resource cost recording both exact key comparisons and total elementary operations
(comparisons, pointer updates, stack operations, and loop iterations). -/
@[ext]
structure StepCost where
  /-- Exact number of key comparisons performed. -/
  comparisons : ℕ
  /-- Total number of elementary operations performed. -/
  steps : ℕ
  deriving DecidableEq, Repr

namespace StepCost

/-- Zero cost. -/
@[expose] def zero : StepCost := ⟨0, 0⟩

/-- Componentwise addition of costs. -/
@[expose] def add (a b : StepCost) : StepCost :=
  ⟨a.comparisons + b.comparisons, a.steps + b.steps⟩

/-- Cost of a single key comparison (1 comparison, 1 step). -/
@[expose] def cmp : StepCost := ⟨1, 1⟩

/-- Cost of a single non-comparison elementary step (0 comparisons, 1 step). -/
@[expose] def op : StepCost := ⟨0, 1⟩

instance : Zero StepCost := ⟨zero⟩
instance : Add StepCost := ⟨add⟩

@[simp] theorem zero_comparisons : (0 : StepCost).comparisons = 0 := rfl
@[simp] theorem zero_steps : (0 : StepCost).steps = 0 := rfl
@[simp] theorem add_comparisons (a b : StepCost) :
    (a + b).comparisons = a.comparisons + b.comparisons := rfl
@[simp] theorem add_steps (a b : StepCost) :
    (a + b).steps = a.steps + b.steps := rfl
@[simp] theorem cmp_comparisons : cmp.comparisons = 1 := rfl
@[simp] theorem cmp_steps : cmp.steps = 1 := rfl
@[simp] theorem op_comparisons : op.comparisons = 0 := rfl
@[simp] theorem op_steps : op.steps = 1 := rfl

instance : AddCommMonoid StepCost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

/-- A single key comparison ticks both `comparisons` and `steps` by `1`. -/
@[expose] def tickCmp : TimeM StepCost PUnit := TimeM.tick cmp

/-- A single non-comparison pointer/stack step ticks `steps` by `1`. -/
@[expose] def tickOp : TimeM StepCost PUnit := TimeM.tick op

@[simp] theorem ret_tickCmp : tickCmp.ret = () := rfl
@[simp] theorem time_tickCmp : tickCmp.time = cmp := rfl
@[simp] theorem ret_tickOp : tickOp.ret = () := rfl
@[simp] theorem time_tickOp : tickOp.time = op := rfl

end StepCost

/-! ### Linked-list pointer state with hop pointers -/

/-- Mutable pointer state for a singly linked list of `n` nodes indexed by `Fin n`.
Each node `i` has a `next` pointer (`Option (Fin n)`) and a `hop` pointer (`Fin n`)
as in Section 5 (`main.tex:77`) and Appendix A (`main.tex:238-360`). -/
@[ext]
structure LinkState (n : ℕ) where
  /-- Next-node pointer (`none` represents `\oslash`). -/
  next : Fin n → Option (Fin n)
  /-- Hop pointer pointing to the tail of the current equal-key segment (default: self). -/
  hop : Fin n → Fin n

namespace LinkState

/-- Update the `next` pointer of node `u` to `v`. -/
@[expose] def setNext {n : ℕ} (st : LinkState n) (u : Fin n) (v : Option (Fin n)) :
    LinkState n where
  next i := if i = u then v else st.next i
  hop := st.hop

/-- Update the `hop` pointer of node `u` to `v`. -/
@[expose] def setHop {n : ℕ} (st : LinkState n) (u : Fin n) (v : Fin n) :
    LinkState n where
  next := st.next
  hop i := if i = u then v else st.hop i

@[simp] theorem setNext_next_self {n : ℕ} (st : LinkState n) (u : Fin n) (v : Option (Fin n)) :
    (st.setNext u v).next u = v := by
  simp [setNext]

@[simp] theorem setNext_next_of_ne {n : ℕ} (st : LinkState n) {u i : Fin n} (v : Option (Fin n))
    (h : i ≠ u) : (st.setNext u v).next i = st.next i := by
  simp [setNext, h]

@[simp] theorem setNext_hop {n : ℕ} (st : LinkState n) (u : Fin n) (v : Option (Fin n)) :
    (st.setNext u v).hop = st.hop := rfl

@[simp] theorem setHop_hop_self {n : ℕ} (st : LinkState n) (u v : Fin n) :
    (st.setHop u v).hop u = v := by
  simp [setHop]

@[simp] theorem setHop_hop_of_ne {n : ℕ} (st : LinkState n) {u i : Fin n} (v : Fin n)
    (h : i ≠ u) : (st.setHop u v).hop i = st.hop i := by
  simp [setHop, h]

@[simp] theorem setHop_next {n : ℕ} (st : LinkState n) (u v : Fin n) :
    (st.setHop u v).next = st.next := rfl

/-- Initial pointer state for a list of `n` elements: node `i` links to `i + 1`
(or `none` at the end), and every hop pointer defaults to itself (`hop i = i`). -/
@[expose] def init (n : ℕ) : LinkState n where
  next i := if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none
  hop i := i

/-- Initial head pointer for a list of `n` elements. -/
@[expose] def initHead (n : ℕ) : Option (Fin n) :=
  if h : 0 < n then some ⟨0, h⟩ else none

@[simp] theorem init_hop {n : ℕ} (i : Fin n) : (init n).hop i = i := rfl

@[simp] theorem initHead_zero : initHead 0 = none := rfl

theorem initHead_of_pos {n : ℕ} (h : 0 < n) : initHead n = some ⟨0, h⟩ := by
  simp [initHead, h]

theorem init_next_of_lt {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    (init n).next i = some ⟨i.val + 1, h⟩ := by
  simp [init, h]

theorem init_next_of_not_lt {n : ℕ} (i : Fin n) (h : ¬ i.val + 1 < n) :
    (init n).next i = none := by
  simp [init, h]

/-- Pointer-state agreement on a set of nodes `L`. -/
def AgreeOn {n : ℕ} (st₁ st₂ : LinkState n) (L : List (Fin n)) : Prop :=
  ∀ i ∈ L, st₁.next i = st₂.next i ∧ st₁.hop i = st₂.hop i

theorem AgreeOn.next_eq {n : ℕ} {st₁ st₂ : LinkState n} {L : List (Fin n)}
    (h : AgreeOn st₁ st₂ L) {i : Fin n} (hi : i ∈ L) : st₁.next i = st₂.next i :=
  (h i hi).1

theorem AgreeOn.hop_eq {n : ℕ} {st₁ st₂ : LinkState n} {L : List (Fin n)}
    (h : AgreeOn st₁ st₂ L) {i : Fin n} (hi : i ∈ L) : st₁.hop i = st₂.hop i :=
  (h i hi).2

theorem AgreeOn.refl {n : ℕ} (st : LinkState n) (L : List (Fin n)) : AgreeOn st st L :=
  fun _ _ ↦ ⟨rfl, rfl⟩

theorem AgreeOn.symm {n : ℕ} {st₁ st₂ : LinkState n} {L : List (Fin n)}
    (h : AgreeOn st₁ st₂ L) : AgreeOn st₂ st₁ L :=
  fun i hi ↦ ⟨(h i hi).1.symm, (h i hi).2.symm⟩

theorem AgreeOn.trans {n : ℕ} {st₁ st₂ st₃ : LinkState n} {L : List (Fin n)}
    (h₁ : AgreeOn st₁ st₂ L) (h₂ : AgreeOn st₂ st₃ L) : AgreeOn st₁ st₃ L :=
  fun i hi ↦ ⟨(h₁ i hi).1.trans (h₂ i hi).1, (h₁ i hi).2.trans (h₂ i hi).2⟩

theorem AgreeOn.mono {n : ℕ} {st₁ st₂ : LinkState n} {L₁ L₂ : List (Fin n)}
    (h : AgreeOn st₁ st₂ L₂) (hsub : ∀ i ∈ L₁, i ∈ L₂) : AgreeOn st₁ st₂ L₁ :=
  fun i hi ↦ h i (hsub i hi)

/-- `st'` agrees with `st` outside `S` (frame condition). -/
def ModifiesOnly {n : ℕ} (st st' : LinkState n) (S : List (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ S → st'.next i = st.next i ∧ st'.hop i = st.hop i

theorem ModifiesOnly.next_eq {n : ℕ} {st st' : LinkState n} {S : List (Fin n)}
    (h : ModifiesOnly st st' S) {i : Fin n} (hi : i ∉ S) : st'.next i = st.next i :=
  (h i hi).1

theorem ModifiesOnly.hop_eq {n : ℕ} {st st' : LinkState n} {S : List (Fin n)}
    (h : ModifiesOnly st st' S) {i : Fin n} (hi : i ∉ S) : st'.hop i = st.hop i :=
  (h i hi).2

theorem ModifiesOnly.refl {n : ℕ} (st : LinkState n) (S : List (Fin n)) :
    ModifiesOnly st st S :=
  fun _ _ ↦ ⟨rfl, rfl⟩

theorem ModifiesOnly.trans {n : ℕ} {st₁ st₂ st₃ : LinkState n} {S : List (Fin n)}
    (h₁ : ModifiesOnly st₁ st₂ S) (h₂ : ModifiesOnly st₂ st₃ S) :
    ModifiesOnly st₁ st₃ S :=
  fun i hi ↦ ⟨(h₂ i hi).1.trans (h₁ i hi).1, (h₂ i hi).2.trans (h₁ i hi).2⟩

theorem ModifiesOnly.mono {n : ℕ} {st st' : LinkState n} {S₁ S₂ : List (Fin n)}
    (h : ModifiesOnly st st' S₁) (hsub : ∀ i ∈ S₁, i ∈ S₂) :
    ModifiesOnly st st' S₂ :=
  fun i hi ↦ h i (fun h₁ ↦ hi (hsub i h₁))

theorem ModifiesOnly.agreeOn_of_disjoint {n : ℕ} {st st' : LinkState n} {S L : List (Fin n)}
    (hmod : ModifiesOnly st st' S) (hdisj : List.Disjoint S L) :
    AgreeOn st st' L :=
  fun i hi ↦ ⟨(hmod i (fun hS ↦ hdisj hS hi)).1.symm, (hmod i (fun hS ↦ hdisj hS hi)).2.symm⟩

theorem modifiesOnly_setNext {n : ℕ} (st : LinkState n) (u : Fin n) (v : Option (Fin n))
    {S : List (Fin n)} (hu : u ∈ S) : ModifiesOnly st (st.setNext u v) S :=
  fun _ hi ↦ ⟨setNext_next_of_ne st v (fun h ↦ hi (h ▸ hu)), rfl⟩

theorem modifiesOnly_setHop {n : ℕ} (st : LinkState n) (u v : Fin n)
    {S : List (Fin n)} (hu : u ∈ S) : ModifiesOnly st (st.setHop u v) S :=
  fun _ hi ↦ ⟨rfl, setHop_hop_of_ne st v (fun h ↦ hi (h ▸ hu))⟩

end LinkState

/-! ### Acyclic `next`-pointer chains -/

/-- `NextChainTo st hd tail L` holds when starting at `hd` and following `st.next`
visits the exact sequence of distinct nodes `L` and terminates at `tail`. -/
inductive NextChainTo {n : ℕ} (st : LinkState n) :
    Option (Fin n) → Option (Fin n) → List (Fin n) → Prop
  | nil (t : Option (Fin n)) : NextChainTo st t t []
  | cons (u : Fin n) (t : Option (Fin n)) (L : List (Fin n)) :
      u ∉ L → NextChainTo st (st.next u) t L → NextChainTo st (some u) t (u :: L)

/-- `NextChain st hd L` holds when `hd` heads an acyclic `none`-terminated linked list
whose node sequence is `L`. -/
abbrev NextChain {n : ℕ} (st : LinkState n) (hd : Option (Fin n)) (L : List (Fin n)) : Prop :=
  NextChainTo st hd none L

theorem NextChainTo.nodup {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)} {L : List (Fin n)}
    (h : NextChainTo st hd t L) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons u _ L hu _ ih => exact List.nodup_cons.mpr ⟨hu, ih⟩

theorem NextChainTo.head_eq {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)}
    {u : Fin n} {L : List (Fin n)} (h : NextChainTo st hd t (u :: L)) :
    hd = some u := by
  cases h; rfl

theorem NextChainTo.nil_iff {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)} :
    NextChainTo st hd t [] ↔ hd = t := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

theorem NextChainTo.cons_iff {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)}
    {u : Fin n} {L : List (Fin n)} :
    NextChainTo st hd t (u :: L) ↔ hd = some u ∧ u ∉ L ∧ NextChainTo st (st.next u) t L := by
  constructor
  · intro h; cases h with | cons _ _ _ hu hrest => exact ⟨rfl, hu, hrest⟩
  · rintro ⟨rfl, hu, hrest⟩; exact .cons u t L hu hrest

theorem NextChainTo.congr {n : ℕ} {st₁ st₂ : LinkState n} {hd t : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st₁ hd t L)
    (heq : ∀ i ∈ L, st₁.next i = st₂.next i) :
    NextChainTo st₂ hd t L := by
  induction h with
  | nil => exact .nil _
  | cons u t L hu hrest ih =>
    have hnext : st₁.next u = st₂.next u := heq u (List.mem_cons_self)
    refine .cons u t L hu ?_
    rw [← hnext]
    exact ih (fun i hi ↦ heq i (List.mem_cons_of_mem u hi))

theorem NextChainTo.of_agreeOn {n : ℕ} {st₁ st₂ : LinkState n} {hd t : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st₁ hd t L) (hag : st₁.AgreeOn st₂ L) :
    NextChainTo st₂ hd t L :=
  h.congr (fun i hi ↦ (hag i hi).1)

theorem NextChainTo.append {n : ℕ} {st : LinkState n} {hd mid t : Option (Fin n)}
    {L₁ L₂ : List (Fin n)} (h₁ : NextChainTo st hd mid L₁) (h₂ : NextChainTo st mid t L₂)
    (hdisj : List.Disjoint L₁ L₂) :
    NextChainTo st hd t (L₁ ++ L₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons u mid L₁ hu _ ih =>
    refine .cons u t (L₁ ++ L₂) ?_ ?_
    · simp only [List.mem_append, not_or]
      exact ⟨hu, fun hmem ↦ hdisj List.mem_cons_self hmem⟩
    · exact ih h₂ (fun x hx ↦ hdisj (List.mem_cons_of_mem u hx))

theorem NextChainTo.split_append {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)}
    {L₁ L₂ : List (Fin n)} (h : NextChainTo st hd t (L₁ ++ L₂)) :
    ∃ mid : Option (Fin n),
      NextChainTo st hd mid L₁ ∧ NextChainTo st mid t L₂ ∧ List.Disjoint L₁ L₂ := by
  induction L₁ generalizing hd with
  | nil =>
    exact ⟨hd, .nil _, h, by simp⟩
  | cons u rest ih =>
    rcases NextChainTo.cons_iff.mp h with ⟨rfl, hu, hrest⟩
    rcases ih hrest with ⟨mid, h₁, h₂, hdisj⟩
    refine ⟨mid, .cons u mid rest (fun hm ↦ hu (List.mem_append_left L₂ hm)) h₁, h₂, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact fun hmem ↦ hu (List.mem_append_right rest hmem)
    · exact hdisj hx'

theorem NextChainTo.next_getLast {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st hd t L) (hne : L ≠ []) :
    st.next (L.getLast hne) = t := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons u t rest _ hrest ih =>
    cases rest with
    | nil =>
      exact NextChainTo.nil_iff.mp hrest
    | cons v vs =>
      simpa using ih (List.cons_ne_nil v vs)

theorem NextChainTo.setNext_getLast {n : ℕ} {st : LinkState n} {hd t t' : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st hd t L) (hne : L ≠ []) :
    NextChainTo (st.setNext (L.getLast hne) t') hd t' L := by
  induction h with
  | nil => exact (hne rfl).elim
  | cons u t rest hu _ ih =>
    cases rest with
    | nil =>
      refine .cons u t' [] hu ?_
      simp only [List.getLast_singleton, LinkState.setNext_next_self]
      exact .nil t'
    | cons v vs =>
      have hne' : v :: vs ≠ [] := List.cons_ne_nil v vs
      have hlast_eq : (u :: v :: vs).getLast hne = (v :: vs).getLast hne' := rfl
      have hne_u : u ≠ (v :: vs).getLast hne' := by
        intro heq
        exact hu (heq ▸ List.getLast_mem hne')
      refine .cons u t' (v :: vs) hu ?_
      rw [hlast_eq, LinkState.setNext_next_of_ne st t' hne_u]
      exact ih hne'

/-- Building the initial linked-list chain from index `k` through `n - 1`. -/
private theorem init_nextChain_from {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    NextChain (LinkState.init n)
      (if h : k < n then some ⟨k, h⟩ else none)
      ((List.finRange n).drop k) := by
  induction hdiff : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    have hdrop : (List.finRange k).drop k = [] := by
      simp
    rw [hdrop]
    simp only [lt_irrefl, ↓reduceDIte]
    exact .nil none
  | succ d ih =>
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    have hdrop : (List.finRange n).drop k = ⟨k, hlt⟩ :: (List.finRange n).drop (k + 1) := by
      have hlen : k < (List.finRange n).length := by simp [hlt]
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp
    rw [hdrop]
    refine .cons ⟨k, hlt⟩ none _ ?_ ?_
    · intro hmem
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      have hnd' : ((List.finRange n).drop k).Nodup := hnd.drop
      rw [hdrop, List.nodup_cons] at hnd'
      exact hnd'.1 hmem
    · have hstep : (LinkState.init n).next ⟨k, hlt⟩ =
          if h : k + 1 < n then some ⟨k + 1, h⟩ else none := rfl
      rw [hstep]
      exact ih (k + 1) (by omega) (by omega)

/-- The initial pointer state `LinkState.init n` represents `List.finRange n` from `initHead n`. -/
theorem init_nextChain (n : ℕ) :
    NextChain (LinkState.init n) (LinkState.initHead n) (List.finRange n) := by
  simpa [LinkState.initHead] using init_nextChain_from (n := n) 0 (Nat.zero_le n)

/-! ### Distinct keys and stability -/

/-- The number of distinct keys occurring in `xs` under `key : α → κ`. -/
@[expose] def distinctKeyCount {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) : ℕ :=
  (xs.map key).toFinset.card

@[simp] theorem distinctKeyCount_nil {α κ : Type*} [DecidableEq κ] (key : α → κ) :
    distinctKeyCount key ([] : List α) = 0 := by
  simp [distinctKeyCount]

@[simp] theorem distinctKeyCount_singleton {α κ : Type*} [DecidableEq κ] (key : α → κ) (x : α) :
    distinctKeyCount key [x] = 1 := by
  simp [distinctKeyCount]

theorem distinctKeyCount_le_length {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    distinctKeyCount key xs ≤ xs.length := by
  simpa [distinctKeyCount] using List.toFinset_card_le (l := xs.map key)

theorem distinctKeyCount_eq_zero_iff {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    distinctKeyCount key xs = 0 ↔ xs = [] := by
  simp [distinctKeyCount, Finset.card_eq_zero]

theorem distinctKeyCount_pos_of_ne_nil {α κ : Type*} [DecidableEq κ] (key : α → κ)
    {xs : List α} (hne : xs ≠ []) : 0 < distinctKeyCount key xs :=
  Nat.pos_of_ne_zero (mt (distinctKeyCount_eq_zero_iff key xs).mp hne)

theorem distinctKeyCount_perm {α κ : Type*} [DecidableEq κ] (key : α → κ)
    {xs ys : List α} (h : xs.Perm ys) :
    distinctKeyCount key xs = distinctKeyCount key ys := by
  unfold distinctKeyCount
  congr 1
  ext a
  simp only [List.mem_toFinset]
  exact (h.map key).mem_iff

theorem distinctKeyCount_append_le {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (xs ys : List α) :
    distinctKeyCount key (xs ++ ys) ≤ distinctKeyCount key xs + distinctKeyCount key ys := by
  unfold distinctKeyCount
  rw [List.map_append, List.toFinset_append]
  exact Finset.card_union_le _ _

theorem distinctKeyCount_le_of_subset {α κ : Type*} [DecidableEq κ] (key : α → κ)
    {xs ys : List α} (hsub : ∀ x ∈ xs, x ∈ ys) :
    distinctKeyCount key xs ≤ distinctKeyCount key ys := by
  unfold distinctKeyCount
  apply Finset.card_le_card
  intro k hk
  simp only [List.mem_toFinset, List.mem_map] at hk ⊢
  rcases hk with ⟨x, hx, rfl⟩
  exact ⟨x, hsub x hx, rfl⟩

theorem distinctKeyCount_const {α κ : Type*} [DecidableEq κ] (key : α → κ)
    {xs : List α} (hne : xs ≠ []) {c : κ} (hc : ∀ x ∈ xs, key x = c) :
    distinctKeyCount key xs = 1 := by
  unfold distinctKeyCount
  have hset : (xs.map key).toFinset = {c} := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hc x hx
    · rintro rfl
      rcases List.exists_mem_of_ne_nil xs hne with ⟨x, hx⟩
      exact ⟨x, hx, hc x hx⟩
  rw [hset, Finset.card_singleton]

/-- `out` is a stable sort of `xs` with respect to `key : α → κ`: it is a permutation of `xs`,
sorted in non-decreasing order of `key`, and preserves the exact relative order of elements
within every equal-key class (`main.tex:226`). -/
def IsStableSorted {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs out : List α) : Prop :=
  out.Perm xs ∧
  out.Pairwise (fun x y ↦ key x ≤ key y) ∧
  ∀ k : κ, out.filter (fun x ↦ decide (key x = k)) = xs.filter (fun x ↦ decide (key x = k))

theorem isStableSorted_iff {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs out : List α) :
    IsStableSorted key xs out ↔
      out.Perm xs ∧
      out.Pairwise (fun x y ↦ key x ≤ key y) ∧
      ∀ k : κ, out.filter (fun x ↦ decide (key x = k)) = xs.filter (fun x ↦ decide (key x = k)) :=
  Iff.rfl

theorem IsStableSorted.mk {α κ : Type*} [LinearOrder κ] {key : α → κ} {xs out : List α}
    (hperm : out.Perm xs) (hsorted : out.Pairwise (fun x y ↦ key x ≤ key y))
    (hstab : ∀ k : κ,
      out.filter (fun x ↦ decide (key x = k)) = xs.filter (fun x ↦ decide (key x = k))) :
    IsStableSorted key xs out :=
  ⟨hperm, hsorted, hstab⟩

theorem IsStableSorted.perm {α κ : Type*} [LinearOrder κ] {key : α → κ} {xs out : List α}
    (h : IsStableSorted key xs out) : out.Perm xs := h.1

theorem IsStableSorted.sorted {α κ : Type*} [LinearOrder κ] {key : α → κ} {xs out : List α}
    (h : IsStableSorted key xs out) : out.Pairwise (fun x y ↦ key x ≤ key y) := h.2.1

theorem IsStableSorted.filter_eq {α κ : Type*} [LinearOrder κ] {key : α → κ} {xs out : List α}
    (h : IsStableSorted key xs out) (k : κ) :
    out.filter (fun x ↦ decide (key x = k)) = xs.filter (fun x ↦ decide (key x = k)) := h.2.2 k

theorem isStableSorted_nil {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    IsStableSorted key [] [] :=
  ⟨List.Perm.refl _, List.Pairwise.nil, fun _ ↦ rfl⟩

theorem isStableSorted_singleton {α κ : Type*} [LinearOrder κ] (key : α → κ) (x : α) :
    IsStableSorted key [x] [x] :=
  ⟨List.Perm.refl _, List.pairwise_singleton _ _, fun _ ↦ rfl⟩

/-! ### Hop-pointer segments and invariants -/

/-- A single equal-key segment of nodes inside a `LinkState n`:
- nonempty (`head :: tail`),
- every node in the segment has the same key as `head`,
- `st.hop head` points to the last node of the segment (`main.tex:77`). -/
@[ext]
structure HopSegment (n : ℕ) where
  /-- First node of the segment. -/
  head : Fin n
  /-- Remaining nodes of the segment in traversal order. -/
  tail : List (Fin n)
  deriving DecidableEq, Repr

namespace HopSegment

/-- All nodes of the segment in traversal order. -/
@[expose] def nodes {n : ℕ} (s : HopSegment n) : List (Fin n) := s.head :: s.tail

/-- Last node of the segment. -/
@[expose] def last {n : ℕ} (s : HopSegment n) : Fin n :=
  s.nodes.getLast (List.cons_ne_nil s.head s.tail)

/-- Number of nodes in the segment. -/
@[expose] def length {n : ℕ} (s : HopSegment n) : ℕ := s.nodes.length

/-- Construct a singleton segment from one node. -/
@[expose] def singleton {n : ℕ} (u : Fin n) : HopSegment n := ⟨u, []⟩

/-- Concatenate two segments with the same key (keeping `s₁` before `s₂` for stability). -/
@[expose] def append {n : ℕ} (s₁ s₂ : HopSegment n) : HopSegment n :=
  ⟨s₁.head, s₁.tail ++ s₂.nodes⟩

@[simp] theorem nodes_ne_nil {n : ℕ} (s : HopSegment n) : s.nodes ≠ [] :=
  List.cons_ne_nil s.head s.tail

@[simp] theorem head_mem_nodes {n : ℕ} (s : HopSegment n) : s.head ∈ s.nodes :=
  List.mem_cons_self

@[simp] theorem last_mem_nodes {n : ℕ} (s : HopSegment n) : s.last ∈ s.nodes :=
  List.getLast_mem s.nodes_ne_nil

@[simp] theorem singleton_nodes {n : ℕ} (u : Fin n) : (singleton u).nodes = [u] := rfl

@[simp] theorem singleton_last {n : ℕ} (u : Fin n) : (singleton u).last = u := rfl

@[simp] theorem append_nodes {n : ℕ} (s₁ s₂ : HopSegment n) :
    (s₁.append s₂).nodes = s₁.nodes ++ s₂.nodes := rfl

@[simp] theorem append_head {n : ℕ} (s₁ s₂ : HopSegment n) :
    (s₁.append s₂).head = s₁.head := rfl

@[simp] theorem append_last {n : ℕ} (s₁ s₂ : HopSegment n) :
    (s₁.append s₂).last = s₂.last := by
  simp [last, append_nodes]

/-- Key of a segment, read from its head node. -/
@[expose] def segKey {n : ℕ} {α κ : Type*} (val : Fin n → α) (key : α → κ)
    (s : HopSegment n) : κ :=
  key (val s.head)

@[simp] theorem segKey_const {n : ℕ} {α κ : Type*} (c : α) (key : α → κ) (s : HopSegment n) :
    s.segKey (fun _ ↦ c) key = key c := rfl

theorem head_eq_of_nodes_eq {n : ℕ} {s : HopSegment n} {u : Fin n} {t : List (Fin n)}
    (h : s.nodes = u :: t) : s.head = u :=
  (List.cons.inj h).1

theorem last_eq_of_nodes_eq {n : ℕ} {s : HopSegment n} {l : List (Fin n)}
    (h : s.nodes = l) (hne : l ≠ []) : s.last = l.getLast hne := by
  simp only [last, h]

/-- Segment validity in state `st`: all nodes share `segKey`, and `st.hop s.head = s.last`. -/
def Valid {n : ℕ} {α κ : Type*} (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (s : HopSegment n) : Prop :=
  (∀ u ∈ s.nodes, key (val u) = s.segKey val key) ∧ st.hop s.head = s.last

theorem valid_iff {n : ℕ} {α κ : Type*} (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (s : HopSegment n) :
    s.Valid st val key ↔
      (∀ u ∈ s.nodes, key (val u) = s.segKey val key) ∧ st.hop s.head = s.last :=
  Iff.rfl

theorem Valid.key_eq {n : ℕ} {α κ : Type*} {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {s : HopSegment n} (h : s.Valid st val key) {u : Fin n} (hu : u ∈ s.nodes) :
    key (val u) = s.segKey val key :=
  h.1 u hu

theorem Valid.hop_eq {n : ℕ} {α κ : Type*} {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {s : HopSegment n} (h : s.Valid st val key) : st.hop s.head = s.last :=
  h.2

theorem valid_singleton {n : ℕ} {α κ : Type*} (st : LinkState n) (val : Fin n → α)
    (key : α → κ) (u : Fin n) (hhop : st.hop u = u) :
    (singleton u).Valid st val key := by
  refine ⟨?_, hhop⟩
  intro v hv
  simp only [singleton_nodes, List.mem_singleton] at hv
  subst hv
  rfl

theorem Valid.of_agreeOn {n : ℕ} {α κ : Type*} {st₁ st₂ : LinkState n} {val : Fin n → α}
    {key : α → κ} {s : HopSegment n} (h : s.Valid st₁ val key)
    (hag : st₁.AgreeOn st₂ s.nodes) : s.Valid st₂ val key :=
  ⟨h.1, (hag s.head s.head_mem_nodes).2.symm.trans h.2⟩

end HopSegment

/-- Flatten a list of hop segments to the underlying list of node indices. -/
@[expose] def flattenSegs {n : ℕ} (segs : List (HopSegment n)) : List (Fin n) :=
  (segs.map HopSegment.nodes).flatten

@[simp] theorem flattenSegs_nil {n : ℕ} : flattenSegs ([] : List (HopSegment n)) = [] := rfl

@[simp] theorem flattenSegs_cons {n : ℕ} (s : HopSegment n) (segs : List (HopSegment n)) :
    flattenSegs (s :: segs) = s.nodes ++ flattenSegs segs := rfl

@[simp] theorem flattenSegs_append {n : ℕ} (segs₁ segs₂ : List (HopSegment n)) :
    flattenSegs (segs₁ ++ segs₂) = flattenSegs segs₁ ++ flattenSegs segs₂ := by
  simp [flattenSegs]

theorem flattenSegs_singleton {n : ℕ} (s : HopSegment n) :
    flattenSegs [s] = s.nodes := by
  simp [flattenSegs]

theorem mem_flattenSegs_iff {n : ℕ} {segs : List (HopSegment n)} {u : Fin n} :
    u ∈ flattenSegs segs ↔ ∃ s ∈ segs, u ∈ s.nodes := by
  simp only [flattenSegs, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hu⟩; exact ⟨s, hs, hu⟩
  · rintro ⟨s, hs, hu⟩; exact ⟨s.nodes, ⟨s, hs, rfl⟩, hu⟩

/-- Weak hop-pointer chain invariant: `hd` heads an acyclic `none`-terminated `next`-chain
`flattenSegs segs`, every segment is valid (`hop` points from segment head to tail, all nodes
in the segment share one key), and segment keys are non-decreasing. -/
def RepWeakHopChain {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (hd : Option (Fin n)) (segs : List (HopSegment n)) : Prop :=
  NextChain st hd (flattenSegs segs) ∧
  (∀ s ∈ segs, s.Valid st val key) ∧
  segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key ≤ s₂.segKey val key)

/-- Strict (maximal) hop-pointer chain invariant (Section 5, `main.tex:77`):
`RepWeakHopChain` together with strictly increasing segment keys, so every contiguous run of
equal keys forms a single maximal segment whose head's `hop` points to its tail. -/
def RepStrictHopChain {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (hd : Option (Fin n)) (segs : List (HopSegment n)) : Prop :=
  NextChain st hd (flattenSegs segs) ∧
  (∀ s ∈ segs, s.Valid st val key) ∧
  segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key)

theorem repWeakHopChain_iff {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (hd : Option (Fin n)) (segs : List (HopSegment n)) :
    RepWeakHopChain st val key hd segs ↔
      NextChain st hd (flattenSegs segs) ∧
      (∀ s ∈ segs, s.Valid st val key) ∧
      segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key ≤ s₂.segKey val key) :=
  Iff.rfl

theorem repStrictHopChain_iff {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ)
    (hd : Option (Fin n)) (segs : List (HopSegment n)) :
    RepStrictHopChain st val key hd segs ↔
      NextChain st hd (flattenSegs segs) ∧
      (∀ s ∈ segs, s.Valid st val key) ∧
      segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key) :=
  Iff.rfl

theorem RepWeakHopChain.nextChain {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) : NextChain st hd (flattenSegs segs) := h.1

theorem RepWeakHopChain.valid {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) {s : HopSegment n} (hs : s ∈ segs) :
    s.Valid st val key := h.2.1 s hs

theorem RepWeakHopChain.pairwise {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) :
    segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key ≤ s₂.segKey val key) := h.2.2

theorem RepStrictHopChain.nextChain {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) : NextChain st hd (flattenSegs segs) := h.1

theorem RepStrictHopChain.valid {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) {s : HopSegment n} (hs : s ∈ segs) :
    s.Valid st val key := h.2.1 s hs

theorem RepStrictHopChain.pairwise {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) :
    segs.Pairwise (fun s₁ s₂ ↦ s₁.segKey val key < s₂.segKey val key) := h.2.2

theorem RepStrictHopChain.toWeak {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) :
    RepWeakHopChain st val key hd segs :=
  ⟨h.1, h.2.1, h.2.2.imp (fun hlt ↦ le_of_lt hlt)⟩

theorem RepWeakHopChain.of_agreeOn {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st₁ st₂ : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st₁ val key hd segs)
    (hag : st₁.AgreeOn st₂ (flattenSegs segs)) :
    RepWeakHopChain st₂ val key hd segs := by
  refine ⟨h.1.of_agreeOn hag, ?_, h.2.2⟩
  intro s hs
  refine (h.2.1 s hs).of_agreeOn (hag.mono ?_)
  intro i hi
  simp only [flattenSegs, List.mem_flatten, List.mem_map]
  exact ⟨s.nodes, ⟨s, hs, rfl⟩, hi⟩

theorem RepStrictHopChain.of_agreeOn {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st₁ st₂ : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st₁ val key hd segs)
    (hag : st₁.AgreeOn st₂ (flattenSegs segs)) :
    RepStrictHopChain st₂ val key hd segs := by
  refine ⟨h.1.of_agreeOn hag, ?_, h.2.2⟩
  intro s hs
  refine (h.2.1 s hs).of_agreeOn (hag.mono ?_)
  intro i hi
  simp only [flattenSegs, List.mem_flatten, List.mem_map]
  exact ⟨s.nodes, ⟨s, hs, rfl⟩, hi⟩

theorem repStrictHopChain_nil {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ) :
    RepStrictHopChain st val key none [] :=
  ⟨.nil none, by simp, List.Pairwise.nil⟩

theorem repStrictHopChain_singleton {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (st : LinkState n) (val : Fin n → α) (key : α → κ) (u : Fin n)
    (hnext : st.next u = none) (hhop : st.hop u = u) :
    RepStrictHopChain st val key (some u) [HopSegment.singleton u] := by
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · simp only [flattenSegs_cons, flattenSegs_nil, List.append_nil, HopSegment.singleton_nodes]
    exact NextChainTo.cons u none [] (by simp) (by simpa [hnext] using NextChainTo.nil none)
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact HopSegment.valid_singleton st val key u hhop

theorem RepWeakHopChain.sorted_keys {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) :
    ((flattenSegs segs).map val).Pairwise (fun x y ↦ key x ≤ key y) := by
  rcases h with ⟨hchain, hvalid, hpw⟩
  clear hchain hd
  induction segs with
  | nil => simp
  | cons s rest ih =>
    rw [List.pairwise_cons] at hpw
    have hs : s.Valid st val key := hvalid s List.mem_cons_self
    have hrest : ∀ t ∈ rest, t.Valid st val key :=
      fun t ht ↦ hvalid t (List.mem_cons_of_mem s ht)
    rw [flattenSegs_cons, List.map_append, List.pairwise_append]
    refine ⟨?_, ih hrest hpw.2, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
        rw [hs.1 _ (List.getElem_mem hi), hs.1 _ (List.getElem_mem hj)]
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      rw [hs.1 u hu]
      simp only [flattenSegs, List.mem_flatten, List.mem_map] at hv
      rcases hv with ⟨l, ⟨t, ht, rfl⟩, hv'⟩
      rw [(hrest t ht).1 v hv']
      exact hpw.1 t ht

/-- Under the strict hop-pointer invariant, the number of hop segments equals the exact number of
distinct keys in the represented list (`main.tex:87-96`). -/
theorem RepStrictHopChain.segs_length_eq_distinctKeyCount {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) :
    segs.length = distinctKeyCount key ((flattenSegs segs).map val) := by
  rcases h with ⟨_, hvalid, hpw⟩
  have hnodup : (segs.map (HopSegment.segKey val key)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpw.imp (fun hlt ↦ ne_of_lt hlt)
  have hfinset :
      ((flattenSegs segs).map val |>.map key).toFinset =
      (segs.map (HopSegment.segKey val key)).toFinset := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, flattenSegs, List.mem_flatten]
    constructor
    · rintro ⟨x, ⟨u, ⟨l, ⟨s, hs, rfl⟩, hu⟩, rfl⟩, rfl⟩
      exact ⟨s, hs, ((hvalid s hs).1 u hu).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨val s.head, ⟨s.head, ⟨s.nodes, ⟨s, hs, rfl⟩, s.head_mem_nodes⟩, rfl⟩, rfl⟩
  unfold distinctKeyCount
  rw [hfinset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Head and tail decomposition of a non-empty weak hop chain: `st.next (st.hop s.head)` points
directly to the next segment in `O(1)` (`main.tex:87`). -/
theorem RepWeakHopChain.cons_next_hop {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {s : HopSegment n} {rest : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd (s :: rest)) :
    hd = some s.head ∧
    NextChainTo st (some s.head) (st.next s.last) s.nodes ∧
    RepWeakHopChain st val key (st.next (st.hop s.head)) rest ∧
    List.Disjoint s.nodes (flattenSegs rest) := by
  rcases h with ⟨hchain, hvalid, hpw⟩
  rw [flattenSegs_cons] at hchain
  rcases hchain.split_append with ⟨mid, h1, h2, hdisj⟩
  have hhd : hd = some s.head := h1.head_eq
  have hmid : st.next s.last = mid := h1.next_getLast s.nodes_ne_nil
  have hs : s.Valid st val key := hvalid s List.mem_cons_self
  rw [List.pairwise_cons] at hpw
  refine ⟨hhd, ?_, ?_, hdisj⟩
  · simpa [hhd, hmid] using h1
  · refine ⟨?_, fun t ht ↦ hvalid t (List.mem_cons_of_mem s ht), hpw.2⟩
    rw [hs.2, hmid]
    exact h2

/-- Head and tail decomposition of a non-empty strict hop chain. -/
theorem RepStrictHopChain.cons_next_hop {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {s : HopSegment n} {rest : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd (s :: rest)) :
    hd = some s.head ∧
    NextChainTo st (some s.head) (st.next s.last) s.nodes ∧
    RepStrictHopChain st val key (st.next (st.hop s.head)) rest ∧
    List.Disjoint s.nodes (flattenSegs rest) := by
  rcases h.toWeak.cons_next_hop with ⟨hhd, h1, hweak, hdisj⟩
  have hpw := (List.pairwise_cons.mp h.2.2).2
  exact ⟨hhd, h1, ⟨hweak.1, hweak.2.1, hpw⟩, hdisj⟩

/-! ### Counting distinct keys via hop traversal (`main.tex:228`) -/

/-- Traverse a hop-pointer linked list by repeatedly jumping `u ↦ st.next (st.hop u)`,
counting the number of segments in `O(k)` steps (Section 8, `main.tex:228`). -/
@[expose] def countDistinctByHopsAux {n : ℕ} (st : LinkState n) :
    ℕ → Option (Fin n) → TimeM StepCost ℕ
  | 0, _ => pure 0
  | _ + 1, none => pure 0
  | fuel + 1, some u => do
      StepCost.tickOp
      let rest ← countDistinctByHopsAux st fuel (st.next (st.hop u))
      return rest + 1

/-- Count the number of distinct keys in a hop-pointer linked list on `Fin n`. -/
@[expose] def countDistinctByHops {n : ℕ} (st : LinkState n) (hd : Option (Fin n)) :
    TimeM StepCost ℕ :=
  countDistinctByHopsAux st n hd

theorem countDistinctByHopsAux_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) {fuel : ℕ} (hfuel : segs.length ≤ fuel) :
    (countDistinctByHopsAux st fuel hd).ret = segs.length ∧
    (countDistinctByHopsAux st fuel hd).time.comparisons = 0 ∧
    (countDistinctByHopsAux st fuel hd).time.steps = segs.length := by
  induction segs generalizing hd fuel with
  | nil =>
    have hhd : hd = none := NextChainTo.nil_iff.mp h.1
    subst hhd
    cases fuel <;> simp [countDistinctByHopsAux]
  | cons s rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      rcases h.cons_next_hop with ⟨rfl, _, hrest, _⟩
      have hsub := ih hrest (by simpa using hfuel)
      simp [countDistinctByHopsAux, hsub.1, hsub.2.1, hsub.2.2, Nat.add_comm]

/-- Any acyclic chain on `Fin n` has length at most `n`. -/
theorem NextChainTo.length_le {n : ℕ} {st : LinkState n} {hd t : Option (Fin n)}
    {L : List (Fin n)} (h : NextChainTo st hd t L) : L.length ≤ n := by
  have hcard := List.toFinset_card_of_nodup h.nodup
  have hfin : L.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [← hcard]
  simpa [Fintype.card_fin] using hfin

/-- The number of segments never exceeds the number of nodes in the flattened list. -/
theorem length_le_flattenSegs_length {n : ℕ} (segs : List (HopSegment n)) :
    segs.length ≤ (flattenSegs segs).length := by
  induction segs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.length_cons, flattenSegs_cons, List.length_append, HopSegment.nodes]
    omega

/-- Any weak hop chain on `Fin n` has at most `n` segments. -/
theorem RepWeakHopChain.segs_length_le {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepWeakHopChain st val key hd segs) : segs.length ≤ n :=
  le_trans (length_le_flattenSegs_length segs) h.1.length_le

/-- Value lookup function backed by an input list `xs`. -/
@[expose] def valOfList {α : Type*} (xs : List α) : Fin xs.length → α :=
  fun i ↦ xs[i.val]

/-- Mapping `valOfList xs` over `List.finRange xs.length` recovers `xs`. -/
@[simp] theorem map_valOfList_finRange {α : Type*} (xs : List α) :
    (List.finRange xs.length).map (valOfList xs) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [valOfList]

@[simp] theorem valOfList_singleton {α : Type*} (x : α) (i : Fin 1) :
    valOfList [x] i = x := by
  simp [valOfList]

/-- On any list satisfying the strict hop-pointer invariant, `countDistinctByHops` computes the
exact number of distinct keys `k` using `0` key comparisons and exactly `k` hop steps
(`main.tex:228`). -/
theorem countDistinctByHops_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {st : LinkState n} {val : Fin n → α} {key : α → κ}
    {hd : Option (Fin n)} {segs : List (HopSegment n)}
    (h : RepStrictHopChain st val key hd segs) :
    (countDistinctByHops st hd).ret = distinctKeyCount key ((flattenSegs segs).map val) ∧
    (countDistinctByHops st hd).time.comparisons = 0 ∧
    (countDistinctByHops st hd).time.steps =
      distinctKeyCount key ((flattenSegs segs).map val) := by
  have haux := countDistinctByHopsAux_spec h.toWeak h.toWeak.segs_length_le
  rw [← h.segs_length_eq_distinctKeyCount]
  exact haux

/-! ### Binary stack-counter arithmetic (`main.tex:65`) -/

/-- Number of trailing `1`-bits in the binary representation of `c` (the number of merges
performed before pushing the `(c + 1)`-th sublist onto the stack in Algorithm 2,
`main.tex:65`, `main.tex:291-295`). -/
@[expose] def trailingOnes (c : ℕ) : ℕ :=
  if c % 2 = 1 then 1 + trailingOnes (c / 2) else 0
termination_by c
decreasing_by omega

theorem trailingOnes_even {c : ℕ} (h : c % 2 = 0) : trailingOnes c = 0 := by
  rw [trailingOnes]
  simp [h]

theorem trailingOnes_odd {c : ℕ} (h : c % 2 = 1) :
    trailingOnes c = 1 + trailingOnes (c / 2) := by
  rw [trailingOnes]
  simp [h]

/-- Example from Section 3 (`main.tex:65`): when `c = 7 = 0111₂`, `3` merges are performed
before inserting the 8th sublist. -/
theorem trailingOnes_seven : trailingOnes 7 = 3 := by
  rw [trailingOnes_odd (by decide : 7 % 2 = 1)]
  rw [trailingOnes_odd (by decide : (7 / 2) % 2 = 1)]
  rw [trailingOnes_odd (by decide : (7 / 2 / 2) % 2 = 1)]
  rw [trailingOnes_even (by decide : (7 / 2 / 2 / 2) % 2 = 0)]

/-- Decomposing `c.bitIndices` into its `trailingOnes c` leading consecutive bits
`0, 1, ..., t - 1` followed by the higher bits shifted above `t`. -/
theorem bitIndices_succ_decomp (c : ℕ) :
    ∃ hi : List ℕ,
      c.bitIndices = List.range (trailingOnes c) ++ hi ∧
      (c + 1).bitIndices = trailingOnes c :: hi := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases hodd : c % 2 = 1
    · have hq : c = 2 * (c / 2) + 1 := by omega
      have hlt : c / 2 < c := by omega
      rcases ih (c / 2) hlt with ⟨hi, h1, h2⟩
      refine ⟨hi.map (· + 1), ?_, ?_⟩
      · rw [trailingOnes_odd hodd]
        conv_lhs => rw [hq]
        rw [Nat.bitIndices_two_mul_add_one, h1, List.map_append, Nat.add_comm 1,
          List.range_succ_eq_map]
        simp
      · rw [trailingOnes_odd hodd]
        have hsucc : c + 1 = 2 * (c / 2 + 1) := by omega
        rw [hsucc, Nat.bitIndices_two_mul, h2]
        simp [Nat.add_comm]
    · have heven : c % 2 = 0 := by omega
      have hq : c = 2 * (c / 2) := by omega
      refine ⟨(c / 2).bitIndices.map (· + 1), ?_, ?_⟩
      · rw [trailingOnes_even heven]
        conv_lhs => rw [hq]
        simp [Nat.bitIndices_two_mul]
      · rw [trailingOnes_even heven]
        have hsucc : c + 1 = 2 * (c / 2) + 1 := by omega
        rw [hsucc, Nat.bitIndices_two_mul_add_one]

/-- Every set bit index of `c < 2 ^ α` is strictly less than `α`, so `c` has at most `α`
set bits (`main.tex:65`: stack depth `≤ α` for up to `2 ^ α - 1` sublists). -/
theorem bitIndices_length_le_of_lt_two_pow {c α : ℕ} (hc : c < 2 ^ α) :
    c.bitIndices.length ≤ α := by
  have hsub : c.bitIndices.toFinset ⊆ Finset.range α := by
    intro i hi
    rw [List.mem_toFinset, Nat.mem_bitIndices] at hi
    rw [Finset.mem_range]
    have hle : 2 ^ i ≤ c := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hi)
    have hlt : 2 ^ i < 2 ^ α := lt_of_le_of_lt hle hc
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, Finset.card_range] at hcard
  exact hcard

/-- Tightness of the stack-depth bound (`main.tex:65`): `2 ^ α - 1` has exactly `α` set bits. -/
theorem bitIndices_two_pow_sub_one (α : ℕ) : (2 ^ α - 1).bitIndices = List.range α := by
  induction α with
  | zero => simp
  | succ α ih =>
    have hpos : 1 ≤ 2 ^ α := Nat.one_le_two_pow
    have heq : 2 ^ (α + 1) - 1 = 2 * (2 ^ α - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [heq, Nat.bitIndices_two_mul_add_one, ih, List.range_succ_eq_map]

end Papers.arxiv_2012_08589
