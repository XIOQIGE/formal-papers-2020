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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2012_08589.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baseline Bottom-Up Linked-List Mergesort (Section 3 & Appendix A, Algorithms 1–2)

This module formalizes the baseline linked-list `merge` and binary-counter bottom-up `mergesort`
from Section 3 (`main.tex:60-66`) and Appendix A (, `main.tex:238-312`) of
Albert Tedja, *Sorting Lists with Equal Keys Using Mergesort in Linear Time* (`arXiv:2012.08589`).

## Main definitions

- `baselineMerge`: in-place singly linked list merge (`main.tex:242-273`) in `TimeM StepCost`.
- `bottomUpMergesortWith`: generic binary-counter stack-based bottom-up mergesort driver
  (`main.tex:281-310`), parameterized by the linked-list merge procedure so both the baseline
  and hop-pointer variants share the exact same driver (`main.tex:102`).
- `baselineMergesort`: baseline bottom-up mergesort (`bottomUpMergesortWith (baselineMerge ...)`).
- `baselineSortList`: top-level baseline sort operating on `LinkState xs.length`.
- `treePotential`: exact telescoping potential for binary-counter bottom-up merge trees.

## Main results

- `baselineMerge_spec`: exact refinement to stable `List.merge`, frame invariance outside
  `L₁ ++ L₂`, and `≤ |L₁| + |L₂| - 1` comparison bound.
- `baselineSortList_correct`: functional correctness, key-stability (`IsStableSorted`), and
  maximum stack depth `≤ α` whenever `xs.length < 2 ^ α` (`main.tex:65`).
- `baselineSortList_comparisons_le`: `baselineSortList` performs at most
  `xs.length * Nat.clog 2 xs.length` key comparisons.
- `baselineSortList_steps_le`: total elementary operations are at most
  `xs.length * Nat.clog 2 xs.length + 4 * xs.length`.
-/

public section

namespace Papers.arxiv_2012_08589

open Cslib.Algorithms.Lean

/-! ### Stability and permutation helpers for `List.merge` -/

/-- Stability of key-ordered `List.merge`: merging two key-sorted lists preserves the exact
relative order of elements with any given key `k`. -/
theorem filter_listMerge_eq_append {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs ys : List α}
    (hxs : xs.Pairwise (fun x y ↦ key x ≤ key y))
    (hys : ys.Pairwise (fun x y ↦ key x ≤ key y)) (k : κ) :
    (List.merge xs ys (fun x y ↦ decide (key x ≤ key y))).filter (fun x ↦ decide (key x = k)) =
    (xs ++ ys).filter (fun x ↦ decide (key x = k)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ihxs =>
    induction ys with
    | nil => simp
    | cons y ys ihys =>
      simp only [List.cons_merge_cons]
      by_cases hle : key x ≤ key y
      · simp only [decide_eq_true hle, ↓reduceIte, List.filter_cons, List.cons_append]
        have hxs' : xs.Pairwise (fun a b ↦ key a ≤ key b) := (List.pairwise_cons.mp hxs).2
        rw [ihxs hxs' hys]
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        have hlt : key y < key x := lt_of_not_ge hle
        have hys' : ys.Pairwise (fun a b ↦ key a ≤ key b) := (List.pairwise_cons.mp hys).2
        rw [ihys hys']
        by_cases hyk : key y = k
        · have hno : (x :: xs).filter (fun z ↦ decide (key z = k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            have hxz : key x ≤ key z := by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_rfl
              · exact (List.pairwise_cons.mp hxs).1 z hz'
            have hne : key z ≠ k := by
              rw [← hyk]
              exact ne_of_gt (lt_of_lt_of_le hlt hxz)
            simp [hne]
          simp only [decide_eq_true hyk, ↓reduceIte, List.filter_append, hno, List.nil_append,
            List.filter_cons]
        · simp only [decide_eq_false hyk, Bool.false_eq_true, ↓reduceIte, List.filter_append,
            List.filter_cons]

/-- `List.merge` on key-sorted lists preserves sortedness. -/
theorem pairwise_listMerge {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {xs ys : List α}
    (hxs : xs.Pairwise (fun x y ↦ key x ≤ key y))
    (hys : ys.Pairwise (fun x y ↦ key x ≤ key y)) :
    (List.merge xs ys (fun x y ↦ decide (key x ≤ key y))).Pairwise (fun x y ↦ key x ≤ key y) := by
  induction xs generalizing ys with
  | nil => simpa using hys
  | cons x xs ihxs =>
    induction ys with
    | nil => simpa using hxs
    | cons y ys ihys =>
      simp only [List.cons_merge_cons]
      have hxs_c := List.pairwise_cons.mp hxs
      have hys_c := List.pairwise_cons.mp hys
      by_cases hle : key x ≤ key y
      · simp only [decide_eq_true hle, ↓reduceIte, List.pairwise_cons]
        refine ⟨?_, ihxs hxs_c.2 hys⟩
        intro z hz
        have hperm := List.merge_perm_append (xs := xs) (ys := y :: ys)
          (le := fun a b ↦ decide (key a ≤ key b))
        rcases List.mem_append.mp (hperm.subset hz) with hzx | hzy
        · exact hxs_c.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hle
          · exact le_trans hle (hys_c.1 z hzy')
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hylx : key y ≤ key x := le_of_lt (lt_of_not_ge hle)
        refine ⟨?_, ihys hys_c.2⟩
        intro z hz
        have hperm := List.merge_perm_append (xs := x :: xs) (ys := ys)
          (le := fun a b ↦ decide (key a ≤ key b))
        rcases List.mem_append.mp (hperm.subset hz) with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hylx
          · exact le_trans hylx (hxs_c.1 z hzx')
        · exact hys_c.1 z hzy

/-- `List.merge` on node indices commutes with mapping `val`. -/
theorem map_listMerge_idx {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (L₁ L₂ : List (Fin n)) :
    (List.merge L₁ L₂ (fun u v ↦ decide (key (val u) ≤ key (val v)))).map val =
    List.merge (L₁.map val) (L₂.map val) (fun x y ↦ decide (key x ≤ key y)) := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons u us ih =>
    induction L₂ with
    | nil => simp
    | cons v vs ihv =>
      simp only [List.cons_merge_cons, List.map_cons]
      by_cases h : key (val u) ≤ key (val v)
      · simp [h, ih]
      · simp [h, ihv]

/-! ### Telescoping potential for binary-counter merge trees -/

/-- Exact total cost inside a perfect binary merge tree of height `h` when each merge of two
height-`j` trees has cost `f j`. -/
@[expose] def treePotential (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 2 * treePotential f h + f h

@[simp] theorem treePotential_zero (f : ℕ → ℕ) : treePotential f 0 = 0 := rfl

@[simp] theorem treePotential_succ (f : ℕ → ℕ) (h : ℕ) :
    treePotential f (h + 1) = 2 * treePotential f h + f h := rfl

/-- Fundamental telescoping identity for binary-counter carry propagation: replacing heights
`0, 1, ..., t - 1` by height `t` increases the total tree potential by exactly
`∑_{j=0}^{t-1} f j`. -/
theorem treePotential_telescope (f : ℕ → ℕ) (t : ℕ) :
    treePotential f t =
      ((List.range t).map (treePotential f)).sum + ((List.range t).map f).sum := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [treePotential_succ, List.range_succ, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.map_singleton, List.map_singleton,
      List.sum_singleton, List.sum_singleton]
    omega

/-- Specialization of `treePotential` to baseline merges (`f j = 2 ^ (j + 1)`):
`treePotential (fun j ↦ 2 ^ (j + 1)) h = h * 2 ^ h`. -/
theorem treePotential_two_pow_succ (h : ℕ) :
    treePotential (fun j ↦ 2 ^ (j + 1)) h = h * 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [treePotential_succ, ih, Nat.pow_succ]
    ring

/-- Specialization of `treePotential` to unit merge count (`f j = 1`):
a perfect binary tree of height `h` performs exactly `2 ^ h - 1` merges. -/
theorem treePotential_const_one (h : ℕ) :
    treePotential (fun _ ↦ 1) h + 1 = 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [treePotential_succ, Nat.pow_succ]
    omega

/-! ### Algorithm 1: Baseline Linked-List Merge (`main.tex:242-273`) -/

/-- Main `while` loop of Algorithm 1 (`main.tex:256-270`): extends the output list from tail
node `p` by repeatedly attaching the smaller head of `a` or `b`, then attaches the non-empty
remainder. -/
@[expose] def baselineMergeLoop {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ℕ → LinkState n → Fin n → Option (Fin n) → Option (Fin n) → TimeM StepCost (LinkState n)
  | 0, st, _, _, _ => pure st
  | fuel + 1, st, p, a, b =>
    match a, b with
    | none, b => do
        StepCost.tickOp
        pure (st.setNext p b)
    | some ua, none => do
        StepCost.tickOp
        pure (st.setNext p (some ua))
    | some ua, some ub => do
        StepCost.tickCmp
        if key (val ua) ≤ key (val ub) then
          let st' := st.setNext p (some ua)
          baselineMergeLoop val key fuel st' ua (st.next ua) (some ub)
        else
          let st' := st.setNext p (some ub)
          baselineMergeLoop val key fuel st' ub (some ua) (st.next ub)

/-- Algorithm 1 (, `main.tex:242-273`): in-place merge of two singly
linked lists `a` and `b` in `LinkState n`. -/
@[expose] def baselineMerge {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n)
    (a b : Option (Fin n)) : TimeM StepCost (Option (Fin n) × LinkState n) :=
  match a, b with
  | none, b => pure (b, st)
  | some ua, none => pure (some ua, st)
  | some ua, some ub => do
      StepCost.tickCmp
      if key (val ua) ≤ key (val ub) then
        let st' ← baselineMergeLoop val key n st ua (st.next ua) (some ub)
        pure (some ua, st')
      else
        let st' ← baselineMergeLoop val key n st ub (some ua) (st.next ub)
        pure (some ub, st')

private theorem baselineMergeLoop_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ∀ (fuel : ℕ) (st : LinkState n) (p : Fin n)
      (a b : Option (Fin n)) (L₁ L₂ : List (Fin n)),
      NextChain st a L₁ →
      NextChain st b L₂ →
      List.Disjoint L₁ L₂ →
      p ∉ L₁ →
      p ∉ L₂ →
      L₁.length + L₂.length < fuel →
      let res := baselineMergeLoop val key fuel st p a b
      let M := List.merge L₁ L₂ (fun u v ↦ decide (key (val u) ≤ key (val v)))
      NextChain res.ret (some p) (p :: M) ∧
      st.ModifiesOnly res.ret (p :: (L₁ ++ L₂)) ∧
      res.ret.hop = st.hop ∧
      res.time.comparisons ≤ L₁.length + L₂.length - 1 ∧
      res.time.steps = res.time.comparisons + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ f ih =>
    intro st p a b L₁ L₂ hA hB hdisj hp₁ hp₂ hfuel
    cases L₁ with
    | nil =>
      have ha : a = none := NextChainTo.nil_iff.mp hA
      subst ha
      simp only [baselineMergeLoop, List.nil_merge, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_pure, StepCost.time_tickOp, add_zero, StepCost.op_comparisons,
        StepCost.op_steps, List.length_nil, zero_add]
      have hB' : NextChain (st.setNext p b) b L₂ :=
        hB.congr fun i hi ↦
          (LinkState.setNext_next_of_ne st b (fun h : i = p ↦ hp₂ (h ▸ hi))).symm
      refine ⟨.cons p none L₂ hp₂ (by simp only [LinkState.setNext_next_self]; exact hB'),
        LinkState.modifiesOnly_setNext st p b List.mem_cons_self, rfl, Nat.zero_le _, trivial⟩
    | cons ua ta =>
      cases L₂ with
      | nil =>
        have hb : b = none := NextChainTo.nil_iff.mp hB
        subst hb
        rcases NextChainTo.cons_iff.mp hA with ⟨rfl, _, _⟩
        simp only [baselineMergeLoop, List.merge_right, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_pure, StepCost.time_tickOp, add_zero,
          StepCost.op_comparisons, StepCost.op_steps]
        have hA' : NextChain (st.setNext p (some ua)) (some ua) (ua :: ta) :=
          hA.congr (fun i hi ↦ (LinkState.setNext_next_of_ne st (some ua)
            (fun h : i = p ↦ hp₁ (h ▸ hi))).symm)
        refine ⟨.cons p none (ua :: ta) hp₁ (by simp only [LinkState.setNext_next_self]; exact hA'),
          LinkState.modifiesOnly_setNext st p (some ua) List.mem_cons_self, rfl,
          Nat.zero_le _, trivial⟩
      | cons ub tb =>
        rcases NextChainTo.cons_iff.mp hA with ⟨rfl, hua_ta, hta⟩
        rcases NextChainTo.cons_iff.mp hB with ⟨rfl, hub_tb, htb⟩
        have hp_ne_ua : p ≠ ua := fun h ↦ hp₁ (h ▸ List.mem_cons_self)
        have hp_ne_ub : p ≠ ub := fun h ↦ hp₂ (h ▸ List.mem_cons_self)
        have hp_ta : p ∉ ta := fun h ↦ hp₁ (List.mem_cons_of_mem ua h)
        have hp_tb : p ∉ tb := fun h ↦ hp₂ (List.mem_cons_of_mem ub h)
        have hua_B : ua ∉ ub :: tb := fun h ↦ hdisj List.mem_cons_self h
        have hub_A : ub ∉ ua :: ta := fun h ↦ hdisj h List.mem_cons_self
        by_cases hle : key (val ua) ≤ key (val ub)
        · let st₁ := st.setNext p (some ua)
          have hta₁ : NextChain st₁ (st.next ua) ta :=
            hta.congr (fun i hi ↦
              (LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp_ta (h ▸ hi))).symm)
          have hB₁ : NextChain st₁ (some ub) (ub :: tb) :=
            hB.congr (fun i hi ↦
              (LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp₂ (h ▸ hi))).symm)
          have hdisj' : List.Disjoint ta (ub :: tb) :=
            fun x hx ↦ hdisj (List.mem_cons_of_mem ua hx)
          have hfuel' : ta.length + (ub :: tb).length < f := by
            simp only [List.length_cons] at hfuel ⊢; omega
          have hsub := ih st₁ ua (st.next ua) (some ub) ta (ub :: tb) hta₁ hB₁ hdisj'
            hua_ta hua_B hfuel'
          rcases hsub with ⟨hch, hmod, hhop, hcmp, hst⟩
          have hp_not_sub : p ∉ ua :: (ta ++ ub :: tb) := by
            simp only [List.mem_cons, List.mem_append, not_or]
            exact ⟨hp_ne_ua, hp_ta, hp_ne_ub, hp_tb⟩
          have hp_next : (baselineMergeLoop val key f st₁ ua (st.next ua) (some ub)).ret.next p =
              some ua := by
            rw [hmod.next_eq hp_not_sub]
            simp [st₁]
          have hp_not_M : p ∉ ua :: List.merge ta (ub :: tb)
              (fun u v ↦ decide (key (val u) ≤ key (val v))) := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hp_ne_ua rfl
            · have hperm := List.merge_perm_append (xs := ta) (ys := ub :: tb)
                (le := fun u v ↦ decide (key (val u) ≤ key (val v)))
              rcases List.mem_append.mp (hperm.subset hmem') with h | h
              · exact hp_ta h
              · exact hp₂ h
          have hmod_all : st.ModifiesOnly
              (baselineMergeLoop val key f st₁ ua (st.next ua) (some ub)).ret
              (p :: ((ua :: ta) ++ (ub :: tb))) := by
            have h1 : st.ModifiesOnly st₁ (p :: ((ua :: ta) ++ (ub :: tb))) :=
              LinkState.modifiesOnly_setNext st p (some ua) List.mem_cons_self
            have h2 : st₁.ModifiesOnly
                (baselineMergeLoop val key f st₁ ua (st.next ua) (some ub)).ret
                (p :: ((ua :: ta) ++ (ub :: tb))) :=
              hmod.mono (fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
            exact h1.trans h2
          dsimp only
          simp only [baselineMergeLoop, hle, ↓reduceIte, List.cons_merge_cons,
            TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickCmp, StepCost.add_comparisons,
            StepCost.add_steps, StepCost.cmp_comparisons, StepCost.cmp_steps]
          refine ⟨.cons p none _ hp_not_M (by rw [hp_next]; exact hch),
            hmod_all, hhop, ?_, ?_⟩
          · dsimp only [st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
          · dsimp only [st₁] at hst ⊢; omega
        · let st₁ := st.setNext p (some ub)
          have hA₁ : NextChain st₁ (some ua) (ua :: ta) :=
            hA.congr (fun i hi ↦
              (LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp₁ (h ▸ hi))).symm)
          have htb₁ : NextChain st₁ (st.next ub) tb :=
            htb.congr (fun i hi ↦
              (LinkState.setNext_next_of_ne st _ (fun h : i = p ↦ hp_tb (h ▸ hi))).symm)
          have hdisj' : List.Disjoint (ua :: ta) tb :=
            fun x hx hy ↦ hdisj hx (List.mem_cons_of_mem ub hy)
          have hfuel' : (ua :: ta).length + tb.length < f := by
            simp only [List.length_cons] at hfuel ⊢; omega
          have hsub := ih st₁ ub (some ua) (st.next ub) (ua :: ta) tb hA₁ htb₁ hdisj'
            hub_A hub_tb hfuel'
          rcases hsub with ⟨hch, hmod, hhop, hcmp, hst⟩
          have hp_not_sub : p ∉ ub :: ((ua :: ta) ++ tb) := by
            simp only [List.mem_cons, List.mem_append, not_or]
            exact ⟨hp_ne_ub, ⟨hp_ne_ua, hp_ta⟩, hp_tb⟩
          have hp_next : (baselineMergeLoop val key f st₁ ub (some ua) (st.next ub)).ret.next p =
              some ub := by
            rw [hmod.next_eq hp_not_sub]
            simp [st₁]
          have hp_not_M : p ∉ ub :: List.merge (ua :: ta) tb
              (fun u v ↦ decide (key (val u) ≤ key (val v))) := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hp_ne_ub rfl
            · have hperm := List.merge_perm_append (xs := ua :: ta) (ys := tb)
                (le := fun u v ↦ decide (key (val u) ≤ key (val v)))
              rcases List.mem_append.mp (hperm.subset hmem') with h | h
              · exact hp₁ h
              · exact hp_tb h
          have hmod_all : st.ModifiesOnly
              (baselineMergeLoop val key f st₁ ub (some ua) (st.next ub)).ret
              (p :: ((ua :: ta) ++ (ub :: tb))) := by
            have h1 : st.ModifiesOnly st₁ (p :: ((ua :: ta) ++ (ub :: tb))) :=
              LinkState.modifiesOnly_setNext st p (some ub) List.mem_cons_self
            have h2 : st₁.ModifiesOnly
                (baselineMergeLoop val key f st₁ ub (some ua) (st.next ub)).ret
                (p :: ((ua :: ta) ++ (ub :: tb))) :=
              hmod.mono (fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
            exact h1.trans h2
          dsimp only
          simp only [baselineMergeLoop, hle, ↓reduceIte, List.cons_merge_cons,
            TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickCmp, StepCost.add_comparisons,
            StepCost.add_steps, StepCost.cmp_comparisons, StepCost.cmp_steps]
          refine ⟨.cons p none _ hp_not_M (by rw [hp_next]; exact hch),
            hmod_all, hhop, ?_, ?_⟩
          · dsimp only [st₁] at hcmp ⊢; simp only [List.length_cons] at hcmp ⊢; omega
          · dsimp only [st₁] at hst ⊢; omega

/-- Complete specification of Algorithm 1 (`baselineMerge`, `main.tex:242-273`):
on disjoint acyclic chains `L₁`, `L₂`, it builds `List.merge L₁ L₂` in-place, modifies only
nodes in `L₁ ++ L₂`, preserves all `hop` pointers, and performs at most `|L₁| + |L₂| - 1`
comparisons and `≤ comparisons + 1` steps. -/
theorem baselineMerge_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) {st : LinkState n}
    {a b : Option (Fin n)} {L₁ L₂ : List (Fin n)}
    (hA : NextChain st a L₁) (hB : NextChain st b L₂) (hdisj : List.Disjoint L₁ L₂) :
    let res := baselineMerge val key st a b
    let M := List.merge L₁ L₂ (fun u v ↦ decide (key (val u) ≤ key (val v)))
    NextChain res.ret.2 res.ret.1 M ∧
    st.ModifiesOnly res.ret.2 (L₁ ++ L₂) ∧
    res.ret.2.hop = st.hop ∧
    res.time.comparisons ≤ L₁.length + L₂.length - 1 ∧
    res.time.steps ≤ res.time.comparisons + 1 := by
  cases L₁ with
  | nil =>
    have ha : a = none := NextChainTo.nil_iff.mp hA
    subst ha
    dsimp only
    simp only [baselineMerge, List.nil_merge, TimeM.ret_pure, TimeM.time_pure,
      StepCost.zero_comparisons, StepCost.zero_steps]
    exact ⟨hB, LinkState.ModifiesOnly.refl st _, trivial, Nat.zero_le _, by omega⟩
  | cons ua ta =>
    cases L₂ with
    | nil =>
      have hb : b = none := NextChainTo.nil_iff.mp hB
      subst hb
      rcases NextChainTo.cons_iff.mp hA with ⟨rfl, _, _⟩
      dsimp only
      simp only [baselineMerge, List.merge_right, TimeM.ret_pure, TimeM.time_pure,
        StepCost.zero_comparisons, StepCost.zero_steps]
      exact ⟨hA, LinkState.ModifiesOnly.refl st _, trivial, Nat.zero_le _, by omega⟩
    | cons ub tb =>
      rcases NextChainTo.cons_iff.mp hA with ⟨rfl, hua_ta, hta⟩
      rcases NextChainTo.cons_iff.mp hB with ⟨rfl, hub_tb, htb⟩
      have hnd_app : ((ua :: ta) ++ (ub :: tb)).Nodup :=
        List.nodup_append.mpr ⟨hA.nodup, hB.nodup, List.disjoint_iff_ne.mp hdisj⟩
      have hlen_le : (ua :: ta).length + (ub :: tb).length ≤ n := by
        have hch_len : ((ua :: ta) ++ (ub :: tb)).length ≤ n := by
          have hcard := List.toFinset_card_of_nodup hnd_app
          have hfin : ((ua :: ta) ++ (ub :: tb)).toFinset.card ≤ Fintype.card (Fin n) :=
            Finset.card_le_univ _
          rw [← hcard]
          simpa [Fintype.card_fin] using hfin
        rw [List.length_append] at hch_len
        exact hch_len
      by_cases hle : key (val ua) ≤ key (val ub)
      · have hsub := baselineMergeLoop_spec val key n st ua (st.next ua) (some ub) ta (ub :: tb)
          hta hB (fun x hx ↦ hdisj (List.mem_cons_of_mem ua hx)) hua_ta
          (fun h ↦ hdisj List.mem_cons_self h) (by simp only [List.length_cons] at hlen_le ⊢; omega)
        rcases hsub with ⟨hch, hmod, hhop, hcmp, hst⟩
        dsimp only
        simp only [baselineMerge, hle, ↓reduceIte, List.cons_merge_cons,
          TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero,
          StepCost.time_tickCmp, StepCost.add_comparisons, StepCost.add_steps,
          StepCost.cmp_comparisons, StepCost.cmp_steps]
        refine ⟨hch,
          hmod.mono (fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto),
          hhop, ?_, ?_⟩
        · simp only [List.length_cons] at hcmp ⊢; omega
        · omega
      · have hsub := baselineMergeLoop_spec val key n st ub (some ua) (st.next ub) (ua :: ta) tb
          hA htb (fun x hx hy ↦ hdisj hx (List.mem_cons_of_mem ub hy))
          (fun h ↦ hdisj h List.mem_cons_self) hub_tb
          (by simp only [List.length_cons] at hlen_le ⊢; omega)
        rcases hsub with ⟨hch, hmod, hhop, hcmp, hst⟩
        dsimp only
        simp only [baselineMerge, hle, ↓reduceIte, List.cons_merge_cons,
          TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          add_zero, StepCost.time_tickCmp, StepCost.add_comparisons, StepCost.add_steps,
          StepCost.cmp_comparisons, StepCost.cmp_steps]
        refine ⟨hch,
          hmod.mono (fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto),
          hhop, ?_, ?_⟩
        · simp only [List.length_cons] at hcmp ⊢; omega
        · omega

/-! ### Algorithm 2: Generic Bottom-Up Binary-Counter Mergesort Driver (`main.tex:281-310`) -/

/-- Inner carry-propagation `while b % 2 = 1` loop of Algorithm 2 (`main.tex:291-295`):
pops `trailingOnes b` sublists from `stack` and merges each with `cur`. -/
@[expose] def mergeCarry {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) (b : ℕ) :
    List (Option (Fin n)) → Option (Fin n) →
    TimeM StepCost (List (Option (Fin n)) × Option (Fin n) × LinkState n)
  | [], cur => pure ([], cur, st)
  | a :: rest, cur =>
    if b % 2 = 1 then do
      StepCost.tickOp
      let (merged, st') ← mergeFn st a cur
      mergeCarry mergeFn st' (b / 2) rest merged
    else
      pure (a :: rest, cur, st)

/-- Equation lemma for `mergeCarry` when the carry counter `b` is even (`0` merges). -/
theorem mergeCarry_even {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) {b : ℕ} (hb : b % 2 = 0)
    (stack : List (Option (Fin n))) (cur : Option (Fin n)) :
    mergeCarry mergeFn st b stack cur = pure (stack, cur, st) := by
  have hne : ¬ b % 2 = 1 := by omega
  cases stack <;> simp [mergeCarry, hne]

/-- Equation lemma for `mergeCarry` when `b` is odd and the stack is non-empty. -/
theorem mergeCarry_odd {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) {b : ℕ} (hb : b % 2 = 1)
    (a : Option (Fin n)) (rest : List (Option (Fin n))) (cur : Option (Fin n)) :
    mergeCarry mergeFn st b (a :: rest) cur = (do
      StepCost.tickOp
      let (merged, st') ← mergeFn st a cur
      mergeCarry mergeFn st' (b / 2) rest merged) := by
  simp [mergeCarry, hb]

/-- Outer `while node ≠ \oslash` loop of Algorithm 2 (`main.tex:287-300`):
detaches each node as a length-1 list, performs `trailingOnes c` carry merges, pushes onto
`stack`, and increments counter `c`. Also tracks the peak stack depth reached. -/
@[expose] def insertLoop {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n)) :
    ℕ → LinkState n → Option (Fin n) → List (Option (Fin n)) → ℕ → ℕ →
    TimeM StepCost (List (Option (Fin n)) × LinkState n × ℕ)
  | 0, st, _, stack, _, maxD => pure (stack, st, maxD)
  | _ + 1, st, none, stack, _, maxD => pure (stack, st, maxD)
  | fuel + 1, st, some u, stack, c, maxD => do
      StepCost.tickOp
      let nxt := st.next u
      let st₁ := st.setNext u none
      let (stack', merged, st₂) ← mergeCarry mergeFn st₁ c stack (some u)
      let stack'' := merged :: stack'
      insertLoop mergeFn fuel st₂ nxt stack'' (c + 1) (max maxD stack''.length)

@[simp] theorem insertLoop_zero {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) (hd : Option (Fin n)) (stack : List (Option (Fin n))) (c maxD : ℕ) :
    insertLoop mergeFn 0 st hd stack c maxD = pure (stack, st, maxD) := rfl

@[simp] theorem insertLoop_succ_none {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (fuel : ℕ) (st : LinkState n) (stack : List (Option (Fin n))) (c maxD : ℕ) :
    insertLoop mergeFn (fuel + 1) st none stack c maxD = pure (stack, st, maxD) := rfl

theorem insertLoop_succ_some {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (fuel : ℕ) (st : LinkState n) (u : Fin n) (stack : List (Option (Fin n))) (c maxD : ℕ) :
    insertLoop mergeFn (fuel + 1) st (some u) stack c maxD = (do
      StepCost.tickOp
      let nxt := st.next u
      let st₁ := st.setNext u none
      let (stack', merged, st₂) ← mergeCarry mergeFn st₁ c stack (some u)
      let stack'' := merged :: stack'
      insertLoop mergeFn fuel st₂ nxt stack'' (c + 1) (max maxD stack''.length)) := rfl

/-- Final stack-draining `while S not empty` loop of Algorithm 2 (`main.tex:304-307`). -/
@[expose] def drainStack {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) :
    List (Option (Fin n)) → Option (Fin n) → TimeM StepCost (Option (Fin n) × LinkState n)
  | [], cur => pure (cur, st)
  | a :: rest, cur => do
      StepCost.tickOp
      let (merged, st') ← mergeFn st a cur
      drainStack mergeFn st' rest merged

@[simp] theorem drainStack_nil {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) (cur : Option (Fin n)) :
    drainStack mergeFn st [] cur = pure (cur, st) := rfl

theorem drainStack_cons {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) (a : Option (Fin n)) (rest : List (Option (Fin n)))
    (cur : Option (Fin n)) :
    drainStack mergeFn st (a :: rest) cur = (do
      StepCost.tickOp
      let (merged, st') ← mergeFn st a cur
      drainStack mergeFn st' rest merged) := rfl

/-- Generic Algorithm 2 (`main.tex:281-310`) parameterized by the linked-list `mergeFn`,
returning `(head, finalState, peakStackDepth)` in `TimeM StepCost`. -/
@[expose] def bottomUpMergesortWith {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) (hd : Option (Fin n)) :
    TimeM StepCost (Option (Fin n) × LinkState n × ℕ) :=
  match hd with
  | none => pure (none, st, 0)
  | some u =>
    match st.next u with
    | none => pure (some u, st, 0)
    | some _ => do
        let (stack, st₁, maxD) ← insertLoop mergeFn n st (some u) [] 0 0
        match stack with
        | [] => pure (none, st₁, maxD)
        | top :: rest => do
            StepCost.tickOp
            let (finalHd, st₂) ← drainStack mergeFn st₁ rest top
            pure (finalHd, st₂, maxD)

@[simp] theorem bottomUpMergesortWith_none {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) :
    bottomUpMergesortWith mergeFn st none = pure (none, st, 0) := rfl

theorem bottomUpMergesortWith_some_none {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) {u : Fin n} (hnext : st.next u = none) :
    bottomUpMergesortWith mergeFn st (some u) = pure (some u, st, 0) := by
  simp [bottomUpMergesortWith, hnext]

theorem bottomUpMergesortWith_some_some {n : ℕ}
    (mergeFn : LinkState n → Option (Fin n) → Option (Fin n) →
      TimeM StepCost (Option (Fin n) × LinkState n))
    (st : LinkState n) {u v : Fin n} (hnext : st.next u = some v) :
    bottomUpMergesortWith mergeFn st (some u) = (do
      let (stack, st₁, maxD) ← insertLoop mergeFn n st (some u) [] 0 0
      match stack with
      | [] => pure (none, st₁, maxD)
      | top :: rest => do
          StepCost.tickOp
          let (finalHd, st₂) ← drainStack mergeFn st₁ rest top
          pure (finalHd, st₂, maxD)) := by
  simp [bottomUpMergesortWith, hnext]

/-- Baseline Bottom-Up Mergesort (Algorithms 1 & 2, `main.tex:238-312`). -/
@[expose] def baselineMergesort {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n) (hd : Option (Fin n)) :
    TimeM StepCost (Option (Fin n) × LinkState n × ℕ) :=
  bottomUpMergesortWith (baselineMerge val key) st hd

/-- Run baseline bottom-up mergesort on a concrete list `xs : List α`, initializing `LinkState`
from `xs`. -/
@[expose] def baselineSortList {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    TimeM StepCost (Option (Fin xs.length) × LinkState xs.length × ℕ) :=
  baselineMergesort (valOfList xs) key (LinkState.init xs.length) (LinkState.initHead xs.length)

/-! ### Stack-invariant and complexity proof for Baseline Bottom-Up Mergesort -/

private theorem pairwise_disjoint_flatten_cons {α : Type*} {L : List α} {Ls : List (List α)}
    (h : (L :: Ls).flatten.Nodup) :
    L.Nodup ∧ Ls.flatten.Nodup ∧ List.Disjoint L Ls.flatten := by
  rw [List.flatten_cons, List.nodup_append] at h
  exact ⟨h.1, h.2.1, List.disjoint_iff_ne.mpr h.2.2⟩

/-- Predicate relating a stack of head pointers to the sorted chains they represent in `st`. -/
private abbrev BaseStackChains {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) (st : LinkState n)
    (stack : List (Option (Fin n))) (entries : List (List (Fin n))) : Prop :=
  List.Forall₂
    (fun hd L ↦ NextChain st hd L ∧ (L.map val).Pairwise (fun x y ↦ key x ≤ key y))
    stack entries

private theorem baseStackChains_of_agreeOn {n : ℕ} {α κ : Type*} [LinearOrder κ]
    {val : Fin n → α} {key : α → κ} {st₁ st₂ : LinkState n}
    {stack : List (Option (Fin n))} {entries : List (List (Fin n))}
    (h : BaseStackChains val key st₁ stack entries)
    (hag : st₁.AgreeOn st₂ entries.flatten) :
    BaseStackChains val key st₂ stack entries := by
  induction h with
  | nil => exact .nil
  | cons hab hrest ih =>
    refine .cons ⟨hab.1.of_agreeOn (hag.mono fun x hx ↦ ?_), hab.2⟩
      (ih (hag.mono fun x hx ↦ ?_))
    · rw [List.flatten_cons]; exact List.mem_append_left _ hx
    · rw [List.flatten_cons]; exact List.mem_append_right _ hx

private theorem mergeCarry_baseline_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ∀ (t : ℕ) (b : ℕ) (st : LinkState n)
      (stack : List (Option (Fin n))) (cur : Option (Fin n))
      (hi : List ℕ) (entries : List (List (Fin n))) (curL : List (Fin n)) (lvl : ℕ),
      trailingOnes b = t →
      entries.map List.length = (List.range t).map (fun j ↦ 2 ^ (lvl + j)) ++ hi.map (2 ^ ·) →
      BaseStackChains val key st stack entries →
      NextChain st cur curL →
      (curL.map val).Pairwise (fun x y ↦ key x ≤ key y) →
      curL.length = 2 ^ lvl →
      (curL :: entries).flatten.Nodup →
      let res := mergeCarry (baselineMerge val key) st b stack cur
      ∃ (restE : List (List (Fin n))) (mergedL : List (Fin n)),
        restE.map List.length = hi.map (2 ^ ·) ∧
        BaseStackChains val key res.ret.2.2 res.ret.1 restE ∧
        NextChain res.ret.2.2 res.ret.2.1 mergedL ∧
        (mergedL.map val).Pairwise (fun x y ↦ key x ≤ key y) ∧
        mergedL.length = 2 ^ (lvl + t) ∧
        (mergedL :: restE).flatten.Nodup ∧
        mergedL.Perm ((entries.take t).reverse.flatten ++ curL) ∧
        (∀ k : κ,
          (mergedL.map val).filter (fun x ↦ decide (key x = k)) =
          (((entries.take t).reverse.flatten ++ curL).map val).filter
            (fun x ↦ decide (key x = k))) ∧
        restE = entries.drop t ∧
        st.ModifiesOnly res.ret.2.2 ((entries.take t).flatten ++ curL) ∧
        res.time.comparisons ≤ ((List.range t).map (fun j ↦ 2 ^ (lvl + j + 1))).sum ∧
        res.time.steps ≤ res.time.comparisons + 2 * t := by
  intro t
  induction t with
  | zero =>
    intro b st stack cur hi entries curL lvl ht hbits hchains hcur hcur_pw hcur_len hnd
    have heven : b % 2 = 0 := by
      by_contra hne
      have hodd : b % 2 = 1 := by omega
      rw [trailingOnes_odd hodd] at ht
      omega
    rw [mergeCarry_even _ st heven stack cur]
    simp only [TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons,
      StepCost.zero_steps]
    refine ⟨entries, curL, by simpa using hbits, hchains, hcur, hcur_pw,
      by simpa using hcur_len, hnd, by simp, by simp, by simp,
      LinkState.ModifiesOnly.refl st _, Nat.zero_le _, Nat.zero_le _⟩
  | succ t ih =>
    intro b st stack cur hi entries curL lvl ht hbits hchains hcur hcur_pw hcur_len hnd
    have hodd : b % 2 = 1 := by
      by_contra hne
      have hev : b % 2 = 0 := by omega
      rw [trailingOnes_even hev] at ht
      omega
    have ht_div : trailingOnes (b / 2) = t := by
      rw [trailingOnes_odd hodd] at ht
      omega
    cases hchains with
    | nil =>
      simp [List.range_succ_eq_map] at hbits
    | @cons aHd aL restStack restEntries ha hrest_chains =>
      have hbits_cons : aL.length = 2 ^ lvl ∧
          restEntries.map List.length =
            (List.range t).map (fun j ↦ 2 ^ (lvl + 1 + j)) ++ hi.map (2 ^ ·) := by
        rw [List.range_succ_eq_map] at hbits
        simp only [List.map_cons, List.cons_append, List.map_map, Function.comp_def,
          Nat.add_zero] at hbits
        rcases List.cons.inj hbits with ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro j _
        congr 1
        omega
      have hnd' := pairwise_disjoint_flatten_cons hnd
      have hnd'' := pairwise_disjoint_flatten_cons hnd'.2.1
      have hdisj_ac : List.Disjoint aL curL := by
        intro x hxa hxc
        exact hnd'.2.2 hxc (List.mem_flatten.mpr ⟨aL, List.mem_cons_self, hxa⟩)
      have hmerge := baselineMerge_spec val key ha.1 hcur hdisj_ac
      rcases hmerge with ⟨hm_ch, hm_mod, _, hm_cmp, hm_st⟩
      let resM := baselineMerge val key st aHd cur
      let M := List.merge aL curL (fun u v ↦ decide (key (val u) ≤ key (val v)))
      have hM_perm : M.Perm (aL ++ curL) := List.merge_perm_append _
      have hM_len : M.length = 2 ^ (lvl + 1) := by
        rw [hM_perm.length_eq, List.length_append, hbits_cons.1, hcur_len, Nat.pow_succ]
        omega
      have hM_pw : (M.map val).Pairwise (fun x y ↦ key x ≤ key y) := by
        rw [map_listMerge_idx]
        exact pairwise_listMerge key ha.2 hcur_pw
      have hdisj_M_rest : List.Disjoint M restEntries.flatten := by
        intro x hx hxr
        rcases List.mem_append.mp (hM_perm.subset hx) with hxa | hxc
        · exact hnd''.2.2 hxa hxr
        · exact hnd'.2.2 hxc (List.mem_flatten.mpr
            (by rcases List.mem_flatten.mp hxr with ⟨l, hl, hxl⟩
                exact ⟨l, List.mem_cons_of_mem aL hl, hxl⟩))
      have hnd_M_rest : (M :: restEntries).flatten.Nodup := by
        rw [List.flatten_cons, List.nodup_append]
        exact ⟨hm_ch.nodup, hnd''.2.1, List.disjoint_iff_ne.mp hdisj_M_rest⟩
      have hag_rest : st.AgreeOn resM.ret.2 restEntries.flatten := by
        apply hm_mod.agreeOn_of_disjoint
        intro x hx hxr
        rcases List.mem_append.mp hx with hxa | hxc
        · exact hnd''.2.2 hxa hxr
        · exact hnd'.2.2 hxc (List.mem_flatten.mpr
            (by rcases List.mem_flatten.mp hxr with ⟨l, hl, hxl⟩
                exact ⟨l, List.mem_cons_of_mem aL hl, hxl⟩))
      have hrest_chains' : BaseStackChains val key resM.ret.2 restStack restEntries :=
        baseStackChains_of_agreeOn hrest_chains hag_rest
      have hsub := ih (b / 2) resM.ret.2 restStack resM.ret.1 hi restEntries M (lvl + 1)
        ht_div hbits_cons.2 hrest_chains' hm_ch hM_pw hM_len hnd_M_rest
      rcases hsub with ⟨restE, mergedL, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rw [mergeCarry]
      simp only [hodd, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
        StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
      refine ⟨restE, mergedL, h2, h3, h4, h5, ?_, h7, ?_, ?_, by simpa using h10, ?_, ?_, ?_⟩
      · rw [h6]; congr 1; omega
      · have htake : ((aL :: restEntries).take (t + 1)).reverse.flatten ++ curL =
            (restEntries.take t).reverse.flatten ++ (aL ++ curL) := by
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        rw [htake]
        exact h8.trans (List.Perm.append_left _ hM_perm)
      · intro k
        rw [h9 k]
        have htake : ((aL :: restEntries).take (t + 1)).reverse.flatten ++ curL =
            (restEntries.take t).reverse.flatten ++ (aL ++ curL) := by
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        rw [htake, List.map_append, List.map_append, List.filter_append, List.filter_append]
        congr 1
        rw [map_listMerge_idx, filter_listMerge_eq_append key ha.2 hcur_pw k, List.map_append]
      · have hmod1 : st.ModifiesOnly resM.ret.2
            (((aL :: restEntries).take (t + 1)).flatten ++ curL) :=
          hm_mod.mono (fun x hx ↦ by
            simp only [List.take_succ_cons, List.flatten_cons, List.mem_append] at hx ⊢
            tauto)
        have hmod2 : resM.ret.2.ModifiesOnly
            (mergeCarry (baselineMerge val key) resM.ret.2 (b / 2) restStack resM.ret.1).ret.2.2
            (((aL :: restEntries).take (t + 1)).flatten ++ curL) :=
          h11.mono (fun x hx ↦ by
            simp only [List.take_succ_cons, List.flatten_cons, List.mem_append] at hx ⊢
            rcases hx with h | h
            · exact Or.inl (Or.inr h)
            · rcases List.mem_append.mp (hM_perm.subset h) with ha' | hc'
              · exact Or.inl (Or.inl ha')
              · exact Or.inr hc')
        exact hmod1.trans hmod2
      · have hcm1 : resM.time.comparisons ≤ 2 ^ (lvl + 1) := by
          have : aL.length + curL.length = 2 ^ (lvl + 1) := by
            rw [hbits_cons.1, hcur_len, Nat.pow_succ]; omega
          dsimp only [resM]
          omega
        have hsum : ((List.range (t + 1)).map (fun j ↦ 2 ^ (lvl + j + 1))).sum =
            2 ^ (lvl + 1) + ((List.range t).map (fun j ↦ 2 ^ (lvl + 1 + j + 1))).sum := by
          rw [List.range_succ_eq_map]
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Nat.add_zero]
          congr 1
          congr 1
          apply List.map_congr_left
          intro j _
          congr 1
          omega
        rw [hsum]
        dsimp only [resM] at hcm1 h12 ⊢
        omega
      · dsimp only [resM] at hm_st h13 ⊢
        omega

private theorem insertLoop_baseline_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ∀ (fuel : ℕ) (st : LinkState n) (hd : Option (Fin n)) (rem : List (Fin n))
      (stack : List (Option (Fin n))) (entries : List (List (Fin n)))
      (c maxD : ℕ) (pref : List (Fin n)),
      rem.length ≤ fuel →
      NextChain st hd rem →
      entries.map List.length = c.bitIndices.map (2 ^ ·) →
      BaseStackChains val key st stack entries →
      (rem :: entries).flatten.Nodup →
      entries.reverse.flatten.Perm pref →
      (∀ k : κ,
        (entries.reverse.flatten.map val).filter (fun x ↦ decide (key x = k)) =
        (pref.map val).filter (fun x ↦ decide (key x = k))) →
      let res := insertLoop (baselineMerge val key) fuel st hd stack c maxD
      ∃ (outE : List (List (Fin n))),
        outE.map List.length = (c + rem.length).bitIndices.map (2 ^ ·) ∧
        BaseStackChains val key res.ret.2.1 res.ret.1 outE ∧
        outE.flatten.Nodup ∧
        outE.reverse.flatten.Perm (pref ++ rem) ∧
        (∀ k : κ,
          (outE.reverse.flatten.map val).filter (fun x ↦ decide (key x = k)) =
          ((pref ++ rem).map val).filter (fun x ↦ decide (key x = k))) ∧
        (∀ d : ℕ, c + rem.length < 2 ^ d → maxD ≤ d → res.ret.2.2 ≤ d) ∧
        ((c.bitIndices.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum + res.time.comparisons ≤
          ((c + rem.length).bitIndices.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum) ∧
        (res.time.steps + 2 * (c + rem.length).bitIndices.length ≤
          res.time.comparisons + 2 * c.bitIndices.length + 3 * rem.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hd rem stack entries c maxD pref hfuel hrem hbits hchains hnd hperm hstab
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    subst hnil
    simp only [insertLoop, List.length_nil, add_zero, List.append_nil, TimeM.ret_pure,
      TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
    refine ⟨entries, hbits, hchains, (pairwise_disjoint_flatten_cons hnd).2.1, hperm, hstab,
      fun _ _ hmax ↦ hmax, le_rfl, by omega⟩
  | succ f ih =>
    intro st hd rem stack entries c maxD pref hfuel hrem hbits hchains hnd hperm hstab
    cases rem with
    | nil =>
      have hhd : hd = none := NextChainTo.nil_iff.mp hrem
      subst hhd
      simp only [insertLoop, List.length_nil, add_zero, List.append_nil, TimeM.ret_pure,
        TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
      refine ⟨entries, hbits, hchains, (pairwise_disjoint_flatten_cons hnd).2.1, hperm, hstab,
        fun _ _ hmax ↦ hmax, le_rfl, by omega⟩
    | cons u rest =>
      rcases NextChainTo.cons_iff.mp hrem with ⟨rfl, hu_rest, hrest⟩
      have hnd_top := pairwise_disjoint_flatten_cons hnd
      have hu_entries : u ∉ entries.flatten :=
        fun hm ↦ hnd_top.2.2 List.mem_cons_self hm
      let st₁ := st.setNext u none
      have hrest₁ : NextChain st₁ (st.next u) rest :=
        hrest.congr (fun i hi ↦
          (LinkState.setNext_next_of_ne st none (fun h : i = u ↦ hu_rest (h ▸ hi))).symm)
      have hchains₁ : BaseStackChains val key st₁ stack entries := by
        refine baseStackChains_of_agreeOn hchains ?_
        refine (LinkState.modifiesOnly_setNext st u none
          (List.mem_singleton_self u)).agreeOn_of_disjoint ?_
        intro x hx hxe
        exact hu_entries (by simp only [List.mem_singleton] at hx; exact hx ▸ hxe)
      have hu_ch : NextChain st₁ (some u) [u] :=
        .cons u none [] (by simp) (by simp only [st₁, LinkState.setNext_next_self]; exact .nil none)
      have hnd_u_entries : ([u] :: entries).flatten.Nodup := by
        rw [List.flatten_cons, List.nodup_append]
        exact ⟨List.nodup_singleton u, hnd_top.2.1, fun x hx y hy heq ↦
          hu_entries (by simp only [List.mem_singleton] at hx; exact hx ▸ heq ▸ hy)⟩
      rcases bitIndices_succ_decomp c with ⟨hi, hbits_c, hbits_succ⟩
      have hbits' : entries.map List.length =
          (List.range (trailingOnes c)).map (fun j ↦ 2 ^ (0 + j)) ++ hi.map (2 ^ ·) := by
        rw [hbits, hbits_c, List.map_append]
        simp
      have hcarry := mergeCarry_baseline_spec val key (trailingOnes c) c st₁ stack (some u) hi
        entries [u] 0 rfl hbits' hchains₁ hu_ch (List.pairwise_singleton _ _) rfl hnd_u_entries
      rcases hcarry with ⟨restE, mergedL, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      let resC := mergeCarry (baselineMerge val key) st₁ c stack (some u)
      have hrest₂ : NextChain resC.ret.2.2 (st.next u) rest := by
        refine hrest₁.of_agreeOn (h11.agreeOn_of_disjoint ?_)
        intro x hx hxr
        rcases List.mem_append.mp hx with hxe | hxu
        · rcases List.mem_flatten.mp hxe with ⟨l, hl, hxl⟩
          exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
            (List.mem_flatten.mpr ⟨l, List.mem_of_mem_take hl, hxl⟩)
        · simp only [List.mem_singleton] at hxu
          exact hu_rest (hxu ▸ hxr)
      have hnd_next : (rest :: (mergedL :: restE)).flatten.Nodup := by
        rw [List.flatten_cons, List.nodup_append]
        refine ⟨hrest.nodup, h7, List.disjoint_iff_ne.mp ?_⟩
        intro x hxr hxm
        rw [List.flatten_cons, List.mem_append] at hxm
        rcases hxm with hx_merged | hx_restE
        · rcases List.mem_append.mp (h8.subset hx_merged) with hxe | hxu
          · rcases List.mem_flatten.mp hxe with ⟨l, hl, hxl⟩
            have hl' : l ∈ entries.take (trailingOnes c) := List.mem_reverse.mp hl
            exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
              (List.mem_flatten.mpr ⟨l, List.mem_of_mem_take hl', hxl⟩)
          · simp only [List.mem_singleton] at hxu
            exact hu_rest (hxu ▸ hxr)
        · rw [h10] at hx_restE
          rcases List.mem_flatten.mp hx_restE with ⟨l, hl, hxl⟩
          exact hnd_top.2.2 (List.mem_cons_of_mem u hxr)
            (List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop hl, hxl⟩)
      have hchains_next : BaseStackChains val key resC.ret.2.2 (resC.ret.2.1 :: resC.ret.1)
          (mergedL :: restE) :=
        .cons ⟨h4, h5⟩ h3
      have hbits_next : (mergedL :: restE).map List.length = (c + 1).bitIndices.map (2 ^ ·) := by
        rw [hbits_succ]
        simp only [List.map_cons, h2, h6, zero_add]
      have hsplit_entries :
          (entries.drop (trailingOnes c)).reverse.flatten ++
            (entries.take (trailingOnes c)).reverse.flatten =
          entries.reverse.flatten := by
        rw [← List.flatten_append, ← List.reverse_append, List.take_append_drop]
      have hperm_next : (mergedL :: restE).reverse.flatten.Perm (pref ++ [u]) := by
        rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, h10]
        have hstep1 : ((entries.drop (trailingOnes c)).reverse.flatten ++ mergedL).Perm
            ((entries.drop (trailingOnes c)).reverse.flatten ++
              ((entries.take (trailingOnes c)).reverse.flatten ++ [u])) :=
          List.Perm.append_left _ h8
        have hstep2 : ((entries.drop (trailingOnes c)).reverse.flatten ++
            ((entries.take (trailingOnes c)).reverse.flatten ++ [u])) =
            entries.reverse.flatten ++ [u] := by
          rw [← List.append_assoc, hsplit_entries]
        exact (hstep2 ▸ hstep1).trans (List.Perm.append_right [u] hperm)
      have hstab_next : ∀ k : κ,
          ((mergedL :: restE).reverse.flatten.map val).filter (fun x ↦ decide (key x = k)) =
          ((pref ++ [u]).map val).filter (fun x ↦ decide (key x = k)) := by
        intro k
        rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, h10,
          List.map_append, List.filter_append, h9 k,
          List.map_append, List.filter_append, ← List.append_assoc,
          ← List.filter_append, ← List.map_append, hsplit_entries, hstab k,
          List.map_append, List.filter_append]
      have hlen_stack'' : (resC.ret.2.1 :: resC.ret.1).length = (c + 1).bitIndices.length := by
        have hlen1 := hchains_next.length_eq
        have hlen2 := congrArg List.length hbits_next
        simp only [List.length_map] at hlen2
        omega
      have hsub := ih resC.ret.2.2 (st.next u) rest (resC.ret.2.1 :: resC.ret.1) (mergedL :: restE)
        (c + 1) (max maxD (resC.ret.2.1 :: resC.ret.1).length) (pref ++ [u])
        (by simp only [List.length_cons] at hfuel; omega) hrest₂ hbits_next hchains_next hnd_next
        hperm_next hstab_next
      rcases hsub with ⟨outE, o2, o3, o4, o5, o6, o7, o8, o9⟩
      simp only [insertLoop, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
        StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
      have hadd_eq : c + (u :: rest).length = c + 1 + rest.length := by
        simp only [List.length_cons]; omega
      have happ_eq : pref ++ u :: rest = pref ++ [u] ++ rest := by simp
      refine ⟨outE, by rw [hadd_eq]; exact o2, o3, o4, by rw [happ_eq]; exact o5,
        by rw [happ_eq]; exact o6, ?_, ?_, ?_⟩
      · intro d hlt hmax_le
        have hlt' : c + 1 + rest.length < 2 ^ d := by omega
        have hlt_c1 : c + 1 < 2 ^ d := by omega
        have hlen_le_d : (resC.ret.2.1 :: resC.ret.1).length ≤ d := by
          rw [hlen_stack'']
          exact bitIndices_length_le_of_lt_two_pow hlt_c1
        exact o7 d hlt' (max_le hmax_le hlen_le_d)
      · rw [hadd_eq]
        have htele := treePotential_telescope (fun j ↦ 2 ^ (j + 1)) (trailingOnes c)
        have hpot_step :
            (c.bitIndices.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum +
              ((List.range (trailingOnes c)).map (fun j ↦ 2 ^ (0 + j + 1))).sum =
            ((c + 1).bitIndices.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum := by
          rw [hbits_c, hbits_succ, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have hsimp : (List.range (trailingOnes c)).map (fun j ↦ 2 ^ (0 + j + 1)) =
              (List.range (trailingOnes c)).map (fun j ↦ 2 ^ (j + 1)) := by
            apply List.map_congr_left; intro j _; simp
          rw [hsimp]
          omega
        have ho8' : ((c + 1).bitIndices.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum +
            (insertLoop (baselineMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.comparisons ≤
            ((c + 1 + rest.length).bitIndices.map
              (treePotential (fun j ↦ 2 ^ (j + 1)))).sum := o8
        have h12' : resC.time.comparisons ≤
            ((List.range (trailingOnes c)).map (fun j ↦ 2 ^ (0 + j + 1))).sum := h12
        linarith
      · rw [hadd_eq]
        have hbit_len_step :
            (c + 1).bitIndices.length + trailingOnes c = c.bitIndices.length + 1 := by
          rw [hbits_c, hbits_succ, List.length_append, List.length_range, List.length_cons]
          omega
        have h13' : resC.time.steps ≤ resC.time.comparisons + 2 * trailingOnes c := h13
        have ho9' : (insertLoop (baselineMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.steps +
            2 * (c + 1 + rest.length).bitIndices.length ≤
            (insertLoop (baselineMerge val key) f resC.ret.2.2 (st.next u)
              (resC.ret.2.1 :: resC.ret.1) (c + 1)
              (max maxD (resC.ret.2.1 :: resC.ret.1).length)).time.comparisons +
            2 * (c + 1).bitIndices.length + 3 * rest.length := o9
        have hlen_c : (u :: rest).length = rest.length + 1 := rfl
        rw [hlen_c]
        linarith

private theorem drainStack_baseline_spec {n : ℕ} {α κ : Type*} [LinearOrder κ]
    (val : Fin n → α) (key : α → κ) :
    ∀ (rest : List (Option (Fin n))) (restBits : List ℕ) (restE : List (List (Fin n)))
      (st : LinkState n) (cur : Option (Fin n)) (curL : List (Fin n)),
      restE.map List.length = restBits.map (2 ^ ·) →
      restBits.SortedLT →
      0 < curL.length →
      (∀ h ∈ restBits, curL.length < 2 ^ h) →
      BaseStackChains val key st rest restE →
      NextChain st cur curL →
      (curL.map val).Pairwise (fun x y ↦ key x ≤ key y) →
      (curL :: restE).flatten.Nodup →
      let res := drainStack (baselineMerge val key) st rest cur
      ∃ (outL : List (Fin n)),
        NextChain res.ret.2 res.ret.1 outL ∧
        (outL.map val).Pairwise (fun x y ↦ key x ≤ key y) ∧
        outL.Perm (restE.reverse.flatten ++ curL) ∧
        (∀ k : κ,
          (outL.map val).filter (fun x ↦ decide (key x = k)) =
          ((restE.reverse.flatten ++ curL).map val).filter (fun x ↦ decide (key x = k))) ∧
        (∀ paid : ℕ,
          paid ≤ curL.length * Nat.clog 2 curL.length →
          paid + (restBits.map (treePotential (fun j ↦ 2 ^ (j + 1)))).sum + res.time.comparisons ≤
            outL.length * Nat.clog 2 outL.length) ∧
        res.time.steps ≤ res.time.comparisons + 2 * rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro restBits restE st cur curL hbits _ _ _ hchains hcur hcur_pw _
    cases hchains with
    | nil =>
      cases restBits with
      | cons _ _ => simp at hbits
      | nil =>
        simp only [drainStack, TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons,
          StepCost.zero_steps]
        refine ⟨curL, hcur, hcur_pw, by simp, by simp, ?_, by omega⟩
        intro paid hpaid
        simpa using hpaid
  | cons aHd restTail ih =>
    intro restBits restE st cur curL hbits hsorted hcur_pos hcur_lt hchains hcur hcur_pw hnd
    cases hchains with
    | @cons _ aL _ restETail ha htail_chains =>
      cases restBits with
      | nil => simp at hbits
      | cons h restBitsTail =>
        simp only [List.map_cons] at hbits
        rcases List.cons.inj hbits with ⟨ha_len, hbits_tail⟩
        have hsorted_cons := List.sortedLT_cons.mp hsorted
        have hnd' := pairwise_disjoint_flatten_cons hnd
        have hnd'' := pairwise_disjoint_flatten_cons hnd'.2.1
        have hdisj_ac : List.Disjoint aL curL := by
          intro x hxa hxc
          exact hnd'.2.2 hxc (List.mem_flatten.mpr ⟨aL, List.mem_cons_self, hxa⟩)
        have hmerge := baselineMerge_spec val key ha.1 hcur hdisj_ac
        rcases hmerge with ⟨hm_ch, hm_mod, _, hm_cmp, hm_st⟩
        let resM := baselineMerge val key st aHd cur
        let M := List.merge aL curL (fun u v ↦ decide (key (val u) ≤ key (val v)))
        have hM_perm : M.Perm (aL ++ curL) := List.merge_perm_append _
        have hM_len : M.length = 2 ^ h + curL.length := by
          rw [hM_perm.length_eq, List.length_append, ha_len]
        have hM_pw : (M.map val).Pairwise (fun x y ↦ key x ≤ key y) := by
          rw [map_listMerge_idx]
          exact pairwise_listMerge key ha.2 hcur_pw
        have hdisj_M_tail : List.Disjoint M restETail.flatten := by
          intro x hx hxr
          rcases List.mem_append.mp (hM_perm.subset hx) with hxa | hxc
          · exact hnd''.2.2 hxa hxr
          · exact hnd'.2.2 hxc (List.mem_flatten.mpr
              (by rcases List.mem_flatten.mp hxr with ⟨l, hl, hxl⟩
                  exact ⟨l, List.mem_cons_of_mem aL hl, hxl⟩))
        have hnd_M_tail : (M :: restETail).flatten.Nodup := by
          rw [List.flatten_cons, List.nodup_append]
          exact ⟨hm_ch.nodup, hnd''.2.1, List.disjoint_iff_ne.mp hdisj_M_tail⟩
        have hag_tail : st.AgreeOn resM.ret.2 restETail.flatten := by
          apply hm_mod.agreeOn_of_disjoint
          intro x hx hxr
          rcases List.mem_append.mp hx with hxa | hxc
          · exact hnd''.2.2 hxa hxr
          · exact hnd'.2.2 hxc (List.mem_flatten.mpr
              (by rcases List.mem_flatten.mp hxr with ⟨l, hl, hxl⟩
                  exact ⟨l, List.mem_cons_of_mem aL hl, hxl⟩))
        have htail_chains' : BaseStackChains val key resM.ret.2 restTail restETail :=
          baseStackChains_of_agreeOn htail_chains hag_tail
        have hM_lt : ∀ h' ∈ restBitsTail, M.length < 2 ^ h' := by
          intro h' hh'
          have hlt_h : h < h' := hsorted_cons.1 h' hh'
          have hcur_lt_h : curL.length < 2 ^ h := hcur_lt h List.mem_cons_self
          have hpow : 2 ^ (h + 1) ≤ 2 ^ h' := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [hM_len]
          rw [Nat.pow_succ] at hpow
          omega
        have hsub := ih restBitsTail restETail resM.ret.2 resM.ret.1 M
          hbits_tail hsorted_cons.2 (by rw [hM_len]; omega) hM_lt htail_chains'
          hm_ch hM_pw hnd_M_tail
        rcases hsub with ⟨outL, o1, o2, o3, o4, o5, o6⟩
        simp only [drainStack, TimeM.ret_bind, TimeM.time_bind, StepCost.time_tickOp,
          StepCost.add_comparisons, StepCost.add_steps, StepCost.op_comparisons, StepCost.op_steps]
        refine ⟨outL, o1, o2, ?_, ?_, ?_, ?_⟩
        · rw [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_assoc]
          exact o3.trans (List.Perm.append_left _ hM_perm)
        · intro k
          rw [o4 k, List.reverse_cons, List.flatten_append, List.flatten_singleton,
            List.append_assoc, List.map_append, List.map_append, List.filter_append,
            List.filter_append]
          congr 1
          rw [map_listMerge_idx, filter_listMerge_eq_append key ha.2 hcur_pw k, List.map_append]
        · intro paid hpaid
          have hcur_lt_h : curL.length < 2 ^ h := hcur_lt h List.mem_cons_self
          have hclog_cur : Nat.clog 2 curL.length ≤ h :=
            (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt hcur_lt_h)
          have hclog_M : h + 1 ≤ Nat.clog 2 M.length := by
            have hlt_pow : 2 ^ h < M.length := by rw [hM_len]; omega
            exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt_pow
          have hpaid' : paid + treePotential (fun j ↦ 2 ^ (j + 1)) h + resM.time.comparisons ≤
              M.length * Nat.clog 2 M.length := by
            have h1 : paid ≤ curL.length * h :=
              le_trans hpaid (Nat.mul_le_mul_left _ hclog_cur)
            have h2 : treePotential (fun j ↦ 2 ^ (j + 1)) h = h * 2 ^ h :=
              treePotential_two_pow_succ h
            have h3 : resM.time.comparisons ≤ 2 ^ h + curL.length := by
              dsimp only [resM]; rw [ha_len] at hm_cmp; omega
            have h4 : (2 ^ h + curL.length) * (h + 1) ≤ M.length * Nat.clog 2 M.length := by
              rw [← hM_len]
              exact Nat.mul_le_mul_left _ hclog_M
            have h5 : curL.length * h + h * 2 ^ h + (2 ^ h + curL.length) =
                (2 ^ h + curL.length) * (h + 1) := by ring
            omega
          have hstep := o5 (paid + treePotential (fun j ↦ 2 ^ (j + 1)) h + resM.time.comparisons)
            hpaid'
          simp only [List.map_cons, List.sum_cons]
          dsimp only [resM] at hstep ⊢
          omega
        · simp only [List.length_cons]
          dsimp only [resM] at hm_st o6 ⊢
          omega

/-- Functional correctness, key-stability, and stack-depth bound for baseline bottom-up mergesort
(Section 3 `main.tex:65` & Appendix A Algorithms 1–2 `main.tex:238-312`). -/
theorem baselineSortList_correct {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    let res := baselineSortList key xs
    ∃ outIdx : List (Fin xs.length),
      NextChain res.ret.2.1 res.ret.1 outIdx ∧
      IsStableSorted key xs (outIdx.map (valOfList xs)) ∧
      (∀ d : ℕ, xs.length < 2 ^ d → res.ret.2.2 ≤ d) ∧
      res.time.comparisons ≤ xs.length * Nat.clog 2 xs.length ∧
      res.time.steps ≤ xs.length * Nat.clog 2 xs.length + 4 * xs.length := by
  unfold baselineSortList baselineMergesort bottomUpMergesortWith
  cases hxs : xs with
  | nil =>
    simp only [List.length_nil, LinkState.initHead_zero, TimeM.ret_pure,
      TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
    exact ⟨[], .nil none, isStableSorted_nil key, fun _ _ ↦ Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _⟩
  | cons x rest =>
    cases hrest : rest with
    | nil =>
      have hhd1 : LinkState.initHead [x].length = some ⟨0, Nat.zero_lt_one⟩ :=
        LinkState.initHead_of_pos Nat.zero_lt_one
      have hnxt1 : (LinkState.init [x].length).next ⟨0, Nat.zero_lt_one⟩ = none :=
        LinkState.init_next_of_not_lt ⟨0, Nat.zero_lt_one⟩ (by decide)
      rw [hhd1]
      dsimp only
      rw [hnxt1]
      simp only [TimeM.ret_pure, TimeM.time_pure, StepCost.zero_comparisons, StepCost.zero_steps]
      refine ⟨[⟨0, Nat.zero_lt_one⟩], ?_, ?_, fun _ _ ↦ Nat.zero_le _, Nat.zero_le _,
        by omega⟩
      · exact .cons ⟨0, Nat.zero_lt_one⟩ none [] (by simp) (hnxt1 ▸ .nil none)
      · simpa [valOfList_singleton] using isStableSorted_singleton key x
    | cons y rest' =>
      set L := x :: y :: rest' with hL_def
      have hlen2 : 2 ≤ L.length := by simp [L]
      have h0lt : 0 < L.length := by omega
      have h1lt : 1 < L.length := by omega
      have hinit_hd : LinkState.initHead L.length = some ⟨0, h0lt⟩ :=
        LinkState.initHead_of_pos h0lt
      have hinit_next0 : (LinkState.init L.length).next ⟨0, h0lt⟩ = some ⟨1, h1lt⟩ :=
        LinkState.init_next_of_lt ⟨0, h0lt⟩ h1lt
      rw [hinit_hd]
      dsimp only
      rw [hinit_next0]
      dsimp only
      have hinit_ch : NextChain (LinkState.init L.length) (some ⟨0, h0lt⟩)
          (List.finRange L.length) := by
        simpa [hinit_hd] using init_nextChain L.length
      have hnd_init :
          ((List.finRange L.length) :: ([] : List (List (Fin L.length)))).flatten.Nodup := by
        simpa using List.nodup_finRange L.length
      have hins := insertLoop_baseline_spec (valOfList L) key L.length (LinkState.init L.length)
        (some ⟨0, h0lt⟩) (List.finRange L.length) [] [] 0 0 []
        (by simp) hinit_ch (by simp) .nil hnd_init (by simp) (by simp)
      rcases hins with ⟨outE, o2, o3, o4, o5, o6, o7, o8, o9⟩
      simp only [List.length_finRange, zero_add, List.nil_append, Nat.bitIndices_zero,
        List.map_nil, List.sum_nil, List.length_nil, mul_zero, add_zero] at o2 o5 o6 o7 o8 o9
      let resI := insertLoop (baselineMerge (valOfList L) key) L.length (LinkState.init L.length)
        (some ⟨0, h0lt⟩) [] 0 0
      have hbits_ne : L.length.bitIndices ≠ [] := by
        intro hnil
        have hsum := Nat.sum_map_two_pow_bitIndices L.length
        rw [hnil] at hsum
        simp at hsum
      cases hbi : L.length.bitIndices with
      | nil => exact (hbits_ne hbi).elim
      | cons b0 restBits =>
        cases hstk : resI.ret.1 with
        | nil =>
          have hnilE : outE = [] := by
            have := o3.length_eq
            rw [hstk] at this
            exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
          rw [hnilE, hbi] at o2; simp at o2
        | cons topHd restStk =>
          cases houtE : outE with
          | nil => rw [houtE, hbi] at o2; simp at o2
          | cons topE restE =>
            rw [houtE, hbi] at o2
            simp only [List.map_cons] at o2
            rcases List.cons.inj o2 with ⟨htop_len, hrest_bits⟩
            have hsorted_all : (b0 :: restBits).SortedLT := hbi ▸ Nat.bitIndices_sorted
            have hsorted_cons := List.sortedLT_cons.mp hsorted_all
            have ho3' : BaseStackChains (valOfList L) key resI.ret.2.1 (topHd :: restStk)
                (topE :: restE) := by
              rw [← hstk, ← houtE]; exact o3
            cases ho3' with
            | cons htop_ch_pw hrest_chains =>
              have htop_lt : ∀ h' ∈ restBits, topE.length < 2 ^ h' := by
                intro h' hh'
                rw [htop_len]
                exact Nat.pow_lt_pow_right (by decide : 1 < 2) (hsorted_cons.1 h' hh')
              have hdrain := drainStack_baseline_spec (valOfList L) key restStk restBits restE
                resI.ret.2.1 topHd topE hrest_bits hsorted_cons.2
                (by rw [htop_len]; exact Nat.one_le_two_pow) htop_lt
                hrest_chains htop_ch_pw.1 htop_ch_pw.2 (by rw [← houtE]; exact o4)
              rcases hdrain with ⟨outIdx, d1, d2, d3, d4, d5, d6⟩
              simp only [resI] at hstk d1 d2 d3 d4 d5 d6 ⊢
              simp only [TimeM.ret_bind, hstk, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
                StepCost.time_tickOp, StepCost.add_comparisons, StepCost.add_steps,
                StepCost.op_comparisons, StepCost.op_steps, add_zero]
              have hrev_eq : restE.reverse.flatten ++ topE = outE.reverse.flatten := by
                rw [houtE, List.reverse_cons, List.flatten_append, List.flatten_singleton]
              have hout_perm : outIdx.Perm (List.finRange L.length) := by
                rw [hrev_eq] at d3
                exact d3.trans o5
              have hout_len : outIdx.length = L.length := by
                simpa using hout_perm.length_eq
              have hmap_perm : (outIdx.map (valOfList L)).Perm L := by
                simpa using hout_perm.map (valOfList L)
              have hstab_all : ∀ k : κ,
                  ((outIdx.map (valOfList L)).filter (fun a ↦ decide (key a = k))) =
                  L.filter (fun a ↦ decide (key a = k)) := by
                intro k
                rw [d4 k, hrev_eq, o6 k, map_valOfList_finRange]
              have hcmp_total :
                  (insertLoop (baselineMerge (valOfList L) key) L.length (LinkState.init L.length)
                    (some ⟨0, h0lt⟩) [] 0 0).time.comparisons +
                  (0 + (drainStack (baselineMerge (valOfList L) key)
                    (insertLoop (baselineMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.comparisons) ≤
                  L.length * Nat.clog 2 L.length := by
                rw [hbi] at o8
                simp only [List.map_cons, List.sum_cons] at o8
                have htop_clog : topE.length * Nat.clog 2 topE.length =
                    treePotential (fun j ↦ 2 ^ (j + 1)) b0 := by
                  rw [htop_len, Nat.clog_pow _ _ (by decide : 1 < 2),
                    treePotential_two_pow_succ, Nat.mul_comm]
                have hpaid_bound := d5 (treePotential (fun j ↦ 2 ^ (j + 1)) b0)
                  (le_of_eq htop_clog.symm)
                rw [hout_len] at hpaid_bound
                omega
              have hbit_len_eq : restStk.length + 1 = L.length.bitIndices.length := by
                have hlen1 := hrest_chains.length_eq
                have hlen2 := congrArg List.length hrest_bits
                simp only [List.length_map] at hlen2
                rw [hbi]
                simp only [List.length_cons]
                omega
              refine ⟨outIdx, d1, IsStableSorted.mk hmap_perm d2 hstab_all,
                fun d hlt ↦ o7 d hlt (Nat.zero_le _), hcmp_total, ?_⟩
              have hd6' : (drainStack (baselineMerge (valOfList L) key)
                    (insertLoop (baselineMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.steps ≤
                  (drainStack (baselineMerge (valOfList L) key)
                    (insertLoop (baselineMerge (valOfList L) key) L.length (LinkState.init L.length)
                      (some ⟨0, h0lt⟩) [] 0 0).ret.2.1 restStk topHd).time.comparisons +
                  2 * restStk.length := d6
              linarith

/-- Comparison complexity of baseline bottom-up mergesort (`main.tex:60-66`, `main.tex:238-312`):
at most `n * ⌈log₂ n⌉` key comparisons for every input list of length `n`. -/
theorem baselineSortList_comparisons_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (xs : List α) :
    (baselineSortList key xs).time.comparisons ≤ xs.length * Nat.clog 2 xs.length :=
  let ⟨_, _, _, _, hcmp, _⟩ := baselineSortList_correct key xs
  hcmp

/-- Total operation complexity of baseline bottom-up mergesort: at most
`n * ⌈log₂ n⌉ + 4 * n` elementary operations. -/
theorem baselineSortList_steps_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (xs : List α) :
    (baselineSortList key xs).time.steps ≤ xs.length * Nat.clog 2 xs.length + 4 * xs.length :=
  let ⟨_, _, _, _, _, hst⟩ := baselineSortList_correct key xs
  hst

/-- Stack-depth guarantee of Section 3 (`main.tex:65`): for any input of length `≤ 2 ^ d - 1`
(equivalently `< 2 ^ d`), the baseline bottom-up mergesort stack never exceeds depth `d`. -/
theorem baselineSortList_stack_depth_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (xs : List α) {d : ℕ} (hlen : xs.length < 2 ^ d) :
    (baselineSortList key xs).ret.2.2 ≤ d :=
  let ⟨_, _, _, hdepth, _, _⟩ := baselineSortList_correct key xs
  hdepth d hlen

end Papers.arxiv_2012_08589
