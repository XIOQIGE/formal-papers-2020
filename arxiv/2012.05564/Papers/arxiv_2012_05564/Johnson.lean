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

public import Papers.arxiv_2012_05564.SCCDecomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Length-Bounded Johnson Elementary Circuit Enumeration (Algorithms 2 & 3, `main.tex:247-308`)

This module formalizes Algorithms 2 and 3 (`main.tex:247-308`) of `arXiv:2012.05564`, exposing
all four discrepancies in the printed pseudocode via concrete compiling counterexamples and
proving complete soundness, duplicate-freedom, and completeness of the repaired length-bounded
Johnson algorithm.

## Discrepancies in printed Algorithms 2 & 3 (`main.tex:247-308`)

1. **Algorithm 3 line 298 (`Unblock`)**: sets `blocked[V] ← true` instead of `false` (and line 300
   peeks without popping `blockedListForVertex[V]`), so blocked vertices are never unblocked
   (`unblockLiteral_keeps_blocked`).
2. **Algorithm 2 line 266 (`CIRCUIT`)**: writes `circuitFound ← CIRCUIT(vertexSuccesor)` instead
   of `circuitFound ← circuitFound ∨ CIRCUIT(vertexSuccesor)`; a subsequent dead-end branch
   overwrites `circuitFound` to `false`, preventing unblocking and missing valid circuits on a
   4-vertex graph (`circuitLiteralOverwrite_misses_circuit`).
3. **Algorithm 2 line 257 (`CIRCUIT`)**: tests `sizeOf(stack) >= maxNumberOfCircuitComponents`
   before checking `vertexSuccesor = startVertex`, dropping all circuits of exact length
   `maxNumberOfCircuitComponents` (`circuitLiteralCutoffOrder_misses_maxLen_cycle`).
4. **Algorithm 2 lines 273 & 287 (`CIRCUIT`)**: `CIRCUIT` returns only `circuitFound` and does
   not propagate `maxNumberOfCircuitComponentsReached` upward to its caller. Even after repairing
   (1)–(3), on the 5-vertex graph `0 → 1, 0 → 2, 1 → 2, 2 → 3, 3 → 4, 4 → 0` with `maxLen = 4`,
   vertex `2` remains blocked after vertex `3` hits the length limit and unblocks itself, causing
   the valid length-4 circuit `0 → 2 → 3 → 4 → 0` to be missed
   (`johnsonNoCutoffProp_misses_valid_circuit`).

## Sharp Repair

Returning `foundOrCutoff = circuitFound || cutoffReached` (propagating cutoff events upward so
ancestors unblock whenever any descendant either closes a circuit or truncates at `maxLen`)
restores Johnson's blocking invariant identically.

## Main definitions

- `JohnsonState`: blocking array, unblock map, and accumulated circuit list.
- `unblock`, `circuitSearch`, `johnsonCircuitsBound`, `johnsonSimpleCircuits`: repaired
  length-bounded Johnson elementary circuit enumeration algorithm.

## Main results

- `unblockLiteral_keeps_blocked`, `circuitLiteralOverwrite_misses_circuit`,
  `circuitLiteralCutoffOrder_misses_maxLen_cycle`, `johnsonNoCutoffProp_misses_valid_circuit`:
  compiling counterexamples for all four discrepancies in Algorithms 2 & 3.
- `johnsonCircuitsBound_spec`, `johnsonSimpleCircuits_nodup`, `johnsonSimpleCircuits_mem_iff`,
  `johnsonSimpleCircuits_exists_edgeFinset_eq`: exact soundness, duplicate-freedom, and
  completeness of the repaired algorithm for all canonical simple circuits of length `≤ maxLen`.
- `johnsonSimpleCircuits_scc_complete`: exact per-SCC completeness for Phase 3 of the pipeline.
-/

public section

namespace Papers.arxiv_2012_05564

open Cslib.Algorithms.Lean.DFS

/-! ### Johnson algorithm state and literal counterexamples -/

/-- State maintained during one start-vertex pass of Johnson's circuit enumeration algorithm
(`main.tex:250-306`). -/
structure JohnsonState (V : Type*) where
  /-- `blocked v = true` indicates vertex `v` is currently blocked (`blockedVrtxList`). -/
  blocked : V → Bool
  /-- `blockMap w` records vertices to unblock whenever `w` becomes unblocked
  (`blockedListForVertex`). -/
  blockMap : V → List V
  /-- Elementary circuits found so far, each stored in forward vertex order `[start, ..., vₖ]`. -/
  found : List (List V)

/-- Initial state for a single start-vertex pass: no vertices blocked, empty unblock lists,
no circuits emitted. -/
def JohnsonState.empty (V : Type*) : JohnsonState V :=
  { blocked := fun _ ↦ false
    blockMap := fun _ ↦ []
    found := [] }

/-- Repaired `UNBLOCK` procedure (Algorithm 3, `main.tex:293-308` repaired): marks `u` unblocked
(`blocked[u] ← false`), clears `blockMap[u]`, and recursively unblocks blocked vertices listed in
`blockMap[u]`. -/
def unblock {V : Type*} [DecidableEq V] : ℕ → V → JohnsonState V → JohnsonState V
  | 0, _, st => st
  | fuel + 1, u, st =>
    let ws := st.blockMap u
    let st1 : JohnsonState V :=
      { st with
        blocked := Function.update st.blocked u false
        blockMap := Function.update st.blockMap u [] }
    ws.foldl (fun acc w ↦ if acc.blocked w then unblock fuel w acc else acc) st1

/-- Literal Algorithm 3 line 298 (`main.tex:298`): sets `blocked[V] ← true` instead of `false`. -/
def unblockLiteralStep {V : Type*} [DecidableEq V] (u : V) (st : JohnsonState V) :
    JohnsonState V :=
  { st with blocked := Function.update st.blocked u true }

/-- **Counterexample to literal Algorithm 3 line 298 (`main.tex:298`)**: setting
`blocked[V] ← true` leaves a blocked vertex blocked rather than unblocking it. -/
theorem unblockLiteral_keeps_blocked :
    let st : JohnsonState (Fin 2) :=
      { blocked := fun _ ↦ true, blockMap := fun _ ↦ [], found := [] }
    (unblockLiteralStep (0 : Fin 2) st).blocked 0 = true := by
  decide

/-- Literal Algorithm 2 line 266 variant (`main.tex:266`): overwrites
`circuitFound ← CIRCUIT(vertexSuccesor)` instead of `circuitFound || CIRCUIT(vertexSuccesor)`. -/
def circuitLiteralOverwrite {V : Type*} [DecidableEq V] (adj : V → List V) (start : V)
    (nVerts : ℕ) : ℕ → List V → V → JohnsonState V → Bool × JohnsonState V
  | 0, _, _, st => (false, st)
  | fuel + 1, stk, v, st =>
    let stk' := v :: stk
    let st0 : JohnsonState V := { st with blocked := Function.update st.blocked v true }
    let (foundFlag, st1) := (adj v).foldl (fun (acc : Bool × JohnsonState V) w ↦
      if w = start then
        (true, { acc.2 with found := stk'.reverse :: acc.2.found })
      else if !acc.2.blocked w then
        circuitLiteralOverwrite adj start nVerts fuel stk' w acc.2
      else acc) (false, st0)
    let st2 :=
      if foundFlag then unblock nVerts v st1
      else (adj v).foldl (fun acc w ↦
        if v ∈ acc.blockMap w then acc
        else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) st1
    (foundFlag, st2)

/-- **Counterexample to literal Algorithm 2 line 266 (`main.tex:266`)**: on the 4-vertex graph
`0 → 1, 0 → 2, 1 → 2, 2 → 0, 2 → 3`, overwriting `circuitFound` after visiting dead-end `3`
prevents vertex `2` from unblocking, causing the valid circuit `0 → 2 → 0` (`[0, 2]`) to be
missed. -/
theorem circuitLiteralOverwrite_misses_circuit :
    let adj : Fin 4 → List (Fin 4) := fun
      | ⟨0, _⟩ => [1, 2]
      | ⟨1, _⟩ => [2]
      | ⟨2, _⟩ => [0, 3]
      | ⟨3, _⟩ => []
    let res := (circuitLiteralOverwrite adj 0 4 4 [] 0 (JohnsonState.empty (Fin 4))).2.found
    res = [[0, 1, 2]] ∧ [0, 2] ∉ res := by
  decide

/-- Literal Algorithm 2 line 257 variant (`main.tex:257`): checks `sizeOf(stack) >= maxLen` before
scanning successors for `startVertex`. -/
def circuitLiteralCutoffOrder {V : Type*} [DecidableEq V] (adj : V → List V) (start : V)
    (maxLen nVerts : ℕ) : ℕ → List V → V → JohnsonState V → Bool × JohnsonState V
  | 0, _, _, st => (true, st)
  | fuel + 1, stk, v, st =>
    let stk' := v :: stk
    let st0 : JohnsonState V := { st with blocked := Function.update st.blocked v true }
    let (flag, st1) :=
      if maxLen ≤ stk'.length then
        (true, st0)
      else
        (adj v).foldl (fun (acc : Bool × JohnsonState V) w ↦
          if w = start then
            (true, { acc.2 with found := stk'.reverse :: acc.2.found })
          else if !acc.2.blocked w then
            let (r, st') := circuitLiteralCutoffOrder adj start maxLen nVerts fuel stk' w acc.2
            (acc.1 || r, st')
          else acc) (false, st0)
    let st2 :=
      if flag then unblock nVerts v st1
      else (adj v).foldl (fun acc w ↦
        if v ∈ acc.blockMap w then acc
        else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) st1
    (flag, st2)

/-- **Counterexample to literal Algorithm 2 line 257 (`main.tex:257`)**: testing
`sizeOf(stack) >= maxLen` before checking `vertexSuccesor = startVertex` misses the 3-cycle
`0 → 1 → 2 → 0` when `maxLen = 3`. -/
theorem circuitLiteralCutoffOrder_misses_maxLen_cycle :
    let adj : Fin 3 → List (Fin 3) := fun
      | ⟨0, _⟩ => [1]
      | ⟨1, _⟩ => [2]
      | ⟨2, _⟩ => [0]
    (circuitLiteralCutoffOrder adj 0 3 3 3 [] 0 (JohnsonState.empty (Fin 3))).2.found = [] := by
  decide

/-- Literal Algorithm 2 lines 273 & 287 variant (`main.tex:273, 287`): even after fixing `Unblock`,
`circuitFound` OR-accumulation, and checking `startVertex` at `stack.length = maxLen`, returning
only `circuitFound` (without propagating `maxNumberOfCircuitComponentsReached` upward) breaks
Johnson's blocking invariant. -/
def circuitNoCutoffProp {V : Type*} [DecidableEq V] (adj : V → List V) (start : V)
    (maxLen nVerts : ℕ) : ℕ → List V → V → JohnsonState V → Bool × JohnsonState V
  | 0, _, _, st => (false, st)
  | fuel + 1, stk, v, st =>
    let stk' := v :: stk
    let st0 : JohnsonState V := { st with blocked := Function.update st.blocked v true }
    let (foundFlag, cutoffFlag, st1) :=
      (adj v).foldl (fun (acc : Bool × Bool × JohnsonState V) w ↦
        if w = start then
          (true, acc.2.1, { acc.2.2 with found := stk'.reverse :: acc.2.2.found })
        else if stk'.length < maxLen then
          if !acc.2.2.blocked w then
            let (r, st') := circuitNoCutoffProp adj start maxLen nVerts fuel stk' w acc.2.2
            (acc.1 || r, acc.2.1, st')
          else acc
        else
          (acc.1, true, acc.2.2)) (false, false, st0)
    let st2 :=
      if foundFlag || cutoffFlag then unblock nVerts v st1
      else (adj v).foldl (fun acc w ↦
        if v ∈ acc.blockMap w then acc
        else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) st1
    (foundFlag, st2)

/-- **Counterexample to Algorithm 2 lines 273 & 287 (`main.tex:273, 287`)**:
on the 5-vertex graph `0 → 1, 0 → 2, 1 → 2, 2 → 3, 3 → 4, 4 → 0` with `maxLen = 4`, failing to
propagate `maxNumberOfCircuitComponentsReached` upward leaves vertex `2` blocked after vertex `3`
hits the length limit along `0 → 1 → 2 → 3`, causing `CIRCUIT(0)` to skip `2` and completely miss
the valid 4-circuit `0 → 2 → 3 → 4 → 0`. -/
theorem johnsonNoCutoffProp_misses_valid_circuit :
    let adj : Fin 5 → List (Fin 5) := fun
      | ⟨0, _⟩ => [1, 2]
      | ⟨1, _⟩ => [2]
      | ⟨2, _⟩ => [3]
      | ⟨3, _⟩ => [4]
      | ⟨4, _⟩ => [0]
    (circuitNoCutoffProp adj 0 4 5 5 [] 0 (JohnsonState.empty (Fin 5))).2.found = [] := by
  decide

/-! ### Repaired length-bounded Johnson's algorithm (`main.tex:247-308` repaired) -/

/-- Repaired `CIRCUIT` procedure for length-bounded Johnson elementary circuit enumeration
(`main.tex:247-308` repaired): returns `(foundOrCutoff, st')`, propagating both circuit discovery
and length-bound truncation upward so Johnson's blocking invariant is preserved. -/
def circuitSearch {V : Type*} [DecidableEq V] (adj : V → List V) (start : V)
    (maxLen nVerts : ℕ) : ℕ → List V → V → JohnsonState V → Bool × JohnsonState V
  | 0, _, _, st => (true, st)
  | fuel + 1, stk, v, st =>
    let stk' := v :: stk
    let st0 : JohnsonState V := { st with blocked := Function.update st.blocked v true }
    let (foundOrCutoff, st1) := (adj v).foldl (fun (acc : Bool × JohnsonState V) w ↦
      if w = start then
        (true, { acc.2 with found := stk'.reverse :: acc.2.found })
      else if stk'.length < maxLen then
        if !acc.2.blocked w then
          let (r, st') := circuitSearch adj start maxLen nVerts fuel stk' w acc.2
          (acc.1 || r, st')
        else acc
      else
        (true, acc.2)) (false, st0)
    let st2 :=
      if foundOrCutoff then
        unblock nVerts v st1
      else
        (adj v).foldl (fun acc w ↦
          if v ∈ acc.blockMap w then acc
          else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) st1
    (foundOrCutoff, st2)

/-- Sanity verification: on the exact 5-vertex counterexample of
`johnsonNoCutoffProp_misses_valid_circuit`, repaired `circuitSearch` finds the length-4 circuit
`[0, 2, 3, 4]`. -/
theorem circuitSearch_finds_valid_circuit_on_five_vertex_witness :
    let adj : Fin 5 → List (Fin 5) := fun
      | ⟨0, _⟩ => [1, 2]
      | ⟨1, _⟩ => [2]
      | ⟨2, _⟩ => [3]
      | ⟨3, _⟩ => [4]
      | ⟨4, _⟩ => [0]
    (circuitSearch adj 0 4 5 5 [] 0 (JohnsonState.empty (Fin 5))).2.found = [[0, 2, 3, 4]] := by
  decide

/-- Induced adjacency list on vertices `≥ start` within vertex list `vs`. -/
def digraphAdjListGe {V : Type*} [LinearOrder V] (G : Digraph V) [DecidableRel G.Adj]
    (vs : List V) (start u : V) : List V :=
  (digraphAdjList G vs u).filter (fun w ↦ decide (start ≤ w))

/-- Repaired length-bounded Johnson elementary circuit enumeration on a finite vertex listing `vs`
with maximum circuit length `maxLen` (`main.tex:247-309`). Emits every canonical elementary circuit
of length `≤ maxLen` inside `vs` exactly once as a duplicate-free vertex list `[s, v₂, ..., vₖ]`. -/
def johnsonCircuitsBound {V : Type*} [LinearOrder V] (G : Digraph V) [DecidableRel G.Adj]
    (vs : List V) (maxLen : ℕ) : List (List V) :=
  let vs' := vs.dedup
  if maxLen = 0 then []
  else
    vs'.flatMap (fun s ↦
      (circuitSearch (digraphAdjListGe G vs' s) s maxLen vs'.length vs'.length [] s
        (JohnsonState.empty V)).2.found)

/-! ### Full soundness, duplicate-freedom, and completeness proofs -/

section JohnsonProof

variable {V : Type*} [DecidableEq V]

/-- Number of currently blocked vertices inside a finite vertex set `S`. -/
private def blockedCount (S : Finset V) (st : JohnsonState V) : ℕ :=
  (S.filter (fun x : V ↦ st.blocked x = true)).card

omit [DecidableEq V] in
private theorem blockedCount_le_card (S : Finset V) (st : JohnsonState V) :
    blockedCount S st ≤ S.card :=
  Finset.card_filter_le _ _

private theorem blockedCount_update_false {S : Finset V} {st : JohnsonState V} {u : V}
    (huS : u ∈ S) (hu : st.blocked u = true) :
    blockedCount S
      { st with
        blocked := Function.update st.blocked u false
        blockMap := Function.update st.blockMap u [] } = blockedCount S st - 1 := by
  unfold blockedCount
  have hsub : S.filter (fun x : V ↦ Function.update st.blocked u false x = true) =
      (S.filter (fun x : V ↦ st.blocked x = true)).erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu]
  rw [hsub, Finset.card_erase_of_mem (by simp [huS, hu])]

/-- Exact specification of the repaired `unblock` procedure on a finite vertex set `S`. -/
private theorem unblock_spec (S : Finset V) :
    ∀ (fuel : ℕ) (u : V) (st : JohnsonState V),
      blockedCount S st ≤ fuel →
      st.blocked u = true →
      (∀ x, st.blocked x = true → x ∈ S) →
      (∀ x, st.blocked x = false → st.blockMap x = []) →
      let st' := unblock fuel u st
      st'.found = st.found ∧
      st'.blocked u = false ∧
      (∀ x, st'.blocked x = true → st.blocked x = true) ∧
      (∀ x, st'.blocked x = true → st'.blockMap x = st.blockMap x) ∧
      (∀ x, st'.blocked x = false → st'.blockMap x = []) ∧
      (∀ x, st.blocked x = true → st'.blocked x = false →
        ∀ w ∈ st.blockMap x, st'.blocked w = false) ∧
      (∀ (P : V → Prop), P u → (∀ y, P y → ∀ z ∈ st.blockMap y, P z) →
        ∀ x, st.blocked x = true → st'.blocked x = false → P x)
  | 0, u, st, hfuel, hu, hsub, _ => by
    have hpos : 0 < blockedCount S st := Finset.card_pos.2 ⟨u, by simp [hsub u hu, hu]⟩
    omega
  | fuel + 1, u, st, hfuel, hu, hsub, hbm_emp => by
    dsimp only [unblock]
    set ws := st.blockMap u
    set st1 : JohnsonState V :=
      { st with
        blocked := Function.update st.blocked u false
        blockMap := Function.update st.blockMap u [] }
    have hcnt1 : blockedCount S st1 ≤ fuel := by
      have hdec := blockedCount_update_false (hsub u hu) hu
      change blockedCount S st1 = blockedCount S st - 1 at hdec
      omega
    let step : JohnsonState V → V → JohnsonState V :=
      fun acc w ↦ if acc.blocked w then unblock fuel w acc else acc
    have hfold : ∀ (l : List V) (acc : JohnsonState V),
        blockedCount S acc ≤ fuel →
        acc.found = st.found →
        acc.blocked u = false →
        (∀ x, acc.blocked x = true → st.blocked x = true) →
        (∀ x, acc.blocked x = true → acc.blockMap x = st.blockMap x) →
        (∀ x, acc.blocked x = false → acc.blockMap x = []) →
        (∀ x, x ≠ u → st.blocked x = true → acc.blocked x = false →
          ∀ z ∈ st.blockMap x, acc.blocked z = false) →
        (∀ (P : V → Prop), P u → (∀ y, P y → ∀ z ∈ st.blockMap y, P z) →
          (∀ w ∈ l, P w) →
          (∀ x, st.blocked x = true → acc.blocked x = false → P x) →
          ∀ x, st.blocked x = true → (l.foldl step acc).blocked x = false → P x) ∧
        (let acc' := l.foldl step acc
        blockedCount S acc' ≤ fuel ∧
        acc'.found = st.found ∧
        acc'.blocked u = false ∧
        (∀ x, acc'.blocked x = true → acc.blocked x = true) ∧
        (∀ x, acc'.blocked x = true → st.blocked x = true) ∧
        (∀ x, acc'.blocked x = true → acc'.blockMap x = st.blockMap x) ∧
        (∀ x, acc'.blocked x = false → acc'.blockMap x = []) ∧
        (∀ w ∈ l, acc'.blocked w = false) ∧
        (∀ x, x ≠ u → st.blocked x = true → acc'.blocked x = false →
          ∀ z ∈ st.blockMap x, acc'.blocked z = false)) := by
      intro l
      induction l with
      | nil =>
        intro acc hc hf hu0 hmono hbm hemp hcl
        exact ⟨fun _ _ _ _ hacc _ hstx haccx ↦ hacc _ hstx haccx,
          hc, hf, hu0, fun _ h ↦ h, hmono, hbm, hemp, by simp, hcl⟩
      | cons w tl ih =>
        intro acc hc hf hu0 hmono hbm hemp hcl
        rw [List.foldl_cons]
        have hstep :
            (∀ (P : V → Prop), P u → (∀ y, P y → ∀ z ∈ st.blockMap y, P z) →
              P w → (∀ x, st.blocked x = true → acc.blocked x = false → P x) →
              ∀ x, st.blocked x = true → (step acc w).blocked x = false → P x) ∧
            blockedCount S (step acc w) ≤ fuel ∧
            (step acc w).found = st.found ∧
            (step acc w).blocked u = false ∧
            (∀ x, (step acc w).blocked x = true → acc.blocked x = true) ∧
            (∀ x, (step acc w).blocked x = true → st.blocked x = true) ∧
            (∀ x, (step acc w).blocked x = true → (step acc w).blockMap x = st.blockMap x) ∧
            (∀ x, (step acc w).blocked x = false → (step acc w).blockMap x = []) ∧
            (step acc w).blocked w = false ∧
            (∀ x, x ≠ u → st.blocked x = true → (step acc w).blocked x = false →
              ∀ z ∈ st.blockMap x, (step acc w).blocked z = false) := by
          dsimp only [step]
          by_cases hw : acc.blocked w = true
          · rw [ite_eq_left_iff.2 (fun h ↦ absurd hw h)]
            have hs := unblock_spec S fuel w acc hc hw (fun x hx ↦ hsub x (hmono x hx)) hemp
            set a1 := unblock fuel w acc
            rcases hs with ⟨hf1, hw1, hmono1, hbm1, hemp1, hcl1, hP1⟩
            have hcnt_a1 : blockedCount S a1 ≤ blockedCount S acc := by
              unfold blockedCount
              exact Finset.card_le_card (fun x hx ↦ by
                simp only [Finset.mem_filter] at hx ⊢
                exact ⟨hx.1, hmono1 x hx.2⟩)
            refine ⟨?_, le_trans hcnt_a1 hc, hf1.trans hf, ?_, hmono1,
              fun x hx ↦ hmono x (hmono1 x hx),
              fun x hx ↦ (hbm1 x hx).trans (hbm x (hmono1 x hx)), hemp1, hw1, ?_⟩
            · intro P hPu hPcl hPw hPacc x hstx ha1x
              cases hax : acc.blocked x with
              | false => exact hPacc x hstx hax
              | true =>
                refine hP1 P hPw ?_ x hax ha1x
                intro y hPy z hz
                cases hay : acc.blocked y with
                | false => simp [hemp y hay] at hz
                | true =>
                  rw [hbm y hay] at hz
                  exact hPcl y hPy z hz
            · cases hbu : a1.blocked u with
              | false => rfl
              | true =>
                have := hmono1 u hbu
                simp [hu0] at this
            · intro x hxu hstx ha1x z hz
              cases hax : acc.blocked x with
              | false =>
                have haz : acc.blocked z = false := hcl x hxu hstx hax z hz
                cases h1z : a1.blocked z with
                | false => rfl
                | true =>
                  have := hmono1 z h1z
                  simp [haz] at this
              | true =>
                have hz' : z ∈ acc.blockMap x := by rwa [hbm x hax]
                exact hcl1 x hax ha1x z hz'
          · have hw_f : acc.blocked w = false := Bool.eq_false_iff.2 hw
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hw)]
            exact ⟨fun _ _ _ _ hPacc x hstx hax ↦ hPacc x hstx hax,
              hc, hf, hu0, fun _ h ↦ h, hmono, hbm, hemp, hw_f, hcl⟩
        rcases hstep with ⟨hPstep, hc1, hf1, hu1, hmono_acc, hmono1, hbm1, hemp1, hw1, hcl1⟩
        have hih := ih (step acc w) hc1 hf1 hu1 hmono1 hbm1 hemp1 hcl1
        rcases hih with ⟨hPih, hc2, hf2, hu2, hmono2, hmono_st2, hbm2, hemp2, htl2, hcl2⟩
        refine ⟨?_, hc2, hf2, hu2, fun x hx ↦ hmono_acc x (hmono2 x hx), hmono_st2, hbm2, hemp2,
          ?_, hcl2⟩
        · intro P hPu hPcl hPl hPacc
          exact hPih P hPu hPcl (fun y hy ↦ hPl y (List.mem_cons_of_mem w hy))
            (hPstep P hPu hPcl (hPl w List.mem_cons_self) hPacc)
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | htl
          · cases hby : (tl.foldl step (step acc y)).blocked y with
            | false => rfl
            | true =>
              have := hmono2 y hby
              simp [hw1] at this
          · exact htl2 y htl
    have hinit_mono : ∀ x, st1.blocked x = true → st.blocked x = true := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; simp [st1] at hx
      · simpa [st1, Function.update_of_ne hxu] using hx
    have hinit_bm : ∀ x, st1.blocked x = true → st1.blockMap x = st.blockMap x := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; simp [st1] at hx
      · simp [st1, Function.update_of_ne hxu]
    have hinit_emp : ∀ x, st1.blocked x = false → st1.blockMap x = [] := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; simp [st1]
      · simp only [st1, Function.update_of_ne hxu] at hx ⊢
        exact hbm_emp x hx
    have hinit_cl : ∀ x, x ≠ u → st.blocked x = true → st1.blocked x = false →
        ∀ z ∈ st.blockMap x, st1.blocked z = false := by
      intro x hxu hstx hst1x
      simp [st1, Function.update_of_ne hxu, hstx] at hst1x
    obtain ⟨hPfold, _, hf, hu_f, _, hmono, hbm, hemp, hws_f, hcl⟩ :=
      hfold ws st1 hcnt1 rfl (by simp [st1]) hinit_mono hinit_bm hinit_emp hinit_cl
    refine ⟨hf, hu_f, hmono, hbm, hemp, ?_, ?_⟩
    · intro x hstx hst'x w hw
      by_cases hxu : x = u
      · subst hxu; exact hws_f w hw
      · exact hcl x hxu hstx hst'x w hw
    · intro P hPu hPcl x hstx hst'x
      refine hPfold P hPu hPcl (fun w hw ↦ hPcl u hPu w hw) ?_ x hstx hst'x
      intro y hsty hst1y
      by_cases hyu : y = u
      · exact hyu ▸ hPu
      · simp [st1, Function.update_of_ne hyu, hsty] at hst1y

/-- Johnson's blocking invariant relative to vertex set `S` and active stack `stk` (top-first). -/
private structure JohnsonInv (adj : V → List V) (start : V) (S : Finset V) (stk : List V)
    (st : JohnsonState V) : Prop where
  stk_blocked : ∀ x ∈ stk, st.blocked x = true
  blocked_subset : ∀ x, st.blocked x = true → x ∈ S
  unblocked_empty : ∀ u, st.blocked u = false → st.blockMap u = []
  off_stack_dead : ∀ u, st.blocked u = true → u ∉ stk →
    ∀ w ∈ adj u, w ≠ start ∧ st.blocked w = true ∧ u ∈ st.blockMap w

omit [DecidableEq V] in
/-- Dead-end consequence of `JohnsonInv`: no directed chain from an off-stack blocked vertex
can reach `start` without intersecting `stk`. -/
private theorem not_chain_to_start_of_blocked {adj : V → List V} {start : V} {S : Finset V}
    {stk : List V} {st : JohnsonState V} (hinv : JohnsonInv adj start S stk st) :
    ∀ (p : List V) (u : V),
      st.blocked u = true →
      (∀ x ∈ u :: p, x ∉ stk) →
      ¬ ((u :: p) ++ [start]).IsChain (Edge adj)
  | [], u, hbu, hdisj, hch => by
    have hu_not : u ∉ stk := hdisj u List.mem_cons_self
    have hadj : Edge adj u start := by simpa [List.isChain_pair] using hch
    exact (hinv.off_stack_dead u hbu hu_not start hadj).1 rfl
  | w :: rest, u, hbu, hdisj, hch => by
    have hu_not : u ∉ stk := hdisj u List.mem_cons_self
    have hsplit : Edge adj u w ∧ ((w :: rest) ++ [start]).IsChain (Edge adj) := by
      rw [List.cons_append, List.cons_append] at hch
      exact ⟨(List.isChain_cons_cons.1 hch).1, (List.isChain_cons_cons.1 hch).2⟩
    have hbw : st.blocked w = true := (hinv.off_stack_dead u hbu hu_not w hsplit.1).2.1
    exact not_chain_to_start_of_blocked hinv rest w hbw
      (fun x hx ↦ hdisj x (List.mem_cons_of_mem u hx)) hsplit.2

/-- Adding `v` to `blockMap w` for `w ∈ l` preserves `blocked`, `found`, and grows `blockMap`. -/
private theorem addBlockMap_fold_spec (v : V) :
    ∀ (l : List V) (st : JohnsonState V),
      let st' := l.foldl (fun acc w ↦
        if v ∈ acc.blockMap w then acc
        else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) st
      st'.blocked = st.blocked ∧
      st'.found = st.found ∧
      (∀ w x, x ∈ st.blockMap w → x ∈ st'.blockMap w) ∧
      (∀ w x, x ∈ st'.blockMap w → x ∈ st.blockMap w ∨ (w ∈ l ∧ x = v)) ∧
      (∀ w ∈ l, v ∈ st'.blockMap w)
  | [], st => ⟨rfl, rfl, fun _ _ h ↦ h, fun _ _ h ↦ Or.inl h, by simp⟩
  | w :: tl, st => by
    rw [List.foldl_cons]
    let st1 : JohnsonState V :=
      if v ∈ st.blockMap w then st
      else { st with blockMap := Function.update st.blockMap w (v :: st.blockMap w) }
    have h1 : st1.blocked = st.blocked ∧ st1.found = st.found ∧
        (∀ y x, x ∈ st.blockMap y → x ∈ st1.blockMap y) ∧
        (∀ y x, x ∈ st1.blockMap y → x ∈ st.blockMap y ∨ (y = w ∧ x = v)) ∧
        v ∈ st1.blockMap w := by
      dsimp only [st1]
      split_ifs with hv
      · exact ⟨rfl, rfl, fun _ _ h ↦ h, fun _ _ h ↦ Or.inl h, hv⟩
      · refine ⟨rfl, rfl, ?_, ?_, by simp⟩
        · intro y x hx
          by_cases hyw : y = w
          · subst hyw; simp [hx]
          · simp [Function.update_of_ne hyw, hx]
        · intro y x hx
          by_cases hyw : y = w
          · subst hyw
            simp only [Function.update_self, List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact Or.inr ⟨rfl, rfl⟩
            · exact Or.inl hmem
          · simp only [Function.update_of_ne hyw] at hx
            exact Or.inl hx
    obtain ⟨hb, hf, hmono, hback, htl⟩ := addBlockMap_fold_spec v tl st1
    refine ⟨hb.trans h1.1, hf.trans h1.2.1,
      fun y x hx ↦ hmono y x (h1.2.2.1 y x hx), ?_, ?_⟩
    · intro y x hx
      rcases hback y x hx with hx1 | ⟨hy_tl, rfl⟩
      · rcases h1.2.2.2.1 y x hx1 with hxs | ⟨rfl, rfl⟩
        · exact Or.inl hxs
        · exact Or.inr ⟨List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨List.mem_cons_of_mem w hy_tl, rfl⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact hmono y v h1.2.2.2.2
      · exact htl y hmem

omit [DecidableEq V] in
private theorem length_lt_card_of_subset {S : Finset V} {stk : List V} {v : V}
    (hnd : stk.Nodup) (hv : v ∉ stk) (hvS : v ∈ S) (hsub : ∀ x ∈ stk, x ∈ S) :
    stk.length < S.card := by
  classical
  have hnd' : (v :: stk).Nodup := List.nodup_cons.2 ⟨hv, hnd⟩
  have hle : (v :: stk).toFinset.card ≤ S.card := Finset.card_le_card (fun x hx ↦ by
    rw [List.mem_toFinset] at hx
    rcases List.mem_cons.1 hx with rfl | hxs
    · exact hvS
    · exact hsub x hxs)
  rw [List.toFinset_card_of_nodup hnd', List.length_cons] at hle
  omega

/-- Main inductive specification of repaired `circuitSearch` on a finite vertex subset `S`. -/
private theorem circuitSearch_spec {adj : V → List V} (S : Finset V)
    (hadj_nd : ∀ u, (adj u).Nodup) (hadj_sub : ∀ u w, w ∈ adj u → w ∈ S)
    (start : V) (maxLen nVerts : ℕ) (hnV : S.card ≤ nVerts) :
    ∀ (fuel : ℕ) (stk : List V) (v : V) (st : JohnsonState V),
      stk.Nodup →
      v ∉ stk →
      v ∈ S →
      (∀ x ∈ stk, x ∈ S) →
      (stk = [] → v = start) →
      (stk ≠ [] → start ∈ stk) →
      stk.length < maxLen →
      S.card - stk.length ≤ fuel →
      st.blocked v = false →
      JohnsonInv adj start S stk st →
      let res := circuitSearch adj start maxLen nVerts fuel stk v st
      JohnsonInv adj start S stk res.2 ∧
      (∀ x, st.blocked x = true → res.2.blocked x = true) ∧
      (∀ y z, z ∈ res.2.blockMap y → z ∈ st.blockMap y ∨ st.blocked z = false) ∧
      (res.1 = false → res.2.blocked v = true) ∧
      (∃ newFound : List (List V),
        res.2.found = newFound ++ st.found ∧
        newFound.Nodup ∧
        (∀ c ∈ newFound,
          ∃ rest : List V, c = stk.reverse ++ (v :: rest) ∧
            (v :: rest).Nodup ∧
            (∀ x ∈ v :: rest, x ∉ stk) ∧
            ((v :: rest) ++ [start]).IsChain (Edge adj) ∧
            c.length ≤ maxLen) ∧
        (∀ rest : List V,
          (v :: rest).Nodup →
          (∀ x ∈ v :: rest, x ∉ stk) →
          ((v :: rest) ++ [start]).IsChain (Edge adj) →
          stk.length + (v :: rest).length ≤ maxLen →
          stk.reverse ++ (v :: rest) ∈ newFound))
  | 0, stk, v, st, hnd, hv_not, hvS, hstkS, _, _, _, hfuel, _, _ => by
    have hlt := length_lt_card_of_subset hnd hv_not hvS hstkS
    omega
  | fuel + 1, stk, v, st, hnd, hv_not, hvS, hstkS, hstart_nil, hstart_ne, hmax, hfuel, hbv,
      hinv => by
    dsimp only [circuitSearch]
    set stk' := v :: stk
    have hnd' : stk'.Nodup := List.nodup_cons.2 ⟨hv_not, hnd⟩
    have hstkS' : ∀ x ∈ stk', x ∈ S := fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | h
      · exact hvS
      · exact hstkS x h
    have hstart_in' : start ∈ stk' := by
      cases hstk : stk with
      | nil => simp [stk', hstart_nil hstk]
      | cons a as => exact List.mem_cons_of_mem v (hstart_ne (by simp [hstk]))
    set st0 : JohnsonState V := { st with blocked := Function.update st.blocked v true }
    have hinv0 : JohnsonInv adj start S stk' st0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hxstk
        · simp [st0]
        · have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hxstk)
          simp [st0, Function.update_of_ne hxv, hinv.stk_blocked x hxstk]
      · intro x hx
        by_cases hxv : x = v
        · exact hxv ▸ hvS
        · simp only [st0, Function.update_of_ne hxv] at hx
          exact hinv.blocked_subset x hx
      · intro u hu
        by_cases huv : u = v
        · subst huv; simp [st0] at hu
        · simp only [st0, Function.update_of_ne huv] at hu ⊢
          exact hinv.unblocked_empty u hu
      · intro u hbu hu_not w hw
        have huv : u ≠ v := fun h ↦ hu_not (h ▸ List.mem_cons_self)
        have hu_stk : u ∉ stk := fun h ↦ hu_not (List.mem_cons_of_mem v h)
        have hbu_st : st.blocked u = true := by
          simpa [st0, Function.update_of_ne huv] using hbu
        obtain ⟨hne, hbw, hbm⟩ := hinv.off_stack_dead u hbu_st hu_stk w hw
        refine ⟨hne, ?_, hbm⟩
        by_cases hwv : w = v
        · subst hwv; simp [st0]
        · simp [st0, Function.update_of_ne hwv, hbw]
    let stepFn : Bool × JohnsonState V → V → Bool × JohnsonState V := fun acc w ↦
      if w = start then
        (true, { acc.2 with found := stk'.reverse :: acc.2.found })
      else if stk'.length < maxLen then
        if !acc.2.blocked w then
          let r := circuitSearch adj start maxLen nVerts fuel stk' w acc.2
          (acc.1 || r.1, r.2)
        else acc
      else
        (true, acc.2)
    let LoopInv (done : List V) (acc : Bool × JohnsonState V) : Prop :=
      JohnsonInv adj start S stk' acc.2 ∧
      (∀ x, st.blocked x = true → acc.2.blocked x = true) ∧
      (∀ y z, z ∈ acc.2.blockMap y → z ∈ st.blockMap y ∨ st.blocked z = false) ∧
      (acc.1 = false → ∀ w ∈ done, w ≠ start ∧ acc.2.blocked w = true) ∧
      ∃ newF : List (List V),
        acc.2.found = newF ++ st0.found ∧
        newF.Nodup ∧
        (∀ c ∈ newF,
          (c = stk'.reverse ∧ start ∈ done) ∨
          (∃ w ∈ done, w ≠ start ∧ ∃ rest' : List V,
            c = stk'.reverse ++ (w :: rest') ∧
            (w :: rest').Nodup ∧
            (∀ x ∈ w :: rest', x ∉ stk') ∧
            ((w :: rest') ++ [start]).IsChain (Edge adj) ∧
            c.length ≤ maxLen)) ∧
        (start ∈ done → stk'.reverse ∈ newF) ∧
        (∀ w ∈ done, w ≠ start → ∀ rest' : List V,
          (w :: rest').Nodup →
          (∀ x ∈ w :: rest', x ∉ stk') →
          ((w :: rest') ++ [start]).IsChain (Edge adj) →
          stk'.length + (w :: rest').length ≤ maxLen →
          stk'.reverse ++ (w :: rest') ∈ newF)
    have hloop_init : LoopInv [] (false, st0) := by
      refine ⟨hinv0, ?_, fun _ _ h ↦ Or.inl h, fun _ _ h ↦ absurd h List.not_mem_nil,
        [], rfl, List.nodup_nil, by simp, by simp, by simp⟩
      intro x hx
      by_cases hxv : x = v
      · subst hxv; simp [st0]
      · simp [st0, Function.update_of_ne hxv, hx]
    have hloop_step : ∀ (done : List V) (w : V) (acc : Bool × JohnsonState V),
        w ∈ adj v → w ∉ done → LoopInv done acc → LoopInv (w :: done) (stepFn acc w) := by
      intro done w acc hw_adj hw_not hL
      rcases hL with ⟨hacc_inv, hframe_b, hframe_bm, hfalse_inv,
        ⟨newF, hfound_eq, hndF, hsoundF, hstartF, hcompF⟩⟩
      dsimp only [stepFn]
      by_cases hws : w = start
      · rw [ite_eq_left_iff.2 (fun h ↦ absurd hws h)]
        refine ⟨⟨hacc_inv.stk_blocked, hacc_inv.blocked_subset, hacc_inv.unblocked_empty,
            hacc_inv.off_stack_dead⟩, hframe_b, hframe_bm, fun h ↦ by simp at h,
          stk'.reverse :: newF, by simp [hfound_eq], ?_, ?_, ?_, ?_⟩
        · refine List.nodup_cons.2 ⟨?_, hndF⟩
          intro hmem
          rcases hsoundF _ hmem with ⟨_, hs_in⟩ | ⟨u, _, _, rest', heq, _, _, _, _⟩
          · exact hw_not (hws ▸ hs_in)
          · have hlen := congrArg List.length heq
            simp at hlen
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hcF
          · exact Or.inl ⟨rfl, hws ▸ List.mem_cons_self⟩
          · rcases hsoundF c hcF with ⟨heq, hsd⟩ | ⟨u, hu, hus, rest', hrest⟩
            · exact Or.inl ⟨heq, List.mem_cons_of_mem w hsd⟩
            · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hus, rest', hrest⟩
        · intro _; exact List.mem_cons_self
        · intro u hu hus rest' hnd_r hdisj_r hch_r hlen_r
          rcases List.mem_cons.1 hu with rfl | hud
          · exact absurd hws hus
          · exact List.mem_cons_of_mem _ (hcompF u hud hus rest' hnd_r hdisj_r hch_r hlen_r)
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hws)]
        by_cases hlt_len : stk'.length < maxLen
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt_len h)]
          by_cases hbw : acc.2.blocked w = false
          · have hnotb : (!acc.2.blocked w) = true := by simp [hbw]
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hnotb h)]
            have hw_not_stk' : w ∉ stk' := fun h ↦ by
              have := hacc_inv.stk_blocked w h
              simp [hbw] at this
            have hfuel' : S.card - stk'.length ≤ fuel := by
              simp only [stk', List.length_cons]
              omega
            have hrec := circuitSearch_spec S hadj_nd hadj_sub start maxLen nVerts hnV fuel stk' w
              acc.2 hnd' hw_not_stk' (hadj_sub v w hw_adj) hstkS' (fun h ↦ by simp [stk'] at h)
              (fun _ ↦ hstart_in') hlt_len hfuel' hbw hacc_inv
            set r := circuitSearch adj start maxLen nVerts fuel stk' w acc.2
            rcases hrec with ⟨hr_inv, hr_fb, hr_fbm, hr_false,
              ⟨newR, hr_found, hndR, hsoundR, hcompR⟩⟩
            refine ⟨hr_inv, fun x hx ↦ hr_fb x (hframe_b x hx), ?_, ?_,
              newR ++ newF, by rw [hr_found, hfound_eq, List.append_assoc], ?_, ?_, ?_, ?_⟩
            · intro y z hz
              rcases hr_fbm y z hz with hacc_z | hacc_f
              · exact hframe_bm y z hacc_z
              · right
                cases hstz : st.blocked z with
                | false => rfl
                | true =>
                  have := hframe_b z hstz
                  simp [hacc_f] at this
            · intro hor u hu
              have hacc1 : acc.1 = false := by cases h : acc.1 <;> simp [h] at hor ⊢
              have hr1 : r.1 = false := by cases h : r.1 <;> simp [h, hacc1] at hor ⊢
              rcases List.mem_cons.1 hu with rfl | hud
              · exact ⟨hws, hr_false hr1⟩
              · have hdu := hfalse_inv hacc1 u hud
                exact ⟨hdu.1, hr_fb u hdu.2⟩
            · refine List.nodup_append.2 ⟨hndR, hndF, fun a ha b hb hab ↦ ?_⟩
              subst hab
              obtain ⟨restR, ha_eq, _, _, _, _⟩ := hsoundR a ha
              rcases hsoundF a hb with ⟨hb_eq, _⟩ | ⟨u, hu_done, _, restF, hb_eq, _, _, _, _⟩
              · have hlen := congrArg List.length (ha_eq.symm.trans hb_eq)
                simp at hlen
              · have htail := List.append_cancel_left (ha_eq.symm.trans hb_eq)
                have hwu : w = u := (List.cons.inj htail).1
                exact hw_not (hwu ▸ hu_done)
            · intro c hc
              rcases List.mem_append.1 hc with hcR | hcF
              · obtain ⟨rest', h1, h2, h3, h4, h5⟩ := hsoundR c hcR
                exact Or.inr ⟨w, List.mem_cons_self, hws, rest', h1, h2, h3, h4, h5⟩
              · rcases hsoundF c hcF with ⟨heq, hsd⟩ | ⟨u, hu, hus, rest', hrest⟩
                · exact Or.inl ⟨heq, List.mem_cons_of_mem w hsd⟩
                · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hus, rest', hrest⟩
            · intro hs
              rcases List.mem_cons.1 hs with hsw | hsd
              · exact absurd hsw.symm hws
              · exact List.mem_append_right _ (hstartF hsd)
            · intro u hu hus rest' hnd_r hdisj_r hch_r hlen_r
              rcases List.mem_cons.1 hu with rfl | hud
              · exact List.mem_append_left _ (hcompR rest' hnd_r hdisj_r hch_r hlen_r)
              · exact List.mem_append_right _ (hcompF u hud hus rest' hnd_r hdisj_r hch_r hlen_r)
          · have hbw_t : acc.2.blocked w = true := Bool.eq_true_of_not_eq_false hbw
            have hnotb : (!acc.2.blocked w) = false := by simp [hbw_t]
            rw [ite_eq_right_iff.2 (fun h ↦ by simp [hnotb] at h)]
            refine ⟨hacc_inv, hframe_b, hframe_bm, ?_, newF, hfound_eq, hndF, ?_, ?_, ?_⟩
            · intro hacc1 u hu
              rcases List.mem_cons.1 hu with rfl | hud
              · exact ⟨hws, hbw_t⟩
              · exact hfalse_inv hacc1 u hud
            · intro c hc
              rcases hsoundF c hc with ⟨heq, hsd⟩ | ⟨u, hu, hus, rest', hrest⟩
              · exact Or.inl ⟨heq, List.mem_cons_of_mem w hsd⟩
              · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hus, rest', hrest⟩
            · intro hs
              rcases List.mem_cons.1 hs with hsw | hsd
              · exact absurd hsw.symm hws
              · exact hstartF hsd
            · intro u hu hus rest' hnd_r hdisj_r hch_r hlen_r
              rcases List.mem_cons.1 hu with rfl | hud
              · exact absurd hch_r (not_chain_to_start_of_blocked hacc_inv rest' u hbw_t hdisj_r)
              · exact hcompF u hud hus rest' hnd_r hdisj_r hch_r hlen_r
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt_len)]
          refine ⟨hacc_inv, hframe_b, hframe_bm, fun h ↦ by simp at h,
            newF, hfound_eq, hndF, ?_, ?_, ?_⟩
          · intro c hc
            rcases hsoundF c hc with ⟨heq, hsd⟩ | ⟨u, hu, hus, rest', hrest⟩
            · exact Or.inl ⟨heq, List.mem_cons_of_mem w hsd⟩
            · exact Or.inr ⟨u, List.mem_cons_of_mem w hu, hus, rest', hrest⟩
          · intro hs
            rcases List.mem_cons.1 hs with hsw | hsd
            · exact absurd hsw.symm hws
            · exact hstartF hsd
          · intro u hu hus rest' hnd_r hdisj_r hch_r hlen_r
            rcases List.mem_cons.1 hu with rfl | hud
            · simp only [List.length_cons] at hlen_r
              omega
            · exact hcompF u hud hus rest' hnd_r hdisj_r hch_r hlen_r
    have hfold : ∀ (rem done : List V) (acc : Bool × JohnsonState V),
        rem.Nodup → (∀ x ∈ rem, x ∈ adj v) → (∀ x ∈ rem, x ∉ done) → LoopInv done acc →
        LoopInv (rem.reverse ++ done) (rem.foldl stepFn acc) := by
      intro rem
      induction rem with
      | nil => intro done acc _ _ _ hL; simpa using hL
      | cons w ws ih =>
        intro done acc hnd_rem hsub_rem hdisj hL
        rcases List.nodup_cons.1 hnd_rem with ⟨hw_ws, hws_nd⟩
        rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        refine ih (w :: done) (stepFn acc w) hws_nd
          (fun x hx ↦ hsub_rem x (List.mem_cons_of_mem w hx)) ?_
          (hloop_step done w acc (hsub_rem w List.mem_cons_self)
            (hdisj w List.mem_cons_self) hL)
        intro x hx hxmem
        rcases List.mem_cons.1 hxmem with rfl | hxd
        · exact hw_ws hx
        · exact hdisj x (List.mem_cons_of_mem w hx) hxd
    have hL1 := hfold (adj v) [] (false, st0) (hadj_nd v) (fun _ h ↦ h) (by simp) hloop_init
    set p1 := (adj v).foldl stepFn (false, st0)
    rcases hL1 with ⟨hinv1, hfb1, hfbm1, hfalse1,
      ⟨newF, hfound1, hndF1, hsoundF1, hstartF1, hcompF1⟩⟩
    have hsound_final : ∀ c ∈ newF,
        ∃ rest : List V, c = stk.reverse ++ (v :: rest) ∧
          (v :: rest).Nodup ∧
          (∀ x ∈ v :: rest, x ∉ stk) ∧
          ((v :: rest) ++ [start]).IsChain (Edge adj) ∧
          c.length ≤ maxLen := by
      intro c hc
      rcases hsoundF1 c hc with ⟨rfl, hs_in⟩ | ⟨w, hw_in, hws, rest', hc_eq, hnd_r, hdisj_r,
        hch_r, hlen_r⟩
      · have hv_start : Edge adj v start := by simpa [Edge] using hs_in
        refine ⟨[], by simp [stk'], List.nodup_singleton v,
          fun x hx ↦ by rcases List.mem_singleton.1 hx with rfl; exact hv_not,
          by simpa [List.isChain_pair] using hv_start, ?_⟩
        simp only [stk', List.length_reverse, List.length_cons]
        omega
      · have hvw : Edge adj v w := by simpa [Edge] using hw_in
        have hv_not_r : v ∉ w :: rest' := fun h ↦ hdisj_r v h List.mem_cons_self
        refine ⟨w :: rest', by simpa [stk', List.append_assoc] using hc_eq,
          List.nodup_cons.2 ⟨hv_not_r, hnd_r⟩, ?_, ?_, hlen_r⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hxr
          · exact hv_not
          · exact fun h ↦ hdisj_r x hxr (List.mem_cons_of_mem v h)
        · rw [List.cons_append, List.cons_append]
          exact List.isChain_cons_cons.2 ⟨hvw, by simpa using hch_r⟩
    have hcomp_final : ∀ rest : List V,
        (v :: rest).Nodup →
        (∀ x ∈ v :: rest, x ∉ stk) →
        ((v :: rest) ++ [start]).IsChain (Edge adj) →
        stk.length + (v :: rest).length ≤ maxLen →
        stk.reverse ++ (v :: rest) ∈ newF := by
      intro rest hnd_vr hdisj_vr hch_vr hlen_vr
      cases rest with
      | nil =>
        have hvs : start ∈ adj v := by simpa [List.isChain_pair, Edge] using hch_vr
        have hmem := hstartF1 (by simp [hvs])
        simpa [stk'] using hmem
      | cons w rest' =>
        rcases List.nodup_cons.1 hnd_vr with ⟨hv_not_r, hnd_r⟩
        have hsplit : Edge adj v w ∧ ((w :: rest') ++ [start]).IsChain (Edge adj) := by
          rw [List.cons_append, List.cons_append] at hch_vr
          exact ⟨(List.isChain_cons_cons.1 hch_vr).1, (List.isChain_cons_cons.1 hch_vr).2⟩
        have hw_not_stk' : ∀ x ∈ w :: rest', x ∉ stk' := by
          intro x hx hxs
          rcases List.mem_cons.1 hxs with rfl | hxstk
          · exact hv_not_r hx
          · exact hdisj_vr x (List.mem_cons_of_mem v hx) hxstk
        have hws : w ≠ start := fun h ↦ hw_not_stk' w List.mem_cons_self (h ▸ hstart_in')
        have hlen' : stk'.length + (w :: rest').length ≤ maxLen := by
          simp only [stk', List.length_cons] at hlen_vr ⊢
          omega
        have hmem := hcompF1 w (by simpa [Edge] using hsplit.1) hws rest' hnd_r hw_not_stk'
          hsplit.2 hlen'
        simpa [stk', List.append_assoc] using hmem
    cases hp1 : p1.1 with
    | true =>
      simp only [↓reduceIte]
      have hbv1 : p1.2.blocked v = true := hinv1.stk_blocked v List.mem_cons_self
      have hfuel_u : blockedCount S p1.2 ≤ nVerts :=
        le_trans (blockedCount_le_card S p1.2) hnV
      obtain ⟨hufound, huv_f, humono, hubm, huemp, hucl, huP⟩ :=
        unblock_spec S nVerts v p1.2 hfuel_u hbv1 hinv1.blocked_subset hinv1.unblocked_empty
      set st2 := unblock nVerts v p1.2
      have hPclosed : ∀ y, st.blocked y = false → ∀ z ∈ p1.2.blockMap y, st.blocked z = false := by
        intro y hy z hz
        rcases hfbm1 y z hz with hst_z | hst_f
        · simp [hinv.unblocked_empty y hy] at hst_z
        · exact hst_f
      have hframe_b2 : ∀ x, st.blocked x = true → st2.blocked x = true := by
        intro x hstx
        cases hx2 : st2.blocked x with
        | true => rfl
        | false =>
          have hfalse := huP (fun y ↦ st.blocked y = false) hbv hPclosed x (hfb1 x hstx) hx2
          simp [hstx] at hfalse
      have hframe_bm2 : ∀ y z, z ∈ st2.blockMap y → z ∈ st.blockMap y ∨ st.blocked z = false := by
        intro y z hz
        cases hy2 : st2.blocked y with
        | false => simp [huemp y hy2] at hz
        | true =>
          rw [hubm y hy2] at hz
          exact hfbm1 y z hz
      have hinv2 : JohnsonInv adj start S stk st2 := by
        refine ⟨fun x hx ↦ hframe_b2 x (hinv.stk_blocked x hx),
          fun x hx ↦ hinv1.blocked_subset x (humono x hx), huemp, ?_⟩
        intro u hbu hu_not w hw
        have huv : u ≠ v := fun h ↦ by subst h; simp [huv_f] at hbu
        have hu_not' : u ∉ stk' := fun h ↦ by
          rcases List.mem_cons.1 h with rfl | hx
          · exact huv rfl
          · exact hu_not hx
        have hbu1 : p1.2.blocked u = true := humono u hbu
        obtain ⟨hws, hbw1, hubm1⟩ := hinv1.off_stack_dead u hbu1 hu_not' w hw
        have hbw2 : st2.blocked w = true := by
          cases hw2 : st2.blocked w with
          | true => rfl
          | false =>
            have hu2 := hucl w hbw1 hw2 u hubm1
            simp [hbu] at hu2
        exact ⟨hws, hbw2, by rwa [hubm w hbw2]⟩
      refine ⟨hinv2, hframe_b2, hframe_bm2, fun h ↦ by simp at h, newF,
        by rw [hufound, hfound1], hndF1, hsound_final, hcomp_final⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hb_add, hf_add, hbm_mono, hbm_back, hbm_add⟩ := addBlockMap_fold_spec v (adj v) p1.2
      have hdone1 := hfalse1 hp1
      set st2 := (adj v).foldl (fun acc w ↦
        if v ∈ acc.blockMap w then acc
        else { acc with blockMap := Function.update acc.blockMap w (v :: acc.blockMap w) }) p1.2
      have hinv2 : JohnsonInv adj start S stk st2 := by
        refine ⟨fun x hx ↦ by rw [hb_add]; exact hinv1.stk_blocked x (List.mem_cons_of_mem v hx),
          fun x hx ↦ hinv1.blocked_subset x (by rwa [hb_add] at hx), ?_, ?_⟩
        · intro u hu
          rw [hb_add] at hu
          have hu_emp1 : p1.2.blockMap u = [] := hinv1.unblocked_empty u hu
          have hnot_adj : u ∉ adj v := fun hadj ↦ by
            have hbw := (hdone1 u (by simp [hadj])).2
            simp [hu] at hbw
          cases hbm2 : st2.blockMap u with
          | nil => rfl
          | cons z zs =>
            have hz : z ∈ st2.blockMap u := by rw [hbm2]; exact List.mem_cons_self
            rcases hbm_back u z hz with hz1 | ⟨hu_adj, _⟩
            · simp [hu_emp1] at hz1
            · exact absurd hu_adj hnot_adj
        · intro u hbu hu_not w hw
          rw [hb_add] at hbu
          by_cases huv : u = v
          · subst huv
            have hdw := hdone1 w (by simp [hw])
            exact ⟨hdw.1, by rw [hb_add]; exact hdw.2, hbm_add w hw⟩
          · have hu_not' : u ∉ stk' := fun h ↦ by
              rcases List.mem_cons.1 h with rfl | hx
              · exact huv rfl
              · exact hu_not hx
            obtain ⟨h1, h2, h3⟩ := hinv1.off_stack_dead u hbu hu_not' w hw
            exact ⟨h1, by rw [hb_add]; exact h2, hbm_mono w u h3⟩
      have hframe_bm2 : ∀ y z, z ∈ st2.blockMap y → z ∈ st.blockMap y ∨ st.blocked z = false := by
        intro y z hz
        rcases hbm_back y z hz with hz1 | ⟨_, rfl⟩
        · exact hfbm1 y z hz1
        · exact Or.inr hbv
      refine ⟨hinv2, fun x hx ↦ by rw [hb_add]; exact hfb1 x hx, hframe_bm2,
        fun _ ↦ by rw [hb_add]; exact hinv1.stk_blocked v List.mem_cons_self,
        newF, by rw [hf_add, hfound1], hndF1, hsound_final, hcomp_final⟩

/-- Helper: a nonempty chain `((a :: tl) ++ [s])` in `Edge (digraphAdjListGe G vs' s)` is
equivalent to a `G.Adj` chain whose elements after `a` (including `s`) lie in `vs'` with `s ≤ x`. -/
private theorem isChain_digraphAdjListGe_cons_iff {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] {vs' : List V} {s : V} :
    ∀ (tl : List V) (a : V),
      ((a :: tl) ++ [s]).IsChain (Edge (digraphAdjListGe G vs' s)) ↔
        ((a :: tl) ++ [s]).IsChain G.Adj ∧
        (∀ x ∈ tl ++ [s], x ∈ vs' ∧ s ≤ x)
  | [], a => by
    simp only [List.cons_append, List.nil_append, List.isChain_pair, Edge, digraphAdjListGe,
      List.mem_filter, mem_digraphAdjList_iff, decide_eq_true_eq, List.mem_singleton,
      forall_eq]
    tauto
  | b :: rest, a => by
    change (a :: b :: (rest ++ [s])).IsChain (Edge (digraphAdjListGe G vs' s)) ↔
      (a :: b :: (rest ++ [s])).IsChain G.Adj ∧ ∀ x ∈ b :: (rest ++ [s]), x ∈ vs' ∧ s ≤ x
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    change Edge (digraphAdjListGe G vs' s) a b ∧
        ((b :: rest) ++ [s]).IsChain (Edge (digraphAdjListGe G vs' s)) ↔
      (G.Adj a b ∧ ((b :: rest) ++ [s]).IsChain G.Adj) ∧
        ∀ x ∈ b :: (rest ++ [s]), x ∈ vs' ∧ s ≤ x
    rw [isChain_digraphAdjListGe_cons_iff G rest b]
    simp only [Edge, digraphAdjListGe, List.mem_filter, mem_digraphAdjList_iff,
      decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto

/-- **Soundness, duplicate-freedom, and completeness of `johnsonCircuitsBound`**:
for any finite vertex list `vs` and length bound `maxLen` (`main.tex:247-309`),
`johnsonCircuitsBound G vs maxLen` produces a duplicate-free list containing every canonical
elementary circuit `[s, v₂, ..., vₖ]` with vertices in `vs` and length `≤ maxLen`. -/
theorem johnsonCircuitsBound_spec {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) :
    (johnsonCircuitsBound G vs maxLen).Nodup ∧
    (∀ l ∈ johnsonCircuitsBound G vs maxLen,
      ∃ (s : V) (rest : List V),
        l = s :: rest ∧
        (s :: rest).Nodup ∧
        (∀ v ∈ s :: rest, v ∈ vs ∧ s ≤ v) ∧
        ((s :: rest) ++ [s]).IsChain G.Adj ∧
        (s :: rest).length ≤ maxLen) ∧
    (∀ (s : V) (rest : List V),
      (s :: rest).Nodup →
      (∀ v ∈ s :: rest, v ∈ vs ∧ s ≤ v) →
      ((s :: rest) ++ [s]).IsChain G.Adj →
      (s :: rest).length ≤ maxLen →
      s :: rest ∈ johnsonCircuitsBound G vs maxLen) := by
  unfold johnsonCircuitsBound
  set vs' := vs.dedup
  have hnd_vs' : vs'.Nodup := List.nodup_dedup vs
  have hmem_vs' : ∀ x, x ∈ vs' ↔ x ∈ vs := fun x ↦ List.mem_dedup
  by_cases h0 : maxLen = 0
  · subst h0
    simp only [↓reduceIte, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
      true_and]
    intro s rest _ _ _ hlen
    simp at hlen
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h h0)]
    have hpos : 0 < maxLen := Nat.pos_of_ne_zero h0
    let S : Finset V := vs'.toFinset
    have hS_card : S.card = vs'.length := List.toFinset_card_of_nodup hnd_vs'
    have hpass : ∀ s ∈ vs',
        let fnd := (circuitSearch (digraphAdjListGe G vs' s) s maxLen vs'.length vs'.length [] s
          (JohnsonState.empty V)).2.found
        fnd.Nodup ∧
        (∀ l ∈ fnd,
          ∃ rest : List V,
            l = s :: rest ∧
            (s :: rest).Nodup ∧
            (∀ v ∈ s :: rest, v ∈ vs ∧ s ≤ v) ∧
            ((s :: rest) ++ [s]).IsChain G.Adj ∧
            (s :: rest).length ≤ maxLen) ∧
        (∀ rest : List V,
          (s :: rest).Nodup →
          (∀ v ∈ s :: rest, v ∈ vs ∧ s ≤ v) →
          ((s :: rest) ++ [s]).IsChain G.Adj →
          (s :: rest).length ≤ maxLen →
          s :: rest ∈ fnd) := by
      intro s hs
      have hadj_nd : ∀ u, (digraphAdjListGe G vs' s u).Nodup := fun u ↦
        (digraphAdjList_nodup G hnd_vs' u).filter _
      have hadj_sub : ∀ u w, w ∈ digraphAdjListGe G vs' s u → w ∈ S := by
        intro u w hw
        simp only [digraphAdjListGe, List.mem_filter, mem_digraphAdjList_iff] at hw
        exact List.mem_toFinset.2 hw.1.1
      have hinv_init : JohnsonInv (digraphAdjListGe G vs' s) s S [] (JohnsonState.empty V) :=
        ⟨by simp, by simp [JohnsonState.empty], by simp [JohnsonState.empty],
          by simp [JohnsonState.empty]⟩
      have hspec := circuitSearch_spec S hadj_nd hadj_sub s maxLen vs'.length (le_of_eq hS_card)
        vs'.length [] s (JohnsonState.empty V) List.nodup_nil List.not_mem_nil
        (List.mem_toFinset.2 hs) (by simp) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) hpos
        (by rw [hS_card]; simp) rfl hinv_init
      obtain ⟨_, _, _, _, newF, hfound_eq, hndF, hsoundF, hcompF⟩ := hspec
      have heq_fnd : (circuitSearch (digraphAdjListGe G vs' s) s maxLen vs'.length vs'.length [] s
          (JohnsonState.empty V)).2.found = newF := by
        simpa [JohnsonState.empty] using hfound_eq
      rw [heq_fnd]
      refine ⟨hndF, ?_, ?_⟩
      · intro l hl
        obtain ⟨rest, hl_eq, hnd_sr, _, hch_sr, hlen_sr⟩ := hsoundF l hl
        simp only [List.reverse_nil, List.nil_append] at hl_eq
        subst hl_eq
        obtain ⟨hchG, hge_tail⟩ := (isChain_digraphAdjListGe_cons_iff G rest s).1 hch_sr
        refine ⟨rest, rfl, hnd_sr, ?_, hchG, hlen_sr⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hrest
        · exact ⟨(hmem_vs' v).1 hs, le_rfl⟩
        · have hv' := hge_tail v (List.mem_append_left _ hrest)
          exact ⟨(hmem_vs' v).1 hv'.1, hv'.2⟩
      · intro rest hnd_sr hmem_sr hch_sr hlen_sr
        have hch_ge : ((s :: rest) ++ [s]).IsChain (Edge (digraphAdjListGe G vs' s)) := by
          rw [isChain_digraphAdjListGe_cons_iff]
          refine ⟨hch_sr, ?_⟩
          intro x hx
          rcases List.mem_append.1 hx with hrest | hsing
          · have hx' := hmem_sr x (List.mem_cons_of_mem s hrest)
            exact ⟨(hmem_vs' x).2 hx'.1, hx'.2⟩
          · rcases List.mem_singleton.1 hsing with rfl
            exact ⟨hs, le_rfl⟩
        simpa using hcompF rest hnd_sr (by simp) hch_ge (by simpa using hlen_sr)
    refine ⟨?_, ?_, ?_⟩
    · -- `Nodup` of `flatMap`: each pass `s` is `Nodup` and every circuit in pass `s` has head `s`.
      rw [List.nodup_flatMap]
      refine ⟨fun s hs ↦ (hpass s hs).1, ?_⟩
      refine hnd_vs'.imp_of_mem ?_
      intro s₁ s₂ hs₁ hs₂ hne l hl₁ hl₂
      obtain ⟨r₁, heq₁, _, _, _, _⟩ := (hpass s₁ hs₁).2.1 l hl₁
      obtain ⟨r₂, heq₂, _, _, _, _⟩ := (hpass s₂ hs₂).2.1 l hl₂
      exact hne (List.cons.inj (heq₁.symm.trans heq₂)).1
    · intro l hl
      obtain ⟨s, hs, hlf⟩ := List.mem_flatMap.1 hl
      obtain ⟨rest, h1, h2, h3, h4, h5⟩ := (hpass s hs).2.1 l hlf
      exact ⟨s, rest, h1, h2, h3, h4, h5⟩
    · intro s rest hnd_sr hmem_sr hch_sr hlen_sr
      have hs : s ∈ vs' := (hmem_vs' s).2 (hmem_sr s List.mem_cons_self).1
      exact List.mem_flatMap.2 ⟨s, hs, (hpass s hs).2.2 rest hnd_sr hmem_sr hch_sr hlen_sr⟩

/-! ### Converting Johnson output to canonical `SimpleCircuit G` lists -/

/-- Repaired length-bounded Johnson elementary circuit enumerator returning canonical
`SimpleCircuit G` objects of length `≤ maxLen` with vertices in `vs` (`main.tex:247-309`). -/
noncomputable def johnsonSimpleCircuits {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) : List (SimpleCircuit G) :=
  (johnsonCircuitsBound G vs maxLen).attach.map (fun ⟨l, hl⟩ ↦
    let hspec := (johnsonCircuitsBound_spec G vs maxLen).2.1 l hl
    match hmatch : l with
    | [] =>
      False.elim (by
        rcases hspec with ⟨s, rest, heq, _⟩
        rw [hmatch] at heq
        exact absurd heq (List.cons_ne_nil _ _).symm)
    | s :: rest =>
      have hdata : (s :: rest).Nodup ∧ ((s :: rest) ++ [s]).IsChain G.Adj := by
        rcases hspec with ⟨s', rest', heq, hnd, _, hch, _⟩
        rw [hmatch] at heq
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨hnd, hch⟩
      SimpleCircuit.ofCycleList hdata.1 hdata.2)

/-- Every circuit emitted by `johnsonSimpleCircuits` corresponds to its vertex list `l ++ [s]`. -/
private theorem mem_johnsonSimpleCircuits_iff_mem_bound {V : Type*} [LinearOrder V]
    (G : Digraph V) [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) (c : SimpleCircuit G) :
    c ∈ johnsonSimpleCircuits G vs maxLen ↔
      c.vertices.dropLast ∈ johnsonCircuitsBound G vs maxLen := by
  unfold johnsonSimpleCircuits
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨l, hl⟩, _, rfl⟩
    cases l with
    | nil =>
      rcases (johnsonCircuitsBound_spec G vs maxLen).2.1 [] hl with ⟨s, rest, heq, _⟩
      exact absurd heq (List.cons_ne_nil _ _).symm
    | cons s rest =>
      dsimp only
      rw [SimpleCircuit.vertices_ofCycleList, List.dropLast_concat]
      exact hl
  · intro hmem
    have hcons := c.cons_dropLast_tail_eq_dropLast
    have hdrop := c.vertices_eq_dropLast_append_start
    refine ⟨⟨c.start :: c.vertices.dropLast.tail, by rwa [hcons]⟩, List.mem_attach _ _, ?_⟩
    dsimp only
    apply SimpleCircuit.ext_vertices
    rw [SimpleCircuit.vertices_ofCycleList, hcons, ← hdrop]

/-- **Duplicate-freedom of `johnsonSimpleCircuits`**: every canonical simple circuit of length
`≤ maxLen` inside `vs` is emitted at most once. -/
theorem johnsonSimpleCircuits_nodup {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) :
    (johnsonSimpleCircuits G vs maxLen).Nodup := by
  have hnd_bound := (johnsonCircuitsBound_spec G vs maxLen).1
  unfold johnsonSimpleCircuits
  have hnd_att : (johnsonCircuitsBound G vs maxLen).attach.Nodup :=
    List.nodup_attach.2 hnd_bound
  refine hnd_att.map_on ?_
  intro ⟨l₁, hl₁⟩ _ ⟨l₂, hl₂⟩ _ heq
  apply Subtype.ext
  have hv := congrArg SimpleCircuit.vertices heq
  cases l₁ with
  | nil =>
    rcases (johnsonCircuitsBound_spec G vs maxLen).2.1 [] hl₁ with ⟨s, rest, h, _⟩
    exact absurd h (List.cons_ne_nil _ _).symm
  | cons s₁ r₁ =>
    cases l₂ with
    | nil =>
      rcases (johnsonCircuitsBound_spec G vs maxLen).2.1 [] hl₂ with ⟨s, rest, h, _⟩
      exact absurd h (List.cons_ne_nil _ _).symm
    | cons s₂ r₂ =>
      dsimp only at hv
      rw [SimpleCircuit.vertices_ofCycleList, SimpleCircuit.vertices_ofCycleList] at hv
      have hdl := congrArg List.dropLast hv
      rw [List.dropLast_concat, List.dropLast_concat] at hdl
      exact hdl

/-- **Exact characterization (soundness & completeness) of `johnsonSimpleCircuits`**:
a simple circuit `c` is emitted by `johnsonSimpleCircuits G vs maxLen` if and only if `c` is
canonical (`c.IsCanonical`), has length `≤ maxLen`, and has all vertices in `vs`. -/
theorem johnsonSimpleCircuits_mem_iff {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) (c : SimpleCircuit G) :
    c ∈ johnsonSimpleCircuits G vs maxLen ↔
      c.IsCanonical ∧ c.length ≤ maxLen ∧ ∀ v ∈ c.vertices, v ∈ vs := by
  rw [mem_johnsonSimpleCircuits_iff_mem_bound]
  have hspec := johnsonCircuitsBound_spec G vs maxLen
  have hcons := c.cons_dropLast_tail_eq_dropLast
  have hdrop := c.vertices_eq_dropLast_append_start
  constructor
  · intro hmem
    obtain ⟨s, rest, hdl, _, hvs_le, _, hlen⟩ := hspec.2.1 _ hmem
    have hs : s = c.start := by
      rw [hdl] at hcons
      exact (List.cons.inj hcons).1.symm
    subst hs
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleCircuit.isCanonical_iff]
      intro v hv
      rw [hdrop, hdl, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | rfl
      · exact (hvs_le v h1).2
      · exact le_rfl
    · have hvl := c.length_vertices
      rw [hdrop, hdl, List.length_append, List.length_singleton] at hvl
      omega
    · intro v hv
      rw [hdrop, hdl, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | rfl
      · exact (hvs_le v h1).1
      · exact (hvs_le c.start List.mem_cons_self).1
  · rintro ⟨hcan, hlen, hverts⟩
    rw [← hcons]
    refine hspec.2.2 c.start c.vertices.dropLast.tail ?_ ?_ ?_ ?_
    · rw [hcons]; exact c.nodup_vertices_dropLast
    · intro v hv
      have hv_all : v ∈ c.vertices := by
        rw [hdrop, ← hcons]
        exact List.mem_append_left _ hv
      exact ⟨hverts v hv_all, (SimpleCircuit.isCanonical_iff c).1 hcan v hv_all⟩
    · rw [hcons, ← hdrop]
      exact c.isChain_vertices
    · have hvl := c.length_vertices
      rw [hdrop, ← hcons, List.length_append, List.length_singleton] at hvl
      omega

/-- Every circuit of length `≤ maxLen` with vertices in `vs` has a canonical rotation with the
exact same edge finset emitted by `johnsonSimpleCircuits G vs maxLen`. -/
theorem johnsonSimpleCircuits_exists_edgeFinset_eq {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] (vs : List V) (maxLen : ℕ) (c : SimpleCircuit G)
    (hlen : c.length ≤ maxLen) (hverts : ∀ v ∈ c.vertices, v ∈ vs) :
    ∃ c' ∈ johnsonSimpleCircuits G vs maxLen, c'.edgeFinset = c.edgeFinset := by
  obtain ⟨c', hcan', hedge'⟩ := c.exists_canonical
  refine ⟨c', (johnsonSimpleCircuits_mem_iff G vs maxLen c').2 ⟨hcan', ?_, ?_⟩, hedge'⟩
  · rw [← c'.card_edgeFinset, hedge', c.card_edgeFinset]
    exact hlen
  · intro v hv
    obtain ⟨w, hvw⟩ := c'.exists_outgoing_of_mem_vertices hv
    have hvw' : (v, w) ∈ c.edges :=
      (c.mem_edgeFinset_iff _).1 (hedge' ▸ (c'.mem_edgeFinset_iff _).2 hvw)
    exact hverts v (c.fst_mem_vertices_of_mem_edges hvw')

/-- **Per-SCC completeness of repaired bounded-length Johnson (`main.tex:127, 247-309`)**:
given any SCC condensation `comps` of `G` and any component `comp ∈ comps`, every simple circuit
`c` of length `≤ maxLen` starting in `comp` has a canonical rotation in
`johnsonSimpleCircuits G comp maxLen`, and every emitted circuit starts in `comp` and has length
`≤ maxLen`. -/
theorem johnsonSimpleCircuits_scc_complete {V : Type*} [LinearOrder V] (G : Digraph V)
    [DecidableRel G.Adj] {adj : V → List V} (hadj : ∀ u v, Edge adj u v ↔ G.Adj u v)
    {comps : List (List V)} (hcond : IsSCCCondensation adj comps)
    {comp : List V} (hcomp : comp ∈ comps) (maxLen : ℕ) :
    (∀ c ∈ johnsonSimpleCircuits G comp maxLen, c.start ∈ comp ∧ c.length ≤ maxLen) ∧
    (∀ c : SimpleCircuit G, c.start ∈ comp → c.length ≤ maxLen →
      ∃ c' ∈ johnsonSimpleCircuits G comp maxLen, c'.edgeFinset = c.edgeFinset) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨_, hlen, hverts⟩ := (johnsonSimpleCircuits_mem_iff G comp maxLen c).1 hc
    exact ⟨hverts c.start ((c.mem_vertices_iff_mem_tail _).2 c.start_mem_vertices_tail), hlen⟩
  · intro c hstart hlen
    have hverts : ∀ v ∈ c.vertices, v ∈ comp :=
      c.subset_comp_of_start_mem hadj hcond hcomp hstart
    exact johnsonSimpleCircuits_exists_edgeFinset_eq G comp maxLen c hlen hverts

end JohnsonProof

end Papers.arxiv_2012_05564

