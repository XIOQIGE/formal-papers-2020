module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.MatchingHelpers

import Mathlib.Tactic.Linarith

/-!
# Depth-`d` Alternating BFS Forest Augmentation Protocol and Stage Invariants

Defines the `3d`-round deterministic bipartite alternating BFS augmentation protocol
`depthDBfsAugmentRaw` via explicit transition functions `augSend` and `augRecv`, and establishes
its Stage A (forward BFS), Stage B (backward selection), and Stage C (forward confirmation)
round-by-round invariants.

## Main definitions

* `Papers.arxiv_2011_10014.AugState`, `AugMsg`, `augSend`, `augRecv`, `depthDBfsAugmentRaw`:
  `3d`-round alternating BFS forest augmentation protocol.

## Main results

* `Papers.arxiv_2011_10014.depthDBfsAugmentRaw_static`, `_stageA`, `_freezeA`, `_initB`,
  `_stageB`, `_freezeB`, `_initC`, `_stageC`: round-by-round invariants of all three stages.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### `3d`-Round Alternating BFS Forest Augmentation (`depthDBfsAugmentRaw`) -/

/-- State of `depthDBfsAugmentRaw d`. -/
structure AugState where
  /-- Node unique ID. -/
  uid : ℕ
  /-- Bipartition side (`false` = `U`, `true` = `V`). -/
  side : Bool
  /-- Current matched port, or `none` if unmatched. -/
  matchedPort : Option ℕ
  /-- Root ID of the alternating BFS tree containing this vertex, if reached. -/
  rootID : Option ℕ
  /-- Depth in the alternating BFS forest (`0` at unmatched `U`-roots). -/
  dist : ℕ
  /-- Port toward parent in the alternating BFS forest. -/
  parentPort : Option ℕ
  /-- Whether this vertex lies on an alternating path to some reached unmatched `V`-vertex. -/
  hasPath : Bool
  /-- Unique accepted child port in the backward selection pass. -/
  acceptedChild : Option ℕ
  /-- Whether this vertex is confirmed to lie on a vertex-disjoint augmenting path. -/
  onAugPath : Bool

/-- Message sent in `depthDBfsAugmentRaw d`: either a Stage-A root ID or a 1-bit Stage-B/C flag. -/
inductive AugMsg where
  /-- Empty message. -/
  | empty : AugMsg
  /-- Forward BFS root identifier (Stage A). -/
  | root (id : ℕ) : AugMsg
  /-- 1-bit backward request or forward confirmation flag (Stages B and C). -/
  | flag : AugMsg
  deriving DecidableEq

/-- Pick the minimum `(rootID, port)` among incoming `AugMsg.root` messages. -/
@[expose] def minAugRoot (d : ℕ) (incoming : Fin d → AugMsg) : Option (ℕ × ℕ) :=
  (List.finRange d).foldl (fun acc p ↦
    match incoming p with
    | AugMsg.root rid =>
      match acc with
      | none => some (rid, p.val)
      | some (rid0, p0) =>
        if rid < rid0 || (rid == rid0 && p.val < p0) then some (rid, p.val) else acc
    | _ => acc) none

/-- Pick the minimum port sending `AugMsg.flag`. -/
@[expose] def minFlagPort (d : ℕ) (incoming : Fin d → AugMsg) : Option ℕ :=
  (List.finRange d).foldl (fun acc p ↦
    match incoming p with
    | AugMsg.flag =>
      match acc with
      | none => some p.val
      | some p0 => if p.val < p0 then some p.val else acc
    | _ => acc) none

/-- Output matching update of `AugState`: flip matching edges on confirmed augmenting paths. -/
@[expose] def augFlipOutput (s : AugState) : LocalBipartiteMatchingInput :=
  let mp' :=
    if s.onAugPath then
      if s.side then s.parentPort else s.acceptedChild
    else s.matchedPort
  { uid := s.uid, side := s.side, matchedPort := mp' }

/-- Explicit record formula for `augFlipOutput`. -/
theorem augFlipOutput_eq (s : AugState) :
    augFlipOutput s =
      { uid := s.uid, side := s.side,
        matchedPort :=
          if s.onAugPath then if s.side then s.parentPort else s.acceptedChild
          else s.matchedPort } := rfl

/-- Initial state of `depthDBfsAugmentRaw`. -/
@[expose] def augInit (x : LocalBipartiteMatchingInput) : AugState :=
  let isRoot := !x.side && x.matchedPort.isNone
  { uid := x.uid
    side := x.side
    matchedPort := x.matchedPort
    rootID := if isRoot then some x.uid else none
    dist := 0
    parentPort := none
    hasPath := false
    acceptedChild := none
    onAugPath := false }

/-- Explicit initial-state record for `augInit`. -/
theorem augInit_eq (x : LocalBipartiteMatchingInput) :
    augInit x =
      { uid := x.uid, side := x.side, matchedPort := x.matchedPort,
        rootID := if (!x.side && x.matchedPort.isNone) then some x.uid else none,
        dist := 0, parentPort := none, hasPath := false,
        acceptedChild := none, onAugPath := false } := rfl

/-- Message send function of `depthDBfsAugmentRaw d`. -/
@[expose] def augSend (d r deg : ℕ) (s : AugState) (p : Fin deg) : AugMsg :=
  if r < d then
    match s.rootID with
    | some rid =>
      if s.dist = r then
        if r % 2 = 0 then
          if !s.side && s.matchedPort ≠ some p.val then AugMsg.root rid else AugMsg.empty
        else
          if s.side && s.matchedPort = some p.val then AugMsg.root rid else AugMsg.empty
      else AugMsg.empty
    | none => AugMsg.empty
  else if r < 2 * d then
    let ell := 2 * d - r
    if s.dist = ell && s.hasPath && s.parentPort = some p.val then AugMsg.flag else AugMsg.empty
  else if r < 3 * d then
    let ell := r - 2 * d
    if s.dist = ell && s.onAugPath && s.acceptedChild = some p.val then
      AugMsg.flag
    else AugMsg.empty
  else AugMsg.empty

/-- Case equation for `augSend`. -/
theorem augSend_eq (d r deg : ℕ) (s : AugState) (p : Fin deg) :
    augSend d r deg s p =
      if r < d then
        match s.rootID with
        | some rid =>
          if s.dist = r then
            if r % 2 = 0 then
              if !s.side && s.matchedPort ≠ some p.val then AugMsg.root rid else AugMsg.empty
            else
              if s.side && s.matchedPort = some p.val then AugMsg.root rid else AugMsg.empty
          else AugMsg.empty
        | none => AugMsg.empty
      else if r < 2 * d then
        let ell := 2 * d - r
        if s.dist = ell && s.hasPath && s.parentPort = some p.val then AugMsg.flag
        else AugMsg.empty
      else if r < 3 * d then
        let ell := r - 2 * d
        if s.dist = ell && s.onAugPath && s.acceptedChild = some p.val then AugMsg.flag
        else AugMsg.empty
      else AugMsg.empty := rfl

/-- State transition function of `depthDBfsAugmentRaw d`. -/
@[expose] def augRecv (d r deg : ℕ) (s : AugState) (incoming : Fin deg → AugMsg) : AugState :=
  if r < d then
    let s1 :=
      if s.rootID.isNone then
        if r % 2 = 0 then
          if s.side then
            match minAugRoot deg incoming with
            | some (rid, p) => { s with rootID := some rid, dist := r + 1, parentPort := some p }
            | none => s
          else s
        else
          if !s.side then
            match minAugRoot deg incoming with
            | some (rid, p) => { s with rootID := some rid, dist := r + 1, parentPort := some p }
            | none => s
          else s
      else s
    if r + 1 = d then
      { s1 with hasPath := s1.side && s1.matchedPort.isNone && s1.rootID.isSome }
    else s1
  else if r < 2 * d then
    let ell := 2 * d - r
    let s1 :=
      if s.rootID.isSome && s.dist = ell - 1 && !s.hasPath then
        match minFlagPort deg incoming with
        | some p => { s with hasPath := true, acceptedChild := some p }
        | none => s
      else s
    if r + 1 = 2 * d then
      { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
    else s1
  else if r < 3 * d then
    let ell := r - 2 * d
    if s.rootID.isSome && s.dist = ell + 1 then
      match s.parentPort with
      | some p =>
        if hp : p < deg then
          if incoming ⟨p, hp⟩ = AugMsg.flag then { s with onAugPath := true } else s
        else s
      | none => s
    else s
  else s

/-- Case equation for `augRecv`. -/
theorem augRecv_eq (d r deg : ℕ) (s : AugState) (incoming : Fin deg → AugMsg) :
    augRecv d r deg s incoming =
      if r < d then
        let s1 :=
          if s.rootID.isNone then
            if r % 2 = 0 then
              if s.side then
                match minAugRoot deg incoming with
                | some (rid, p) =>
                  { s with rootID := some rid, dist := r + 1, parentPort := some p }
                | none => s
              else s
            else
              if !s.side then
                match minAugRoot deg incoming with
                | some (rid, p) =>
                  { s with rootID := some rid, dist := r + 1, parentPort := some p }
                | none => s
              else s
          else s
        if r + 1 = d then
          { s1 with hasPath := s1.side && s1.matchedPort.isNone && s1.rootID.isSome }
        else s1
      else if r < 2 * d then
        let ell := 2 * d - r
        let s1 :=
          if s.rootID.isSome && s.dist = ell - 1 && !s.hasPath then
            match minFlagPort deg incoming with
            | some p => { s with hasPath := true, acceptedChild := some p }
            | none => s
          else s
        if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath } else s1
      else if r < 3 * d then
        let ell := r - 2 * d
        if s.rootID.isSome && s.dist = ell + 1 then
          match s.parentPort with
          | some p =>
            if hp : p < deg then
              if incoming ⟨p, hp⟩ = AugMsg.flag then { s with onAugPath := true } else s
            else s
          | none => s
        else s
      else s := rfl

/-- `3d`-round deterministic bipartite alternating BFS augmentation protocol (unencoded). -/
@[expose] def depthDBfsAugmentRaw (d : ℕ) :
    PortProtocol LocalBipartiteMatchingInput AugState AugMsg LocalBipartiteMatchingInput where
  init _ := augInit
  send := augSend d
  recv := augRecv d
  output := augFlipOutput

/-- Explicit one-step unfolding of `(depthDBfsAugmentRaw d).state`. -/
theorem depthDBfsAugmentRaw_state_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (d : ℕ) (x : V → LocalBipartiteMatchingInput) (r : ℕ) (u : V) :
    (depthDBfsAugmentRaw d).state N x (r + 1) u =
      augRecv d r (G.degree u) ((depthDBfsAugmentRaw d).state N x r u)
        (fun p ↦ augSend d r (G.degree ((N.port u).symm p).1)
          ((depthDBfsAugmentRaw d).state N x r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)) :=
  rfl

/-- `depthDBfsAugmentRaw d` preserves its input under `output ∘ init`. -/
theorem depthDBfsAugmentRaw_output_init (d deg : ℕ) (x : LocalBipartiteMatchingInput) :
    (depthDBfsAugmentRaw d).output ((depthDBfsAugmentRaw d).init deg x) = x := by
  cases x; rfl

/-- Specification of `minAugRoot`. -/
theorem minAugRoot_spec (d : ℕ) (inc : Fin d → AugMsg) :
    (∀ rid p, minAugRoot d inc = some (rid, p) →
      ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.root rid) ∧
    ((∃ p : Fin d, ∃ rid, inc p = AugMsg.root rid) → (minAugRoot d inc).isSome) := by
  let stepFn : Option (ℕ × ℕ) → Fin d → Option (ℕ × ℕ) := fun acc p ↦
    match inc p with
    | AugMsg.root rid =>
      match acc with
      | none => some (rid, p.val)
      | some (rid0, p0) =>
        if rid < rid0 || (rid == rid0 && p.val < p0) then some (rid, p.val) else acc
    | _ => acc
  suffices h : ∀ (l : List (Fin d)) (acc : Option (ℕ × ℕ)),
      ((∀ rid p, acc = some (rid, p) → ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.root rid) →
        ∀ rid p, l.foldl stepFn acc = some (rid, p) → ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.root rid) ∧
      ((acc.isSome ∨ ∃ p ∈ l, ∃ rid, inc p = AugMsg.root rid) → (l.foldl stepFn acc).isSome) by
    obtain ⟨h1, h2⟩ := h (List.finRange d) none
    refine ⟨h1 (fun _ _ h ↦ nomatch h), fun ⟨p, rid, hp⟩ ↦
      h2 (Or.inr ⟨p, List.mem_finRange p, rid, hp⟩)⟩
  intro l
  induction l with
  | nil =>
    intro acc
    refine ⟨fun h ↦ h, ?_⟩
    rintro (h | ⟨_, hm, _⟩)
    · exact h
    · exact nomatch hm
  | cons q qs ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (stepFn acc q)
    constructor
    · intro hacc
      apply ih1
      intro rid p heq
      dsimp only [stepFn] at heq
      cases hq : inc q with
      | empty => rw [hq] at heq; exact hacc rid p heq
      | flag => rw [hq] at heq; exact hacc rid p heq
      | root r0 =>
        rw [hq] at heq
        cases acc with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact ⟨q.isLt, hq⟩
        | some rp =>
          dsimp only at heq
          split_ifs at heq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
            exact ⟨q.isLt, hq⟩
          · exact hacc rid p heq
    · intro hcond
      apply ih2
      rcases hcond with hacc | ⟨p, hp, rid, hinc⟩
      · left
        dsimp only [stepFn]
        cases hq : inc q with
        | empty => exact hacc
        | flag => exact hacc
        | root r0 =>
          cases acc with
          | none => rfl
          | some rp => dsimp only; split_ifs <;> rfl
      · rcases List.mem_cons.1 hp with rfl | hps
        · left
          dsimp only [stepFn]
          rw [hinc]
          cases acc with
          | none => rfl
          | some rp => dsimp only; split_ifs <;> rfl
        · exact Or.inr ⟨p, hps, rid, hinc⟩

/-- Specification of `minFlagPort`. -/
theorem minFlagPort_spec (d : ℕ) (inc : Fin d → AugMsg) :
    (∀ p, minFlagPort d inc = some p → ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.flag) ∧
    ((∃ p : Fin d, inc p = AugMsg.flag) → (minFlagPort d inc).isSome) := by
  let stepFn : Option ℕ → Fin d → Option ℕ := fun acc p ↦
    match inc p with
    | AugMsg.flag =>
      match acc with
      | none => some p.val
      | some p0 => if p.val < p0 then some p.val else acc
    | _ => acc
  suffices h : ∀ (l : List (Fin d)) (acc : Option ℕ),
      ((∀ p, acc = some p → ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.flag) →
        ∀ p, l.foldl stepFn acc = some p → ∃ hp : p < d, inc ⟨p, hp⟩ = AugMsg.flag) ∧
      ((acc.isSome ∨ ∃ p ∈ l, inc p = AugMsg.flag) → (l.foldl stepFn acc).isSome) by
    obtain ⟨h1, h2⟩ := h (List.finRange d) none
    refine ⟨h1 (fun _ h ↦ nomatch h), fun ⟨p, hp⟩ ↦ h2 (Or.inr ⟨p, List.mem_finRange p, hp⟩)⟩
  intro l
  induction l with
  | nil =>
    intro acc
    refine ⟨fun h ↦ h, ?_⟩
    rintro (h | ⟨_, hm, _⟩)
    · exact h
    · exact nomatch hm
  | cons q qs ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (stepFn acc q)
    constructor
    · intro hacc
      apply ih1
      intro p heq
      dsimp only [stepFn] at heq
      cases hq : inc q with
      | empty => rw [hq] at heq; exact hacc p heq
      | root _ => rw [hq] at heq; exact hacc p heq
      | flag =>
        rw [hq] at heq
        cases acc with
        | none =>
          obtain rfl := Option.some.inj heq
          exact ⟨q.isLt, hq⟩
        | some p0 =>
          dsimp only at heq
          split_ifs at heq
          · obtain rfl := Option.some.inj heq
            exact ⟨q.isLt, hq⟩
          · exact hacc p heq
    · intro hcond
      apply ih2
      rcases hcond with hacc | ⟨p, hp, hinc⟩
      · left
        dsimp only [stepFn]
        cases hq : inc q with
        | empty => exact hacc
        | root _ => exact hacc
        | flag =>
          cases acc with
          | none => rfl
          | some p0 => dsimp only; split_ifs <;> rfl
      · rcases List.mem_cons.1 hp with rfl | hps
        · left
          dsimp only [stepFn]
          rw [hinc]
          cases acc with
          | none => rfl
          | some p0 => dsimp only; split_ifs <;> rfl
        · exact Or.inr ⟨p, hps, hinc⟩

/-! ### Step-Level Field Preservation Lemmas for `augRecv` -/

private theorem augRecv_static (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg) :
    (augRecv d r deg s inc).uid = s.uid ∧
    (augRecv d r deg s inc).side = s.side ∧
    (augRecv d r deg s inc).matchedPort = s.matchedPort := by
  unfold augRecv
  by_cases h1 : r < d
  · simp only [h1, ↓reduceIte]
    have hs1 : ∀ s1 : AugState,
        s1.uid = s.uid ∧ s1.side = s.side ∧ s1.matchedPort = s.matchedPort →
        (if r + 1 = d then { s1 with hasPath := s1.side && s1.matchedPort.isNone &&
          s1.rootID.isSome } else s1).uid = s.uid ∧
        (if r + 1 = d then { s1 with hasPath := s1.side && s1.matchedPort.isNone &&
          s1.rootID.isSome } else s1).side = s.side ∧
        (if r + 1 = d then { s1 with hasPath := s1.side && s1.matchedPort.isNone &&
          s1.rootID.isSome } else s1).matchedPort = s.matchedPort := by
      intro s1 hs1; by_cases he : r + 1 = d <;> simp [he, hs1]
    apply hs1
    cases s.rootID.isNone
    · simp
    · simp only [↓reduceIte]
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte]
        cases hs : s.side
        · simp [hs]
        · simp only [↓reduceIte]; cases minAugRoot deg inc <;> simp [hs]
      · simp only [hev, ↓reduceIte]
        cases hs : s.side
        · simp only [Bool.not_false, ↓reduceIte]; cases minAugRoot deg inc <;> simp [hs]
        · simp [hs]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r < 2 * d
    · simp only [h2, ↓reduceIte]
      have hs1 : ∀ s1 : AugState,
          s1.uid = s.uid ∧ s1.side = s.side ∧ s1.matchedPort = s.matchedPort →
          (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
            else s1).uid = s.uid ∧
          (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
            else s1).side = s.side ∧
          (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
            else s1).matchedPort = s.matchedPort := by
        intro s1 hs1; by_cases he : r + 1 = 2 * d <;> simp [he, hs1]
      apply hs1
      cases (s.rootID.isSome && decide (s.dist = 2 * d - r - 1) && !s.hasPath)
      · simp
      · simp only [↓reduceIte]; cases minFlagPort deg inc <;> simp
    · simp only [h2, ↓reduceIte]
      by_cases h3 : r < 3 * d
      · simp only [h3, ↓reduceIte]
        cases (s.rootID.isSome && decide (s.dist = r - 2 * d + 1))
        · simp
        · simp only [↓reduceIte]
          cases s.parentPort with
          | none => simp
          | some p =>
            by_cases hp : p < deg
            · simp only [hp, ↓reduceDIte]
              by_cases hf : inc ⟨p, hp⟩ = AugMsg.flag <;> simp [hf]
            · simp [hp]
      · simp [h3]

private theorem augRecv_freezeA (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (hr : d ≤ r) :
    (augRecv d r deg s inc).rootID = s.rootID ∧
    (augRecv d r deg s inc).dist = s.dist ∧
    (augRecv d r deg s inc).parentPort = s.parentPort := by
  unfold augRecv
  have h1 : ¬ r < d := by omega
  simp only [h1, ↓reduceIte]
  by_cases h2 : r < 2 * d
  · simp only [h2, ↓reduceIte]
    have hs1 : ∀ s1 : AugState,
        s1.rootID = s.rootID ∧ s1.dist = s.dist ∧ s1.parentPort = s.parentPort →
        (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
          else s1).rootID = s.rootID ∧
        (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
          else s1).dist = s.dist ∧
        (if r + 1 = 2 * d then { s1 with onAugPath := (s1.dist == 0) && s1.hasPath }
          else s1).parentPort = s.parentPort := by
      intro s1 hs1; by_cases he : r + 1 = 2 * d <;> simp [he, hs1]
    apply hs1
    cases (s.rootID.isSome && decide (s.dist = 2 * d - r - 1) && !s.hasPath)
    · simp
    · simp only [↓reduceIte]; cases minFlagPort deg inc <;> simp
  · simp only [h2, ↓reduceIte]
    by_cases h3 : r < 3 * d
    · simp only [h3, ↓reduceIte]
      cases (s.rootID.isSome && decide (s.dist = r - 2 * d + 1))
      · simp
      · simp only [↓reduceIte]
        cases hpp : s.parentPort with
        | none => simp [hpp]
        | some p =>
          by_cases hp : p < deg
          · simp only [hp, ↓reduceDIte]
            by_cases hf : inc ⟨p, hp⟩ = AugMsg.flag <;> simp [hf, hpp]
          · simp [hp, hpp]
    · simp [h3]

private theorem augRecv_freezeB (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (hr : 2 * d ≤ r) :
    (augRecv d r deg s inc).hasPath = s.hasPath ∧
    (augRecv d r deg s inc).acceptedChild = s.acceptedChild := by
  unfold augRecv
  simp only [show ¬ r < d by omega, show ¬ r < 2 * d by omega, ↓reduceIte]
  by_cases h3 : r < 3 * d
  · simp only [h3, ↓reduceIte]
    cases (s.rootID.isSome && decide (s.dist = r - 2 * d + 1))
    · simp
    · simp only [↓reduceIte]
      cases s.parentPort with
      | none => simp
      | some p =>
        by_cases hp : p < deg
        · simp only [hp, ↓reduceDIte]
          by_cases hf : inc ⟨p, hp⟩ = AugMsg.flag <;> simp [hf]
        · simp [hp]
  · simp [h3]

private theorem augRecv_monoA (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (hr : r < d) (hs : s.rootID.isSome = true) :
    (augRecv d r deg s inc).rootID = s.rootID ∧
    (augRecv d r deg s inc).dist = s.dist ∧
    (augRecv d r deg s inc).parentPort = s.parentPort := by
  unfold augRecv
  have hnone : s.rootID.isNone = false := by cases h : s.rootID <;> simp_all
  simp only [hr, hnone, Bool.false_eq_true, ↓reduceIte]
  by_cases he : r + 1 = d <;> simp [he]

private theorem augRecv_ac_none (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (hr : r < d) (hac : s.acceptedChild = none) :
    (augRecv d r deg s inc).acceptedChild = none := by
  unfold augRecv
  simp only [hr, ↓reduceIte]
  have hs1 : ∀ s1 : AugState, s1.acceptedChild = none →
      (if r + 1 = d then { s1 with hasPath := s1.side && s1.matchedPort.isNone &&
        s1.rootID.isSome } else s1).acceptedChild = none := by
    intro s1 h; by_cases he : r + 1 = d <;> simp [he, h]
  apply hs1
  cases s.rootID.isNone
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hac
  · simp only [↓reduceIte]
    by_cases hev : r % 2 = 0
    · simp only [hev, ↓reduceIte]
      cases s.side
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hac
      · simp only [↓reduceIte]; cases minAugRoot deg inc <;> exact hac
    · simp only [hev, ↓reduceIte]
      cases s.side
      · simp only [Bool.not_false, ↓reduceIte]; cases minAugRoot deg inc <;> exact hac
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hac

private theorem augRecv_monoB (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (h1 : d ≤ r) (h2 : r < 2 * d) (hs : s.hasPath = true) :
    (augRecv d r deg s inc).hasPath = true ∧
    (augRecv d r deg s inc).acceptedChild = s.acceptedChild := by
  unfold augRecv
  simp only [show ¬ r < d by omega, h2, hs, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  by_cases he : r + 1 = 2 * d <;> simp [he, hs]

private theorem augRecv_monoC (d r deg : ℕ) (s : AugState) (inc : Fin deg → AugMsg)
    (h1 : 2 * d ≤ r) (h2 : r < 3 * d) (hs : s.onAugPath = true) :
    (augRecv d r deg s inc).onAugPath = true := by
  unfold augRecv
  simp only [show ¬ r < d by omega, show ¬ r < 2 * d by omega, h2, ↓reduceIte]
  cases (s.rootID.isSome && decide (s.dist = r - 2 * d + 1))
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hs
  · simp only [↓reduceIte]
    cases s.parentPort with
    | none => exact hs
    | some p =>
      by_cases hp : p < deg
      · simp only [hp, ↓reduceDIte]
        by_cases hf : inc ⟨p, hp⟩ = AugMsg.flag <;> simp [hf, hs]
      · simp only [hp, ↓reduceDIte]; exact hs

/-! ### Stage A, B, and C Invariant Theorems -/

/-- Static field preservation (`uid`, `side`, `matchedPort`) for all rounds. -/
theorem depthDBfsAugmentRaw_static {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) (d r : ℕ) (u : V) :
    ((depthDBfsAugmentRaw d).state N x r u).uid = uid u ∧
    ((depthDBfsAugmentRaw d).state N x r u).side = side u ∧
    ((depthDBfsAugmentRaw d).state N x r u).matchedPort = (x u).matchedPort := by
  induction r with
  | zero => exact ⟨(hx.2.2.1 u).1, (hx.2.2.1 u).2, rfl⟩
  | succ r ih =>
    rw [depthDBfsAugmentRaw_state_succ]
    obtain ⟨h1, h2, h3⟩ := augRecv_static d r (G.degree u) _ _
    exact ⟨h1.trans ih.1, h2.trans ih.2.1, h3.trans ih.2.2⟩

/-- Matching-port symmetry for valid bipartite matching inputs. -/
theorem isValidBipartiteMatchingInput_sym {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) (u : V) (p : ℕ)
    (hp_eq : (x u).matchedPort = some p) :
    ∃ hp : p < G.degree u,
      let v := ((N.port u).symm ⟨p, hp⟩).1
      M.Adj u v ∧
      (x v).matchedPort = some (N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val := by
  have hmu := hx.2.2.2 u
  rw [hp_eq] at hmu
  obtain ⟨hp, hadj⟩ := hmu
  set v := ((N.port u).symm ⟨p, hp⟩).1
  have hmv := hx.2.2.2 v
  cases hvp : (x v).matchedPort with
  | none =>
    rw [hvp] at hmv
    exact absurd (M.edge_vert hadj.symm) hmv
  | some q =>
    rw [hvp] at hmv
    obtain ⟨hq, hadjv⟩ := hmv
    have hu_eq : ((N.port v).symm ⟨q, hq⟩).1 = u := hx.1.eq_of_adj_left hadjv hadj.symm
    have hq_eq : (⟨q, hq⟩ : Fin (G.degree v)) =
        N.port v ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩ := by
      apply (N.port v).symm.injective
      ext; simpa using hu_eq
    exact ⟨hp, hadj, by rw [hvp, ← congrArg Fin.val hq_eq]⟩

/-- Stage A fields (`rootID`, `dist`, `parentPort`) remain frozen for all rounds `r ≥ d`. -/
theorem depthDBfsAugmentRaw_freezeA {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (r : ℕ) (hr : d ≤ r)
    (u : V) :
    ((depthDBfsAugmentRaw d).state N x r u).rootID =
      ((depthDBfsAugmentRaw d).state N x d u).rootID ∧
    ((depthDBfsAugmentRaw d).state N x r u).dist =
      ((depthDBfsAugmentRaw d).state N x d u).dist ∧
    ((depthDBfsAugmentRaw d).state N x r u).parentPort =
      ((depthDBfsAugmentRaw d).state N x d u).parentPort := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
    obtain ⟨h1, h2, h3⟩ := augRecv_freezeA d (d + m) (G.degree u) _ _ (Nat.le_add_right d m)
    exact ⟨h1.trans ih.1, h2.trans ih.2.1, h3.trans ih.2.2⟩

/-- Stage B fields (`hasPath`, `acceptedChild`) remain frozen for all rounds `r ≥ 2 * d`. -/
theorem depthDBfsAugmentRaw_freezeB {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (r : ℕ) (hr : 2 * d ≤ r)
    (u : V) :
    ((depthDBfsAugmentRaw d).state N x r u).hasPath =
      ((depthDBfsAugmentRaw d).state N x (2 * d) u).hasPath ∧
    ((depthDBfsAugmentRaw d).state N x r u).acceptedChild =
      ((depthDBfsAugmentRaw d).state N x (2 * d) u).acceptedChild := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
    obtain ⟨h1, h2⟩ := augRecv_freezeB d (2 * d + m) (G.degree u) _ _ (Nat.le_add_right _ _)
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- Values of `hasPath` and `acceptedChild` at the boundary round `d` (`d ≥ 1`). -/
theorem depthDBfsAugmentRaw_initB {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (hd : 1 ≤ d) (u : V) :
    ((depthDBfsAugmentRaw d).state N x d u).hasPath =
      (((depthDBfsAugmentRaw d).state N x d u).side &&
        ((depthDBfsAugmentRaw d).state N x d u).matchedPort.isNone &&
        ((depthDBfsAugmentRaw d).state N x d u).rootID.isSome) ∧
    ((depthDBfsAugmentRaw d).state N x d u).acceptedChild = none := by
  have hnone_ac : ∀ r ≤ d, ((depthDBfsAugmentRaw d).state N x r u).acceptedChild = none := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [depthDBfsAugmentRaw_state_succ]
      exact augRecv_ac_none d r (G.degree u) _ _ (by omega) (ih (by omega))
  refine ⟨?_, hnone_ac d le_rfl⟩
  have hd1 : (d - 1) + 1 = d := by omega
  have hlast : ((depthDBfsAugmentRaw d).state N x ((d - 1) + 1) u).hasPath =
      (((depthDBfsAugmentRaw d).state N x ((d - 1) + 1) u).side &&
        ((depthDBfsAugmentRaw d).state N x ((d - 1) + 1) u).matchedPort.isNone &&
        ((depthDBfsAugmentRaw d).state N x ((d - 1) + 1) u).rootID.isSome) := by
    rw [depthDBfsAugmentRaw_state_succ]
    unfold augRecv
    simp only [show d - 1 < d by omega, hd1, ↓reduceIte]
  rwa [hd1] at hlast

/-- Value of `onAugPath` at the boundary round `2 * d` (`d ≥ 1`). -/
theorem depthDBfsAugmentRaw_initC {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → LocalBipartiteMatchingInput) {d : ℕ} (hd : 1 ≤ d) (u : V) :
    ((depthDBfsAugmentRaw d).state N x (2 * d) u).onAugPath =
      ((((depthDBfsAugmentRaw d).state N x (2 * d) u).dist == 0) &&
        ((depthDBfsAugmentRaw d).state N x (2 * d) u).hasPath) := by
  have h2d : (2 * d - 1) + 1 = 2 * d := by omega
  have hlast : ((depthDBfsAugmentRaw d).state N x ((2 * d - 1) + 1) u).onAugPath =
      ((((depthDBfsAugmentRaw d).state N x ((2 * d - 1) + 1) u).dist == 0) &&
        ((depthDBfsAugmentRaw d).state N x ((2 * d - 1) + 1) u).hasPath) := by
    rw [depthDBfsAugmentRaw_state_succ]
    unfold augRecv
    simp only [show ¬ 2 * d - 1 < d by omega, show 2 * d - 1 < 2 * d by omega, h2d, ↓reduceIte]
  rwa [h2d] at hlast

/-- Stage A round-by-round invariant of `depthDBfsAugmentRaw d` (`r ≤ d`). -/
theorem depthDBfsAugmentRaw_stageA {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d r : ℕ} (hr : r ≤ d) (u : V)
    (hsome : ((depthDBfsAugmentRaw d).state N x r u).rootID.isSome = true) :
    let s := (depthDBfsAugmentRaw d).state N x r u
    s.dist ≤ r ∧
    (s.side = true ↔ s.dist % 2 = 1) ∧
    (s.dist = 0 → s.side = false ∧ s.matchedPort = none ∧ s.parentPort = none) ∧
    (0 < s.dist → ∃ p : Fin (G.degree u),
      s.parentPort = some p.val ∧
      let w := ((N.port u).symm p).1
      let sw := (depthDBfsAugmentRaw d).state N x r w
      sw.rootID.isSome = true ∧ sw.dist + 1 = s.dist ∧
      (s.side = false → s.matchedPort = some p.val) ∧
      (s.side = true → s.matchedPort ≠ some p.val)) := by
  induction r generalizing u with
  | zero =>
    change (augInit (x u)).rootID.isSome = true at hsome
    dsimp only [augInit] at hsome
    refine ⟨le_rfl, ?_, ?_, fun h ↦ by
      change (augInit (x u)).dist > 0 at h; dsimp only [augInit] at h; omega⟩
    · change (augInit (x u)).side = true ↔ (augInit (x u)).dist % 2 = 1
      dsimp only [augInit]
      by_cases hrt : !(x u).side && (x u).matchedPort.isNone
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hrt
        simp [hrt.1]
      · simp [hrt] at hsome
    · intro _
      change (augInit (x u)).side = false ∧ (augInit (x u)).matchedPort = none ∧
        (augInit (x u)).parentPort = none
      dsimp only [augInit]
      by_cases hrt : !(x u).side && (x u).matchedPort.isNone
      · simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hrt
        exact ⟨hrt.1, hrt.2, rfl⟩
      · simp [hrt] at hsome
  | succ r ih =>
    have hr_lt : r < d := by omega
    have hstatic := depthDBfsAugmentRaw_static N hx d
    have hmono : ∀ v, ((depthDBfsAugmentRaw d).state N x r v).rootID.isSome = true →
        ((depthDBfsAugmentRaw d).state N x (r + 1) v).rootID =
          ((depthDBfsAugmentRaw d).state N x r v).rootID ∧
        ((depthDBfsAugmentRaw d).state N x (r + 1) v).dist =
          ((depthDBfsAugmentRaw d).state N x r v).dist ∧
        ((depthDBfsAugmentRaw d).state N x (r + 1) v).parentPort =
          ((depthDBfsAugmentRaw d).state N x r v).parentPort := fun v hv ↦ by
      rw [depthDBfsAugmentRaw_state_succ]
      exact augRecv_monoA d r (G.degree v) _ _ hr_lt hv
    by_cases hprev : ((depthDBfsAugmentRaw d).state N x r u).rootID.isSome = true
    · obtain ⟨hrid, hdist, hpar⟩ := hmono u hprev
      obtain ⟨hdle, hpar2, hd0, hdpos⟩ := ih (by omega) u hprev
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [(hstatic (r + 1) u).2.1, hdist, ← (hstatic r u).2.1]; exact hpar2
      · intro h0
        rw [hdist] at h0
        rw [(hstatic (r + 1) u).2.1, (hstatic (r + 1) u).2.2, hpar,
          ← (hstatic r u).2.1, ← (hstatic r u).2.2]
        exact hd0 h0
      · intro hpos
        rw [hdist] at hpos
        obtain ⟨p, hp, hws, hwd, hwf, hwt⟩ := hdpos hpos
        obtain ⟨hw_id, hw_d, -⟩ := hmono ((N.port u).symm p).1 hws
        refine ⟨p, hpar.trans hp, hw_id ▸ hws, by omega, ?_, ?_⟩
        · rw [(hstatic (r + 1) u).2.1, (hstatic (r + 1) u).2.2,
            ← (hstatic r u).2.1, ← (hstatic r u).2.2]; exact hwf
        · rw [(hstatic (r + 1) u).2.1, (hstatic (r + 1) u).2.2,
            ← (hstatic r u).2.1, ← (hstatic r u).2.2]; exact hwt
    · -- Newly reached at round `r + 1`.
      have hnone : ((depthDBfsAugmentRaw d).state N x r u).rootID.isNone = true := by
        cases h : ((depthDBfsAugmentRaw d).state N x r u).rootID <;> simp_all
      set inc : Fin (G.degree u) → AugMsg := fun p ↦
        augSend d r (G.degree ((N.port u).symm p).1)
          ((depthDBfsAugmentRaw d).state N x r ((N.port u).symm p).1)
          (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
      have hstep : (depthDBfsAugmentRaw d).state N x (r + 1) u =
          augRecv d r (G.degree u) ((depthDBfsAugmentRaw d).state N x r u) inc := rfl
      rw [hstep] at hsome ⊢
      unfold augRecv at hsome ⊢
      simp only [hr_lt, hnone, ↓reduceIte] at hsome ⊢
      by_cases hev : r % 2 = 0
      · simp only [hev, ↓reduceIte] at hsome ⊢
        cases hsu : ((depthDBfsAugmentRaw d).state N x r u).side with
        | false =>
          simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases he : r + 1 = d <;> simp [he, hprev] at hsome
        | true =>
          simp only [hsu, ↓reduceIte] at hsome ⊢
          cases hmin : minAugRoot (G.degree u) inc with
          | none =>
            rw [hmin] at hsome
            by_cases he : r + 1 = d <;> simp [he, hprev] at hsome
          | some rp =>
            rcases rp with ⟨rid, pval⟩
            obtain ⟨hp, hinc_p⟩ := (minAugRoot_spec (G.degree u) inc).1 rid pval hmin
            set w := ((N.port u).symm ⟨pval, hp⟩).1
            have hsw_send : augSend d r (G.degree w)
                ((depthDBfsAugmentRaw d).state N x r w)
                (N.port w ⟨u, ((N.port u).symm ⟨pval, hp⟩).2.symm⟩) = AugMsg.root rid := hinc_p
            unfold augSend at hsw_send
            simp only [hr_lt, hev, ↓reduceIte] at hsw_send
            cases hwr : ((depthDBfsAugmentRaw d).state N x r w).rootID with
            | none => rw [hwr] at hsw_send; exact nomatch hsw_send
            | some wrid =>
              rw [hwr] at hsw_send
              split_ifs at hsw_send with hwd hws
              have hws_is : ((depthDBfsAugmentRaw d).state N x r w).rootID.isSome = true := by
                simp [hwr]
              have hwm := hmono w hws_is
              have hmp_ne : ((depthDBfsAugmentRaw d).state N x r u).matchedPort ≠ some pval := by
                intro hmeq
                rw [(hstatic r u).2.2] at hmeq
                obtain ⟨hp', -, hvw⟩ := isValidBipartiteMatchingInput_sym N hx u pval hmeq
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hws
                rw [(hstatic r w).2.2] at hws
                exact hws.2 hvw
              have hw_is1 : ((depthDBfsAugmentRaw d).state N x (r + 1) w).rootID.isSome = true := by
                rw [hwm.1]; exact hws_is
              have hw_d1 : ((depthDBfsAugmentRaw d).state N x (r + 1) w).dist = r := by
                rw [hwm.2.1]; exact hwd
              have hgoal : ∀ hp_flag : Bool,
                  let s' : AugState := {
                    (depthDBfsAugmentRaw d).state N x r u with
                    side := true
                    rootID := some rid
                    dist := r + 1
                    parentPort := some pval
                    hasPath := hp_flag }
                  s'.dist ≤ r + 1 ∧
                  (s'.side = true ↔ s'.dist % 2 = 1) ∧
                  (s'.dist = 0 → s'.side = false ∧ s'.matchedPort = none ∧ s'.parentPort = none) ∧
                  (0 < s'.dist → ∃ p : Fin (G.degree u),
                    s'.parentPort = some p.val ∧
                    let w' := ((N.port u).symm p).1
                    let sw := (depthDBfsAugmentRaw d).state N x (r + 1) w'
                    sw.rootID.isSome = true ∧ sw.dist + 1 = s'.dist ∧
                    (s'.side = false → s'.matchedPort = some p.val) ∧
                    (s'.side = true → s'.matchedPort ≠ some p.val)) := fun _ ↦
                ⟨le_rfl, by dsimp; simp; omega, fun h ↦ by dsimp at h; omega, fun _ ↦
                  ⟨⟨pval, hp⟩, rfl, hw_is1,
                    by
                      change ((depthDBfsAugmentRaw d).state N x (r + 1) w).dist + 1 = r + 1
                      rw [hw_d1],
                    fun h ↦ by simp at h, fun _ ↦ hmp_ne⟩⟩
              dsimp only
              by_cases he : r + 1 = d
              · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]; exact hgoal _
              · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]; exact hgoal _
      · simp only [hev, ↓reduceIte] at hsome ⊢
        cases hsu : ((depthDBfsAugmentRaw d).state N x r u).side with
        | true =>
          simp only [hsu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases he : r + 1 = d <;> simp [he, hprev] at hsome
        | false =>
          simp only [hsu, Bool.not_false, ↓reduceIte] at hsome ⊢
          cases hmin : minAugRoot (G.degree u) inc with
          | none =>
            rw [hmin] at hsome
            by_cases he : r + 1 = d <;> simp [he, hprev] at hsome
          | some rp =>
            rcases rp with ⟨rid, pval⟩
            obtain ⟨hp, hinc_p⟩ := (minAugRoot_spec (G.degree u) inc).1 rid pval hmin
            set w := ((N.port u).symm ⟨pval, hp⟩).1
            have hsw_send : augSend d r (G.degree w)
                ((depthDBfsAugmentRaw d).state N x r w)
                (N.port w ⟨u, ((N.port u).symm ⟨pval, hp⟩).2.symm⟩) = AugMsg.root rid := hinc_p
            unfold augSend at hsw_send
            simp only [hr_lt, hev, ↓reduceIte] at hsw_send
            cases hwr : ((depthDBfsAugmentRaw d).state N x r w).rootID with
            | none => rw [hwr] at hsw_send; exact nomatch hsw_send
            | some wrid =>
              rw [hwr] at hsw_send
              split_ifs at hsw_send with hwd hws
              have hws_is : ((depthDBfsAugmentRaw d).state N x r w).rootID.isSome = true := by
                simp [hwr]
              have hwm := hmono w hws_is
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hws
              have hmp_eq : ((depthDBfsAugmentRaw d).state N x r u).matchedPort = some pval := by
                rw [(hstatic r w).2.2] at hws
                obtain ⟨hq, -, huv⟩ := isValidBipartiteMatchingInput_sym N hx w _ hws.2
                have hq_eq : (⟨_, hq⟩ : Fin (G.degree w)) =
                    N.port w ⟨u, ((N.port u).symm ⟨pval, hp⟩).2.symm⟩ := rfl
                have hnb_eq : (N.port w).symm ⟨_, hq⟩ =
                    ⟨u, ((N.port u).symm ⟨pval, hp⟩).2.symm⟩ := by
                  rw [hq_eq, Equiv.symm_apply_apply]
                have huv' : (x u).matchedPort =
                    some (N.port u ⟨w, ((N.port u).symm ⟨pval, hp⟩).2⟩).val := by
                  rw [hnb_eq] at huv
                  exact huv
                have hport_p : (N.port u ⟨w, ((N.port u).symm ⟨pval, hp⟩).2⟩).val = pval := by
                  have : N.port u ⟨w, ((N.port u).symm ⟨pval, hp⟩).2⟩ = ⟨pval, hp⟩ :=
                    (N.port u).apply_symm_apply ⟨pval, hp⟩
                  exact congrArg Fin.val this
                rw [(hstatic r u).2.2, huv', hport_p]
              have hw_is1 : ((depthDBfsAugmentRaw d).state N x (r + 1) w).rootID.isSome = true := by
                rw [hwm.1]; exact hws_is
              have hw_d1 : ((depthDBfsAugmentRaw d).state N x (r + 1) w).dist = r := by
                rw [hwm.2.1]; exact hwd
              have hgoal : ∀ hp_flag : Bool,
                  let s' : AugState := {
                    (depthDBfsAugmentRaw d).state N x r u with
                    side := false
                    rootID := some rid
                    dist := r + 1
                    parentPort := some pval
                    hasPath := hp_flag }
                  s'.dist ≤ r + 1 ∧
                  (s'.side = true ↔ s'.dist % 2 = 1) ∧
                  (s'.dist = 0 → s'.side = false ∧ s'.matchedPort = none ∧ s'.parentPort = none) ∧
                  (0 < s'.dist → ∃ p : Fin (G.degree u),
                    s'.parentPort = some p.val ∧
                    let w' := ((N.port u).symm p).1
                    let sw := (depthDBfsAugmentRaw d).state N x (r + 1) w'
                    sw.rootID.isSome = true ∧ sw.dist + 1 = s'.dist ∧
                    (s'.side = false → s'.matchedPort = some p.val) ∧
                    (s'.side = true → s'.matchedPort ≠ some p.val)) := fun _ ↦
                ⟨le_rfl, by dsimp; simp; omega, fun h ↦ by dsimp at h; omega, fun _ ↦
                  ⟨⟨pval, hp⟩, rfl, hw_is1,
                    by
                      change ((depthDBfsAugmentRaw d).state N x (r + 1) w).dist + 1 = r + 1
                      rw [hw_d1],
                    fun _ ↦ hmp_eq, fun h ↦ by simp at h⟩⟩
              dsimp only
              by_cases he : r + 1 = d
              · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]; exact hgoal _
              · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]; exact hgoal _

/-- Stage B round-by-round invariant of `depthDBfsAugmentRaw d` (`r ≤ d`, round `d + r`). -/
theorem depthDBfsAugmentRaw_stageB {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d) {r : ℕ}
    (hr : r ≤ d) (u : V) :
    let s := (depthDBfsAugmentRaw d).state N x (d + r) u
    (s.hasPath = true →
      s.rootID.isSome = true ∧
      ((s.side = true ∧ s.matchedPort = none ∧ s.acceptedChild = none) ∨
        ∃ p : Fin (G.degree u),
          s.acceptedChild = some p.val ∧
          let w := ((N.port u).symm p).1
          let sw := (depthDBfsAugmentRaw d).state N x (d + r) w
          sw.hasPath = true ∧ sw.dist = s.dist + 1 ∧
          sw.parentPort = some (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val)) ∧
    (d - r < s.dist → s.hasPath = true →
      ∀ p : Fin (G.degree u), s.parentPort = some p.val →
        ((depthDBfsAugmentRaw d).state N x (d + r) ((N.port u).symm p).1).hasPath = true) := by
  have hstatic := depthDBfsAugmentRaw_static N hx d
  have hinitB := depthDBfsAugmentRaw_initB N x hd
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨fun hp ↦ ?_, fun hgt hp p _ ↦ ?_⟩
    · rw [(hinitB u).1] at hp
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
      exact ⟨hp.2, Or.inl ⟨hp.1.1, hp.1.2, (hinitB u).2⟩⟩
    · have hrt : ((depthDBfsAugmentRaw d).state N x d u).rootID.isSome = true := by
        rw [(hinitB u).1] at hp; simp only [Bool.and_eq_true] at hp; exact hp.2
      have hdle := (depthDBfsAugmentRaw_stageA N hx le_rfl u hrt).1
      omega
  | succ r ih =>
    have hge_d : d ≤ d + r := Nat.le_add_right d r
    have hlt_2d : d + r < 2 * d := by omega
    have hnot_lt_d : ¬ d + r < d := by omega
    have hmonoB : ∀ v, ((depthDBfsAugmentRaw d).state N x (d + r) v).hasPath = true →
        ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) v).hasPath = true ∧
        ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) v).acceptedChild =
          ((depthDBfsAugmentRaw d).state N x (d + r) v).acceptedChild := fun v hv ↦ by
      rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
      exact augRecv_monoB d (d + r) (G.degree v) _ _ hge_d hlt_2d hv
    have hdist_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) v).dist =
        ((depthDBfsAugmentRaw d).state N x (d + r) v).dist := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeA N x (d + (r + 1)) (by omega) v).2.1,
        (depthDBfsAugmentRaw_freezeA N x (d + r) hge_d v).2.1]
    have hroot_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) v).rootID =
        ((depthDBfsAugmentRaw d).state N x (d + r) v).rootID := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeA N x (d + (r + 1)) (by omega) v).1,
        (depthDBfsAugmentRaw_freezeA N x (d + r) hge_d v).1]
    have hpar_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) v).parentPort =
        ((depthDBfsAugmentRaw d).state N x (d + r) v).parentPort := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeA N x (d + (r + 1)) (by omega) v).2.2,
        (depthDBfsAugmentRaw_freezeA N x (d + r) hge_d v).2.2]
    constructor
    · intro hp
      by_cases hprev : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath = true
      · obtain ⟨-, hac⟩ := hmonoB u hprev
        obtain ⟨hrt, hcases⟩ := (ih (by omega) u).1 hprev
        refine ⟨hroot_eq u ▸ hrt, ?_⟩
        rcases hcases with ⟨hs, hmp, hnone⟩ | ⟨p, hp_ac, hwhp, hwd, hwpar⟩
        · left
          exact ⟨by rw [(hstatic _ u).2.1, ← (hstatic (d + r) u).2.1]; exact hs,
            by rw [(hstatic _ u).2.2, ← (hstatic (d + r) u).2.2]; exact hmp,
            hac.trans hnone⟩
        · right
          exact ⟨p, hac.trans hp_ac, (hmonoB _ hwhp).1,
            by rw [hdist_eq, hdist_eq]; exact hwd, by rw [hpar_eq]; exact hwpar⟩
      · have hprevF : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath = false := by
          cases h : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath <;> simp_all
        set inc : Fin (G.degree u) → AugMsg := fun p ↦
          augSend d (d + r) (G.degree ((N.port u).symm p).1)
            ((depthDBfsAugmentRaw d).state N x (d + r) ((N.port u).symm p).1)
            (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)
        have hstep : (depthDBfsAugmentRaw d).state N x (d + (r + 1)) u =
            augRecv d (d + r) (G.degree u) ((depthDBfsAugmentRaw d).state N x (d + r) u) inc := by
          rw [← Nat.add_assoc]; rfl
        rw [hstep] at hp ⊢
        unfold augRecv at hp ⊢
        simp only [hnot_lt_d, hlt_2d, hprevF, Bool.not_false, Bool.and_true, ↓reduceIte] at hp ⊢
        cases hcond : (((depthDBfsAugmentRaw d).state N x (d + r) u).rootID.isSome &&
            decide (((depthDBfsAugmentRaw d).state N x (d + r) u).dist = 2 * d - (d + r) - 1)) with
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases he : d + r + 1 = 2 * d <;> simp [he, hprevF] at hp
        | true =>
          simp only [hcond, ↓reduceIte] at hp ⊢
          cases hmin : minFlagPort (G.degree u) inc with
          | none =>
            rw [hmin] at hp
            by_cases he : d + r + 1 = 2 * d <;> simp [he, hprevF] at hp
          | some pval =>
            obtain ⟨hp_lt, hinc_p⟩ := (minFlagPort_spec (G.degree u) inc).1 pval hmin
            set w := ((N.port u).symm ⟨pval, hp_lt⟩).1
            have hw_send : augSend d (d + r) (G.degree w)
                ((depthDBfsAugmentRaw d).state N x (d + r) w)
                (N.port w ⟨u, ((N.port u).symm ⟨pval, hp_lt⟩).2.symm⟩) = AugMsg.flag := hinc_p
            unfold augSend at hw_send
            simp only [hnot_lt_d, hlt_2d, ↓reduceIte] at hw_send
            split_ifs at hw_send with hwc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hwc
            have hwhp1 : ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) w).hasPath = true :=
              (hmonoB w hwc.1.2).1
            have hwd1 : ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) w).dist =
                ((depthDBfsAugmentRaw d).state N x (d + r) u).dist + 1 := by
              rw [hdist_eq w]; omega
            have hwpar1 : ((depthDBfsAugmentRaw d).state N x (d + (r + 1)) w).parentPort =
                some (N.port w ⟨u, ((N.port u).symm ⟨pval, hp_lt⟩).2.symm⟩).val := by
              rw [hpar_eq w]; exact hwc.2
            by_cases he : d + r + 1 = 2 * d <;>
              simp only [he, ↓reduceIte] <;>
              exact ⟨hcond.1, Or.inr ⟨⟨pval, hp_lt⟩, rfl, hwhp1, hwd1, hwpar1⟩⟩
    · intro hgt hp p hpp
      set par := ((N.port u).symm p).1
      have hprev_hp : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath = true := by
        by_contra hnp
        have hprevF : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath = false := by
          cases h : ((depthDBfsAugmentRaw d).state N x (d + r) u).hasPath <;> simp_all
        rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ] at hp
        unfold augRecv at hp
        have hneq : ((depthDBfsAugmentRaw d).state N x (d + r) u).dist ≠ 2 * d - (d + r) - 1 := by
          rw [← hdist_eq u]; omega
        simp only [hnot_lt_d, hlt_2d, hprevF, Bool.not_false, Bool.and_true, hneq, decide_false,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases he : d + r + 1 = 2 * d <;> simp [he, hprevF] at hp
      by_cases hgt_prev : d - r < ((depthDBfsAugmentRaw d).state N x (d + r) u).dist
      · exact (hmonoB par ((ih (by omega) u).2 hgt_prev hprev_hp p (hpar_eq u ▸ hpp))).1
      · have hdu_eq : ((depthDBfsAugmentRaw d).state N x (d + r) u).dist = d - r := by
          rw [hdist_eq u] at hgt; omega
        by_cases hpar_hp : ((depthDBfsAugmentRaw d).state N x (d + r) par).hasPath = true
        · exact (hmonoB par hpar_hp).1
        · have hparF : ((depthDBfsAugmentRaw d).state N x (d + r) par).hasPath = false := by
            cases h : ((depthDBfsAugmentRaw d).state N x (d + r) par).hasPath <;> simp_all
          have hu_rt_d : ((depthDBfsAugmentRaw d).state N x d u).rootID.isSome = true := by
            have h1 := ((ih (by omega) u).1 hprev_hp).1
            rwa [(depthDBfsAugmentRaw_freezeA N x (d + r) hge_d u).1] at h1
          have hdu_d : 0 < ((depthDBfsAugmentRaw d).state N x d u).dist := by
            rw [← (depthDBfsAugmentRaw_freezeA N x (d + r) hge_d u).2.1]; omega
          obtain ⟨p', hp'eq, hpar_rt_d, hpar_dist_d, -, -⟩ :=
            (depthDBfsAugmentRaw_stageA N hx le_rfl u hu_rt_d).2.2.2 hdu_d
          have hpp_d : ((depthDBfsAugmentRaw d).state N x d u).parentPort = some p.val := by
            rw [← (depthDBfsAugmentRaw_freezeA N x (d + (r + 1)) (by omega) u).2.2]; exact hpp
          have hp_eq : p' = p := by ext; exact Option.some.inj (hp'eq.symm.trans hpp_d)
          rcases hp_eq with rfl
          have hpar_rt : ((depthDBfsAugmentRaw d).state N x (d + r) par).rootID.isSome = true := by
            rw [(depthDBfsAugmentRaw_freezeA N x (d + r) hge_d par).1]; exact hpar_rt_d
          have hpar_dist : ((depthDBfsAugmentRaw d).state N x (d + r) par).dist =
              2 * d - (d + r) - 1 := by
            rw [(depthDBfsAugmentRaw_freezeA N x (d + r) hge_d par).2.1]
            have hpar_d' : ((depthDBfsAugmentRaw d).state N x d par).dist + 1 =
                ((depthDBfsAugmentRaw d).state N x d u).dist := hpar_dist_d
            have hdu_d' : ((depthDBfsAugmentRaw d).state N x d u).dist = d - r := by
              rw [← (depthDBfsAugmentRaw_freezeA N x (d + r) hge_d u).2.1]; exact hdu_eq
            omega
          let qpar : Fin (G.degree par) := N.port par ⟨u, ((N.port u).symm p').2.symm⟩
          have hqpar_sub : (N.port par).symm qpar = ⟨u, ((N.port u).symm p').2.symm⟩ :=
            (N.port par).symm_apply_apply _
          have hrev_port : (N.port u ⟨par, ((N.port u).symm p').2⟩).val = p'.val := by
            have : N.port u ⟨par, ((N.port u).symm p').2⟩ = p' := (N.port u).apply_symm_apply p'
            exact congrArg Fin.val this
          have hflag : augSend d (d + r) (G.degree u)
              ((depthDBfsAugmentRaw d).state N x (d + r) u)
              (N.port u ⟨par, ((N.port u).symm p').2⟩) = AugMsg.flag := by
            unfold augSend
            have hell : ((depthDBfsAugmentRaw d).state N x (d + r) u).dist = 2 * d - (d + r) := by
              omega
            have hpu : ((depthDBfsAugmentRaw d).state N x (d + r) u).parentPort = some p'.val := by
              rw [(depthDBfsAugmentRaw_freezeA N x (d + r) hge_d u).2.2]; exact hpp_d
            simp only [hnot_lt_d, hlt_2d, hell, hprev_hp, hpu, hrev_port, decide_true,
              Bool.and_self, ↓reduceIte]
          have hflag_q : augSend d (d + r) (G.degree ((N.port par).symm qpar).1)
              ((depthDBfsAugmentRaw d).state N x (d + r) ((N.port par).symm qpar).1)
              (N.port ((N.port par).symm qpar).1 ⟨par, ((N.port par).symm qpar).2.symm⟩) =
              AugMsg.flag := by
            rw [hqpar_sub]; exact hflag
          have hmin_some : (minFlagPort (G.degree par) fun q ↦
              augSend d (d + r) (G.degree ((N.port par).symm q).1)
                ((depthDBfsAugmentRaw d).state N x (d + r) ((N.port par).symm q).1)
                (N.port ((N.port par).symm q).1 ⟨par, ((N.port par).symm q).2.symm⟩)).isSome :=
            (minFlagPort_spec (G.degree par) _).2 ⟨qpar, hflag_q⟩
          rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
          unfold augRecv
          simp only [hnot_lt_d, hlt_2d, hpar_rt, hpar_dist, decide_true, hparF, Bool.not_false,
            Bool.and_self, ↓reduceIte]
          cases hmf : minFlagPort (G.degree par) _ with
          | none => rw [hmf] at hmin_some; simp at hmin_some
          | some _ => by_cases he : d + r + 1 = 2 * d <;> simp [he]

/-- Stage C round-by-round invariant of `depthDBfsAugmentRaw d` (`r ≤ d`, round `2 * d + r`). -/
theorem depthDBfsAugmentRaw_stageC {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {uid : V → ℕ} {side : V → Bool} {M : G.Subgraph}
    {x : V → LocalBipartiteMatchingInput}
    (hx : IsValidBipartiteMatchingInput N uid side M x) {d : ℕ} (hd : 1 ≤ d) {r : ℕ}
    (hr : r ≤ d) (u : V) :
    let s := (depthDBfsAugmentRaw d).state N x (2 * d + r) u
    (s.onAugPath = true →
      s.hasPath = true ∧ s.dist ≤ r ∧
      (0 < s.dist → ∃ p : Fin (G.degree u),
        s.parentPort = some p.val ∧
        let par := ((N.port u).symm p).1
        let spar := (depthDBfsAugmentRaw d).state N x (2 * d + r) par
        spar.onAugPath = true ∧
        spar.acceptedChild = some (N.port par ⟨u, ((N.port u).symm p).2.symm⟩).val)) ∧
    (s.dist < r → s.onAugPath = true →
      ∀ p : Fin (G.degree u), s.acceptedChild = some p.val →
        ((depthDBfsAugmentRaw d).state N x (2 * d + r)
          ((N.port u).symm p).1).onAugPath = true) := by
  have hinitC := depthDBfsAugmentRaw_initC N x hd
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨fun ho ↦ ?_, fun hlt ↦ by omega⟩
    rw [hinitC u, Bool.and_eq_true, beq_iff_eq] at ho
    exact ⟨ho.2, by omega, fun h ↦ by omega⟩
  | succ r ih =>
    have h1 : ¬ 2 * d + r < d := by omega
    have h2 : ¬ 2 * d + r < 2 * d := by omega
    have h3 : 2 * d + r < 3 * d := by omega
    have hmonoC : ∀ v, ((depthDBfsAugmentRaw d).state N x (2 * d + r) v).onAugPath = true →
        ((depthDBfsAugmentRaw d).state N x (2 * d + (r + 1)) v).onAugPath = true := fun v hv ↦ by
      rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
      exact augRecv_monoC d (2 * d + r) (G.degree v) _ _ (by omega) h3 hv
    have hdist_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (2 * d + (r + 1)) v).dist =
        ((depthDBfsAugmentRaw d).state N x (2 * d + r) v).dist := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeA N x (2 * d + (r + 1)) (by omega) v).2.1,
        (depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) v).2.1]
    have hpar_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (2 * d + (r + 1)) v).parentPort =
        ((depthDBfsAugmentRaw d).state N x (2 * d + r) v).parentPort := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeA N x (2 * d + (r + 1)) (by omega) v).2.2,
        (depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) v).2.2]
    have hhp_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (2 * d + (r + 1)) v).hasPath =
        ((depthDBfsAugmentRaw d).state N x (2 * d + r) v).hasPath := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeB N x (2 * d + (r + 1)) (by omega) v).1,
        (depthDBfsAugmentRaw_freezeB N x (2 * d + r) (by omega) v).1]
    have hac_eq : ∀ v, ((depthDBfsAugmentRaw d).state N x (2 * d + (r + 1)) v).acceptedChild =
        ((depthDBfsAugmentRaw d).state N x (2 * d + r) v).acceptedChild := fun v ↦ by
      rw [(depthDBfsAugmentRaw_freezeB N x (2 * d + (r + 1)) (by omega) v).2,
        (depthDBfsAugmentRaw_freezeB N x (2 * d + r) (by omega) v).2]
    constructor
    · intro ho
      by_cases hprev : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath = true
      · obtain ⟨hhp, hdle, hdpos⟩ := (ih (by omega) u).1 hprev
        refine ⟨hhp_eq u ▸ hhp, by rw [hdist_eq u]; omega, fun hpos ↦ ?_⟩
        rw [hdist_eq u] at hpos
        obtain ⟨p, hp, hpar_on, hpar_ac⟩ := hdpos hpos
        exact ⟨p, (hpar_eq u).trans hp, hmonoC _ hpar_on, (hac_eq _).trans hpar_ac⟩
      · have hprevF : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath = false := by
          cases h : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath <;> simp_all
        rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ] at ho
        unfold augRecv at ho
        simp only [h1, h2, h3, ↓reduceIte] at ho
        cases hcond : (((depthDBfsAugmentRaw d).state N x (2 * d + r) u).rootID.isSome &&
            decide (((depthDBfsAugmentRaw d).state N x (2 * d + r) u).dist =
              2 * d + r - 2 * d + 1)) with
        | false =>
          rw [hcond] at ho
          simp only [Bool.false_eq_true, ↓reduceIte] at ho
          rw [hprevF] at ho; exact nomatch ho
        | true =>
          rw [hcond] at ho
          simp only [↓reduceIte] at ho
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hpp : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).parentPort with
          | none =>
            rw [hpp] at ho
            dsimp only at ho
            rw [hprevF] at ho; exact nomatch ho
          | some pval =>
            rw [hpp] at ho
            dsimp only at ho
            by_cases hp_lt : pval < G.degree u
            · simp only [hp_lt, ↓reduceDIte] at ho
              by_cases hflag : augSend d (2 * d + r)
                  (G.degree ((N.port u).symm ⟨pval, hp_lt⟩).1)
                  ((depthDBfsAugmentRaw d).state N x (2 * d + r)
                    ((N.port u).symm ⟨pval, hp_lt⟩).1)
                  (N.port ((N.port u).symm ⟨pval, hp_lt⟩).1
                    ⟨u, ((N.port u).symm ⟨pval, hp_lt⟩).2.symm⟩) = AugMsg.flag
              · set par := ((N.port u).symm ⟨pval, hp_lt⟩).1
                unfold augSend at hflag
                simp only [h1, h2, h3, ↓reduceIte] at hflag
                split_ifs at hflag with hpc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
                have hpar_hp : ((depthDBfsAugmentRaw d).state N x (2 * d) par).hasPath = true := by
                  rw [← (depthDBfsAugmentRaw_freezeB N x (2 * d + r) (by omega) par).1]
                  exact ((ih (by omega) par).1 hpc.1.2).1
                have hpar_ac_2d : ((depthDBfsAugmentRaw d).state N x (2 * d) par).acceptedChild =
                    some (N.port par ⟨u, ((N.port u).symm ⟨pval, hp_lt⟩).2.symm⟩).val := by
                  rw [← (depthDBfsAugmentRaw_freezeB N x (2 * d + r) (by omega) par).2]; exact hpc.2
                have hu_hp_2d : ((depthDBfsAugmentRaw d).state N x (2 * d) u).hasPath = true := by
                  have h2d_eq : d + d = 2 * d := by omega
                  have hb := (depthDBfsAugmentRaw_stageB N hx hd le_rfl par).1
                    (h2d_eq.symm ▸ hpar_hp)
                  rcases hb.2 with ⟨-, -, hnone⟩ | ⟨q, hq_ac, hq_hp, -, -⟩
                  · rw [h2d_eq, hpar_ac_2d] at hnone; exact nomatch hnone
                  · rw [h2d_eq, hpar_ac_2d] at hq_ac
                    have hq_eq : q = N.port par ⟨u, ((N.port u).symm ⟨pval, hp_lt⟩).2.symm⟩ := by
                      ext; exact Option.some.inj hq_ac.symm
                    have hnb_eq : ((N.port par).symm q).1 = u := by simp [hq_eq]
                    rw [h2d_eq, hnb_eq] at hq_hp
                    exact hq_hp
                refine ⟨(depthDBfsAugmentRaw_freezeB N x (2 * d + (r + 1)) (by omega) u).1.trans
                  hu_hp_2d, by rw [hdist_eq u]; omega,
                  fun _ ↦ ⟨⟨pval, hp_lt⟩, (hpar_eq u).trans hpp, hmonoC par hpc.1.2,
                    (hac_eq par).trans hpc.2⟩⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hflag)] at ho
                rw [hprevF] at ho; exact nomatch ho
            · rw [dite_eq_right_of_eq_false (eq_false hp_lt)] at ho
              rw [hprevF] at ho; exact nomatch ho
    · intro hlt ho p hp_ac
      set ch := ((N.port u).symm p).1
      have hu_prev : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath = true := by
        by_contra hno
        have hprevF : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath = false := by
          cases h : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).onAugPath <;> simp_all
        rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ] at ho
        unfold augRecv at ho
        have hneq : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).dist ≠
            2 * d + r - 2 * d + 1 := by
          rw [← hdist_eq u]; omega
        simp only [h1, h2, h3, hneq, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at ho
        simp [hprevF] at ho
      by_cases hlt_prev : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).dist < r
      · exact hmonoC ch ((ih (by omega) u).2 hlt_prev hu_prev p (hac_eq u ▸ hp_ac))
      · have hdu_eq : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).dist = r := by
          rw [hdist_eq u] at hlt; omega
        have h2d_eq : d + d = 2 * d := by omega
        have hu_hp_2d : ((depthDBfsAugmentRaw d).state N x (2 * d) u).hasPath = true := by
          rw [← (depthDBfsAugmentRaw_freezeB N x (2 * d + r) (by omega) u).1]
          exact ((ih (by omega) u).1 hu_prev).1
        have hb := (depthDBfsAugmentRaw_stageB N hx hd le_rfl u).1 (h2d_eq.symm ▸ hu_hp_2d)
        have hu_ac_2d : ((depthDBfsAugmentRaw d).state N x (2 * d) u).acceptedChild =
            some p.val := by
          rw [← (depthDBfsAugmentRaw_freezeB N x (2 * d + (r + 1)) (by omega) u).2]; exact hp_ac
        rcases hb.2 with ⟨-, -, hnone⟩ | ⟨p', hp'ac, hch_hp, hch_dist, hch_par⟩
        · rw [h2d_eq, hu_ac_2d] at hnone; exact nomatch hnone
        · rw [h2d_eq, hu_ac_2d] at hp'ac
          have hp_eq : p' = p := by ext; exact Option.some.inj hp'ac.symm
          rcases hp_eq with rfl
          rw [h2d_eq] at hch_hp hch_dist hch_par
          have hch_rt :
              ((depthDBfsAugmentRaw d).state N x (2 * d + r) ch).rootID.isSome = true := by
            rw [(depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) ch).1,
              ← (depthDBfsAugmentRaw_freezeA N x (2 * d) (by omega) ch).1]
            have h1 := ((depthDBfsAugmentRaw_stageB N hx hd le_rfl ch).1 (h2d_eq.symm ▸ hch_hp)).1
            rwa [h2d_eq] at h1
          have hch_dist_r : ((depthDBfsAugmentRaw d).state N x (2 * d + r) ch).dist =
              2 * d + r - 2 * d + 1 := by
            rw [(depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) ch).2.1,
              ← (depthDBfsAugmentRaw_freezeA N x (2 * d) (by omega) ch).2.1, hch_dist,
              (depthDBfsAugmentRaw_freezeA N x (2 * d) (by omega) u).2.1,
              ← (depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) u).2.1]
            omega
          let qrev : Fin (G.degree ch) := N.port ch ⟨u, ((N.port u).symm p').2.symm⟩
          have hch_par_r : ((depthDBfsAugmentRaw d).state N x (2 * d + r) ch).parentPort =
              some qrev.val := by
            rw [(depthDBfsAugmentRaw_freezeA N x (2 * d + r) (by omega) ch).2.2,
              ← (depthDBfsAugmentRaw_freezeA N x (2 * d) (by omega) ch).2.2]
            exact hch_par
          have hqrev_sub : (N.port ch).symm qrev = ⟨u, ((N.port u).symm p').2.symm⟩ :=
            (N.port ch).symm_apply_apply _
          have hrev_p : (N.port u ⟨ch, ((N.port u).symm p').2⟩).val = p'.val := by
            have : N.port u ⟨ch, ((N.port u).symm p').2⟩ = p' := (N.port u).apply_symm_apply p'
            exact congrArg Fin.val this
          rw [← Nat.add_assoc, depthDBfsAugmentRaw_state_succ]
          unfold augRecv
          simp only [h1, h2, h3, hch_rt, hch_dist_r, decide_true, Bool.and_self, hch_par_r,
            qrev.isLt, ↓reduceIte, ↓reduceDIte]
          have hsend_u : augSend d (2 * d + r) (G.degree u)
              ((depthDBfsAugmentRaw d).state N x (2 * d + r) u)
              (N.port u ⟨ch, ((N.port u).symm p').2⟩) = AugMsg.flag := by
            unfold augSend
            have hd_sub : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).dist =
                2 * d + r - 2 * d := by omega
            have hac_r : ((depthDBfsAugmentRaw d).state N x (2 * d + r) u).acceptedChild =
                some p'.val := (hac_eq u).symm.trans hp_ac
            simp only [h1, h2, h3, hd_sub, hu_prev, hac_r, hrev_p, decide_true, Bool.and_self,
              ↓reduceIte]
          have hinc_eq : augSend d (2 * d + r) (G.degree ((N.port ch).symm qrev).1)
              ((depthDBfsAugmentRaw d).state N x (2 * d + r) ((N.port ch).symm qrev).1)
              (N.port ((N.port ch).symm qrev).1 ⟨ch, ((N.port ch).symm qrev).2.symm⟩) =
              AugMsg.flag := by
            rw [hqrev_sub]; exact hsend_u
          have hfin_eq : (⟨qrev.val, qrev.isLt⟩ : Fin (G.degree ch)) = qrev := rfl
          simp only [hfin_eq, hinc_eq, ↓reduceIte]

end Papers.arxiv_2011_10014
