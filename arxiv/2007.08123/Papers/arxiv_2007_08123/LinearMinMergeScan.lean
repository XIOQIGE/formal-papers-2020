module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinMergeInit
import Mathlib.Tactic.Linarith

/-!
# Singly-Linked Unimodal Scans for `O(n)` Convex-Hull Merge (`LinearMinMergeScan`)

Implements and verifies the singly-linked-list deletion accounting (`chainPot`, `ListInv`,
`tailAfter`, `ListInv.deleteAfter_spec`) and the unimodal `P₁`/`P₂` adjacency-list scans
(`scanP1LoopM`, `scanP2LoopM`) used by `mergeConvexHullsM` in `LinearMinMerge`.

## Main definitions
* `scanP1LoopM`, `scanP2LoopM`: unimodal `O(1)`-amortized scans on `u`'s `P₁`-list and `v`'s
  `P₂`-list deleting dead half-edges after `anchor`.
* `chainPot`, `ListInv`, `tailAfter`: potential function and singly-linked list invariant.

## Main results
* `scanP1LoopM_spec`, `scanP2LoopM_spec`: exact potential accounting `time + pot' = 1 + pot`,
  `ListInv` preservation, and optimality of the returned candidate under `bridgeBeat`.
* `array_push_lt`, `array_push_eq`: array push indexing helpers shared with corridor extraction.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Unimodal scan loops (`scanP1LoopM`, `scanP2LoopM`) -/

/-- Unimodal scan of `u`'s `P₁` singly-linked list after `anchor`, deleting dead half-edges in
`O(1)` amortized ticks per deletion and returning the `bridgeBeat`-best candidate. -/
noncomputable def scanP1LoopM (H : Array Point2D) (g : MergeGraph)
    (u v : ℕ) (anchor : Option ℕ) : ℕ → MergeState → TimeM ℕ (MergeState × Option ℕ)
  | 0, st => do TimeM.tick 1; pure (st, getAfter st u anchor)
  | fuel + 1, st => do
      TimeM.tick 1
      match getAfter st u anchor with
      | none => pure (st, none)
      | some c =>
        let x := g.dst[c]!
        if ccwRank g.n u x < ccwRank g.n u v then
          scanP1LoopM H g u v anchor fuel (deleteAfter st u anchor c)
        else
          match st.next[c]! with
          | none => pure (st, some c)
          | some c' =>
            let x' := g.dst[c']!
            if lexPosBool (orient3D H[u]! H[v]! H[x']! H[x]!) then
              scanP1LoopM H g u v anchor fuel (deleteAfter st u anchor c)
            else
              pure (st, some c)

/-- Symmetric unimodal scan of `v`'s `P₂` singly-linked list after `anchor`. -/
noncomputable def scanP2LoopM (H : Array Point2D) (g : MergeGraph)
    (u v : ℕ) (anchor : Option ℕ) : ℕ → MergeState → TimeM ℕ (MergeState × Option ℕ)
  | 0, st => do TimeM.tick 1; pure (st, getAfter st v anchor)
  | fuel + 1, st => do
      TimeM.tick 1
      match getAfter st v anchor with
      | none => pure (st, none)
      | some c =>
        let y := g.dst[c]!
        if cwRank g.n v y < cwRank g.n v u then
          scanP2LoopM H g u v anchor fuel (deleteAfter st v anchor c)
        else
          match st.next[c]! with
          | none => pure (st, some c)
          | some c' =>
            let y' := g.dst[c']!
            if lexPosBool (orient3D H[u]! H[v]! H[y']! H[y]!) then
              scanP2LoopM H g u v anchor fuel (deleteAfter st v anchor c)
            else
              pure (st, some c)

/-! ### Section 2: Singly-linked list deletion & potential accounting -/

/-- Potential equal to the total length of all `n` singly-linked adjacency lists. -/
def chainPot (n : ℕ) (st : MergeState) : ℕ :=
  ((List.range n).map (fun u ↦ (chainAux st.next n st.head[u]!).length)).sum

/-- Setting index `i < a.size` in `a` reads back the written value `v` via `getElem!`. -/
theorem array_set!_eq {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp only [Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ _ (by simp only [Array.size_setIfInBounds]; exact hi),
    Array.getElem_setIfInBounds_self (by simp only [Array.size_setIfInBounds]; exact hi)]

/-- Setting index `i` leaves every distinct index `j ≠ i` unchanged under `getElem!`. -/
theorem array_set!_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ _ (by simp only [Array.size_setIfInBounds]; exact hj),
      getElem!_pos a j hj, Array.getElem_setIfInBounds_ne hj hne]
  · rw [getElem!_neg _ _ (by simp only [Array.size_setIfInBounds]; exact hj),
      getElem!_neg a j hj]

/-- Pushing onto an array preserves all existing indices `i < a.size` under `getElem!`. -/
theorem array_push_lt {α : Type*} [Inhabited α] (a : Array α) (x : α) {i : ℕ}
    (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hi, ← getElem!_pos a i hi]

/-- Reading index `a.size` after `a.push x` yields `x` under `getElem!`. -/
theorem array_push_eq {α : Type*} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]

private theorem chainAux_eq_of_ge_budget (next : Array (Option ℕ)) (key : ℕ → ℕ) (bound : ℕ)
    (hstep : ∀ c c' : ℕ, next[c]! = some c' → key c < key c')
    (hbnd : ∀ c c' : ℕ, next[c]! = some c' → key c' < bound)
    {cur : Option ℕ} {f₁ f₂ : ℕ}
    (h1 : ∀ c, cur = some c → key c < bound ∧ bound ≤ key c + f₁)
    (h2 : ∀ c, cur = some c → key c < bound ∧ bound ≤ key c + f₂) :
    chainAux next f₁ cur = chainAux next f₂ cur := by
  have hup : ∀ (d f : ℕ), (∀ c, cur = some c → key c < bound ∧ bound ≤ key c + f) →
      chainAux next (f + d) cur = chainAux next f cur := by
    intro d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro f hf
      rw [show f + (d + 1) = (f + d) + 1 by omega]
      rw [chainAux_eq_of_strict_key next key bound hstep hbnd (f + d) cur
        (fun c hc ↦ ⟨(hf c hc).1, by have := (hf c hc).2; omega⟩)]
      exact ih f hf
  rcases le_total f₁ f₂ with hle | hle
  · rw [show f₂ = f₁ + (f₂ - f₁) by omega, hup (f₂ - f₁) f₁ h1]
  · rw [show f₁ = f₂ + (f₁ - f₂) by omega, hup (f₁ - f₂) f₂ h2]

private theorem sum_map_range_change (n u : ℕ) (hu : u < n) (f₁ f₂ : ℕ → ℕ)
    (hother : ∀ v < n, v ≠ u → f₁ v = f₂ v) (hat : f₁ u + 1 = f₂ u) :
    ((List.range n).map f₁).sum + 1 = ((List.range n).map f₂).sum := by
  have haux : ∀ k ≤ n,
      (u < k → ((List.range k).map f₁).sum + 1 = ((List.range k).map f₂).sum) ∧
      (k ≤ u → ((List.range k).map f₁).sum = ((List.range k).map f₂).sum) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun h ↦ by omega, fun _ ↦ rfl⟩
    | succ k ih =>
      intro hk
      have hrec := ih (by omega)
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      constructor
      · intro huk
        by_cases hku : k = u
        · subst hku; have := hrec.2 le_rfl; omega
        · have := hrec.1 (by omega); have := hother k (by omega) hku; omega
      · intro hku
        have := hrec.2 (by omega); have := hother k (by omega) (by omega); omega
  exact (haux n le_rfl).1 hu

/-- Singly-linked list invariant preserved across every deletion during corridor tracing. -/
structure ListInv (g : MergeGraph) (T_true : ArcTri) (st : MergeState) : Prop where
  /-- Length of `head` equals `g.n`. -/
  head_sz : st.head.size = g.n
  /-- Length of `next` equals `g.src.size`. -/
  next_sz : st.next.size = g.src.size
  /-- Every list head at `u < g.n` is a valid half-edge originating at `u`. -/
  head_ok : ∀ u < g.n, ∀ h, st.head[u]! = some h → h < g.src.size ∧ g.src[h]! = u
  /-- Every `next` link stays at the same source vertex and strictly increases `rankOf`. -/
  next_ok : ∀ h < g.src.size, ∀ h', st.next[h]! = some h' →
    h' < g.src.size ∧ g.src[h']! = g.src[h]! ∧
    rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! < rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!
  /-- Every half-edge belonging to `T_true` remains alive in its vertex's list. -/
  true_alive : ∀ h < g.src.size, T_true.HasUndirEdge g.src[h]! g.dst[h]! →
    h ∈ chainAux st.next g.n st.head[g.src[h]!]!

/-- Every `rankOf` value is strictly less than `n` when `0 < n`. -/
theorem rankOf_lt_n {n : ℕ} (hn : 0 < n) (b : Bool) (u x : ℕ) :
    rankOf n b u x < n := by
  simp only [rankOf_eq, ccwRank_mod_eq, cwRank_mod_eq]; split_ifs <;> exact Nat.mod_lt _ hn

/-- `ListInv` implies `st.next` strictly increases `rankOf` at every index. -/
theorem ListInv.step_key {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) :
    ∀ a b : ℕ, st.next[a]! = some b →
      rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! < rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! := by
  intro a b hab
  by_cases ha : a < g.src.size
  · exact (hinv.next_ok a ha b hab).2.2
  · rw [getElem!_neg _ _ (by rw [hinv.next_sz]; omega)] at hab; simp at hab

/-- Every half-edge reachable in `u`'s list is in bounds and has source `u`. -/
theorem ListInv.chain_mem_info {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) {u : ℕ} (hu : u < g.n) {h : ℕ}
    (hm : h ∈ chainAux st.next g.n st.head[u]!) : h < g.src.size ∧ g.src[h]! = u :=
  mem_chainAux_of_step (P := fun x ↦ x < g.src.size ∧ g.src[x]! = u)
    (fun c c' hc hcc' ↦ ⟨(hinv.next_ok c hc.1 c' hcc').1,
      (hinv.next_ok c hc.1 c' hcc').2.1.trans hc.2⟩)
    g.n st.head[u]! (fun c hc ↦ hinv.head_ok u hu c hc) h hm

/-- Splitting a strictly rank-ordered chain at a member `a` yields a prefix of strictly smaller
ranks followed by `a :: chainAux st.next g.n st.next[a]!`. -/
theorem ListInv.chain_split_at {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) (hn : 0 < g.n) :
    ∀ (fuel : ℕ) (cur : Option ℕ) (a : ℕ),
      (∀ c, cur = some c → g.n ≤ rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! + fuel) →
      a ∈ chainAux st.next fuel cur →
      ∃ pfx, chainAux st.next fuel cur = pfx ++ a :: chainAux st.next g.n st.next[a]! ∧
        a ∉ pfx ∧ ∀ x ∈ pfx,
          rankOf g.n g.isP1[x]! g.src[x]! g.dst[x]! <
          rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hm; simp [chainAux_zero] at hm
  | succ f ih =>
    intro cur a hbud hm
    cases cur with
    | none => simp [chainAux_none] at hm
    | some c =>
      simp only [chainAux_succ_some, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · refine ⟨[], ?_, List.not_mem_nil, fun _ h ↦ by simp at h⟩
        simp only [List.nil_append, chainAux_succ_some]
        congr 1
        exact chainAux_eq_of_ge_budget st.next
          (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
          hinv.step_key (fun _ b _ ↦ rankOf_lt_n hn _ _ _)
          (fun c' hc' ↦ ⟨rankOf_lt_n hn _ _ _,
            by have := hinv.step_key a c' hc'; have := hbud a rfl; omega⟩)
          (fun c' _ ↦ ⟨rankOf_lt_n hn _ _ _, by omega⟩)
      · obtain ⟨pfx, heq, hnm, hlt⟩ := ih st.next[c]! a
          (fun c' hc' ↦ by have := hinv.step_key c c' hc'; have := hbud c rfl; omega) hm'
        have hca : rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! <
            rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! :=
          mem_chainAux_of_step
            (P := fun z ↦ rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! <
              rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)
            (fun x y hx hxy ↦ lt_trans hx (hinv.step_key x y hxy)) f st.next[c]!
            (fun c' hc' ↦ hinv.step_key c c' hc') a hm'
        refine ⟨c :: pfx, by simp [chainAux_succ_some, heq],
          by simp only [List.mem_cons, not_or]; exact ⟨fun h ↦ by subst h; omega, hnm⟩,
          fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hca
        · exact hlt x hx'

/-- Tail after `anchor` inside `u`'s singly-linked list. -/
def tailAfter (g : MergeGraph) (st : MergeState) (u : ℕ) (anchor : Option ℕ) : List ℕ :=
  chainAux st.next g.n (getAfter st u anchor)

/-- Any half-edge `h` in `u`'s list whose rank exceeds `anchor`'s rank lies in `tailAfter`. -/
theorem ListInv.mem_tailAfter_of_rank_gt {g : MergeGraph} {T_true : ArcTri}
    {st : MergeState} (hinv : ListInv g T_true st) (hn : 0 < g.n) {u : ℕ} (_hu : u < g.n)
    {anchor : Option ℕ}
    (hanc : ∀ a, anchor = some a → a ∈ chainAux st.next g.n st.head[u]!)
    {h : ℕ} (hm : h ∈ chainAux st.next g.n st.head[u]!)
    (hgt : ∀ a, anchor = some a →
      rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! < rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]!) :
    h ∈ tailAfter g st u anchor := by
  cases anchor with
  | none => exact hm
  | some a =>
    obtain ⟨pfx, heq, _, hlt⟩ := hinv.chain_split_at hn g.n st.head[u]! a
      (fun _ _ ↦ by omega) (hanc a rfl)
    rw [heq, List.mem_append, List.mem_cons] at hm
    have hgt_a := hgt a rfl
    rcases hm with hp | rfl | ht
    · have := hlt h hp; omega
    · omega
    · exact ht

/-- Deleting a dead half-edge immediately after `anchor` preserves `ListInv`, decreases
`chainPot` by exactly `1`, and pops `c` from `tailAfter`. -/
theorem ListInv.deleteAfter_spec {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) (hn : 0 < g.n) {u : ℕ} (hu : u < g.n)
    {anchor : Option ℕ}
    (hanc : ∀ a, anchor = some a → a ∈ chainAux st.next g.n st.head[u]!)
    {c : ℕ} (hget : getAfter st u anchor = some c)
    (hdead : ¬ T_true.HasUndirEdge g.src[c]! g.dst[c]!) :
    let st' := deleteAfter st u anchor c
    ListInv g T_true st' ∧
    chainPot g.n st' + 1 = chainPot g.n st ∧
    (∀ a, anchor = some a → a ∈ chainAux st'.next g.n st'.head[u]!) ∧
    tailAfter g st u anchor = c :: tailAfter g st' u anchor ∧
    st'.edgeL = st.edgeL ∧ st'.edgeR = st.edgeR ∧ st'.apex = st.apex ∧
    st'.leftE = st.leftE ∧ st'.rightE = st.rightE := by
  cases anchor with
  | none =>
    simp only [getAfter_eq] at hget
    simp only [deleteAfter_eq]
    set st' : MergeState := { st with head := st.head.set! u st.next[c]! }
    have hc_ok := hinv.head_ok u hu c hget
    have hch_u : chainAux st.next g.n st.head[u]! = c :: chainAux st'.next g.n st'.head[u]! := by
      rw [hget]; simp only [st', array_set!_eq st.head u _ (by rw [hinv.head_sz]; exact hu)]
      rw [← chainAux_succ_bound st.next (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
        hinv.step_key (fun _ b _ ↦ rankOf_lt_n hn _ _ _) (fun _ _ ↦ rankOf_lt_n hn _ _ _)]
      rfl
    have hch_ne : ∀ v < g.n, v ≠ u →
        chainAux st'.next g.n st'.head[v]! = chainAux st.next g.n st.head[v]! := by
      intro v _ hne; simp only [st', array_set!_ne st.head u v _ hne.symm]
    have hpot : chainPot g.n st' + 1 = chainPot g.n st :=
      sum_map_range_change g.n u hu _ _ (fun v hv hne ↦ congrArg List.length (hch_ne v hv hne))
        (by rw [hch_u]; simp)
    refine ⟨⟨by simp [st', Array.size_setIfInBounds, hinv.head_sz], hinv.next_sz, ?_,
      hinv.next_ok, ?_⟩, hpot, fun _ h ↦ by simp at h, ?_,
      trivial, trivial, trivial, trivial, trivial⟩
    · intro v hv h hh
      by_cases hvu : u = v
      · subst hvu; simp only [st', array_set!_eq st.head u _ (by rw [hinv.head_sz]; exact hv)] at hh
        have := hinv.next_ok c hc_ok.1 h hh
        exact ⟨this.1, this.2.1.trans hc_ok.2⟩
      · simp only [st', array_set!_ne st.head u v _ hvu] at hh
        exact hinv.head_ok v hv h hh
    · intro h hh hE
      have hm := hinv.true_alive h hh hE
      by_cases hsu : g.src[h]! = u
      · rw [hsu] at hm ⊢
        rw [hch_u, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact (hdead hE).elim
        · exact hm'
      · have hsb : g.src[h]! < g.n := by
          by_contra hge
          rw [getElem!_neg _ _ (by rw [hinv.head_sz]; omega)] at hm
          cases hgn' : g.n <;> simp [chainAux_none, default,
            hgn'] at hm
        rwa [hch_ne _ hsb hsu]
    · simp only [tailAfter, getAfter_eq]; exact hch_u
  | some a =>
    simp only [getAfter_eq] at hget
    simp only [deleteAfter_eq]
    set st' : MergeState := { st with next := st.next.set! a st.next[c]! }
    have ha_mem := hanc a rfl
    have ha_ok := hinv.chain_mem_info hu ha_mem
    have hc_ok := hinv.next_ok a ha_ok.1 c hget
    have hnext_ok' : ∀ h < g.src.size, ∀ h', st'.next[h]! = some h' →
        h' < g.src.size ∧ g.src[h']! = g.src[h]! ∧
        rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
          rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']! := by
      intro h hh h' hh'
      by_cases hha : a = h
      · subst hha
        simp only [st', array_set!_eq st.next a _ (by rw [hinv.next_sz]; exact hh)] at hh'
        have hc' := hinv.next_ok c hc_ok.1 h' hh'
        exact ⟨hc'.1, hc'.2.1.trans hc_ok.2.1, lt_trans hc_ok.2.2 hc'.2.2⟩
      · simp only [st', array_set!_ne st.next a h _ hha] at hh'
        exact hinv.next_ok h hh h' hh'
    have hstep' : ∀ x y : ℕ, st'.next[x]! = some y →
        rankOf g.n g.isP1[x]! g.src[x]! g.dst[x]! < rankOf g.n g.isP1[y]! g.src[y]! g.dst[y]! := by
      intro x y hxy
      by_cases hx : x < g.src.size
      · exact (hnext_ok' x hx y hxy).2.2
      · rw [getElem!_neg _ _ (by simp [st', Array.size_setIfInBounds, hinv.next_sz]; omega)] at hxy
        simp at hxy
    have ha_not_tail : a ∉ chainAux st.next g.n st.next[c]! := by
      intro hm
      have hlt := mem_chainAux_of_step
        (P := fun z ↦ rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! <
          rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)
        (fun x y hx hxy ↦ lt_trans hx (hinv.step_key x y hxy)) g.n st.next[c]!
        (fun c' hc' ↦ hinv.step_key c c' hc') a hm
      omega
    have htail_eq : chainAux st'.next g.n st'.next[a]! = chainAux st.next g.n st.next[c]! := by
      simp only [st', array_set!_eq st.next a _ (by rw [hinv.next_sz]; exact ha_ok.1)]
      exact chainAux_set_of_not_mem st.next a st.next[c]! g.n st.next[c]! ha_not_tail
    have htail_old : chainAux st.next g.n st.next[a]! = c :: chainAux st.next g.n st.next[c]! := by
      rw [hget, ← chainAux_succ_bound st.next
        (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
        hinv.step_key (fun _ b _ ↦ rankOf_lt_n hn _ _ _) (fun _ _ ↦ rankOf_lt_n hn _ _ _)]
      rfl
    -- Show `chain st' u` replaces `a :: c :: tail` with `a :: tail`:
    have hch_u_split : ∀ (fuel : ℕ) (cur : Option ℕ),
        (∀ z, cur = some z → g.n ≤ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]! + fuel) →
        a ∈ chainAux st.next fuel cur →
        ∃ pfx, chainAux st.next fuel cur = pfx ++ a :: c :: chainAux st.next g.n st.next[c]! ∧
          chainAux st'.next fuel cur = pfx ++ a :: chainAux st.next g.n st.next[c]! := by
      intro fuel
      induction fuel with
      | zero => intro _ _ hm; simp [chainAux_zero] at hm
      | succ f ih =>
        intro cur hbud hm
        cases cur with
        | none => simp [chainAux_none] at hm
        | some z =>
          simp only [chainAux_succ_some, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · refine ⟨[], ?_, ?_⟩
            · simp only [List.nil_append, chainAux_succ_some]; congr 1
              rw [← htail_old]
              exact chainAux_eq_of_ge_budget st.next
                (fun w ↦ rankOf g.n g.isP1[w]! g.src[w]! g.dst[w]!) g.n
                hinv.step_key (fun _ b _ ↦ rankOf_lt_n hn _ _ _)
                (fun c' hc' ↦ ⟨rankOf_lt_n hn _ _ _,
                  by have := hinv.step_key a c' hc'; have := hbud a rfl; omega⟩)
                (fun c' _ ↦ ⟨rankOf_lt_n hn _ _ _, by omega⟩)
            · simp only [List.nil_append, chainAux_succ_some]; congr 1
              rw [← htail_eq]
              exact chainAux_eq_of_ge_budget st'.next
                (fun w ↦ rankOf g.n g.isP1[w]! g.src[w]! g.dst[w]!) g.n
                hstep' (fun _ b _ ↦ rankOf_lt_n hn _ _ _)
                (fun c' hc' ↦ ⟨rankOf_lt_n hn _ _ _,
                  by have := hstep' a c' hc'; have := hbud a rfl; omega⟩)
                (fun c' _ ↦ ⟨rankOf_lt_n hn _ _ _, by omega⟩)
          · have hza : z ≠ a := by
              have hlt := mem_chainAux_of_step
                (P := fun w ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]! <
                  rankOf g.n g.isP1[w]! g.src[w]! g.dst[w]!)
                (fun x y hx hxy ↦ lt_trans hx (hinv.step_key x y hxy)) f st.next[z]!
                (fun c' hc' ↦ hinv.step_key z c' hc') a hm'
              intro heq; subst heq; omega
            have hne_z : st'.next[z]! = st.next[z]! :=
              array_set!_ne st.next a z _ hza.symm
            obtain ⟨pfx, h1, h2⟩ := ih st.next[z]!
              (fun c' hc' ↦ by have := hinv.step_key z c' hc'; have := hbud z rfl; omega) hm'
            exact ⟨z :: pfx, by simp [chainAux_succ_some, h1],
              by simp [chainAux_succ_some, hne_z, h2]⟩
    obtain ⟨pfx, hcu1, hcu2⟩ := hch_u_split g.n st.head[u]! (fun _ _ ↦ by omega) ha_mem
    have hch_ne : ∀ v < g.n, v ≠ u →
        chainAux st'.next g.n st'.head[v]! = chainAux st.next g.n st.head[v]! := by
      intro v hv hne
      apply chainAux_set_of_not_mem st.next a st.next[c]! g.n st.head[v]!
      intro hm
      have := (hinv.chain_mem_info hv hm).2
      exact hne (this.symm.trans ha_ok.2)
    have hpot : chainPot g.n st' + 1 = chainPot g.n st :=
      sum_map_range_change g.n u hu _ _ (fun v hv hne ↦ congrArg List.length (hch_ne v hv hne))
        (by rw [hcu1, hcu2]; simp; omega)
    refine ⟨⟨hinv.head_sz, by simp [st', Array.size_setIfInBounds, hinv.next_sz], hinv.head_ok,
      hnext_ok', ?_⟩, hpot, ?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
    · intro h hh hE
      have hm := hinv.true_alive h hh hE
      by_cases hsu : g.src[h]! = u
      · rw [hsu] at hm ⊢
        rw [hcu1, List.mem_append, List.mem_cons, List.mem_cons] at hm
        rw [hcu2, List.mem_append, List.mem_cons]
        rcases hm with hp | rfl | rfl | ht
        · exact Or.inl hp
        · exact Or.inr (Or.inl rfl)
        · exact (hdead hE).elim
        · exact Or.inr (Or.inr ht)
      · have hsb : g.src[h]! < g.n := by
          by_contra hge
          rw [getElem!_neg _ _ (by rw [hinv.head_sz]; omega)] at hm
          cases hgn' : g.n <;> simp [chainAux_none, default,
            hgn'] at hm
        rwa [hch_ne _ hsb hsu]
    · intro a' ha'; simp only [Option.some.injEq] at ha'; subst ha'
      rw [hcu2]; simp
    · simp only [tailAfter, getAfter_eq]; rw [htail_old, htail_eq]

/-! ### Section 3: Unimodal scan specifications (`scanP1LoopM_spec`, `scanP2LoopM_spec`) -/

/-- Unimodality chain lemma for `P₁`: if `c` is the head of a strictly `ccwRank`-sorted list of
`T₁`-neighbors of `u` all in `(v, u)_CCW`, and `c` beats its successor, then `c` beats every
element of the tail! -/
private theorem p1_head_beats_tail {H H1 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH1 : IsLowerLeftConvexChain H1.toList)
    {orig1 : Array ℕ} (hsz1 : H1.size = orig1.size)
    (heq1 : ∀ k (hk : k < orig1.size), H1[k]! = H[orig1[k]]!)
    (hbnd1 : ∀ k (hk : k < orig1.size), orig1[k] < H.size)
    {T1 : ArcTri} (hv1 : T1.Valid H1.size 0 (H1.size - 1)) (hlc1 : T1.LocallyConvex H1)
    {u' v : ℕ} (hu' : u' < orig1.size) (hv : v < H.size) (huv : orig1[u'] ≠ v) :
    ∀ (xs : List ℕ) (a' : ℕ) (ha' : a' < orig1.size),
      ccwRank H.size orig1[u'] v < ccwRank H.size orig1[u'] orig1[a'] →
      (∀ b' ∈ xs, b' < orig1.size ∧ T1.HasUndirEdge u' b') →
      (a' :: xs).Pairwise (fun p q ↦
        ccwRank H.size orig1[u'] orig1[p]! < ccwRank H.size orig1[u'] orig1[q]!) →
      (match xs with
       | [] => True
       | b' :: _ => bridgeBeat H orig1[u'] v orig1[a'] orig1[b']!) →
      ∀ b' ∈ xs, bridgeBeat H orig1[u'] v orig1[a'] orig1[b']! := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ hm; simp at hm
  | cons b' rest ih =>
    intro a' ha' hrank_a hmem hpw hbeat z hz
    have hb'_ok := hmem b' (List.mem_cons_self ..)
    have hpw_a := (List.pairwise_cons.mp hpw).1
    have hpw_b := (List.pairwise_cons.mp hpw).2
    have hrab : ccwRank H.size orig1[u'] orig1[a'] < ccwRank H.size orig1[u'] orig1[b'] := by
      have := hpw_a b' (List.mem_cons_self ..)
      rwa [getElem!_pos orig1 a' ha', getElem!_pos orig1 b' hb'_ok.1] at this
    have hbeat_ab : bridgeBeat H orig1[u'] v orig1[a'] orig1[b'] := by
      dsimp only at hbeat
      rwa [getElem!_pos orig1 b' hb'_ok.1] at hbeat
    rcases List.mem_cons.mp hz with rfl | hz'
    · rwa [getElem!_pos orig1 z hb'_ok.1]
    · cases rest with
      | nil => simp at hz'
      | cons c' rest' =>
        have hc'_ok := hmem c' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hrbc : ccwRank H.size orig1[u'] orig1[b'] < ccwRank H.size orig1[u'] orig1[c'] := by
          have := (List.pairwise_cons.mp hpw_b).1 c' (List.mem_cons_self ..)
          rwa [getElem!_pos orig1 b' hb'_ok.1, getElem!_pos orig1 c' hc'_ok.1] at this
        have hbeat_bc : bridgeBeat H orig1[u'] v orig1[b'] orig1[c'] := by
          have hq1 := ccwRank_lt_quad (hbnd1 u' hu') hv (hbnd1 a' ha') (hbnd1 b' hb'_ok.1)
            huv hrank_a hrab
          have hq2 := ccwRank_lt_quad (hbnd1 u' hu') hv (hbnd1 b' hb'_ok.1) (hbnd1 c' hc'_ok.1)
            huv (lt_trans hrank_a hrab) hrbc
          have htot := bridgeBeat_total hH (hbnd1 u' hu') hv (hbnd1 b' hb'_ok.1) (hbnd1 c' hc'_ok.1)
            huv (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          rcases htot with hbc | hcb
          · exact hbc
          · exact (p1_unimodal hH hH1 hsz1 heq1 hbnd1 hv1 hlc1 hu' ha' hb'_ok.1 hc'_ok.1 hv huv
              hrank_a hrab hrbc hb'_ok.2 hbeat_ab hcb).elim
        have hbeat_bz := ih b' hb'_ok.1 (lt_trans hrank_a hrab)
          (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hpw_b
          (by dsimp only; rwa [getElem!_pos orig1 c' hc'_ok.1]) z hz'
        have hz_ok := hmem z (List.mem_cons_of_mem _ hz')
        have hrz : ccwRank H.size orig1[u'] orig1[b'] < ccwRank H.size orig1[u'] orig1[z] := by
          have := (List.pairwise_cons.mp hpw_b).1 z hz'
          rwa [getElem!_pos orig1 b' hb'_ok.1, getElem!_pos orig1 z hz_ok.1] at this
        have hq1 := ccwRank_lt_quad (hbnd1 u' hu') hv (hbnd1 a' ha') (hbnd1 b' hb'_ok.1)
          huv hrank_a hrab
        have hq3 := ccwRank_lt_quad (hbnd1 u' hu') hv (hbnd1 b' hb'_ok.1) (hbnd1 z hz_ok.1)
          huv (lt_trans hrank_a hrab) hrz
        rw [getElem!_pos orig1 z hz_ok.1] at hbeat_bz ⊢
        exact bridgeBeat_trans hH (hbnd1 u' hu') hv (hbnd1 a' ha') (hbnd1 b' hb'_ok.1)
          (hbnd1 z hz_ok.1) huv
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          hrank_a (lt_trans hrank_a hrab) (lt_trans (lt_trans hrank_a hrab) hrz)
          hbeat_ab hbeat_bz

/-- Symmetric unimodality chain lemma for `P₂`. -/
private theorem p2_head_beats_tail {H H2 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH2 : IsLowerLeftConvexChain H2.toList)
    {orig2 : Array ℕ} (hsz2 : H2.size = orig2.size)
    (heq2 : ∀ k (hk : k < orig2.size), H2[k]! = H[orig2[k]]!)
    (hbnd2 : ∀ k (hk : k < orig2.size), orig2[k] < H.size)
    {T2 : ArcTri} (hv2 : T2.Valid H2.size 0 (H2.size - 1)) (hlc2 : T2.LocallyConvex H2)
    {v' u : ℕ} (hv' : v' < orig2.size) (hu : u < H.size) (huv : u ≠ orig2[v']) :
    ∀ (xs : List ℕ) (a' : ℕ) (ha' : a' < orig2.size),
      cwRank H.size orig2[v'] u < cwRank H.size orig2[v'] orig2[a'] →
      (∀ b' ∈ xs, b' < orig2.size ∧ T2.HasUndirEdge v' b') →
      (a' :: xs).Pairwise (fun p q ↦
        cwRank H.size orig2[v'] orig2[p]! < cwRank H.size orig2[v'] orig2[q]!) →
      (match xs with
       | [] => True
       | b' :: _ => bridgeBeat H u orig2[v'] orig2[a'] orig2[b']!) →
      ∀ b' ∈ xs, bridgeBeat H u orig2[v'] orig2[a'] orig2[b']! := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _ hm; simp at hm
  | cons b' rest ih =>
    intro a' ha' hrank_a hmem hpw hbeat z hz
    have hb'_ok := hmem b' (List.mem_cons_self ..)
    have hpw_a := (List.pairwise_cons.mp hpw).1
    have hpw_b := (List.pairwise_cons.mp hpw).2
    have hrab : cwRank H.size orig2[v'] orig2[a'] < cwRank H.size orig2[v'] orig2[b'] := by
      have := hpw_a b' (List.mem_cons_self ..)
      rwa [getElem!_pos orig2 a' ha', getElem!_pos orig2 b' hb'_ok.1] at this
    have hbeat_ab : bridgeBeat H u orig2[v'] orig2[a'] orig2[b'] := by
      dsimp only at hbeat
      rwa [getElem!_pos orig2 b' hb'_ok.1] at hbeat
    rcases List.mem_cons.mp hz with rfl | hz'
    · rwa [getElem!_pos orig2 z hb'_ok.1]
    · cases rest with
      | nil => simp at hz'
      | cons c' rest' =>
        have hc'_ok := hmem c' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hrbc : cwRank H.size orig2[v'] orig2[b'] < cwRank H.size orig2[v'] orig2[c'] := by
          have := (List.pairwise_cons.mp hpw_b).1 c' (List.mem_cons_self ..)
          rwa [getElem!_pos orig2 b' hb'_ok.1, getElem!_pos orig2 c' hc'_ok.1] at this
        have hbeat_bc : bridgeBeat H u orig2[v'] orig2[b'] orig2[c'] := by
          have hq1 := cwRank_lt_quad hu (hbnd2 v' hv') (hbnd2 a' ha') (hbnd2 b' hb'_ok.1)
            huv hrank_a hrab
          have hq2 := cwRank_lt_quad hu (hbnd2 v' hv') (hbnd2 b' hb'_ok.1) (hbnd2 c' hc'_ok.1)
            huv (lt_trans hrank_a hrab) hrbc
          have htot := bridgeBeat_total hH hu (hbnd2 v' hv') (hbnd2 b' hb'_ok.1) (hbnd2 c' hc'_ok.1)
            huv (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
            (by rcases hq2 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          rcases htot with hbc | hcb
          · exact hbc
          · exact (p2_unimodal hH hH2 hsz2 heq2 hbnd2 hv2 hlc2 hv' ha' hb'_ok.1 hc'_ok.1 hu huv
              hrank_a hrab hrbc hb'_ok.2 hbeat_ab hcb).elim
        have hbeat_bz := ih b' hb'_ok.1 (lt_trans hrank_a hrab)
          (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hpw_b
          (by dsimp only; rwa [getElem!_pos orig2 c' hc'_ok.1]) z hz'
        have hz_ok := hmem z (List.mem_cons_of_mem _ hz')
        have hrz : cwRank H.size orig2[v'] orig2[b'] < cwRank H.size orig2[v'] orig2[z] := by
          have := (List.pairwise_cons.mp hpw_b).1 z hz'
          rwa [getElem!_pos orig2 b' hb'_ok.1, getElem!_pos orig2 z hz_ok.1] at this
        have hq1 := cwRank_lt_quad hu (hbnd2 v' hv') (hbnd2 a' ha') (hbnd2 b' hb'_ok.1)
          huv hrank_a hrab
        have hq3 := cwRank_lt_quad hu (hbnd2 v' hv') (hbnd2 b' hb'_ok.1) (hbnd2 z hz_ok.1)
          huv (lt_trans hrank_a hrab) hrz
        have hva_ccw := (ccwRank_lt_iff_cwRank_lt hu (hbnd2 v' hv') (hbnd2 a' ha') huv
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)).mpr hrank_a
        have hvb_ccw := (ccwRank_lt_iff_cwRank_lt hu (hbnd2 v' hv') (hbnd2 b' hb'_ok.1) huv
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)).mpr
          (lt_trans hrank_a hrab)
        have hvz_ccw := (ccwRank_lt_iff_cwRank_lt hu (hbnd2 v' hv') (hbnd2 z hz_ok.1) huv
          (by rcases hq3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)).mpr
          (lt_trans (lt_trans hrank_a hrab) hrz)
        rw [getElem!_pos orig2 z hz_ok.1] at hbeat_bz ⊢
        exact bridgeBeat_trans hH hu (hbnd2 v' hv') (hbnd2 a' ha') (hbnd2 b' hb'_ok.1)
          (hbnd2 z hz_ok.1) huv
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq1 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          (by rcases hq3 with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
          hva_ccw hvb_ccw hvz_ccw hbeat_ab hbeat_bz

/-- Specification of `scanP1LoopM`: exact potential accounting `time + pot' = 1 + pot`, preserves
`ListInv`, leaves all surviving elements strictly after `v` in `ccwRank`, and returns the unique
`bridgeBeat`-maximal surviving `P₁`-neighbor (which equals `w*` whenever `w* ∈ P₁`). -/
theorem scanP1LoopM_spec {H H1 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH1 : IsLowerLeftConvexChain H1.toList)
    {orig1 : Array ℕ} (hsz1 : H1.size = orig1.size)
    (heq1 : ∀ k (hk : k < orig1.size), H1[k]! = H[orig1[k]]!)
    (hbnd1 : ∀ k (hk : k < orig1.size), orig1[k] < H.size)
    (hmono1 : ∀ a b (ha : a < orig1.size) (hb : b < orig1.size), a < b → orig1[a] < orig1[b])
    {T_true T1 : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hv1 : T1.Valid H1.size 0 (H1.size - 1)) (hlc1 : T1.LocallyConvex H1)
    {g : MergeGraph} (hgn : g.n = H.size) (hn : 4 ≤ H.size)
    (hmeta : ∀ h < g.src.size, g.src[h]! < H.size ∧ g.dst[h]! < H.size ∧ g.src[h]! ≠ g.dst[h]! ∧
      (g.isP1[h]! = true →
        ∃ a b, a < orig1.size ∧ b < orig1.size ∧ T1.HasUndirEdge a b ∧
          g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!))
    {u u' v : ℕ} (hu' : u' < orig1.size) (hu_eq : u = orig1[u']) (hv : v < H.size)
    (hv_not1 : ∀ k < orig1.size, orig1[k]! ≠ v)
    (hP1_flag : ∀ h < g.src.size, g.src[h]! = u → g.isP1[h]! = true)
    (anchor : Option ℕ) :
    ∀ (fuel : ℕ) (st : MergeState),
      ListInv g T_true st →
      (∀ a, anchor = some a → a ∈ chainAux st.next g.n st.head[u]!) →
      (tailAfter g st u anchor).length ≤ fuel →
      (∀ c ∈ tailAfter g st u anchor, ccwRank H.size u g.dst[c]! < ccwRank H.size u v →
        ¬ T_true.HasUndirEdge u g.dst[c]!) →
      let r := (scanP1LoopM H g u v anchor fuel st).ret
      let st' := r.1
      let best := r.2
      (scanP1LoopM H g u v anchor fuel st).time + chainPot g.n st' = 1 + chainPot g.n st ∧
      ListInv g T_true st' ∧
      (∀ a, anchor = some a → a ∈ chainAux st'.next g.n st'.head[u]!) ∧
      (∀ h ∈ tailAfter g st' u anchor, ccwRank H.size u v < ccwRank H.size u g.dst[h]!) ∧
      (match best with
       | none => tailAfter g st' u anchor = []
       | some c => c ∈ tailAfter g st' u anchor ∧ g.src[c]! = u ∧
           ccwRank H.size u v < ccwRank H.size u g.dst[c]! ∧
           ∀ h ∈ tailAfter g st' u anchor, h = c ∨ bridgeBeat H u v g.dst[c]! g.dst[h]!) ∧
      st'.edgeL = st.edgeL ∧ st'.edgeR = st.edgeR ∧ st'.apex = st.apex ∧
      st'.leftE = st.leftE ∧ st'.rightE = st.rightE := by
  intro fuel
  have hu : u < H.size := by rw [hu_eq]; exact hbnd1 u' hu'
  have huv : u ≠ v := by
    rw [hu_eq]; intro h; exact hv_not1 u' hu' (by rw [getElem!_pos orig1 u' hu']; exact h)
  have horig1_inj : ∀ a b, a < orig1.size → b < orig1.size → orig1[a]! = orig1[b]! → a = b := by
    intro a b ha hb h; rw [getElem!_pos orig1 a ha, getElem!_pos orig1 b hb] at h
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact absurd h (ne_of_lt (hmono1 a b ha hb h1))
    · rfl
    · exact absurd h.symm (ne_of_lt (hmono1 b a hb ha h1))
  induction fuel with
  | zero =>
    intro st hinv hanc hlen _
    have hnil : tailAfter g st u anchor = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnone : getAfter st u anchor = none := by
      cases hga : getAfter st u anchor with
      | none => rfl
      | some c =>
        simp only [tailAfter, hga] at hnil
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.n ≠ 0)
        rw [hm] at hnil; simp [chainAux_succ_some] at hnil
    simp only [scanP1LoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, hnone]
    exact ⟨by omega, hinv, hanc, fun _ h ↦ by simp [hnil] at h, hnil,
      trivial, trivial, trivial, trivial, trivial⟩
  | succ f ih =>
    intro st hinv hanc hlen hcd
    simp only [scanP1LoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    cases hga : getAfter st u anchor with
    | none =>
      have hnil : tailAfter g st u anchor = [] := by
        simp only [tailAfter, hga]; cases g.n <;> rfl
      simp only [TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, hinv, hanc, fun _ h ↦ by simp [hnil] at h, hnil,
      trivial, trivial, trivial, trivial, trivial⟩
    | some c =>
      have htail_cons : tailAfter g st u anchor = c :: chainAux st.next g.n st.next[c]! := by
        simp only [tailAfter, hga]
        rw [← chainAux_succ_bound st.next (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
          hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
          (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
        rfl
      have hc_mem_u : c ∈ chainAux st.next g.n st.head[u]! := by
        cases anchor with
        | none =>
          simp only [getAfter_eq] at hga
          rw [hga, ← chainAux_succ_bound st.next (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)
            g.n hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
            (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
          simp [chainAux_succ_some]
        | some a =>
          simp only [getAfter_eq] at hga
          obtain ⟨pfx, heq, _, _⟩ := hinv.chain_split_at (by omega) g.n st.head[u]! a
            (fun _ _ ↦ by omega) (hanc a rfl)
          rw [heq, hga, ← chainAux_succ_bound st.next
            (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
            hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
            (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
          simp [chainAux_succ_some]
      have hc_info := hinv.chain_mem_info (by omega) hc_mem_u
      have hc_meta := hmeta c hc_info.1
      have hc_p1 : g.isP1[c]! = true := hP1_flag c hc_info.1 hc_info.2
      have hcdst_ne_v : g.dst[c]! ≠ v := by
        obtain ⟨_, b', _, hb', _, _, hdb⟩ := hc_meta.2.2.2 hc_p1
        rw [hdb]; exact hv_not1 b' hb'
      by_cases hlt_rk : ccwRank g.n u g.dst[c]! < ccwRank g.n u v
      · simp only [hlt_rk, ↓reduceIte]
        have hdead : ¬ T_true.HasUndirEdge g.src[c]! g.dst[c]! := by
          rw [hc_info.2]
          exact hcd c (by rw [htail_cons]; exact List.mem_cons_self ..) (by rwa [← hgn])
        have hdel := hinv.deleteAfter_spec (by omega) (by omega) hanc hga hdead
        dsimp only at hdel
        have hlen' : (tailAfter g (deleteAfter st u anchor c) u anchor).length ≤ f := by
          rw [hdel.2.2.2.1] at hlen; simp at hlen; omega
        have hrec := ih (deleteAfter st u anchor c) hdel.1 hdel.2.2.1 hlen'
          (fun x hx hxr ↦ hcd x (by rw [hdel.2.2.2.1]; exact List.mem_cons_of_mem _ hx) hxr)
        dsimp only at hrec
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.1.trans hdel.2.2.2.2.1,
          hrec.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.2.2.trans hdel.2.2.2.2.2.2.2.2⟩
      · simp only [hlt_rk, ↓reduceIte]
        have hgt_rk : ccwRank H.size u v < ccwRank H.size u g.dst[c]! := by
          have hne_rk : ccwRank H.size u g.dst[c]! ≠ ccwRank H.size u v := by
            rw [ccwRank_eq hu hc_meta.2.1, ccwRank_eq hu hv]
            split_ifs <;> omega
          rw [hgn] at hlt_rk; omega
        cases hnx : st.next[c]! with
        | none =>
          simp only [TimeM.ret_pure, TimeM.time_pure]
          have htail_sing : tailAfter g st u anchor = [c] := by
            rw [htail_cons, hnx]; cases g.n <;> rfl
          refine ⟨by omega, hinv, hanc, fun h hm ↦ ?_, ?_,
        trivial, trivial, trivial, trivial, trivial⟩
          · rw [htail_sing, List.mem_singleton] at hm; subst hm; exact hgt_rk
          · exact ⟨by rw [htail_sing]; exact List.mem_cons_self .., hc_info.2, hgt_rk,
              fun h hm ↦ by rw [htail_sing, List.mem_singleton] at hm; exact Or.inl hm⟩
        | some c' =>
          have hc'_ok := hinv.next_ok c hc_info.1 c' hnx
          have hc'_src : g.src[c']! = u := hc'_ok.2.1.trans hc_info.2
          have hc'_p1 : g.isP1[c']! = true := hP1_flag c' hc'_ok.1 hc'_src
          have hc'_meta := hmeta c' hc'_ok.1
          have hcc'_rk : ccwRank H.size u g.dst[c]! < ccwRank H.size u g.dst[c']! := by
            have := hc'_ok.2.2
            simpa [rankOf_eq, hc_p1, hc'_p1, hc_info.2, hc'_src, hgn] using this
          cases hbt : lexPosBool (orient3D H[u]! H[v]! H[g.dst[c']!]! H[g.dst[c]!]!) with
          | true =>
            simp only [hbt, ↓reduceIte]
            have hbeat_c'c : bridgeBeat H u v g.dst[c']! g.dst[c]! :=
              (lexPosBool_eq_true _).mp hbt
            have hdead : ¬ T_true.HasUndirEdge g.src[c]! g.dst[c]! := by
              rw [hc_info.2]
              exact p1_edge_dead_of_ccw_beat hH hvT hlcT hu hv hc_meta.2.1 hc'_meta.2.1 huv
                hgt_rk hcc'_rk hbeat_c'c
            have hdel := hinv.deleteAfter_spec (by omega) (by omega) hanc hga hdead
            dsimp only at hdel
            have hlen' : (tailAfter g (deleteAfter st u anchor c) u anchor).length ≤ f := by
              rw [hdel.2.2.2.1] at hlen; simp at hlen; omega
            have hrec := ih (deleteAfter st u anchor c) hdel.1 hdel.2.2.1 hlen'
              (fun x hx hxr ↦ hcd x (by rw [hdel.2.2.2.1]; exact List.mem_cons_of_mem _ hx) hxr)
            dsimp only at hrec
            exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
              hrec.2.2.2.2.2.1.trans hdel.2.2.2.2.1,
              hrec.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.2.trans hdel.2.2.2.2.2.2.2.2⟩
          | false =>
            simp only [hbt, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
            have hnot_c'c : ¬ bridgeBeat H u v g.dst[c']! g.dst[c]! := fun h ↦ by
              have := (lexPosBool_eq_true _).mpr h; rw [hbt] at this; simp at this
            have hq := ccwRank_lt_quad hu hv hc_meta.2.1 hc'_meta.2.1 huv hgt_rk hcc'_rk
            have hbeat_cc' : bridgeBeat H u v g.dst[c]! g.dst[c']! := by
              have htot := bridgeBeat_total hH hu hv hc_meta.2.1 hc'_meta.2.1 huv
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
              exact htot.resolve_right hnot_c'c
            -- Every element in `tailAfter` has strictly increasing `ccwRank` and comes from `T₁`:
            have htail_pw : (tailAfter g st u anchor).Pairwise
                (fun a b ↦ rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! <
                  rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]!) :=
              pairwise_chainAux_of_step st.next
                (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) hinv.step_key g.n
                (getAfter st u anchor)
            have htail_info : ∀ h ∈ tailAfter g st u anchor,
                h < g.src.size ∧ g.src[h]! = u ∧ g.isP1[h]! = true := by
              intro h hm
              have hm1 := mem_chainAux_of_step (P := fun z ↦ z < g.src.size ∧ g.src[z]! = u)
                (fun x y hx hxy ↦ ⟨(hinv.next_ok x hx.1 y hxy).1,
                  (hinv.next_ok x hx.1 y hxy).2.1.trans hx.2⟩)
                g.n (getAfter st u anchor)
                (fun z hz ↦ by
                  rw [hga] at hz; simp only [Option.some.injEq] at hz; subst hz; exact hc_info)
                h hm
              exact ⟨hm1.1, hm1.2, hP1_flag h hm1.1 hm1.2⟩
            have hall_gt : ∀ h ∈ tailAfter g st u anchor,
                ccwRank H.size u v < ccwRank H.size u g.dst[h]! := by
              intro h hm
              rw [htail_cons, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact hgt_rk
              · rw [htail_cons] at htail_pw
                have hlt := (List.pairwise_cons.mp htail_pw).1 h hm'
                have hi := htail_info h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm')
                simp only [rankOf_eq, hc_p1, hi.2.2, ↓reduceIte, hc_info.2, hi.2.1, hgn] at hlt
                exact lt_trans hgt_rk hlt
            -- Map each `h ∈ tailAfter` to its `orig1`-index `idx1 h`:
            have hex1 : ∀ h ∈ tailAfter g st u anchor,
                ∃ b' < orig1.size, T1.HasUndirEdge u' b' ∧ g.dst[h]! = orig1[b']! := by
              intro h hm
              have hi := htail_info h hm
              obtain ⟨a', b', ha', hb', hE, hs, hd⟩ := (hmeta h hi.1).2.2.2 hi.2.2
              have ha_eq : a' = u' := horig1_inj a' u' ha' hu'
                (hs.symm.trans (hi.2.1.trans (hu_eq.trans (getElem!_pos orig1 u' hu').symm)))
              subst ha_eq; exact ⟨b', hb', hE, hd⟩
            classical
            let idx1 : ℕ → ℕ := fun h ↦
              if hm : h ∈ tailAfter g st u anchor then Classical.choose (hex1 h hm) else 0
            have hidx1_spec : ∀ h (hm : h ∈ tailAfter g st u anchor),
                idx1 h < orig1.size ∧ T1.HasUndirEdge u' (idx1 h) ∧
                  g.dst[h]! = orig1[idx1 h]! := by
              intro h hm; simp only [idx1, hm, ↓reduceDIte]; exact Classical.choose_spec (hex1 h hm)
            have hc_idx := hidx1_spec c (by rw [htail_cons]; exact List.mem_cons_self ..)
            have htail_rest : chainAux st.next g.n st.next[c]! =
                c' :: chainAux st.next g.n st.next[c']! := by
              rw [hnx, ← chainAux_succ_bound st.next
                (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
                hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
                (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
              rfl
            have hc'_idx := hidx1_spec c'
              (by rw [htail_cons, htail_rest]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hxs_pw : (idx1 c :: (chainAux st.next g.n st.next[c]!).map idx1).Pairwise
                (fun p q ↦ ccwRank H.size orig1[u'] orig1[p]! <
                  ccwRank H.size orig1[u'] orig1[q]!) := by
              rw [← List.map_cons, ← htail_cons, List.pairwise_map]
              exact List.Pairwise.imp_of_mem (fun {x y} hx hy hlt ↦ by
                have ix := htail_info x hx; have iy := htail_info y hy
                have dx := (hidx1_spec x hx).2.2; have dy := (hidx1_spec y hy).2.2
                simp only [rankOf_eq, ix.2.2, iy.2.2, ↓reduceIte, ix.2.1, iy.2.1, hgn, hu_eq] at hlt
                rwa [← dx, ← dy]) htail_pw
            have hbeats := p1_head_beats_tail hH hH1 hsz1 heq1 hbnd1 hv1 hlc1 hu' hv
              (by rwa [← hu_eq]) ((chainAux st.next g.n st.next[c]!).map idx1) (idx1 c) hc_idx.1
              (by rw [← hu_eq, ← getElem!_pos orig1 (idx1 c) hc_idx.1, ← hc_idx.2.2]; exact hgt_rk)
              (fun b' hb' ↦ by
                obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hb'
                have hs := hidx1_spec h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm)
                exact ⟨hs.1, hs.2.1⟩)
              hxs_pw
              (by
                rw [htail_rest, List.map_cons]
                dsimp only
                rw [← hu_eq, ← getElem!_pos orig1 (idx1 c) hc_idx.1, ← hc_idx.2.2, ← hc'_idx.2.2]
                exact hbeat_cc')
            refine ⟨by omega, hinv, hanc, hall_gt,
              ⟨by rw [htail_cons]; exact List.mem_cons_self .., hc_info.2, hgt_rk, fun h hm ↦ ?_⟩,
              trivial, trivial, trivial, trivial, trivial⟩
            rw [htail_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact Or.inl rfl
            · right
              have hh_idx := hidx1_spec h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm')
              have hb := hbeats (idx1 h) (List.mem_map_of_mem hm')
              rwa [← hu_eq, ← getElem!_pos orig1 (idx1 c) hc_idx.1, ← hc_idx.2.2,
                ← hh_idx.2.2] at hb

/-- Symmetric specification of `scanP2LoopM`. -/
theorem scanP2LoopM_spec {H H2 : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hH2 : IsLowerLeftConvexChain H2.toList)
    {orig2 : Array ℕ} (hsz2 : H2.size = orig2.size)
    (heq2 : ∀ k (hk : k < orig2.size), H2[k]! = H[orig2[k]]!)
    (hbnd2 : ∀ k (hk : k < orig2.size), orig2[k] < H.size)
    (hmono2 : ∀ a b (ha : a < orig2.size) (hb : b < orig2.size), a < b → orig2[a] < orig2[b])
    {T_true T2 : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hv2 : T2.Valid H2.size 0 (H2.size - 1)) (hlc2 : T2.LocallyConvex H2)
    {g : MergeGraph} (hgn : g.n = H.size) (hn : 4 ≤ H.size)
    (hmeta : ∀ h < g.src.size, g.src[h]! < H.size ∧ g.dst[h]! < H.size ∧ g.src[h]! ≠ g.dst[h]! ∧
      (g.isP1[h]! = false →
        ∃ a b, a < orig2.size ∧ b < orig2.size ∧ T2.HasUndirEdge a b ∧
          g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!))
    {u v v' : ℕ} (hv' : v' < orig2.size) (hv_eq : v = orig2[v']) (hu : u < H.size)
    (hu_not2 : ∀ k < orig2.size, orig2[k]! ≠ u)
    (hP2_flag : ∀ h < g.src.size, g.src[h]! = v → g.isP1[h]! = false)
    (anchor : Option ℕ) :
    ∀ (fuel : ℕ) (st : MergeState),
      ListInv g T_true st →
      (∀ a, anchor = some a → a ∈ chainAux st.next g.n st.head[v]!) →
      (tailAfter g st v anchor).length ≤ fuel →
      (∀ c ∈ tailAfter g st v anchor, cwRank H.size v g.dst[c]! < cwRank H.size v u →
        ¬ T_true.HasUndirEdge v g.dst[c]!) →
      let r := (scanP2LoopM H g u v anchor fuel st).ret
      let st' := r.1
      let best := r.2
      (scanP2LoopM H g u v anchor fuel st).time + chainPot g.n st' = 1 + chainPot g.n st ∧
      ListInv g T_true st' ∧
      (∀ a, anchor = some a → a ∈ chainAux st'.next g.n st'.head[v]!) ∧
      (∀ h ∈ tailAfter g st' v anchor, cwRank H.size v u < cwRank H.size v g.dst[h]!) ∧
      (match best with
       | none => tailAfter g st' v anchor = []
       | some c => c ∈ tailAfter g st' v anchor ∧ g.src[c]! = v ∧
           cwRank H.size v u < cwRank H.size v g.dst[c]! ∧
           ∀ h ∈ tailAfter g st' v anchor, h = c ∨ bridgeBeat H u v g.dst[c]! g.dst[h]!) ∧
      st'.edgeL = st.edgeL ∧ st'.edgeR = st.edgeR ∧ st'.apex = st.apex ∧
      st'.leftE = st.leftE ∧ st'.rightE = st.rightE := by
  intro fuel
  have hv : v < H.size := by rw [hv_eq]; exact hbnd2 v' hv'
  have huv : u ≠ v := by
    rw [hv_eq]; intro h; exact hu_not2 v' hv' (by rw [getElem!_pos orig2 v' hv']; exact h.symm)
  have horig2_inj : ∀ a b, a < orig2.size → b < orig2.size → orig2[a]! = orig2[b]! → a = b := by
    intro a b ha hb h; rw [getElem!_pos orig2 a ha, getElem!_pos orig2 b hb] at h
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact absurd h (ne_of_lt (hmono2 a b ha hb h1))
    · rfl
    · exact absurd h.symm (ne_of_lt (hmono2 b a hb ha h1))
  induction fuel with
  | zero =>
    intro st hinv hanc hlen _
    have hnil : tailAfter g st v anchor = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hnone : getAfter st v anchor = none := by
      cases hga : getAfter st v anchor with
      | none => rfl
      | some c =>
        simp only [tailAfter, hga] at hnil
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.n ≠ 0)
        rw [hm] at hnil; simp [chainAux_succ_some] at hnil
    simp only [scanP2LoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, hnone]
    exact ⟨by omega, hinv, hanc, fun _ h ↦ by simp [hnil] at h, hnil,
      trivial, trivial, trivial, trivial, trivial⟩
  | succ f ih =>
    intro st hinv hanc hlen hcd
    simp only [scanP2LoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    cases hga : getAfter st v anchor with
    | none =>
      have hnil : tailAfter g st v anchor = [] := by
        simp only [tailAfter, hga]; cases g.n <;> rfl
      simp only [TimeM.ret_pure, TimeM.time_pure]
      exact ⟨by omega, hinv, hanc, fun _ h ↦ by simp [hnil] at h, hnil,
      trivial, trivial, trivial, trivial, trivial⟩
    | some c =>
      have htail_cons : tailAfter g st v anchor = c :: chainAux st.next g.n st.next[c]! := by
        simp only [tailAfter, hga]
        rw [← chainAux_succ_bound st.next (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
          hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
          (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
        rfl
      have hc_mem_v : c ∈ chainAux st.next g.n st.head[v]! := by
        cases anchor with
        | none =>
          simp only [getAfter_eq] at hga
          rw [hga, ← chainAux_succ_bound st.next (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)
            g.n hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
            (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
          simp [chainAux_succ_some]
        | some a =>
          simp only [getAfter_eq] at hga
          obtain ⟨pfx, heq, _, _⟩ := hinv.chain_split_at (by omega) g.n st.head[v]! a
            (fun _ _ ↦ by omega) (hanc a rfl)
          rw [heq, hga, ← chainAux_succ_bound st.next
            (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
            hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
            (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
          simp [chainAux_succ_some]
      have hc_info := hinv.chain_mem_info (by omega) hc_mem_v
      have hc_meta := hmeta c hc_info.1
      have hc_p2 : g.isP1[c]! = false := hP2_flag c hc_info.1 hc_info.2
      have hcdst_ne_u : g.dst[c]! ≠ u := by
        obtain ⟨_, b', _, hb', _, _, hdb⟩ := hc_meta.2.2.2 hc_p2
        rw [hdb]; exact hu_not2 b' hb'
      by_cases hlt_rk : cwRank g.n v g.dst[c]! < cwRank g.n v u
      · simp only [hlt_rk, ↓reduceIte]
        have hdead : ¬ T_true.HasUndirEdge g.src[c]! g.dst[c]! := by
          rw [hc_info.2]
          exact hcd c (by rw [htail_cons]; exact List.mem_cons_self ..) (by rwa [← hgn])
        have hdel := hinv.deleteAfter_spec (by omega) (by omega) hanc hga hdead
        dsimp only at hdel
        have hlen' : (tailAfter g (deleteAfter st v anchor c) v anchor).length ≤ f := by
          rw [hdel.2.2.2.1] at hlen; simp at hlen; omega
        have hrec := ih (deleteAfter st v anchor c) hdel.1 hdel.2.2.1 hlen'
          (fun x hx hxr ↦ hcd x (by rw [hdel.2.2.2.1]; exact List.mem_cons_of_mem _ hx) hxr)
        dsimp only at hrec
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.1.trans hdel.2.2.2.2.1,
          hrec.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.2.1,
          hrec.2.2.2.2.2.2.2.2.2.trans hdel.2.2.2.2.2.2.2.2⟩
      · simp only [hlt_rk, ↓reduceIte]
        have hgt_rk : cwRank H.size v u < cwRank H.size v g.dst[c]! := by
          have hne_rk : cwRank H.size v g.dst[c]! ≠ cwRank H.size v u := by
            rw [cwRank_eq hv hc_meta.2.1, cwRank_eq hv hu]
            split_ifs <;> omega
          rw [hgn] at hlt_rk; omega
        cases hnx : st.next[c]! with
        | none =>
          simp only [TimeM.ret_pure, TimeM.time_pure]
          have htail_sing : tailAfter g st v anchor = [c] := by
            rw [htail_cons, hnx]; cases g.n <;> rfl
          refine ⟨by omega, hinv, hanc, fun h hm ↦ ?_, ?_,
        trivial, trivial, trivial, trivial, trivial⟩
          · rw [htail_sing, List.mem_singleton] at hm; subst hm; exact hgt_rk
          · exact ⟨by rw [htail_sing]; exact List.mem_cons_self .., hc_info.2, hgt_rk,
              fun h hm ↦ by rw [htail_sing, List.mem_singleton] at hm; exact Or.inl hm⟩
        | some c' =>
          have hc'_ok := hinv.next_ok c hc_info.1 c' hnx
          have hc'_src : g.src[c']! = v := hc'_ok.2.1.trans hc_info.2
          have hc'_p2 : g.isP1[c']! = false := hP2_flag c' hc'_ok.1 hc'_src
          have hc'_meta := hmeta c' hc'_ok.1
          have hcc'_rk : cwRank H.size v g.dst[c]! < cwRank H.size v g.dst[c']! := by
            have := hc'_ok.2.2
            simpa [rankOf_eq, hc_p2, hc'_p2, hc_info.2, hc'_src, hgn] using this
          cases hbt : lexPosBool (orient3D H[u]! H[v]! H[g.dst[c']!]! H[g.dst[c]!]!) with
          | true =>
            simp only [hbt, ↓reduceIte]
            have hbeat_c'c : bridgeBeat H u v g.dst[c']! g.dst[c]! :=
              (lexPosBool_eq_true _).mp hbt
            have hdead : ¬ T_true.HasUndirEdge g.src[c]! g.dst[c]! := by
              rw [hc_info.2]
              exact p2_edge_dead_of_cw_beat hH hvT hlcT hu hv hc_meta.2.1 hc'_meta.2.1 huv
                hgt_rk hcc'_rk hbeat_c'c
            have hdel := hinv.deleteAfter_spec (by omega) (by omega) hanc hga hdead
            dsimp only at hdel
            have hlen' : (tailAfter g (deleteAfter st v anchor c) v anchor).length ≤ f := by
              rw [hdel.2.2.2.1] at hlen; simp at hlen; omega
            have hrec := ih (deleteAfter st v anchor c) hdel.1 hdel.2.2.1 hlen'
              (fun x hx hxr ↦ hcd x (by rw [hdel.2.2.2.1]; exact List.mem_cons_of_mem _ hx) hxr)
            dsimp only at hrec
            exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
              hrec.2.2.2.2.2.1.trans hdel.2.2.2.2.1,
              hrec.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.1.trans hdel.2.2.2.2.2.2.2.1,
              hrec.2.2.2.2.2.2.2.2.2.trans hdel.2.2.2.2.2.2.2.2⟩
          | false =>
            simp only [hbt, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
            have hnot_c'c : ¬ bridgeBeat H u v g.dst[c']! g.dst[c]! := fun h ↦ by
              have := (lexPosBool_eq_true _).mpr h; rw [hbt] at this; simp at this
            have hq := cwRank_lt_quad hu hv hc_meta.2.1 hc'_meta.2.1 huv hgt_rk hcc'_rk
            have hbeat_cc' : bridgeBeat H u v g.dst[c]! g.dst[c']! := by
              have htot := bridgeBeat_total hH hu hv hc_meta.2.1 hc'_meta.2.1 huv
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
                (by rcases hq with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega)
              exact htot.resolve_right hnot_c'c
            have htail_pw : (tailAfter g st v anchor).Pairwise
                (fun a b ↦ rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! <
                  rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]!) :=
              pairwise_chainAux_of_step st.next
                (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) hinv.step_key g.n
                (getAfter st v anchor)
            have htail_info : ∀ h ∈ tailAfter g st v anchor,
                h < g.src.size ∧ g.src[h]! = v ∧ g.isP1[h]! = false := by
              intro h hm
              have hm1 := mem_chainAux_of_step (P := fun z ↦ z < g.src.size ∧ g.src[z]! = v)
                (fun x y hx hxy ↦ ⟨(hinv.next_ok x hx.1 y hxy).1,
                  (hinv.next_ok x hx.1 y hxy).2.1.trans hx.2⟩)
                g.n (getAfter st v anchor)
                (fun z hz ↦ by
                  rw [hga] at hz; simp only [Option.some.injEq] at hz; subst hz; exact hc_info)
                h hm
              exact ⟨hm1.1, hm1.2, hP2_flag h hm1.1 hm1.2⟩
            have hall_gt : ∀ h ∈ tailAfter g st v anchor,
                cwRank H.size v u < cwRank H.size v g.dst[h]! := by
              intro h hm
              rw [htail_cons, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact hgt_rk
              · rw [htail_cons] at htail_pw
                have hlt := (List.pairwise_cons.mp htail_pw).1 h hm'
                have hi := htail_info h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm')
                simp only [rankOf_eq, hc_p2, hi.2.2, Bool.false_eq_true, ↓reduceIte, hc_info.2,
                  hi.2.1, hgn] at hlt
                exact lt_trans hgt_rk hlt
            have hex2 : ∀ h ∈ tailAfter g st v anchor,
                ∃ b' < orig2.size, T2.HasUndirEdge v' b' ∧ g.dst[h]! = orig2[b']! := by
              intro h hm
              have hi := htail_info h hm
              obtain ⟨a', b', ha', hb', hE, hs, hd⟩ := (hmeta h hi.1).2.2.2 hi.2.2
              have ha_eq : a' = v' := horig2_inj a' v' ha' hv'
                (hs.symm.trans (hi.2.1.trans (hv_eq.trans (getElem!_pos orig2 v' hv').symm)))
              subst ha_eq; exact ⟨b', hb', hE, hd⟩
            classical
            let idx2 : ℕ → ℕ := fun h ↦
              if hm : h ∈ tailAfter g st v anchor then Classical.choose (hex2 h hm) else 0
            have hidx2_spec : ∀ h (hm : h ∈ tailAfter g st v anchor),
                idx2 h < orig2.size ∧ T2.HasUndirEdge v' (idx2 h) ∧
                  g.dst[h]! = orig2[idx2 h]! := by
              intro h hm; simp only [idx2, hm, ↓reduceDIte]; exact Classical.choose_spec (hex2 h hm)
            have hc_idx := hidx2_spec c (by rw [htail_cons]; exact List.mem_cons_self ..)
            have htail_rest : chainAux st.next g.n st.next[c]! =
                c' :: chainAux st.next g.n st.next[c']! := by
              rw [hnx, ← chainAux_succ_bound st.next
                (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) g.n
                hinv.step_key (fun _ b _ ↦ rankOf_lt_n (by omega) _ _ _)
                (fun _ _ ↦ rankOf_lt_n (by omega) _ _ _)]
              rfl
            have hc'_idx := hidx2_spec c'
              (by rw [htail_cons, htail_rest]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hxs_pw : (idx2 c :: (chainAux st.next g.n st.next[c]!).map idx2).Pairwise
                (fun p q ↦ cwRank H.size orig2[v'] orig2[p]! <
                  cwRank H.size orig2[v'] orig2[q]!) := by
              rw [← List.map_cons, ← htail_cons, List.pairwise_map]
              exact List.Pairwise.imp_of_mem (fun {x y} hx hy hlt ↦ by
                have ix := htail_info x hx; have iy := htail_info y hy
                have dx := (hidx2_spec x hx).2.2; have dy := (hidx2_spec y hy).2.2
                simp only [rankOf_eq, ix.2.2, iy.2.2, Bool.false_eq_true, ↓reduceIte, ix.2.1,
                  iy.2.1, hgn, hv_eq] at hlt
                rwa [← dx, ← dy]) htail_pw
            have hbeats := p2_head_beats_tail hH hH2 hsz2 heq2 hbnd2 hv2 hlc2 hv' hu
              (by rwa [← hv_eq]) ((chainAux st.next g.n st.next[c]!).map idx2) (idx2 c) hc_idx.1
              (by rw [← hv_eq, ← getElem!_pos orig2 (idx2 c) hc_idx.1, ← hc_idx.2.2]; exact hgt_rk)
              (fun b' hb' ↦ by
                obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hb'
                have hs := hidx2_spec h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm)
                exact ⟨hs.1, hs.2.1⟩)
              hxs_pw
              (by
                rw [htail_rest, List.map_cons]
                dsimp only
                rw [← hv_eq, ← getElem!_pos orig2 (idx2 c) hc_idx.1, ← hc_idx.2.2, ← hc'_idx.2.2]
                exact hbeat_cc')
            refine ⟨by omega, hinv, hanc, hall_gt,
              ⟨by rw [htail_cons]; exact List.mem_cons_self .., hc_info.2, hgt_rk, fun h hm ↦ ?_⟩,
              trivial, trivial, trivial, trivial, trivial⟩
            rw [htail_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact Or.inl rfl
            · right
              have hh_idx := hidx2_spec h (by rw [htail_cons]; exact List.mem_cons_of_mem _ hm')
              have hb := hbeats (idx2 h) (List.mem_map_of_mem hm')
              rwa [← hv_eq, ← getElem!_pos orig2 (idx2 c) hc_idx.1, ← hc_idx.2.2,
                ← hh_idx.2.2] at hb

/-! ### Section 4: Frame lemmas & potential bounds for `LinearMinMerge` -/

private theorem deleteAfter_preserves_chain_ne (g : MergeGraph) (st : MergeState)
    {u v : ℕ} (huv : u ≠ v) (anchor : Option ℕ) (c : ℕ)
    (h1 : ∀ x, anchor = some x → x ∉ chainAux st.next g.n st.head[v]!)
    (h2 : ∀ x, anchor = some x → ∀ a', a' ∈ chainAux st.next g.n st.head[v]! →
      x ≠ a' ∧ x ∉ chainAux st.next g.n st.next[a']!) :
    let st' := deleteAfter st u anchor c
    st'.head[v]! = st.head[v]! ∧
    chainAux st'.next g.n st'.head[v]! = chainAux st.next g.n st.head[v]! ∧
    ∀ a' ∈ chainAux st.next g.n st.head[v]!,
      st'.next[a']! = st.next[a']! ∧
      chainAux st'.next g.n st'.next[a']! = chainAux st.next g.n st.next[a']! := by
  cases anchor with
  | none =>
    simp only [deleteAfter_eq, array_set!_ne st.head u v _ huv]
    exact ⟨trivial, trivial, fun _ _ ↦ ⟨trivial, trivial⟩⟩
  | some x =>
    simp only [deleteAfter_eq]
    refine ⟨trivial, chainAux_set_of_not_mem st.next x st.next[c]! g.n st.head[v]! (h1 x rfl),
      fun a' ha' ↦ ?_⟩
    have hxa := h2 x rfl a' ha'
    rw [array_set!_ne st.next x a' _ hxa.1]
    exact ⟨rfl, chainAux_set_of_not_mem st.next x st.next[c]! g.n st.next[a']! hxa.2⟩

/-- `scanP1LoopM` on vertex `u` leaves every distinct vertex `v ≠ u`'s adjacency list unchanged. -/
theorem scanP1LoopM_preserves_chain_ne (H : Array Point2D) (g : MergeGraph)
    {u v : ℕ} (huv : u ≠ v) (anchor : Option ℕ) :
    ∀ (fl : ℕ) (st : MergeState),
      (∀ x, anchor = some x → x ∉ chainAux st.next g.n st.head[v]!) →
      (∀ x, anchor = some x → ∀ a', a' ∈ chainAux st.next g.n st.head[v]! →
        x ≠ a' ∧ x ∉ chainAux st.next g.n st.next[a']!) →
      let st' := (scanP1LoopM H g u v anchor fl st).ret.1
      st'.head[v]! = st.head[v]! ∧
      chainAux st'.next g.n st'.head[v]! = chainAux st.next g.n st.head[v]! ∧
      ∀ a' ∈ chainAux st.next g.n st.head[v]!,
        st'.next[a']! = st.next[a']! ∧
        chainAux st'.next g.n st'.next[a']! = chainAux st.next g.n st.next[a']! := by
  intro fl
  induction fl with
  | zero => intro st _ _; simp [scanP1LoopM]
  | succ fl' ih =>
    intro st h1 h2
    simp only [scanP1LoopM, TimeM.ret_bind]
    cases getAfter st u anchor with
    | none => simp
    | some c =>
      dsimp only
      split_ifs
      · have hd := deleteAfter_preserves_chain_ne g st huv anchor c h1 h2
        dsimp only at hd
        have hrec := ih (deleteAfter st u anchor c)
          (fun x hx ↦ by rw [hd.2.1]; exact h1 x hx)
          (fun x hx a' ha' ↦ by
            rw [hd.2.1] at ha'
            have := hd.2.2 a' ha'
            rw [this.2]; exact h2 x hx a' ha')
        dsimp only at hrec
        refine ⟨hrec.1.trans hd.1, hrec.2.1.trans hd.2.1, fun a' ha' ↦ ?_⟩
        have hsub := hrec.2.2 a' (hd.2.1.symm ▸ ha')
        have hhd := hd.2.2 a' ha'
        exact ⟨hsub.1.trans hhd.1, hsub.2.trans hhd.2⟩
      · cases st.next[c]! with
        | none => simp
        | some c' =>
          dsimp only
          split_ifs
          · have hd := deleteAfter_preserves_chain_ne g st huv anchor c h1 h2
            dsimp only at hd
            have hrec := ih (deleteAfter st u anchor c)
              (fun x hx ↦ by rw [hd.2.1]; exact h1 x hx)
              (fun x hx a' ha' ↦ by
                rw [hd.2.1] at ha'
                have := hd.2.2 a' ha'
                rw [this.2]; exact h2 x hx a' ha')
            dsimp only at hrec
            refine ⟨hrec.1.trans hd.1, hrec.2.1.trans hd.2.1, fun a' ha' ↦ ?_⟩
            have hsub := hrec.2.2 a' (hd.2.1.symm ▸ ha')
            have hhd := hd.2.2 a' ha'
            exact ⟨hsub.1.trans hhd.1, hsub.2.trans hhd.2⟩
          · simp

/-- `scanP2LoopM` on vertex `v` leaves every distinct vertex `u ≠ v`'s adjacency list unchanged. -/
theorem scanP2LoopM_preserves_chain_ne (H : Array Point2D) (g : MergeGraph)
    {u v : ℕ} (hvu : v ≠ u) (anchor : Option ℕ) :
    ∀ (fl : ℕ) (st : MergeState),
      (∀ x, anchor = some x → x ∉ chainAux st.next g.n st.head[u]!) →
      (∀ x, anchor = some x → ∀ a', a' ∈ chainAux st.next g.n st.head[u]! →
        x ≠ a' ∧ x ∉ chainAux st.next g.n st.next[a']!) →
      let st' := (scanP2LoopM H g u v anchor fl st).ret.1
      st'.head[u]! = st.head[u]! ∧
      chainAux st'.next g.n st'.head[u]! = chainAux st.next g.n st.head[u]! ∧
      ∀ a' ∈ chainAux st.next g.n st.head[u]!,
        st'.next[a']! = st.next[a']! ∧
        chainAux st'.next g.n st'.next[a']! = chainAux st.next g.n st.next[a']! := by
  intro fl
  induction fl with
  | zero => intro st _ _; simp [scanP2LoopM]
  | succ fl' ih =>
    intro st h1 h2
    simp only [scanP2LoopM, TimeM.ret_bind]
    cases getAfter st v anchor with
    | none => simp
    | some c =>
      dsimp only
      split_ifs
      · have hd := deleteAfter_preserves_chain_ne g st hvu anchor c h1 h2
        dsimp only at hd
        have hrec := ih (deleteAfter st v anchor c)
          (fun x hx ↦ by rw [hd.2.1]; exact h1 x hx)
          (fun x hx a' ha' ↦ by
            rw [hd.2.1] at ha'
            have := hd.2.2 a' ha'
            rw [this.2]; exact h2 x hx a' ha')
        dsimp only at hrec
        refine ⟨hrec.1.trans hd.1, hrec.2.1.trans hd.2.1, fun a' ha' ↦ ?_⟩
        have hsub := hrec.2.2 a' (hd.2.1.symm ▸ ha')
        have hhd := hd.2.2 a' ha'
        exact ⟨hsub.1.trans hhd.1, hsub.2.trans hhd.2⟩
      · cases st.next[c]! with
        | none => simp
        | some c' =>
          dsimp only
          split_ifs
          · have hd := deleteAfter_preserves_chain_ne g st hvu anchor c h1 h2
            dsimp only at hd
            have hrec := ih (deleteAfter st v anchor c)
              (fun x hx ↦ by rw [hd.2.1]; exact h1 x hx)
              (fun x hx a' ha' ↦ by
                rw [hd.2.1] at ha'
                have := hd.2.2 a' ha'
                rw [this.2]; exact h2 x hx a' ha')
            dsimp only at hrec
            refine ⟨hrec.1.trans hd.1, hrec.2.1.trans hd.2.1, fun a' ha' ↦ ?_⟩
            have hsub := hrec.2.2 a' (hd.2.1.symm ▸ ha')
            have hhd := hd.2.2 a' ha'
            exact ⟨hsub.1.trans hhd.1, hsub.2.trans hhd.2⟩
          · simp

/-- Unchanged chain and tail links imply unchanged `tailAfter`. -/
theorem tailAfter_eq_of_preserves (g : MergeGraph) {st st' : MergeState}
    {v : ℕ} (anchorV : Option ℕ)
    (hanc : ∀ a, anchorV = some a → a ∈ chainAux st.next g.n st.head[v]!)
    (hch : chainAux st'.next g.n st'.head[v]! = chainAux st.next g.n st.head[v]!)
    (htail : ∀ a' ∈ chainAux st.next g.n st.head[v]!,
      st'.next[a']! = st.next[a']! ∧
      chainAux st'.next g.n st'.next[a']! = chainAux st.next g.n st.next[a']!) :
    tailAfter g st' v anchorV = tailAfter g st v anchorV := by
  cases anchorV with
  | none => simpa [tailAfter, getAfter_eq] using hch
  | some a => simpa [tailAfter, getAfter_eq] using (htail a (hanc a rfl)).2

/-- Identical `head` and `next` arrays yield identical `tailAfter`. -/
theorem tailAfter_of_same_lists (g : MergeGraph) {st st' : MergeState}
    (hh : st'.head = st.head) (hn : st'.next = st.next) (u : ℕ) (anchor : Option ℕ) :
    tailAfter g st' u anchor = tailAfter g st u anchor := by
  cases anchor <;> simp [tailAfter, getAfter_eq, hh, hn]

/-- An anchor in `u`'s list cannot appear in `v`'s list or any tail inside `v`'s list (`u ≠ v`). -/
theorem anchor_disjoint_of_src_ne {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) (hn : 0 < g.n) {u v : ℕ} (hu : u < g.n) (hv : v < g.n)
    (huv : u ≠ v) (anchor : Option ℕ)
    (hanc : ∀ x, anchor = some x → x ∈ chainAux st.next g.n st.head[u]!) :
    (∀ x, anchor = some x → x ∉ chainAux st.next g.n st.head[v]!) ∧
    (∀ x, anchor = some x → ∀ a', a' ∈ chainAux st.next g.n st.head[v]! →
      x ≠ a' ∧ x ∉ chainAux st.next g.n st.next[a']!) := by
  have h1 : ∀ x, anchor = some x → x ∉ chainAux st.next g.n st.head[v]! := by
    intro x hx hm
    exact huv ((hinv.chain_mem_info hu (hanc x hx)).2.symm.trans (hinv.chain_mem_info hv hm).2)
  refine ⟨h1, fun x hx a' ha' ↦ ?_⟩
  refine ⟨fun heq ↦ h1 x hx (heq ▸ ha'), fun hm ↦ ?_⟩
  obtain ⟨pfx, heq, _, _⟩ := hinv.chain_split_at hn g.n st.head[v]! a' (fun _ _ ↦ by omega) ha'
  exact h1 x hx (by rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))

/-- Every element in `tailAfter g st u (some a)` has strictly larger `rankOf` than `a`. -/
theorem rank_gt_anchor_of_mem_tailAfter {g : MergeGraph} {T_true : ArcTri}
    {st : MergeState} (hinv : ListInv g T_true st) {u a c : ℕ}
    (hc : c ∈ tailAfter g st u (some a)) :
    rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! < rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! :=
  mem_chainAux_of_step
    (P := fun z ↦ rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! <
      rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)
    (fun x y hx hxy ↦ lt_trans hx (hinv.step_key x y hxy)) g.n st.next[a]!
    (fun c' hc' ↦ hinv.step_key a c' hc') c (by simpa [tailAfter, getAfter_eq] using hc)

/-- Every element of `tailAfter g st u anchor` belongs to `u`'s full adjacency list. -/
theorem tailAfter_subset_chain {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) (hn : 0 < g.n) {u : ℕ} (anchor : Option ℕ)
    (hanc : ∀ a, anchor = some a → a ∈ chainAux st.next g.n st.head[u]!) :
    ∀ c ∈ tailAfter g st u anchor, c ∈ chainAux st.next g.n st.head[u]! := by
  cases anchor with
  | none => intro c hc; simpa [tailAfter, getAfter_eq] using hc
  | some a =>
    intro c hc
    obtain ⟨pfx, heq, _, _⟩ := hinv.chain_split_at hn g.n st.head[u]! a
      (fun _ _ ↦ by omega) (hanc a rfl)
    rw [heq]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (by simpa [tailAfter,
      getAfter_eq] using hc))

/-- The length of any `tailAfter` list is at most `g.n`. -/
theorem tailAfter_len_le {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) (hn : 0 < g.n) (u : ℕ) (anchor : Option ℕ) :
    (tailAfter g st u anchor).length ≤ g.n := by
  have hpw := pairwise_chainAux_of_step st.next
    (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) hinv.step_key g.n
    (getAfter st u anchor)
  have hnd : ((tailAfter g st u anchor).map
      (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp (fun h ↦ ne_of_lt h)
  have hsub := List.Nodup.length_le_of_subset hnd (l₂ := List.range g.n)
    (fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (rankOf_lt_n hn _ _ _))
  simpa using hsub

/-- Transfer `ListInv` across state updates that do not modify `head` or `next`. -/
theorem ListInv.of_same_lists {g : MergeGraph} {T_true : ArcTri} {st st' : MergeState}
    (hinv : ListInv g T_true st) (hh : st'.head = st.head) (hn : st'.next = st.next) :
    ListInv g T_true st' :=
  ⟨by rw [hh]; exact hinv.head_sz, by rw [hn]; exact hinv.next_sz,
    by simpa [hh] using hinv.head_ok, by simpa [hn] using hinv.next_ok,
    by simpa [hh, hn] using hinv.true_alive⟩

/-- Transfer `chainPot` across state updates that do not modify `head` or `next`. -/
theorem chainPot_of_same_lists {n : ℕ} {st st' : MergeState}
    (hh : st'.head = st.head) (hn : st'.next = st.next) :
    chainPot n st' = chainPot n st := by
  simp only [chainPot, hh, hn]

/-- Total adjacency-list potential `chainPot` never exceeds the half-edge count `g.src.size`. -/
theorem chainPot_le_src_size {g : MergeGraph} {T_true : ArcTri} {st : MergeState}
    (hinv : ListInv g T_true st) : chainPot g.n st ≤ g.src.size := by
  let flat := (List.range g.n).flatMap (fun u ↦ chainAux st.next g.n st.head[u]!)
  have hlen : flat.length = chainPot g.n st := by
    simp only [flat, chainPot, List.length_flatMap]
  have hnd : flat.Nodup := by
    have haux : ∀ L : List ℕ, L.Nodup → (∀ u ∈ L, u < g.n) →
        (L.flatMap (fun u ↦ chainAux st.next g.n st.head[u]!)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons u us ih =>
        intro hndL hsub
        rw [List.nodup_cons] at hndL
        rw [List.flatMap_cons, List.nodup_append]
        have hu := hsub u (List.mem_cons_self ..)
        have hpw := pairwise_chainAux_of_step st.next
          (fun z ↦ rankOf g.n g.isP1[z]! g.src[z]! g.dst[z]!) hinv.step_key g.n st.head[u]!
        have hnd_u : (chainAux st.next g.n st.head[u]!).Nodup :=
          hpw.imp (fun h heq ↦ by subst heq; omega)
        refine ⟨hnd_u, ih hndL.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab; subst hab
        obtain ⟨u', hu', hbu'⟩ := List.mem_flatMap.mp hb
        have hu'_lt := hsub u' (List.mem_cons_of_mem _ hu')
        have h1 := (hinv.chain_mem_info hu ha).2
        have h2 := (hinv.chain_mem_info hu'_lt hbu').2
        exact hndL.1 (h1.symm.trans h2 ▸ hu')
    exact haux (List.range g.n) List.nodup_range (fun _ h ↦ List.mem_range.mp h)
  have hsub : flat ⊆ List.range g.src.size := by
    intro h hh
    obtain ⟨u, hu, hmem⟩ := List.mem_flatMap.mp hh
    exact List.mem_range.mpr (hinv.chain_mem_info (List.mem_range.mp hu) hmem).1
  have := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_range] at this
  omega

end

end Papers.arxiv_2007_08123
