module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxHullDCBatch
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Initial Lower Bridge, Event Selector & Kinetic Bridge Invariants for Chan (2003)

Provides the algorithmic building blocks and geometric transition lemmas for Chan's (2003)
deterministic `O(k log k)` kinetic 2D lower-hull movie merge (`MaxHullDC.lean`):

1. **Timed list and doubly-linked-list primitives (`TimeM ℕ`)**: `mkNoneArrLoopM`,
   `initChainLinksAuxM`, `takeUntilM`, `dropUntilM`, `appendListM`, `reverseListAccM`.
2. **Initial lower bridge at `t → -∞` (`findInitBridgeLoopM`)**: linear-time monotone lower-tangent
   walk proved via the two-sided tangent invariant `(I1) ∧ (I2)`.
3. **6-way earliest-event selector (`MergeAction`, `betterCand`, `pickEarliestCand`)**: strict
   symbolic `time3LtBool` selection breaking ties deterministically `movieL < movieR < bridge`.
4. **Kinetic bridge invariants (`ActiveBridgeAt`)**: proves that all active bridge candidates lie
   strictly in the future, that only the 4 immediate neighbors of `(u, v)` can hit line `u — v`
   at an event time `t*`, and that inactive bridge candidates keep the bridge valid for all `s ≥ t`.

## Main definitions
* `mkNoneArrLoopM`, `initChainLinksAuxM`, `takeUntilM`, `dropUntilM`, `appendListM`,
  `reverseListAccM`
* `findInitBridgeLoopM`
* `MergeAction`, `betterCand`, `pickEarliestCand`
* `ActiveBridgeAt`, `BridgeCandActive`

## Main results
* `initChainLinksAuxM_spec`, `takeUntilM_spec`, `dropUntilM_spec`
* `findInitBridgeLoopM_spec`
* `pickEarliestCand_eq_evL_of_le`, `pickEarliestCand_eq_evR_of_lt_le`,
  `pickEarliestCand_eq_br_of_unique`, `pickEarliestCand_eq_done`
* `activeBridgeAt_future_times_gt`, `activeBridgeAt_none_active_implies_valid_all_gt`,
  `activeBridgeAt_limit_support_and_neighbors`, `activeBridgeAt_after_bridge_step`
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Timed linked-list & list utilities -/

/-- Build an array of `n` `none` entries in `n` ticks. -/
def mkNoneArrLoopM : ℕ → Array (Option ℕ) → TimeM ℕ (Array (Option ℕ))
  | 0, acc => pure acc
  | n + 1, acc => do
    TimeM.tick 1
    mkNoneArrLoopM n (acc.push none)

/-- Specification of `mkNoneArrLoopM`: runs in `n` ticks and produces an array of `none`s. -/
theorem mkNoneArrLoopM_spec :
    ∀ n acc, (∀ x < acc.size, acc[x]! = none) →
      (mkNoneArrLoopM n acc).time = n ∧
      (mkNoneArrLoopM n acc).ret.size = acc.size + n ∧
      ∀ x < acc.size + n, (mkNoneArrLoopM n acc).ret[x]! = none := by
  intro n; induction n with
  | zero =>
    intro acc hacc
    simp only [mkNoneArrLoopM, TimeM.time_pure, TimeM.ret_pure, add_zero]
    exact ⟨trivial, trivial, hacc⟩
  | succ m ih =>
    intro acc hacc
    have hrec := ih (acc.push none) (fun x hx ↦ by
      simp only [Array.size_push] at hx
      by_cases hlt : x < acc.size
      · rw [getElem!_pos _ x (by simp; omega), Array.getElem_push_lt hlt,
          ← getElem!_pos acc x hlt, hacc x hlt]
      · have heq : x = acc.size := by omega
        subst heq
        rw [getElem!_pos _ acc.size (by simp), Array.getElem_push_eq])
    simp only [mkNoneArrLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, Array.size_push]
      at hrec ⊢
    exact ⟨by omega, by omega, fun x hx ↦ hrec.2.2 x (by omega)⟩

/-- Write doubly-linked-list pointers for a sorted chain `H` into `(prev, next)` in `H.length`
ticks, touching only indices in `H`. -/
def initChainLinksAuxM :
    Option ℕ → List ℕ → Array (Option ℕ) → Array (Option ℕ) →
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ))
  | _, [], prev, next => pure (prev, next)
  | prevOpt, x :: rest, prev, next => do
    TimeM.tick 1
    initChainLinksAuxM (some x) rest (prev.set! x prevOpt) (next.set! x rest.head?)

private theorem initChainLinksAuxM_core :
    ∀ (H : List ℕ) (prevOpt : Option ℕ) (prev next : Array (Option ℕ)) (n : ℕ),
      prev.size = n → next.size = n →
      H.Pairwise (· < ·) → (∀ v ∈ H, v < n) →
      let res := initChainLinksAuxM prevOpt H prev next
      res.time = H.length ∧
      res.ret.1.size = n ∧ res.ret.2.size = n ∧
      (∀ x, x ∉ H → res.ret.1[x]! = prev[x]! ∧ res.ret.2[x]! = next[x]!) ∧
      (∀ i (hi : i < H.length),
        res.ret.1[H[i]]! = if h : 0 < i then some H[i - 1] else prevOpt) ∧
      (∀ i (hi : i < H.length),
        res.ret.2[H[i]]! = if h : i + 1 < H.length then some H[i + 1] else none) := by
  intro H; induction H with
  | nil =>
    intro prevOpt prev next n hp hn _ _
    simp only [initChainLinksAuxM, TimeM.time_pure, TimeM.ret_pure, List.length_nil,
      List.not_mem_nil, not_false_eq_true, forall_const, Nat.not_lt_zero, IsEmpty.forall_iff,
      and_true, true_and]
    exact ⟨hp, hn⟩
  | cons x rest ih =>
    intro prevOpt prev next n hp hn hpw hlt
    have hpc := List.pairwise_cons.mp hpw
    have hx_lt : x < n := hlt x List.mem_cons_self
    have hrest_lt : ∀ v ∈ rest, v < n := fun v hv ↦ hlt v (List.mem_cons_of_mem _ hv)
    have hx_not : x ∉ rest := fun h ↦ lt_irrefl x (hpc.1 x h)
    have hrec := ih (some x) (prev.set! x prevOpt) (next.set! x rest.head?) n
      (by simp [hp]) (by simp [hn])
      hpc.2 hrest_lt
    dsimp only at hrec
    simp only [initChainLinksAuxM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
      List.length_cons]
    refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, not_or] at hy
      have hf := hrec.2.2.2.1 y hy.2
      rw [hf.1, hf.2, arrSet_get_ne prev x y prevOpt (by omega) hy.1,
        arrSet_get_ne next x y rest.head? (by omega) hy.1]
      exact ⟨rfl, rfl⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, lt_self_iff_false, ↓reduceDIte]
        rw [(hrec.2.2.2.1 x hx_not).1, arrSet_get_eq prev x prevOpt (by omega)]
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        simp only [List.getElem_cons_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hrec.2.2.2.2.1 j hj]
        cases j with
        | zero => simp
        | succ k => simp
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [(hrec.2.2.2.1 x hx_not).2, arrSet_get_eq next x rest.head? (by omega)]
        cases rest with
        | nil => simp
        | cons y ys => simp
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        rw [hrec.2.2.2.2.2 j hj]
        by_cases hj1 : j + 1 < rest.length
        · simp only [hj1, show j + 1 + 1 < rest.length + 1 by omega, ↓reduceDIte]
        · simp only [hj1, show ¬(j + 1 + 1 < rest.length + 1) by omega, ↓reduceDIte]

/-- Exact specification of `initChainLinksAuxM none`: produces `IsLinkedList` on `[lo, hi)`
in `H.length` ticks without touching indices outside `[lo, hi)`. -/
theorem initChainLinksAuxM_spec {prev next : Array (Option ℕ)} {lo hi n : ℕ} {H : List ℕ}
    (hp : prev.size = n) (hn : next.size = n) (hhi : hi ≤ n)
    (hpw : H.Pairwise (· < ·)) (hne : H ≠ []) (hbd : ∀ v ∈ H, lo ≤ v ∧ v < hi) :
    let res := initChainLinksAuxM none H prev next
    res.time = H.length ∧
    res.ret.1.size = n ∧ res.ret.2.size = n ∧
    IsLinkedList res.ret.1 res.ret.2 lo hi H ∧
    (∀ x < lo, res.ret.1[x]! = prev[x]! ∧ res.ret.2[x]! = next[x]!) ∧
    (∀ x ≥ hi, res.ret.1[x]! = prev[x]! ∧ res.ret.2[x]! = next[x]!) := by
  have hcore := initChainLinksAuxM_core H none prev next n hp hn hpw
    (fun v hv ↦ by have := hbd v hv; omega)
  dsimp only at hcore ⊢
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1,
    ⟨hpw, hne, hbd, hcore.2.2.2.2.1, hcore.2.2.2.2.2⟩, ?_, ?_⟩
  · intro x hx
    exact hcore.2.2.2.1 x (fun hm ↦ by have := hbd x hm; omega)
  · intro x hx
    exact hcore.2.2.2.1 x (fun hm ↦ by have := hbd x hm; omega)

/-- Walk `next` pointers starting at `cur` until hitting `u`, collecting the prefix list. -/
def takeUntilM (u : ℕ) (next : Array (Option ℕ)) : ℕ → ℕ → TimeM ℕ (List ℕ)
  | 0, cur => do
    TimeM.tick 1
    pure [cur]
  | fuel + 1, cur => do
    TimeM.tick 1
    if cur = u then
      pure [cur]
    else
      match next[cur]! with
      | some nxt =>
        let rest ← takeUntilM u next fuel nxt
        pure (cur :: rest)
      | none => pure [cur]

/-- Exact specification of `takeUntilM`: returns `H.take (iu + 1)` in `iu + 1` ticks. -/
theorem takeUntilM_spec {prev next : Array (Option ℕ)} {lo hi : ℕ} {H : List ℕ}
    (hL : IsLinkedList prev next lo hi H) {iu : ℕ} (hiu : iu < H.length) :
    ∀ (fuel i : ℕ) (hi_le : i ≤ iu), iu - i ≤ fuel →
      let res := takeUntilM H[iu] next fuel (H[i]'(by omega))
      res.time = iu - i + 1 ∧
      res.ret = (H.take (iu + 1)).drop i := by
  intro fuel; induction fuel with
  | zero =>
    intro i hi_le hfuel
    have hi_eq : i = iu := by omega
    subst hi_eq
    simp only [takeUntilM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_pure]
    refine ⟨by omega, ?_⟩
    rw [List.drop_take]
    have h1 : (H.drop i).take 1 = [H[i]] := by
      rw [List.drop_eq_getElem_cons hiu]; rfl
    rw [show i + 1 - i = 1 by omega, h1]
  | succ f ih =>
    intro i hi_le hfuel
    simp only [takeUntilM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases heq : i = iu
    · subst heq
      simp only [↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      refine ⟨by omega, ?_⟩
      rw [List.drop_take]
      have h1 : (H.drop i).take 1 = [H[i]] := by
        rw [List.drop_eq_getElem_cons hiu]; rfl
      rw [show i + 1 - i = 1 by omega, h1]
    · have hne : H[i]'(by omega) ≠ H[iu] :=
        ne_of_lt (List.pairwise_iff_getElem.mp hL.1 i iu (by omega) hiu (by omega))
      have hnxt : next[H[i]'(by omega)]! = some (H[i + 1]'(by omega)) := by
        rw [hL.2.2.2.2 i (by omega)]; simp [show i + 1 < H.length by omega]
      simp only [hne, ↓reduceIte, hnxt, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure,
        TimeM.ret_pure, add_zero]
      have hrec := ih (i + 1) (by omega) (by omega)
      dsimp only at hrec
      refine ⟨by omega, ?_⟩
      rw [hrec.2, List.drop_take, List.drop_take]
      have hdrop : H.drop i = H[i]'(by omega) :: H.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop, show iu + 1 - i = (iu + 1 - (i + 1)) + 1 by omega, List.take_succ_cons]

/-- Walk `next` pointers starting at `cur` until `none`, collecting the suffix list. -/
def dropUntilM (next : Array (Option ℕ)) : ℕ → ℕ → TimeM ℕ (List ℕ)
  | 0, cur => do
    TimeM.tick 1
    pure [cur]
  | fuel + 1, cur => do
    TimeM.tick 1
    match next[cur]! with
    | some nxt =>
      let rest ← dropUntilM next fuel nxt
      pure (cur :: rest)
    | none => pure [cur]

/-- Exact specification of `dropUntilM`: returns `H.drop i` in `H.length - i` ticks. -/
theorem dropUntilM_spec {prev next : Array (Option ℕ)} {lo hi : ℕ} {H : List ℕ}
    (hL : IsLinkedList prev next lo hi H) :
    ∀ (fuel i : ℕ) (hi_lt : i < H.length), H.length - 1 - i ≤ fuel →
      let res := dropUntilM next fuel H[i]
      res.time = H.length - i ∧
      res.ret = H.drop i := by
  intro fuel; induction fuel with
  | zero =>
    intro i hi_lt hfuel
    have hi_last : i + 1 = H.length := by omega
    simp only [dropUntilM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_pure, add_zero]
    refine ⟨by omega, ?_⟩
    rw [List.drop_eq_getElem_cons hi_lt, List.drop_of_length_le (by omega)]
  | succ f ih =>
    intro i hi_lt hfuel
    simp only [dropUntilM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases hlast : i + 1 < H.length
    · have hnxt : next[H[i]]! = some (H[i + 1]'hlast) := by
        rw [hL.2.2.2.2 i hi_lt]; simp [hlast]
      simp only [hnxt, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure, add_zero]
      have hrec := ih (i + 1) hlast (by omega)
      dsimp only at hrec
      refine ⟨by omega, ?_⟩
      rw [hrec.2, ← List.drop_eq_getElem_cons hi_lt]
    · have hnxt : next[H[i]]! = none := by
        rw [hL.2.2.2.2 i hi_lt]; simp [hlast]
      simp only [hnxt, TimeM.time_pure, TimeM.ret_pure, add_zero]
      refine ⟨by omega, ?_⟩
      rw [List.drop_eq_getElem_cons hi_lt, List.drop_of_length_le (by omega)]

/-- Timed list append charging `1` tick per element of the left list. -/
def appendListM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], l₂ => pure l₂
  | x :: xs, l₂ => do
    TimeM.tick 1
    let rest ← appendListM xs l₂
    pure (x :: rest)

/-- Specification of `appendListM`: `time = l₁.length` and `ret = l₁ ++ l₂`. -/
theorem appendListM_spec {α : Type*} :
    ∀ (l₁ l₂ : List α), (appendListM l₁ l₂).time = l₁.length ∧
      (appendListM l₁ l₂).ret = l₁ ++ l₂ := by
  intro l₁; induction l₁ with
  | nil => intro l₂; simp [appendListM]
  | cons x xs ih =>
    intro l₂
    have h := ih l₂
    simp only [appendListM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_pure, add_zero, List.length_cons, List.cons_append]
    exact ⟨by omega, congrArg (x :: ·) h.2⟩

/-- Timed tail-recursive list reversal charging `1` tick per element. -/
def reverseListAccM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | x :: xs, acc => do
    TimeM.tick 1
    reverseListAccM xs (x :: acc)

/-- Specification of `reverseListAccM`: `time = l.length` and `ret = l.reverse ++ acc`. -/
theorem reverseListAccM_spec {α : Type*} :
    ∀ (l acc : List α), (reverseListAccM l acc).time = l.length ∧
      (reverseListAccM l acc).ret = l.reverse ++ acc := by
  intro l; induction l with
  | nil => intro acc; simp [reverseListAccM]
  | cons x xs ih =>
    intro acc
    have h := ih (x :: acc)
    simp only [reverseListAccM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨by omega, h.2⟩

/-! ### Section 2: Initial lower bridge at `t → -∞` (`findInitBridgeLoopM`) -/

/-- Monotone lower-tangent walk at `t → -∞`: starts at `(H_L.getLast, H_R.head)`, stepping `u`
left along `prev` or `v` right along `next` whenever the local lower-hull turn test fails. -/
noncomputable def findInitBridgeLoopM (R : Array Point2D) (prev next : Array (Option ℕ)) :
    ℕ → ℕ → ℕ → TimeM ℕ (ℕ × ℕ)
  | 0, u, v => pure (u, v)
  | fuel + 1, u, v => do
    TimeM.tick 1
    match prev[u]! with
    | some u' =>
      if !lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) then
        findInitBridgeLoopM R prev next fuel u' v
      else
        match next[v]! with
        | some v' =>
          if !lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) then
            findInitBridgeLoopM R prev next fuel u v'
          else
            pure (u, v)
        | none => pure (u, v)
    | none =>
      match next[v]! with
      | some v' =>
        if !lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) then
          findInitBridgeLoopM R prev next fuel u v'
        else
          pure (u, v)
      | none => pure (u, v)

/-- Equality between `cross2D` on rotated `(u_i, v_i) = (x_i, -y_i + ε₁ x_i²)` and `dual2DEps`. -/
theorem cross2D_pInf_eq_dual2DEps (ε₁ : ℝ) (a b c : Point2D) :
    cross2D (a.1, -a.2 + ε₁ * a.1 ^ 2) (b.1, -b.2 + ε₁ * b.1 ^ 2) (c.1, -c.2 + ε₁ * c.1 ^ 2) =
      cross2D (dual2DEps ε₁ a) (dual2DEps ε₁ b) (dual2DEps ε₁ c) := by
  simp only [cross2D_eq, dual2DEps_eq]; ring

private theorem findInitBridgeLoopM_core {ε₁ : ℝ} {R : Array Point2D}
    {prev next : Array (Option ℕ)} {lo mid hi : ℕ} {H_L H_R : List ℕ}
    (hchain : IsMaximalChain R.toList) (hhi : hi ≤ R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hLL : IsLinkedList prev next lo mid H_L) (hLR : IsLinkedList prev next mid hi H_R) :
    let P_inf : ℕ → Point2D := fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2)
    ∀ (fuel iu iv : ℕ) (hiu : iu < H_L.length) (hiv : iv < H_R.length),
      iu + (H_R.length - 1 - iv) + 1 ≤ fuel →
      (∀ (h : iu + 1 < H_L.length),
        cross2D (P_inf H_L[iu]) (P_inf H_L[iu + 1]) (P_inf H_R[iv]) < 0) →
      (∀ (h : 0 < iv),
        cross2D (P_inf H_L[iu]) (P_inf H_R[iv - 1]) (P_inf H_R[iv]) < 0) →
      let res := findInitBridgeLoopM R prev next fuel H_L[iu] H_R[iv]
      res.time ≤ iu + (H_R.length - 1 - iv) + 1 ∧
      ∃ iu' iv', ∃ hiu' : iu' < H_L.length, ∃ hiv' : iv' < H_R.length,
        res.ret = (H_L[iu'], H_R[iv']) ∧
        (∀ (h : 0 < iu'), 0 < cross2D (P_inf H_L[iu' - 1]) (P_inf H_L[iu']) (P_inf H_R[iv'])) ∧
        (∀ (h : iu' + 1 < H_L.length),
          cross2D (P_inf H_L[iu']) (P_inf H_L[iu' + 1]) (P_inf H_R[iv']) < 0) ∧
        (∀ (h : 0 < iv'),
          cross2D (P_inf H_L[iu']) (P_inf H_R[iv' - 1]) (P_inf H_R[iv']) < 0) ∧
        (∀ (h : iv' + 1 < H_R.length),
          0 < cross2D (P_inf H_L[iu']) (P_inf H_R[iv']) (P_inf H_R[iv' + 1])) := by
  let P_inf : ℕ → Point2D := fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2)
  have hx : ∀ i j, i < R.size → j < R.size → i < j → (P_inf i).1 < (P_inf j).1 := by
    intro i j hi' hj' hij
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i hi', getElem!_pos R j hj']
    exact (hchain i j (by simpa using hi') (by simpa using hj') hij).1
  have h2D_inf : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (P_inf i) (P_inf j) (P_inf l) ≠ 0 ∧
      (0 < cross2D (P_inf i) (P_inf j) (P_inf l) ↔ lexPos2 (cross2DMax R[i]! R[j]! R[l]!)) := by
    intro i j l hi' hj' hl' hij hjl hli
    simpa only [P_inf, cross2D_pInf_eq_dual2DEps] using h2D i j l hi' hj' hl' hij hjl hli
  have hL_inc := List.pairwise_iff_getElem.mp hLL.1
  have hR_inc := List.pairwise_iff_getElem.mp hLR.1
  have hL_bd : ∀ j (hj : j < H_L.length), lo ≤ H_L[j] ∧ H_L[j] < mid :=
    fun j hj ↦ hLL.2.2.1 _ (List.getElem_mem hj)
  have hR_bd : ∀ j (hj : j < H_R.length), mid ≤ H_R[j] ∧ H_R[j] < hi :=
    fun j hj ↦ hLR.2.2.1 _ (List.getElem_mem hj)
  dsimp only
  intro fuel; induction fuel with
  | zero => intro iu iv _ _ hfuel; omega
  | succ f ih =>
    intro iu iv hiu hiv hfuel hI1 hI2
    set u := H_L[iu]; set v := H_R[iv]
    have hu_bd := hL_bd iu hiu; have hv_bd := hR_bd iv hiv
    have hstepR : (∀ h0 : 0 < iu, 0 < cross2D (P_inf H_L[iu - 1]) (P_inf u) (P_inf v)) →
        let m := match next[v]! with
          | some v' =>
            if !lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) then
              findInitBridgeLoopM R prev next f u v'
            else pure (u, v)
          | none => pure (u, v)
        m.time + 1 ≤ iu + (H_R.length - 1 - iv) + 1 ∧
        ∃ iu' iv', ∃ hiu' : iu' < H_L.length, ∃ hiv' : iv' < H_R.length,
          m.ret = (H_L[iu'], H_R[iv']) ∧
          (∀ (h : 0 < iu'), 0 < cross2D (P_inf H_L[iu' - 1]) (P_inf H_L[iu']) (P_inf H_R[iv'])) ∧
          (∀ (h : iu' + 1 < H_L.length),
            cross2D (P_inf H_L[iu']) (P_inf H_L[iu' + 1]) (P_inf H_R[iv']) < 0) ∧
          (∀ (h : 0 < iv'),
            cross2D (P_inf H_L[iu']) (P_inf H_R[iv' - 1]) (P_inf H_R[iv']) < 0) ∧
          (∀ (h : iv' + 1 < H_R.length),
            0 < cross2D (P_inf H_L[iu']) (P_inf H_R[iv']) (P_inf H_R[iv' + 1])) := by
      intro hprev_ok
      by_cases hiv1 : iv + 1 < H_R.length
      · have hnv : next[v]! = some (H_R[iv + 1]'hiv1) := by
          rw [hLR.2.2.2.2 iv hiv]; simp [hiv1]
        dsimp only
        rw [hnv]
        set v' := H_R[iv + 1]
        have hv'_bd := hR_bd (iv + 1) hiv1
        have hvv' : v < v' := hR_inc iv (iv + 1) hiv hiv1 (by omega)
        have hD := h2D_inf u v v' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        by_cases hneg : lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) = false
        · simp only [hneg, Bool.not_false, ↓reduceIte]
          have hcr_neg : cross2D (P_inf u) (P_inf v) (P_inf v') < 0 := by
            have hnp : ¬lexPos2 (cross2DMax R[u]! R[v]! R[v']!) := fun hp ↦ by
              have h1 := (lexPos2Bool_eq_true _).mpr hp; rw [hneg] at h1
              exact Bool.false_ne_true h1
            exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
          have hI1' : ∀ (h : iu + 1 < H_L.length),
              cross2D (P_inf u) (P_inf H_L[iu + 1]) (P_inf v') < 0 := by
            intro hiu1
            have hu1_bd := hL_bd (iu + 1) hiu1
            have huu1 : u < H_L[iu + 1] := hL_inc iu (iu + 1) hiu hiu1 (by omega)
            have h1 := hI1 hiu1
            have hx1 : (P_inf u).1 < (P_inf H_L[iu + 1]).1 := hx _ _ (by omega) (by omega) huu1
            have hx2 : (P_inf H_L[iu + 1]).1 < (P_inf v).1 :=
              hx _ _ (by omega) (by omega) (by omega)
            have hx3 : (P_inf v).1 < (P_inf v').1 := hx _ _ (by omega) (by omega) hvv'
            have hid : ((P_inf v).1 - (P_inf u).1) * cross2D (P_inf u) (P_inf H_L[iu +
              1]) (P_inf v') =
                ((P_inf v').1 - (P_inf u).1) * cross2D (P_inf u) (P_inf H_L[iu + 1]) (P_inf v) +
                ((P_inf H_L[iu + 1]).1 - (P_inf u).1) * cross2D (P_inf u) (P_inf v) (P_inf v') := by
              simp only [cross2D_eq]; ring
            nlinarith [mul_neg_of_pos_of_neg (show 0 < (P_inf v').1 - (P_inf u).1 by linarith) h1,
              mul_neg_of_pos_of_neg (show 0 < (P_inf H_L[iu +
                1]).1 - (P_inf u).1 by linarith) hcr_neg]
          have hI2' : ∀ (h : 0 < iv + 1),
              cross2D (P_inf u) (P_inf H_R[iv + 1 - 1]) (P_inf v') < 0 := by
            intro _
            simpa only [Nat.add_sub_cancel] using hcr_neg
          have hrec := ih iu (iv + 1) hiu hiv1 (by omega) hI1' hI2'
          have hrec1 : (findInitBridgeLoopM R prev next f u v').time ≤
              iu + (H_R.length - 1 - (iv + 1)) + 1 := hrec.1
          exact ⟨by omega, hrec.2⟩
        · have htrue : lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) = true :=
            Bool.eq_true_of_not_eq_false hneg
          simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure,
            TimeM.ret_pure, zero_add]
          have hcr_pos : 0 < cross2D (P_inf u) (P_inf v) (P_inf v') :=
            hD.2.mpr ((lexPos2Bool_eq_true _).mp htrue)
          exact ⟨by omega, iu, iv, hiu, hiv, rfl, hprev_ok, hI1, hI2, fun _ ↦ hcr_pos⟩
      · have hnv : next[v]! = none := by rw [hLR.2.2.2.2 iv hiv]; simp [hiv1]
        dsimp only
        rw [hnv]
        simp only [TimeM.time_pure, TimeM.ret_pure, zero_add]
        exact ⟨by omega, iu, iv, hiu, hiv, rfl, hprev_ok, hI1, hI2, fun h ↦ (hiv1 h).elim⟩
    simp only [findInitBridgeLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases hiu0 : 0 < iu
    · have hpu : prev[u]! = some (H_L[iu - 1]'(by omega)) := by
        rw [hLL.2.2.2.1 iu hiu]; simp [hiu0]
      rw [hpu]
      set u' := H_L[iu - 1]'(by omega)
      have hu'_bd := hL_bd (iu - 1) (by omega)
      have hu'u : u' < u := hL_inc (iu - 1) iu (by omega) hiu (by omega)
      have hD := h2D_inf u' u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      by_cases hneg : lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) = false
      · simp only [hneg, Bool.not_false, ↓reduceIte]
        have hcr_neg : cross2D (P_inf u') (P_inf u) (P_inf v) < 0 := by
          have hnp : ¬lexPos2 (cross2DMax R[u']! R[u]! R[v]!) := fun hp ↦ by
            have := (lexPos2Bool_eq_true _).mpr hp; rw [hneg] at this; exact Bool.false_ne_true this
          exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
        have hI1' : ∀ (h : iu - 1 + 1 < H_L.length),
            cross2D (P_inf u') (P_inf H_L[iu - 1 + 1]) (P_inf v) < 0 := by
          intro h
          have heq : H_L[iu - 1 + 1]'h = u := by congr 1; omega
          rw [heq]; exact hcr_neg
        have hI2' : ∀ (h : 0 < iv),
            cross2D (P_inf u') (P_inf H_R[iv - 1]) (P_inf v) < 0 := by
          intro hiv0
          have hv1_bd := hR_bd (iv - 1) (by omega)
          have hv1v : H_R[iv - 1] < v := hR_inc (iv - 1) iv (by omega) hiv (by omega)
          have h2 := hI2 hiv0
          have hx1 : (P_inf u').1 < (P_inf u).1 := hx _ _ (by omega) (by omega) hu'u
          have hx2 : (P_inf u).1 < (P_inf H_R[iv - 1]).1 := hx _ _ (by omega) (by omega) (by omega)
          have hx3 : (P_inf H_R[iv - 1]).1 < (P_inf v).1 := hx _ _ (by omega) (by omega) hv1v
          have hid : ((P_inf v).1 - (P_inf u).1) * cross2D (P_inf u') (P_inf H_R[iv -
            1]) (P_inf v) =
              ((P_inf v).1 - (P_inf u').1) * cross2D (P_inf u) (P_inf H_R[iv - 1]) (P_inf v) +
              ((P_inf v).1 - (P_inf H_R[iv - 1]).1) * cross2D (P_inf u') (P_inf u) (P_inf v) := by
            simp only [cross2D_eq]; ring
          nlinarith [mul_neg_of_pos_of_neg (show 0 < (P_inf v).1 - (P_inf u').1 by linarith) h2,
            mul_neg_of_pos_of_neg (show 0 < (P_inf v).1 - (P_inf H_R[iv -
              1]).1 by linarith) hcr_neg]
        have hrec := ih (iu - 1) iv (by omega) hiv (by omega) hI1' hI2'
        have hrec1 : (findInitBridgeLoopM R prev next f u' v).time ≤
            (iu - 1) + (H_R.length - 1 - iv) + 1 := hrec.1
        exact ⟨by omega, hrec.2⟩
      · have htrue : lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) = true :=
          Bool.eq_true_of_not_eq_false hneg
        simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcr_pos : 0 < cross2D (P_inf u') (P_inf u) (P_inf v) :=
          hD.2.mpr ((lexPos2Bool_eq_true _).mp htrue)
        have hst := hstepR (fun _ ↦ hcr_pos)
        exact ⟨by omega, hst.2⟩
    · have hpu : prev[u]! = none := by rw [hLL.2.2.2.1 iu hiu]; simp [hiu0]
      rw [hpu]
      dsimp only
      have hst := hstepR (fun h ↦ (hiu0 h).elim)
      exact ⟨by omega, hst.2⟩

/-- Exact specification of `findInitBridgeLoopM` starting at `(H_L.getLast, H_R.head)`:
runs in `≤ H_L.length + H_R.length` ticks and yields the unique lower bridge `(H_L[iu], H_R[iv])`
at `t → -∞`. -/
theorem findInitBridgeLoopM_spec {ε₁ : ℝ} {R : Array Point2D}
    {prev next : Array (Option ℕ)} {lo mid hi : ℕ} {H_L H_R : List ℕ}
    (hchain : IsMaximalChain R.toList) (hhi : hi ≤ R.size)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hLL : IsLinkedList prev next lo mid H_L) (hLR : IsLinkedList prev next mid hi H_R)
    {fuel : ℕ} (hfuel : H_L.length + H_R.length ≤ fuel) :
    let P_inf : ℕ → Point2D := fun i ↦ (R[i]!.1, -R[i]!.2 + ε₁ * R[i]!.1 ^ 2)
    let u0 := H_L.getLast hLL.2.1
    let v0 := H_R.head hLR.2.1
    let res := findInitBridgeLoopM R prev next fuel u0 v0
    res.time ≤ H_L.length + H_R.length ∧
    ∃ iu iv, ∃ hiu : iu < H_L.length, ∃ hiv : iv < H_R.length,
      res.ret = (H_L[iu], H_R[iv]) ∧
      (∀ (h : 0 < iu), 0 < cross2D (P_inf H_L[iu - 1]) (P_inf H_L[iu]) (P_inf H_R[iv])) ∧
      (∀ (h : iu + 1 < H_L.length),
        cross2D (P_inf H_L[iu]) (P_inf H_L[iu + 1]) (P_inf H_R[iv]) < 0) ∧
      (∀ (h : 0 < iv),
        cross2D (P_inf H_L[iu]) (P_inf H_R[iv - 1]) (P_inf H_R[iv]) < 0) ∧
      (∀ (h : iv + 1 < H_R.length),
        0 < cross2D (P_inf H_L[iu]) (P_inf H_R[iv]) (P_inf H_R[iv + 1])) := by
  have hLpos : 0 < H_L.length := List.length_pos_iff.mpr hLL.2.1
  have hRpos : 0 < H_R.length := List.length_pos_iff.mpr hLR.2.1
  have hu0 : H_L.getLast hLL.2.1 = H_L[H_L.length - 1]'(Nat.sub_lt hLpos one_pos) :=
    List.getLast_eq_getElem hLL.2.1
  have hv0 : H_R.head hLR.2.1 = H_R[0]'hRpos := List.head_eq_getElem hLR.2.1
  have hcore := findInitBridgeLoopM_core hchain hhi h2D hLL hLR fuel (H_L.length - 1) 0
    (Nat.sub_lt hLpos one_pos) hRpos (by omega) (fun h ↦ by omega) (fun h ↦ by omega)
  dsimp only at hcore ⊢
  rw [hu0, hv0]
  exact ⟨by omega, hcore.2⟩

/-! ### Section 3: 6-way earliest-event selector (`MergeAction`, `pickEarliestCand`) -/

/-- The next atomic action chosen by Chan's kinetic movie merge loop. -/
inductive MergeAction where
  | done : MergeAction
  | evL (ev : HullMovieEvent) : MergeAction
  | evR (ev : HullMovieEvent) : MergeAction
  | br1 (u' u v : ℕ) : MergeAction
  | br2 (u u' v : ℕ) : MergeAction
  | br3 (u v' v : ℕ) : MergeAction
  | br4 (u v v' : ℕ) : MergeAction
  deriving DecidableEq

/-- Keep `best` unless `cand` exists and has strictly smaller `time3` than `best` (breaking exact
`time3` ties in favor of earlier-priority candidates). -/
@[expose] noncomputable def betterCand (R : Array Point2D)
    (best cand : Option (MergeAction × (ℕ × ℕ × ℕ))) : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
  match best, cand with
  | none, c => c
  | some b, none => some b
  | some b, some c =>
    if time3LtBool R c.2.1 c.2.2.1 c.2.2.2 b.2.1 b.2.2.1 b.2.2.2 then some c else some b

/-- Select the earliest active candidate among `[evL, evR, br1, br2, br3, br4]`, breaking ties in
strict priority order `evL < evR < br1 < br2 < br3 < br4`. -/
@[expose] noncomputable def pickEarliestCand (R : Array Point2D) (prev next : Array (Option ℕ))
    (u v : ℕ) (mL mR : List HullMovieEvent) : MergeAction :=
  let c0 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match mL with
    | [] => none
    | e :: _ => some (.evL e, (e.a, e.b, e.c))
  let c1 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match mR with
    | [] => none
    | e :: _ => some (.evR e, (e.a, e.b, e.c))
  let c2 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match prev[u]! with
    | some u' =>
      if lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) then some (.br1 u' u v, (u', u, v)) else none
    | none => none
  let c3 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match next[u]! with
    | some u' =>
      if !lexPos2Bool (cross2DMax R[u]! R[u']! R[v]!) then some (.br2 u u' v, (u, u', v)) else none
    | none => none
  let c4 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match prev[v]! with
    | some v' =>
      if !lexPos2Bool (cross2DMax R[u]! R[v']! R[v]!) then some (.br3 u v' v, (u, v', v)) else none
    | none => none
  let c5 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
    match next[v]! with
    | some v' =>
      if lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) then some (.br4 u v v', (u, v, v')) else none
    | none => none
  let res := betterCand R
    (betterCand R (betterCand R (betterCand R (betterCand R c0 c1) c2) c3) c4) c5
  match res with
  | none => .done
  | some (act, _) => act

/-- Case formula for `betterCand R best cand`. -/
theorem betterCand_eq (R : Array Point2D) (best cand : Option (MergeAction × (ℕ × ℕ × ℕ))) :
    betterCand R best cand = match best, cand with
      | none, c => c
      | some b, none => some b
      | some b, some c =>
        if time3LtBool R c.2.1 c.2.2.1 c.2.2.2 b.2.1 b.2.2.1 b.2.2.2 then some c else some b :=
  rfl

/-- Explicit fold formula for `pickEarliestCand`. -/
theorem pickEarliestCand_eq (R : Array Point2D) (prev next : Array (Option ℕ))
    (u v : ℕ) (mL mR : List HullMovieEvent) :
    pickEarliestCand R prev next u v mL mR =
      let c0 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match mL with | [] => none | e :: _ => some (.evL e, (e.a, e.b, e.c))
      let c1 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match mR with | [] => none | e :: _ => some (.evR e, (e.a, e.b, e.c))
      let c2 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match prev[u]! with
        | some u' =>
          if lexPos2Bool (cross2DMax R[u']! R[u]! R[v]!) then some (.br1 u' u v, (u', u, v))
          else none
        | none => none
      let c3 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match next[u]! with
        | some u' =>
          if !lexPos2Bool (cross2DMax R[u]! R[u']! R[v]!) then some (.br2 u u' v, (u, u', v))
          else none
        | none => none
      let c4 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match prev[v]! with
        | some v' =>
          if !lexPos2Bool (cross2DMax R[u]! R[v']! R[v]!) then some (.br3 u v' v, (u, v', v))
          else none
        | none => none
      let c5 : Option (MergeAction × (ℕ × ℕ × ℕ)) :=
        match next[v]! with
        | some v' =>
          if lexPos2Bool (cross2DMax R[u]! R[v]! R[v']!) then some (.br4 u v v', (u, v, v'))
          else none
        | none => none
      match betterCand R
        (betterCand R (betterCand R (betterCand R (betterCand R c0 c1) c2) c3) c4) c5 with
      | none => .done
      | some (act, _) => act := rfl

/-- Helper: `betterCand R (some b) c = some b` whenever `c` is `none` or has `time3 ≥ time3 b`. -/
theorem betterCand_keep {ε₁ ε₂ : ℝ} {R : Array Point2D}
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {b : MergeAction × (ℕ × ℕ × ℕ)} {c : Option (MergeAction × (ℕ × ℕ × ℕ))}
    (hb : b.2.1 < R.size ∧ b.2.2.1 < R.size ∧ b.2.2.2 < R.size ∧
      b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2)
    (hc : ∀ x, c = some x → x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
      time3 ε₁ ε₂ R[b.2.1]! R[b.2.2.1]! R[b.2.2.2]! ≤
        time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]!) :
    betterCand R (some b) c = some b := by
  cases c with
  | none => rfl
  | some x =>
    have hx := hc x rfl
    have hnot : time3LtBool R x.2.1 x.2.2.1 x.2.2.2 b.2.1 b.2.2.1 b.2.2.2 = false := by
      rw [Bool.eq_false_iff]; intro ht
      have hlt := (hTime _ _ _ _ _ _ hx.1 hx.2.1 hx.2.2.1 hb.1 hb.2.1 hb.2.2.1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mp ht
      linarith [hx.2.2.2.2.2]
    simp [betterCand, hnot]

/-- Helper: `betterCand R best (some c) = some c` whenever `best` is `none` or has
`time3 c < time3 b`. -/
theorem betterCand_take {ε₁ ε₂ : ℝ} {R : Array Point2D}
    (hTime : ∀ a b c d e f, a < R.size → b < R.size → c < R.size → d < R.size → e < R.size →
      f < R.size → a ≠ b → b ≠ c → c ≠ a → d ≠ e → e ≠ f → f ≠ d →
      (time3LtBool R a b c d e f = true ↔
        time3 ε₁ ε₂ R[a]! R[b]! R[c]! < time3 ε₁ ε₂ R[d]! R[e]! R[f]!))
    {best : Option (MergeAction × (ℕ × ℕ × ℕ))} {c : MergeAction × (ℕ × ℕ × ℕ)}
    (hc : c.2.1 < R.size ∧ c.2.2.1 < R.size ∧ c.2.2.2 < R.size ∧
      c.2.1 < c.2.2.1 ∧ c.2.2.1 < c.2.2.2)
    (hb : ∀ x, best = some x → x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
      time3 ε₁ ε₂ R[c.2.1]! R[c.2.2.1]! R[c.2.2.2]! <
        time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]!) :
    betterCand R best (some c) = some c := by
  cases best with
  | none => rfl
  | some x =>
    have hx := hb x rfl
    have ht : time3LtBool R c.2.1 c.2.2.1 c.2.2.2 x.2.1 x.2.2.1 x.2.2.2 = true :=
      (hTime _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2.1 hx.1 hx.2.1 hx.2.2.1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mpr hx.2.2.2.2.2
    simp [betterCand, ht]

/-- Helper: folding `betterCand` over a list of valid candidates with `time3 > t` yields either
`none` or `some x` with `time3 x > t`. -/
theorem betterCand_gt_closed {ε₁ ε₂ : ℝ} {R : Array Point2D} {t : ℝ}
    {a b : Option (MergeAction × (ℕ × ℕ × ℕ))}
    (ha : ∀ x, a = some x → x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
      t < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]!)
    (hb : ∀ x, b = some x → x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
      t < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]!) :
    ∀ x, betterCand R a b = some x →
      x.2.1 < R.size ∧ x.2.2.1 < R.size ∧ x.2.2.2 < R.size ∧
      x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
      t < time3 ε₁ ε₂ R[x.2.1]! R[x.2.2.1]! R[x.2.2.2]! := by
  cases a with
  | none => exact hb
  | some xa =>
    cases b with
    | none => exact ha
    | some xb =>
      intro x hx
      simp only [betterCand] at hx
      split_ifs at hx
      · exact hb x hx
      · exact ha x hx

/-! ### Section 4: Kinetic bridge invariants (`ActiveBridgeAt`) & transition lemmas -/

/-- `(H_L[iu], H_R[iv])` satisfies all 4 strict lower-bridge tangent inequalities at time `t`. -/
@[expose] def ActiveBridgeAt (ε₁ ε₂ : ℝ) (R : Array Point2D) (H_L H_R : List ℕ)
    (iu iv : ℕ) (t : ℝ) : Prop :=
  ∃ hiu : iu < H_L.length, ∃ hiv : iv < H_R.length,
    (∀ (h : 0 < iu),
      0 < cross2D (projT ε₁ ε₂ R[H_L[iu - 1]]! t) (projT ε₁ ε₂ R[H_L[iu]]! t)
        (projT ε₁ ε₂ R[H_R[iv]]! t)) ∧
    (∀ (h : iu + 1 < H_L.length),
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! t) (projT ε₁ ε₂ R[H_L[iu + 1]]! t)
        (projT ε₁ ε₂ R[H_R[iv]]! t) < 0) ∧
    (∀ (h : 0 < iv),
      cross2D (projT ε₁ ε₂ R[H_L[iu]]! t) (projT ε₁ ε₂ R[H_R[iv - 1]]! t)
        (projT ε₁ ε₂ R[H_R[iv]]! t) < 0) ∧
    (∀ (h : iv + 1 < H_R.length),
      0 < cross2D (projT ε₁ ε₂ R[H_L[iu]]! t) (projT ε₁ ε₂ R[H_R[iv]]! t)
        (projT ε₁ ε₂ R[H_R[iv + 1]]! t))

/-- Every active bridge candidate at a valid bridge `(H_L[iu], H_R[iv])` at time `t` has
`t < time3` strictly! -/
theorem activeBridgeAt_future_times_gt {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {H_L H_R : List ℕ} {iu iv : ℕ} {t : ℝ}
    (hL_inc : H_L.Pairwise (· < ·)) (hR_inc : H_R.Pairwise (· < ·))
    (hL_lt : ∀ x ∈ H_L, x < R.size) (hR_lt : ∀ x ∈ H_R, x < R.size)
    (hsep : ∀ a ∈ H_L, ∀ b ∈ H_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hBr : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t) :
    let hiu := hBr.1; let hiv := hBr.2.1
    let u := H_L[iu]'hiu; let v := H_R[iv]'hiv
    (∀ (h : 0 < iu), lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) = true →
      t < time3 ε₁ ε₂ R[H_L[iu - 1]]! R[u]! R[v]!) ∧
    (∀ (h : iu + 1 < H_L.length), lexPos2Bool (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) = false →
      t < time3 ε₁ ε₂ R[u]! R[H_L[iu + 1]]! R[v]!) ∧
    (∀ (h : 0 < iv), lexPos2Bool (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) = false →
      t < time3 ε₁ ε₂ R[u]! R[H_R[iv - 1]]! R[v]!) ∧
    (∀ (h : iv + 1 < H_R.length), lexPos2Bool (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) = true →
      t < time3 ε₁ ε₂ R[u]! R[v]! R[H_R[iv + 1]]!) := by
  obtain ⟨hiu, hiv, h1, h2, h3, h4⟩ := hBr
  set u := H_L[iu]; set v := H_R[iv]
  have hu_lt := hL_lt u (List.getElem_mem hiu)
  have hv_lt := hR_lt v (List.getElem_mem hiv)
  have huv : u < v := hsep u (List.getElem_mem hiu) v (List.getElem_mem hiv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0 hact
    have hu' := hL_lt _ (List.getElem_mem (show iu - 1 < H_L.length by omega))
    have hlt := List.pairwise_iff_getElem.mp hL_inc (iu - 1) iu (by omega) hiu (by omega)
    have hD := h2D _ u v hu' hu_lt hv_lt (by omega) (by omega) (by omega)
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[u]!)
        (dual2DEps ε₁ R[v]!) := hD.2.mpr ((lexPos2Bool_eq_true _).mp hact)
    have hcr := h1 h0
    rw [cross2D_projT] at hcr
    rw [time3_eq, lt_div_iff₀ hDpos]; linarith
  · intro h1lt hact
    have hu' := hL_lt _ (List.getElem_mem h1lt)
    have hlt := List.pairwise_iff_getElem.mp hL_inc iu (iu + 1) hiu h1lt (by omega)
    have huv' := hsep _ (List.getElem_mem h1lt) v (List.getElem_mem hiv)
    have hD := h2D u _ v hu_lt hu' hv_lt (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
        (dual2DEps ε₁ R[v]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) := fun hp ↦ by
        have := (lexPos2Bool_eq_true _).mpr hp; rw [hact] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have hcr := h2 h1lt
    rw [cross2D_projT] at hcr
    rw [time3_eq, lt_div_iff_of_neg hDneg]; linarith
  · intro h0 hact
    have hv' := hR_lt _ (List.getElem_mem (show iv - 1 < H_R.length by omega))
    have hlt := List.pairwise_iff_getElem.mp hR_inc (iv - 1) iv (by omega) hiv (by omega)
    have huv' := hsep u (List.getElem_mem hiu) _ (List.getElem_mem (show iv -
      1 < H_R.length by omega))
    have hD := h2D u _ v hu_lt hv' hv_lt (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
        (dual2DEps ε₁ R[v]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) := fun hp ↦ by
        have := (lexPos2Bool_eq_true _).mpr hp; rw [hact] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have hcr := h3 h0
    rw [cross2D_projT] at hcr
    rw [time3_eq, lt_div_iff_of_neg hDneg]; linarith
  · intro h1lt hact
    have hv' := hR_lt _ (List.getElem_mem h1lt)
    have hlt := List.pairwise_iff_getElem.mp hR_inc iv (iv + 1) hiv h1lt (by omega)
    have hD := h2D u v _ hu_lt hv_lt hv' (by omega) (by omega) (by omega)
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!)
        (dual2DEps ε₁ R[H_R[iv + 1]]!) := hD.2.mpr ((lexPos2Bool_eq_true _).mp hact)
    have hcr := h4 h1lt
    rw [cross2D_projT] at hcr
    rw [time3_eq, lt_div_iff₀ hDpos]; linarith

/-- If `ActiveBridgeAt` holds at time `t` and NO bridge candidate is active (all 4 neighbors either
don't exist or move away from collinearity as time increases), then `ActiveBridgeAt` continues to
hold for ALL `s ≥ t`! -/
theorem activeBridgeAt_none_active_implies_valid_all_gt {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {H_L H_R : List ℕ} {iu iv : ℕ} {t : ℝ}
    (hL_inc : H_L.Pairwise (· < ·)) (hR_inc : H_R.Pairwise (· < ·))
    (hL_lt : ∀ x ∈ H_L, x < R.size) (hR_lt : ∀ x ∈ H_R, x < R.size)
    (hsep : ∀ a ∈ H_L, ∀ b ∈ H_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hBr : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t)
    (hno1 : ∀ (h : 0 < iu),
      lexPos2Bool (cross2DMax R[H_L[iu - 1]'(by have := hBr.1; omega)]! R[H_L[iu]'hBr.1]!
        R[H_R[iv]'hBr.2.1]!) = false)
    (hno2 : ∀ (h : iu + 1 < H_L.length),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_L[iu + 1]'h]! R[H_R[iv]'hBr.2.1]!) = true)
    (hno3 : ∀ (h : 0 < iv),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_R[iv - 1]'(by have := hBr.2.1; omega)]!
        R[H_R[iv]'hBr.2.1]!) = true)
    (hno4 : ∀ (h : iv + 1 < H_R.length),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_R[iv]'hBr.2.1]! R[H_R[iv + 1]'h]!) = false) :
    ∀ s : ℝ, t ≤ s → ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv s := by
  obtain ⟨hiu, hiv, h1, h2, h3, h4⟩ := hBr
  set u := H_L[iu]; set v := H_R[iv]
  have hu_lt := hL_lt u (List.getElem_mem hiu)
  have hv_lt := hR_lt v (List.getElem_mem hiv)
  have huv : u < v := hsep u (List.getElem_mem hiu) v (List.getElem_mem hiv)
  intro s hts
  refine ⟨hiu, hiv, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hu' := hL_lt _ (List.getElem_mem (show iu - 1 < H_L.length by omega))
    have hlt := List.pairwise_iff_getElem.mp hL_inc (iu - 1) iu (by omega) hiu (by omega)
    have hD := h2D _ u v hu' hu_lt hv_lt (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[u]!)
        (dual2DEps ε₁ R[v]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) := fun hp ↦ by
        have := (lexPos2Bool_eq_true _).mpr hp; rw [hno1 h0] at this; exact Bool.false_ne_true this
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have ht := h1 h0
    rw [cross2D_projT] at ht ⊢
    nlinarith
  · intro h1lt
    have hu' := hL_lt _ (List.getElem_mem h1lt)
    have hlt := List.pairwise_iff_getElem.mp hL_inc iu (iu + 1) hiu h1lt (by omega)
    have huv' := hsep _ (List.getElem_mem h1lt) v (List.getElem_mem hiv)
    have hD := h2D u _ v hu_lt hu' hv_lt (by omega) (by omega) (by omega)
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
        (dual2DEps ε₁ R[v]!) := hD.2.mpr ((lexPos2Bool_eq_true _).mp (hno2 h1lt))
    have ht := h2 h1lt
    rw [cross2D_projT] at ht ⊢
    nlinarith
  · intro h0
    have hv' := hR_lt _ (List.getElem_mem (show iv - 1 < H_R.length by omega))
    have hlt := List.pairwise_iff_getElem.mp hR_inc (iv - 1) iv (by omega) hiv (by omega)
    have huv' := hsep u (List.getElem_mem hiu) _ (List.getElem_mem (show iv -
      1 < H_R.length by omega))
    have hD := h2D u _ v hu_lt hv' hv_lt (by omega) (by omega) (by omega)
    have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
        (dual2DEps ε₁ R[v]!) := hD.2.mpr ((lexPos2Bool_eq_true _).mp (hno3 h0))
    have ht := h3 h0
    rw [cross2D_projT] at ht ⊢
    nlinarith
  · intro h1lt
    have hv' := hR_lt _ (List.getElem_mem h1lt)
    have hlt := List.pairwise_iff_getElem.mp hR_inc iv (iv + 1) hiv h1lt (by omega)
    have hD := h2D u v _ hu_lt hv_lt hv' (by omega) (by omega) (by omega)
    have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!)
        (dual2DEps ε₁ R[H_R[iv + 1]]!) < 0 := by
      have hnp : ¬lexPos2 (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) := fun hp ↦ by
        have h1 := (lexPos2Bool_eq_true _).mpr hp; rw [hno4 h1lt] at h1
        exact Bool.false_ne_true h1
      exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
    have ht := h4 h1lt
    rw [cross2D_projT] at ht ⊢
    nlinarith

/-- **Initial Bridge Valid at Very Negative Time (`activeBridgeAt_neg_inf`)**:
Any bridge `(H_L[iu], H_R[iv])` satisfying the 4 strict tangent inequalities on `P_inf` at `t → -∞`
satisfies `ActiveBridgeAt` at every sufficiently negative real `t` (`t < T_0`). -/
theorem activeBridgeAt_neg_inf {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {H_L H_R : List ℕ} {iu iv : ℕ}
    (hL_inc : H_L.Pairwise (· < ·)) (hR_inc : H_R.Pairwise (· < ·))
    (hL_lt : ∀ x ∈ H_L, x < R.size) (hR_lt : ∀ x ∈ H_R, x < R.size)
    (hsep : ∀ a ∈ H_L, ∀ b ∈ H_R, a < b)
    (_h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (hiu : iu < H_L.length) (hiv : iv < H_R.length)
    (hp1 : ∀ (h : 0 < iu),
      0 < cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[H_L[iu]]!)
        (dual2DEps ε₁ R[H_R[iv]]!))
    (hp2 : ∀ (h : iu + 1 < H_L.length),
      cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
        (dual2DEps ε₁ R[H_R[iv]]!) < 0)
    (hp3 : ∀ (h : 0 < iv),
      cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
        (dual2DEps ε₁ R[H_R[iv]]!) < 0)
    (hp4 : ∀ (h : iv + 1 < H_R.length),
      0 < cross2D (dual2DEps ε₁ R[H_L[iu]]!) (dual2DEps ε₁ R[H_R[iv]]!)
        (dual2DEps ε₁ R[H_R[iv + 1]]!)) :
    ∀ t : ℝ,
      (∀ i < R.size, ∀ j < R.size, ∀ k < R.size, i < j → j < k →
        t < time3 ε₁ ε₂ R[i]! R[j]! R[k]!) →
      ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t := by
  intro t ht_lt
  set u := H_L[iu]; set v := H_R[iv]
  have hu_lt := hL_lt u (List.getElem_mem hiu)
  have hv_lt := hR_lt v (List.getElem_mem hiv)
  have huv := hsep u (List.getElem_mem hiu) v (List.getElem_mem hiv)
  refine ⟨hiu, hiv, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hDpos := hp1 h0
    have hlt := ht_lt _ (hL_lt _ (List.getElem_mem (by omega))) u hu_lt v hv_lt
      (List.pairwise_iff_getElem.mp hL_inc (iu - 1) iu (by omega) hiu (by omega)) huv
    rw [cross2D_projT]; rw [time3_eq, lt_div_iff₀ hDpos] at hlt; linarith
  · intro h1
    have hDneg := hp2 h1
    have hlt := ht_lt u hu_lt _ (hL_lt _ (List.getElem_mem h1)) v hv_lt
      (List.pairwise_iff_getElem.mp hL_inc iu (iu + 1) hiu h1 (by omega))
      (hsep _ (List.getElem_mem h1) v (List.getElem_mem hiv))
    rw [cross2D_projT]; rw [time3_eq, lt_div_iff_of_neg hDneg] at hlt; linarith
  · intro h0
    have hDneg := hp3 h0
    have hlt := ht_lt u hu_lt _ (hR_lt _ (List.getElem_mem (by omega))) v hv_lt
      (hsep u (List.getElem_mem hiu) _ (List.getElem_mem (by omega)))
      (List.pairwise_iff_getElem.mp hR_inc (iv - 1) iv (by omega) hiv (by omega))
    rw [cross2D_projT]; rw [time3_eq, lt_div_iff_of_neg hDneg] at hlt; linarith
  · intro h1
    have hDpos := hp4 h1
    have hlt := ht_lt u hu_lt v hv_lt _ (hR_lt _ (List.getElem_mem h1)) huv
      (List.pairwise_iff_getElem.mp hR_inc iv (iv + 1) hiv h1 (by omega))
    rw [cross2D_projT]; rw [time3_eq, lt_div_iff₀ hDpos] at hlt; linarith

/-- Helper for `activeBridgeAt_limit_support_and_neighbors`: at the limit time `t*`, any collinear
point `m ∈ (L ∪ S_R) \ {u, v}` must be one of the 4 immediate bridge neighbors with its active
orientation and event time `t*`. -/
private theorem activeBridgeAt_limit_collinear_is_neighbor {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv : ℕ} {t tstar : ℝ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (htt : t < tstar)
    (hH : ∀ s, t ≤ s → s < tstar →
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L H_L ∧
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R H_R)
    (hBr : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t)
    (hweak : ∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[H_L[iu]'hBr.1]! tstar)
      (projT ε₁ ε₂ R[H_R[iv]'hBr.2.1]! tstar) (projT ε₁ ε₂ R[m]! tstar)) :
    let hiu := hBr.1; let hiv := hBr.2.1
    let u := H_L[iu]'hiu; let v := H_R[iv]'hiv
    ∀ m ∈ L ∪ S_R, m ≠ u → m ≠ v →
      cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) = 0 →
      (∃ h : 0 < iu, m = H_L[iu - 1] ∧
        lexPos2Bool (cross2DMax R[m]! R[u]! R[v]!) = true ∧
        time3 ε₁ ε₂ R[m]! R[u]! R[v]! = tstar) ∨
      (∃ h : iu + 1 < H_L.length, m = H_L[iu + 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[m]! R[v]!) = false ∧
        time3 ε₁ ε₂ R[u]! R[m]! R[v]! = tstar) ∨
      (∃ h : 0 < iv, m = H_R[iv - 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[m]! R[v]!) = false ∧
        time3 ε₁ ε₂ R[u]! R[m]! R[v]! = tstar) ∨
      (∃ h : iv + 1 < H_R.length, m = H_R[iv + 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[v]! R[m]!) = true ∧
        time3 ε₁ ε₂ R[u]! R[v]! R[m]! = tstar) := by
  dsimp only
  intro m hm hmu hmv hcol
  obtain ⟨hiu, hiv, h1, h2, h3, h4⟩ := hBr
  set u := H_L[iu]; set v := H_R[iv]
  have hHt := hH t le_rfl htt
  have huL : u ∈ L := hHt.1.2.2.1 _ (List.getElem_mem hiu)
  have hvR : v ∈ S_R := hHt.2.2.2.1 _ (List.getElem_mem hiv)
  have hu_lt := hL_lt u huL; have hv_lt := hR_lt v hvR
  have huv : u < v := hsep u huL v hvR
  have hU_lt : ∀ w ∈ L ∪ S_R, w < R.size := fun w hw ↦
    (Finset.mem_union.mp hw).elim (hL_lt w) (hR_lt w)
  have hx : ∀ s : ℝ, ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j →
      (projT ε₁ ε₂ R[i]! s).1 < (projT ε₁ ε₂ R[j]! s).1 := fun _ i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hU_lt i hi), getElem!_pos R j (hU_lt j hj)]
    exact (hchain i j (by simpa using hU_lt i hi) (by simpa using hU_lt j hj) hij).1
  let P0 : ℕ → Point2D := fun i ↦ projT ε₁ ε₂ R[i]! tstar
  have hcol' : cross2D (P0 u) (P0 v) (P0 m) = 0 := hcol
  have hm_lt := hU_lt m hm
  have hDm := h2D u v m hu_lt hv_lt hm_lt huv.ne hmv.symm hmu
  have ht_m : time3 ε₁ ε₂ R[u]! R[v]! R[m]! = tstar := by
    rw [cross2D_projT] at hcol
    rw [time3_eq, div_eq_iff hDm.1]; linarith
  have hno_4th : ∀ w ∈ L ∪ S_R, w ≠ u → w ≠ v → w ≠ m →
      cross2D (P0 u) (P0 v) (P0 w) ≠ 0 := by
    intro w hw hwu hwv hwm hcw
    have hbr := cross2D_projT_at_time3 (ε₂ := ε₂) hDm.1 R[w]!
    rw [ht_m] at hbr
    change cross2D _ _ _ * cross2D (P0 u) (P0 v) (P0 w) = _ at hbr
    rw [hcw, mul_zero] at hbr
    have hxuv : R[v]!.1 - R[u]!.1 ≠ 0 := ne_of_gt (sub_pos.mpr
      (hx tstar u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv))
    have hdet := (h3D u v m w hu_lt hv_lt hm_lt (hU_lt w hw) huv.ne hmu.symm hwu.symm
      hmv.symm hwv.symm hwm.symm).1
    exact mul_ne_zero hxuv hdet hbr.symm
  have hEdge_weak_L : ∀ j (hj : j + 1 < H_L.length), ∀ q ∈ L,
      0 ≤ cross2D (P0 H_L[j]) (P0 H_L[j + 1]) (P0 q) := by
    intro j hj q hq
    by_cases hq' : q = H_L[j] ∨ q = H_L[j + 1]
    · rcases hq' with rfl | rfl <;> (simp only [cross2D_eq]; ring_nf; linarith)
    · push Not at hq'
      by_contra hneg; push Not at hneg
      have hxL : ∀ s : ℝ, ∀ a ∈ L, ∀ b ∈ L, a < b →
          (projT ε₁ ε₂ R[a]! s).1 < (projT ε₁ ε₂ R[b]! s).1 :=
        fun s a ha b hb h ↦ hx s a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) h
      have hpos_t := isLowerHullList_edge_above (hxL t) hHt.1 hj hq hq'.1 hq'.2
      set A := crossUZ ε₂ R[H_L[j]]! R[H_L[j + 1]]! R[q]!
      set D := cross2D (dual2DEps ε₁ R[H_L[j]]!) (dual2DEps ε₁ R[H_L[j + 1]]!) (dual2DEps ε₁ R[q]!)
      rw [cross2D_projT] at hpos_t hneg
      have hDpos : 0 < D := by nlinarith
      set s0 := A / D
      have hs0_gt : t < s0 := by rw [lt_div_iff₀ hDpos]; linarith
      have hs0_lt : s0 < tstar := by rw [div_lt_iff₀ hDpos]; linarith
      have h0 := isLowerHullList_edge_above (hxL s0) (hH s0 hs0_gt.le hs0_lt).1 hj hq hq'.1 hq'.2
      rw [cross2D_projT, div_mul_cancel₀ _ hDpos.ne', sub_self] at h0
      exact lt_irrefl 0 h0
  have hEdge_weak_R : ∀ j (hj : j + 1 < H_R.length), ∀ q ∈ S_R,
      0 ≤ cross2D (P0 H_R[j]) (P0 H_R[j + 1]) (P0 q) := by
    intro j hj q hq
    by_cases hq' : q = H_R[j] ∨ q = H_R[j + 1]
    · rcases hq' with rfl | rfl <;> (simp only [cross2D_eq]; ring_nf; linarith)
    · push Not at hq'
      by_contra hneg; push Not at hneg
      have hxR : ∀ s : ℝ, ∀ a ∈ S_R, ∀ b ∈ S_R, a < b →
          (projT ε₁ ε₂ R[a]! s).1 < (projT ε₁ ε₂ R[b]! s).1 :=
        fun s a ha b hb h ↦ hx s a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) h
      have hpos_t := isLowerHullList_edge_above (hxR t) hHt.2 hj hq hq'.1 hq'.2
      set A := crossUZ ε₂ R[H_R[j]]! R[H_R[j + 1]]! R[q]!
      set D := cross2D (dual2DEps ε₁ R[H_R[j]]!) (dual2DEps ε₁ R[H_R[j + 1]]!) (dual2DEps ε₁ R[q]!)
      rw [cross2D_projT] at hpos_t hneg
      have hDpos : 0 < D := by nlinarith
      set s0 := A / D
      have hs0_gt : t < s0 := by rw [lt_div_iff₀ hDpos]; linarith
      have hs0_lt : s0 < tstar := by rw [div_lt_iff₀ hDpos]; linarith
      have h0 := isLowerHullList_edge_above (hxR s0) (hH s0 hs0_gt.le hs0_lt).2 hj hq hq'.1 hq'.2
      rw [cross2D_projT, div_mul_cancel₀ _ hDpos.ne', sub_self] at h0
      exact lt_irrefl 0 h0
  rcases Finset.mem_union.mp hm with hmL | hmR
  · rcases lt_or_gt_of_ne hmu with hlt | hgt
    · have hiu0 : 0 < iu := by
        by_contra h0; have : iu = 0 := by omega
        subst this
        have := (hHt.1.2.2.2.1 m hmL).1; rw [getElem!_pos H_L 0 hiu] at this; omega
      set u' := H_L[iu - 1]'(by omega)
      have hu'L := hHt.1.2.2.1 u' (List.getElem_mem (by omega))
      have hmu' : m = u' := by
        by_contra hne
        have hidx : H_L[iu - 1 + 1]'(by omega) = u := by congr 1; omega
        have he_m := hEdge_weak_L (iu - 1) (by omega) m hmL
        rw [hidx] at he_m
        have hu'_ge := hweak u' (Finset.mem_union_left _ hu'L)
        have hxmu := hx tstar m (Finset.mem_union_left _ hmL) u (Finset.mem_union_left _ huL) hlt
        have hxuv := hx tstar u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv
        have hid : ((P0 u).1 - (P0 u').1) * cross2D (P0 u) (P0 v) (P0 m) =
            ((P0 u).1 - (P0 m).1) * cross2D (P0 u) (P0 v) (P0 u') +
            ((P0 v).1 - (P0 u).1) * cross2D (P0 u') (P0 u) (P0 m) := by
          simp only [cross2D_eq]; ring
        rw [hcol', mul_zero] at hid
        have hu'0 : cross2D (P0 u) (P0 v) (P0 u') = 0 := by
          have hp : ((P0 u).1 - (P0 m).1) * cross2D (P0 u) (P0 v) (P0 u') = 0 := by
            linarith [mul_nonneg (show 0 ≤ (P0 u).1 - (P0 m).1 by linarith [hxmu]) hu'_ge,
              mul_nonneg (show 0 ≤ (P0 v).1 - (P0 u).1 by linarith [hxuv]) he_m, hid]
          exact (mul_eq_zero.mp hp).resolve_left (by linarith [hxmu])
        exact hno_4th u' (Finset.mem_union_left _ hu'L)
          (ne_of_lt (List.pairwise_iff_getElem.mp hHt.1.1 (iu - 1) iu (by omega) hiu (by omega)))
          (hsep u' hu'L v hvR).ne (Ne.symm hne) hu'0
      left
      refine ⟨hiu0, hmu', ?_, ?_⟩
      · have hpos_t : 0 < cross2D (projT ε₁ ε₂ R[u']! t) (projT ε₁ ε₂ R[u]! t)
            (projT ε₁ ε₂ R[v]! t) := h1 hiu0
        rw [← hmu'] at hpos_t
        have hcr_m : cross2D (P0 m) (P0 u) (P0 v) = 0 := by
          have : cross2D (P0 m) (P0 u) (P0 v) = cross2D (P0 u) (P0 v) (P0 m) := by
            simp only [cross2D_eq]; ring
          rw [this, hcol']
        rw [cross2D_projT] at hpos_t hcr_m
        have hDpos : 0 < cross2D (dual2DEps ε₁ R[m]!) (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!)
          := by
          have hmul : 0 < (tstar - t) *
              cross2D (dual2DEps ε₁ R[m]!) (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) := by
            rw [sub_mul]; linarith [hpos_t, hcr_m]
          exact pos_of_mul_pos_right hmul (by linarith [htt])
        exact (lexPos2Bool_eq_true _).mpr
          ((h2D m u v hm_lt hu_lt hv_lt hlt.ne huv.ne hmv.symm).2.mp hDpos)
      · rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[m]!).2.2.2.1]; exact ht_m
    · have hiu1 : iu + 1 < H_L.length := by
        by_contra hlast; have : iu = H_L.length - 1 := by omega
        subst this
        have := (hHt.1.2.2.2.1 m hmL).2; rw [getElem!_pos H_L (H_L.length - 1) hiu] at this; omega
      set u' := H_L[iu + 1]'hiu1
      have hu'L := hHt.1.2.2.1 u' (List.getElem_mem hiu1)
      have hmu' : m = u' := by
        by_contra hne
        have he_m := hEdge_weak_L iu hiu1 m hmL
        have hu'_ge := hweak u' (Finset.mem_union_left _ hu'L)
        have hxum := hx tstar u (Finset.mem_union_left _ huL) m (Finset.mem_union_left _ hmL) hgt
        have hxuv := hx tstar u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv
        have hid : ((P0 u').1 - (P0 u).1) * cross2D (P0 u) (P0 v) (P0 m) =
            ((P0 m).1 - (P0 u).1) * cross2D (P0 u) (P0 v) (P0 u') +
            ((P0 v).1 - (P0 u).1) * cross2D (P0 u) (P0 u') (P0 m) := by
          simp only [cross2D_eq]; ring
        rw [hcol', mul_zero] at hid
        have hu'0 : cross2D (P0 u) (P0 v) (P0 u') = 0 := by
          have hp : ((P0 m).1 - (P0 u).1) * cross2D (P0 u) (P0 v) (P0 u') = 0 := by
            linarith [mul_nonneg (show 0 ≤ (P0 m).1 - (P0 u).1 by linarith [hxum]) hu'_ge,
              mul_nonneg (show 0 ≤ (P0 v).1 - (P0 u).1 by linarith [hxuv]) he_m, hid]
          exact (mul_eq_zero.mp hp).resolve_left (by linarith [hxum])
        exact hno_4th u' (Finset.mem_union_left _ hu'L)
          (ne_of_gt (List.pairwise_iff_getElem.mp hHt.1.1 iu (iu + 1) hiu hiu1 (by omega)))
          (hsep u' hu'L v hvR).ne (Ne.symm hne) hu'0
      right; left
      refine ⟨hiu1, hmu', ?_, ?_⟩
      · have hneg_t : cross2D (projT ε₁ ε₂ R[u]! t) (projT ε₁ ε₂ R[u']! t)
            (projT ε₁ ε₂ R[v]! t) < 0 := h2 hiu1
        rw [← hmu'] at hneg_t
        have hcr_m : cross2D (P0 u) (P0 m) (P0 v) = 0 := by
          have : cross2D (P0 u) (P0 m) (P0 v) = -cross2D (P0 u) (P0 v) (P0 m) := by
            simp only [cross2D_eq]; ring
          rw [this, hcol', neg_zero]
        rw [cross2D_projT] at hneg_t hcr_m
        have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[m]!)
          (dual2DEps ε₁ R[v]!) < 0 := by
          have hmul : (tstar - t) *
              cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[m]!) (dual2DEps ε₁ R[v]!) < 0 := by
            rw [sub_mul]; linarith [hneg_t, hcr_m]
          exact neg_of_mul_neg_right hmul (by linarith [htt])
        rw [Bool.eq_false_iff]; intro ht
        have := (h2D u m v hu_lt hm_lt hv_lt hgt.ne hmv huv.ne').2.mpr
          ((lexPos2Bool_eq_true _).mp ht)
        linarith
      · rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[m]!).1]; exact ht_m
  · rcases lt_or_gt_of_ne hmv with hlt | hgt
    · have hiv0 : 0 < iv := by
        by_contra h0; have : iv = 0 := by omega
        subst this
        have := (hHt.2.2.2.2.1 m hmR).1; rw [getElem!_pos H_R 0 hiv] at this; omega
      set v' := H_R[iv - 1]'(by omega)
      have hv'R := hHt.2.2.2.1 v' (List.getElem_mem (by omega))
      have hmv' : m = v' := by
        by_contra hne
        have hidx : H_R[iv - 1 + 1]'(by omega) = v := by congr 1; omega
        have he_m := hEdge_weak_R (iv - 1) (by omega) m hmR
        rw [hidx] at he_m
        have hv'_ge := hweak v' (Finset.mem_union_right _ hv'R)
        have hxmv := hx tstar m (Finset.mem_union_right _ hmR) v (Finset.mem_union_right _ hvR) hlt
        have hxuv := hx tstar u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv
        have hid : ((P0 v).1 - (P0 v').1) * cross2D (P0 u) (P0 v) (P0 m) =
            ((P0 v).1 - (P0 m).1) * cross2D (P0 u) (P0 v) (P0 v') +
            ((P0 v).1 - (P0 u).1) * cross2D (P0 v') (P0 v) (P0 m) := by
          simp only [cross2D_eq]; ring
        rw [hcol', mul_zero] at hid
        have hv'0 : cross2D (P0 u) (P0 v) (P0 v') = 0 := by
          have hp : ((P0 v).1 - (P0 m).1) * cross2D (P0 u) (P0 v) (P0 v') = 0 := by
            linarith [mul_nonneg (show 0 ≤ (P0 v).1 - (P0 m).1 by linarith [hxmv]) hv'_ge,
              mul_nonneg (show 0 ≤ (P0 v).1 - (P0 u).1 by linarith [hxuv]) he_m, hid]
          exact (mul_eq_zero.mp hp).resolve_left (by linarith [hxmv])
        exact hno_4th v' (Finset.mem_union_right _ hv'R)
          (hsep u huL v' hv'R).ne'
          (ne_of_lt (List.pairwise_iff_getElem.mp hHt.2.1 (iv - 1) iv (by omega) hiv (by omega)))
          (Ne.symm hne) hv'0
      right; right; left
      refine ⟨hiv0, hmv', ?_, ?_⟩
      · have hneg_t : cross2D (projT ε₁ ε₂ R[u]! t) (projT ε₁ ε₂ R[v']! t)
            (projT ε₁ ε₂ R[v]! t) < 0 := h3 hiv0
        rw [← hmv'] at hneg_t
        have hcr_m : cross2D (P0 u) (P0 m) (P0 v) = 0 := by
          have : cross2D (P0 u) (P0 m) (P0 v) = -cross2D (P0 u) (P0 v) (P0 m) := by
            simp only [cross2D_eq]; ring
          rw [this, hcol', neg_zero]
        rw [cross2D_projT] at hneg_t hcr_m
        have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[m]!)
          (dual2DEps ε₁ R[v]!) < 0 := by
          have hmul : (tstar - t) *
              cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[m]!) (dual2DEps ε₁ R[v]!) < 0 := by
            rw [sub_mul]; linarith [hneg_t, hcr_m]
          exact neg_of_mul_neg_right hmul (by linarith [htt])
        rw [Bool.eq_false_iff]; intro ht
        have := (h2D u m v hu_lt hm_lt hv_lt (hsep u huL m hmR).ne hlt.ne huv.ne').2.mpr
          ((lexPos2Bool_eq_true _).mp ht)
        linarith
      · rw [(time3_perm_eq ε₁ ε₂ R[u]! R[v]! R[m]!).1]; exact ht_m
    · have hiv1 : iv + 1 < H_R.length := by
        by_contra hlast; have : iv = H_R.length - 1 := by omega
        subst this
        have := (hHt.2.2.2.2.1 m hmR).2; rw [getElem!_pos H_R (H_R.length - 1) hiv] at this; omega
      set v' := H_R[iv + 1]'hiv1
      have hv'R := hHt.2.2.2.1 v' (List.getElem_mem hiv1)
      have hmv' : m = v' := by
        by_contra hne
        have he_m := hEdge_weak_R iv hiv1 m hmR
        have hv'_ge := hweak v' (Finset.mem_union_right _ hv'R)
        have hxvm := hx tstar v (Finset.mem_union_right _ hvR) m (Finset.mem_union_right _ hmR) hgt
        have hxuv := hx tstar u (Finset.mem_union_left _ huL) v (Finset.mem_union_right _ hvR) huv
        have hid : ((P0 v').1 - (P0 v).1) * cross2D (P0 u) (P0 v) (P0 m) =
            ((P0 m).1 - (P0 v).1) * cross2D (P0 u) (P0 v) (P0 v') +
            ((P0 v).1 - (P0 u).1) * cross2D (P0 v) (P0 v') (P0 m) := by
          simp only [cross2D_eq]; ring
        rw [hcol', mul_zero] at hid
        have hv'0 : cross2D (P0 u) (P0 v) (P0 v') = 0 := by
          have hp : ((P0 m).1 - (P0 v).1) * cross2D (P0 u) (P0 v) (P0 v') = 0 := by
            linarith [mul_nonneg (show 0 ≤ (P0 m).1 - (P0 v).1 by linarith [hxvm]) hv'_ge,
              mul_nonneg (show 0 ≤ (P0 v).1 - (P0 u).1 by linarith [hxuv]) he_m, hid]
          exact (mul_eq_zero.mp hp).resolve_left (by linarith [hxvm])
        exact hno_4th v' (Finset.mem_union_right _ hv'R)
          (hsep u huL v' hv'R).ne'
          (ne_of_gt (List.pairwise_iff_getElem.mp hHt.2.1 iv (iv + 1) hiv hiv1 (by omega)))
          (Ne.symm hne) hv'0
      right; right; right
      refine ⟨hiv1, hmv', ?_, ht_m⟩
      have hpos_t : 0 < cross2D (projT ε₁ ε₂ R[u]! t) (projT ε₁ ε₂ R[v]! t)
          (projT ε₁ ε₂ R[v']! t) := h4 hiv1
      rw [← hmv'] at hpos_t
      rw [cross2D_projT] at hpos_t hcol
      have hDpos : 0 < cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[m]!) := by
        have hmul : 0 < (tstar - t) *
            cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[m]!) := by
          rw [sub_mul]; linarith [hpos_t, hcol]
        exact pos_of_mul_pos_right hmul (by linarith [htt])
      exact (lexPos2Bool_eq_true _).mpr
        ((h2D u v m hu_lt hv_lt hm_lt huv.ne hgt.ne hmu).2.mp hDpos)

/-- **Weak Bridge Support and Immediate-Neighbor Uniqueness at Event Time `t*`**:
If `(H_L[iu], H_R[iv])` is `ActiveBridgeAt` at `t` (`t < t*`) and ALL active bridge candidates have
`time3 ≥ t*` (and `H_L, H_R` are exact lower hulls of `L, S_R` on `[t, t*)`), then at `t*`:
1. `(u, v)` weakly supports ALL of `L ∪ S_R` (`∀ m ∈ L ∪ S_R, 0 ≤ cross2D (P* u) (P* v) (P* m)`).
2. Any `m ∈ (L ∪ S_R) \ {u, v}` with `cross2D (P* u) (P* v) (P* m) = 0` MUST be one of the 4
   immediate neighbors `H_L[iu - 1]`, `H_L[iu + 1]`, `H_R[iv - 1]`, `H_R[iv + 1]`, AND its
   corresponding bridge candidate is active with `time3 = t*`! -/
theorem activeBridgeAt_limit_support_and_neighbors {ε₁ ε₂ : ℝ} {R : Array Point2D}
    {L S_R : Finset ℕ} {H_L H_R : List ℕ} {iu iv : ℕ} {t tstar : ℝ}
    (hchain : IsMaximalChain R.toList)
    (hL_lt : ∀ m ∈ L, m < R.size) (hR_lt : ∀ m ∈ S_R, m < R.size)
    (hsep : ∀ a ∈ L, ∀ b ∈ S_R, a < b)
    (h2D : ∀ i j l, i < R.size → j < R.size → l < R.size → i ≠ j → j ≠ l → l ≠ i →
      cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ≠ 0 ∧
      (0 < cross2D (dual2DEps ε₁ R[i]!) (dual2DEps ε₁ R[j]!) (dual2DEps ε₁ R[l]!) ↔
        lexPos2 (cross2DMax R[i]! R[j]! R[l]!)))
    (h3D : ∀ i j l m, i < R.size → j < R.size → l < R.size → m < R.size →
      i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ≠ 0 ∧
      (0 < det4Pt (lift3DEps ε₁ ε₂ R[i]!) (lift3DEps ε₁ ε₂ R[j]!)
        (lift3DEps ε₁ ε₂ R[l]!) (lift3DEps ε₁ ε₂ R[m]!) ↔
        lexPos4 (orientMax R[i]! R[j]! R[l]! R[m]!)))
    (htt : t < tstar)
    (hH : ∀ s, t ≤ s → s < tstar →
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) L H_L ∧
      IsLowerHullList (fun i ↦ projT ε₁ ε₂ R[i]! s) S_R H_R)
    (hBr : ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv t)
    (hge1 : ∀ (h : 0 < iu),
      lexPos2Bool (cross2DMax R[H_L[iu - 1]'(by have := hBr.1; omega)]! R[H_L[iu]'hBr.1]!
        R[H_R[iv]'hBr.2.1]!) = true →
      tstar ≤ time3 ε₁ ε₂ R[H_L[iu - 1]'(by have := hBr.1; omega)]! R[H_L[iu]'hBr.1]!
        R[H_R[iv]'hBr.2.1]!)
    (hge2 : ∀ (h : iu + 1 < H_L.length),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_L[iu + 1]'h]! R[H_R[iv]'hBr.2.1]!) = false →
      tstar ≤ time3 ε₁ ε₂ R[H_L[iu]'hBr.1]! R[H_L[iu + 1]'h]! R[H_R[iv]'hBr.2.1]!)
    (hge3 : ∀ (h : 0 < iv),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_R[iv - 1]'(by have := hBr.2.1; omega)]!
        R[H_R[iv]'hBr.2.1]!) = false →
      tstar ≤ time3 ε₁ ε₂ R[H_L[iu]'hBr.1]! R[H_R[iv - 1]'(by have := hBr.2.1; omega)]!
        R[H_R[iv]'hBr.2.1]!)
    (hge4 : ∀ (h : iv + 1 < H_R.length),
      lexPos2Bool (cross2DMax R[H_L[iu]'hBr.1]! R[H_R[iv]'hBr.2.1]! R[H_R[iv + 1]'h]!) = true →
      tstar ≤ time3 ε₁ ε₂ R[H_L[iu]'hBr.1]! R[H_R[iv]'hBr.2.1]! R[H_R[iv + 1]'h]!) :
    let hiu := hBr.1; let hiv := hBr.2.1
    let u := H_L[iu]'hiu; let v := H_R[iv]'hiv
    (∀ s, t ≤ s → s < tstar → ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv s) ∧
    (∀ m ∈ L ∪ S_R, 0 ≤ cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
      (projT ε₁ ε₂ R[m]! tstar)) ∧
    (∀ m ∈ L ∪ S_R, m ≠ u → m ≠ v →
      cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar) (projT ε₁ ε₂ R[m]! tstar) = 0 →
      (∃ h : 0 < iu, m = H_L[iu - 1] ∧
        lexPos2Bool (cross2DMax R[m]! R[u]! R[v]!) = true ∧
        time3 ε₁ ε₂ R[m]! R[u]! R[v]! = tstar) ∨
      (∃ h : iu + 1 < H_L.length, m = H_L[iu + 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[m]! R[v]!) = false ∧
        time3 ε₁ ε₂ R[u]! R[m]! R[v]! = tstar) ∨
      (∃ h : 0 < iv, m = H_R[iv - 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[m]! R[v]!) = false ∧
        time3 ε₁ ε₂ R[u]! R[m]! R[v]! = tstar) ∨
      (∃ h : iv + 1 < H_R.length, m = H_R[iv + 1] ∧
        lexPos2Bool (cross2DMax R[u]! R[v]! R[m]!) = true ∧
        time3 ε₁ ε₂ R[u]! R[v]! R[m]! = tstar)) := by
  have hBr_save := hBr
  obtain ⟨hiu, hiv, h1, h2, h3, h4⟩ := hBr
  set u := H_L[iu]; set v := H_R[iv]
  have hHt := hH t le_rfl htt
  have huL : u ∈ L := hHt.1.2.2.1 _ (List.getElem_mem hiu)
  have hvR : v ∈ S_R := hHt.2.2.2.1 _ (List.getElem_mem hiv)
  have hu_lt := hL_lt u huL; have hv_lt := hR_lt v hvR
  have huv : u < v := hsep u huL v hvR
  have hU_lt : ∀ m ∈ L ∪ S_R, m < R.size := fun m hm ↦
    (Finset.mem_union.mp hm).elim (hL_lt m) (hR_lt m)
  have hx : ∀ s : ℝ, ∀ i ∈ L ∪ S_R, ∀ j ∈ L ∪ S_R, i < j →
      (projT ε₁ ε₂ R[i]! s).1 < (projT ε₁ ε₂ R[j]! s).1 := fun _ i hi j hj hij ↦ by
    change R[i]!.1 < R[j]!.1
    rw [getElem!_pos R i (hU_lt i hi), getElem!_pos R j (hU_lt j hj)]
    exact (hchain i j (by simpa using hU_lt i hi) (by simpa using hU_lt j hj) hij).1
  -- Step 1: `ActiveBridgeAt` holds on `[t, tstar)`:
  have hBr_int : ∀ s, t ≤ s → s < tstar → ActiveBridgeAt ε₁ ε₂ R H_L H_R iu iv s := by
    intro s hts hst
    refine ⟨hiu, hiv, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hu'L := hHt.1.2.2.1 _ (List.getElem_mem (show iu - 1 < H_L.length by omega))
      have hlt := List.pairwise_iff_getElem.mp hHt.1.1 (iu - 1) iu (by omega) hiu (by omega)
      have hD := h2D _ u v (hL_lt _ hu'L) hu_lt hv_lt (by omega) (by omega) (by omega)
      have hcr_t := h1 h0; rw [cross2D_projT] at hcr_t ⊢
      by_cases hact : lexPos2Bool (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) = true
      · have hDpos := hD.2.mpr ((lexPos2Bool_eq_true _).mp hact)
        have hge := hge1 h0 hact
        rw [time3_eq, le_div_iff₀ hDpos] at hge
        nlinarith
      · have hDneg : cross2D (dual2DEps ε₁ R[H_L[iu - 1]]!) (dual2DEps ε₁ R[u]!)
            (dual2DEps ε₁ R[v]!) < 0 := by
          have hnp : ¬lexPos2 (cross2DMax R[H_L[iu - 1]]! R[u]! R[v]!) := fun hp ↦
            hact ((lexPos2Bool_eq_true _).mpr hp)
          exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
        nlinarith
    · intro h1lt
      have hu'L := hHt.1.2.2.1 _ (List.getElem_mem h1lt)
      have hlt := List.pairwise_iff_getElem.mp hHt.1.1 iu (iu + 1) hiu h1lt (by omega)
      have huv' := hsep _ hu'L v hvR
      have hD := h2D u _ v hu_lt (hL_lt _ hu'L) hv_lt (by omega) (by omega) (by omega)
      have hcr_t := h2 h1lt; rw [cross2D_projT] at hcr_t ⊢
      by_cases hact : lexPos2Bool (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) = false
      · have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_L[iu + 1]]!)
            (dual2DEps ε₁ R[v]!) < 0 := by
          have hnp : ¬lexPos2 (cross2DMax R[u]! R[H_L[iu + 1]]! R[v]!) := fun hp ↦ by
            have := (lexPos2Bool_eq_true _).mpr hp; rw [hact] at this; exact Bool.false_ne_true this
          exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
        have hge := hge2 h1lt hact
        rw [time3_eq, le_div_iff_of_neg hDneg] at hge
        nlinarith
      · have hDpos := hD.2.mpr ((lexPos2Bool_eq_true _).mp (Bool.eq_true_of_not_eq_false hact))
        nlinarith
    · intro h0
      have hv'R := hHt.2.2.2.1 _ (List.getElem_mem (show iv - 1 < H_R.length by omega))
      have hlt := List.pairwise_iff_getElem.mp hHt.2.1 (iv - 1) iv (by omega) hiv (by omega)
      have huv' := hsep u huL _ hv'R
      have hD := h2D u _ v hu_lt (hR_lt _ hv'R) hv_lt (by omega) (by omega) (by omega)
      have hcr_t := h3 h0; rw [cross2D_projT] at hcr_t ⊢
      by_cases hact : lexPos2Bool (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) = false
      · have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[H_R[iv - 1]]!)
            (dual2DEps ε₁ R[v]!) < 0 := by
          have hnp : ¬lexPos2 (cross2DMax R[u]! R[H_R[iv - 1]]! R[v]!) := fun hp ↦ by
            have := (lexPos2Bool_eq_true _).mpr hp; rw [hact] at this; exact Bool.false_ne_true this
          exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
        have hge := hge3 h0 hact
        rw [time3_eq, le_div_iff_of_neg hDneg] at hge
        nlinarith
      · have hDpos := hD.2.mpr ((lexPos2Bool_eq_true _).mp (Bool.eq_true_of_not_eq_false hact))
        nlinarith
    · intro h1lt
      have hv'R := hHt.2.2.2.1 _ (List.getElem_mem h1lt)
      have hlt := List.pairwise_iff_getElem.mp hHt.2.1 iv (iv + 1) hiv h1lt (by omega)
      have hD := h2D u v _ hu_lt hv_lt (hR_lt _ hv'R) (by omega) (by omega) (by omega)
      have hcr_t := h4 h1lt; rw [cross2D_projT] at hcr_t ⊢
      by_cases hact : lexPos2Bool (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) = true
      · have hDpos := hD.2.mpr ((lexPos2Bool_eq_true _).mp hact)
        have hge := hge4 h1lt hact
        rw [time3_eq, le_div_iff₀ hDpos] at hge
        nlinarith
      · have hDneg : cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!)
            (dual2DEps ε₁ R[H_R[iv + 1]]!) < 0 := by
          have hnp : ¬lexPos2 (cross2DMax R[u]! R[v]! R[H_R[iv + 1]]!) := fun hp ↦
            hact ((lexPos2Bool_eq_true _).mpr hp)
          exact lt_of_le_of_ne (not_lt.mp (mt hD.2.mp hnp)) hD.1
        nlinarith
  -- Step 2: For every `s ∈ [t, tstar)`, `(u, v)` is a bridge edge of `H(L ∪ S_R, s)`, so every
  -- `m ∈ (L ∪ S_R) \ {u, v}` satisfies `0 < cross2D (P_s u) (P_s v) (P_s m)`. Taking `s → tstar⁻`
  -- gives `0 ≤ cross2D (P* u) (P* v) (P* m)`!
  have hstrict_int : ∀ s, t ≤ s → s < tstar →
      ∀ m ∈ L ∪ S_R, m ≠ u → m ≠ v →
        0 < cross2D (projT ε₁ ε₂ R[u]! s) (projT ε₁ ε₂ R[v]! s) (projT ε₁ ε₂ R[m]! s) := by
    intro s hts hst m hm hmu hmv
    have hBs := hBr_int s hts hst
    have hHs := hH s hts hst
    have hM := isLowerHullList_bridge_merge hsep (hx s) hHs.1 hHs.2 hiu hiv
      hBs.2.2.1 hBs.2.2.2.1 hBs.2.2.2.2.1 hBs.2.2.2.2.2
    have hlen_t : (H_L.take (iu + 1)).length = iu + 1 := List.length_take_of_le (by omega)
    have hlen_d : 0 < (H_R.drop iv).length := by rw [List.length_drop]; omega
    have hiu_lt : iu + 1 < (H_L.take (iu + 1) ++ H_R.drop iv).length := by
      rw [List.length_append, hlen_t]; omega
    have hget_u : (H_L.take (iu + 1) ++ H_R.drop iv)[iu]'(by omega) = u := by
      rw [List.getElem_append_left (by omega), List.getElem_take]
    have hget_v : (H_L.take (iu + 1) ++ H_R.drop iv)[iu + 1]'hiu_lt = v := by
      simp only [List.getElem_append_right (show (H_L.take (iu + 1)).length ≤ iu + 1 by omega),
        hlen_t, Nat.sub_self, List.getElem_drop, add_zero]; rfl
    have hab := isLowerHullList_edge_above (hx s) hM hiu_lt hm (by rwa [hget_u]) (by rwa [hget_v])
    rwa [hget_u, hget_v] at hab
  have hweak : ∀ m ∈ L ∪ S_R,
      0 ≤ cross2D (projT ε₁ ε₂ R[u]! tstar) (projT ε₁ ε₂ R[v]! tstar)
        (projT ε₁ ε₂ R[m]! tstar) := by
    intro m hm
    by_cases heq : m = u ∨ m = v
    · rcases heq with rfl | rfl <;> (simp only [cross2D_eq]; ring_nf; linarith)
    · push Not at heq
      by_contra hneg; push Not at hneg
      have hpos_t := hstrict_int t le_rfl htt m hm heq.1 heq.2
      -- Affine function `f(s) = A - s * D` is `> 0` at `t` and `< 0` at `tstar`, so it has a root
      -- `s0 ∈ (t, tstar)` where `f(s0) = 0`, contradicting `hstrict_int s0`!
      set A := crossUZ ε₂ R[u]! R[v]! R[m]!
      set D := cross2D (dual2DEps ε₁ R[u]!) (dual2DEps ε₁ R[v]!) (dual2DEps ε₁ R[m]!)
      rw [cross2D_projT] at hpos_t hneg
      have hDpos : 0 < D := by nlinarith
      set s0 := A / D
      have hs0_gt : t < s0 := by rw [lt_div_iff₀ hDpos]; linarith
      have hs0_lt : s0 < tstar := by rw [div_lt_iff₀ hDpos]; linarith
      have h0 := hstrict_int s0 hs0_gt.le hs0_lt m hm heq.1 heq.2
      rw [cross2D_projT, div_mul_cancel₀ _ hDpos.ne', sub_self] at h0
      exact lt_irrefl 0 h0
  exact ⟨hBr_int, hweak,
    activeBridgeAt_limit_collinear_is_neighbor hchain hL_lt hR_lt hsep h2D h3D htt hH hBr_save
      hweak⟩

end

end Papers.arxiv_2007_08123
