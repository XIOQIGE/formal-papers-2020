module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noriki Fujisato, Yuto Nakashima, Shunsuke
   Inenaga, Hideo Bannai, Masayuki Takeda, "The Parameterized Suffix Tray", arXiv:2012.10092,
   https://arxiv.org/abs/2012.10092. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10092.SuffixTray
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit RAM Cost Model and Bottom-Up LCP Segment Tree (`arXiv:2012.10092`, Sections 4 & 5)

This module provides the deterministic operation-counted RAM monad `CostM` and the linear-space
bottom-up edge-min segment tree `LcpSegTree` over `PLCP(T)` whose bottom-up range decomposition of
any subrange `[j, k)` takes `O(log(k - j + 1))` steps (independent of `n`), powering Lemma 3 in
`Query.lean` and Theorem 2 in `Construction.lean`.

## Main definitions

* `Papers.arxiv_2012_10092.CostM`: operation-counted RAM computation carrier.
* `Papers.arxiv_2012_10092.LcpSegTree`, `buildLcpSegTreeM`, `decomposeRangeM`: linear-space
  bottom-up edge-min segment tree over `PLCP(T)` and `O(log(k - j + 1))` range decomposition.

## Main results

* `Papers.arxiv_2012_10092.buildLcpSegTreeM_spec`: `buildLcpSegTreeM` builds a valid
  `LcpSegTree` in `O(n)` steps and `≤ 4n + 2` words.
* `Papers.arxiv_2012_10092.decomposeRangeM_spec`: bottom-up dyadic decomposition of `[j, k)`
  uses `O(log(k - j + 1))` steps and `≤ 2 * (Nat.log 2 (k - j) + 1)` nodes.
-/

public section

universe u v

namespace Papers.arxiv_2012_10092

/-! ## Section 1: Explicit Operation-Counted RAM Monad `CostM` -/

section CostMonad

/-- Deterministic RAM computation returning `val : α` with explicit elementary step count
`cost : ℕ`. Every array access, arithmetic/comparison operation, loop step, and output emission
must be explicitly charged. -/
@[ext]
structure CostM (α : Type u) where
  /-- Computed result value. -/
  val : α
  /-- Exact number of elementary RAM operations charged. -/
  cost : ℕ
  deriving Repr

/-- Monadic `pure` with zero cost. -/
@[expose] def CostM.pure {α : Type u} (a : α) : CostM α := ⟨a, 0⟩

/-- Monadic `bind` summing elementary operation costs sequentially. -/
@[expose] def CostM.bind {α β : Type u} (m : CostM α) (f : α → CostM β) : CostM β :=
  let r := f m.val
  ⟨r.val, m.cost + r.cost⟩

/-- Lift a `CostM` computation into a higher universe level without changing its cost. -/
@[expose] def CostM.ulift {α : Type u} (m : CostM α) : CostM (ULift.{v} α) :=
  ⟨ULift.up m.val, m.cost⟩

instance instMonadCostM : Monad CostM where
  pure := CostM.pure
  bind := CostM.bind

@[simp] theorem CostM.val_pure {α : Type u} (a : α) : (Pure.pure a : CostM α).val = a := rfl
@[simp] theorem CostM.cost_pure {α : Type u} (a : α) : (Pure.pure a : CostM α).cost = 0 := rfl

@[simp] theorem CostM.val_bind {α β : Type u} (m : CostM α) (f : α → CostM β) :
    (m >>= f).val = (f m.val).val := rfl

@[simp] theorem CostM.cost_bind {α β : Type u} (m : CostM α) (f : α → CostM β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl

@[simp] theorem CostM.val_ulift {α : Type u} (m : CostM α) :
    (m.ulift : CostM (ULift.{v} α)).val = ULift.up m.val := rfl

@[simp] theorem CostM.cost_ulift {α : Type u} (m : CostM α) :
    (m.ulift : CostM (ULift.{v} α)).cost = m.cost := rfl

/-- Charge `k` elementary RAM operations. -/
@[expose] def tick (k : ℕ := 1) : CostM PUnit.{u + 1} := ⟨PUnit.unit, k⟩

@[simp] theorem val_tick (k : ℕ) : (tick.{u} k).val = PUnit.unit := rfl
@[simp] theorem cost_tick (k : ℕ) : (tick.{u} k).cost = k := rfl

/-- Unit-cost RAM array read `a[i]!`. -/
@[expose] def arrRead {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) : CostM α :=
  ⟨a[i]!, 1⟩

/-- Unit-cost RAM array write `a.setIfInBounds i x`. -/
@[expose] def arrWrite {α : Type*} (a : Array α) (i : ℕ) (x : α) : CostM (Array α) :=
  ⟨a.setIfInBounds i x, 1⟩

/-- Unit-cost RAM dynamic-array push `a.push x`. -/
@[expose] def arrPush {α : Type*} (a : Array α) (x : α) : CostM (Array α) :=
  ⟨a.push x, 1⟩

/-- Linear-cost RAM array allocation `Array.replicate n x` (`n + 1` steps). -/
@[expose] def arrReplicate {α : Type*} (n : ℕ) (x : α) : CostM (Array α) :=
  ⟨Array.replicate n x, n + 1⟩

@[simp] theorem val_arrRead {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) :
    (arrRead a i).val = a[i]! := rfl
@[simp] theorem cost_arrRead {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) :
    (arrRead a i).cost = 1 := rfl

@[simp] theorem val_arrWrite {α : Type*} (a : Array α) (i : ℕ) (x : α) :
    (arrWrite a i x).val = a.setIfInBounds i x := rfl
@[simp] theorem cost_arrWrite {α : Type*} (a : Array α) (i : ℕ) (x : α) :
    (arrWrite a i x).cost = 1 := rfl

@[simp] theorem val_arrPush {α : Type*} (a : Array α) (x : α) :
    (arrPush a x).val = a.push x := rfl
@[simp] theorem cost_arrPush {α : Type*} (a : Array α) (x : α) :
    (arrPush a x).cost = 1 := rfl

@[simp] theorem val_arrReplicate {α : Type*} (n : ℕ) (x : α) :
    (arrReplicate n x).val = Array.replicate n x := rfl
@[simp] theorem cost_arrReplicate {α : Type*} (n : ℕ) (x : α) :
    (arrReplicate n x).cost = n + 1 := rfl

/-- Bounded RAM `for` loop running `step i st` for `i = start, start + 1, ..., start + count - 1`,
charging `1` tick per iteration for loop control in addition to `step`'s own cost. -/
def forLoopM {σ : Type u} (start : ℕ) : ℕ → σ → (ℕ → σ → CostM σ) → CostM σ
  | 0, st, _ => tick 1 >>= fun _ => pure st
  | k + 1, st, step => do
    tick 1
    let st' ← step start st
    forLoopM (start + 1) k st' step

theorem forLoopM_invariant_bounded {σ : Type u} (bound : ℕ) (P : ℕ → σ → Prop) (C : ℕ)
    (step : ℕ → σ → CostM σ)
    (hstep : ∀ i st, i < bound → P i st → P (i + 1) (step i st).val ∧ (step i st).cost ≤ C) :
    ∀ (k start : ℕ) (st : σ), start + k ≤ bound → P start st →
      P (start + k) (forLoopM start k st step).val ∧
      (forLoopM start k st step).cost ≤ k * (C + 1) + 1 := by
  intro k
  induction k with
  | zero =>
    intro start st _ hst
    simpa [forLoopM] using hst
  | succ k ih =>
    intro start st hbd hst
    obtain ⟨hP1, hc1⟩ := hstep start st (by omega) hst
    obtain ⟨hPk, hck⟩ := ih (start + 1) (step start st).val (by omega) hP1
    refine ⟨by simpa [forLoopM, Nat.add_assoc, Nat.add_comm 1 k] using hPk, ?_⟩
    simp only [forLoopM, CostM.cost_bind, cost_tick]
    have : (k + 1) * (C + 1) + 1 = 1 + C + (k * (C + 1) + 1) := by ring
    omega

theorem forLoopM_invariant {σ : Type u} (P : ℕ → σ → Prop) (C : ℕ)
    (step : ℕ → σ → CostM σ)
    (hstep : ∀ i st, P i st → P (i + 1) (step i st).val ∧ (step i st).cost ≤ C) :
    ∀ (k start : ℕ) (st : σ), P start st →
      P (start + k) (forLoopM start k st step).val ∧
      (forLoopM start k st step).cost ≤ k * (C + 1) + 1 := by
  intro k start st hst
  exact forLoopM_invariant_bounded (start + k) P C step (fun i s _ hp => hstep i s hp)
    k start st (le_refl _) hst

end CostMonad

/-! ## Section 2: Bottom-Up Edge-Min Segment Tree (`LcpSegTree`) over `PLCP(T)` -/

section LcpSegmentTree

/-- Power-of-two base `2 ^ (Nat.log 2 n + 1)` strictly greater than `n` and at most `2 * n`
when `1 ≤ n`. -/
@[expose] def pow2Ceil (n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 n + 1)

theorem lt_pow2Ceil (n : ℕ) : n < pow2Ceil n := by
  rw [pow2Ceil]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem pow2Ceil_pos (n : ℕ) : 0 < pow2Ceil n :=
  lt_of_le_of_lt (Nat.zero_le n) (lt_pow2Ceil n)

theorem pow2Ceil_le_two_mul {n : ℕ} (hn : 1 ≤ n) : pow2Ceil n ≤ 2 * n := by
  rw [pow2Ceil, pow_succ', Nat.mul_comm]
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Bottom-up edge-min segment tree over `PLCP(T)`.
Leaf `base + i` (`0 ≤ i < len - 1`) stores `PLCP[i + 1]`; internal node `idx` (`1 ≤ idx < base`)
stores `min nodes[2 * idx] nodes[2 * idx + 1]`. -/
structure LcpSegTree where
  /-- Length `n = |T|` of the underlying `PLCP` array. -/
  len : ℕ
  /-- Power-of-two leaf offset `base = pow2Ceil len`. -/
  base : ℕ
  /-- Flat `2 * base`-word array storing tree nodes at indices `1 .. 2 * base - 1`. -/
  nodes : Array ℕ
  deriving Repr

/-- Explicit word-space accounting of `LcpSegTree`: `nodes.size + 2 ≤ 4 * n + 2` words. -/
def LcpSegTree.spaceWords (st : LcpSegTree) : ℕ :=
  st.nodes.size + 2

/-- Validity of an `LcpSegTree` with respect to a `PLCP` list. -/
structure LcpSegTree.ValidFor (st : LcpSegTree) (plcpList : List ℕ) : Prop where
  /-- Stored length equals `plcpList.length`. -/
  len_eq : st.len = plcpList.length
  /-- Leaf offset equals `pow2Ceil st.len`. -/
  base_eq : st.base = pow2Ceil st.len
  /-- Backing array has size `2 * st.base`. -/
  size_eq : st.nodes.size = 2 * st.base
  /-- Leaf `base + i` holds `plcpList[i + 1]!` for every edge `i + 1 < len`. -/
  leaf_eq : ∀ i, i + 1 < st.len → st.nodes[st.base + i]! = plcpList[i + 1]!
  /-- Every internal node holds the minimum of its two children. -/
  internal_eq : ∀ idx, 1 ≤ idx → idx < st.base →
    st.nodes[idx]! = min st.nodes[2 * idx]! st.nodes[2 * idx + 1]!

theorem LcpSegTree.spaceWords_le {st : LcpSegTree} {plcpList : List ℕ}
    (hv : st.ValidFor plcpList) (hne : 1 ≤ plcpList.length) :
    st.spaceWords ≤ 4 * plcpList.length + 2 := by
  rw [LcpSegTree.spaceWords, hv.size_eq, hv.base_eq, hv.len_eq]
  have := pow2Ceil_le_two_mul hne
  omega

/-- Dyadic node predicate: node `idx` at height `h` covers edge interval `[L, R)` of width
`2 ^ h` inside `[0, base)`. -/
@[expose] def IsDyadicNode (base idx L R h : ℕ) : Prop :=
  1 ≤ idx ∧ idx < 2 * base ∧ R - L = 2 ^ h ∧ L < R ∧ R ≤ base ∧
  idx * 2 ^ h = base + L ∧ (idx + 1) * 2 ^ h = base + R

theorem IsDyadicNode.leaf {base L : ℕ} (hL : L < base) :
    IsDyadicNode base (base + L) L (L + 1) 0 := by
  refine ⟨by omega, by omega, by simp, by omega, by omega, by simp, by simp; omega⟩

theorem IsDyadicNode.left_child {base idx L R h : ℕ}
    (hd : IsDyadicNode base idx L R (h + 1)) :
    IsDyadicNode base (2 * idx) L (L + 2 ^ h) h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hidx_lt : idx < base := by
    by_contra hge
    have : 2 * base ≤ idx * 2 := by omega
    have hmul : 2 * base * 2 ^ h ≤ idx * (2 * 2 ^ h) := by
      calc 2 * base * 2 ^ h = (2 * base) * 2 ^ h := rfl
        _ ≤ (idx * 2) * 2 ^ h := Nat.mul_le_mul_right _ this
        _ = idx * (2 * 2 ^ h) := by ring
    rw [← hpow, h6] at hmul
    have : base + L < 2 * base := by omega
    have h2le : 2 * base ≤ 2 * base * 2 ^ h := Nat.le_mul_of_pos_right _ hpos
    omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · calc 2 * idx * 2 ^ h = idx * (2 * 2 ^ h) := by ring
      _ = idx * 2 ^ (h + 1) := by rw [← hpow]
      _ = base + L := h6
  · calc (2 * idx + 1) * 2 ^ h = 2 * idx * 2 ^ h + 2 ^ h := by ring
      _ = idx * (2 * 2 ^ h) + 2 ^ h := by ring
      _ = idx * 2 ^ (h + 1) + 2 ^ h := by rw [← hpow]
      _ = base + L + 2 ^ h := by rw [h6]
      _ = base + (L + 2 ^ h) := by omega

theorem IsDyadicNode.right_child {base idx L R h : ℕ}
    (hd : IsDyadicNode base idx L R (h + 1)) :
    IsDyadicNode base (2 * idx + 1) (L + 2 ^ h) R h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  have hidx_lt : idx < base := by
    by_contra hge
    have hmul : 2 * base * 2 ^ h ≤ idx * (2 * 2 ^ h) := by
      have : 2 * base ≤ idx * 2 := by omega
      calc 2 * base * 2 ^ h ≤ (idx * 2) * 2 ^ h := Nat.mul_le_mul_right _ this
        _ = idx * (2 * 2 ^ h) := by ring
    rw [← hpow, h6] at hmul
    have h2le : 2 * base ≤ 2 * base * 2 ^ h := Nat.le_mul_of_pos_right _ hpos
    omega
  refine ⟨by omega, by omega, by omega, by omega, h5, ?_, ?_⟩
  · calc (2 * idx + 1) * 2 ^ h = idx * (2 * 2 ^ h) + 2 ^ h := by ring
      _ = idx * 2 ^ (h + 1) + 2 ^ h := by rw [← hpow]
      _ = base + L + 2 ^ h := by rw [h6]
      _ = base + (L + 2 ^ h) := by omega
  · calc (2 * idx + 1 + 1) * 2 ^ h = (idx + 1) * (2 * 2 ^ h) := by ring
      _ = (idx + 1) * 2 ^ (h + 1) := by rw [← hpow]
      _ = base + R := h7

theorem IsDyadicNode.idx_lt_base {base idx L R h : ℕ}
    (hd : IsDyadicNode base idx L R (h + 1)) : idx < base := by
  have := hd.left_child.2.1
  omega

/-- Helper: `rangeMin` splits across adjacent inclusive spans `[s, s + m]` and
`[s + m + 1, s + m + k + 1]`. -/
private theorem rangeMin_add (f : ℕ → ℕ) (s m k : ℕ) :
    rangeMin f s (m + k + 1) = min (rangeMin f s m) (rangeMin f (s + m + 1) k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, rangeMin_succ, rangeMin_zero]
  | succ k ih =>
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, rangeMin_succ, ih, rangeMin_succ,
      min_assoc, show s + (m + k + 1) + 1 = s + m + 1 + k + 1 by omega]

/-- Every dyadic node `(idx, L, R, h)` with `R < st.len` stores the exact range minimum
`rangeMin (fun r => plcpList[r]!) (L + 1) (R - L - 1)`. -/
theorem LcpSegTree.ValidFor.node_val_eq_rangeMin {st : LcpSegTree} {plcpList : List ℕ}
    (hv : st.ValidFor plcpList) :
    ∀ {h idx L R : ℕ}, IsDyadicNode st.base idx L R h → R < st.len →
      st.nodes[idx]! = rangeMin (fun r => plcpList[r]!) (L + 1) (R - L - 1) := by
  intro h
  induction h with
  | zero =>
    intro idx L R hd hR
    obtain ⟨_, _, hwidth, _, _, hmul, _⟩ := hd
    simp only [pow_zero, Nat.mul_one] at hwidth hmul
    rw [hmul, show R - L - 1 = 0 by omega, rangeMin_zero, hv.leaf_eq L (by omega)]
  | succ h ih =>
    intro idx L R hd hR
    have hlt := hd.idx_lt_base
    have hl := hd.left_child
    have hr := hd.right_child
    have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
    have hR_eq : R = L + 2 ^ h + 2 ^ h := by
      have := hd.2.2.1; rw [pow_succ'] at this; omega
    rw [hv.internal_eq idx hd.1 hlt, ih hl (by omega), ih hr hR]
    rw [show L + 2 ^ h - L - 1 = 2 ^ h - 1 by omega,
      show R - (L + 2 ^ h) - 1 = 2 ^ h - 1 by omega,
      show R - L - 1 = (2 ^ h - 1) + (2 ^ h - 1) + 1 by omega,
      rangeMin_add (fun r => plcpList[r]!) (L + 1) (2 ^ h - 1) (2 ^ h - 1),
      show L + 1 + (2 ^ h - 1) + 1 = L + 2 ^ h + 1 by omega]

/-- Build `LcpSegTree` from `plcpArr` in `O(n)` deterministic RAM steps. -/
def buildLcpSegTreeM (plcpArr : Array ℕ) : CostM LcpSegTree := do
  let n := plcpArr.size
  let base := pow2Ceil n
  tick 2
  let nodes0 ← arrReplicate (2 * base) 0
  let edgeCount := n - 1
  let nodes1 ← forLoopM 0 edgeCount nodes0 fun i acc => do
    let v ← arrRead plcpArr (i + 1)
    arrWrite acc (base + i) v
  let nodes2 ← forLoopM 0 (base - 1) nodes1 fun k acc => do
    let idx := base - 1 - k
    let lv ← arrRead acc (2 * idx)
    let rv ← arrRead acc (2 * idx + 1)
    arrWrite acc idx (min lv rv)
  pure ⟨n, base, nodes2⟩

theorem buildLcpSegTreeM_spec (plcpArr : Array ℕ) :
    let res := buildLcpSegTreeM plcpArr
    res.val.ValidFor plcpArr.toList ∧
    res.cost ≤ 10 * pow2Ceil plcpArr.size + 4 * plcpArr.size + 6 := by
  set n := plcpArr.size
  set base := pow2Ceil n
  have hbase_pos : 0 < base := pow2Ceil_pos n
  have hn_lt : n < base := lt_pow2Ceil n
  -- Loop 1 invariant: leaves `base .. base + i - 1` hold `plcpArr[j + 1]!`.
  let P1 : ℕ → Array ℕ → Prop := fun i acc =>
    acc.size = 2 * base ∧
    ∀ j, j < i → j + 1 < n → acc[base + j]! = plcpArr[j + 1]!
  have hL1 := forLoopM_invariant_bounded (n - 1) P1 2
    (fun i acc => do let v ← arrRead plcpArr (i + 1); arrWrite acc (base + i) v)
    (fun i acc hi_lt ⟨hsz, hprev⟩ => by
      refine ⟨⟨by simp [hsz], fun j hj1 hj2 => ?_⟩, by simp⟩
      simp only [CostM.val_bind, val_arrRead, val_arrWrite]
      have hbi_lt : base + i < acc.size := by omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | rfl
      · rw [getElem!_pos _ _ (by simp [hsz]; omega),
          Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) (by omega)]
        simpa [getElem!_pos acc (base + j) (by omega)] using hprev j hlt hj2
      · rw [getElem!_pos _ _ (by simp [hsz]; omega),
          Array.getElem_setIfInBounds_self (by simp [hsz]; omega)])
    (n - 1) 0 (Array.replicate (2 * base) 0) (by omega)
    ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  -- Loop 2 invariant: internal nodes `base - k .. base - 1` satisfy min-property, leaves intact.
  let P2 : ℕ → Array ℕ → Prop := fun k acc =>
    acc.size = 2 * base ∧
    (∀ i, i + 1 < n → acc[base + i]! = plcpArr[i + 1]!) ∧
    (∀ idx, base - k ≤ idx → idx < base →
      acc[idx]! = min acc[2 * idx]! acc[2 * idx + 1]!)
  have hL2_init : P2 0 (forLoopM 0 (n - 1) (Array.replicate (2 * base) 0)
      (fun i acc => do let v ← arrRead plcpArr (i + 1); arrWrite acc (base + i) v)).val := by
    refine ⟨hL1.1.1, fun i hi => hL1.1.2 i (by omega) hi, fun idx h1 h2 => by omega⟩
  have hL2 := forLoopM_invariant_bounded (base - 1) P2 3
    (fun k acc => do
      let idx := base - 1 - k
      let lv ← arrRead acc (2 * idx)
      let rv ← arrRead acc (2 * idx + 1)
      arrWrite acc idx (min lv rv))
    (fun k acc hk_lt ⟨hsz, hleaf, hint⟩ => by
      refine ⟨⟨by simp [hsz], fun i hi => ?_, fun idx h1 h2 => ?_⟩, by simp⟩
      · simp only [CostM.val_bind, val_arrRead, val_arrWrite]
        rw [getElem!_pos _ _ (by simp [hsz]; omega),
          Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) (by omega)]
        simpa [getElem!_pos acc (base + i) (by omega)] using hleaf i hi
      · simp only [CostM.val_bind, val_arrRead, val_arrWrite]
        rcases Nat.eq_or_lt_of_le (show base - 1 - k ≤ idx by omega) with rfl | hgt
        · have h2a : base - 1 - k ≠ 2 * (base - 1 - k) := by omega
          have h2b : base - 1 - k ≠ 2 * (base - 1 - k) + 1 := by omega
          have h2a_lt : 2 * (base - 1 - k) < acc.size := by omega
          have h2b_lt : 2 * (base - 1 - k) + 1 < acc.size := by omega
          set v := min acc[2 * (base - 1 - k)]! acc[2 * (base - 1 - k) + 1]!
          set acc' := acc.setIfInBounds (base - 1 - k) v
          rw [getElem!_pos acc' (base - 1 - k) (by simp [acc', hsz]; omega),
            Array.getElem_setIfInBounds_self (by simp [hsz]; omega),
            getElem!_pos acc' (2 * (base - 1 - k)) (by simp [acc', hsz]; omega),
            Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) h2a,
            getElem!_pos acc' (2 * (base - 1 - k) + 1) (by simp [acc', hsz]; omega),
            Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) h2b]
          simp [v, getElem!_pos acc (2 * (base - 1 - k)) h2a_lt,
            getElem!_pos acc (2 * (base - 1 - k) + 1) h2b_lt]
        · have hidx_lt : idx < acc.size := by omega
          have h2a_lt : 2 * idx < acc.size := by omega
          have h2b_lt : 2 * idx + 1 < acc.size := by omega
          rw [getElem!_pos _ _ (by simp [hsz]; omega),
            Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) (by omega),
            getElem!_pos _ _ (by simp [hsz]; omega),
            Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) (by omega),
            getElem!_pos _ _ (by simp [hsz]; omega),
            Array.getElem_setIfInBounds_ne (by simp [hsz]; omega) (by omega)]
          simpa [getElem!_pos acc idx hidx_lt, getElem!_pos acc (2 * idx) h2a_lt,
            getElem!_pos acc (2 * idx + 1) h2b_lt] using hint idx (by omega) h2)
    (base - 1) 0 _ (by omega) hL2_init
  refine ⟨?_, ?_⟩
  · refine {
      len_eq := by simp [buildLcpSegTreeM]
      base_eq := by simp [buildLcpSegTreeM]
      size_eq := by simpa [buildLcpSegTreeM] using hL2.1.1
      leaf_eq := fun i hi => by
        simp only [buildLcpSegTreeM, CostM.val_bind, CostM.val_pure, val_arrReplicate] at hi ⊢
        have h := hL2.1.2.1 i hi
        have hlt_p : i + 1 < plcpArr.size := hi
        rw [getElem!_pos plcpArr (i + 1) hlt_p] at h
        rw [getElem!_pos plcpArr.toList (i + 1) (by simpa using hlt_p)]
        exact h
      internal_eq := fun idx h1 h2 => by
        simp only [buildLcpSegTreeM, CostM.val_bind, CostM.val_pure, val_arrReplicate] at h2 ⊢
        exact hL2.1.2.2 idx (by omega) h2
    }
  · simp only [buildLcpSegTreeM, CostM.cost_bind, cost_tick, cost_arrReplicate, val_arrReplicate,
      CostM.cost_pure, Nat.add_zero]
    have hc1 := hL1.2
    have hc2 := hL2.2
    dsimp only [n, base] at hc1 hc2 ⊢
    omega

/-- Bottom-up dyadic range decomposition loop helper for `[j, k)` inside `[0, base)`.
Maintains `leftAcc` (in reverse order) and `rightAcc` (in forward order). -/
def decomposeRangeAux (base : ℕ) (a b h L R : ℕ)
    (leftAcc rightAcc : List (ℕ × ℕ × ℕ × ℕ)) :
    CostM (List (ℕ × ℕ × ℕ × ℕ)) :=
  if hlt : a < b then
    let w := 2 ^ h
    let a1 := if a % 2 = 1 then a + 1 else a
    let L1 := if a % 2 = 1 then L + w else L
    let left1 := if a % 2 = 1 then (a, L, L + w, h) :: leftAcc else leftAcc
    let b1 := if b % 2 = 1 then b - 1 else b
    let R1 := if b % 2 = 1 then R - w else R
    let right1 := if b % 2 = 1 then (b - 1, R - w, R, h) :: rightAcc else rightAcc
    have hdec : b1 / 2 - a1 / 2 < b - a := by dsimp only [a1, b1]; split_ifs <;> omega
    tick 4 >>= fun _ =>
      decomposeRangeAux base (a1 / 2) (b1 / 2) (h + 1) L1 R1 left1 right1
  else
    tick 1 >>= fun _ => pure (leftAcc.reverse ++ rightAcc)
termination_by b - a

/-- Bottom-up dyadic range decomposition of `[j, k)` in `LcpSegTree` of leaf offset `base`.
Returns a left-to-right contiguous list of `(idx, L, R, h)` tuples covering `[j, k)` in
`O(log(k - j + 1))` steps (independent of `n`). -/
def decomposeRangeM (base j k : ℕ) : CostM (List (ℕ × ℕ × ℕ × ℕ)) :=
  decomposeRangeAux base (base + j) (base + k) 0 j k [] []

/-- Helper: contiguous chain covering `[lo, hi)` by dyadic nodes of height `≤ H`. -/
@[expose] def CoversDyadicRange (base lo hi : ℕ) (ns : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (∀ t ∈ ns, IsDyadicNode base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ lo ≤ t.2.1 ∧ t.2.2.1 ≤ hi) ∧
  (lo < hi →
    ns ≠ [] ∧
    ns.head?.map (fun t => t.2.1) = some lo ∧
    ns.getLast?.map (fun t => t.2.2.1) = some hi ∧
    ns.IsChain (fun x y => x.2.2.1 = y.2.1))

private theorem isChain_append {γ : Type*} {R : γ → γ → Prop} {l₁ l₂ : List γ}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R)
    (hlink : ∀ x y, l₁.getLast? = some x → l₂.head? = some y → R x y) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact List.IsChain.singleton a
      | cons b bs =>
        exact List.isChain_cons_cons.mpr ⟨hlink a b rfl rfl, h2⟩
    | cons b bs =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h1
      exact List.isChain_cons_cons.mpr
        ⟨hab, ih hrest fun x y hx hy =>
          hlink x y (by simpa [List.getLast?_cons_cons] using hx) hy⟩

private theorem decomposeRangeAux_spec (base j k : ℕ) (hk : k ≤ base) :
    ∀ (m a b h L R : ℕ) (leftAcc rightAcc : List (ℕ × ℕ × ℕ × ℕ)),
      b - a = m →
      a ≤ b →
      1 ≤ a →
      a * 2 ^ h = base + L →
      b * 2 ^ h = base + R →
      j ≤ L →
      L ≤ R →
      R ≤ k →
      (∀ t ∈ leftAcc, IsDyadicNode base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ j ≤ t.2.1 ∧ t.2.2.1 ≤ L) →
      (∀ t ∈ rightAcc, IsDyadicNode base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ R ≤ t.2.1 ∧ t.2.2.1 ≤ k) →
      (j < L → leftAcc.reverse ≠ [] ∧
        leftAcc.reverse.head?.map (fun t => t.2.1) = some j ∧
        leftAcc.reverse.getLast?.map (fun t => t.2.2.1) = some L ∧
        leftAcc.reverse.IsChain (fun x y => x.2.2.1 = y.2.1)) →
      (R < k → rightAcc ≠ [] ∧
        rightAcc.head?.map (fun t => t.2.1) = some R ∧
        rightAcc.getLast?.map (fun t => t.2.2.1) = some k ∧
        rightAcc.IsChain (fun x y => x.2.2.1 = y.2.1)) →
      let res := decomposeRangeAux base a b h L R leftAcc rightAcc
      CoversDyadicRange base j k res.val ∧
      res.val.length ≤
        leftAcc.length + rightAcc.length + 2 * (if m = 0 then 0 else Nat.log 2 m + 1) ∧
      res.cost ≤ 4 * (if m = 0 then 0 else Nat.log 2 m + 1) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b h L R leftAcc rightAcc hm hab ha1 haEq hbEq hjL hLR hRk hLmem hRmem hLcov hRcov
    rw [decomposeRangeAux]
    by_cases hlt : a < b
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hm_pos : 0 < m := by omega
      set w := 2 ^ h
      have hw_pos : 0 < w := Nat.two_pow_pos h
      have hRL_eq : R - L = (b - a) * w := by
        have : (b - a) * w = b * w - a * w := Nat.sub_mul b a w
        rw [this, haEq, hbEq]; omega
      have hL_add_w : L + w ≤ R := by
        have : 1 * w ≤ (b - a) * w := Nat.mul_le_mul_right w (by omega)
        omega
      -- Analyze left update.
      set a1 := if a % 2 = 1 then a + 1 else a
      set L1 := if a % 2 = 1 then L + w else L
      set left1 := if a % 2 = 1 then (a, L, L + w, h) :: leftAcc else leftAcc
      -- Analyze right update.
      set b1 := if b % 2 = 1 then b - 1 else b
      set R1 := if b % 2 = 1 then R - w else R
      set right1 := if b % 2 = 1 then (b - 1, R - w, R, h) :: rightAcc else rightAcc
      have ha1_even : a1 % 2 = 0 := by dsimp only [a1]; split_ifs <;> omega
      have hb1_even : b1 % 2 = 0 := by dsimp only [b1]; split_ifs <;> omega
      have ha1_le_b1 : a1 ≤ b1 := by dsimp only [a1, b1]; split_ifs <;> omega
      have ha1_eq : a1 * w = base + L1 := by
        dsimp only [a1, L1]
        split_ifs
        · calc (a + 1) * w = a * w + w := by ring
            _ = base + L + w := by rw [haEq]
            _ = base + (L + w) := by omega
        · exact haEq
      have hb1_eq : b1 * w = base + R1 := by
        dsimp only [b1, R1]
        split_ifs
        · have : (b - 1) * w + w = b * w := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        · exact hbEq
      have hL1_le_R1 : L1 ≤ R1 := by
        have : a1 * w ≤ b1 * w := Nat.mul_le_mul_right w ha1_le_b1
        omega
      have ha2_eq : (a1 / 2) * 2 ^ (h + 1) = base + L1 := by
        rw [pow_succ', ← Nat.mul_assoc, show a1 / 2 * 2 = a1 by omega]
        exact ha1_eq
      have hb2_eq : (b1 / 2) * 2 ^ (h + 1) = base + R1 := by
        rw [pow_succ', ← Nat.mul_assoc, show b1 / 2 * 2 = b1 by omega]
        exact hb1_eq
      have ha2_pos : 1 ≤ a1 / 2 := by dsimp only [a1]; split_ifs <;> omega
      have hL1_mem : ∀ t ∈ left1,
          IsDyadicNode base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ j ≤ t.2.1 ∧ t.2.2.1 ≤ L1 := by
        intro t ht
        dsimp only [left1, L1] at ht ⊢
        split_ifs at ht ⊢ with ha_odd
        · rcases List.mem_cons.mp ht with rfl | htm
          · dsimp only
            have hmul_le : (a + 1) * w ≤ b * w := Nat.mul_le_mul_right w (by omega)
            have hadd_w : (a + 1) * w = base + (L + w) := by
              calc (a + 1) * w = a * w + w := by ring
                _ = base + (L + w) := by rw [haEq]; omega
            refine ⟨⟨ha1, ?_, by omega, by omega, by omega, haEq, hadd_w⟩, hjL, le_refl _⟩
            have : a ≤ a * w := Nat.le_mul_of_pos_right a hw_pos
            omega
          · obtain ⟨hd, h1, h2⟩ := hLmem t htm
            exact ⟨hd, h1, by omega⟩
        · exact hLmem t ht
      have hR1_mem : ∀ t ∈ right1,
          IsDyadicNode base t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ R1 ≤ t.2.1 ∧ t.2.2.1 ≤ k := by
        intro t ht
        dsimp only [right1, R1] at ht ⊢
        split_ifs at ht ⊢ with hb_odd
        · rcases List.mem_cons.mp ht with rfl | htm
          · dsimp only
            have hb_sub_w : (b - 1) * w + w = b * w := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
            have ha_le_b1 : a * w ≤ (b - 1) * w := Nat.mul_le_mul_right w (by omega)
            refine ⟨⟨by omega, ?_, by omega, by omega, by omega, ?_, ?_⟩, le_refl _, hRk⟩
            · have : b - 1 ≤ (b - 1) * w := Nat.le_mul_of_pos_right (b - 1) hw_pos
              omega
            · change (b - 1) * w = base + (R - w); omega
            · rw [Nat.sub_add_cancel (by omega)]; exact hbEq
          · obtain ⟨hd, h1, h2⟩ := hRmem t htm
            exact ⟨hd, by omega, h2⟩
        · exact hRmem t ht
      have hL1_cov : j < L1 → left1.reverse ≠ [] ∧
          left1.reverse.head?.map (fun t => t.2.1) = some j ∧
          left1.reverse.getLast?.map (fun t => t.2.2.1) = some L1 ∧
          left1.reverse.IsChain (fun x y => x.2.2.1 = y.2.1) := by
        intro hjL1
        dsimp only [left1, L1] at hjL1 ⊢
        split_ifs at hjL1 ⊢ with ha_odd
        · rw [List.reverse_cons]
          by_cases hjL_lt : j < L
          · obtain ⟨hne, hhead, hlast, hch⟩ := hLcov hjL_lt
            refine ⟨by simp, ?_, by simp, ?_⟩
            · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
            · refine isChain_append hch (List.IsChain.singleton _) fun x y hx hy => ?_
              rw [hx] at hlast
              simp only [Option.map_some, Option.some.injEq] at hlast
              simp only [List.head?_cons, Option.some.injEq] at hy
              subst hy; exact hlast
          · have hjEq : j = L := by omega
            have hnil : leftAcc = [] := by
              cases hll : leftAcc with
              | nil => rfl
              | cons u us =>
                obtain ⟨hd, h1, h2⟩ := hLmem u (by rw [hll]; exact List.mem_cons_self)
                have := hd.2.2.2.1; omega
            subst hnil; subst hjEq
            exact ⟨by simp, by simp, by simp, List.IsChain.singleton _⟩
        · exact hLcov hjL1
      have hR1_cov : R1 < k → right1 ≠ [] ∧
          right1.head?.map (fun t => t.2.1) = some R1 ∧
          right1.getLast?.map (fun t => t.2.2.1) = some k ∧
          right1.IsChain (fun x y => x.2.2.1 = y.2.1) := by
        intro hR1k
        dsimp only [right1, R1] at hR1k ⊢
        split_ifs at hR1k ⊢ with hb_odd
        · by_cases hRk_lt : R < k
          · obtain ⟨hne, hhead, hlast, hch⟩ := hRcov hRk_lt
            refine ⟨by simp, by simp, ?_, ?_⟩
            · cases hrr : rightAcc with
              | nil => exact absurd hrr hne
              | cons y ys =>
                rw [hrr] at hlast
                simpa [List.getLast?_cons_cons] using hlast
            · cases hrr : rightAcc with
              | nil => exact absurd hrr hne
              | cons y ys =>
                rw [hrr] at hhead hch
                simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
                exact List.isChain_cons_cons.mpr ⟨hhead.symm, hch⟩
          · have hReq : R = k := by omega
            have hnil : rightAcc = [] := by
              cases hrr : rightAcc with
              | nil => rfl
              | cons u us =>
                obtain ⟨hd, h1, h2⟩ := hRmem u (by rw [hrr]; exact List.mem_cons_self)
                have := hd.2.2.2.1; omega
            subst hnil; subst hReq
            exact ⟨by simp, by simp, by simp, List.IsChain.singleton _⟩
        · exact hRcov hR1k
      set m' := b1 / 2 - a1 / 2
      have hm'_le : m' ≤ m / 2 := by dsimp only [m', a1, b1]; split_ifs <;> omega
      have hm'_lt : m' < m := by omega
      have hrec := ih m' hm'_lt (a1 / 2) (b1 / 2) (h + 1) L1 R1 left1 right1 rfl
        (by omega) ha2_pos ha2_eq hb2_eq (by dsimp only [L1]; split_ifs <;> omega)
        hL1_le_R1 (by dsimp only [R1]; split_ifs <;> omega) hL1_mem hR1_mem hL1_cov hR1_cov
      have hlog_step : (if m' = 0 then 0 else Nat.log 2 m' + 1) + 1 ≤
          (if m = 0 then 0 else Nat.log 2 m + 1) := by
        have hm_ne : m ≠ 0 := by omega
        by_cases hm'0 : m' = 0
        · simp [hm'0, hm_ne]
        · simp only [hm'0, hm_ne, ↓reduceIte]
          have hpow_le : 2 ^ (Nat.log 2 m' + 1) ≤ m := by
            rw [pow_succ']
            have hle := Nat.pow_log_le_self 2 hm'0
            omega
          have hlog_le : Nat.log 2 m' + 1 ≤ Nat.log 2 m :=
            Nat.le_log_of_pow_le (by decide : 1 < 2) hpow_le
          omega
      have hlen1 : left1.length + right1.length ≤ leftAcc.length + rightAcc.length + 2 := by
        dsimp only [left1, right1]; split_ifs <;> simp <;> omega
      refine ⟨hrec.1, ?_, ?_⟩
      · simp only [CostM.val_bind]
        have h1 := hrec.2.1
        dsimp only [w, a1, L1, left1, b1, R1, right1] at h1 hlen1 ⊢
        omega
      · simp only [CostM.cost_bind, cost_tick]
        have h2 := hrec.2.2
        dsimp only [w, a1, L1, left1, b1, R1, right1] at h2 ⊢
        omega
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hba : a = b := by omega
      have hLR_eq : L = R := by
        have : a * 2 ^ h = b * 2 ^ h := congrArg (· * 2 ^ h) hba
        rw [haEq, hbEq] at this; omega
      subst hLR_eq
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with hl | hr
        · obtain ⟨hd, h1, h2⟩ := hLmem t (List.mem_reverse.mp hl)
          exact ⟨hd, h1, le_trans h2 hRk⟩
        · obtain ⟨hd, h1, h2⟩ := hRmem t hr
          exact ⟨hd, le_trans hjL h1, h2⟩
      · intro hjk
        simp only [CostM.val_bind, CostM.val_pure]
        by_cases hjL_lt : j < L
        · obtain ⟨hneL, hheadL, hlastL, hchL⟩ := hLcov hjL_lt
          by_cases hLk_lt : L < k
          · obtain ⟨hneR, hheadR, hlastR, hchR⟩ := hRcov hLk_lt
            refine ⟨by simp [hneL], ?_, ?_, ?_⟩
            · rw [List.head?_append_of_ne_nil _ hneL]; exact hheadL
            · rw [List.getLast?_append_of_ne_nil _ hneR]; exact hlastR
            · refine isChain_append hchL hchR fun x y hx hy => ?_
              rw [hx] at hlastL; rw [hy] at hheadR
              simp only [Option.map_some, Option.some.injEq] at hlastL hheadR
              exact hlastL.trans hheadR.symm
          · have hLk_eq : L = k := by omega
            have hRnil : rightAcc = [] := by
              cases hrr : rightAcc with
              | nil => rfl
              | cons u us =>
                obtain ⟨hd, h1, h2⟩ := hRmem u (by rw [hrr]; exact List.mem_cons_self)
                have := hd.2.2.2.1; omega
            subst hRnil; subst hLk_eq
            simpa using And.intro hneL (And.intro hheadL (And.intro hlastL hchL))
        · have hjL_eq : j = L := by omega
          have hLnil : leftAcc = [] := by
            cases hll : leftAcc with
            | nil => rfl
            | cons u us =>
              obtain ⟨hd, h1, h2⟩ := hLmem u (by rw [hll]; exact List.mem_cons_self)
              have := hd.2.2.2.1; omega
          subst hLnil; subst hjL_eq
          simpa using hRcov hjk
      · simp only [CostM.val_bind, CostM.val_pure, List.length_append, List.length_reverse]
        omega
      · simp only [CostM.cost_bind, cost_tick, CostM.cost_pure]
        omega

/-- Specification of `decomposeRangeM`: partitions `[j, k)` into at most
`2 * (Nat.log 2 (k - j) + 1)` contiguous dyadic nodes in `O(log(k - j + 1))` steps
(independent of `n`). -/
theorem decomposeRangeM_spec {base j k : ℕ} (hbase : 0 < base) (hjk : j ≤ k) (hk : k ≤ base) :
    let res := decomposeRangeM base j k
    CoversDyadicRange base j k res.val ∧
    res.val.length ≤ 2 * (Nat.log 2 (k - j) + 1) ∧
    res.cost ≤ 4 * (Nat.log 2 (k - j) + 1) + 1 := by
  have h := decomposeRangeAux_spec base j k hk (k - j) (base + j) (base + k) 0 j k [] []
    (by omega) (by omega) (by omega) (by simp) (by simp) (le_refl _) hjk (le_refl _)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _))
  dsimp only [decomposeRangeM]
  refine ⟨h.1, ?_, ?_⟩
  · have hlen := h.2.1
    simp only [List.length_nil, Nat.zero_add] at hlen
    split_ifs at hlen <;> omega
  · have hcost := h.2.2
    split_ifs at hcost <;> omega

end LcpSegmentTree

end Papers.arxiv_2012_10092
