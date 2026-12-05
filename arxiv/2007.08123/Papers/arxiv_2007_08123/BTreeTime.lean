module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Group.Nat.Defs
public import CslibFrontier.DataStructure.BTree.Basic
public import CslibFrontier.DataStructure.BTree.Height
public import CslibFrontier.DataStructure.BTree.Lookup
public import CslibFrontier.DataStructure.BTree.MinMax
public import CslibFrontier.DataStructure.BTree.PredSucc
public import CslibFrontier.DataStructure.BTree.Rank
public import CslibFrontier.DataStructure.BTree.Insert
public import CslibFrontier.DataStructure.BTree.Erase.Basic
import Mathlib.Tactic.Linarith

/-!
# Timed `O(log n)` 2-3-4 B-Tree Operations (`TimeM ℕ`)

This module wraps the upstream `Cslib.DataStructure.BTree` library (`CslibFrontier`, instantiated
at minimum degree `t = 2`, i.e., 2-3-4 trees) into the `Cslib.Algorithms.Lean.TimeM ℕ` cost monad,
charging `1` tick per comparison and `1` tick per node visit. It also provides `btSelectM` for
`O(log n)` order-statistic selection (`tr.toList[k]?`), used to split contiguous blocks in Lemma 8
(`lem:1d`) and to maintain dynamic coordinate ranks in Theorem 1.

## Main definitions

* `btLeM`, `btLookupM`, `btMinM`, `btMaxM`, `btPredM`, `btSuccM`, `btRankM`, `btInsertM`,
  `btEraseM`, `btSelectM`: `TimeM ℕ` wrappers over `Cslib.DataStructure.BTree` at `t = 2`.

## Main results

* `btLookupM_spec`, `btMinM_spec`, `btMaxM_spec`, `btPredM_spec`, `btSuccM_spec`, `btRankM_spec`,
  `btInsertM_spec`, `btEraseM_spec`, `btSelectM_spec`: exact agreement with pure `BTree` semantics
  and `O(log (tr.size + 1))` worst-case tick bounds for every well-formed `IsWF 2 tr`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean Cslib.DataStructure

/-- Key comparison charging `1` tick in `TimeM ℕ`. -/
@[expose] def btLeM {α : Type} [LinearOrder α] (a b : α) : TimeM ℕ Bool := do
  TimeM.tick 1
  pure (decide (a ≤ b))

private theorem btLeM_ret {α : Type} [LinearOrder α] (a b : α) :
    (btLeM a b).ret = decide (a ≤ b) := rfl

private theorem btLeM_time {α : Type} [LinearOrder α] (a b : α) :
    (btLeM a b).time = 1 := rfl

/-- Timed lookup in a `BTree` (`1` tick per comparison and `1` tick per node visit). -/
def btLookupM {α β : Type} [LinearOrder α] (k : α) (tr : BTree α β) : TimeM ℕ (Option β) :=
  BTree.lookupM btLeM (TimeM.tick 1) k tr

/-- Timed minimum query in a `BTree`. -/
def btMinM {α β : Type} (tr : BTree α β) : TimeM ℕ (Option (α × β)) :=
  BTree.minM (TimeM.tick 1) tr

/-- Timed maximum query in a `BTree`. -/
def btMaxM {α β : Type} (tr : BTree α β) : TimeM ℕ (Option (α × β)) :=
  BTree.maxM (TimeM.tick 1) tr

/-- Timed strict predecessor query in a `BTree`. -/
def btPredM {α β : Type} [LinearOrder α] (k : α) (tr : BTree α β) :
    TimeM ℕ (Option (α × β)) :=
  BTree.predM btLeM (TimeM.tick 1) k tr

/-- Timed strict successor query in a `BTree`. -/
def btSuccM {α β : Type} [LinearOrder α] (k : α) (tr : BTree α β) :
    TimeM ℕ (Option (α × β)) :=
  BTree.succM btLeM (TimeM.tick 1) k tr

/-- Timed strict rank query (`#{q ∈ tr | q.1 < k}`) in a `BTree`. -/
def btRankM {α β : Type} [LinearOrder α] (k : α) (tr : BTree α β) : TimeM ℕ ℕ :=
  BTree.rankM btLeM (TimeM.tick 1) k tr

/-- Timed insertion into a 2-3-4 `BTree` (`t = 2`). -/
def btInsertM {α β : Type} [LinearOrder α] (k : α) (v : β) (tr : BTree α β) :
    TimeM ℕ (BTree α β) :=
  BTree.insertM 2 btLeM (TimeM.tick 1) k v tr

/-- Timed erasure from a 2-3-4 `BTree` (`t = 2`). -/
def btEraseM {α β : Type} [LinearOrder α] (k : α) (tr : BTree α β) :
    TimeM ℕ (BTree α β) :=
  BTree.eraseM 2 btLeM (TimeM.tick 1) k tr

/-- Height upper bound simplified to `Nat.log 2 (tr.size + 1) + 1`. -/
theorem btree_height_le_log {α β : Type} [LinearOrder α] {tr : BTree α β}
    (h : tr.IsWF 2) : tr.height ≤ Nat.log 2 (tr.size + 1) + 1 := by
  have h1 := h.height_le_log
  have h2 : (tr.size + 1) / 2 ≤ tr.size + 1 := Nat.div_le_self _ _
  have h3 : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 (tr.size + 1) := Nat.log_mono_right h2
  omega

/-- Helper: general `O(height)` bound for any per-node scan costing `≤ c * (rest.length + 1)`. -/
private theorem btree_time_le_of_node_bound {α β : Type} [LinearOrder α] {tr : BTree α β}
    (h : tr.IsWF 2) (c : ℕ) {f : BTree α β → ℕ} (hleaf : f .leaf = 0)
    (hnode : ∀ first rest B, (∀ ch ∈ (BTree.node first rest).children, f ch ≤ B) →
      f (BTree.node first rest) ≤ c * (rest.length + 1) + B) :
    f tr ≤ 4 * c * tr.height := by
  have hgen : ∀ (t : BTree α β), t.rootKeys ≤ 3 → (∀ ch ∈ t.children, BTree.Occupied 2 ch) →
      f t ≤ 4 * c * t.height := by
    intro t
    induction t with
    | leaf => intro _ _; simp [hleaf]
    | node first rest ih_first ih_rest =>
      intro hkeys hocc
      have hrl : rest.length ≤ 3 := by simpa [BTree.rootKeys] using hkeys
      have hchild : ∀ ch ∈ (BTree.node first rest).children,
          f ch ≤ 4 * c * ((BTree.node first rest).height - 1) := by
        intro ch hch
        have hch_occ : BTree.Occupied 2 ch := hocc ch hch
        have hch_keys : ch.rootKeys ≤ 3 := by
          cases hch_occ with
          | leaf => simp [BTree.rootKeys]
          | node _ hle _ _ => simpa [BTree.rootKeys] using hle
        have hch_cocc : ∀ g ∈ ch.children, BTree.Occupied 2 g := by
          cases hch_occ with
          | leaf => intro g hg; simp [BTree.children] at hg
          | node _ _ hf hall =>
            intro g hg
            simp only [BTree.children, List.mem_cons, List.mem_map] at hg
            rcases hg with rfl | ⟨e, he, rfl⟩
            · exact hf
            · exact hall e he
        have hch_h : ch.height + 1 ≤ (BTree.node first rest).height :=
          BTree.height_succ_le_of_mem_children hch
        have hih : f ch ≤ 4 * c * ch.height := by
          simp only [BTree.children, List.mem_cons, List.mem_map] at hch
          rcases hch with rfl | ⟨e, he, rfl⟩
          · exact ih_first hch_keys hch_cocc
          · exact ih_rest e he hch_keys hch_cocc
        have : 4 * c * ch.height ≤ 4 * c * ((BTree.node first rest).height - 1) :=
          Nat.mul_le_mul_left (4 * c) (by omega)
        exact hih.trans this
      have hstep := hnode first rest (4 * c * ((BTree.node first rest).height - 1)) hchild
      have hpos : 1 ≤ (BTree.node first rest).height := by
        have := BTree.height_first_succ_le (first := first) (rest := rest)
        omega
      have hmul : c * (rest.length + 1) ≤ 4 * c := by
        have : rest.length + 1 ≤ 4 := by omega
        calc c * (rest.length + 1) ≤ c * 4 := Nat.mul_le_mul_left c this
          _ = 4 * c := mul_comm c 4
      have heq : 4 * c + 4 * c * ((BTree.node first rest).height - 1) =
          4 * c * (BTree.node first rest).height := by
        conv_rhs => rw [← Nat.sub_add_cancel hpos, mul_add, mul_one, add_comm]
      omega
  exact hgen tr (by have := h.rootKeys_le; omega) h.occupied_of_mem_children

/-- Exact return value and `O(log n)` tick bound for `btMinM`. -/
theorem btMinM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) :
    (btMinM tr).ret = BTree.min? tr ∧
    (btMinM tr).time ≤ 4 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_minM (TimeM.isMonadHom_pure_ret (T := ℕ)) (TimeM.tick 1) tr
    simpa [btMinM, BTree.min?_def] using congrArg Id.run hhom
  · have hbound : (btMinM tr).time ≤ 4 * 1 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btMinM t).time) h 1
        (by simp [btMinM, BTree.minM_leaf]) ?_
      intro first rest B hB
      have h1 : (btMinM first).time ≤ B := hB first List.mem_cons_self
      simp only [btMinM, BTree.minM_node, TimeM.time_bind, TimeM.time_tick] at h1 ⊢
      cases (BTree.minM (TimeM.tick 1) first).ret <;> simp only [TimeM.time_pure] <;> omega
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btMaxM`. -/
theorem btMaxM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) :
    (btMaxM tr).ret = BTree.max? tr ∧
    (btMaxM tr).time ≤ 4 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_maxM (TimeM.isMonadHom_pure_ret (T := ℕ)) (TimeM.tick 1) tr
    simpa [btMaxM, BTree.max?_def] using congrArg Id.run hhom
  · have hbound : (btMaxM tr).time ≤ 4 * 1 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btMaxM t).time) h 1
        (by simp [btMaxM, BTree.maxM_leaf]) ?_
      intro first rest B hB
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)),
          (∀ ch ∈ (BTree.node f rs).children, (btMaxM ch).time ≤ B) →
          (btMaxM (BTree.node f rs)).time ≤ 1 + B := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro hch
          have h1 := hch f List.mem_cons_self
          simp only [btMaxM, BTree.maxM_node_nil, TimeM.time_bind, TimeM.time_tick] at h1 ⊢
          omega
        | cons e rs' ih =>
          obtain ⟨k, v, c⟩ := e
          cases rs' with
          | nil =>
            intro hch
            have hc : c ∈ (BTree.node f [(k, v, c)]).children := by simp [BTree.children]
            have h1 := hch c hc
            simp only [btMaxM, BTree.maxM_node_singleton, TimeM.time_bind,
              TimeM.time_tick] at h1 ⊢
            cases (BTree.maxM (TimeM.tick 1) c).ret <;> simp only [TimeM.time_pure] <;> omega
          | cons e2 rs'' =>
            intro hch
            simp only [btMaxM, BTree.maxM_node_cons_cons]
            apply ih c
            intro ch hch'
            apply hch
            simp only [BTree.children, List.mem_cons, List.mem_map] at hch' ⊢
            rcases hch' with hEq | ⟨x, hx, rfl⟩
            · rw [hEq]; exact Or.inr ⟨(k, v, c), Or.inl rfl, rfl⟩
            · exact Or.inr ⟨x, Or.inr hx, rfl⟩
      have := hscan first rest hB
      omega
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btLookupM`. -/
theorem btLookupM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    (btLookupM k tr).ret = BTree.lookup k tr ∧
    (btLookupM k tr).time ≤ 12 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_lookupM (TimeM.isMonadHom_pure_ret (T := ℕ)) btLeM
      (TimeM.tick 1) k tr
    simpa [btLookupM, BTree.lookup_def, btLeM] using congrArg Id.run hhom
  · have hbound : (btLookupM k tr).time ≤ 4 * 3 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btLookupM k t).time) h 3
        (by simp [btLookupM, BTree.lookupM]) ?_
      intro first rest B hB
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)),
          (∀ ch ∈ (BTree.node f rs).children, (btLookupM k ch).time ≤ B) →
          (btLookupM k (BTree.node f rs)).time ≤ 3 * (rs.length + 1) + B := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro hch
          have h1 := hch f List.mem_cons_self
          simp only [btLookupM, BTree.lookupM, TimeM.time_bind, TimeM.time_tick,
            List.length_nil] at h1 ⊢
          omega
        | cons e rs' ih =>
          obtain ⟨k', v', c⟩ := e
          intro hch
          simp only [btLookupM, BTree.lookupM, TimeM.time_bind,
            btLeM_ret, btLeM_time, List.length_cons]
          by_cases h1 : k ≤ k'
          · simp only [h1, decide_true, ↓reduceIte, TimeM.time_bind, btLeM_ret, btLeM_time]
            by_cases h2 : k' ≤ k
            · simp [h2]
              omega
            · have hf := hch f List.mem_cons_self
              simp only [btLookupM] at hf
              simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_tick]
              omega
          · have hsub := ih c (fun ch hch' ↦ by
              apply hch
              simp only [BTree.children, List.mem_cons, List.mem_map] at hch' ⊢
              rcases hch' with hEq | ⟨x, hx, rfl⟩
              · rw [hEq]; exact Or.inr ⟨(k', v', c), Or.inl rfl, rfl⟩
              · exact Or.inr ⟨x, Or.inr hx, rfl⟩)
            simp only [btLookupM] at hsub
            simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            omega
      exact hscan first rest hB
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btPredM`. -/
theorem btPredM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    (btPredM k tr).ret = BTree.pred? k tr ∧
    (btPredM k tr).time ≤ 8 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_predM (TimeM.isMonadHom_pure_ret (T := ℕ)) btLeM
      (TimeM.tick 1) k tr
    simpa [btPredM, BTree.pred?_def, btLeM] using congrArg Id.run hhom
  · have hbound : (btPredM k tr).time ≤ 4 * 2 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btPredM k t).time) h 2
        (by simp [btPredM, BTree.predM_leaf]) ?_
      intro first rest B hB
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)),
          (∀ ch ∈ (BTree.node f rs).children, (btPredM k ch).time ≤ B) →
          (btPredM k (BTree.node f rs)).time ≤ 2 * (rs.length + 1) + B := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro hch
          have h1 := hch f List.mem_cons_self
          simp only [btPredM, BTree.predM_node_nil, TimeM.time_bind, TimeM.time_tick,
            List.length_nil] at h1 ⊢
          omega
        | cons e rs' ih =>
          obtain ⟨k', v', c⟩ := e
          intro hch
          simp only [btPredM, BTree.predM_node_cons, TimeM.time_bind,
            btLeM_ret, btLeM_time, List.length_cons]
          by_cases h1 : k ≤ k'
          · have hf := hch f List.mem_cons_self
            simp only [btPredM] at hf
            simp only [h1, decide_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
            omega
          · have hsub := ih c (fun ch hch' ↦ by
              apply hch
              simp only [BTree.children, List.mem_cons, List.mem_map] at hch' ⊢
              rcases hch' with hEq | ⟨x, hx, rfl⟩
              · rw [hEq]; exact Or.inr ⟨(k', v', c), Or.inl rfl, rfl⟩
              · exact Or.inr ⟨x, Or.inr hx, rfl⟩)
            simp only [btPredM] at hsub
            simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
              TimeM.time_pure, add_zero]
            omega
      exact hscan first rest hB
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btSuccM`. -/
theorem btSuccM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    (btSuccM k tr).ret = BTree.succ? k tr ∧
    (btSuccM k tr).time ≤ 8 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_succM (TimeM.isMonadHom_pure_ret (T := ℕ)) btLeM
      (TimeM.tick 1) k tr
    simpa [btSuccM, BTree.succ?_def, btLeM] using congrArg Id.run hhom
  · have hbound : (btSuccM k tr).time ≤ 4 * 2 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btSuccM k t).time) h 2
        (by simp [btSuccM, BTree.succM_leaf]) ?_
      intro first rest B hB
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)),
          (∀ ch ∈ (BTree.node f rs).children, (btSuccM k ch).time ≤ B) →
          (btSuccM k (BTree.node f rs)).time ≤ 2 * (rs.length + 1) + B := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro hch
          have h1 := hch f List.mem_cons_self
          simp only [btSuccM, BTree.succM_node_nil, TimeM.time_bind, TimeM.time_tick,
            List.length_nil] at h1 ⊢
          omega
        | cons e rs' ih =>
          obtain ⟨k', v', c⟩ := e
          intro hch
          simp only [btSuccM, BTree.succM_node_cons, TimeM.time_bind,
            btLeM_ret, btLeM_time, List.length_cons]
          by_cases h1 : k' ≤ k
          · have hsub := ih c (fun ch hch' ↦ by
              apply hch
              simp only [BTree.children, List.mem_cons, List.mem_map] at hch' ⊢
              rcases hch' with hEq | ⟨x, hx, rfl⟩
              · rw [hEq]; exact Or.inr ⟨(k', v', c), Or.inl rfl, rfl⟩
              · exact Or.inr ⟨x, Or.inr hx, rfl⟩)
            simp only [btSuccM] at hsub
            simp only [h1, decide_true, ↓reduceIte]
            omega
          · have hf := hch f List.mem_cons_self
            simp only [btSuccM] at hf
            simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
              TimeM.time_tick, TimeM.time_pure, add_zero]
            omega
      exact hscan first rest hB
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btRankM`. -/
theorem btRankM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    (btRankM k tr).ret = BTree.rank k tr ∧
    (btRankM k tr).time ≤ 8 * (Nat.log 2 (tr.size + 1) + 1) := by
  constructor
  · have hhom := Cslib.IsMonadHom.map_rankM (TimeM.isMonadHom_pure_ret (T := ℕ)) btLeM
      (TimeM.tick 1) k tr
    simpa [btRankM, BTree.rank_def, btLeM] using congrArg Id.run hhom
  · have hbound : (btRankM k tr).time ≤ 4 * 2 * tr.height := by
      refine btree_time_le_of_node_bound (f := fun t ↦ (btRankM k t).time) h 2
        (by simp [btRankM, BTree.rankM_leaf]) ?_
      intro first rest B hB
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)),
          (∀ ch ∈ (BTree.node f rs).children, (btRankM k ch).time ≤ B) →
          (btRankM k (BTree.node f rs)).time ≤ 2 * (rs.length + 1) + B := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro hch
          have h1 := hch f List.mem_cons_self
          simp only [btRankM, BTree.rankM_node_nil, TimeM.time_bind, TimeM.time_tick,
            List.length_nil] at h1 ⊢
          omega
        | cons e rs' ih =>
          obtain ⟨k', v', c⟩ := e
          intro hch
          simp only [btRankM, BTree.rankM_node_cons, TimeM.time_bind,
            btLeM_ret, btLeM_time, List.length_cons]
          by_cases h1 : k ≤ k'
          · have hf := hch f List.mem_cons_self
            simp only [btRankM] at hf
            simp only [h1, decide_true, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
            omega
          · have hsub := ih c (fun ch hch' ↦ by
              apply hch
              simp only [BTree.children, List.mem_cons, List.mem_map] at hch' ⊢
              rcases hch' with hEq | ⟨x, hx, rfl⟩
              · rw [hEq]; exact Or.inr ⟨(k', v', c), Or.inl rfl, rfl⟩
              · exact Or.inr ⟨x, Or.inr hx, rfl⟩)
            simp only [btRankM] at hsub
            simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
              TimeM.time_pure, add_zero]
            omega
      exact hscan first rest hB
    have hlog := btree_height_le_log h
    omega

/-- Exact return value and `O(log n)` tick bound for `btInsertM`. -/
theorem btInsertM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2)
    (k : α) (v : β) :
    (btInsertM k v tr).ret = BTree.insert 2 k v tr ∧
    (btInsertM k v tr).ret.IsWF 2 ∧
    (btInsertM k v tr).time ≤ 16 * (Nat.log 2 (tr.size + 1) + 1) := by
  have hret : (btInsertM k v tr).ret = BTree.insert 2 k v tr := by
    have hhom := Cslib.IsMonadHom.map_insertM (TimeM.isMonadHom_pure_ret (T := ℕ)) 2 btLeM
      (TimeM.tick 1) k v tr
    simpa [btInsertM, BTree.insert_def, btLeM] using congrArg Id.run hhom
  refine ⟨hret, hret ▸ h.insert k v, ?_⟩
  have hbound : (BTree.insertOrSplitM 2 btLeM (TimeM.tick 1) k v tr).time ≤ 4 * 4 * tr.height := by
    refine btree_time_le_of_node_bound
      (f := fun t ↦ (BTree.insertOrSplitM 2 btLeM (TimeM.tick 1) k v t).time) h 4
      (by simp [BTree.insertOrSplitM]) ?_
    intro first rest B hB
    have hnone : ∀ (rs : List (BTree.Triple α β)),
        (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rs).ret = none →
        (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rs).time ≤ 3 * rs.length := by
      intro rs
      induction rs with
      | nil => intro _; simp [BTree.insertRestM]
      | cons e rs' ih =>
        obtain ⟨k', v', c⟩ := e
        intro hret_n
        simp only [BTree.insertRestM, TimeM.ret_bind, TimeM.time_bind, btLeM_ret, btLeM_time,
          List.length_cons] at hret_n ⊢
        by_cases h1 : k ≤ k'
        · simp only [h1, decide_true, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind,
            btLeM_ret, btLeM_time] at hret_n ⊢
          by_cases h2 : k' ≤ k
          · simp [h2] at hret_n
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_pure]
            omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hret_n
          cases hsub : (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rs').ret with
          | some _ => simp [hsub] at hret_n
          | none => simp [hsub] at hret_n
    have hscan : ∀ (rs : List (BTree.Triple α β)),
        (∀ e ∈ rs,
          (BTree.insertOrSplitM 2 btLeM (TimeM.tick 1) k v (BTree.Triple.child e)).time ≤ B) →
        (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rs).time ≤ 3 * rs.length + B := by
      intro rs
      induction rs with
      | nil => intro _; simp [BTree.insertRestM]
      | cons e rs' ih =>
        obtain ⟨k', v', c⟩ := e
        intro hch
        simp only [BTree.insertRestM, TimeM.time_bind, btLeM_ret, btLeM_time,
          List.length_cons]
        by_cases h1 : k ≤ k'
        · simp only [h1, decide_true, ↓reduceIte, TimeM.time_bind, btLeM_ret, btLeM_time]
          by_cases h2 : k' ≤ k
          · simp [h2]; omega
          · simp [h2]; omega
        · have hrec := ih (fun x hx ↦ hch x (List.mem_cons_of_mem _ hx))
          have hc := hch (k', v', c) List.mem_cons_self
          dsimp only [BTree.Triple.child] at hc
          simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
          cases hsub : (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rs').ret with
          | some _ => simp only [TimeM.time_pure]; omega
          | none =>
            have hnt := hnone rs' hsub
            simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
            omega
    have hrest_ch : ∀ e ∈ rest,
        (BTree.insertOrSplitM 2 btLeM (TimeM.tick 1) k v (BTree.Triple.child e)).time ≤ B := by
      intro e he
      exact hB (BTree.Triple.child e) (by
        simp only [BTree.children, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)
    have hr := hscan rest hrest_ch
    have hf := hB first List.mem_cons_self
    simp only [BTree.insertOrSplitM, TimeM.time_bind]
    cases hres : (BTree.insertRestM 2 btLeM (TimeM.tick 1) k v rest).ret with
    | some _ => simp only [TimeM.time_tick, TimeM.time_pure]; omega
    | none =>
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hnone_t := hnone rest hres
      omega
  have hlog := btree_height_le_log h
  simp only [btInsertM, BTree.insertM, TimeM.time_bind, TimeM.time_pure, add_zero]
  omega

/-- Exact return value and `O(log n)` tick bound for `btEraseM`. -/
theorem btEraseM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : α) :
    (btEraseM k tr).ret = BTree.erase 2 k tr ∧
    (btEraseM k tr).ret.IsWF 2 ∧
    (btEraseM k tr).time ≤ 24 * (Nat.log 2 (tr.size + 1) + 1) := by
  have hret : (btEraseM k tr).ret = BTree.erase 2 k tr := by
    have hhom := Cslib.IsMonadHom.map_eraseM (TimeM.isMonadHom_pure_ret (T := ℕ)) 2 btLeM
      (TimeM.tick 1) k tr
    simpa [btEraseM, BTree.erase_def, btLeM] using congrArg Id.run hhom
  refine ⟨hret, hret ▸ h.erase k, ?_⟩
  have hpop : ∀ (t : BTree α β), (BTree.popMinM 2 (TimeM.tick 1) t).time ≤ 2 * t.height := by
    intro t
    induction t with
    | leaf => simp [BTree.popMinM]
    | node first rest ih_first _ =>
      have hle := BTree.height_first_succ_le (first := first) (rest := rest)
      have h1 := ih_first
      simp only [BTree.popMinM, TimeM.time_bind, TimeM.time_tick]
      cases hpm : (BTree.popMinM 2 (TimeM.tick 1) first).ret with
      | none =>
        cases rest with
        | nil => simp only [TimeM.time_pure]; omega
        | cons e rs => simp only [TimeM.time_pure]; omega
      | some p =>
        cases rest with
        | nil => simp only [TimeM.time_pure]; omega
        | cons e rs =>
          simp only [BTree.rebalanceRightM, TimeM.time_bind]
          split_ifs <;> simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero] <;>
            omega
  have hbound : max (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k tr).time (2 * tr.height) ≤
      4 * 6 * tr.height := by
    refine btree_time_le_of_node_bound
      (f := fun t ↦ max (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k t).time (2 * t.height)) h 6
      (by simp [BTree.eraseSubtreeM, BTree.height_leaf]) ?_
    intro first rest B hB
    have hrebalR : ∀ (c : BTree α β) k' v' s rs,
        (BTree.rebalanceRightM 2 (TimeM.tick 1) c k' v' s rs).time ≤ 1 := by
      intro c k' v' s rs
      simp only [BTree.rebalanceRightM]
      split_ifs <;> simp
    have hrebalL : ∀ (prev : BTree α β) k' v' c,
        (BTree.rebalanceLastM 2 (TimeM.tick 1) prev k' v' c).time ≤ 1 := by
      intro prev k' v' c
      simp only [BTree.rebalanceLastM]
      split_ifs <;> simp
    have hscan : ∀ (prev : BTree α β) (prevM : Unit → TimeM ℕ (BTree α β))
        (rs : List (BTree.Triple α β)),
        (prevM ()).time ≤ B →
        (∀ e ∈ rs,
          (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k (BTree.Triple.child e)).time ≤ B ∧
          2 * (BTree.Triple.child e).height ≤ B) →
        (BTree.eraseRestM 2 btLeM (TimeM.tick 1) k prev prevM rs).time ≤
          3 * rs.length + 1 + B := by
      intro prev prevM rs
      induction rs generalizing prev prevM with
      | nil =>
        intro hpm _
        simp only [BTree.eraseRestM, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_nil]
        omega
      | cons e rs' ih =>
        obtain ⟨k', v', c⟩ := e
        intro hpm hch
        have hc := hch (k', v', c) List.mem_cons_self
        dsimp only [BTree.Triple.child] at hc
        have hch' : ∀ x ∈ rs',
            (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k (BTree.Triple.child x)).time ≤ B ∧
            2 * (BTree.Triple.child x).height ≤ B := fun x hx ↦ hch x (List.mem_cons_of_mem _ hx)
        simp only [BTree.eraseRestM, TimeM.time_bind, btLeM_ret, btLeM_time,
          List.length_cons]
        by_cases h1 : k ≤ k'
        · simp only [h1, decide_true, ↓reduceIte, TimeM.time_bind, btLeM_ret, btLeM_time]
          by_cases h2 : k' ≤ k
          · simp only [h2, decide_true, ↓reduceIte, TimeM.time_bind]
            have hpmin : (BTree.popMinM 2 (TimeM.tick 1) c).time ≤ B := (hpop c).trans hc.2
            cases (BTree.popMinM 2 (TimeM.tick 1) c).ret with
            | none => simp only [TimeM.time_pure]; omega
            | some p =>
              obtain ⟨⟨k₂, v₂⟩, c'⟩ := p
              cases rs' with
              | nil =>
                dsimp only
                have hrl := hrebalL prev k₂ v₂ c'
                omega
              | cons e₃ rs₃ =>
                obtain ⟨k₃, v₃, c₃⟩ := e₃
                dsimp only
                simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
                have hrr := hrebalR c' k₃ v₃ c₃ rs₃
                omega
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
            have hrr := hrebalR (prevM ()).ret k' v' c rs'
            omega
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases rs' with
          | nil =>
            simp only [TimeM.time_bind]
            have hrl := hrebalL prev k' v' (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k c).ret
            omega
          | cons e₂ rs₂ =>
            have hrec := ih c (fun _ ↦ BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k c) hc.1 hch'
            simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons] at hrec ⊢
            omega
    have hf := hB first List.mem_cons_self
    have hrest_ch : ∀ e ∈ rest,
        (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k (BTree.Triple.child e)).time ≤ B ∧
        2 * (BTree.Triple.child e).height ≤ B := by
      intro e he
      have hce := hB (BTree.Triple.child e) (by
        simp only [BTree.children, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)
      exact ⟨le_trans (le_max_left _ _) hce, le_trans (le_max_right _ _) hce⟩
    have hsc := hscan first (fun _ ↦ BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k first) rest
      (le_trans (le_max_left _ _) hf) hrest_ch
    have h1 : (BTree.eraseSubtreeM 2 btLeM (TimeM.tick 1) k (BTree.node first rest)).time ≤
        6 * (rest.length + 1) + B := by
      simp only [BTree.eraseSubtreeM, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      omega
    have h2 : 2 * (BTree.node first rest).height ≤ 6 * (rest.length + 1) + B := by
      have hf2 : 2 * first.height ≤ B := le_trans (le_max_right _ _) hf
      have hr2_aux : ∀ (rs : List (BTree.Triple α β)),
          (∀ e ∈ rs, 2 * (BTree.Triple.child e).height ≤ B) →
          2 * BTree.heightRest rs ≤ 2 + B := by
        intro rs
        induction rs with
        | nil => intro _; simp
        | cons e rs' ihr =>
          intro hch
          obtain ⟨k', v', c⟩ := e
          have he2 := hch (k', v', c) List.mem_cons_self
          dsimp only [BTree.Triple.child] at he2
          have hrs2 := ihr (fun x hx ↦ hch x (List.mem_cons_of_mem _ hx))
          simp only [BTree.heightRest]
          omega
      have hr2 : 2 * BTree.heightRest rest ≤ 2 + B :=
        hr2_aux rest (fun e he ↦ (hrest_ch e he).2)
      rw [BTree.height_node]
      omega
    exact max_le h1 h2
  have hlog := btree_height_le_log h
  simp only [btEraseM, BTree.eraseM, TimeM.time_bind, TimeM.time_pure, add_zero]
  have := le_trans (le_max_left _ _) hbound
  omega

mutual
/-- Timed `O(log n)` order-statistic selection returning the `k`-th smallest entry `tr.toList[k]?`
of a `BTree α β`. -/
def btSelectM {α β : Type} (k : ℕ) : BTree α β → TimeM ℕ (Option (α × β))
  | .leaf => do TimeM.tick 1; pure none
  | .node first rest => btSelectNodeM k first rest

/-- Order-statistic selection helper scanning the entries of a node. -/
def btSelectNodeM {α β : Type} :
    ℕ → BTree α β → List (BTree.Triple α β) → TimeM ℕ (Option (α × β))
  | k, first, rest => do
    TimeM.tick 1
    if k < first.size then
      btSelectM k first
    else
      match rest with
      | [] => pure none
      | (key, val, c) :: rs =>
        if k = first.size then
          pure (some (key, val))
        else
          btSelectNodeM (k - first.size - 1) c rs
end

/-- Exact return value (`tr.toList[k]?`) and `O(log n)` tick bound for `btSelectM`. -/
theorem btSelectM_spec {α β : Type} [LinearOrder α] {tr : BTree α β} (h : tr.IsWF 2) (k : ℕ) :
    (btSelectM k tr).ret = tr.toList[k]? ∧
    (btSelectM k tr).time ≤ 4 * (Nat.log 2 (tr.size + 1) + 1) + 1 := by
  have hret_all : ∀ (t : BTree α β) (i : ℕ), (btSelectM i t).ret = t.toList[i]? := by
    intro t
    induction t with
    | leaf => intro i; simp [btSelectM, BTree.toList_leaf]
    | node first rest ih_first ih_rest =>
      intro i
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)) (idx : ℕ),
          (∀ j, (btSelectM j f).ret = f.toList[j]?) →
          (∀ e ∈ rs, ∀ j, (btSelectM j e.child).ret = e.child.toList[j]?) →
          (btSelectNodeM idx f rs).ret = (f.toList ++ BTree.toListRest rs)[idx]? := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro idx hf _
          simp only [btSelectNodeM, TimeM.ret_bind, BTree.toListRest_nil, List.append_nil]
          split_ifs with hlt
          · exact hf idx
          · simp only [TimeM.ret_pure]
            have hge : f.toList.length ≤ idx := by
              rw [← BTree.size]; exact not_lt.mp hlt
            exact (List.getElem?_eq_none hge).symm
        | cons e rs' ihs =>
          obtain ⟨key, val, c⟩ := e
          intro idx hf hrs
          simp only [btSelectNodeM, TimeM.ret_bind, BTree.toListRest_cons]
          split_ifs with hlt heq
          · have hlt' : idx < f.toList.length := by rw [← BTree.size]; exact hlt
            rw [List.getElem?_append_left hlt']
            exact hf idx
          · simp only [TimeM.ret_pure]
            have hle' : f.toList.length ≤ idx := by rw [← BTree.size]; exact heq.ge
            rw [List.getElem?_append_right hle']
            have h0 : idx - f.toList.length = 0 := by rw [← BTree.size]; omega
            rw [h0, List.cons_append]
            rfl
          · have hgt' : f.toList.length < idx := by
              have h1 : f.size ≤ idx := not_lt.mp hlt
              have h2 : f.size ≠ idx := Ne.symm heq
              rw [← BTree.size]; omega
            rw [List.getElem?_append_right hgt'.le]
            have hsub_eq : idx - f.toList.length = (idx - f.size - 1) + 1 := by
              rw [← BTree.size]; omega
            rw [hsub_eq, List.cons_append, List.getElem?_cons_succ]
            exact ihs c (idx - f.size - 1) (hrs (key, val, c) List.mem_cons_self)
              (fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx))
      simpa [btSelectM, BTree.toList_node] using hscan first rest i ih_first ih_rest
  refine ⟨hret_all tr k, ?_⟩
  have htime : ∀ (t : BTree α β), t.rootKeys ≤ 3 → (∀ ch ∈ t.children, BTree.Occupied 2 ch) →
      ∀ i, (btSelectM i t).time ≤ 4 * t.height + 1 := by
    intro t
    induction t with
    | leaf => intro _ _ i; simp [btSelectM]
    | node first rest ih_first ih_rest =>
      intro hkeys hocc i
      have hrl : rest.length ≤ 3 := by simpa [BTree.rootKeys] using hkeys
      have hpos : 1 ≤ (BTree.node first rest).height := by
        have := BTree.height_first_succ_le (first := first) (rest := rest)
        omega
      have hocc_sub : ∀ {ch : BTree α β}, BTree.Occupied 2 ch →
          ch.rootKeys ≤ 3 ∧ ∀ g ∈ ch.children, BTree.Occupied 2 g := by
        intro ch hch_occ
        cases hch_occ with
        | leaf => exact ⟨by simp [BTree.rootKeys], fun g hg ↦ by simp [BTree.children] at hg⟩
        | node _ hle hf hall =>
          refine ⟨by simpa [BTree.rootKeys] using hle, fun g hg ↦ ?_⟩
          simp only [BTree.children, List.mem_cons, List.mem_map] at hg
          rcases hg with rfl | ⟨e, he, rfl⟩
          · exact hf
          · exact hall e he
      have hf_time : ∀ j, (btSelectM j first).time ≤
          4 * ((BTree.node first rest).height - 1) + 1 := by
        intro j
        have hch : first ∈ (BTree.node first rest).children := List.mem_cons_self
        have ⟨hk, hc⟩ := hocc_sub (hocc first hch)
        have hh := BTree.height_succ_le_of_mem_children hch
        have := ih_first hk hc j
        omega
      have hr_time : ∀ e ∈ rest, ∀ j, (btSelectM j e.child).time ≤
          4 * ((BTree.node first rest).height - 1) + 1 := by
        intro e he j
        have hch : e.child ∈ (BTree.node first rest).children :=
          List.mem_cons_of_mem first (List.mem_map.mpr ⟨e, he, rfl⟩)
        have ⟨hk, hc⟩ := hocc_sub (hocc e.child hch)
        have hh := BTree.height_succ_le_of_mem_children hch
        have := ih_rest e he hk hc j
        omega
      have hscan : ∀ (f : BTree α β) (rs : List (BTree.Triple α β)) (idx : ℕ),
          (∀ j, (btSelectM j f).time ≤ 4 * ((BTree.node first rest).height - 1) + 1) →
          (∀ e ∈ rs, ∀ j, (btSelectM j e.child).time ≤
            4 * ((BTree.node first rest).height - 1) + 1) →
          (btSelectNodeM idx f rs).time ≤
            rs.length + 1 + (4 * ((BTree.node first rest).height - 1) + 1) := by
        intro f rs
        induction rs generalizing f with
        | nil =>
          intro idx hf _
          simp only [btSelectNodeM, TimeM.time_bind, TimeM.time_tick, List.length_nil]
          split_ifs with hlt
          · have := hf idx; omega
          · simp only [TimeM.time_pure]; omega
        | cons e rs' ihs =>
          obtain ⟨key, val, c⟩ := e
          intro idx hf hrs
          simp only [btSelectNodeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
          split_ifs with hlt heq
          · have := hf idx; omega
          · simp only [TimeM.time_pure]; omega
          · have hrec := ihs c (idx - f.size - 1) (hrs (key, val, c) List.mem_cons_self)
              (fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx))
            omega
      have hstep := hscan first rest i hf_time hr_time
      have hnode_eq : (btSelectM i (BTree.node first rest)).time =
          (btSelectNodeM i first rest).time := by
        rw [btSelectM]
      rw [hnode_eq]
      omega
  have h1 := htime tr (by have := h.rootKeys_le; omega) h.occupied_of_mem_children k
  have hlog := btree_height_le_log h
  omega

end Papers.arxiv_2007_08123
