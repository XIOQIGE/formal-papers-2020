module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.PointLocationCoarsen
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Subroutines for Kirkpatrick Coarsening

Provides deterministic `O(N)` subroutines used in each Kirkpatrick coarsening round:
* `buildIncidenceM`: vertex-to-incident-triangle-ID table in `N + |F|` ticks.
* `selectIndepSetM`: greedy degree-`≤ 8` independent set `I` with `50 * |I| ≥ N - 3` via Euler's
  formula `|F| = 2 N - 5`.
* `reconstructRingM`: deterministic `O(d²)` cyclic CCW star-ring reconstruction.
* `buildCompactMapM`: deterministic `2 N`-tick vertex-array compaction preserving corners `0, 1, 2`.

## Main definitions
* `mkArrayRepM`, `buildIncidenceM`, `selectIndepSetM`, `reconstructRingM`, `buildCompactMapM`.

## Main results
* `buildIncidenceM_spec`, `selectIndepSetM_spec`, `reconstructRingM_spec`, `buildCompactMapM_spec`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Linear-time incidence table, independent set, ring recovery, and compaction -/

/-- Allocate an array of `n` copies of `v` in `n` ticks. -/
def mkArrayRepM {α : Type} (n : ℕ) (v : α) : TimeM ℕ (Array α) :=
  let rec go : ℕ → Array α → TimeM ℕ (Array α)
    | 0, acc => pure acc
    | k + 1, acc => do
      TimeM.tick 1
      go k (acc.push v)
  go n #[]

private theorem mkArrayRepM_spec {α : Type} [Inhabited α] (n : ℕ) (v : α) :
    (mkArrayRepM n v).time = n ∧
    (mkArrayRepM n v).ret.size = n ∧
    ∀ i < n, (mkArrayRepM n v).ret[i]! = v := by
  have hgo : ∀ (k : ℕ) (acc : Array α),
      (∀ i < acc.size, acc[i]! = v) →
      (mkArrayRepM.go v k acc).time = k ∧
      (mkArrayRepM.go v k acc).ret.size = acc.size + k ∧
      ∀ i < acc.size + k, (mkArrayRepM.go v k acc).ret[i]! = v := by
    intro k; induction k with
    | zero =>
      intro acc hacc
      exact ⟨by simp [mkArrayRepM.go], by simp [mkArrayRepM.go],
        by simpa [mkArrayRepM.go] using hacc⟩
    | succ k ih =>
      intro acc hacc
      have hpush : ∀ i < (acc.push v).size, (acc.push v)[i]! = v := by
        intro i hi
        rw [Array.size_push] at hi
        rw [getElem!_pos _ i (by rw [Array.size_push]; exact hi)]
        by_cases hlt : i < acc.size
        · rw [Array.getElem_push_lt hlt, ← getElem!_pos acc i hlt]; exact hacc i hlt
        · have heq : i = acc.size := by omega
          subst heq; simp [Array.getElem_push_eq]
      have hrec := ih (acc.push v) hpush
      simp only [mkArrayRepM.go, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
        Array.size_push] at hrec ⊢
      exact ⟨by omega, by omega, fun i hi ↦ hrec.2.2 i (by omega)⟩
  have h0 := hgo n #[] (fun _ h ↦ by simp at h)
  simpa [mkArrayRepM] using h0

/-- Push triangle `id` into vertex incidence lists `inc[t.1]`, `inc[t.2.1]`, `inc[t.2.2]`. -/
def pushTriInc (inc : Array (List ℕ)) (id : ℕ) (t : ℕ × ℕ × ℕ) : Array (List ℕ) :=
  let inc1 := inc.modify t.1 (id :: ·)
  let inc2 := inc1.modify t.2.1 (id :: ·)
  inc2.modify t.2.2 (id :: ·)

/-- Build vertex-to-incident-triangle-ID table in `N + tris.size` ticks. -/
def buildIncidenceM (N : ℕ) (tris : Array (ℕ × ℕ × ℕ)) : TimeM ℕ (Array (List ℕ)) := do
  let inc0 ← mkArrayRepM N []
  let rec loop : ℕ → Array (List ℕ) → TimeM ℕ (Array (List ℕ))
    | 0, inc => pure inc
    | k + 1, inc => do
      TimeM.tick 1
      let id := tris.size - 1 - k
      let inc' := pushTriInc inc id tris[id]!
      loop k inc'
  loop tris.size inc0

private theorem array_modify_size {α : Type} (a : Array α) (i : ℕ) (f : α → α) :
    (a.modify i f).size = a.size := by
  simp [Array.size_modify]

private theorem array_modify_get! {α : Type} [Inhabited α] (a : Array α) (i j : ℕ)
    (hi : i < a.size) (hj : j < a.size) (f : α → α) :
    (a.modify i f)[j]! = if j = i then f a[i]! else a[j]! := by
  rw [getElem!_pos _ j (by rw [array_modify_size]; exact hj)]
  rw [Array.getElem_modify]
  by_cases h : i = j
  · subst h; simp [getElem!_pos a i hi]
  · simp [h, Ne.symm h, getElem!_pos a j hj]

private theorem pushTriInc_spec (inc : Array (List ℕ)) (id : ℕ) (t : ℕ × ℕ × ℕ)
    (h1 : t.1 < inc.size) (h2 : t.2.1 < inc.size) (h3 : t.2.2 < inc.size)
    (h12 : t.1 ≠ t.2.1) (h23 : t.2.1 ≠ t.2.2) (h31 : t.2.2 ≠ t.1) :
    (pushTriInc inc id t).size = inc.size ∧
    ∀ v < inc.size,
      (pushTriInc inc id t)[v]! = if triHasVertBool v t then id :: inc[v]! else inc[v]! := by
  have hs1 : (inc.modify t.1 (id :: ·)).size = inc.size := array_modify_size ..
  have hs2 : ((inc.modify t.1 (id :: ·)).modify t.2.1 (id :: ·)).size = inc.size := by
    rw [array_modify_size, hs1]
  refine ⟨by simp only [pushTriInc, array_modify_size, hs2], fun v hv ↦ ?_⟩
  simp only [pushTriInc]
  rw [array_modify_get! _ t.2.2 v (by omega) (by omega)]
  by_cases hv3 : v = t.2.2
  · subst hv3
    have hb : triHasVertBool t.2.2 t = true := by simp [triHasVertBool_eq]
    rw [ite_eq_left rfl, hb, ite_eq_left rfl,
      array_modify_get! _ t.2.1 t.2.2 (by omega) (by omega), ite_eq_right h23.symm,
      array_modify_get! _ t.1 t.2.2 h1 hv, ite_eq_right h31]
  · rw [ite_eq_right hv3, array_modify_get! _ t.2.1 v (by omega) (by omega)]
    by_cases hv2 : v = t.2.1
    · subst hv2
      have hb : triHasVertBool t.2.1 t = true := by simp [triHasVertBool_eq]
      rw [ite_eq_left rfl, hb, ite_eq_left rfl,
        array_modify_get! _ t.1 t.2.1 h1 hv, ite_eq_right h12.symm]
    · rw [ite_eq_right hv2, array_modify_get! _ t.1 v h1 hv]
      by_cases hv1 : v = t.1
      · subst hv1
        have hb : triHasVertBool t.1 t = true := by simp [triHasVertBool_eq]
        rw [ite_eq_left rfl, hb, ite_eq_left rfl]
      · have hb : triHasVertBool v t = false := by
          simp [triHasVertBool_eq, Ne.symm hv1, Ne.symm hv2, Ne.symm hv3]
        rw [ite_eq_right hv1, hb, ite_eq_right Bool.false_ne_true]

/-- Specification of `buildIncidenceM`: `N + tris.size` ticks and exact incidence lists. -/
theorem buildIncidenceM_spec {N : ℕ} {tris : Array (ℕ × ℕ × ℕ)}
    (ht : ∀ id < tris.size,
      tris[id]!.1 < N ∧ tris[id]!.2.1 < N ∧ tris[id]!.2.2 < N ∧
      tris[id]!.1 ≠ tris[id]!.2.1 ∧ tris[id]!.2.1 ≠ tris[id]!.2.2 ∧
      tris[id]!.2.2 ≠ tris[id]!.1) :
    let inc := (buildIncidenceM N tris).ret
    (buildIncidenceM N tris).time = N + tris.size ∧
    inc.size = N ∧
    ∀ v < N, inc[v]!.Nodup ∧
      (∀ id, id ∈ inc[v]! ↔ id < tris.size ∧ triHasVert v tris[id]!) ∧
      inc[v]!.Perm ((List.range tris.size).filter fun id ↦ triHasVertBool v tris[id]!) := by
  have hloop : ∀ (k : ℕ) (hk : k ≤ tris.size) (inc : Array (List ℕ)),
      inc.size = N →
      (∀ v < N, inc[v]!.Nodup ∧
        ∀ id, id ∈ inc[v]! ↔ id < tris.size - k ∧ triHasVert v tris[id]!) →
      (buildIncidenceM.loop tris k inc).time = k ∧
      (buildIncidenceM.loop tris k inc).ret.size = N ∧
      ∀ v < N, (buildIncidenceM.loop tris k inc).ret[v]!.Nodup ∧
        ∀ id, id ∈ (buildIncidenceM.loop tris k inc).ret[v]! ↔
          id < tris.size ∧ triHasVert v tris[id]! := by
    intro k; induction k with
    | zero =>
      intro _ inc hsz hinv
      exact ⟨by simp [buildIncidenceM.loop], by simpa [buildIncidenceM.loop] using hsz,
        by simpa [buildIncidenceM.loop] using hinv⟩
    | succ k ih =>
      intro hk inc hsz hinv
      set id0 := tris.size - 1 - k
      have hid0 : id0 < tris.size := by omega
      have hti := ht id0 hid0
      have hps := pushTriInc_spec inc id0 tris[id0]! (by omega) (by omega) (by omega)
        hti.2.2.2.1 hti.2.2.2.2.1 hti.2.2.2.2.2
      have hinv' : ∀ v < N,
          (pushTriInc inc id0 tris[id0]!)[v]!.Nodup ∧
          ∀ id, id ∈ (pushTriInc inc id0 tris[id0]!)[v]! ↔
            id < tris.size - k ∧ triHasVert v tris[id]! := by
        intro v hv
        rw [hps.2 v (by omega)]
        by_cases hvb : triHasVertBool v tris[id0]! = true
        · rw [hvb, ite_eq_left rfl]
          have hnot : id0 ∉ inc[v]! := by
            intro hm; have := ((hinv v hv).2 id0).mp hm; omega
          refine ⟨List.nodup_cons.mpr ⟨hnot, (hinv v hv).1⟩, fun id ↦ ?_⟩
          rw [List.mem_cons, (hinv v hv).2 id]
          constructor
          · rintro (rfl | ⟨hlt, htv⟩)
            · exact ⟨by omega, (triHasVertBool_eq_true v tris[id0]!).mp hvb⟩
            · exact ⟨by omega, htv⟩
          · rintro ⟨hlt, htv⟩
            by_cases heq : id = id0
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, htv⟩
        · have hbf : triHasVertBool v tris[id0]! = false := Bool.eq_false_iff.mpr hvb
          rw [hbf, ite_eq_right Bool.false_ne_true]
          refine ⟨(hinv v hv).1, fun id ↦ ?_⟩
          rw [(hinv v hv).2 id]
          constructor
          · rintro ⟨hlt, htv⟩; exact ⟨by omega, htv⟩
          · rintro ⟨hlt, htv⟩
            by_cases heq : id = id0
            · subst heq; exact (hvb ((triHasVertBool_eq_true v tris[id0]!).mpr htv)).elim
            · exact ⟨by omega, htv⟩
      have hrec := ih (by omega) (pushTriInc inc id0 tris[id0]!) (by omega) (fun v hv ↦ hinv' v hv)
      simp only [buildIncidenceM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick] at hrec ⊢
      have ht_rec := hrec.1
      dsimp only [id0] at ht_rec
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩
  have hmk := mkArrayRepM_spec N ([] : List ℕ)
  have hres := hloop tris.size le_rfl (mkArrayRepM N []).ret hmk.2.1 (fun v hv ↦ by
    rw [hmk.2.2 v hv]; exact ⟨List.nodup_nil, fun id ↦ by simp⟩)
  simp only [buildIncidenceM, TimeM.time_bind, TimeM.ret_bind]
  refine ⟨by rw [hmk.1, hres.1], hres.2.1, fun v hv ↦ ?_⟩
  obtain ⟨hnd, hiff⟩ := hres.2.2 v hv
  refine ⟨hnd, hiff, ?_⟩
  exact (List.perm_ext_iff_of_nodup hnd (List.nodup_range.filter _)).mpr fun id ↦ by
    rw [hiff, List.mem_filter, List.mem_range, triHasVertBool_eq_true]

/-- Mark all 3 vertices of every triangle in `ids` as blocked in `blocked`. -/
def markBlockedM (tris : Array (ℕ × ℕ × ℕ)) (ids : List ℕ) (blocked : Array Bool) :
    TimeM ℕ (Array Bool) :=
  match ids with
  | [] => pure blocked
  | id :: rest => do
    TimeM.tick 1
    let t := tris[id]!
    let b1 := blocked.set! t.1 true
    let b2 := b1.set! t.2.1 true
    let b3 := b2.set! t.2.2 true
    markBlockedM tris rest b3

private theorem array_set!_size {α : Type} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.size_setIfInBounds]

private theorem array_set!_get! {α : Type} [Inhabited α] (a : Array α) (i j : ℕ)
    (_hi : i < a.size) (hj : j < a.size) (v : α) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  rw [getElem!_pos _ j (by rw [array_set!_size]; exact hj)]
  simp only [Array.set!]
  rw [Array.getElem_setIfInBounds (hj := by simp [hj])]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, getElem!_pos a j hj]

private theorem markBlockedM_spec (tris : Array (ℕ × ℕ × ℕ)) (ids : List ℕ) (blocked : Array Bool)
    (hbt : ∀ id ∈ ids, tris[id]!.1 < blocked.size ∧ tris[id]!.2.1 < blocked.size ∧
      tris[id]!.2.2 < blocked.size) :
    (markBlockedM tris ids blocked).time = ids.length ∧
    (markBlockedM tris ids blocked).ret.size = blocked.size ∧
    ∀ u < blocked.size,
      (markBlockedM tris ids blocked).ret[u]! = true ↔
        blocked[u]! = true ∨ ∃ id ∈ ids, triHasVert u tris[id]! := by
  induction ids generalizing blocked with
  | nil =>
    exact ⟨by simp [markBlockedM], by simp [markBlockedM], fun u _ ↦ by simp [markBlockedM]⟩
  | cons id rest ih =>
    have hid := hbt id (List.mem_cons_self ..)
    set t := tris[id]!
    set b1 := blocked.set! t.1 true
    set b2 := b1.set! t.2.1 true
    set b3 := b2.set! t.2.2 true
    have hs1 : b1.size = blocked.size := array_set!_size ..
    have hs2 : b2.size = blocked.size := by rw [array_set!_size, hs1]
    have hs3 : b3.size = blocked.size := by rw [array_set!_size, hs2]
    have hrec := ih b3 (fun j hj ↦ by
      have := hbt j (List.mem_cons_of_mem _ hj); omega)
    simp only [markBlockedM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    have ht_rec := hrec.1
    dsimp only [b3, b2, b1, t] at ht_rec
    refine ⟨by omega, by rw [hrec.2.1, hs3], fun u hu ↦ ?_⟩
    rw [hrec.2.2 u (by omega)]
    have hb3u : b3[u]! = true ↔ blocked[u]! = true ∨ triHasVert u t := by
      simp only [b3, b2, b1]
      rw [array_set!_get! _ t.2.2 u (by rw [hs2]; exact hid.2.2) (by rw [hs2]; exact hu),
        array_set!_get! _ t.2.1 u (by rw [hs1]; exact hid.2.1) (by rw [hs1]; exact hu),
        array_set!_get! _ t.1 u hid.1 hu]
      by_cases h3 : u = t.2.2
      · subst h3; simp [triHasVert_iff]
      · by_cases h2 : u = t.2.1
        · subst h2; simp [h3, triHasVert_iff]
        · by_cases h1 : u = t.1
          · subst h1; simp [h3, h2, triHasVert_iff]
          · simp [h1, h2, h3, triHasVert_iff, Ne.symm]
    rw [hb3u]
    constructor
    · rintro ((h | h) | ⟨j, hj, htv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨id, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, htv⟩
    · rintro (h | ⟨j, hj, htv⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hj with rfl | hrest
        · exact Or.inl (Or.inr htv)
        · exact Or.inr ⟨j, hrest, htv⟩

/-- Greedily select an independent set `I` of interior vertices (`3 ≤ v < N`) of degree `≤ 8` in
`O(N)` ticks, returning `(I, inI)`. -/
def selectIndepSetM (N : ℕ) (tris : Array (ℕ × ℕ × ℕ)) (inc : Array (List ℕ)) :
    TimeM ℕ (List ℕ × Array Bool) := do
  let blocked0 ← mkArrayRepM N false
  let inI0 ← mkArrayRepM N false
  let blocked1 := ((blocked0.set! 0 true).set! 1 true).set! 2 true
  let rec loop : ℕ → List ℕ → Array Bool → Array Bool → TimeM ℕ (List ℕ × Array Bool)
    | 0, accI, inI, _ => pure (accI, inI)
    | k + 1, accI, inI, blocked => do
      TimeM.tick 1
      let v := N - 1 - k
      if v < 3 then
        loop k accI inI blocked
      else if !blocked[v]! && inc[v]!.length ≤ 8 then
        let inI' := inI.set! v true
        let blocked' ← markBlockedM tris inc[v]! (blocked.set! v true)
        loop k (v :: accI) inI' blocked'
      else
        loop k accI inI blocked
  loop N [] inI0 blocked1

/-- Euler counting + greedy independent-set lower bound: on any valid triangulation with
`P.active = List.range N` (`N = P.verts.size`), `selectIndepSetM` runs in `≤ 11 * N` ticks and
selects an independent set `I` of interior vertices of degree `≤ 8` satisfying
`50 * I.length ≥ N - 3`. -/
theorem selectIndepSetM_spec {P : PlanarTri} (hP : P.Valid)
    (hact : P.active = List.range P.verts.size)
    {inc : Array (List ℕ)}
    (hinc_nd : ∀ v < P.verts.size, inc[v]!.Nodup)
    (hinc_iff : ∀ v < P.verts.size, ∀ id,
      id ∈ inc[v]! ↔ id < P.tris.size ∧ triHasVert v P.tris[id]!) :
    let res := (selectIndepSetM P.verts.size P.tris inc).ret
    let I := res.1
    let inI := res.2
    (selectIndepSetM P.verts.size P.tris inc).time ≤ 11 * P.verts.size ∧
    I.Nodup ∧
    inI.size = P.verts.size ∧
    (∀ v < P.verts.size, inI[v]! = true ↔ v ∈ I) ∧
    (∀ w ∈ I, w ∈ P.active ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ≠ 2 ∧ inc[w]!.length ≤ 8) ∧
    (∀ w₁ ∈ I, ∀ w₂ ∈ I, w₁ ≠ w₂ →
      ∀ id < P.tris.size, ¬ (triHasVert w₁ P.tris[id]! ∧ triHasVert w₂ P.tris[id]!)) ∧
    P.verts.size - 3 ≤ 50 * I.length := by
  set N := P.verts.size
  have hN3 : 3 ≤ N := hP.1
  have htv_lt : ∀ id < P.tris.size,
      P.tris[id]!.1 < N ∧ P.tris[id]!.2.1 < N ∧ P.tris[id]!.2.2 < N := by
    intro id hid
    have h := hP.2.2.2.2.2.2.2.2.2.1 id hid
    exact ⟨hP.2.2.2.1 _ h.1, hP.2.2.2.1 _ h.2.1, hP.2.2.2.1 _ h.2.2.1⟩
  -- Loop invariant for `selectIndepSetM.loop`:
  have hloop : ∀ (k : ℕ) (hk : k ≤ N) (accI : List ℕ) (inI blocked : Array Bool),
      accI.Nodup →
      inI.size = N → blocked.size = N →
      (∀ w ∈ accI, 3 ≤ w ∧ w < N - k ∧ inc[w]!.length ≤ 8) →
      (∀ v < N, inI[v]! = true ↔ v ∈ accI) →
      (∀ w₁ ∈ accI, ∀ w₂ ∈ accI, w₁ ≠ w₂ →
        ∀ id < P.tris.size, ¬ (triHasVert w₁ P.tris[id]! ∧ triHasVert w₂ P.tris[id]!)) →
      (∀ u < N, blocked[u]! = true ↔
        u < 3 ∨ ∃ w ∈ accI, u = w ∨ ∃ id ∈ inc[w]!, triHasVert u P.tris[id]!) →
      (∀ u, 3 ≤ u → u < N - k → inc[u]!.length ≤ 8 → blocked[u]! = true) →
      let res := (selectIndepSetM.loop N P.tris inc k accI inI blocked).ret
      (selectIndepSetM.loop N P.tris inc k accI inI blocked).time ≤ 9 * k ∧
      res.1.Nodup ∧
      res.2.size = N ∧
      (∀ v < N, res.2[v]! = true ↔ v ∈ res.1) ∧
      (∀ w ∈ res.1, 3 ≤ w ∧ w < N ∧ inc[w]!.length ≤ 8) ∧
      (∀ w₁ ∈ res.1, ∀ w₂ ∈ res.1, w₁ ≠ w₂ →
        ∀ id < P.tris.size, ¬ (triHasVert w₁ P.tris[id]! ∧ triHasVert w₂ P.tris[id]!)) ∧
      (∀ u, 3 ≤ u → u < N → inc[u]!.length ≤ 8 →
        ∃ w ∈ res.1, u = w ∨ ∃ id ∈ inc[w]!, triHasVert u P.tris[id]!) := by
    intro k; induction k with
    | zero =>
      intro _ accI inI blocked hnd hin hb hw hini hindep hblk hcov
      simp only [selectIndepSetM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hw hcov ⊢
      refine ⟨by omega, hnd, hin, hini, hw, hindep, fun u hu3 huN hdeg ↦ ?_⟩
      have hbu := (hblk u huN).mp (hcov u hu3 huN hdeg)
      rcases hbu with hlt3 | hex
      · omega
      · exact hex
    | succ k ih =>
      intro hk accI inI blocked hnd hin hb hw hini hindep hblk hcov
      set v := N - 1 - k with hv_def
      have hvN : v < N := by omega
      have hsub : N - k = v + 1 := by omega
      simp only [selectIndepSetM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, ← hv_def]
      by_cases hv3 : v < 3
      · simp only [hv3, ↓reduceIte]
        have hrec := ih (by omega) accI inI blocked hnd hin hb
          (fun w hw' ↦ by have := hw w hw'; exact ⟨this.1, by omega, this.2.2⟩)
          hini hindep hblk
          (fun u hu3 hu' hdeg ↦ hcov u hu3 (by omega) hdeg)
        exact ⟨by omega, hrec.2⟩
      · simp only [hv3, ↓reduceIte]
        by_cases hcond : (!blocked[v]! && decide (inc[v]!.length ≤ 8)) = true
        · simp only [hcond, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          have hbv : blocked[v]! = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.1
          have hdegv : inc[v]!.length ≤ 8 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
          have hv_not : v ∉ accI := fun hm ↦ by have := (hw v hm).2.1; omega
          set inI' := inI.set! v true
          set b0 := blocked.set! v true
          have hb0_sz : b0.size = N := by rw [array_set!_size, hb]
          have hm_sp := markBlockedM_spec P.tris inc[v]! b0 (fun id hid ↦ by
            have := ((hinc_iff v hvN id).mp hid).1
            have := htv_lt id this; omega)
          set blocked' := (markBlockedM P.tris inc[v]! b0).ret
          have hblk' : ∀ u < N, blocked'[u]! = true ↔
              u < 3 ∨ ∃ w ∈ v :: accI, u = w ∨ ∃ id ∈ inc[w]!, triHasVert u P.tris[id]! := by
            intro u hu
            rw [hm_sp.2.2 u (by omega)]
            have hb0u : b0[u]! = true ↔ blocked[u]! = true ∨ u = v := by
              simp only [b0]; rw [array_set!_get! blocked v u (by omega) (by omega)]
              by_cases huv : u = v <;> simp [huv]
            rw [hb0u, hblk u hu]
            constructor
            · rintro (((h3 | ⟨w, hw', hwu⟩) | rfl) | ⟨id, hid, htv⟩)
              · exact Or.inl h3
              · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw', hwu⟩
              · exact Or.inr ⟨v, List.mem_cons_self .., Or.inl rfl⟩
              · exact Or.inr ⟨v, List.mem_cons_self .., Or.inr ⟨id, hid, htv⟩⟩
            · rintro (h3 | ⟨w, hw', hwu⟩)
              · exact Or.inl (Or.inl (Or.inl h3))
              · rcases List.mem_cons.mp hw' with rfl | hrest
                · rcases hwu with rfl | ⟨id, hid, htv⟩
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr ⟨id, hid, htv⟩
                · exact Or.inl (Or.inl (Or.inr ⟨w, hrest, hwu⟩))
          have hindep' : ∀ w₁ ∈ v :: accI, ∀ w₂ ∈ v :: accI, w₁ ≠ w₂ →
              ∀ id < P.tris.size, ¬ (triHasVert w₁ P.tris[id]! ∧ triHasVert w₂ P.tris[id]!) := by
            intro w₁ hw₁ w₂ hw₂ hne id hid ⟨ht1, ht2⟩
            have hnot_v_w : ∀ w ∈ accI, ¬ (triHasVert v P.tris[id]! ∧
              triHasVert w P.tris[id]!) := by
              intro w hw' ⟨hv_t, hw_t⟩
              have hwN : w < N := by have := (hw w hw').2.1; omega
              have hid_w : id ∈ inc[w]! := (hinc_iff w hwN id).mpr ⟨hid, hw_t⟩
              have hbt_v : blocked[v]! = true :=
                (hblk v hvN).mpr (Or.inr ⟨w, hw', Or.inr ⟨id, hid_w, hv_t⟩⟩)
              rw [hbv] at hbt_v; exact Bool.false_ne_true hbt_v
            rcases List.mem_cons.mp hw₁ with rfl | h1 <;>
              rcases List.mem_cons.mp hw₂ with rfl | h2
            · exact hne rfl
            · exact hnot_v_w w₂ h2 ⟨ht1, ht2⟩
            · exact hnot_v_w w₁ h1 ⟨ht2, ht1⟩
            · exact hindep w₁ h1 w₂ h2 hne id hid ⟨ht1, ht2⟩
          have hrec := ih (by omega) (v :: accI) inI' blocked'
            (List.nodup_cons.mpr ⟨hv_not, hnd⟩)
            (by rw [array_set!_size, hin]) (by rw [hm_sp.2.1, hb0_sz])
            (fun w hw' ↦ by
              rcases List.mem_cons.mp hw' with rfl | hr
              · exact ⟨by omega, by omega, hdegv⟩
              · have := hw w hr; exact ⟨this.1, by omega, this.2.2⟩)
            (fun u hu ↦ by
              simp only [inI']; rw [array_set!_get! inI v u (by omega) (by omega), List.mem_cons]
              by_cases huv : u = v
              · subst huv; simp
              · simp [huv, hini u hu])
            hindep' hblk'
            (fun u hu3 hu' hdeg ↦ by
              by_cases huv : u = v
              · subst huv; exact (hblk' v hvN).mpr (Or.inr ⟨v, List.mem_cons_self .., Or.inl rfl⟩)
              · have hbu := hcov u hu3 (by omega) hdeg
                have h1 := (hblk u (by omega)).mp hbu
                refine (hblk' u (by omega)).mpr ?_
                rcases h1 with h3 | ⟨w, hw', hwu⟩
                · exact Or.inl h3
                · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw', hwu⟩)
          exact ⟨by omega, hrec.2⟩
        · have hcf : (!blocked[v]! && decide (inc[v]!.length ≤ 8)) = false :=
            Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (by omega) accI inI blocked hnd hin hb
            (fun w hw' ↦ by have := hw w hw'; exact ⟨this.1, by omega, this.2.2⟩)
            hini hindep hblk
            (fun u hu3 hu' hdeg ↦ by
              by_cases huv : u = v
              · subst huv
                by_contra hnb
                have hbf : blocked[v]! = false := Bool.eq_false_iff.mpr hnb
                simp [hbf, hdeg] at hcf
              · exact hcov u hu3 (by omega) hdeg)
          exact ⟨by omega, hrec.2⟩
  -- Run the loop from initial arrays:
  have hmk1 := mkArrayRepM_spec N false
  have hmk2 := mkArrayRepM_spec N false
  set b0 := (mkArrayRepM N false).ret
  set b1 := ((b0.set! 0 true).set! 1 true).set! 2 true
  have hb1_sz : b1.size = N := by
    simp only [b1, array_set!_size]; exact hmk1.2.1
  have hb1_get : ∀ u < N, b1[u]! = true ↔ u < 3 := by
    intro u hu
    have hs0 : b0.size = N := hmk1.2.1
    have hs1 : (b0.set! 0 true).size = N := by rw [array_set!_size, hs0]
    have hs2 : ((b0.set! 0 true).set! 1 true).size = N := by rw [array_set!_size, hs1]
    simp only [b1]
    rw [array_set!_get! _ 2 u (by omega) (by omega),
      array_set!_get! _ 1 u (by omega) (by omega),
      array_set!_get! _ 0 u (by omega) (by omega), hmk1.2.2 u hu]
    by_cases h2 : u = 2
    · subst h2; simp
    · by_cases h1 : u = 1
      · subst h1; simp
      · by_cases h0 : u = 0
        · subst h0; simp
        · simp only [h2, h1, h0, ↓reduceIte, Bool.false_eq_true, false_iff]; omega
  have hres := hloop N le_rfl [] (mkArrayRepM N false).ret b1 List.nodup_nil hmk2.2.1 hb1_sz
    (fun _ h ↦ by simp at h)
    (fun v hv ↦ by rw [hmk2.2.2 v hv]; simp)
    (fun _ h ↦ by simp at h)
    (fun u hu ↦ by simp [hb1_get u hu])
    (fun _ _ h ↦ by omega)
  simp only [selectIndepSetM, TimeM.time_bind, TimeM.ret_bind]
  set I := (selectIndepSetM.loop N P.tris inc N [] (mkArrayRepM N false).ret b1).ret.1
  set inI := (selectIndepSetM.loop N P.tris inc N [] (mkArrayRepM N false).ret b1).ret.2
  have hres_t := hres.1
  dsimp only [b1, b0] at hres_t
  refine ⟨by omega, hres.2.1, hres.2.2.1, hres.2.2.2.1,
    fun w hw ↦ by
      have h := hres.2.2.2.2.1 w hw
      exact ⟨by rw [hact, List.mem_range]; exact h.2.1, by omega, by omega, by omega, h.2.2⟩,
    hres.2.2.2.2.2.1, ?_⟩
  -- Euler counting proof of `N - 3 ≤ 50 * I.length`:
  -- Step 1: `∑_{v < N} inc[v]!.length = 3 * P.tris.size = 6 * N - 15`.
  have hsum_deg : ((List.range N).map fun v ↦ inc[v]!.length).sum = 3 * P.tris.size := by
    have hcnt_v : ∀ v < N, inc[v]!.length =
        ((List.range P.tris.size).map fun id ↦
          if triHasVertBool v P.tris[id]! then 1 else 0).sum := by
      intro v hv
      have hpm : inc[v]!.Perm
          ((List.range P.tris.size).filter fun id ↦ triHasVertBool v P.tris[id]!) :=
        (List.perm_ext_iff_of_nodup (hinc_nd v hv) (List.nodup_range.filter _)).mpr fun id ↦ by
          rw [hinc_iff v hv id, List.mem_filter, List.mem_range, triHasVertBool_eq_true]
      rw [hpm.length_eq]
      have hflt : ∀ (L : List ℕ) (p : ℕ → Bool),
          (L.filter p).length = (L.map fun x ↦ if p x then 1 else 0).sum := by
        intro L p; induction L with
        | nil => rfl
        | cons x xs ih =>
          cases hx : p x <;> simp [hx, ih, Nat.add_comm]
      exact hflt _ _
    have hswap : ∀ (A B : List ℕ) (f : ℕ → ℕ → ℕ),
        (A.map fun a ↦ (B.map fun b ↦ f a b).sum).sum =
        (B.map fun b ↦ (A.map fun a ↦ f a b).sum).sum := by
      intro A B f
      induction A with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih
        induction B with
        | nil => simp
        | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
    calc ((List.range N).map fun v ↦ inc[v]!.length).sum
        = ((List.range N).map fun v ↦
            ((List.range P.tris.size).map fun id ↦
              if triHasVertBool v P.tris[id]! then 1 else 0).sum).sum := by
          congr 1; apply List.map_congr_left
          intro v hv; exact hcnt_v v (List.mem_range.mp hv)
      _ = ((List.range P.tris.size).map fun id ↦
            ((List.range N).map fun v ↦
              if triHasVertBool v P.tris[id]! then 1 else 0).sum).sum := hswap ..
      _ = ((List.range P.tris.size).map fun _ ↦ 3).sum := by
          congr 1; apply List.map_congr_left
          intro id hid
          have hid' := List.mem_range.mp hid
          have hti := hP.2.2.2.2.2.2.2.2.2.1 id hid'
          have hflt : ∀ (L : List ℕ) (p : ℕ → Bool),
              (L.map fun x ↦ if p x then 1 else 0).sum = (L.filter p).length := by
            intro L p; induction L with
            | nil => rfl
            | cons x xs ih =>
              cases hx : p x <;> simp [hx, ih, Nat.add_comm]
          rw [hflt]
          have hpm3 : ((List.range N).filter fun v ↦ triHasVertBool v P.tris[id]!).Perm
              [P.tris[id]!.1, P.tris[id]!.2.1, P.tris[id]!.2.2] := by
            have hnd3 : ([P.tris[id]!.1, P.tris[id]!.2.1, P.tris[id]!.2.2] : List ℕ).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_false_eq_true, List.nodup_nil, and_true]
              exact ⟨fun h ↦ h.elim hti.2.2.2.1 (fun h' ↦ hti.2.2.2.2.2.1 h'.symm),
                hti.2.2.2.2.1⟩
            refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd3).mpr fun v ↦ ?_
            rw [List.mem_filter, List.mem_range, triHasVertBool_eq_true]
            simp only [triHasVert_iff, List.mem_cons, List.not_mem_nil, or_false]
            have hlt := htv_lt id hid'
            constructor
            · rintro ⟨_, h | h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm);
                exact Or.inr (Or.inr h.symm)]
            · rintro (rfl | rfl | rfl)
              · exact ⟨hlt.1, Or.inl rfl⟩
              · exact ⟨hlt.2.1, Or.inr (Or.inl rfl)⟩
              · exact ⟨hlt.2.2, Or.inr (Or.inr rfl)⟩
          rw [hpm3.length_eq]; rfl
      _ = 3 * P.tris.size := by
          have hconst : ∀ (xs : List ℕ), (xs.map fun _ ↦ 3).sum = 3 * xs.length := by
            intro xs; induction xs with
            | nil => simp
            | cons _ rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
          rw [hconst, List.length_range]
  have heuler : P.tris.size = 2 * N - 5 := by
    have := hP.2.2.2.2.2.2.2.2.1; rw [hact, List.length_range] at this; exact this
  -- Step 2: Every vertex `v < 3` has `deg ≥ 1`, and every interior vertex `3 ≤ v < N` has `deg ≥ 3`
  -- (by `valid_starRing_of_interior`!).
  have hdeg_out : ∀ v < 3, 1 ≤ inc[v]!.length := by
    intro v hv
    have hv_act : v ∈ P.active := by rw [hact, List.mem_range]; omega
    obtain ⟨id, hid, hvt⟩ := hP.2.2.2.2.2.2.2.1 v hv_act
    have hmem : id ∈ inc[v]! := (hinc_iff v (by omega) id).mpr ⟨hid, hvt⟩
    exact List.length_pos_of_mem hmem
  have hdeg_int : ∀ v, 3 ≤ v → v < N → 3 ≤ inc[v]!.length := by
    intro v hv3 hvN
    have hv_act : v ∈ P.active := by rw [hact, List.mem_range]; exact hvN
    obtain ⟨ring, hrlen, hr3, _⟩ := valid_starRing_of_interior hP hv_act
      (by omega) (by omega) (by omega) (hinc_nd v hvN) (hinc_iff v hvN)
    omega
  -- Split interior vertices `[3, N)` into low-degree `L` (`deg ≤ 8`) and high-degree `H` (`deg ≥
  -- 9`):
  set ints := (List.range N).filter fun v ↦ decide (3 ≤ v)
  set L := ints.filter fun v ↦ decide (inc[v]!.length ≤ 8)
  set H := ints.filter fun v ↦ !decide (inc[v]!.length ≤ 8)
  have hints_len : ints.length = N - 3 := by
    have hpm : (List.range N).Perm ([0, 1, 2] ++ ints) := by
      have hnd3 : ([0, 1, 2] ++ ints).Nodup := by
        rw [List.nodup_append]
        refine ⟨by decide, List.nodup_range.filter _, fun a ha b hb heq ↦ ?_⟩
        subst heq
        simp only [ints, List.mem_filter, decide_eq_true_eq] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
      refine (List.perm_ext_iff_of_nodup List.nodup_range hnd3).mpr fun v ↦ ?_
      simp only [ints, List.mem_range, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_filter, decide_eq_true_eq]
      omega
    have := hpm.length_eq; simp at this; omega
  have hpm_LH : ints.Perm (L ++ H) := by
    have hnd : (L ++ H).Nodup := by
      rw [List.nodup_append]
      refine ⟨(List.nodup_range.filter _).filter _, (List.nodup_range.filter _).filter _,
        fun a ha b hb heq ↦ ?_⟩
      subst heq; simp only [L, H, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at ha hb
      exact hb.2 ha.2
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).mpr fun v ↦ ?_
    simp only [L, H, ints, List.mem_append, List.mem_filter, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  have hLH : L.length + H.length = N - 3 := by
    have := hpm_LH.length_eq; rw [List.length_append] at this; omega
  -- Lower bound `((List.range N).map (inc[·]!.length)).sum ≥ 3 + 3 * L.length + 9 * H.length`:
  have hsum_lb : 3 + 3 * L.length + 9 * H.length ≤
    ((List.range N).map fun v ↦ inc[v]!.length).sum := by
    have hpm_all : (List.range N).Perm ([0, 1, 2] ++ (L ++ H)) := by
      have hpm1 : (List.range N).Perm ([0, 1, 2] ++ ints) := by
        have hnd3 : ([0, 1, 2] ++ ints).Nodup := by
          rw [List.nodup_append]
          refine ⟨by decide, List.nodup_range.filter _, fun a ha b hb heq ↦ ?_⟩
          subst heq
          simp only [ints, List.mem_filter, decide_eq_true_eq] at hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          omega
        refine (List.perm_ext_iff_of_nodup List.nodup_range hnd3).mpr fun v ↦ ?_
        simp only [ints, List.mem_range, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_filter, decide_eq_true_eq]
        omega
      exact hpm1.trans (List.Perm.append_left _ hpm_LH)
    have hperm_sum : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.sum = l₂.sum := by
      intro l₁ l₂ hp; induction hp with
      | nil => rfl
      | cons _ _ ih => simp only [List.sum_cons, ih]
      | swap _ _ _ => simp only [List.sum_cons]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    rw [hperm_sum (hpm_all.map _), List.map_append, List.sum_append, List.map_append,
      List.sum_append]
    have h012 : 3 ≤ (([0, 1, 2] : List ℕ).map fun v ↦ inc[v]!.length).sum := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := hdeg_out 0 (by omega); have := hdeg_out 1 (by omega); have := hdeg_out 2 (by omega)
      omega
    have hlb_fn : ∀ (xs : List ℕ) (c : ℕ), (∀ v ∈ xs, c ≤ inc[v]!.length) →
        c * xs.length ≤ (xs.map fun v ↦ inc[v]!.length).sum := by
      intro xs c
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hall
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hx := hall x (List.mem_cons_self ..)
        have hr := ih fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)
        rw [Nat.mul_add, Nat.mul_one]; omega
    have hL_lb := hlb_fn L 3 (fun v hv ↦ by
      simp only [L, ints, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
      exact hdeg_int v hv.1.2 hv.1.1)
    have hH_lb := hlb_fn H 9 (fun v hv ↦ by
      simp only [H, ints, List.mem_filter, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not] at hv
      omega)
    omega
  -- Therefore `N - 3 ≤ 2 * L.length`!
  have h2L : N - 3 ≤ 2 * L.length := by omega
  -- Step 3: Every `u ∈ L` belongs to `B := I.flatMap fun w ↦ w :: inc[w]!.flatMap fun id ↦ [t.1,
  -- t.2.1, t.2.2]`,
  -- whose length is `≤ 25 * I.length`!
  set B : List ℕ := I.flatMap fun w ↦
    w :: inc[w]!.flatMap fun id ↦ [P.tris[id]!.1, P.tris[id]!.2.1, P.tris[id]!.2.2]
  have hL_sub_B : ∀ u ∈ L, u ∈ B := by
    intro u hu
    simp only [L, ints, List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
    obtain ⟨w, hwI, hwu⟩ := hres.2.2.2.2.2.2 u hu.1.2 hu.1.1 hu.2
    refine List.mem_flatMap.mpr ⟨w, hwI, ?_⟩
    rcases hwu with rfl | ⟨id, hid, htv⟩
    · exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨id, hid, ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases htv with h | h | h <;> [exact Or.inl h.symm; exact Or.inr (Or.inl h.symm);
        exact Or.inr (Or.inr h.symm)]
  have hB_len : B.length ≤ 25 * I.length := by
    have hfm : ∀ (W : List ℕ), (∀ w ∈ W, inc[w]!.length ≤ 8) →
        (W.flatMap fun w ↦
          w :: inc[w]!.flatMap fun id ↦ [P.tris[id]!.1, P.tris[id]!.2.1, P.tris[id]!.2.2]).length ≤
        25 * W.length := by
      intro W; induction W with
      | nil => intro _; simp
      | cons w ws ih =>
        intro hall
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hw8 := hall w (List.mem_cons_self ..)
        have h3 : (inc[w]!.flatMap fun id ↦
            [P.tris[id]!.1, P.tris[id]!.2.1, P.tris[id]!.2.2]).length = 3 * inc[w]!.length := by
          clear ih hall hw8
          induction inc[w]! with
          | nil => rfl
          | cons _ rs ihr => simp [List.flatMap_cons, ihr]; omega
        have hr := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        omega
    exact hfm I fun w hw ↦ (hres.2.2.2.2.1 w hw).2.2
  have hL_le_B : L.length ≤ B.length := by
    have hL_nd : L.Nodup := (List.nodup_range.filter _).filter _
    have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nd
    have h2 : L.toFinset ⊆ B.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (hL_sub_B x (List.mem_toFinset.mp hx))
    have h3 : L.toFinset.card ≤ B.toFinset.card := Finset.card_le_card h2
    have h4 : B.toFinset.card ≤ B.length := List.toFinset_card_le B
    omega
  omega

/-- Extract directed arcs `((rotTriTo w tris[id]!).2.1, (rotTriTo w tris[id]!).2.2)` in
`|incIds|` ticks. -/
def mapArcsM (tris : Array (ℕ × ℕ × ℕ)) (w : ℕ) (incIds : List ℕ) : TimeM ℕ (List (ℕ × ℕ)) :=
  match incIds with
  | [] => pure []
  | id :: rest => do
    TimeM.tick 1
    let tr := rotTriTo w tris[id]!
    let rs ← mapArcsM tris w rest
    pure ((tr.2.1, tr.2.2) :: rs)

private theorem mapArcsM_spec (tris : Array (ℕ × ℕ × ℕ)) (w : ℕ) (incIds : List ℕ) :
    (mapArcsM tris w incIds).time = incIds.length ∧
    (mapArcsM tris w incIds).ret =
      incIds.map fun id ↦ ((rotTriTo w tris[id]!).2.1, (rotTriTo w tris[id]!).2.2) := by
  induction incIds with
  | nil => simp [mapArcsM]
  | cons id rest ih =>
    simp only [mapArcsM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_pure, List.length_cons, List.map_cons, ih.1, ih.2]
    exact ⟨by omega, trivial⟩

/-- Find the successor of `cur` in a list of directed arcs in `≤ arcs.length` ticks. -/
def findNextArcM (arcs : List (ℕ × ℕ)) (cur : ℕ) : TimeM ℕ ℕ :=
  match arcs with
  | [] => pure 0
  | (a, b) :: rest => do
    TimeM.tick 1
    if a == cur then pure b else findNextArcM rest cur

private theorem findNextArcM_spec (arcs : List (ℕ × ℕ)) (cur nxt : ℕ)
    (hmem : (cur, nxt) ∈ arcs) (huniq : ∀ b, (cur, b) ∈ arcs → b = nxt) :
    (findNextArcM arcs cur).time ≤ arcs.length ∧
    (findNextArcM arcs cur).ret = nxt := by
  induction arcs with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [findNextArcM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    by_cases heq : a = cur
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure]
      exact ⟨by omega, huniq b (List.mem_cons_self ..)⟩
    · have hbf : (a == cur) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hmem' : (cur, nxt) ∈ rest := by
        rcases List.mem_cons.mp hmem with h | h
        · exact (heq (congrArg Prod.fst h).symm).elim
        · exact h
      have hrec := ih hmem' (fun b' hb' ↦ huniq b' (List.mem_cons_of_mem _ hb'))
      exact ⟨by omega, hrec.2⟩

/-- Walk `steps` edges around `arcs` starting at `cur`. -/
def walkRingM (arcs : List (ℕ × ℕ)) : ℕ → ℕ → TimeM ℕ (List ℕ)
  | 0, _ => pure []
  | k + 1, cur => do
    let nxt ← findNextArcM arcs cur
    let rest ← walkRingM arcs k nxt
    pure (cur :: rest)

/-- Deterministically reconstruct the cyclic CCW vertex ring around interior vertex `w` from its
incident triangle IDs `incIds` in `≤ |incIds|² + |incIds|` ticks. -/
def reconstructRingM (tris : Array (ℕ × ℕ × ℕ)) (w : ℕ) (incIds : List ℕ) :
    TimeM ℕ (List ℕ) := do
  let arcs ← mapArcsM tris w incIds
  match arcs with
  | [] => pure []
  | (u0, _) :: _ => walkRingM arcs arcs.length u0

private theorem ringDirectedEdges_rotate (ring : List ℕ) (k : ℕ) :
    ringDirectedEdges (ring.rotate k) = (ringDirectedEdges ring).rotate k := by
  have hlen : (ring.rotate k).length = ring.length := List.length_rotate ring k
  apply List.ext_getElem
  · simp [ringDirectedEdges_eq, hlen, List.length_rotate]
  · intro i hi1 hi2
    simp only [ringDirectedEdges_eq, List.length_map, List.length_range, List.length_rotate,
      hlen] at hi1 hi2
    simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range, List.getElem_rotate,
      List.length_map, List.length_range, hlen]
    have hpos : 0 < ring.length := by omega
    have hm1 : (i + k) % ring.length < ring.length := Nat.mod_lt _ hpos
    have hm2 : ((i + 1) % ring.length + k) % ring.length =
      ((i + k) % ring.length + 1) % ring.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    rw [getElem!_pos (ring.rotate k) i (by rw [hlen]; exact hi1),
      getElem!_pos (ring.rotate k) ((i + 1) % ring.length) (by rw [hlen]; exact Nat.mod_lt _ hpos),
      List.getElem_rotate, List.getElem_rotate,
      ← getElem!_pos ring ((i + k) % ring.length) hm1,
      ← getElem!_pos ring (((i + 1) % ring.length + k) % ring.length) (Nat.mod_lt _ hpos), hm2]

/-- Specification of `reconstructRingM`: `O(|incIds|²)` ticks and exact CCW star ring. -/
theorem reconstructRingM_spec {P : PlanarTri} (hP : P.Valid)
    {w : ℕ} (hw : w ∈ P.active) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2)
    {incIds : List ℕ} (hnd_id : incIds.Nodup)
    (hinc_iff : ∀ id, id ∈ incIds ↔ id < P.tris.size ∧ triHasVert w P.tris[id]!) :
    let ring := (reconstructRingM P.tris w incIds).ret
    (reconstructRingM P.tris w incIds).time ≤ incIds.length * incIds.length + incIds.length ∧
    ring.length = incIds.length ∧
    3 ≤ ring.length ∧
    ring.Nodup ∧
    (∀ u ∈ ring, u ∈ P.active ∧ u ≠ w) ∧
    StarRing P.verts[w]! (ring.map fun u ↦ P.verts[u]!) ∧
    (((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!).map fun id ↦
      ((rotTriTo w P.tris[id]!).2.1, (rotTriTo w P.tris[id]!).2.2)).Perm
      (ringDirectedEdges ring) := by
  obtain ⟨ring0, hr0_len, hr0_3, hr0_nd, hr0_act, hr0_sr, hr0_pm⟩ :=
    valid_starRing_of_interior hP hw hw0 hw1 hw2 hnd_id hinc_iff
  have hma := mapArcsM_spec P.tris w incIds
  set arcs := (mapArcsM P.tris w incIds).ret
  have harcs_pm : arcs.Perm (ringDirectedEdges ring0) := by rw [hma.2]; exact hr0_pm
  have harcs_len : arcs.length = ring0.length := by
    rw [harcs_pm.length_eq]; simp [ringDirectedEdges_eq]
  have hstep_arc : ∀ k (hk : k < ring0.length),
      (ring0[k], ring0[(k + 1) % ring0.length]'(Nat.mod_lt _ (by omega))) ∈ arcs ∧
      ∀ b, (ring0[k], b) ∈ arcs → b = ring0[(k + 1) % ring0.length]'(Nat.mod_lt _ (by omega)) := by
    intro k hk
    constructor
    · refine harcs_pm.mem_iff.mpr ?_
      simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range]
      exact ⟨k, hk, by rw [getElem!_pos ring0 k hk,
        getElem!_pos ring0 ((k + 1) % ring0.length) (Nat.mod_lt _ (by omega))]⟩
    · intro b hb
      have hb' := harcs_pm.mem_iff.mp hb
      simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range, Prod.mk.injEq] at hb'
      obtain ⟨j, hj, hj1, hj2⟩ := hb'
      rw [getElem!_pos ring0 j hj] at hj1
      have hjk : j = k := (List.Nodup.getElem_inj_iff hr0_nd).mp hj1
      subst hjk
      rw [← hj2, getElem!_pos ring0 ((j + 1) % ring0.length) (Nat.mod_lt _ (by omega))]
  have hwalk : ∀ (s : ℕ) (k : ℕ) (hk : k < ring0.length),
      (walkRingM arcs s ring0[k]).time ≤ s * arcs.length ∧
      (walkRingM arcs s ring0[k]).ret =
        (List.range s).map fun j ↦ ring0[(k + j) % ring0.length]'(Nat.mod_lt _ (by omega)) := by
    intro s; induction s with
    | zero => intro k _; simp [walkRingM]
    | succ s ih =>
      intro k hk
      have hs := hstep_arc k hk
      have hf := findNextArcM_spec arcs ring0[k]
        (ring0[(k + 1) % ring0.length]'(Nat.mod_lt _ (by omega))) hs.1 hs.2
      have hrec := ih ((k + 1) % ring0.length) (Nat.mod_lt _ (by omega))
      simp only [walkRingM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
        hf.2]
      refine ⟨by nlinarith [hf.1, hrec.1], ?_⟩
      rw [hrec.2]
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_map, List.getElem_range, add_zero,
          Nat.mod_eq_of_lt hk]
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        congr 1; rw [Nat.mod_add_mod]; congr 1; omega
  -- Case split on `arcs` (nonempty since `arcs.length = ring0.length ≥ 3`):
  cases ha_eq : arcs with
  | nil => rw [ha_eq] at harcs_len; simp at harcs_len; omega
  | cons p0 ps =>
    rcases p0 with ⟨u0, v0⟩
    have hp0_mem : (u0, v0) ∈ ringDirectedEdges ring0 :=
      harcs_pm.mem_iff.mp (by rw [ha_eq]; exact List.mem_cons_self ..)
    simp only [ringDirectedEdges_eq, List.mem_map, List.mem_range, Prod.mk.injEq] at hp0_mem
    obtain ⟨k0, hk0, hu0, _⟩ := hp0_mem
    rw [getElem!_pos ring0 k0 hk0] at hu0
    have hw_res := hwalk arcs.length k0 hk0
    have hrot_eq : ((List.range arcs.length).map fun j ↦
        ring0[(k0 + j) % ring0.length]'(Nat.mod_lt _ (by omega))) = ring0.rotate k0 := by
      apply List.ext_getElem (by simp [harcs_len, List.length_rotate])
      intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate]
      congr 1; rw [Nat.add_comm]
    have hcons : (reconstructRingM P.tris w incIds).ret =
        (walkRingM arcs arcs.length u0).ret ∧
        (reconstructRingM P.tris w incIds).time =
        (mapArcsM P.tris w incIds).time + (walkRingM arcs arcs.length u0).time := by
      have hm_eq : (mapArcsM P.tris w incIds).ret = (u0, v0) :: ps := ha_eq
      simp only [reconstructRingM, TimeM.ret_bind, TimeM.time_bind, hm_eq]
      rw [← ha_eq]
      exact ⟨rfl, rfl⟩
    have hring_eq : (reconstructRingM P.tris w incIds).ret = ring0.rotate k0 := by
      rw [hcons.1, ← hu0, hw_res.2, hrot_eq]
    have htime_le : (reconstructRingM P.tris w incIds).time ≤
        incIds.length * incIds.length + incIds.length := by
      rw [hcons.2, hma.1, ← hu0]
      have h1 := hw_res.1
      have hsq : arcs.length * arcs.length = incIds.length * incIds.length := by
        rw [harcs_len, hr0_len]
      omega
    have hflt_pm :
        ((List.range P.tris.size).filter fun id ↦ triHasVertBool w P.tris[id]!).Perm incIds :=
      (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd_id).mpr fun id ↦ by
        rw [List.mem_filter, List.mem_range, triHasVertBool_eq_true, hinc_iff]
    rw [hring_eq]
    refine ⟨htime_le, by rw [List.length_rotate, hr0_len], by rw [List.length_rotate]; exact hr0_3,
      (List.rotate_perm ring0 k0).nodup_iff.mpr hr0_nd,
      fun u hu ↦ hr0_act u (List.mem_rotate.mp hu),
      by rw [List.map_rotate]; exact hr0_sr.rotate k0, ?_⟩
    rw [ringDirectedEdges_rotate]
    exact ((hflt_pm.map _).trans hr0_pm).trans (List.rotate_perm _ k0).symm

/-- Build vertex compaction map `(newVerts, newIdx)` keeping vertices `v < N` with `!inI[v]!`. -/
def buildCompactMapM (verts : Array Point2D) (inI : Array Bool) :
    TimeM ℕ (Array Point2D × Array ℕ) := do
  let newIdx0 ← mkArrayRepM verts.size 0
  let rec loop : ℕ → Array Point2D → Array ℕ → TimeM ℕ (Array Point2D × Array ℕ)
    | 0, nVerts, nIdx => pure (nVerts, nIdx)
    | k + 1, nVerts, nIdx => do
      TimeM.tick 1
      let v := verts.size - 1 - k
      if !inI[v]! then
        let pos := nVerts.size
        loop k (nVerts.push verts[v]!) (nIdx.set! v pos)
      else
        loop k nVerts nIdx
  loop verts.size #[] newIdx0

/-- Specification of `buildCompactMapM`: `2 * verts.size` ticks and injective compaction map. -/
theorem buildCompactMapM_spec (verts : Array Point2D) (inI : Array Bool)
    (h012 : 3 ≤ verts.size ∧ inI[0]! = false ∧ inI[1]! = false ∧ inI[2]! = false) :
    let res := (buildCompactMapM verts inI).ret
    let newVerts := res.1
    let newIdx := res.2
    let surv := (List.range verts.size).filter fun v ↦ !inI[v]!
    (buildCompactMapM verts inI).time = 2 * verts.size ∧
    newVerts.size = surv.length ∧
    newIdx.size = verts.size ∧
    newIdx[0]! = 0 ∧ newIdx[1]! = 1 ∧ newIdx[2]! = 2 ∧
    (∀ k (hk : k < surv.length), newVerts[k]! = verts[surv[k]]! ∧ newIdx[surv[k]]! = k) ∧
    (∀ v < verts.size, inI[v]! = false →
      newIdx[v]! < newVerts.size ∧ newVerts[newIdx[v]!]! = verts[v]!) ∧
    (∀ u < verts.size, ∀ v < verts.size, inI[u]! = false → inI[v]! = false →
      newIdx[u]! = newIdx[v]! → u = v) := by
  set N := verts.size
  have hloop : ∀ (k : ℕ) (hk : k ≤ N) (nVerts : Array Point2D) (nIdx : Array ℕ),
      nVerts.size = ((List.range (N - k)).filter fun v ↦ !inI[v]!).length →
      nIdx.size = N →
      (∀ j (hj : j < ((List.range (N - k)).filter fun v ↦ !inI[v]!).length),
        nVerts[j]! = verts[((List.range (N - k)).filter fun v ↦ !inI[v]!)[j]]! ∧
        nIdx[((List.range (N - k)).filter fun v ↦ !inI[v]!)[j]]! = j) →
      let res := (buildCompactMapM.loop verts inI k nVerts nIdx).ret
      let full := (List.range N).filter fun v ↦ !inI[v]!
      (buildCompactMapM.loop verts inI k nVerts nIdx).time = k ∧
      res.1.size = full.length ∧
      res.2.size = N ∧
      ∀ j (hj : j < full.length), res.1[j]! = verts[full[j]]! ∧ res.2[full[j]]! = j := by
    intro k; induction k with
    | zero =>
      intro _ nVerts nIdx hsz hni hinv
      simp only [buildCompactMapM.loop, TimeM.time_pure, TimeM.ret_pure, Nat.sub_zero] at hsz hinv ⊢
      exact ⟨trivial, hsz, hni, hinv⟩
    | succ k ih =>
      intro hk nVerts nIdx hsz hni hinv
      set v := N - 1 - k
      have hvN : v < N := by omega
      have hsub : N - k = v + 1 := by omega
      have hrng : List.range (N - k) = List.range (N - (k + 1)) ++ [v] := by
        rw [show N - k = (N - (k + 1)) + 1 by omega, List.range_succ,
          show N - (k + 1) = v by omega]
      simp only [buildCompactMapM.loop, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
      cases hbv : inI[v]! with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hflt : (List.range (N - k)).filter (fun x ↦ !inI[x]!) =
            ((List.range (N - (k + 1))).filter fun x ↦ !inI[x]!) ++ [v] := by
          rw [hrng, List.filter_append]; simp [hbv]
        set pre := (List.range (N - (k + 1))).filter fun x ↦ !inI[x]!
        have hrec := ih (by omega) (nVerts.push verts[v]!) (nIdx.set! v nVerts.size)
          (by rw [hflt, List.length_append, List.length_singleton, Array.size_push, hsz])
          (by rw [array_set!_size, hni])
          (fun j hj ↦ by
            have hj_len : j < pre.length + 1 := by
              rw [hflt, List.length_append, List.length_singleton] at hj; exact hj
            have hget_f : ((List.range (N - k)).filter fun x ↦ !inI[x]!)[j]'hj =
                (pre ++ [v])[j]! := by
              rw [getElem!_pos _ j (by simpa [List.length_append] using hj_len)]
              congr 1
            by_cases hlt : j < pre.length
            · have hgj : ((List.range (N - k)).filter fun x ↦ !inI[x]!)[j]'hj = pre[j] := by
                rw [hget_f, getElem!_pos _ j (by simpa [List.length_append] using hj_len),
                  List.getElem_append_left hlt]
              have hm : pre[j] ∈ (List.range (N - (k + 1))).filter fun x ↦ !inI[x]! :=
                List.getElem_mem (l := pre) hlt
              rw [List.mem_filter, List.mem_range] at hm
              have hne : pre[j] ≠ v := by omega
              have hltN : pre[j] < N := by omega
              rw [hgj, getElem!_pos _ j (by rw [Array.size_push]; omega),
                Array.getElem_push_lt (by omega), ← getElem!_pos nVerts j (by omega),
                array_set!_get! nIdx v pre[j] (by omega) (by omega), ite_eq_right hne]
              exact hinv j hlt
            · have hj_eq : j = pre.length := by omega
              subst hj_eq
              have hgj : ((List.range (N - k)).filter fun x ↦ !inI[x]!)[pre.length]'hj = v := by
                rw [hget_f, getElem!_pos _ pre.length (by simp),
                  List.getElem_append_right le_rfl]; simp
              have hpush_last : (nVerts.push verts[v]!)[pre.length]! = verts[v]! := by
                rw [← hsz, getElem!_pos _ nVerts.size (by simp), Array.getElem_push_eq]
              rw [hgj, hpush_last,
                array_set!_get! nIdx v v (by omega) (by omega), ite_eq_left rfl, hsz]
              exact ⟨rfl, rfl⟩)
        have ht_rec := hrec.1
        dsimp only [v, N] at ht_rec
        exact ⟨by omega, hrec.2⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hflt : (List.range (N - k)).filter (fun x ↦ !inI[x]!) =
            (List.range (N - (k + 1))).filter fun x ↦ !inI[x]! := by
          rw [hrng, List.filter_append]; simp [hbv]
        have hrec := ih (by omega) nVerts nIdx (by rw [hflt]; exact hsz) hni
          (fun j hj ↦ by
            have hj' : j < ((List.range (N - (k + 1))).filter fun x ↦ !inI[x]!).length := by
              rwa [hflt] at hj
            have h1 := hinv j hj'
            have hge : ((List.range (N - k)).filter fun x ↦ !inI[x]!)[j]'hj =
                ((List.range (N - (k + 1))).filter fun x ↦ !inI[x]!)[j]'hj' := by
              congr 1
            rwa [hge])
        exact ⟨by omega, hrec.2⟩
  have hmk := mkArrayRepM_spec N 0
  have hres := hloop N le_rfl #[] (mkArrayRepM N 0).ret (by simp) hmk.2.1
    (fun _ h ↦ by simp at h)
  simp only [buildCompactMapM, TimeM.time_bind, TimeM.ret_bind]
  set surv := (List.range N).filter fun v ↦ !inI[v]!
  set newVerts := (buildCompactMapM.loop verts inI N #[] (mkArrayRepM N 0).ret).ret.1
  set newIdx := (buildCompactMapM.loop verts inI N #[] (mkArrayRepM N 0).ret).ret.2
  have hsplit : List.range N = [0, 1, 2] ++ (List.range (N - 3)).map (· + 3) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 _
    simp only [List.length_range] at hi1
    by_cases h3 : i < 3
    · rw [List.getElem_range, List.getElem_append_left (by simp; omega)]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    · rw [List.getElem_range, List.getElem_append_right (by simp; omega), List.getElem_map,
        List.getElem_range]; simp; omega
  have hs_eq : surv =
      0 :: 1 :: 2 :: ((List.range (N - 3)).map (· + 3)).filter fun v ↦ !inI[v]! := by
    simp only [surv, hsplit, List.filter_cons, h012.2.1, h012.2.2.1,
      h012.2.2.2, Bool.not_false, ↓reduceIte, List.cons_append, List.nil_append]
  have hsurv_ge3 : 3 ≤ surv.length := by
    have hlen := congrArg List.length hs_eq
    simp only [List.length_cons] at hlen; omega
  have hs0 : surv[0]'(by omega) = 0 := by simp [hs_eq]
  have hs1 : surv[1]'(by omega) = 1 := by simp [hs_eq]
  have hs2 : surv[2]'(by omega) = 2 := by simp [hs_eq]
  have hmem_of : ∀ v < N, inI[v]! = false →
      newIdx[v]! < newVerts.size ∧ newVerts[newIdx[v]!]! = verts[v]! := by
    intro v hv hbf
    have hmem : v ∈ surv := List.mem_filter.mpr ⟨List.mem_range.mpr hv, by simp [hbf]⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨hvk, hik⟩ := hres.2.2.2 k hk
    rw [hik, hres.2.1]; exact ⟨hk, hvk⟩
  have hinj : ∀ u < N, ∀ v < N, inI[u]! = false → inI[v]! = false →
      newIdx[u]! = newIdx[v]! → u = v := by
    intro u hu v hv hbu hbv heq
    have hmu : u ∈ surv := List.mem_filter.mpr ⟨List.mem_range.mpr hu, by simp [hbu]⟩
    have hmv : v ∈ surv := List.mem_filter.mpr ⟨List.mem_range.mpr hv, by simp [hbv]⟩
    obtain ⟨ku, hku, rfl⟩ := List.getElem_of_mem hmu
    obtain ⟨kv, hkv, rfl⟩ := List.getElem_of_mem hmv
    rw [(hres.2.2.2 ku hku).2, (hres.2.2.2 kv hkv).2] at heq
    subst heq; rfl
  have ht_mk := hmk.1
  have ht_res := hres.1
  dsimp only [N] at ht_mk ht_res
  refine ⟨by omega, hres.2.1, hres.2.2.1,
    by have := (hres.2.2.2 0 (by omega)).2; rwa [hs0] at this,
    by have := (hres.2.2.2 1 (by omega)).2; rwa [hs1] at this,
    by have := (hres.2.2.2 2 (by omega)).2; rwa [hs2] at this,
    hres.2.2.2, hmem_of, hinj⟩

end

end Papers.arxiv_2007_08123
