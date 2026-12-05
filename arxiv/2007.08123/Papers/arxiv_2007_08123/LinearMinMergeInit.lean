module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinMergeExtract
import Mathlib.Tactic.Linarith

/-!
# Linear-Time 2-Pass Bucket Sort & Merge Initialization (`buildMergeInitM`)

Builds the strictly rank-ordered singly-linked adjacency lists (`ccwRank` for `P₁`, `cwRank` for
`P₂`) in `O(n)` ticks via a 2-pass bucket sort on top of `extractArcTriM`.

## Main definitions
* `buildAdjListsM`: 2-pass bucket sort into singly-linked adjacency lists.
* `buildMergeInitM`: full `O(n)` initialization of `MergeGraph`, `MergeState`, and `eRoot`.

## Main results
* `buildAdjListsM_spec`, `buildMergeInitM_spec`: `≤ 30 * n` ticks and full invariants.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 3: 2-pass `O(n)` bucket sort into singly-linked adjacency lists -/

private def bucketByDstLoopM (g : MergeGraph) (h : ℕ)
    (byDst1 byDst2 : Array (List ℕ)) : TimeM ℕ (Array (List ℕ) × Array (List ℕ)) := do
  if hh : h < g.src.size then
    TimeM.tick 1
    let d := g.dst[h]!
    if g.isP1[h]! then
      bucketByDstLoopM g (h + 1) (byDst1.set! d (h :: byDst1[d]!)) byDst2
    else
      bucketByDstLoopM g (h + 1) byDst1 (byDst2.set! d (h :: byDst2[d]!))
  else pure (byDst1, byDst2)
termination_by g.src.size - h

private def linkListM (g : MergeGraph) (keep : ℕ → ℕ → Bool) :
    List ℕ → Array (Option ℕ) → Array (Option ℕ) → TimeM ℕ (Array (Option ℕ) × Array (Option ℕ))
  | [], head, next => pure (head, next)
  | h :: hs, head, next => do
      TimeM.tick 1
      let u := g.src[h]!
      let d := g.dst[h]!
      if keep u d then
        linkListM g keep hs (head.set! u (some h)) (next.set! h head[u]!)
      else
        linkListM g keep hs head next

private def linkDownLoopM (g : MergeGraph) (byDst : Array (List ℕ)) (keep : ℕ → ℕ → Bool) :
    ℕ → Array (Option ℕ) → Array (Option ℕ) → TimeM ℕ (Array (Option ℕ) × Array (Option ℕ))
  | 0, head, next => pure (head, next)
  | rem + 1, head, next => do
      TimeM.tick 1
      let (head', next') ← linkListM g keep byDst[rem]! head next
      linkDownLoopM g byDst keep rem head' next'

private def linkUpLoopM (g : MergeGraph) (byDst : Array (List ℕ)) (keep : ℕ → ℕ → Bool)
    (x : ℕ) (head next : Array (Option ℕ)) : TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  if _hx : x < g.n then
    TimeM.tick 1
    let (head', next') ← linkListM g keep byDst[x]! head next
    linkUpLoopM g byDst keep (x + 1) head' next'
  else pure (head, next)
termination_by g.n - x

/-- Build strictly rank-sorted singly-linked adjacency lists for all vertices in `O(n)` ticks. -/
def buildAdjListsM (g : MergeGraph) : TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  let emptyB : Array (List ℕ) := Array.replicate g.n []
  let (byDst1, byDst2) ← bucketByDstLoopM g 0 emptyB emptyB
  let head0 : Array (Option ℕ) := Array.replicate g.n none
  let next0 : Array (Option ℕ) := Array.replicate g.src.size none
  let (head1, next1) ← linkDownLoopM g byDst1 (fun u d ↦ decide (d < u)) g.n head0 next0
  let (head2, next2) ← linkDownLoopM g byDst1 (fun u d ↦ decide (u < d)) g.n head1 next1
  let (head3, next3) ← linkUpLoopM g byDst2 (fun u d ↦ decide (u < d)) 0 head2 next2
  linkUpLoopM g byDst2 (fun u d ↦ decide (d < u)) 0 head3 next3

/-- Full `O(n)` initialization for `mergeConvexHullsM`. -/
def buildMergeInitM (n : ℕ) (orig1 orig2 : Array ℕ) (T1 T2 : ArcTri) :
    TimeM ℕ (MergeGraph × MergeState × ℕ) := do
  let (eRoot, acc1) ← extractArcTriM orig1 true T1 ExtractAcc.empty
  let (_, acc2) ← extractArcTriM orig2 false T2 acc1
  let g : MergeGraph :=
    { n, src := acc2.src, dst := acc2.dst, twin := acc2.twin,
      ascId := acc2.ascId, isP1 := acc2.isP1 }
  let (head, next) ← buildAdjListsM g
  let st : MergeState :=
    { head, next, edgeL := acc2.edgeL, edgeR := acc2.edgeR,
      apex := acc2.apex, leftE := acc2.leftE, rightE := acc2.rightE }
  pure (g, st, eRoot)

/-! ### Section 4: Proofs for `buildAdjListsM` and `buildMergeInitM` -/

private theorem array_set!_getElem!_eq {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp only [Array.set!_eq_setIfInBounds]
  rw [getElem!_pos _ _ (by simp only [Array.size_setIfInBounds]; exact hi),
    Array.getElem_setIfInBounds_self (by simp only [Array.size_setIfInBounds]; exact hi)]

private theorem array_set!_getElem!_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hne : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ _ (by simp only [Array.size_setIfInBounds]; exact hj),
      getElem!_pos a j hj, Array.getElem_setIfInBounds_ne hj hne]
  · rw [getElem!_neg _ _ (by simp only [Array.size_setIfInBounds]; exact hj),
      getElem!_neg a j hj]

private theorem bucketByDstLoopM_spec (g : MergeGraph)
    (hdst : ∀ h < g.src.size, g.dst[h]! < g.n) :
    ∀ (m h : ℕ) (_hm : g.src.size - h = m) (_hh : h ≤ g.src.size)
      (b1 b2 : Array (List ℕ)),
      b1.size = g.n → b2.size = g.n →
      (∀ d < g.n, ∀ x ∈ b1[d]!, x < h ∧ g.dst[x]! = d ∧ g.isP1[x]! = true) →
      (∀ d < g.n, ∀ x ∈ b2[d]!, x < h ∧ g.dst[x]! = d ∧ g.isP1[x]! = false) →
      (∀ d < g.n, b1[d]!.Nodup ∧ b2[d]!.Nodup) →
      (∀ x < h, (g.isP1[x]! = true → x ∈ b1[g.dst[x]!]!) ∧
        (g.isP1[x]! = false → x ∈ b2[g.dst[x]!]!)) →
      let r := (bucketByDstLoopM g h b1 b2).ret
      (bucketByDstLoopM g h b1 b2).time = m ∧
      r.1.size = g.n ∧ r.2.size = g.n ∧
      (∀ d < g.n, (∀ x ∈ r.1[d]!, x < g.src.size ∧ g.dst[x]! = d ∧ g.isP1[x]! = true) ∧
        (∀ x ∈ r.2[d]!, x < g.src.size ∧ g.dst[x]! = d ∧ g.isP1[x]! = false) ∧
        r.1[d]!.Nodup ∧ r.2[d]!.Nodup) ∧
      (∀ x < g.src.size, (g.isP1[x]! = true → x ∈ r.1[g.dst[x]!]!) ∧
        (g.isP1[x]! = false → x ∈ r.2[g.dst[x]!]!)) := by
  intro m
  induction m with
  | zero =>
    intro h hm hh b1 b2 hs1 hs2 h1 h2 hnd hcov
    have heq : h = g.src.size := by omega
    subst heq
    rw [bucketByDstLoopM]; simp only [lt_irrefl, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, hs1, hs2, fun d hd ↦ ⟨h1 d hd, h2 d hd, (hnd d hd).1, (hnd d hd).2⟩, hcov⟩
  | succ m ih =>
    intro h hm hh b1 b2 hs1 hs2 h1 h2 hnd hcov
    have hlt : h < g.src.size := by omega
    have hdh : g.dst[h]! < g.n := hdst h hlt
    rw [bucketByDstLoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    cases hp : g.isP1[h]! with
    | true =>
      simp only [↓reduceIte]
      have hrec := ih (h + 1) (by omega) (by omega)
        (b1.set! g.dst[h]! (h :: b1[g.dst[h]!]!)) b2
        (by simp [Array.size_setIfInBounds, hs1]) hs2
        (fun d hd x hx ↦ by
          by_cases hde : g.dst[h]! = d
          · subst hde
            rw [array_set!_getElem!_eq _ _ _ (by omega)] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨by omega, rfl, hp⟩
            · have := h1 _ hd x hx'; exact ⟨by omega, this.2.1, this.2.2⟩
          · rw [array_set!_getElem!_ne _ _ _ _ hde] at hx
            have := h1 d hd x hx; exact ⟨by omega, this.2.1, this.2.2⟩)
        (fun d hd x hx ↦ by have := h2 d hd x hx; exact ⟨by omega, this.2.1, this.2.2⟩)
        (fun d hd ↦ by
          refine ⟨?_, (hnd d hd).2⟩
          by_cases hde : g.dst[h]! = d
          · subst hde
            rw [array_set!_getElem!_eq _ _ _ (by omega)]
            exact List.nodup_cons.mpr ⟨fun hm ↦ by have := (h1 _ hd h hm).1; omega, (hnd _ hd).1⟩
          · rw [array_set!_getElem!_ne _ _ _ _ hde]; exact (hnd d hd).1)
        (fun x hx ↦ by
          by_cases hxh : x < h
          · refine ⟨fun hpx ↦ ?_, (hcov x hxh).2⟩
            by_cases hde : g.dst[h]! = g.dst[x]!
            · rw [← hde, array_set!_getElem!_eq _ _ _ (by omega)]
              exact List.mem_cons_of_mem _ (by rw [hde]; exact (hcov x hxh).1 hpx)
            · rw [array_set!_getElem!_ne _ _ _ _ hde]; exact (hcov x hxh).1 hpx
          · have hxeq : x = h := by omega
            subst hxeq
            refine ⟨fun _ ↦ ?_, fun hf ↦ by simp [hp] at hf⟩
            rw [array_set!_getElem!_eq _ _ _ (by omega)]; exact List.mem_cons_self ..)
      dsimp only at hrec
      exact ⟨by omega, hrec.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (h + 1) (by omega) (by omega)
        b1 (b2.set! g.dst[h]! (h :: b2[g.dst[h]!]!))
        hs1 (by simp [Array.size_setIfInBounds, hs2])
        (fun d hd x hx ↦ by have := h1 d hd x hx; exact ⟨by omega, this.2.1, this.2.2⟩)
        (fun d hd x hx ↦ by
          by_cases hde : g.dst[h]! = d
          · subst hde
            rw [array_set!_getElem!_eq _ _ _ (by omega)] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨by omega, rfl, hp⟩
            · have := h2 _ hd x hx'; exact ⟨by omega, this.2.1, this.2.2⟩
          · rw [array_set!_getElem!_ne _ _ _ _ hde] at hx
            have := h2 d hd x hx; exact ⟨by omega, this.2.1, this.2.2⟩)
        (fun d hd ↦ by
          refine ⟨(hnd d hd).1, ?_⟩
          by_cases hde : g.dst[h]! = d
          · subst hde
            rw [array_set!_getElem!_eq _ _ _ (by omega)]
            exact List.nodup_cons.mpr ⟨fun hm ↦ by have := (h2 _ hd h hm).1; omega, (hnd _ hd).2⟩
          · rw [array_set!_getElem!_ne _ _ _ _ hde]; exact (hnd d hd).2)
        (fun x hx ↦ by
          by_cases hxh : x < h
          · refine ⟨(hcov x hxh).1, fun hpx ↦ ?_⟩
            by_cases hde : g.dst[h]! = g.dst[x]!
            · rw [← hde, array_set!_getElem!_eq _ _ _ (by omega)]
              exact List.mem_cons_of_mem _ (by rw [hde]; exact (hcov x hxh).2 hpx)
            · rw [array_set!_getElem!_ne _ _ _ _ hde]; exact (hcov x hxh).2 hpx
          · have hxeq : x = h := by omega
            subst hxeq
            refine ⟨fun ht ↦ by simp [hp] at ht, fun _ ↦ ?_⟩
            rw [array_set!_getElem!_eq _ _ _ (by omega)]; exact List.mem_cons_self ..)
      dsimp only at hrec
      exact ⟨by omega, hrec.2⟩

/-- Invariant on the singly-linked lists `(head, next)` during the 4 bucket-sort linking passes:
every linked half-edge satisfies `inSet h`, lists are strictly rank-ordered, and `chainAux` of
vertex `u` contains exactly the linked half-edges with `src = u`. -/
private structure LinkInv (g : MergeGraph) (inSet : ℕ → Prop)
    (head next : Array (Option ℕ)) : Prop where
  head_sz : head.size = g.n
  next_sz : next.size = g.src.size
  head_ok : ∀ u < g.n, ∀ h, head[u]! = some h → h < g.src.size ∧ g.src[h]! = u ∧ inSet h
  next_ok : ∀ h < g.src.size, ∀ h', next[h]! = some h' →
    h' < g.src.size ∧ g.src[h']! = g.src[h]! ∧ inSet h ∧ inSet h' ∧
    rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! < rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!
  chain_iff : ∀ u < g.n, ∀ h, h ∈ chainAux next g.n head[u]! ↔
    h < g.src.size ∧ g.src[h]! = u ∧ inSet h

private theorem LinkInv.prepend {g : MergeGraph} {inSet : ℕ → Prop}
    {head next : Array (Option ℕ)} (hinv : LinkInv g inSet head next)
    {h : ℕ} (hh : h < g.src.size) (hsrc : g.src[h]! < g.n) (hdst : g.dst[h]! < g.n)
    (hne : g.src[h]! ≠ g.dst[h]!)
    (hfresh : ¬ inSet h)
    (hflag : ∀ h', h' < g.src.size → g.src[h']! = g.src[h]! → g.isP1[h']! = g.isP1[h]!)
    (hrank_lt : ∀ h', h' < g.src.size → g.src[h']! = g.src[h]! → inSet h' →
      rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
      rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!)
    (hnext_bnd : ∀ a b : ℕ, next[a]! = some b →
      rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! < g.n) :
    LinkInv g (fun x ↦ x = h ∨ inSet x)
      (head.set! g.src[h]! (some h)) (next.set! h head[g.src[h]!]!) := by
  set u := g.src[h]!
  have hnot_in : ∀ v < g.n, h ∉ chainAux next g.n head[v]! := fun v hv hm ↦
    hfresh ((hinv.chain_iff v hv h).mp hm).2.2
  have hnext_ok' : ∀ a < g.src.size, ∀ b, (next.set! h head[u]!)[a]! = some b →
      b < g.src.size ∧ g.src[b]! = g.src[a]! ∧ (a = h ∨ inSet a) ∧ (b = h ∨ inSet b) ∧
      rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! <
        rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! := by
    intro a ha b hab
    by_cases hah : h = a
    · subst hah
      rw [array_set!_getElem!_eq _ _ _ (by rw [hinv.next_sz]; exact hh)] at hab
      obtain ⟨hb1, hb2, hb3⟩ := hinv.head_ok u hsrc b hab
      exact ⟨hb1, hb2, Or.inl rfl, Or.inr hb3, hrank_lt b hb1 hb2 hb3⟩
    · rw [array_set!_getElem!_ne _ _ _ _ hah] at hab
      obtain ⟨hb1, hb2, ha3, hb3, hrk⟩ := hinv.next_ok a ha b hab
      exact ⟨hb1, hb2, Or.inr ha3, Or.inr hb3, hrk⟩
  have hkey_lt : ∀ a b : ℕ, next[a]! = some b →
      rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! < rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! := by
    intro a b hab
    by_cases ha : a < g.src.size
    · exact (hinv.next_ok a ha b hab).2.2.2.2
    · rw [getElem!_neg _ _ (by rw [hinv.next_sz]; exact ha)] at hab; simp at hab
  refine ⟨by simp [Array.size_setIfInBounds, hinv.head_sz],
    by simp [Array.size_setIfInBounds, hinv.next_sz], ?_, hnext_ok', ?_⟩
  · intro v hv x hx
    by_cases huv : u = v
    · subst huv
      rw [array_set!_getElem!_eq _ _ _ (by rw [hinv.head_sz]; exact hsrc)] at hx
      simp only [Option.some.injEq] at hx; subst hx
      exact ⟨hh, rfl, Or.inl rfl⟩
    · rw [array_set!_getElem!_ne _ _ _ _ huv] at hx
      obtain ⟨hx1, hx2, hx3⟩ := hinv.head_ok v hv x hx
      exact ⟨hx1, hx2, Or.inr hx3⟩
  · intro v hv x
    by_cases huv : u = v
    · subst huv
      rw [array_set!_getElem!_eq _ _ _ (by rw [hinv.head_sz]; exact hsrc)]
      have hgn_pos : 0 < g.n := by omega
      have hch_eq : chainAux (next.set! h head[u]!) g.n (some h) =
          h :: chainAux next g.n head[u]! := by
        have h1 : chainAux (next.set! h head[u]!) g.n (some h) =
            h :: chainAux (next.set! h head[u]!) (g.n - 1) head[u]! := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.n ≠ 0)
          rw [hm]; simp only [chainAux_succ_some, Nat.succ_sub_one]
          rw [array_set!_getElem!_eq _ _ _ (by rw [hinv.next_sz]; exact hh)]
        rw [h1]
        have hnm : h ∉ chainAux next (g.n - 1) head[u]! := by
          intro hm
          apply hnot_in u hsrc
          have hstep_full : ∀ a b : ℕ, next[a]! = some b →
              rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]! <
              rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! := hkey_lt
          cases hhd : head[u]! with
          | none =>
            rw [hhd] at hm
            cases hgn1 : g.n -
              1 <;> simp [chainAux_none, hgn1] at hm
          | some c =>
            rw [hhd] at hm
            have hc_ok := hinv.head_ok u hsrc c hhd
            have hcr : rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! < g.n := by
              simp only [rankOf_eq, ccwRank_mod_eq, cwRank_mod_eq]
              split_ifs <;> exact Nat.mod_lt _ hgn_pos
            have hcr_pos : 1 ≤ rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! := by
              have hlt_h := hrank_lt c hc_ok.1 hc_ok.2.1 hc_ok.2.2; omega
            have heq_f := chainAux_eq_of_strict_key next
              (fun a ↦ rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]!) g.n hstep_full hnext_bnd
              (g.n - 1) (some c) (fun c' hc' ↦ by
                simp only [Option.some.injEq] at hc'; subst hc'; omega)
            rw [show g.n - 1 + 1 = g.n by omega] at heq_f
            rwa [heq_f]
        rw [chainAux_set_of_not_mem next h head[u]! (g.n - 1) head[u]! hnm]
        congr 1
        cases hhd : head[u]! with
        | none => cases hgn : g.n - 1 <;> cases hgn2 : g.n <;> rfl
        | some c =>
          have hc_ok := hinv.head_ok u hsrc c hhd
          have hlt_h := hrank_lt c hc_ok.1 hc_ok.2.1 hc_ok.2.2
          have hrc_lt : rankOf g.n g.isP1[c]! g.src[c]! g.dst[c]! < g.n := by
            simp only [rankOf_eq, ccwRank_mod_eq,
              cwRank_mod_eq]; split_ifs <;> exact Nat.mod_lt _ hgn_pos
          have heq_f := chainAux_eq_of_strict_key next
            (fun a ↦ rankOf g.n g.isP1[a]! g.src[a]! g.dst[a]!) g.n hkey_lt hnext_bnd
            (g.n - 1) (some c) (fun c' hc' ↦ by
              simp only [Option.some.injEq] at hc'; subst hc'; omega)
          rw [show g.n - 1 + 1 = g.n by omega] at heq_f
          exact heq_f.symm
      rw [hch_eq, List.mem_cons, hinv.chain_iff u hsrc x]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hh, rfl, Or.inl rfl⟩
        · exact ⟨h1, h2, Or.inr h3⟩
      · rintro ⟨h1, h2, rfl | h3⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2, h3⟩
    · rw [array_set!_getElem!_ne _ _ _ _ huv,
        chainAux_set_of_not_mem next h head[u]! g.n head[v]! (hnot_in v hv),
        hinv.chain_iff v hv x]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inr h3⟩
      · rintro ⟨h1, h2, rfl | h3⟩
        · exact (huv h2).elim
        · exact ⟨h1, h2, h3⟩

/-- Specification of `linkListM` on a bucket of half-edges all sharing the same destination `d`
and distinct sources `src[h]`. -/
private theorem linkListM_spec (g : MergeGraph) (keep : ℕ → ℕ → Bool)
    (hsrc_bnd : ∀ h < g.src.size, g.src[h]! < g.n)
    (hdst_bnd : ∀ h < g.src.size, g.dst[h]! < g.n)
    (hne_sd : ∀ h < g.src.size, g.src[h]! ≠ g.dst[h]!)
    (hflag : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size → g.src[h₁]! = g.src[h₂]! →
      g.isP1[h₁]! = g.isP1[h₂]!) :
    ∀ (hs : List ℕ) (inSet : ℕ → Prop) (head next : Array (Option ℕ)),
      LinkInv g inSet head next →
      (∀ h ∈ hs, h < g.src.size ∧ (keep g.src[h]! g.dst[h]! = true → ¬ inSet h)) →
      hs.Pairwise (fun a b ↦ g.src[a]! ≠ g.src[b]!) →
      (∀ h ∈ hs, keep g.src[h]! g.dst[h]! = true →
        ∀ h', h' < g.src.size → g.src[h']! = g.src[h]! → inSet h' →
          rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
          rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!) →
      let r := (linkListM g keep hs head next).ret
      (linkListM g keep hs head next).time = hs.length ∧
      LinkInv g (fun x ↦ (x ∈ hs ∧ keep g.src[x]! g.dst[x]! = true) ∨ inSet x) r.1 r.2 := by
  intro hs
  induction hs with
  | nil =>
    intro inSet head next hinv _ _ _
    simp only [linkListM, TimeM.ret_pure, TimeM.time_pure, List.length_nil]
    refine ⟨trivial, ?_⟩
    simpa using hinv
  | cons h tl ih =>
    intro inSet head next hinv hmem hpw hrk
    have hh_ok := hmem h (List.mem_cons_self ..)
    obtain ⟨hpw_h, hpw_tl⟩ := List.pairwise_cons.mp hpw
    simp only [linkListM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases hk : keep g.src[h]! g.dst[h]! with
    | true =>
      simp only [↓reduceIte]
      have hnext_bnd : ∀ a b : ℕ, next[a]! = some b →
          rankOf g.n g.isP1[b]! g.src[b]! g.dst[b]! < g.n := by
        intro a b hab
        have hpos : 0 < g.n := lt_of_le_of_lt (Nat.zero_le _) (hsrc_bnd h hh_ok.1)
        simp only [rankOf_eq, ccwRank_mod_eq, cwRank_mod_eq]; split_ifs <;> exact Nat.mod_lt _ hpos
      have hinv1 := hinv.prepend hh_ok.1 (hsrc_bnd h hh_ok.1) (hdst_bnd h hh_ok.1)
        (hne_sd h hh_ok.1) (hh_ok.2 hk) (fun h' h1 h2 ↦ hflag h' h h1 hh_ok.1 h2)
        (hrk h (List.mem_cons_self ..) hk) hnext_bnd
      have hrec := ih (fun x ↦ x = h ∨ inSet x) (head.set! g.src[h]! (some h))
        (next.set! h head[g.src[h]!]!) hinv1
        (fun x hx ↦ ⟨(hmem x (List.mem_cons_of_mem _ hx)).1, fun hkx ↦ by
          rintro (rfl | hin)
          · exact hpw_h x hx rfl
          · exact (hmem x (List.mem_cons_of_mem _ hx)).2 hkx hin⟩)
        hpw_tl
        (fun x hx hkx h' h'lt h'src h'in ↦ by
          rcases h'in with rfl | h'in
          · exact (hpw_h x hx h'src).elim
          · exact hrk x (List.mem_cons_of_mem _ hx) hkx h' h'lt h'src h'in)
      dsimp only at hrec
      refine ⟨by omega, ?_⟩
      have heq_set : (fun x ↦ (x ∈ tl ∧ keep g.src[x]! g.dst[x]! = true) ∨ (x = h ∨ inSet x)) =
          (fun x ↦ (x ∈ h :: tl ∧ keep g.src[x]! g.dst[x]! = true) ∨ inSet x) := by
        funext x; apply propext
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | rfl | h3)
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inl ⟨Or.inl rfl, hk⟩
          · exact Or.inr h3
        · rintro (⟨rfl | h1, h2⟩ | h3)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr h3)
      rw [← heq_set]; exact hrec.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih inSet head next hinv
        (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hpw_tl
        (fun x hx hkx ↦ hrk x (List.mem_cons_of_mem _ hx) hkx)
      dsimp only at hrec
      refine ⟨by omega, ?_⟩
      have heq_set : (fun x ↦ (x ∈ tl ∧ keep g.src[x]! g.dst[x]! = true) ∨ inSet x) =
          (fun x ↦ (x ∈ h :: tl ∧ keep g.src[x]! g.dst[x]! = true) ∨ inSet x) := by
        funext x; apply propext
        simp only [List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr h3
        · rintro (⟨rfl | h1, h2⟩ | h3)
          · simp [hk] at h2
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h3
      rw [← heq_set]; exact hrec.2

/-- Total length of bucket lists equals total number of half-edges of that color. -/
private theorem sum_bucket_length_le (b : Array (List ℕ)) (m : ℕ) (hnd : ∀ d < b.size, b[d]!.Nodup)
    (hsub : ∀ d < b.size, ∀ x ∈ b[d]!, x < m ∧ ∀ d' < b.size, d' ≠ d → x ∉ b[d']!) :
    ∀ k ≤ b.size, ((List.range k).map (fun d ↦ b[d]!.length)).sum ≤ m := by
  have hflat : ∀ k ≤ b.size,
      (((List.range k).flatMap (fun d ↦ b[d]!)).Nodup ∧
       (∀ x ∈ (List.range k).flatMap (fun d ↦ b[d]!), x < m)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hrec := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine ⟨List.nodup_append.mpr ⟨hrec.1, hnd k (by omega), fun a ha b' hb' heq ↦ ?_⟩,
        fun x hx ↦ ?_⟩
      · subst heq
        obtain ⟨d, hd, hda⟩ := List.mem_flatMap.mp ha
        rw [List.mem_range] at hd
        exact (hsub k (by omega) a hb').2 d (by omega) (by omega) hda
      · rcases List.mem_append.mp hx with h1 | h2
        · exact hrec.2 x h1
        · exact (hsub k (by omega) x h2).1
  intro k hk
  obtain ⟨hndf, hltf⟩ := hflat k hk
  have hlen_eq : ((List.range k).flatMap (fun d ↦ b[d]!)).length =
      ((List.range k).map (fun d ↦ b[d]!.length)).sum := by
    rw [List.length_flatMap]
  rw [← hlen_eq]
  have hle := List.Nodup.length_le_of_subset hndf (l₂ := List.range m)
    (fun x hx ↦ List.mem_range.mpr (hltf x hx))
  simpa using hle

private theorem linkDownLoopM_spec (g : MergeGraph) (byDst : Array (List ℕ))
    (keep : ℕ → ℕ → Bool) (baseSet : ℕ → Prop)
    (hsrc_bnd : ∀ h < g.src.size, g.src[h]! < g.n)
    (hdst_bnd : ∀ h < g.src.size, g.dst[h]! < g.n)
    (hne_sd : ∀ h < g.src.size, g.src[h]! ≠ g.dst[h]!)
    (hflag : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size → g.src[h₁]! = g.src[h₂]! →
      g.isP1[h₁]! = g.isP1[h₂]!)
    (hb_ok : ∀ d < g.n, ∀ h ∈ byDst[d]!, h < g.src.size ∧ g.dst[h]! = d ∧
      (keep g.src[h]! g.dst[h]! = true → ¬ baseSet h))
    (hb_pw : ∀ d < g.n, byDst[d]!.Pairwise (fun a b ↦ g.src[a]! ≠ g.src[b]!))
    (hrk_base : ∀ d < g.n, ∀ h ∈ byDst[d]!, keep g.src[h]! g.dst[h]! = true →
      ∀ h', h' < g.src.size → g.src[h']! = g.src[h]! → baseSet h' →
        rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
        rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!)
    (hrk_step : ∀ d₁ d₂, d₁ < d₂ → d₂ < g.n →
      ∀ h₁ ∈ byDst[d₁]!, ∀ h₂ ∈ byDst[d₂]!,
      keep g.src[h₁]! g.dst[h₁]! = true → keep g.src[h₂]! g.dst[h₂]! = true →
      g.src[h₁]! = g.src[h₂]! →
        rankOf g.n g.isP1[h₁]! g.src[h₁]! g.dst[h₁]! <
        rankOf g.n g.isP1[h₂]! g.src[h₂]! g.dst[h₂]!) :
    ∀ (rem : ℕ) (_hrem : rem ≤ g.n) (head next : Array (Option ℕ)),
      LinkInv g (fun x ↦ baseSet x ∨
        (∃ d, rem ≤ d ∧ d < g.n ∧ x ∈ byDst[d]! ∧ keep g.src[x]! g.dst[x]! = true)) head next →
      let r := (linkDownLoopM g byDst keep rem head next).ret
      (linkDownLoopM g byDst keep rem head next).time =
        rem + ((List.range rem).map (fun d ↦ byDst[d]!.length)).sum ∧
      LinkInv g (fun x ↦ baseSet x ∨
        (∃ d, d < g.n ∧ x ∈ byDst[d]! ∧ keep g.src[x]! g.dst[x]! = true)) r.1 r.2 := by
  intro rem
  induction rem with
  | zero =>
    intro _ head next hinv
    simp only [linkDownLoopM, TimeM.ret_pure, TimeM.time_pure, List.range_zero, List.map_nil,
      List.sum_nil, add_zero]
    refine ⟨trivial, ?_⟩
    simpa using hinv
  | succ rem ih =>
    intro hrem head next hinv
    simp only [linkDownLoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
      List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hl := linkListM_spec g keep hsrc_bnd hdst_bnd hne_sd hflag byDst[rem]!
      (fun x ↦ baseSet x ∨
        (∃ d, rem + 1 ≤ d ∧ d < g.n ∧ x ∈ byDst[d]! ∧ keep g.src[x]! g.dst[x]! = true))
      head next hinv
      (fun h hm ↦ ⟨(hb_ok rem (by omega) h hm).1, fun hkh ↦ by
        rintro (hb | ⟨d, hd1, hd2, hmd, _⟩)
        · exact (hb_ok rem (by omega) h hm).2.2 hkh hb
        · have := (hb_ok rem (by omega) h hm).2.1
          have := (hb_ok d hd2 h hmd).2.1; omega⟩)
      (hb_pw rem (by omega))
      (fun h hm hk h' h'lt h'src h'in ↦ by
        rcases h'in with hb | ⟨d, hd1, hd2, hmd, hkd⟩
        · exact hrk_base rem (by omega) h hm hk h' h'lt h'src hb
        · exact hrk_step rem d (by omega) hd2 h hm h' hmd hk hkd h'src.symm)
    dsimp only at hl
    have heq : (fun x ↦ (x ∈ byDst[rem]! ∧ keep g.src[x]! g.dst[x]! = true) ∨
        (baseSet x ∨ ∃ d, rem + 1 ≤ d ∧ d < g.n ∧ x ∈ byDst[d]! ∧
          keep g.src[x]! g.dst[x]! = true)) =
        (fun x ↦ baseSet x ∨
          ∃ d, rem ≤ d ∧ d < g.n ∧ x ∈ byDst[d]! ∧ keep g.src[x]! g.dst[x]! = true) := by
      funext x; apply propext; constructor
      · rintro (⟨h1, h2⟩ | h3 | ⟨d, hd1, hd2, h4, h5⟩)
        · exact Or.inr ⟨rem, le_rfl, by omega, h1, h2⟩
        · exact Or.inl h3
        · exact Or.inr ⟨d, by omega, hd2, h4, h5⟩
      · rintro (h3 | ⟨d, hd1, hd2, h4, h5⟩)
        · exact Or.inr (Or.inl h3)
        · rcases eq_or_lt_of_le hd1 with rfl | hlt
          · exact Or.inl ⟨h4, h5⟩
          · exact Or.inr (Or.inr ⟨d, by omega, hd2, h4, h5⟩)
    have hinv1 := hl.2; rw [heq] at hinv1
    have hrec := ih (by omega) _ _ hinv1
    dsimp only at hrec
    exact ⟨by omega, hrec.2⟩

private theorem linkUpLoopM_spec (g : MergeGraph) (byDst : Array (List ℕ))
    (keep : ℕ → ℕ → Bool) (baseSet : ℕ → Prop)
    (hsrc_bnd : ∀ h < g.src.size, g.src[h]! < g.n)
    (hdst_bnd : ∀ h < g.src.size, g.dst[h]! < g.n)
    (hne_sd : ∀ h < g.src.size, g.src[h]! ≠ g.dst[h]!)
    (hflag : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size → g.src[h₁]! = g.src[h₂]! →
      g.isP1[h₁]! = g.isP1[h₂]!)
    (hb_ok : ∀ d < g.n, ∀ h ∈ byDst[d]!, h < g.src.size ∧ g.dst[h]! = d ∧
      (keep g.src[h]! g.dst[h]! = true → ¬ baseSet h))
    (hb_pw : ∀ d < g.n, byDst[d]!.Pairwise (fun a b ↦ g.src[a]! ≠ g.src[b]!))
    (hrk_base : ∀ d < g.n, ∀ h ∈ byDst[d]!, keep g.src[h]! g.dst[h]! = true →
      ∀ h', h' < g.src.size → g.src[h']! = g.src[h]! → baseSet h' →
        rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
        rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!)
    (hrk_step : ∀ d₁ d₂, d₁ < d₂ → d₂ < g.n →
      ∀ h₁ ∈ byDst[d₁]!, ∀ h₂ ∈ byDst[d₂]!,
      keep g.src[h₁]! g.dst[h₁]! = true → keep g.src[h₂]! g.dst[h₂]! = true →
      g.src[h₁]! = g.src[h₂]! →
        rankOf g.n g.isP1[h₂]! g.src[h₂]! g.dst[h₂]! <
        rankOf g.n g.isP1[h₁]! g.src[h₁]! g.dst[h₁]!) :
    ∀ (m x : ℕ) (_hm : g.n - x = m) (_hx : x ≤ g.n) (head next : Array (Option ℕ)),
      LinkInv g (fun z ↦ baseSet z ∨
        (∃ d < x, z ∈ byDst[d]! ∧ keep g.src[z]! g.dst[z]! = true)) head next →
      let r := (linkUpLoopM g byDst keep x head next).ret
      (linkUpLoopM g byDst keep x head next).time =
        m + (((List.range g.n).drop x).map (fun d ↦ byDst[d]!.length)).sum ∧
      LinkInv g (fun z ↦ baseSet z ∨
        (∃ d < g.n, z ∈ byDst[d]! ∧ keep g.src[z]! g.dst[z]! = true)) r.1 r.2 := by
  intro m
  induction m with
  | zero =>
    intro x hm hx head next hinv
    have heq : x = g.n := by omega
    subst heq
    rw [linkUpLoopM]; simp only [lt_irrefl, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    have hdrop : (List.range g.n).drop g.n = [] := List.drop_eq_nil_of_le (by simp)
    rw [hdrop]; simp only [List.map_nil, List.sum_nil, add_zero]
    exact ⟨trivial, hinv⟩
  | succ m ih =>
    intro x hm hx head next hinv
    have hlt : x < g.n := by omega
    rw [linkUpLoopM]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hdrop : (List.range g.n).drop x = x :: (List.range g.n).drop (x + 1) := by
      have h1 : x < (List.range g.n).length := by simp [hlt]
      rw [← List.cons_getElem_drop_succ (h := h1)]; simp
    rw [hdrop, List.map_cons, List.sum_cons]
    have hl := linkListM_spec g keep hsrc_bnd hdst_bnd hne_sd hflag byDst[x]!
      (fun z ↦ baseSet z ∨ (∃ d < x, z ∈ byDst[d]! ∧ keep g.src[z]! g.dst[z]! = true))
      head next hinv
      (fun h hm ↦ ⟨(hb_ok x hlt h hm).1, fun hkh ↦ by
        rintro (hb | ⟨d, hd, hmd, _⟩)
        · exact (hb_ok x hlt h hm).2.2 hkh hb
        · have := (hb_ok x hlt h hm).2.1
          have := (hb_ok d (by omega) h hmd).2.1; omega⟩)
      (hb_pw x hlt)
      (fun h hm hk h' h'lt h'src h'in ↦ by
        rcases h'in with hb | ⟨d, hd, hmd, hkd⟩
        · exact hrk_base x hlt h hm hk h' h'lt h'src hb
        · exact hrk_step d x hd hlt h' hmd h hm hkd hk h'src)
    dsimp only at hl
    have heq : (fun z ↦ (z ∈ byDst[x]! ∧ keep g.src[z]! g.dst[z]! = true) ∨
        (baseSet z ∨ ∃ d < x, z ∈ byDst[d]! ∧ keep g.src[z]! g.dst[z]! = true)) =
        (fun z ↦ baseSet z ∨ ∃ d < x + 1, z ∈ byDst[d]! ∧ keep g.src[z]! g.dst[z]! = true) := by
      funext z; apply propext; constructor
      · rintro (⟨h1, h2⟩ | h3 | ⟨d, hd, h4, h5⟩)
        · exact Or.inr ⟨x, by omega, h1, h2⟩
        · exact Or.inl h3
        · exact Or.inr ⟨d, by omega, h4, h5⟩
      · rintro (h3 | ⟨d, hd, h4, h5⟩)
        · exact Or.inr (Or.inl h3)
        · by_cases hdx : d = x
          · subst hdx; exact Or.inl ⟨h4, h5⟩
          · exact Or.inr (Or.inr ⟨d, by omega, h4, h5⟩)
    have hinv1 := hl.2; rw [heq] at hinv1
    have hrec := ih (x + 1) (by omega) (by omega) _ _ hinv1
    dsimp only at hrec
    exact ⟨by omega, hrec.2⟩

/-- Specification of `buildAdjListsM`: runs in `≤ 4 * g.n + 5 * g.src.size` ticks and produces
strictly rank-ordered singly-linked lists containing every half-edge `h < g.src.size`. -/
theorem buildAdjListsM_spec (g : MergeGraph)
    (hsrc_bnd : ∀ h < g.src.size, g.src[h]! < g.n)
    (hdst_bnd : ∀ h < g.src.size, g.dst[h]! < g.n)
    (hne_sd : ∀ h < g.src.size, g.src[h]! ≠ g.dst[h]!)
    (hflag : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size → g.src[h₁]! = g.src[h₂]! →
      g.isP1[h₁]! = g.isP1[h₂]!)
    (huniq_sd : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size →
      g.src[h₁]! = g.src[h₂]! → g.dst[h₁]! = g.dst[h₂]! → h₁ = h₂) :
    let r := (buildAdjListsM g).ret
    (buildAdjListsM g).time ≤ 4 * g.n + 5 * g.src.size ∧
    r.1.size = g.n ∧ r.2.size = g.src.size ∧
    (∀ u < g.n, ∀ h, r.1[u]! = some h → h < g.src.size ∧ g.src[h]! = u) ∧
    (∀ h < g.src.size, ∀ h', r.2[h]! = some h' →
      h' < g.src.size ∧ g.src[h']! = g.src[h]! ∧
      rankOf g.n g.isP1[h]! g.src[h]! g.dst[h]! <
        rankOf g.n g.isP1[h']! g.src[h']! g.dst[h']!) ∧
    (∀ u < g.n, ∀ h, h ∈ chainAux r.2 g.n r.1[u]! ↔ h < g.src.size ∧ g.src[h]! = u) := by
  simp only [buildAdjListsM, TimeM.ret_bind, TimeM.time_bind]
  have hb := bucketByDstLoopM_spec g hdst_bnd g.src.size 0 (by omega) (Nat.zero_le _)
    (Array.replicate g.n []) (Array.replicate g.n []) (by simp) (by simp)
    (fun d hd x hx ↦ by simp [hd] at hx) (fun d hd x hx ↦ by simp [hd] at hx)
    (fun d hd ↦ by simp [hd]) (fun _ hx ↦ by omega)
  dsimp only at hb
  set b1 := (bucketByDstLoopM g 0 (Array.replicate g.n []) (Array.replicate g.n [])).ret.1
  set b2 := (bucketByDstLoopM g 0 (Array.replicate g.n []) (Array.replicate g.n [])).ret.2
  have hb1_pw : ∀ d < g.n, b1[d]!.Pairwise (fun a b ↦ g.src[a]! ≠ g.src[b]!) := by
    intro d hd
    have hnd := (hb.2.2.2.1 d hd).2.2.1
    rw [List.nodup_iff_pairwise_ne] at hnd
    have hmem := (hb.2.2.2.1 d hd).1
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne hseq ↦
      hne (huniq_sd x y (hmem x hx).1 (hmem y hy).1 hseq
        ((hmem x hx).2.1.trans (hmem y hy).2.1.symm)))
      hnd
  have hb2_pw : ∀ d < g.n, b2[d]!.Pairwise (fun a b ↦ g.src[a]! ≠ g.src[b]!) := by
    intro d hd
    have hnd := (hb.2.2.2.1 d hd).2.2.2
    rw [List.nodup_iff_pairwise_ne] at hnd
    have hmem := (hb.2.2.2.1 d hd).2.1
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne hseq ↦
      hne (huniq_sd x y (hmem x hx).1 (hmem y hy).1 hseq
        ((hmem x hx).2.1.trans (hmem y hy).2.1.symm)))
      hnd
  have hsum1 : ((List.range g.n).map (fun d ↦ b1[d]!.length)).sum ≤ g.src.size := by
    have := sum_bucket_length_le b1 g.src.size (fun d hd ↦ (hb.2.2.2.1 d (by omega)).2.2.1)
      (fun d hd x hx ↦ ⟨((hb.2.2.2.1 d (by omega)).1 x hx).1, fun d' hd' hne hx' ↦
        hne (((hb.2.2.2.1 d' (by omega)).1 x hx').2.1.symm.trans
          ((hb.2.2.2.1 d (by omega)).1 x hx).2.1)⟩)
      g.n (by omega)
    exact this
  have hsum2 : ((List.range g.n).map (fun d ↦ b2[d]!.length)).sum ≤ g.src.size := by
    have := sum_bucket_length_le b2 g.src.size (fun d hd ↦ (hb.2.2.2.1 d (by omega)).2.2.2)
      (fun d hd x hx ↦ ⟨((hb.2.2.2.1 d (by omega)).2.1 x hx).1, fun d' hd' hne hx' ↦
        hne (((hb.2.2.2.1 d' (by omega)).2.1 x hx').2.1.symm.trans
          ((hb.2.2.2.1 d (by omega)).2.1 x hx).2.1)⟩)
      g.n (by omega)
    exact this
  -- Initial empty `LinkInv`:
  have hinv0 : LinkInv g (fun _ ↦ False) (Array.replicate g.n none)
      (Array.replicate g.src.size none) :=
    { head_sz := by simp
      next_sz := by simp
      head_ok := fun u hu h hh ↦ by simp [hu] at hh
      next_ok := fun h hh h' hh' ↦ by simp [hh] at hh'
      chain_iff := fun u hu h ↦ by
        simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
          hu, ↓reduceIte, Option.getD_some]
        cases g.n <;> simp [chainAux_none] }
  -- Pass 1: `P₁` with `d < u` (`linkDownLoopM` from `g.n` down to `0`):
  have hp1 := linkDownLoopM_spec g b1 (fun u d ↦ decide (d < u)) (fun _ ↦ False)
    hsrc_bnd hdst_bnd hne_sd hflag
    (fun d hd h hm ↦ ⟨((hb.2.2.2.1 d hd).1 h hm).1, ((hb.2.2.2.1 d hd).1 h hm).2.1, fun _ h ↦ h⟩)
    hb1_pw (fun _ _ _ _ _ _ _ _ h ↦ h.elim)
    (fun d₁ d₂ h12 h2n h₁ hm1 h₂ hm2 hk1 hk2 hsrc_eq ↦ by
      have o1 := (hb.2.2.2.1 d₁ (by omega)).1 h₁ hm1
      have o2 := (hb.2.2.2.1 d₂ h2n).1 h₂ hm2
      have hd1 := o1.2.1; have hd2 := o2.2.1
      have hs1 := hsrc_bnd h₁ o1.1; have hds1 := hdst_bnd h₁ o1.1
      have hs2 := hsrc_bnd h₂ o2.1; have hds2 := hdst_bnd h₂ o2.1
      simp only [decide_eq_true_eq] at hk1 hk2
      simp only [rankOf_eq, o1.2.2, o2.2.2, ↓reduceIte]
      rw [ccwRank_eq hs1 hds1, ccwRank_eq hs2 hds2]
      split_ifs <;> omega)
    g.n le_rfl (Array.replicate g.n none) (Array.replicate g.src.size none)
    (by
      have heq : (fun x ↦ False ∨ ∃ d, g.n ≤ d ∧ d < g.n ∧ x ∈ b1[d]! ∧
          decide (g.dst[x]! < g.src[x]!) = true) = (fun _ ↦ False) := by
        funext x; apply propext; simp only [false_or, iff_false]; rintro ⟨d, h1, h2, _⟩; omega
      rw [heq]; exact hinv0)
  dsimp only at hp1
  set s1 := (linkDownLoopM g b1 (fun u d ↦ decide (d < u)) g.n (Array.replicate g.n none)
    (Array.replicate g.src.size none)).ret
  have hS1_eq : (fun x ↦ False ∨ ∃ d, d < g.n ∧ x ∈ b1[d]! ∧
      decide (g.dst[x]! < g.src[x]!) = true) =
      (fun x ↦ x < g.src.size ∧ g.isP1[x]! = true ∧ g.dst[x]! < g.src[x]!) := by
    funext x; apply propext; simp only [false_or, decide_eq_true_eq]
    constructor
    · rintro ⟨d, hd, hmx, hlt⟩; have o := (hb.2.2.2.1 d hd).1 x hmx; exact ⟨o.1, o.2.2, hlt⟩
    · rintro ⟨hx, hp, hlt⟩; exact ⟨g.dst[x]!, hdst_bnd x hx, (hb.2.2.2.2 x hx).1 hp, hlt⟩
  have hinv1 := hp1.2; rw [hS1_eq] at hinv1
  -- Pass 2: `P₁` with `u < d` (`linkDownLoopM`):
  have hp2 := linkDownLoopM_spec g b1 (fun u d ↦ decide (u < d))
    (fun x ↦ x < g.src.size ∧ g.isP1[x]! = true ∧ g.dst[x]! < g.src[x]!)
    hsrc_bnd hdst_bnd hne_sd hflag
    (fun d hd h hm ↦ by
      have o := (hb.2.2.2.1 d hd).1 h hm
      exact ⟨o.1, o.2.1, fun hk ⟨_, _, hlt⟩ ↦ by simp only [decide_eq_true_eq] at hk; omega⟩)
    hb1_pw
    (fun d hd h hm hk h' h'lt h'src h'in ↦ by
      have o := (hb.2.2.2.1 d hd).1 h hm
      simp only [decide_eq_true_eq] at hk
      simp only [rankOf_eq, o.2.2, h'in.2.1, ↓reduceIte]
      rw [ccwRank_eq (hsrc_bnd h o.1) (hdst_bnd h o.1),
        ccwRank_eq (hsrc_bnd h' h'lt) (hdst_bnd h' h'lt)]
      split_ifs <;> omega)
    (fun d₁ d₂ h12 h2n h₁ hm1 h₂ hm2 hk1 hk2 hsrc_eq ↦ by
      have o1 := (hb.2.2.2.1 d₁ (by omega)).1 h₁ hm1
      have o2 := (hb.2.2.2.1 d₂ h2n).1 h₂ hm2
      have hd1 := o1.2.1; have hd2 := o2.2.1
      simp only [decide_eq_true_eq] at hk1 hk2
      simp only [rankOf_eq, o1.2.2, o2.2.2, ↓reduceIte]
      rw [ccwRank_eq (hsrc_bnd h₁ o1.1) (hdst_bnd h₁ o1.1),
        ccwRank_eq (hsrc_bnd h₂ o2.1) (hdst_bnd h₂ o2.1)]
      split_ifs <;> omega)
    g.n le_rfl s1.1 s1.2
    (by
      have heq : (fun x ↦ (x < g.src.size ∧ g.isP1[x]! = true ∧ g.dst[x]! < g.src[x]!) ∨
          ∃ d, g.n ≤ d ∧ d < g.n ∧ x ∈ b1[d]! ∧ decide (g.src[x]! < g.dst[x]!) = true) =
          (fun x ↦ x < g.src.size ∧ g.isP1[x]! = true ∧ g.dst[x]! < g.src[x]!) := by
        funext x; apply propext; constructor
        · rintro (h | ⟨d, h1, h2, _⟩)
          · exact h
          · omega
        · exact Or.inl
      rw [heq]; exact hinv1)
  dsimp only at hp2
  set s2 := (linkDownLoopM g b1 (fun u d ↦ decide (u < d)) g.n s1.1 s1.2).ret
  have hS2_eq : (fun x ↦ (x < g.src.size ∧ g.isP1[x]! = true ∧ g.dst[x]! < g.src[x]!) ∨
      ∃ d, d < g.n ∧ x ∈ b1[d]! ∧ decide (g.src[x]! < g.dst[x]!) = true) =
      (fun x ↦ x < g.src.size ∧ g.isP1[x]! = true) := by
    funext x; apply propext; simp only [decide_eq_true_eq]; constructor
    · rintro (⟨h1, h2, _⟩ | ⟨d, hd, hm, _⟩)
      · exact ⟨h1, h2⟩
      · have o := (hb.2.2.2.1 d hd).1 x hm; exact ⟨o.1, o.2.2⟩
    · rintro ⟨hx, hp⟩
      rcases lt_or_gt_of_ne (hne_sd x hx) with hlt | hgt
      · exact Or.inr ⟨g.dst[x]!, hdst_bnd x hx, (hb.2.2.2.2 x hx).1 hp, hlt⟩
      · exact Or.inl ⟨hx, hp, hgt⟩
  have hinv2 := hp2.2; rw [hS2_eq] at hinv2
  -- Pass 3: `P₂` with `u < d` (`linkUpLoopM` from `0` up to `g.n`):
  have hp3 := linkUpLoopM_spec g b2 (fun u d ↦ decide (u < d))
    (fun x ↦ x < g.src.size ∧ g.isP1[x]! = true)
    hsrc_bnd hdst_bnd hne_sd hflag
    (fun d hd h hm ↦ by
      have o := (hb.2.2.2.1 d hd).2.1 h hm
      exact ⟨o.1, o.2.1, fun _ ⟨_, ht⟩ ↦ by simp [o.2.2] at ht⟩)
    hb2_pw
    (fun d hd h hm _ h' h'lt h'src h'in ↦ by
      have o := (hb.2.2.2.1 d hd).2.1 h hm
      have := hflag h h' o.1 h'lt h'src.symm
      rw [o.2.2, h'in.2] at this; simp at this)
    (fun d₁ d₂ h12 h2n h₁ hm1 h₂ hm2 hk1 hk2 hsrc_eq ↦ by
      have o1 := (hb.2.2.2.1 d₁ (by omega)).2.1 h₁ hm1
      have o2 := (hb.2.2.2.1 d₂ h2n).2.1 h₂ hm2
      have hd1 := o1.2.1; have hd2 := o2.2.1
      simp only [decide_eq_true_eq] at hk1 hk2
      simp only [rankOf_eq, o1.2.2, o2.2.2, Bool.false_eq_true, ↓reduceIte]
      rw [cwRank_eq (hsrc_bnd h₁ o1.1) (hdst_bnd h₁ o1.1),
        cwRank_eq (hsrc_bnd h₂ o2.1) (hdst_bnd h₂ o2.1)]
      split_ifs <;> omega)
    g.n 0 (by omega) (Nat.zero_le _) s2.1 s2.2
    (by
      have heq : (fun z ↦ (z < g.src.size ∧ g.isP1[z]! = true) ∨
          ∃ d < 0, z ∈ b2[d]! ∧ decide (g.src[z]! < g.dst[z]!) = true) =
          (fun z ↦ z < g.src.size ∧ g.isP1[z]! = true) := by
        funext z; apply propext; simp
      rw [heq]; exact hinv2)
  dsimp only at hp3
  set s3 := (linkUpLoopM g b2 (fun u d ↦ decide (u < d)) 0 s2.1 s2.2).ret
  have hS3_eq : (fun z ↦ (z < g.src.size ∧ g.isP1[z]! = true) ∨
      ∃ d < g.n, z ∈ b2[d]! ∧ decide (g.src[z]! < g.dst[z]!) = true) =
      (fun z ↦ z < g.src.size ∧ (g.isP1[z]! = true ∨ g.src[z]! < g.dst[z]!)) := by
    funext z; apply propext; simp only [decide_eq_true_eq]; constructor
    · rintro (⟨h1, h2⟩ | ⟨d, hd, hm, hlt⟩)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨((hb.2.2.2.1 d hd).2.1 z hm).1, Or.inr hlt⟩
    · rintro ⟨hz, hp | hlt⟩
      · exact Or.inl ⟨hz, hp⟩
      · cases hpz : g.isP1[z]! with
        | true => exact Or.inl ⟨hz, rfl⟩
        | false => exact Or.inr ⟨g.dst[z]!, hdst_bnd z hz, (hb.2.2.2.2 z hz).2 hpz, hlt⟩
  have hinv3 := hp3.2; rw [hS3_eq] at hinv3
  -- Pass 4: `P₂` with `d < u` (`linkUpLoopM`):
  have hp4 := linkUpLoopM_spec g b2 (fun u d ↦ decide (d < u))
    (fun z ↦ z < g.src.size ∧ (g.isP1[z]! = true ∨ g.src[z]! < g.dst[z]!))
    hsrc_bnd hdst_bnd hne_sd hflag
    (fun d hd h hm ↦ by
      have o := (hb.2.2.2.1 d hd).2.1 h hm
      exact ⟨o.1, o.2.1, fun hk h' ↦ by
        rcases h' with ⟨_, hp | hlt⟩
        · simp [o.2.2] at hp
        · simp only [decide_eq_true_eq] at hk; omega⟩)
    hb2_pw
    (fun d hd h hm hk h' h'lt h'src h'in ↦ by
      have o := (hb.2.2.2.1 d hd).2.1 h hm
      have hfp : g.isP1[h']! = false := (hflag h' h h'lt o.1 h'src).trans o.2.2
      have hlt' : g.src[h']! < g.dst[h']! := by
        rcases h'in.2 with ht | hlt
        · simp [hfp] at ht
        · exact hlt
      have hs1 := hsrc_bnd h o.1; have hds1 := hdst_bnd h o.1
      have hs2 := hsrc_bnd h' h'lt; have hds2 := hdst_bnd h' h'lt
      simp only [decide_eq_true_eq] at hk
      simp only [rankOf_eq, o.2.2, hfp, Bool.false_eq_true, ↓reduceIte]
      rw [cwRank_eq hs1 hds1, cwRank_eq hs2 hds2]
      split_ifs <;> omega)
    (fun d₁ d₂ h12 h2n h₁ hm1 h₂ hm2 hk1 hk2 hsrc_eq ↦ by
      have o1 := (hb.2.2.2.1 d₁ (by omega)).2.1 h₁ hm1
      have o2 := (hb.2.2.2.1 d₂ h2n).2.1 h₂ hm2
      have hd1 := o1.2.1; have hd2 := o2.2.1
      simp only [decide_eq_true_eq] at hk1 hk2
      simp only [rankOf_eq, o1.2.2, o2.2.2, Bool.false_eq_true, ↓reduceIte]
      rw [cwRank_eq (hsrc_bnd h₁ o1.1) (hdst_bnd h₁ o1.1),
        cwRank_eq (hsrc_bnd h₂ o2.1) (hdst_bnd h₂ o2.1)]
      split_ifs <;> omega)
    g.n 0 (by omega) (Nat.zero_le _) s3.1 s3.2
    (by
      have heq : (fun z ↦ (z < g.src.size ∧ (g.isP1[z]! = true ∨ g.src[z]! < g.dst[z]!)) ∨
          ∃ d < 0, z ∈ b2[d]! ∧ decide (g.dst[z]! < g.src[z]!) = true) =
          (fun z ↦ z < g.src.size ∧ (g.isP1[z]! = true ∨ g.src[z]! < g.dst[z]!)) := by
        funext z; apply propext; simp
      rw [heq]; exact hinv3)
  dsimp only at hp4
  have hS4_eq : (fun z ↦ (z < g.src.size ∧ (g.isP1[z]! = true ∨ g.src[z]! < g.dst[z]!)) ∨
      ∃ d < g.n, z ∈ b2[d]! ∧ decide (g.dst[z]! < g.src[z]!) = true) =
      (fun z ↦ z < g.src.size) := by
    funext z; apply propext; simp only [decide_eq_true_eq]; constructor
    · rintro (⟨h1, _⟩ | ⟨d, hd, hm, _⟩)
      · exact h1
      · exact ((hb.2.2.2.1 d hd).2.1 z hm).1
    · intro hz
      cases hpz : g.isP1[z]! with
      | true => exact Or.inl ⟨hz, Or.inl rfl⟩
      | false =>
        rcases lt_or_gt_of_ne (hne_sd z hz) with hlt | hgt
        · exact Or.inl ⟨hz, Or.inr hlt⟩
        · exact Or.inr ⟨g.dst[z]!, hdst_bnd z hz, (hb.2.2.2.2 z hz).2 hpz, hgt⟩
  have hinv4 := hp4.2; rw [hS4_eq] at hinv4
  simp only [List.drop_zero] at hp3 hp4
  refine ⟨by omega, hinv4.head_sz, hinv4.next_sz,
    fun u hu h hh ↦ ⟨(hinv4.head_ok u hu h hh).1, (hinv4.head_ok u hu h hh).2.1⟩,
    fun h hh h' hh' ↦
      ⟨(hinv4.next_ok h hh h' hh').1, (hinv4.next_ok h hh h' hh').2.1,
       (hinv4.next_ok h hh h' hh').2.2.2.2⟩,
    fun u hu h ↦ by have := hinv4.chain_iff u hu h; tauto⟩

/-- **Main Specification of `buildMergeInitM`**:
Runs in `≤ 30 * n` ticks and initializes `MergeGraph`, `MergeState`, and `eRoot` with:
* exact `T₁`/`T₂` ascending-edge & triangle tables;
* strictly rank-sorted singly-linked lists (`ccwRank` on `P₁`, `cwRank` on `P₂`) containing every
  monochromatic half-edge of `T₁` and `T₂`. -/
theorem buildMergeInitM_spec {n : ℕ} {orig1 orig2 : Array ℕ} {T1 T2 : ArcTri}
    (h1_ge : 2 ≤ orig1.size) (h2_ge : 2 ≤ orig2.size)
    (hsum : orig1.size + orig2.size = n)
    (h0 : orig1[0]! = 0) (hlast : orig1[orig1.size - 1]! = n - 1)
    (hbnd1 : ∀ k < orig1.size, orig1[k]! < n) (hbnd2 : ∀ k < orig2.size, orig2[k]! < n)
    (hmono1 : ∀ a b, a < b → b < orig1.size → orig1[a]! < orig1[b]!)
    (hmono2 : ∀ a b, a < b → b < orig2.size → orig2[a]! < orig2[b]!)
    (hdisj : ∀ a < orig1.size, ∀ b < orig2.size, orig1[a]! ≠ orig2[b]!)
    (hv1 : T1.Valid orig1.size 0 (orig1.size - 1))
    (hv2 : T2.Valid orig2.size 0 (orig2.size - 1)) :
    let res := (buildMergeInitM n orig1 orig2 T1 T2).ret
    let g := res.1
    let st := res.2.1
    let eRoot := res.2.2
    (buildMergeInitM n orig1 orig2 T1 T2).time ≤ 30 * n ∧
    g.n = n ∧ g.src.size ≤ 4 * n ∧
    g.dst.size = g.src.size ∧ g.twin.size = g.src.size ∧
    g.ascId.size = g.src.size ∧ g.isP1.size = g.src.size ∧
    st.head.size = n ∧ st.next.size = g.src.size ∧
    st.edgeL.size ≤ 2 * n ∧
    st.edgeR.size = st.edgeL.size ∧ st.apex.size = st.edgeL.size ∧
    st.leftE.size = st.edgeL.size ∧ st.rightE.size = st.edgeL.size ∧
    eRoot < st.edgeL.size ∧ st.edgeL[eRoot]! = 0 ∧ st.edgeR[eRoot]! = n - 1 ∧
    -- Half-edge metadata:
    (∀ h < g.src.size,
      g.src[h]! < n ∧ g.dst[h]! < n ∧ g.src[h]! ≠ g.dst[h]! ∧
      g.twin[h]! < g.src.size ∧ g.twin[g.twin[h]!]! = h ∧
      g.src[g.twin[h]!]! = g.dst[h]! ∧ g.dst[g.twin[h]!]! = g.src[h]! ∧
      g.ascId[g.twin[h]!]! = g.ascId[h]! ∧ g.ascId[h]! < st.edgeL.size ∧
      ((g.src[h]! = st.edgeL[g.ascId[h]!]! ∧ g.dst[h]! = st.edgeR[g.ascId[h]!]!) ∨
       (g.src[h]! = st.edgeR[g.ascId[h]!]! ∧ g.dst[h]! = st.edgeL[g.ascId[h]!]!)) ∧
      (g.isP1[h]! = true →
        ∃ a b, a < orig1.size ∧ b < orig1.size ∧ T1.HasUndirEdge a b ∧
          g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
      (g.isP1[h]! = false →
        ∃ a b, a < orig2.size ∧ b < orig2.size ∧ T2.HasUndirEdge a b ∧
          g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!)) ∧
    -- Adjacency lists:
    (∀ u < n, ∀ h, st.head[u]! = some h → h < g.src.size ∧ g.src[h]! = u) ∧
    (∀ h < g.src.size, ∀ h', st.next[h]! = some h' →
      h' < g.src.size ∧ g.src[h']! = g.src[h]! ∧
      rankOf n g.isP1[h]! g.src[h]! g.dst[h]! < rankOf n g.isP1[h']! g.src[h']! g.dst[h']!) ∧
    (∀ u < n, ∀ h, h ∈ chainAux st.next n st.head[u]! ↔ h < g.src.size ∧ g.src[h]! = u) ∧
    -- Ascending edges of `T₁` and `T₂` are all present with exact triangle structure:
    (∀ a b, T1.HasEdge a b →
      ∃ e < st.edgeL.size, st.edgeL[e]! = orig1[a]! ∧ st.edgeR[e]! = orig1[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig1[b]! ∧ g.dst[h]! = orig1[a]!)) ∧
    (∀ a b, T2.HasEdge a b →
      ∃ e < st.edgeL.size, st.edgeL[e]! = orig2[a]! ∧ st.edgeR[e]! = orig2[b]! ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!) ∧
        (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = orig2[b]! ∧ g.dst[h]! = orig2[a]!)) ∧
    -- Uniqueness of ascending edges `(edgeL, edgeR)`:
    (∀ e₁ < st.edgeL.size, ∀ e₂ < st.edgeL.size,
      st.edgeL[e₁]! = st.edgeL[e₂]! → st.edgeR[e₁]! = st.edgeR[e₂]! → e₁ = e₂) ∧
    -- Every ascending edge `e` has valid endpoints `l < r < n` and exact `T₁`/`T₂` triangle info:
    (∀ e < st.edgeL.size,
      st.edgeL[e]! < st.edgeR[e]! ∧ st.edgeR[e]! < n ∧
      (∀ a m b, a < orig1.size → m < orig1.size → b < orig1.size →
        st.edgeL[e]! = orig1[a]! → st.edgeR[e]! = orig1[b]! → T1.HasTri a m b →
        st.apex[e]! = some orig1[m]! ∧
        st.leftE[e]! < st.edgeL.size ∧ st.edgeL[st.leftE[e]!]! = orig1[a]! ∧
        st.edgeR[st.leftE[e]!]! = orig1[m]! ∧
        st.rightE[e]! < st.edgeL.size ∧ st.edgeL[st.rightE[e]!]! = orig1[m]! ∧
        st.edgeR[st.rightE[e]!]! = orig1[b]!) ∧
      (∀ a m b, a < orig2.size → m < orig2.size → b < orig2.size →
        st.edgeL[e]! = orig2[a]! → st.edgeR[e]! = orig2[b]! → T2.HasTri a m b →
        st.apex[e]! = some orig2[m]! ∧
        st.leftE[e]! < st.edgeL.size ∧ st.edgeL[st.leftE[e]!]! = orig2[a]! ∧
        st.edgeR[st.leftE[e]!]! = orig2[m]! ∧
        st.rightE[e]! < st.edgeL.size ∧ st.edgeL[st.rightE[e]!]! = orig2[m]! ∧
        st.edgeR[st.rightE[e]!]! = orig2[b]!)) ∧
    -- Every initial ascending edge is monochromatic (`T₁` or `T₂`):
    (∀ e < st.edgeL.size,
      (∃ a b, a < orig1.size ∧ b < orig1.size ∧
        st.edgeL[e]! = orig1[a]! ∧ st.edgeR[e]! = orig1[b]!) ∨
      (∃ a b, a < orig2.size ∧ b < orig2.size ∧
        st.edgeL[e]! = orig2[a]! ∧ st.edgeR[e]! = orig2[b]!)) := by
  simp only [buildMergeInitM, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
  have hsz0 : ExtractAcc.empty.SizeOk := by simp [ExtractAcc.empty_eq, ExtractAcc.sizeOk_iff]
  have he1 := extractArcTriM_spec true hbnd1 hmono1 T1 0 (orig1.size - 1) ExtractAcc.empty hv1 hsz0
  dsimp only at he1
  set eRoot := (extractArcTriM orig1 true T1 ExtractAcc.empty).ret.1
  set acc1 := (extractArcTriM orig1 true T1 ExtractAcc.empty).ret.2
  obtain ⟨htime1, hsz1, hesz1, hext1, heroot1_lt, heroot1_ge, heroot1_L, heroot1_R,
    hnew_e1, huniq_e1, hcomp_e1, hnew_he1, hcomp_he1⟩ := he1
  have he2 := extractArcTriM_spec false hbnd2 hmono2 T2 0 (orig2.size - 1) acc1 hv2 hsz1
  dsimp only at he2
  set acc2 := (extractArcTriM orig2 false T2 acc1).ret.2
  obtain ⟨htime2, hsz2, hesz2, hext2, _, _, _, _,
    hnew_e2, huniq_e2, hcomp_e2, hnew_he2, hcomp_he2⟩ := he2
  obtain ⟨hs_dst, hs_twin, hs_asc, hs_p1, hs_src, hs_eR, hs_ap, hs_lE, hs_rE⟩ := hsz2
  set g : MergeGraph :=
    { n, src := acc2.src, dst := acc2.dst, twin := acc2.twin,
      ascId := acc2.ascId, isP1 := acc2.isP1 }
  have ht1 : T1.numTris + 2 = orig1.size := by have := ArcTri.numTris_eq hv1; omega
  have ht2 : T2.numTris + 2 = orig2.size := by have := ArcTri.numTris_eq hv2; omega
  have hsz_e1 : acc1.edgeL.size = 2 * T1.numTris + 1 := by
    simpa [ExtractAcc.empty_eq] using hesz1
  have hsz_e2 : acc2.edgeL.size = (2 * T1.numTris + 1) + (2 * T2.numTris + 1) := by omega
  have hsz_s2 : acc2.src.size = 2 * acc2.edgeL.size := hs_src
  have horig1_inj : ∀ a b, a < orig1.size → b < orig1.size → orig1[a]! = orig1[b]! → a = b := by
    intro a b ha hb h; rcases lt_trichotomy a b with h1 | rfl | h1
    · exact absurd h (ne_of_lt (hmono1 a b h1 hb))
    · rfl
    · exact absurd h.symm (ne_of_lt (hmono1 b a h1 ha))
  have horig2_inj : ∀ a b, a < orig2.size → b < orig2.size → orig2[a]! = orig2[b]! → a = b := by
    intro a b ha hb h; rcases lt_trichotomy a b with h1 | rfl | h1
    · exact absurd h (ne_of_lt (hmono2 a b h1 hb))
    · rfl
    · exact absurd h.symm (ne_of_lt (hmono2 b a h1 ha))
  -- Combined half-edge metadata:
  have hhe_meta : ∀ h < g.src.size,
      g.src[h]! < n ∧ g.dst[h]! < n ∧ g.src[h]! ≠ g.dst[h]! ∧
      g.twin[h]! < g.src.size ∧ g.twin[g.twin[h]!]! = h ∧
      g.src[g.twin[h]!]! = g.dst[h]! ∧ g.dst[g.twin[h]!]! = g.src[h]! ∧
      g.ascId[g.twin[h]!]! = g.ascId[h]! ∧ g.ascId[h]! < acc2.edgeL.size ∧
      ((g.src[h]! = acc2.edgeL[g.ascId[h]!]! ∧ g.dst[h]! = acc2.edgeR[g.ascId[h]!]!) ∨
       (g.src[h]! = acc2.edgeR[g.ascId[h]!]! ∧ g.dst[h]! = acc2.edgeL[g.ascId[h]!]!)) ∧
      (g.isP1[h]! = true →
        ∃ a b, a < orig1.size ∧ b < orig1.size ∧ T1.HasUndirEdge a b ∧
          g.src[h]! = orig1[a]! ∧ g.dst[h]! = orig1[b]!) ∧
      (g.isP1[h]! = false →
        ∃ a b, a < orig2.size ∧ b < orig2.size ∧ T2.HasUndirEdge a b ∧
          g.src[h]! = orig2[a]! ∧ g.dst[h]! = orig2[b]!) := by
    intro h hh
    by_cases h1 : h < acc1.src.size
    · have ih1 := hnew_he1 h (by simp [ExtractAcc.empty_eq]) h1
      have hp1 := hext2.2.2.1 h h1
      have hpt := hext2.2.2.1 acc1.twin[h]! ih1.2.2.2.2.1
      have hpe := hext2.2.2.2 acc1.ascId[h]! ih1.2.2.2.2.2.2.2.2.2.2.2.1
      have hed := hnew_e1 acc1.ascId[h]! (by simp [ExtractAcc.empty_eq])
        ih1.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨a, b, _, hab, hb, hE, heL, heR, _⟩ := hed
      have hsr : (g.src[h]! = acc2.edgeL[g.ascId[h]!]! ∧ g.dst[h]! = acc2.edgeR[g.ascId[h]!]!) ∨
          (g.src[h]! = acc2.edgeR[g.ascId[h]!]! ∧ g.dst[h]! = acc2.edgeL[g.ascId[h]!]!) := by
        simpa [g, hp1.1, hp1.2.1, hp1.2.2.2.1, hpe.1, hpe.2.1] using
          ih1.2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨by simpa [g, hp1.1] using ih1.2.1, by simpa [g, hp1.2.1] using ih1.2.2.1,
        by simpa [g, hp1.1, hp1.2.1] using ih1.2.2.2.1,
        by simpa [g, hp1.2.2.1] using lt_of_lt_of_le ih1.2.2.2.2.1 hext2.1,
        by simpa [g, hp1.2.2.1, hpt.2.2.1] using ih1.2.2.2.2.2.2.1,
        by simpa [g, hp1.2.2.1, hpt.1, hp1.2.1] using ih1.2.2.2.2.2.2.2.1,
        by simpa [g, hp1.2.2.1, hpt.2.1, hp1.1] using ih1.2.2.2.2.2.2.2.2.1,
        by simpa [g, hp1.2.2.1, hpt.2.2.2.1, hp1.2.2.2.1] using ih1.2.2.2.2.2.2.2.2.2.1,
        by simpa [g, hp1.2.2.2.1] using lt_of_lt_of_le ih1.2.2.2.2.2.2.2.2.2.2.2.1 hext2.2.1,
        hsr, fun _ ↦ ?_, fun hf ↦ by
          have : acc2.isP1[h]! = true := hp1.2.2.2.2.trans ih1.1
          have : g.isP1[h]! = true := this
          rw [this] at hf; simp at hf⟩
      rcases hsr with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · exact ⟨a, b, by omega, by omega, Or.inl hE,
          by dsimp only [g] at s1 ⊢; rw [s1, hp1.2.2.2.1, hpe.1, heL],
          by dsimp only [g] at s2 ⊢; rw [s2, hp1.2.2.2.1, hpe.2.1, heR]⟩
      · exact ⟨b, a, by omega, by omega, Or.inr hE,
          by dsimp only [g] at s1 ⊢; rw [s1, hp1.2.2.2.1, hpe.2.1, heR],
          by dsimp only [g] at s2 ⊢; rw [s2, hp1.2.2.2.1, hpe.1, heL]⟩
    · have ih2 := hnew_he2 h (by omega) hh
      have hed := hnew_e2 acc2.ascId[h]! ih2.2.2.2.2.2.2.2.2.2.2.1
        ih2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨a, b, _, hab, hb, hE, heL, heR, _⟩ := hed
      refine ⟨ih2.2.1, ih2.2.2.1, ih2.2.2.2.1, ih2.2.2.2.2.1, ih2.2.2.2.2.2.2.1,
        ih2.2.2.2.2.2.2.2.1, ih2.2.2.2.2.2.2.2.2.1, ih2.2.2.2.2.2.2.2.2.2.1,
        ih2.2.2.2.2.2.2.2.2.2.2.2.1, ih2.2.2.2.2.2.2.2.2.2.2.2.2,
        fun ht ↦ by
          have : g.isP1[h]! = false := ih2.1
          rw [this] at ht; simp at ht,
        fun _ ↦ ?_⟩
      rcases ih2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · exact ⟨a, b, by omega, by omega, Or.inl hE, s1.trans heL, s2.trans heR⟩
      · exact ⟨b, a, by omega, by omega, Or.inr hE, s1.trans heR, s2.trans heL⟩
  have hflag : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size → g.src[h₁]! = g.src[h₂]! →
      g.isP1[h₁]! = g.isP1[h₂]! := by
    intro h₁ h₂ hh1 hh2 hseq
    cases f1 : g.isP1[h₁]! <;> cases f2 : g.isP1[h₂]!
    · rfl
    · obtain ⟨a, _, ha, _, _, hs1, _⟩ := (hhe_meta h₁ hh1).2.2.2.2.2.2.2.2.2.2.2 f1
      obtain ⟨b, _, hb, _, _, hs2, _⟩ := (hhe_meta h₂ hh2).2.2.2.2.2.2.2.2.2.2.1 f2
      exact (hdisj b hb a ha (hs2.symm.trans (hseq.symm.trans hs1))).elim
    · obtain ⟨a, _, ha, _, _, hs1, _⟩ := (hhe_meta h₁ hh1).2.2.2.2.2.2.2.2.2.2.1 f1
      obtain ⟨b, _, hb, _, _, hs2, _⟩ := (hhe_meta h₂ hh2).2.2.2.2.2.2.2.2.2.2.2 f2
      exact (hdisj a ha b hb (hs1.symm.trans (hseq.trans hs2))).elim
    · rfl
  -- Uniqueness of `(edgeL, edgeR)` across `acc2`:
  have hedge_uniq : ∀ e₁ < acc2.edgeL.size, ∀ e₂ < acc2.edgeL.size,
      acc2.edgeL[e₁]! = acc2.edgeL[e₂]! → acc2.edgeR[e₁]! = acc2.edgeR[e₂]! → e₁ = e₂ := by
    intro e₁ he1_lt e₂ he2_lt hL hR
    by_cases c1 : e₁ < acc1.edgeL.size <;> by_cases c2 : e₂ < acc1.edgeL.size
    · have p1 := hext2.2.2.2 e₁ c1; have p2 := hext2.2.2.2 e₂ c2
      exact huniq_e1 e₁ e₂ (by simp [ExtractAcc.empty_eq]) c1 (by simp [ExtractAcc.empty_eq]) c2
        (by rw [← p1.1, ← p2.1, hL]) (by rw [← p1.2.1, ← p2.2.1, hR])
    · obtain ⟨a, _, _, _, hb, _, heL1, _, _⟩ := hnew_e1 e₁ (by simp [ExtractAcc.empty_eq]) c1
      obtain ⟨c, _, _, _, hd, _, heL2, _, _⟩ := hnew_e2 e₂ (by omega) he2_lt
      have p1 := hext2.2.2.2 e₁ c1
      exact (hdisj a (by omega) c (by omega)
        (heL1.symm.trans (p1.1.symm.trans (hL.trans heL2)))).elim
    · obtain ⟨a, _, _, _, hb, _, heL1, _, _⟩ := hnew_e2 e₁ (by omega) he1_lt
      obtain ⟨c, _, _, _, hd, _, heL2, _, _⟩ := hnew_e1 e₂ (by simp [ExtractAcc.empty_eq]) c2
      have p2 := hext2.2.2.2 e₂ c2
      exact (hdisj c (by omega) a (by omega)
        (heL2.symm.trans (p2.1.symm.trans (hL.symm.trans heL1)))).elim
    · exact huniq_e2 e₁ e₂ (by omega) he1_lt (by omega) he2_lt hL hR
  -- Every ascending edge `e` has `edgeL[e] < edgeR[e] < n`:
  have hedge_lt : ∀ e < acc2.edgeL.size, acc2.edgeL[e]! < acc2.edgeR[e]! ∧ acc2.edgeR[e]! < n := by
    intro e he_lt
    by_cases c : e < acc1.edgeL.size
    · obtain ⟨a, b, _, hab, hb, _, hEL, hER, _⟩ := hnew_e1 e (by simp [ExtractAcc.empty_eq]) c
      have p := hext2.2.2.2 e c
      rw [p.1, p.2.1, hEL, hER]
      exact ⟨hmono1 a b hab (by omega), hbnd1 b (by omega)⟩
    · obtain ⟨a, b, _, hab, hb, _, hEL, hER, _⟩ := hnew_e2 e (by omega) he_lt
      rw [hEL, hER]
      exact ⟨hmono2 a b hab (by omega), hbnd2 b (by omega)⟩
  -- Uniqueness of `(src, dst)` among half-edges via `List.Nodup` pigeonhole:
  have huniq_sd : ∀ h₁ h₂, h₁ < g.src.size → h₂ < g.src.size →
      g.src[h₁]! = g.src[h₂]! → g.dst[h₁]! = g.dst[h₂]! → h₁ = h₂ := by
    intro h₁ h₂ hh1 hh2 hs hd
    have m1 := hhe_meta h₁ hh1; have m2 := hhe_meta h₂ hh2
    have he1_lt := (hedge_lt g.ascId[h₁]! m1.2.2.2.2.2.2.2.2.1).1
    have he2_lt := (hedge_lt g.ascId[h₂]! m2.2.2.2.2.2.2.2.2.1).1
    have hasc : g.ascId[h₁]! = g.ascId[h₂]! := by
      rcases m1.2.2.2.2.2.2.2.2.2.1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases m2.2.2.2.2.2.2.2.2.2.1 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact hedge_uniq _ m1.2.2.2.2.2.2.2.2.1 _ m2.2.2.2.2.2.2.2.2.1
          (a1.symm.trans (hs.trans a2)) (b1.symm.trans (hd.trans b2))
      · omega
      · omega
      · exact hedge_uniq _ m1.2.2.2.2.2.2.2.2.1 _ m2.2.2.2.2.2.2.2.2.1
          (b1.symm.trans (hd.trans b2)) (a1.symm.trans (hs.trans a2))
    let f : ℕ → ℕ × Bool := fun k ↦ (g.ascId[k]!, decide (g.src[k]! < g.dst[k]!))
    let pairs : List (ℕ × Bool) :=
      (List.range acc2.edgeL.size).flatMap (fun e ↦ [(e, true), (e, false)])
    have hpairs_nd : pairs.Nodup := by
      have hnd_aux : ∀ k, ((List.range k).flatMap (fun e ↦ [(e, true), (e, false)])).Nodup := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          refine List.nodup_append.mpr ⟨ih, by simp, fun x hx y hy hxy ↦ ?_⟩
          subst hxy
          obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
          rw [List.mem_range] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe hy
          rcases hxe with rfl | rfl <;> rcases hy with h | h <;>
            simp only [Prod.mk.injEq] at h <;> omega
      exact hnd_aux acc2.edgeL.size
    have hpairs_len : pairs.length = g.src.size := by
      have hlen_aux : ∀ k, ((List.range k).flatMap (fun e ↦ [(e, true), (e, false)])).length =
          2 * k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih]
          simp; omega
      have hgs_eq : g.src.size = acc2.src.size := rfl
      rw [hlen_aux, hgs_eq, hsz_s2]
    have hsub : pairs ⊆ ((List.range g.src.size).map f).dedup := by
      intro ⟨e, b⟩ hm
      rw [List.mem_dedup]
      obtain ⟨e', he', hm'⟩ := List.mem_flatMap.mp hm
      rw [List.mem_range] at he'
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      have he_eq : e = e' := by rcases hm' with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      subst he_eq
      have hpair : (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = acc2.edgeL[e]! ∧
          g.dst[h]! = acc2.edgeR[e]!) ∧
          (∃ h < g.src.size, g.ascId[h]! = e ∧ g.src[h]! = acc2.edgeR[e]! ∧
          g.dst[h]! = acc2.edgeL[e]!) := by
        by_cases c : e < acc1.edgeL.size
        · obtain ⟨⟨h1, _, h1b, h1c, h1d, h1e⟩, ⟨h2, _, h2b, h2c, h2d, h2e⟩⟩ :=
            hcomp_he1 e (by simp [ExtractAcc.empty_eq]) c
          have p1 := hext2.2.2.1 h1 h1b; have p2 := hext2.2.2.1 h2 h2b
          have pe := hext2.2.2.2 e c
          exact ⟨⟨h1, lt_of_lt_of_le h1b hext2.1, p1.2.2.2.1.trans h1c,
            by dsimp only [g]; rw [p1.1, pe.1, h1d], by dsimp only [g]; rw [p1.2.1, pe.2.1, h1e]⟩,
            ⟨h2, lt_of_lt_of_le h2b hext2.1, p2.2.2.2.1.trans h2c,
            by dsimp only [g]; rw [p2.1, pe.2.1, h2d], by dsimp only [g]; rw [p2.2.1, pe.1, h2e]⟩⟩
        · obtain ⟨⟨h1, _, h1b, h1c, h1d, h1e⟩, ⟨h2, _, h2b, h2c, h2d, h2e⟩⟩ :=
            hcomp_he2 e (by omega) he'
          exact ⟨⟨h1, h1b, h1c, h1d, h1e⟩, ⟨h2, h2b, h2c, h2d, h2e⟩⟩
      have hlt_e := (hedge_lt e he').1
      cases b with
      | true =>
        obtain ⟨h, hh, ha, hs', hd'⟩ := hpair.1
        refine List.mem_map.mpr ⟨h, List.mem_range.mpr hh, ?_⟩
        simp [f, ha, hs', hd', hlt_e]
      | false =>
        obtain ⟨h, hh, ha, hs', hd'⟩ := hpair.2
        refine List.mem_map.mpr ⟨h, List.mem_range.mpr hh, ?_⟩
        simp [f, ha, hs', hd']; omega
    have hle1 := List.Nodup.length_le_of_subset hpairs_nd hsub
    have hle2 : ((List.range g.src.size).map f).dedup.length ≤
        ((List.range g.src.size).map f).length := (List.dedup_sublist _).length_le
    have hlen_map : ((List.range g.src.size).map f).length = g.src.size := by simp
    have heq_dedup : ((List.range g.src.size).map f).dedup = (List.range g.src.size).map f :=
      (List.dedup_sublist _).eq_of_length (by omega)
    have hnd_map : ((List.range g.src.size).map f).Nodup := heq_dedup ▸ List.nodup_dedup _
    have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd_map
    exact hinj h₁ (List.mem_range.mpr hh1) h₂ (List.mem_range.mpr hh2)
      (by simp [f, hasc, hs, hd])
  have hadj := buildAdjListsM_spec g (fun h hh ↦ (hhe_meta h hh).1)
    (fun h hh ↦ (hhe_meta h hh).2.1) (fun h hh ↦ (hhe_meta h hh).2.2.1) hflag huniq_sd
  dsimp only at hadj
  have htime_adj : (buildAdjListsM g).time ≤ 4 * g.n + 5 * g.src.size := hadj.1
  have hgn_eq : g.n = n := rfl
  have hgs_eq : g.src.size = acc2.src.size := rfl
  have hp_root := hext2.2.2.2 eRoot heroot1_lt
  have htri_uniq : ∀ {k : ℕ} (t : ArcTri) {l r a m₁ m₂ b : ℕ}, t.Valid k l r →
      t.HasTri a m₁ b → t.HasTri a m₂ b → m₁ = m₂ := by
    intro k t
    induction t with
    | edge _ _ => intro _ _ _ _ _ _ _ h; exact h.elim
    | tri l' m' r' L R ihL ihR =>
      intro l r a m₁ m₂ b hv ht1 ht2
      rcases hv with ⟨rfl, rfl, hlm, hmr, _, hvL, hvR⟩
      rcases ht1 with ⟨rfl, rfl, rfl⟩ | hL1 | hR1 <;>
        rcases ht2 with ⟨h1, h2, h3⟩ | hL2 | hR2
      · exact h2.symm
      · have := ArcTri.hasTri_bounds hvL hL2; omega
      · have := ArcTri.hasTri_bounds hvR hR2; omega
      · have := ArcTri.hasTri_bounds hvL hL1; omega
      · exact ihL hvL hL1 hL2
      · have := ArcTri.hasTri_bounds hvL hL1; have := ArcTri.hasTri_bounds hvR hR2; omega
      · have := ArcTri.hasTri_bounds hvR hR1; omega
      · have := ArcTri.hasTri_bounds hvR hR1; have := ArcTri.hasTri_bounds hvL hL2; omega
      · exact ihR hvR hR1 hR2
  refine ⟨by omega, trivial, by omega, hs_dst, hs_twin, hs_asc, hs_p1,
    hadj.2.1, hadj.2.2.1, by omega, hs_eR, hs_ap, hs_lE, hs_rE,
    lt_of_lt_of_le heroot1_lt hext2.2.1,
    by rw [hp_root.1, heroot1_L, h0],
    by rw [hp_root.2.1, heroot1_R, hlast],
    hhe_meta, hadj.2.2.2.1, hadj.2.2.2.2.1, hadj.2.2.2.2.2, ?_, ?_, hedge_uniq, ?_, ?_⟩
  · -- Completeness for `T1`:
    intro a b hE
    obtain ⟨e, _, he2_lt, h1, h2⟩ := hcomp_e1 a b hE
    obtain ⟨⟨h1i, _, h1b, h1c, h1d, h1e⟩, ⟨h2i, _, h2b, h2c, h2d, h2e⟩⟩ :=
      hcomp_he1 e (by simp [ExtractAcc.empty_eq]) he2_lt
    have pe := hext2.2.2.2 e he2_lt
    have p1 := hext2.2.2.1 h1i h1b; have p2 := hext2.2.2.1 h2i h2b
    exact ⟨e, lt_of_lt_of_le he2_lt hext2.2.1, pe.1.trans h1, pe.2.1.trans h2,
      ⟨h1i, lt_of_lt_of_le h1b hext2.1, p1.2.2.2.1.trans h1c,
        by rw [p1.1, h1d, h1], by rw [p1.2.1, h1e, h2]⟩,
      ⟨h2i, lt_of_lt_of_le h2b hext2.1, p2.2.2.2.1.trans h2c,
        by rw [p2.1, h2d, h2], by rw [p2.2.1, h2e, h1]⟩⟩
  · -- Completeness for `T2`:
    intro a b hE
    obtain ⟨e, he1_ge, he2_lt, h1, h2⟩ := hcomp_e2 a b hE
    obtain ⟨⟨h1i, _, h1b, h1c, h1d, h1e⟩, ⟨h2i, _, h2b, h2c, h2d, h2e⟩⟩ :=
      hcomp_he2 e he1_ge he2_lt
    exact ⟨e, he2_lt, h1, h2,
      ⟨h1i, h1b, h1c, h1d.trans h1, h1e.trans h2⟩,
      ⟨h2i, h2b, h2c, h2d.trans h2, h2e.trans h1⟩⟩
  · -- Triangle metadata on every ascending edge `e`:
    intro e he_lt
    refine ⟨(hedge_lt e he_lt).1, (hedge_lt e he_lt).2, ?_, ?_⟩
    · intro a m b ha hm hb hL hR htri
      by_cases c : e < acc1.edgeL.size
      · obtain ⟨a', b', _, hab', hb', _, hEL, hER, hap⟩ :=
        hnew_e1 e (by simp [ExtractAcc.empty_eq]) c
        have pe := hext2.2.2.2 e c
        have ha_eq : a' = a := horig1_inj a' a (by omega) ha (hEL.symm.trans (pe.1.symm.trans hL))
        have hb_eq : b' = b := horig1_inj b' b (by omega) hb (hER.symm.trans (pe.2.1.symm.trans hR))
        subst ha_eq; subst hb_eq
        have hbd := ArcTri.hasTri_bounds hv1 htri
        rw [pe.2.2.1]
        cases hval : acc1.apex[e]! with
        | none => rw [hval] at hap; omega
        | some um =>
          rw [hval] at hap
          obtain ⟨m', hm1, hm2, rfl, htr', _, hle2, hll, hlr, _, hre2, hrl, hrr⟩ := hap
          have hm_eq : m' = m := htri_uniq T1 hv1 htr' htri
          subst hm_eq
          have pL := hext2.2.2.2 acc1.leftE[e]! hle2
          have pR := hext2.2.2.2 acc1.rightE[e]! hre2
          exact ⟨rfl, by rw [pe.2.2.2.1]; exact lt_of_lt_of_le hle2 hext2.2.1,
            by rw [pe.2.2.2.1, pL.1, hll],
            by rw [pe.2.2.2.1, pL.2.1, hlr],
            by rw [pe.2.2.2.2]; exact lt_of_lt_of_le hre2 hext2.2.1,
            by rw [pe.2.2.2.2, pR.1, hrl], by rw [pe.2.2.2.2, pR.2.1, hrr]⟩
      · obtain ⟨c', _, _, _, hc', _, hEL, _, _⟩ := hnew_e2 e (by omega) he_lt
        exact (hdisj a ha c' (by omega) (hL.symm.trans hEL)).elim
    · intro a m b ha hm hb hL hR htri
      by_cases c : e < acc1.edgeL.size
      · obtain ⟨c', _, _, _, hc', _, hEL, _, _⟩ := hnew_e1 e (by simp [ExtractAcc.empty_eq]) c
        have pe := hext2.2.2.2 e c
        exact (hdisj c' (by omega) a ha (hEL.symm.trans (pe.1.symm.trans hL))).elim
      · obtain ⟨a', b', _, hab', hb', _, hEL, hER, hap⟩ := hnew_e2 e (by omega) he_lt
        have ha_eq : a' = a := horig2_inj a' a (by omega) ha (hEL.symm.trans hL)
        have hb_eq : b' = b := horig2_inj b' b (by omega) hb (hER.symm.trans hR)
        subst ha_eq; subst hb_eq
        have hbd := ArcTri.hasTri_bounds hv2 htri
        cases hval : acc2.apex[e]! with
        | none => rw [hval] at hap; omega
        | some um =>
          rw [hval] at hap
          obtain ⟨m', hm1, hm2, rfl, htr', _, hle2, hll, hlr, _, hre2, hrl, hrr⟩ := hap
          have hm_eq : m' = m := htri_uniq T2 hv2 htr' htri
          subst hm_eq
          exact ⟨rfl, hle2, hll, hlr, hre2, hrl, hrr⟩
  · -- Every initial ascending edge is monochromatic (`T₁` or `T₂`):
    intro e he_lt
    by_cases c : e < acc1.edgeL.size
    · obtain ⟨a, b, _, _, hb, _, hEL, hER, _⟩ := hnew_e1 e (by simp [ExtractAcc.empty_eq]) c
      have p := hext2.2.2.2 e c
      exact Or.inl ⟨a, b, by omega, by omega, p.1.trans hEL, p.2.1.trans hER⟩
    · obtain ⟨a, b, _, _, hb, _, hEL, hER, _⟩ := hnew_e2 e (by omega) he_lt
      exact Or.inr ⟨a, b, by omega, by omega, hEL, hER⟩

end

end Papers.arxiv_2007_08123
