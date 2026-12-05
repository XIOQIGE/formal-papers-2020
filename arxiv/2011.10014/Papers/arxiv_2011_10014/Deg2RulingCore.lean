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

public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring
public import Papers.arxiv_2011_10014.CongestChunk

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight-Through Walks, Virtual Ruling Graphs, and `ColoringState 2` Encoding

Core combinatorial and encoding primitives supporting `Papers.arxiv_2011_10014.Deg2Ruling` and
`Papers.arxiv_2011_10014.Deg2Rounding`:

* `otherNeighbor`, `walkExact`, `walkFirst`: deterministic straight-through traversal through
  degree-`2` vertices avoiding an active vertex subset `A`.
* `NoBacktrack`, `InternalOutside`: walk predicates characterizing straight-through traversal.
* `rulingGraph`: the virtual graph on `A` connecting distinct active vertices within
  straight-through distance `R` avoiding internal vertices of `A` (degree at most `2`).
* `BoundedColoringState`, `encodeOptColoringState`, `decodeOptColoringState`: lossless 8-word
  base-`2 ^ B` encoding of `Option (ColoringState 2)` into `Fin (2 ^ (8 * B))` (`3 ≤ B`), plus
  state boundedness for `deltaPlusOneColoring 2 C` (`C ≤ 2 ^ B`).
* `dedupNbrMsgs`: self-loop filtering and deduplication of two port messages into the exact
  virtual-graph neighbor multiset.

## Main definitions

* `Papers.arxiv_2011_10014.walkExact`, `walkFirst`, `rulingGraph`
* `Papers.arxiv_2011_10014.BoundedColoringState`, `encodeOptColoringState`,
  `decodeOptColoringState`, `dedupNbrMsgs`

## Main results

* `Papers.arxiv_2011_10014.walkFirst_eq_some_iff`, `walkExact_to_walk`, `walkExact_of_walk`,
  `rulingGraph_maxDegree_le_two`, `deltaPlusOneColoring_bounded`,
  `encodeOptColoringState_spec`, `dedupNbrMsgs_eq_neighborFinset`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph Cslib.Distributed.OrientedCycle

/-! ### Straight-Through Walks and Virtual Graph on Degree-2 Graphs -/

/-- For a vertex `cur` entered from neighbor `prev`, returns the unique other neighbor of `cur`
when `S.degree cur = 2`, or `none` otherwise. -/
@[expose] noncomputable def otherNeighbor {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (prev cur : W) (h : S.Adj prev cur) : Option (S.neighborSet cur) :=
  if h2 : S.degree cur = 2 then
    let q := N.port cur ⟨prev, h.symm⟩
    some ((N.port cur).symm ⟨1 - q.val, by omega⟩)
  else none

/-- Explicit branch characterization of `otherNeighbor`. -/
theorem otherNeighbor_eq {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (prev cur : W) (h : S.Adj prev cur) :
    otherNeighbor N prev cur h =
      if h2 : S.degree cur = 2 then
        let q := N.port cur ⟨prev, h.symm⟩
        some ((N.port cur).symm ⟨1 - q.val, by omega⟩)
      else none :=
  rfl

theorem otherNeighbor_ne {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) {prev cur : W} {h : S.Adj prev cur} {z : S.neighborSet cur}
    (hz : otherNeighbor N prev cur h = some z) : z.1 ≠ prev := by
  unfold otherNeighbor at hz
  split_ifs at hz with h2
  have hq := Option.some.inj hz
  intro heq
  have hsub : z = ⟨prev, h.symm⟩ := Subtype.ext heq
  rw [hsub] at hq
  have hval := congrArg (fun x ↦ (N.port cur x).val) hq
  simp only [Equiv.apply_symm_apply] at hval
  have hlt := (N.port cur ⟨prev, h.symm⟩).isLt
  omega

theorem otherNeighbor_unique {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    {prev cur z : W} (h : S.Adj prev cur) (hz : S.Adj cur z) (hne : z ≠ prev) :
    otherNeighbor N prev cur h = some ⟨z, hz⟩ := by
  let q := N.port cur ⟨prev, h.symm⟩
  let qz := N.port cur ⟨z, hz⟩
  have hqne : qz ≠ q := fun heq ↦ hne (congrArg Subtype.val ((N.port cur).injective heq))
  have h2 : S.degree cur = 2 := by
    have hle := hdeg cur
    have h1 := q.isLt
    have h2' := qz.isLt
    have hval : qz.val ≠ q.val := fun hv ↦ hqne (Fin.ext hv)
    omega
  unfold otherNeighbor
  rw [dite_eq_left h2]
  dsimp only
  congr 1
  apply (N.port cur).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h1 := q.isLt
  have h2' := qz.isLt
  have hval : qz.val ≠ q.val := fun hv ↦ hqne (Fin.ext hv)
  dsimp only [q, qz] at h1 h2' hval ⊢
  omega

/-- Exact `t`-hop straight-through walk starting by stepping from `prev` into `cur`, hitting `A`
for the first time after `t` additional hops (`t + 1` edges total). -/
@[expose] noncomputable def walkExact {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) :
    ℕ → (prev cur : W) → S.Adj prev cur → Option W
  | 0, _, cur, _ => if A cur then some cur else none
  | t + 1, prev, cur, h =>
    if A cur then none
    else match otherNeighbor N prev cur h with
      | none => none
      | some z => walkExact N A t cur z.1 z.2

/-- First hit in `A` along a straight-through walk stepping from `prev` into `cur`, taking at most
`fuel` additional hops (`1` to `fuel + 1` edges total). -/
@[expose] noncomputable def walkFirst {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) :
    ℕ → (prev cur : W) → S.Adj prev cur → Option W
  | 0, _, cur, _ => if A cur then some cur else none
  | fuel + 1, prev, cur, h =>
    if A cur then some cur
    else match otherNeighbor N prev cur h with
      | none => none
      | some z => walkFirst N A fuel cur z.1 z.2

/-- Base-step (`0`-hop) equation for `walkExact`. -/
theorem walkExact_zero {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) (prev cur : W) (h : S.Adj prev cur) :
    walkExact N A 0 prev cur h = if A cur then some cur else none :=
  rfl

/-- Inductive-step (`t + 1`-hop) equation for `walkExact`. -/
theorem walkExact_succ {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) (t : ℕ) (prev cur : W) (h : S.Adj prev cur) :
    walkExact N A (t + 1) prev cur h =
      if A cur then none
      else match otherNeighbor N prev cur h with
        | none => none
        | some z => walkExact N A t cur z.1 z.2 :=
  rfl

/-- Base-step (`0`-fuel) equation for `walkFirst`. -/
theorem walkFirst_zero {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) (prev cur : W) (h : S.Adj prev cur) :
    walkFirst N A 0 prev cur h = if A cur then some cur else none :=
  rfl

/-- Inductive-step (`fuel + 1`) equation for `walkFirst`. -/
theorem walkFirst_succ {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) (fuel : ℕ) (prev cur : W) (h : S.Adj prev cur) :
    walkFirst N A (fuel + 1) prev cur h =
      if A cur then some cur
      else match otherNeighbor N prev cur h with
        | none => none
        | some z => walkFirst N A fuel cur z.1 z.2 :=
  rfl

theorem walkExact_unique {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) :
    ∀ {t₁ t₂ prev cur h w₁ w₂},
      walkExact N A t₁ prev cur h = some w₁ →
      walkExact N A t₂ prev cur h = some w₂ → t₁ = t₂ ∧ w₁ = w₂
  | 0, 0, _, cur, _, w₁, w₂, h₁, h₂ => by
    simp only [walkExact] at h₁ h₂
    split_ifs at h₁ h₂ with ha
    exact ⟨rfl, Option.some.inj (h₁.symm.trans h₂)⟩
  | 0, t₂ + 1, _, cur, _, _, _, h₁, h₂ => by
    simp only [walkExact] at h₁ h₂
    split_ifs at h₁ h₂
  | t₁ + 1, 0, _, cur, _, _, _, h₁, h₂ => by
    simp only [walkExact] at h₁ h₂
    split_ifs at h₁ h₂
  | t₁ + 1, t₂ + 1, prev, cur, h, w₁, w₂, h₁, h₂ => by
    simp only [walkExact] at h₁ h₂
    split_ifs at h₁ h₂ with ha
    cases ho : otherNeighbor N prev cur h with
    | none => rw [ho] at h₁; cases h₁
    | some z =>
      rw [ho] at h₁ h₂
      obtain ⟨ht, hw⟩ := walkExact_unique N A h₁ h₂
      exact ⟨congrArg Nat.succ ht, hw⟩

theorem walkFirst_eq_some_iff {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) :
    ∀ {fuel prev cur h w},
      walkFirst N A fuel prev cur h = some w ↔
        ∃ t ≤ fuel, walkExact N A t prev cur h = some w
  | 0, _, cur, _, w => by
    constructor
    · intro h; exact ⟨0, le_rfl, h⟩
    · rintro ⟨t, ht, h⟩
      obtain rfl : t = 0 := by omega
      exact h
  | fuel + 1, prev, cur, h, w => by
    by_cases ha : A cur = true
    · change (if A cur = true then some cur else _) = some w ↔ _
      rw [ite_eq_left ha]
      constructor
      · intro hw; exact ⟨0, Nat.zero_le _, by simp [walkExact, ha, hw]⟩
      · rintro ⟨t, _, ht⟩
        cases t with
        | zero => simpa [walkExact, ha] using ht
        | succ t => simp [walkExact, ha] at ht
    · change (if A cur = true then some cur else _) = some w ↔ _
      rw [ite_eq_right ha]
      cases ho : otherNeighbor N prev cur h with
      | none =>
        constructor
        · intro h'; cases h'
        · rintro ⟨t, _, ht⟩
          cases t with
          | zero => simp [walkExact, ha] at ht
          | succ t => simp [walkExact, ha, ho] at ht
      | some z =>
        dsimp only
        refine (walkFirst_eq_some_iff N A (h := z.2)).trans ?_
        constructor
        · rintro ⟨t, ht, hwx⟩
          exact ⟨t + 1, Nat.succ_le_succ ht, by simp [walkExact, ha, ho, hwx]⟩
        · rintro ⟨t, ht, hwx⟩
          cases t with
          | zero => simp [walkExact, ha] at hwx
          | succ t =>
            simp only [walkExact, ha, ho] at hwx
            exact ⟨t, Nat.le_of_succ_le_succ ht, hwx⟩

/-- A walk has no immediate backtracking (`x → y → x`). -/
@[expose] def NoBacktrack {W : Type*} {S : SimpleGraph W} {u v : W} (p : S.Walk u v) : Prop :=
  ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)

/-- Every strictly internal vertex of `p` lies outside `A` (`A = false`). -/
@[expose] def InternalOutside {W : Type*} {S : SimpleGraph W} (A : W → Bool) {u v : W}
    (p : S.Walk u v) : Prop :=
  ∀ i, 0 < i → i < p.length → A (p.getVert i) = false

theorem noBacktrack_reverse {W : Type*} {S : SimpleGraph W} {u v : W}
    {p : S.Walk u v} (hnb : NoBacktrack p) : NoBacktrack p.reverse := by
  intro i hi
  rw [SimpleGraph.Walk.length_reverse] at hi
  rw [SimpleGraph.Walk.getVert_reverse p i, SimpleGraph.Walk.getVert_reverse p (i + 2)]
  have h1 : p.length - (i + 2) + 2 = p.length - i := by omega
  have h2 := hnb (p.length - (i + 2)) (by omega)
  rw [h1] at h2
  exact h2.symm

theorem internalOutside_reverse {W : Type*} {S : SimpleGraph W} {A : W → Bool}
    {u v : W} {p : S.Walk u v} (hio : InternalOutside A p) : InternalOutside A p.reverse := by
  intro i hi1 hi2
  rw [SimpleGraph.Walk.length_reverse] at hi2
  rw [SimpleGraph.Walk.getVert_reverse p i]
  exact hio (p.length - i) (by omega) (by omega)

theorem noBacktrack_of_isPath {W : Type*} {S : SimpleGraph W} {u v : W}
    {p : S.Walk u v} (hp : p.IsPath) : NoBacktrack p := by
  intro i hi heq
  have h1 : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have h2 : i + 2 < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hs1 : p.support[i]'h1 = p.getVert i := by
    have := SimpleGraph.Walk.getVert_eq_support_getElem? p (by omega : i ≤ p.length)
    rw [List.getElem?_eq_getElem h1] at this
    exact (Option.some.inj this).symm
  have hs2 : p.support[i + 2]'h2 = p.getVert (i + 2) := by
    have := SimpleGraph.Walk.getVert_eq_support_getElem? p (by omega : i + 2 ≤ p.length)
    rw [List.getElem?_eq_getElem h2] at this
    exact (Option.some.inj this).symm
  have hidx := (List.Nodup.getElem_inj_iff hp.support_nodup).1 (hs1.trans (heq.trans hs2.symm))
  omega

theorem walkExact_to_walk {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (A : W → Bool) :
    ∀ {t prev cur h w}, walkExact N A t prev cur h = some w →
      A w = true ∧
      ∃ p : S.Walk prev w,
        p.length = t + 1 ∧ NoBacktrack p ∧ InternalOutside A p ∧ p.getVert 1 = cur
  | 0, prev, cur, h, w, hwx => by
    simp only [walkExact] at hwx
    split_ifs at hwx with ha
    obtain rfl := Option.some.inj hwx
    refine ⟨ha, .cons h .nil, rfl, ?_, ?_, by simp⟩
    · intro i hi; simp at hi
    · intro i h1 h2; simp at h2; omega
  | t + 1, prev, cur, h, w, hwx => by
    simp only [walkExact] at hwx
    split_ifs at hwx with ha
    have hcur_f : A cur = false := Bool.eq_false_iff.2 ha
    cases ho : otherNeighbor N prev cur h with
    | none => rw [ho] at hwx; cases hwx
    | some z =>
      rw [ho] at hwx
      obtain ⟨haw, q, hqlen, hqnb, hqio, hq1⟩ := walkExact_to_walk N A hwx
      refine ⟨haw, .cons h q, by simp [hqlen], ?_, ?_, by simp⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ, hq1]
          exact (otherNeighbor_ne N ho).symm
        | succ i =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          exact hqnb i (by simp only [SimpleGraph.Walk.length_cons] at hi; omega)
      · intro i h1 h2
        cases i with
        | zero => omega
        | succ i =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          cases i with
          | zero => simpa using hcur_f
          | succ j =>
            exact hqio (j + 1) (by omega)
              (by simp only [SimpleGraph.Walk.length_cons] at h2; omega)

theorem walkExact_of_walk {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) (A : W → Bool) :
    ∀ {u w : W} (p : S.Walk u w) {t : ℕ},
      p.length = t + 1 → NoBacktrack p → InternalOutside A p → A w = true →
      ∃ h : S.Adj u (p.getVert 1), walkExact N A t u (p.getVert 1) h = some w
  | _, _, .nil, _, hlen, _, _, _ => by simp at hlen
  | u, w, .cons h₁ .nil, t, hlen, _, _, haw => by
    obtain rfl : t = 0 := by simp at hlen; omega
    exact ⟨h₁, by simp [walkExact, haw]⟩
  | u, w, .cons (v := v) h₁ (.cons (v := z) h₂ rest), t, hlen, hnb, hio, haw => by
    cases t with
    | zero => simp at hlen
    | succ t =>
      have huv_ne : z ≠ u := by simpa using (hnb 0 (by simp)).symm
      have hv_f : A v = false := by simpa using hio 1 (by omega) (by simp)
      have ho : otherNeighbor N u v h₁ = some ⟨z, h₂⟩ :=
        otherNeighbor_unique N hdeg h₁ h₂ huv_ne
      have hnb' : NoBacktrack (.cons h₂ rest) := fun i hi ↦ by
        simp only [SimpleGraph.Walk.length_cons] at hi
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hnb (i + 1) (by simp; omega)
      have hio' : InternalOutside A (.cons h₂ rest) := fun i h1 h2 ↦ by
        simp only [SimpleGraph.Walk.length_cons] at h2
        simpa [SimpleGraph.Walk.getVert_cons_succ] using hio (i + 1) (by omega) (by simp; omega)
      obtain ⟨h', hwx⟩ := walkExact_of_walk N hdeg A (.cons h₂ rest) (t := t)
        (by simp only [SimpleGraph.Walk.length_cons] at hlen ⊢; omega) hnb' hio' haw
      have hwx' : walkExact N A t v z h₂ = some w := by
        simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using hwx
      refine ⟨h₁, ?_⟩
      change walkExact N A (t + 1) u v h₁ = some w
      simp only [walkExact, hv_f, Bool.false_eq_true, ↓reduceIte, ho]
      exact hwx'

theorem walkExact_symm {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) {A : W → Bool}
    {t : ℕ} {u v w : W} {h : S.Adj u v} (hau : A u = true)
    (hwx : walkExact N A t u v h = some w) :
    ∃ (y : W) (hy : S.Adj w y), walkExact N A t w y hy = some u := by
  obtain ⟨_, p, hplen, hpnb, hpio, _⟩ := walkExact_to_walk N A hwx
  obtain ⟨h', hwx'⟩ := walkExact_of_walk N hdeg A p.reverse (t := t)
    (by rw [SimpleGraph.Walk.length_reverse, hplen])
    (noBacktrack_reverse hpnb) (internalOutside_reverse hpio) hau
  exact ⟨p.reverse.getVert 1, h', hwx'⟩

/-- Virtual graph `G_j` on `W` connecting distinct vertices in `A` joined by a straight-through
path in `S` of length `1 ≤ L ≤ R` whose internal vertices lie outside `A` (`R ≥ 1`). -/
@[expose] noncomputable def rulingGraph {W : Type*} {S : SimpleGraph W} [S.LocallyFinite]
    (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2) (A : W → Bool) (R : ℕ) :
    SimpleGraph W where
  Adj u v := u ≠ v ∧ A u = true ∧ A v = true ∧
    ∃ (p : Fin (S.degree u)),
      walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2 = some v
  symm := ⟨by
    rintro u v ⟨hne, hau, hav, p, hwf⟩
    obtain ⟨t, ht, hwx⟩ := (walkFirst_eq_some_iff N A).1 hwf
    obtain ⟨y, hy, hwx'⟩ := walkExact_symm N hdeg hau hwx
    refine ⟨hne.symm, hav, hau, N.port v ⟨y, hy⟩, ?_⟩
    have heq : (N.port v).symm (N.port v ⟨y, hy⟩) = ⟨y, hy⟩ := (N.port v).symm_apply_apply _
    have hgen : ∀ (z : S.neighborSet v), z = ⟨y, hy⟩ →
        walkFirst N A (R - 1) v z.1 z.2 = some u := by
      rintro _ rfl; exact (walkFirst_eq_some_iff N A).2 ⟨t, ht, hwx'⟩
    exact hgen _ heq⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem rulingGraph_maxDegree_le_two {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S)
    (hdeg : ∀ w, S.degree w ≤ 2) (A : W → Bool) (R : ℕ)
    [DecidableRel (rulingGraph N hdeg A R).Adj] :
    (rulingGraph N hdeg A R).maxDegree ≤ 2 := by
  classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun u ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : Fin (S.degree u) → Option W := fun p ↦
    walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2
  have hsub : (rulingGraph N hdeg A R).neighborFinset u ⊆
      (Finset.univ.image f).biUnion fun o ↦ o.toFinset := by
    intro v hv
    obtain ⟨_, _, _, p, hp⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hv
    exact Finset.mem_biUnion.2 ⟨some v, Finset.mem_image.2 ⟨p, Finset.mem_univ p, hp⟩, by simp⟩
  calc ((rulingGraph N hdeg A R).neighborFinset u).card
      ≤ ((Finset.univ.image f).biUnion fun o ↦ o.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ o ∈ Finset.univ.image f, o.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _o ∈ Finset.univ.image f, 1 := Finset.sum_le_sum fun o _ ↦ by cases o <;> simp
    _ = (Finset.univ.image f).card := by simp
    _ ≤ (Finset.univ : Finset (Fin (S.degree u))).card := Finset.card_image_le
    _ = S.degree u := by simp
    _ ≤ 2 := hdeg u

/-! ### Boundedness and 8-Word Encoding of `Option (ColoringState 2)` -/

/-- Value bounds ensuring every field of `ColoringState 2` fits losslessly in eight `B`-bit words
(`3 ≤ B`). -/
def BoundedColoringState (B : ℕ) (s : ColoringState 2) : Prop :=
  s.uid < 2 ^ B ∧
  s.nbrUIDs.length ≤ 2 ∧
  (∀ y ∈ s.nbrUIDs, y < 2 ^ B) ∧
  (∀ i : Fin 2, s.slotColor i < 2 ^ B) ∧
  s.mergedColor < 8 * 2 ^ B

private theorem two_mul_lt_two_pow {B : ℕ} (hB : 3 ≤ B) : 2 * B < 2 ^ B := by
  induction B with
  | zero => omega
  | succ B ih =>
    by_cases h3 : B = 2
    · subst h3; decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ]; omega

private theorem greedyStep_lt_max (Δ own : ℕ) (nbrs : Finset ℕ) (M : ℕ)
    (h1 : own < M) (h2 : Δ + 1 ≤ M) : greedyStep Δ own nbrs < M := by
  unfold greedyStep
  split_ifs
  · exact lt_of_lt_of_le (firstFreeColor_lt Δ nbrs) h2
  · exact h1

/-- Every round of `deltaPlusOneColoring 2 C` on a degree-`≤ 2` graph with unique IDs below
`C ≤ 2 ^ B` (`3 ≤ B`) preserves `BoundedColoringState B` and `state.uid = uid u`. -/
theorem deltaPlusOneColoring_bounded {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hΔ : H.maxDegree ≤ 2)
    {B C : ℕ} (hB : 3 ≤ B) (hCB : C ≤ 2 ^ B)
    {uid : W → ℕ} (huid_inj : Function.Injective uid) (huid_lt : ∀ w, uid w < C) :
    ∀ r u,
      let s := (deltaPlusOneColoring 2 C).state H uid r u
      BoundedColoringState B s ∧
      s.uid = uid u ∧
      (1 ≤ r → s.nbrUIDs = ((H.neighborFinset u).val.map uid).sort (· ≤ ·)) ∧
      (r ≤ 1 + Nat.logStar C → s.mergedColor = 0) ∧
      (r ≤ 1 + Nat.logStar C + 15 → s.mergedColor < 2 ^ B) ∧
      (1 ≤ r → r ≤ 1 + Nat.logStar C → ∀ (i : Fin 2) (w : W), H.Adj u w →
        (((H.neighborFinset u).val.map uid).sort (· ≤ ·))[i.val]? = some (uid w) →
        s.slotColor i ≠ ((deltaPlusOneColoring 2 C).state H uid r w).slotColor i) := by
  classical
  have h8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  have h2B : 2 * B < 2 ^ B := two_mul_lt_two_pow hB
  intro r
  induction r with
  | zero =>
    intro u
    have hu_lt : uid u < 2 ^ B := lt_of_lt_of_le (huid_lt u) hCB
    have hst0 : (deltaPlusOneColoring 2 C).state H uid 0 u =
        { uid := uid u, nbrUIDs := [], slotColor := fun _ ↦ uid u, mergedColor := 0 } := rfl
    rw [hst0]
    refine ⟨⟨hu_lt, by simp, by simp, fun _ ↦ hu_lt, by dsimp only; omega⟩, rfl,
      fun h ↦ by omega, fun _ ↦ rfl, fun _ ↦ by dsimp only; omega, fun h ↦ by omega⟩
  | succ r ih =>
    intro u
    set st := (deltaPlusOneColoring 2 C).state H uid r
    have hst_succ : ∀ w, (deltaPlusOneColoring 2 C).state H uid (r + 1) w =
        deltaPlusOneStep 2 C r (st w) ((H.neighborFinset w).val.map st) := fun _ ↦ rfl
    rcases ih u with ⟨⟨huid_u, hlen_u, hmem_u, hslot_u, hm_u⟩, hux_u, hnbr_u, hm0_u, hm1_u, hprop_u⟩
    have hsort_len : ∀ w, (((H.neighborFinset w).val.map uid).sort (· ≤ ·)).length ≤ 2 := fun w ↦ by
      rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact (H.degree_le_maxDegree w).trans hΔ
    have hsort_mem : ∀ w y, y ∈ ((H.neighborFinset w).val.map uid).sort (· ≤ ·) → y < 2 ^ B := by
      intro w y hy
      rw [Multiset.mem_sort, Multiset.mem_map] at hy
      obtain ⟨z, _, rfl⟩ := hy
      exact lt_of_lt_of_le (huid_lt z) hCB
    rw [hst_succ u]
    dsimp only [deltaPlusOneStep]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte]
      have hmap : ((H.neighborFinset u).val.map st).map ColoringState.uid =
          (H.neighborFinset u).val.map uid := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun w _ ↦ (ih w).2.1
      refine ⟨⟨huid_u, hmap ▸ hsort_len u, fun y hy ↦ hsort_mem u y (hmap ▸ hy), hslot_u, hm_u⟩,
        hux_u, fun _ ↦ by rw [hmap], fun _ ↦ hm0_u (by omega), fun _ ↦ hm1_u (by omega), ?_⟩
      intro _ _ i w huw _
      change uid u ≠ uid w
      exact fun heq ↦ H.ne_of_adj huw (huid_inj heq)
    · simp only [hr0, ↓reduceIte]
      by_cases hrK : r < 1 + Nat.logStar C
      · rw [dite_eq_left hrK]
        have hr1 : 1 ≤ r := by omega
        have hnbr_eq := hnbr_u hr1
        have htarget : ∀ (w : W) (i : Fin 2) (tid : ℕ),
            (((H.neighborFinset w).val.map uid).sort (· ≤ ·))[i.val]? = some tid →
            ∃ z : W, H.Adj w z ∧ uid z = tid ∧
              ((((H.neighborFinset w).val.map st).filterMap fun m ↦
                if m.uid = tid then some (m.slotColor i) else none).sort (· ≤ ·)).headD 0 =
                (st z).slotColor i := by
          intro w i tid hopt
          have hmem_sort : tid ∈ ((H.neighborFinset w).val.map uid).sort (· ≤ ·) :=
            List.mem_of_getElem? hopt
          rw [Multiset.mem_sort, Multiset.mem_map] at hmem_sort
          obtain ⟨z, hz_mem, hz_uid⟩ := hmem_sort
          have hwz : H.Adj w z := (H.mem_neighborFinset w z).1 hz_mem
          refine ⟨z, hwz, hz_uid, ?_⟩
          have hmem_v : z ∈ (H.neighborFinset w).val := hz_mem
          have hnd_v : (H.neighborFinset w).val.Nodup := (H.neighborFinset w).nodup
          rw [← Multiset.cons_erase hmem_v] at hnd_v ⊢
          obtain ⟨hz_not, _⟩ := Multiset.nodup_cons.1 hnd_v
          rw [Multiset.map_cons, Multiset.filterMap_cons, (ih z).2.1, hz_uid]
          simp only [↓reduceIte, Option.map_some, Option.getD_some]
          have hzero : ((((H.neighborFinset w).val.erase z).map st).filterMap fun m ↦
              if m.uid = tid then some (m.slotColor i) else none) = 0 := by
            refine Multiset.eq_zero_of_forall_notMem fun c hc ↦ ?_
            obtain ⟨m, hm, hfm⟩ := (Multiset.mem_filterMap _ _).1 hc
            obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hm
            have hne : z' ≠ z := fun h ↦ hz_not (h ▸ hz')
            rw [(ih z').2.1] at hfm
            have hne_uid : uid z' ≠ tid := by rw [← hz_uid]; exact huid_inj.ne hne
            simp [hne_uid] at hfm
          rw [hzero, add_zero, Multiset.sort_singleton]
          rfl
        have hslot_lt' : ∀ i : Fin 2,
            (match (st u).nbrUIDs[i.val]? with
              | none => cvColor ((st u).slotColor i) (if (st u).slotColor i = 0 then 1 else 0)
              | some tid =>
                cvColor ((st u).slotColor i)
                  (((((H.neighborFinset u).val.map st).filterMap fun m ↦
                    if m.uid = tid then some (m.slotColor i) else none).sort (· ≤ ·)).headD 0)) <
              2 ^ B := by
          intro i
          rw [hnbr_eq]
          cases hopt : (((H.neighborFinset u).val.map uid).sort (· ≤ ·))[i.val]? with
          | none =>
            have ha := hslot_u i
            split_ifs with h0
            · exact lt_trans (cvColor_lt_of_lt_two_pow (by omega) ha (by omega)) h2B
            · exact lt_trans (cvColor_lt_of_lt_two_pow (by omega) ha (by omega)) h2B
          | some tid =>
            obtain ⟨z, huz, hz_uid, ht_eq⟩ := htarget u i tid hopt
            dsimp only
            rw [ht_eq]
            have hne := hprop_u hr1 (by omega) i z huz (hz_uid.symm ▸ hopt)
            exact lt_trans (cvColor_lt_of_lt_two_pow hne (hslot_u i) ((ih z).1.2.2.2.1 i)) h2B
        refine ⟨⟨huid_u, hlen_u, hmem_u, hslot_lt', hm_u⟩, hux_u, fun _ ↦ hnbr_eq,
          fun _ ↦ hm0_u (by omega), fun _ ↦ hm1_u (by omega), ?_⟩
        intro _ _ i w huw hopt
        rw [hst_succ w]
        dsimp only [deltaPlusOneStep]
        simp only [hr0, ↓reduceIte, hrK, ↓reduceDIte]
        rw [hnbr_eq, hopt]
        dsimp only
        obtain ⟨z, _, hz_uid, ht_eq⟩ := htarget u i (uid w) hopt
        obtain rfl : z = w := huid_inj hz_uid
        rw [ht_eq]
        have hne := hprop_u hr1 (by omega) i z huw hopt
        cases (st z).nbrUIDs[i.val]? <;> exact cvColor_ne hne
      · rw [dite_eq_right hrK]
        by_cases hphase : r < 1 + Nat.logStar C + 2 * (5 * (2 + 1))
        · rw [dite_eq_left hphase]
          set offset := r - (1 + Nat.logStar C)
          set k := offset / 15
          set j := offset % 15
          have hval_lt : (if j = 0 then 6 * (st u).mergedColor +
              (st u).slotColor ⟨k, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
              else (st u).mergedColor) <
              (if r < 1 + Nat.logStar C + 15 then 2 ^ B else 8 * 2 ^ B) := by
            by_cases hfirst : r < 1 + Nat.logStar C + 15
            · rw [ite_eq_left hfirst]
              by_cases hj0 : j = 0
              · rw [ite_eq_left hj0]
                have hr_eq : r = 1 + Nat.logStar C := by omega
                rw [hm0_u (by omega), mul_zero, zero_add]
                exact hslot_u _
              · rw [ite_eq_right hj0]
                exact hm1_u (by omega)
            · rw [ite_eq_right hfirst]
              by_cases hj0 : j = 0
              · rw [ite_eq_left hj0]
                have hr_eq : r = 1 + Nat.logStar C + 15 := by omega
                have h1 := hm1_u (by omega)
                have h2 := hslot_u ⟨k, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
                omega
              · rw [ite_eq_right hj0]
                exact hm_u
          have hm_new_lt_big : ∀ nbrs, greedyStep 2
              (if j = 0 then 6 * (st u).mergedColor +
                (st u).slotColor ⟨k, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
              else (st u).mergedColor) nbrs < 8 * 2 ^ B := fun nbrs ↦ by
            refine greedyStep_lt_max 2 _ nbrs (8 * 2 ^ B) ?_ (by omega)
            by_cases hfirst : r < 1 + Nat.logStar C + 15
            · rw [ite_eq_left hfirst] at hval_lt; omega
            · rwa [ite_eq_right hfirst] at hval_lt
          refine ⟨⟨huid_u, hlen_u, hmem_u, hslot_u, ?_⟩, hux_u,
            fun _ ↦ hnbr_u (by omega), fun h ↦ by omega, fun hle ↦ ?_, fun _ h ↦ by omega⟩
          · dsimp only
            split_ifs with hj0
            · simpa [hj0] using hm_new_lt_big _
            · simpa [hj0] using hm_new_lt_big _
          · have hfirst : r < 1 + Nat.logStar C + 15 := by omega
            rw [ite_eq_left hfirst] at hval_lt
            dsimp only
            split_ifs with hj0
            · exact greedyStep_lt_max 2 _ _ (2 ^ B) (by simpa [hj0] using hval_lt) (by omega)
            · exact greedyStep_lt_max 2 _ _ (2 ^ B) (by simpa [hj0] using hval_lt) (by omega)
        · rw [dite_eq_right hphase]
          refine ⟨⟨huid_u, hlen_u, hmem_u, hslot_u, hm_u⟩, hux_u,
            fun _ ↦ hnbr_u (by omega), fun h ↦ by omega, fun h ↦ by omega, fun _ h ↦ by omega⟩

/-- Encode `Option (ColoringState 2)` into eight base-`2 ^ B` digits (`Fin (2 ^ (8 * B))`).
`none` maps to `0`; `some s` has digit `1` equal to `1 + s.nbrUIDs.length ∈ {1, 2, 3}`, hence is
always nonzero. -/
@[expose] def encodeOptColoringState (B : ℕ) : Option (ColoringState 2) → Fin (2 ^ (8 * B))
  | none => ⟨0, Nat.two_pow_pos _⟩
  | some s =>
    let D := 2 ^ B
    let d0 := s.uid % D
    let d1 := (1 + s.nbrUIDs.length) % D
    let d2 := s.nbrUIDs.getD 0 0 % D
    let d3 := s.nbrUIDs.getD 1 0 % D
    let d4 := s.slotColor 0 % D
    let d5 := s.slotColor 1 % D
    let d6 := s.mergedColor % D
    let d7 := (s.mergedColor / D) % D
    let v := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
      d6 * D ^ 6 + d7 * D ^ 7
    if hv : v < 2 ^ (8 * B) then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos _⟩

/-- Decode an eight-word message in `Fin (2 ^ (8 * B))` back to `Option (ColoringState 2)`. -/
@[expose] def decodeOptColoringState (B : ℕ) (m : Fin (2 ^ (8 * B))) :
    Option (ColoringState 2) :=
  let D := 2 ^ B
  let d0 := m.val % D
  let d1 := (m.val / D) % D
  let d2 := (m.val / D ^ 2) % D
  let d3 := (m.val / D ^ 3) % D
  let d4 := (m.val / D ^ 4) % D
  let d5 := (m.val / D ^ 5) % D
  let d6 := (m.val / D ^ 6) % D
  let d7 := (m.val / D ^ 7) % D
  if d1 = 0 then none
  else
    let nbrs : List ℕ :=
      if d1 = 1 then []
      else if d1 = 2 then [d2]
      else [d2, d3]
    some
      { uid := d0
        nbrUIDs := nbrs
        slotColor := fun i ↦ if i.val = 0 then d4 else d5
        mergedColor := d6 + d7 * D }

theorem decodeOptColoringState_zero (B : ℕ) :
    decodeOptColoringState B ⟨0, Nat.two_pow_pos _⟩ = none := by
  simp [decodeOptColoringState]

private theorem add_mul_lt_pow {D k a b : ℕ} (ha : a < D ^ k) (hb : b < D) :
    a + b * D ^ k < D ^ (k + 1) := by
  have hb1 : b + 1 ≤ D := hb
  calc a + b * D ^ k < D ^ k + b * D ^ k := Nat.add_lt_add_right ha _
    _ = (b + 1) * D ^ k := by ring
    _ ≤ D * D ^ k := Nat.mul_le_mul_right _ hb1
    _ = D ^ (k + 1) := by rw [pow_succ']

private theorem digit_extract {D k a b c : ℕ} (ha : a < D ^ k) (hb : b < D) :
    ((a + b * D ^ k + c * D ^ (k + 1)) / D ^ k) % D = b := by
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hDk : 0 < D ^ k := pow_pos hD k
  have hsplit : a + b * D ^ k + c * D ^ (k + 1) = a + (b + c * D) * D ^ k := by
    rw [pow_succ]; ring
  rw [hsplit, Nat.add_mul_div_right _ _ hDk, Nat.div_eq_of_lt ha, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem eight_digit_decode (D d0 d1 d2 d3 d4 d5 d6 d7 : ℕ)
    (h0 : d0 < D) (h1 : d1 < D) (h2 : d2 < D) (h3 : d3 < D)
    (h4 : d4 < D) (h5 : d5 < D) (h6 : d6 < D) (h7 : d7 < D) :
    let v := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
      d6 * D ^ 6 + d7 * D ^ 7
    v < D ^ 8 ∧
    v % D = d0 ∧ (v / D) % D = d1 ∧ (v / D ^ 2) % D = d2 ∧ (v / D ^ 3) % D = d3 ∧
    (v / D ^ 4) % D = d4 ∧ (v / D ^ 5) % D = d5 ∧ (v / D ^ 6) % D = d6 ∧
    (v / D ^ 7) % D = d7 := by
  have p1 : d0 < D ^ 1 := by simpa using h0
  have p2 : d0 + d1 * D < D ^ 2 := by simpa using add_mul_lt_pow p1 h1
  have p3 : d0 + d1 * D + d2 * D ^ 2 < D ^ 3 := add_mul_lt_pow p2 h2
  have p4 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 < D ^ 4 := add_mul_lt_pow p3 h3
  have p5 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 < D ^ 5 := add_mul_lt_pow p4 h4
  have p6 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 < D ^ 6 :=
    add_mul_lt_pow p5 h5
  have p7 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
      d6 * D ^ 6 < D ^ 7 := add_mul_lt_pow p6 h6
  have p8 : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
      d6 * D ^ 6 + d7 * D ^ 7 < D ^ 8 := add_mul_lt_pow p7 h7
  refine ⟨p8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := digit_extract (k := 0) (D := D) (a := 0) (b := d0)
      (c := d1 + d2 * D + d3 * D ^ 2 + d4 * D ^ 3 + d5 * D ^ 4 + d6 * D ^ 5 + d7 * D ^ 6)
      (by simp) h0
    have heq : 0 + d0 * D ^ 0 + (d1 + d2 * D + d3 * D ^ 2 + d4 * D ^ 3 + d5 * D ^ 4 +
        d6 * D ^ 5 + d7 * D ^ 6) * D ^ 1 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    rw [heq] at h; simpa using h
  · have h := digit_extract (k := 1) (D := D) (a := d0) (b := d1)
      (c := d2 + d3 * D + d4 * D ^ 2 + d5 * D ^ 3 + d6 * D ^ 4 + d7 * D ^ 5) p1 h1
    have heq : d0 + d1 * D ^ 1 + (d2 + d3 * D + d4 * D ^ 2 + d5 * D ^ 3 + d6 * D ^ 4 +
        d7 * D ^ 5) * D ^ 2 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    rw [heq] at h; simpa using h
  · have h := digit_extract (k := 2) (D := D) (a := d0 + d1 * D) (b := d2)
      (c := d3 + d4 * D + d5 * D ^ 2 + d6 * D ^ 3 + d7 * D ^ 4) p2 h2
    have heq : d0 + d1 * D + d2 * D ^ 2 +
        (d3 + d4 * D + d5 * D ^ 2 + d6 * D ^ 3 + d7 * D ^ 4) * D ^ 3 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    simpa [heq] using h
  · have h := digit_extract (k := 3) (D := D) (a := d0 + d1 * D + d2 * D ^ 2) (b := d3)
      (c := d4 + d5 * D + d6 * D ^ 2 + d7 * D ^ 3) p3 h3
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 +
        (d4 + d5 * D + d6 * D ^ 2 + d7 * D ^ 3) * D ^ 4 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    simpa [heq] using h
  · have h := digit_extract (k := 4) (D := D)
      (a := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3) (b := d4)
      (c := d5 + d6 * D + d7 * D ^ 2) p4 h4
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 +
        (d5 + d6 * D + d7 * D ^ 2) * D ^ 5 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    simpa [heq] using h
  · have h := digit_extract (k := 5) (D := D)
      (a := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4) (b := d5)
      (c := d6 + d7 * D) p5 h5
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        (d6 + d7 * D) * D ^ 6 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    simpa [heq] using h
  · have h := digit_extract (k := 6) (D := D)
      (a := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5) (b := d6)
      (c := d7) p6 h6
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := rfl
    simpa [heq] using h
  · have h := digit_extract (k := 7) (D := D)
      (a := d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 + d6 * D ^ 6)
      (b := d7) (c := 0) p7 h7
    have heq : d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 + 0 * D ^ 8 =
        d0 + d1 * D + d2 * D ^ 2 + d3 * D ^ 3 + d4 * D ^ 4 + d5 * D ^ 5 +
        d6 * D ^ 6 + d7 * D ^ 7 := by ring
    simpa [heq] using h

theorem encodeOptColoringState_spec {B : ℕ} (hB : 3 ≤ B) {s : ColoringState 2}
    (hs : BoundedColoringState B s) :
    (encodeOptColoringState B (some s)).val ≠ 0 ∧
    decodeOptColoringState B (encodeOptColoringState B (some s)) = some s := by
  obtain ⟨huid, hlen, hmem, hslot, hm⟩ := hs
  have hD8 : 8 ≤ 2 ^ B := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right two_pos hB)
  have hD0 : 0 < 2 ^ B := by omega
  have hd0 : s.uid % 2 ^ B = s.uid := Nat.mod_eq_of_lt huid
  have hd1 : (1 + s.nbrUIDs.length) % 2 ^ B = 1 + s.nbrUIDs.length :=
    Nat.mod_eq_of_lt (by omega)
  have hd2_lt : s.nbrUIDs.getD 0 0 < 2 ^ B := by
    cases hl : s.nbrUIDs with
    | nil => simp
    | cons a t => exact hmem a (by rw [hl]; simp)
  have hd3_lt : s.nbrUIDs.getD 1 0 < 2 ^ B := by
    cases hl : s.nbrUIDs with
    | nil => simp
    | cons a t =>
      cases ht : t with
      | nil => simp
      | cons b t' => exact hmem b (by rw [hl, ht]; simp)
  have hd2 : s.nbrUIDs.getD 0 0 % 2 ^ B = s.nbrUIDs.getD 0 0 := Nat.mod_eq_of_lt hd2_lt
  have hd3 : s.nbrUIDs.getD 1 0 % 2 ^ B = s.nbrUIDs.getD 1 0 := Nat.mod_eq_of_lt hd3_lt
  have hd4 : s.slotColor 0 % 2 ^ B = s.slotColor 0 := Nat.mod_eq_of_lt (hslot 0)
  have hd5 : s.slotColor 1 % 2 ^ B = s.slotColor 1 := Nat.mod_eq_of_lt (hslot 1)
  have hd7_lt : s.mergedColor / 2 ^ B < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul hD0]; nlinarith
  have hd7 : (s.mergedColor / 2 ^ B) % 2 ^ B = s.mergedColor / 2 ^ B := Nat.mod_eq_of_lt hd7_lt
  obtain ⟨hv_lt', e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
    eight_digit_decode (2 ^ B) s.uid (1 + s.nbrUIDs.length) (s.nbrUIDs.getD 0 0)
      (s.nbrUIDs.getD 1 0) (s.slotColor 0) (s.slotColor 1)
      (s.mergedColor % 2 ^ B) (s.mergedColor / 2 ^ B)
      huid (by omega) hd2_lt hd3_lt (hslot 0) (hslot 1) (Nat.mod_lt _ hD0) hd7_lt
  have hv_lt : s.uid + (1 + s.nbrUIDs.length) * 2 ^ B + s.nbrUIDs.getD 0 0 * (2 ^ B) ^ 2 +
      s.nbrUIDs.getD 1 0 * (2 ^ B) ^ 3 + s.slotColor 0 * (2 ^ B) ^ 4 +
      s.slotColor 1 * (2 ^ B) ^ 5 + s.mergedColor % 2 ^ B * (2 ^ B) ^ 6 +
      s.mergedColor / 2 ^ B * (2 ^ B) ^ 7 < 2 ^ (8 * B) := by
    have hpow : (2 ^ B) ^ 8 = 2 ^ (8 * B) := by rw [← pow_mul, Nat.mul_comm]
    exact hpow ▸ hv_lt'
  have henc : encodeOptColoringState B (some s) =
      ⟨s.uid + (1 + s.nbrUIDs.length) * 2 ^ B + s.nbrUIDs.getD 0 0 * (2 ^ B) ^ 2 +
        s.nbrUIDs.getD 1 0 * (2 ^ B) ^ 3 + s.slotColor 0 * (2 ^ B) ^ 4 +
        s.slotColor 1 * (2 ^ B) ^ 5 + s.mergedColor % 2 ^ B * (2 ^ B) ^ 6 +
        s.mergedColor / 2 ^ B * (2 ^ B) ^ 7, hv_lt⟩ := by
    dsimp only [encodeOptColoringState]
    rw [hd0, hd1, hd2, hd3, hd4, hd5, hd7]
    exact dite_eq_left hv_lt
  rw [henc]
  refine ⟨by dsimp only; positivity, ?_⟩
  dsimp only [decodeOptColoringState]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, ite_eq_right (by omega : 1 + s.nbrUIDs.length ≠ 0)]
  congr 1
  cases s with
  | mk uid_s nbr_s sc_s mc_s =>
    simp only [ColoringState.mk.injEq]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · dsimp only at hlen ⊢
      rcases nbr_s with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp
      · simp
      · simp
      · simp at hlen
    · funext i; fin_cases i <;> rfl
    · rw [Nat.mul_comm, Nat.mod_add_div]

/-! ### Virtual-Graph Neighbor Multiset Deduplication -/

/-- Deduplicate up to two received `ColoringState 2` messages by `uid`, filtering out self-loops
with `m.uid = myUid`. -/
@[expose] def dedupNbrMsgs (myUid : ℕ) (m0 m1 : Option (ColoringState 2)) :
    Multiset (ColoringState 2) :=
  let f (o : Option (ColoringState 2)) := o.filter fun m ↦ decide (m.uid ≠ myUid)
  match f m0, f m1 with
  | none, none => 0
  | some a, none => {a}
  | none, some b => {b}
  | some a, some b => if a.uid = b.uid then {a} else {a, b}

private theorem dedupNbrMsgs_aux {W : Type*} [DecidableEq W]
    {uid : W → ℕ} (huid_inj : Function.Injective uid)
    (st : W → ColoringState 2) (huid_st : ∀ w, (st w).uid = uid w)
    (u : W) (w0 w1 : Option W) :
    dedupNbrMsgs (uid u) (w0.map st) (w1.map st) =
      (((w0.filter fun w ↦ decide (w ≠ u)).toFinset ∪
        (w1.filter fun w ↦ decide (w ≠ u)).toFinset).val).map st := by
  have hf : ∀ o : Option W,
      (o.map st).filter (fun m ↦ decide (m.uid ≠ uid u)) =
      (o.filter fun w ↦ decide (w ≠ u)).map st := by
    intro o
    cases o with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.filter_some, huid_st a]
      by_cases hau : a = u
      · subst hau; simp
      · simp [hau, huid_inj.ne hau]
  dsimp only [dedupNbrMsgs]
  rw [hf w0, hf w1]
  cases h0 : w0.filter (fun w ↦ decide (w ≠ u)) with
  | none =>
    cases h1 : w1.filter (fun w ↦ decide (w ≠ u)) with
    | none => simp
    | some b => simp
  | some a =>
    cases h1 : w1.filter (fun w ↦ decide (w ≠ u)) with
    | none => simp
    | some b =>
      simp only [Option.map_some, Option.toFinset_some, huid_st a, huid_st b]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right (huid_inj.ne hab)]
        have hmem : a ∉ ({b} : Finset W) := by simp [hab]
        have hunion : ({a} ∪ {b} : Finset W) = insert a {b} := rfl
        rw [hunion, Finset.insert_val_of_notMem hmem, Multiset.map_cons]
        rfl

theorem dedupNbrMsgs_eq_neighborFinset {W : Type*} [Fintype W]
    {S : SimpleGraph W} [S.LocallyFinite] (N : PortNumbering S) (hdeg : ∀ w, S.degree w ≤ 2)
    (A : W → Bool) (R : ℕ) [DecidableRel (rulingGraph N hdeg A R).Adj]
    {uid : W → ℕ} (huid_inj : Function.Injective uid)
    (st : W → ColoringState 2) (huid_st : ∀ w, (st w).uid = uid w)
    {u : W} (hau : A u = true) :
    let w0 : Option W :=
      if h0 : 0 < S.degree u then
        walkFirst N A (R - 1) u ((N.port u).symm ⟨0, h0⟩).1 ((N.port u).symm ⟨0, h0⟩).2
      else none
    let w1 : Option W :=
      if h1 : 1 < S.degree u then
        walkFirst N A (R - 1) u ((N.port u).symm ⟨1, h1⟩).1 ((N.port u).symm ⟨1, h1⟩).2
      else none
    dedupNbrMsgs (uid u) (w0.map st) (w1.map st) =
      ((rulingGraph N hdeg A R).neighborFinset u).val.map st := by
  classical
  intro w0 w1
  rw [dedupNbrMsgs_aux huid_inj st huid_st u w0 w1]
  congr 2
  ext v
  rw [Finset.mem_union, Option.mem_toFinset, Option.mem_toFinset, SimpleGraph.mem_neighborFinset]
  change (w0.filter (fun w ↦ decide (w ≠ u)) = some v ∨
      w1.filter (fun w ↦ decide (w ≠ u)) = some v) ↔
    u ≠ v ∧ A u = true ∧ A v = true ∧ ∃ p : Fin (S.degree u),
      walkFirst N A (R - 1) u ((N.port u).symm p).1 ((N.port u).symm p).2 = some v
  simp only [Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro (⟨h0, hne⟩ | ⟨h1, hne⟩)
    · dsimp only [w0] at h0
      split_ifs at h0 with hpos
      have hav : A v = true := by
        obtain ⟨_, _, hwx⟩ := (walkFirst_eq_some_iff N A).1 h0
        exact (walkExact_to_walk N A hwx).1
      exact ⟨hne.symm, hau, hav, ⟨0, hpos⟩, h0⟩
    · dsimp only [w1] at h1
      split_ifs at h1 with hpos
      have hav : A v = true := by
        obtain ⟨_, _, hwx⟩ := (walkFirst_eq_some_iff N A).1 h1
        exact (walkExact_to_walk N A hwx).1
      exact ⟨hne.symm, hau, hav, ⟨1, hpos⟩, h1⟩
  · rintro ⟨hne, _, _, p, hp⟩
    have hp01 : p.val = 0 ∨ p.val = 1 := by have := p.isLt; have := hdeg u; omega
    rcases hp01 with h0 | h1
    · left
      have hpos : 0 < S.degree u := by have := p.isLt; omega
      have hp_eq : p = ⟨0, hpos⟩ := Fin.ext h0
      refine ⟨?_, hne.symm⟩
      dsimp only [w0]; rw [dite_eq_left hpos, ← hp_eq]; exact hp
    · right
      have hpos : 1 < S.degree u := by have := p.isLt; omega
      have hp_eq : p = ⟨1, hpos⟩ := Fin.ext h1
      refine ⟨?_, hne.symm⟩
      dsimp only [w1]; rw [dite_eq_left hpos, ← hp_eq]; exact hp

end Papers.arxiv_2011_10014
