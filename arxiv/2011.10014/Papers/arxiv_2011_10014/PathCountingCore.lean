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

public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.PushRelabelCore

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shortest Augmenting Path Combinatorics & Layer Characterization

Core combinatorial foundations for Lemma 3.2 (`lemma:pathcounting`), Lemma 3.3 (`lemma:onephase`),
and Lemma 3.4 (`lemma:S1bound`):
- Valid port-encoded matchings `IsValidPortMatching` and their subgraphs `portMatchingSubgraph`.
- Shortest augmenting paths `IsAugPathOfLen`, `HasNoShorterAugPath`, and `augPathCount`.
- Alternating BFS layers `altLayer` and the exact layer characterization
  `isAugPathOfLen_iff_layered`.
- Top-down prefix counts `altPrefixCount` (`x_v`), bottom-up suffix counts `altSuffixCount` (`y_v`),
  degree bounds `≤ Δ^i`, exact product identity `augPathCount = x_v * y_v`, matching-edge path
  equality `augPathCount_matched_edge`, and base-`B` digit reconstruction `sum_base_digits_eq`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Port-Encoded Matchings & Shortest Augmenting Paths -/

/-- Valid (symmetric, in-subgraph) port-encoded matching on `H : G.Subgraph`. -/
@[expose] def IsValidPortMatching {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (H : G.Subgraph) (matchedPort : V → Option ℕ) : Prop :=
  ∀ u p, matchedPort u = some p → ∃ hp : p < G.degree u,
    let w := ((N.port u).symm ⟨p, hp⟩).1
    H.Adj u w ∧
    matchedPort w = some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val

/-- The subgraph of `H.spanningCoe` induced by a valid port matching `matchedPort`. -/
@[expose] def portMatchingSubgraph {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (H : G.Subgraph) (matchedPort : V → Option ℕ)
    (hvalid : IsValidPortMatching N H matchedPort) : H.spanningCoe.Subgraph where
  verts := {u | (matchedPort u).isSome}
  Adj u v := ∃ p, matchedPort u = some p ∧ ∃ hp : p < G.degree u, ((N.port u).symm ⟨p, hp⟩).1 = v
  adj_sub := by
    rintro u v ⟨p, hp, hlt, rfl⟩
    obtain ⟨hlt', hadj, -⟩ := hvalid u p hp
    have heq : (⟨p, hlt⟩ : Fin (G.degree u)) = ⟨p, hlt'⟩ := Fin.ext rfl
    exact heq ▸ hadj
  edge_vert := by
    rintro u v ⟨p, hp, -, -⟩
    simp [hp]
  symm := ⟨by
    rintro u v ⟨p, hp, hlt, rfl⟩
    obtain ⟨hlt', -, hmv⟩ := hvalid u p hp
    have heq : (⟨p, hlt⟩ : Fin (G.degree u)) = ⟨p, hlt'⟩ := Fin.ext rfl
    refine ⟨(N.port ((N.port u).symm ⟨p, hlt'⟩).1
      ⟨u, ((N.port u).symm ⟨p, hlt'⟩).2.symm⟩).val, heq ▸ hmv, ?_, ?_⟩
    · exact heq ▸ (N.port ((N.port u).symm ⟨p, hlt'⟩).1
        ⟨u, ((N.port u).symm ⟨p, hlt'⟩).2.symm⟩).isLt
    · simp⟩

/-- `portMatchingSubgraph` is a matching of `H.spanningCoe`. -/
theorem portMatchingSubgraph_isMatching {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) :
    (portMatchingSubgraph N H matchedPort hvalid).IsMatching := by
  intro u hu
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨hlt, -, -⟩ := hvalid u p hp
  refine ⟨((N.port u).symm ⟨p, hlt⟩).1, ⟨p, hp, hlt, rfl⟩, fun w ⟨q, hq, hqlt, hqw⟩ ↦ ?_⟩
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  exact hqw.symm

/-- Port adjacency criterion for `portMatchingSubgraph`. -/
theorem portMatchingSubgraph_adj_port {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) (u : V) (p : Fin (G.degree u)) :
    (portMatchingSubgraph N H matchedPort hvalid).Adj u ((N.port u).symm p).1 ↔
      matchedPort u = some p.val := by
  constructor
  · rintro ⟨q, hq, hqlt, heq⟩
    have hsub : (N.port u).symm ⟨q, hqlt⟩ = (N.port u).symm p := Subtype.ext heq
    have hfin : (⟨q, hqlt⟩ : Fin (G.degree u)) = p := (N.port u).symm.injective hsub
    exact hq.trans (congrArg some (congrArg Fin.val hfin))
  · intro hp
    exact ⟨p.val, hp, p.isLt, rfl⟩

/-- Vertex membership characterization for `portMatchingSubgraph`. -/
theorem mem_portMatchingSubgraph_verts {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) (u : V) :
    u ∈ (portMatchingSubgraph N H matchedPort hvalid).verts ↔ (matchedPort u).isSome = true :=
  Iff.rfl

/-- Adjacency characterization for `portMatchingSubgraph`. -/
theorem portMatchingSubgraph_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {H : G.Subgraph} {matchedPort : V → Option ℕ}
    (hvalid : IsValidPortMatching N H matchedPort) (u v : V) :
    (portMatchingSubgraph N H matchedPort hvalid).Adj u v ↔
      ∃ p, matchedPort u = some p ∧ ∃ hp : p < G.degree u,
        ((N.port u).symm ⟨p, hp⟩).1 = v := Iff.rfl

/-- A simple augmenting path of length `d` in bipartite subgraph `H` (`side false = U_H`,
`side true = V_H`) with respect to matching `M : H.spanningCoe.Subgraph`. -/
@[expose] def IsAugPathOfLen {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  Function.Injective p ∧
  (∀ i : Fin d, H.Adj (p i.castSucc) (p i.succ)) ∧
  side (p 0) = false ∧ p 0 ∉ M.verts ∧
  side (p ⟨d, Nat.lt_succ_self d⟩) = true ∧ p ⟨d, Nat.lt_succ_self d⟩ ∉ M.verts ∧
  (∀ i : Fin d, i.val % 2 = 0 → ¬ M.Adj (p i.castSucc) (p i.succ)) ∧
  (∀ i : Fin d, i.val % 2 = 1 → M.Adj (p i.castSucc) (p i.succ))

/-- Predicate asserting `H` has no augmenting path of odd length strictly smaller than `d` w.r.t.
matching `M`. -/
@[expose] def HasNoShorterAugPath {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) : Prop :=
  ∀ d' < d, d' % 2 = 1 → ¬ ∃ p : Fin (d' + 1) → V, IsAugPathOfLen H side M d' p

/-- Number of shortest augmenting paths of length `d` in `H` w.r.t. `M` passing through `v`. -/
@[expose] noncomputable def augPathCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin (d + 1) → V ↦
    IsAugPathOfLen H side M d p ∧ ∃ i : Fin (d + 1), p i = v).card

/-- Cardinality characterization of `augPathCount`. -/
theorem augPathCount_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) (v : V) :
    augPathCount H side M d v =
      (by classical exact (Finset.univ.filter fun p : Fin (d + 1) → V ↦
        IsAugPathOfLen H side M d p ∧ ∃ i : Fin (d + 1), p i = v).card) := rfl

/-! ### Alternating BFS Layers & Layer Characterization -/

/-- One alternating step at layer parity `i`: non-matching `H`-edge if `i` is even, matching
`M`-edge if `i` is odd. -/
@[expose] def altStep {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (M : H.spanningCoe.Subgraph) (i : ℕ) (u v : V) : Prop :=
  if i % 2 = 0 then H.Adj u v ∧ ¬ M.Adj u v else M.Adj u v

/-- Parity characterization of `altStep`. -/
theorem altStep_iff {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (M : H.spanningCoe.Subgraph) (i : ℕ) (u v : V) :
    altStep H M i u v ↔ if i % 2 = 0 then H.Adj u v ∧ ¬ M.Adj u v else M.Adj u v := Iff.rfl

/-- Alternating BFS layer membership predicate `altLayer H side M k v` (`v ∈ L_k`). -/
@[expose] def altLayer {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (side : V → Bool) (M : H.spanningCoe.Subgraph) : ℕ → V → Prop
  | 0, u => u ∈ H.verts ∧ side u = false ∧ u ∉ M.verts
  | k + 1, v => v ∈ H.verts ∧ (∀ j ≤ k, ¬ altLayer H side M j v) ∧
      ∃ u, altLayer H side M k u ∧ altStep H M k u v

/-- Layer-0 unfolding of `altLayer`. -/
theorem altLayer_zero {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} {u : V} :
    altLayer H side M 0 u ↔ u ∈ H.verts ∧ side u = false ∧ u ∉ M.verts := by
  unfold altLayer; rfl

/-- Successor-layer unfolding of `altLayer`. -/
theorem altLayer_succ {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} {k : ℕ} {v : V} :
    altLayer H side M (k + 1) v ↔
      v ∈ H.verts ∧ (∀ j ≤ k, ¬ altLayer H side M j v) ∧
        ∃ u, altLayer H side M k u ∧ altStep H M k u v := by
  rw [altLayer]

/-- `altLayer` layers are pairwise disjoint. -/
theorem altLayer_disjoint {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} {i j : ℕ} (hij : i ≠ j) {v : V}
    (hi : altLayer H side M i v) (hj : altLayer H side M j v) : False := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · cases j with
    | zero => omega
    | succ k => exact (altLayer_succ.1 hj).2.1 i (by omega) hi
  · cases i with
    | zero => omega
    | succ k => exact (altLayer_succ.1 hi).2.1 j (by omega) hj

/-- Every vertex in `altLayer H side M k` lies in `H.verts`. -/
theorem altLayer_subset_verts {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} {k : ℕ} {v : V}
    (hv : altLayer H side M k v) : v ∈ H.verts := by
  cases k with
  | zero => exact (altLayer_zero.1 hv).1
  | succ k => exact (altLayer_succ.1 hv).1

/-- Bipartition parity of alternating BFS layers:
`altLayer H side M k v → side v = decide (k % 2 = 1)`. -/
theorem altLayer_side {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} :
    ∀ k v, altLayer H side M k v → side v = decide (k % 2 = 1) := by
  intro k
  induction k with
  | zero => intro v hv; exact (altLayer_zero.1 hv).2.1
  | succ k ih =>
    intro v hv
    obtain ⟨-, -, u, hu, hstep⟩ := altLayer_succ.1 hv
    have hsu := ih u hu
    have hadj : H.Adj u v := by
      dsimp only [altStep] at hstep
      split_ifs at hstep
      · exact hstep.1
      · exact M.adj_sub hstep
    have hne := hbip u v hadj
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk] at hsu; simp only [hk1, decide_true]
      cases h : side v <;> [exact absurd (hsu.trans h.symm) hne; rfl]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, decide_true] at hsu; simp only [hk1]
      cases h : side v <;> [rfl; exact absurd (hsu.trans h.symm) hne]

/-- Every vertex in `altLayer H side M k` is reachable by a layered alternating path of length `k`
from `L_0`. -/
private theorem exists_layered_prefix {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} {M : H.spanningCoe.Subgraph} :
    ∀ k v, altLayer H side M k v →
      ∃ q : Fin (k + 1) → V, q ⟨k, Nat.lt_succ_self k⟩ = v ∧
        (∀ j : Fin (k + 1), altLayer H side M j.val (q j)) ∧
        (∀ j : Fin k, altStep H M j.val (q j.castSucc) (q j.succ)) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    refine ⟨fun _ ↦ v, rfl, fun j ↦ by
      have : j = 0 := Fin.ext (by omega); subst this; exact hv, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro v hv
    obtain ⟨-, -, u, hu, hstep⟩ := altLayer_succ.1 hv
    obtain ⟨q, hqk, hqlay, hqstep⟩ := ih u hu
    refine ⟨Fin.snoc q v, by simp [Fin.snoc], fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj_lt : j.val < k + 2 := j.isLt
      by_cases hjk : j.val ≤ k
      · have hlt : j.val < k + 1 := by omega
        have hj : j = Fin.castSucc ⟨j.val, hlt⟩ := Fin.ext rfl
        rw [hj, Fin.snoc_castSucc]
        exact hqlay ⟨j.val, hlt⟩
      · have heq : j = Fin.last (k + 1) := Fin.ext (by dsimp; omega)
        rw [heq, Fin.snoc_last]
        exact hv
    · have hj_lt : j.val < k + 1 := j.isLt
      by_cases hjk : j.val < k
      · have h1 : j.castSucc = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
        have h2 : j.succ = Fin.castSucc ⟨j.val + 1, by omega⟩ := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hqstep ⟨j.val, hjk⟩
      · have hjeq : j.val = k := by omega
        have h1 : j.castSucc = Fin.castSucc ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
        have h2 : j.succ = Fin.last (k + 1) := Fin.ext (by dsimp; omega)
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hqk, hjeq]
        exact hstep

/-- Layered alternating path predicate matching `L_0, ..., L_d` ending at an unmatched vertex. -/
@[expose] def IsLayeredAugWalk {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  (∀ i : Fin (d + 1), altLayer H side M i.val (p i)) ∧
  (∀ i : Fin d, altStep H M i.val (p i.castSucc) (p i.succ)) ∧
  p ⟨d, Nat.lt_succ_self d⟩ ∉ M.verts

/-- **Layer Characterization of Shortest Augmenting Paths**: under `HasNoShorterAugPath H side M d`
for odd `d`, a sequence `p : Fin (d + 1) → V` is a simple augmenting path of length `d` if and only
if it is a layered alternating walk through `L_0, ..., L_d` ending at an unmatched vertex. -/
theorem isAugPathOfLen_iff_layered {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph}
    {d : ℕ} (hd_odd : d % 2 = 1) (hno : HasNoShorterAugPath H side M d)
    (p : Fin (d + 1) → V) :
    IsAugPathOfLen H side M d p ↔ IsLayeredAugWalk H side M d p := by
  classical
  constructor
  · intro ⟨hinj, hadj, hs0, hu0, hsd, hud, heven, hodd⟩
    have hside_p : ∀ i : Fin (d + 1), side (p i) = decide (i.val % 2 = 1) := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact hs0
      | succ i ih =>
        have hprev := ih (by omega)
        have hne := hbip _ _ (hadj ⟨i, by omega⟩)
        rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
        · have h2' : (i + 1) % 2 = 1 := by omega
          simp only [h2] at hprev; simp only [h2', decide_true]
          cases h : side (p ⟨i + 1, hi⟩) <;> [exact absurd (hprev.trans h.symm) hne; rfl]
        · have h2' : (i + 1) % 2 = 0 := by omega
          simp only [h2, decide_true] at hprev; simp only [h2']
          cases h : side (p ⟨i + 1, hi⟩) <;> [rfl; exact absurd (hprev.trans h.symm) hne]
    have hstep_p : ∀ i : Fin d, altStep H M i.val (p i.castSucc) (p i.succ) := by
      intro i
      dsimp only [altStep]
      split_ifs with h2
      · exact ⟨hadj i, heven i h2⟩
      · exact hodd i (by omega)
    have hp_verts : ∀ i : Fin (d + 1), p i ∈ H.verts := by
      intro ⟨i, hi⟩
      by_cases h0 : i = 0
      · subst h0
        have heq : (⟨0, by omega⟩ : Fin d).castSucc = ⟨0, hi⟩ := Fin.ext rfl
        rw [← heq]
        exact H.edge_vert (hadj ⟨0, by omega⟩)
      · have := H.edge_vert (hadj ⟨i - 1, by omega⟩).symm
        have heq : (⟨i - 1, by omega⟩ : Fin d).succ = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at this
    have hex_le : ∀ i : Fin (d + 1), ∃ j ≤ i.val, altLayer H side M j (p i) := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact ⟨0, le_rfl, altLayer_zero.2 ⟨hp_verts ⟨0, hi⟩, hs0, hu0⟩⟩
      | succ i ih =>
        obtain ⟨j, hjle, hjmem⟩ := ih (by omega)
        dsimp only at hjle
        by_cases hex : ∃ r ≤ i, altLayer H side M r (p ⟨i + 1, hi⟩)
        · obtain ⟨r, hrle, hrmem⟩ := hex
          exact ⟨r, by dsimp; omega, hrmem⟩
        · push Not at hex
          have hjeq : j = i := by
            by_contra hne
            have hjl : j < i := by omega
            have hpar_j : j % 2 = i % 2 := by
              have h1 := altLayer_side hbip j (p ⟨i, by omega⟩) hjmem
              have h2 := hside_p ⟨i, by omega⟩
              rw [h1] at h2
              rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
                rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;> simp_all
            have hstep_j : altStep H M j (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
              have := hstep_p ⟨i, by omega⟩
              dsimp only [altStep] at this ⊢
              rwa [hpar_j]
            have hmem_j1 : altLayer H side M (j + 1) (p ⟨i + 1, hi⟩) :=
              altLayer_succ.2 ⟨hp_verts ⟨i + 1, hi⟩, fun r hr ↦ hex r (by omega),
                p ⟨i, by omega⟩, hjmem, hstep_j⟩
            exact hex (j + 1) (by omega) hmem_j1
          subst hjeq
          exact ⟨j + 1, le_rfl, altLayer_succ.2 ⟨hp_verts ⟨j + 1, hi⟩, hex, p ⟨j, by omega⟩,
            hjmem, hstep_p ⟨j, by omega⟩⟩⟩
    have hlay : ∀ i : Fin (d + 1), altLayer H side M i.val (p i) := by
      intro i
      obtain ⟨j, hjle, hjmem⟩ := hex_le i
      by_cases hjeq : j = i.val
      · exact hjeq ▸ hjmem
      · exfalso
        have hi_lt : i.val < d + 1 := i.isLt
        have hjlt : j < i.val := by omega
        obtain ⟨q, hqj, hqlay, hqstep⟩ := exists_layered_prefix j (p i) hjmem
        set S : Finset (Fin (d + 1)) :=
          Finset.univ.filter fun m ↦ i.val ≤ m.val ∧ ∃ r : Fin (j + 1), q r = p m
        have hi_mem : i ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_univ _, le_rfl, ⟨⟨j, Nat.lt_succ_self j⟩, hqj⟩⟩
        obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image (fun x : Fin (d + 1) ↦ x.val) ⟨i, hi_mem⟩
        obtain ⟨hmi, r, hr_eq⟩ := (Finset.mem_filter.1 hmS).2
        have hr_lt : r.val < j + 1 := r.isLt
        have hm_lt : m.val < d + 1 := m.isLt
        have hpar_rm : r.val % 2 = m.val % 2 := by
          have h1 := altLayer_side hbip r.val (q r) (hqlay r)
          have h2 := hside_p m
          rw [hr_eq] at h1; rw [h1] at h2
          rcases Nat.mod_two_eq_zero_or_one r.val with hr2 | hr2 <;>
            rcases Nat.mod_two_eq_zero_or_one m.val with hm2 | hm2 <;> simp_all
        let d' := r.val + (d - m.val)
        have hd'_lt : d' < d := by omega
        have hd'_odd : d' % 2 = 1 := by omega
        let w : Fin (d' + 1) → V := fun t ↦
          if ht : t.val ≤ r.val then q ⟨t.val, by omega⟩
          else p ⟨m.val + (t.val - r.val), by omega⟩
        have hw_r : w ⟨r.val, by omega⟩ = q r := by simp [w]
        have hw_rm : w ⟨r.val, by omega⟩ = p m := hw_r.trans hr_eq
        apply hno d' hd'_lt hd'_odd
        refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          have ha_lt : a.val < d' + 1 := a.isLt
          have hb_lt : b.val < d' + 1 := b.isLt
          dsimp only [w] at hab
          split_ifs at hab with ha hb
          · have : (⟨a.val, by omega⟩ : Fin (j + 1)) = ⟨b.val, by omega⟩ := by
              by_contra hne
              exact altLayer_disjoint (fun heq ↦ hne (Fin.ext heq))
                (hqlay ⟨a.val, by omega⟩) (hab ▸ hqlay ⟨b.val, by omega⟩)
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · exfalso
            have hm' : (⟨m.val + (b.val - r.val), by omega⟩ : Fin (d + 1)) ∈ S :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, ⟨⟨a.val, by omega⟩, hab⟩⟩
            have hle := hm_max _ hm'
            dsimp only at hle; omega
          · exfalso
            have hm' : (⟨m.val + (a.val - r.val), by omega⟩ : Fin (d + 1)) ∈ S :=
              Finset.mem_filter.2
                ⟨Finset.mem_univ _, by dsimp; omega, ⟨⟨b.val, by omega⟩, hab.symm⟩⟩
            have hle := hm_max _ hm'
            dsimp only at hle; omega
          · have := congrArg Fin.val (hinj hab)
            dsimp only at this
            exact Fin.ext (by omega)
        · intro t
          have ht_lt : t.val < d' := t.isLt
          by_cases ht1 : t.val < r.val
          · have hs := hqstep ⟨t.val, by omega⟩
            have hwa : w t.castSucc = q ⟨t.val, by omega⟩ := by
              simp [w, show t.val ≤ r.val by omega]
            have hwb : w t.succ = q ⟨t.val + 1, by omega⟩ := by
              simp [w, show t.val + 1 ≤ r.val by omega]
            rw [hwa, hwb]
            dsimp only [altStep] at hs; split_ifs at hs
            · exact hs.1
            · exact M.adj_sub hs
          · by_cases ht2 : t.val = r.val
            · have hwa : w t.castSucc = p m := by
                have : t.castSucc = ⟨r.val, by omega⟩ := Fin.ext ht2
                rw [this]; exact hw_rm
              have hwb : w t.succ = p ⟨m.val + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact hadj ⟨m.val, by omega⟩
            · have hwa : w t.castSucc = p ⟨m.val + (t.val - r.val), by omega⟩ := by
                simp [w, show ¬ t.val ≤ r.val by omega]
              have hwb : w t.succ = p ⟨m.val + (t.val - r.val) + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact hadj ⟨m.val + (t.val - r.val), by omega⟩
        · have h0 : w 0 = q 0 := by simp [w]
          rw [h0]; exact (altLayer_zero.1 (hqlay 0)).2.1
        · have h0 : w 0 = q 0 := by simp [w]
          rw [h0]; exact (altLayer_zero.1 (hqlay 0)).2.2
        · by_cases hmd : m.val = d
          · have hrd : d' = r.val := by omega
            have hwd : w ⟨d', Nat.lt_succ_self d'⟩ = p m := by
              have : (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1)) = ⟨r.val, by omega⟩ := Fin.ext hrd
              rw [this]; exact hw_rm
            rw [hwd]
            have : m = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hmd
            rwa [this]
          · have hgt : ¬ d' ≤ r.val := by omega
            have hwd : w ⟨d', Nat.lt_succ_self d'⟩ = p ⟨d, Nat.lt_succ_self d⟩ := by
              simp only [w, hgt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hwd]; exact hsd
        · by_cases hmd : m.val = d
          · have hrd : d' = r.val := by omega
            have hwd : w ⟨d', Nat.lt_succ_self d'⟩ = p m := by
              have : (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1)) = ⟨r.val, by omega⟩ := Fin.ext hrd
              rw [this]; exact hw_rm
            rw [hwd]
            have : m = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hmd
            rwa [this]
          · have hgt : ¬ d' ≤ r.val := by omega
            have hwd : w ⟨d', Nat.lt_succ_self d'⟩ = p ⟨d, Nat.lt_succ_self d⟩ := by
              simp only [w, hgt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hwd]; exact hud
        · intro t ht_even
          have ht_lt : t.val < d' := t.isLt
          by_cases ht1 : t.val < r.val
          · have hs := hqstep ⟨t.val, by omega⟩
            have hwa : w t.castSucc = q ⟨t.val, by omega⟩ := by
              simp [w, show t.val ≤ r.val by omega]
            have hwb : w t.succ = q ⟨t.val + 1, by omega⟩ := by
              simp [w, show t.val + 1 ≤ r.val by omega]
            rw [hwa, hwb]
            simp only [altStep, ht_even, ↓reduceIte] at hs
            exact hs.2
          · by_cases ht2 : t.val = r.val
            · have hwa : w t.castSucc = p m := by
                have : t.castSucc = ⟨r.val, by omega⟩ := Fin.ext ht2
                rw [this]; exact hw_rm
              have hwb : w t.succ = p ⟨m.val + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact heven ⟨m.val, by omega⟩ (by dsimp; omega)
            · have hwa : w t.castSucc = p ⟨m.val + (t.val - r.val), by omega⟩ := by
                simp [w, show ¬ t.val ≤ r.val by omega]
              have hwb : w t.succ = p ⟨m.val + (t.val - r.val) + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact heven ⟨m.val + (t.val - r.val), by omega⟩ (by dsimp; omega)
        · intro t ht_odd
          have ht_lt : t.val < d' := t.isLt
          by_cases ht1 : t.val < r.val
          · have hs := hqstep ⟨t.val, by omega⟩
            have hwa : w t.castSucc = q ⟨t.val, by omega⟩ := by
              simp [w, show t.val ≤ r.val by omega]
            have hwb : w t.succ = q ⟨t.val + 1, by omega⟩ := by
              simp [w, show t.val + 1 ≤ r.val by omega]
            rw [hwa, hwb]
            simpa [altStep, show t.val % 2 ≠ 0 by omega] using hs
          · by_cases ht2 : t.val = r.val
            · have hwa : w t.castSucc = p m := by
                have : t.castSucc = ⟨r.val, by omega⟩ := Fin.ext ht2
                rw [this]; exact hw_rm
              have hwb : w t.succ = p ⟨m.val + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact hodd ⟨m.val, by omega⟩ (by dsimp; omega)
            · have hwa : w t.castSucc = p ⟨m.val + (t.val - r.val), by omega⟩ := by
                simp [w, show ¬ t.val ≤ r.val by omega]
              have hwb : w t.succ = p ⟨m.val + (t.val - r.val) + 1, by omega⟩ := by
                have hgt : ¬ t.val + 1 ≤ r.val := by omega
                simp only [w, Fin.val_succ, hgt, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hwa, hwb]
              exact hodd ⟨m.val + (t.val - r.val), by omega⟩ (by dsimp; omega)
    exact ⟨hlay, hstep_p, hud⟩
  · intro ⟨hlay, hstep, hud⟩
    refine ⟨?_, ?_, (altLayer_zero.1 (hlay 0)).2.1, (altLayer_zero.1 (hlay 0)).2.2, ?_, hud, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      exact altLayer_disjoint (fun h ↦ hne (Fin.ext h)) (hlay a) (hab ▸ hlay b)
    · intro i
      have hs := hstep i; dsimp only [altStep] at hs
      split_ifs at hs
      · exact hs.1
      · exact M.adj_sub hs
    · have := altLayer_side hbip d (p ⟨d, Nat.lt_succ_self d⟩) (hlay ⟨d, Nat.lt_succ_self d⟩)
      simpa [hd_odd] using this
    · intro i hi
      have hs := hstep i
      simp only [altStep, hi, ↓reduceIte] at hs
      exact hs.2
    · intro i hi
      have hs := hstep i
      simpa [altStep, show i.val % 2 ≠ 0 by omega] using hs

/-! ### Top-Down Prefix Counts `x_v`, Bottom-Up Suffix Counts `y_v`, and Exact Path Formula -/

/-- Top-down count `x_v` of layered alternating paths from `L_0` to `v` of length `i`. -/
@[expose] noncomputable def altPrefixCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) : ℕ → V → ℕ
  | 0, v => by classical exact if altLayer H side M 0 v then 1 else 0
  | i + 1, v => by
    classical
    exact if altLayer H side M (i + 1) v then
      ∑ u : V, if altLayer H side M i u ∧ altStep H M i u v then altPrefixCount H side M i u
        else 0
    else 0

/-- Base-layer equation for `altPrefixCount`. -/
theorem altPrefixCount_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (v : V) :
    altPrefixCount H side M 0 v =
      (by classical exact if altLayer H side M 0 v then 1 else 0) := rfl

/-- Successor-layer equation for `altPrefixCount`. -/
theorem altPrefixCount_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (i : ℕ) (v : V) :
    altPrefixCount H side M (i + 1) v =
      (by
        classical
        exact if altLayer H side M (i + 1) v then
            ∑ u : V, if altLayer H side M i u ∧ altStep H M i u v then
              altPrefixCount H side M i u
            else 0
          else 0) := rfl

/-- Bottom-up count `y_v` of layered alternating paths of `r` steps from `v ∈ L_{d - r}` to an
unmatched vertex in `L_d`. -/
@[expose] noncomputable def altSuffixCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) : ℕ → V → ℕ
  | 0, v => by classical exact if altLayer H side M d v ∧ v ∉ M.verts then 1 else 0
  | r + 1, u => by
    classical
    let i := d - (r + 1)
    exact if altLayer H side M i u then
      ∑ v : V, if altLayer H side M (i + 1) v ∧ altStep H M i u v then
        altSuffixCount H side M d r v
      else 0
    else 0

/-- Base equation for `altSuffixCount`. -/
theorem altSuffixCount_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (d : ℕ) (v : V) :
    altSuffixCount H side M d 0 v =
      (by classical exact if altLayer H side M d v ∧ v ∉ M.verts then 1 else 0) := rfl

/-- Successor equation for `altSuffixCount`. -/
theorem altSuffixCount_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (side : V → Bool) (M : H.spanningCoe.Subgraph) (d r : ℕ) (u : V) :
    altSuffixCount H side M d (r + 1) u =
      (by
        classical
        let i := d - (r + 1)
        exact if altLayer H side M i u then
            ∑ v : V, if altLayer H side M (i + 1) v ∧ altStep H M i u v then
              altSuffixCount H side M d r v
            else 0
          else 0) := rfl

/-- Degree bound on `altPrefixCount`: `altPrefixCount H side M i v ≤ Δ ^ i`. -/
theorem altPrefixCount_le_pow {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph} {Δ : ℕ}
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ) :
    ∀ i v, altPrefixCount H side M i v ≤ Δ ^ i := by
  classical
  intro i
  induction i with
  | zero =>
    intro v; dsimp only [altPrefixCount]; split_ifs <;> simp
  | succ i ih =>
    intro v
    dsimp only [altPrefixCount]
    split_ifs with hv
    · calc ∑ u : V, (if altLayer H side M i u ∧ altStep H M i u v then
              altPrefixCount H side M i u else 0)
          ≤ ∑ u : V, (if H.Adj v u then Δ ^ i else 0) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            split_ifs with h1 h2
            · exact ih u
            · exfalso; apply h2
              have hs := h1.2; dsimp only [altStep] at hs
              split_ifs at hs
              · exact hs.1.symm
              · exact (M.adj_sub hs).symm
            · exact Nat.zero_le _
            · exact le_rfl
        _ = (Finset.univ.filter fun u ↦ H.Adj v u).card * Δ ^ i := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * Δ ^ i := Nat.mul_le_mul_right _ (hΔ v)
        _ = Δ ^ (i + 1) := by ring
    · exact Nat.zero_le _

/-- Degree bound on `altSuffixCount`: `altSuffixCount H side M d r u ≤ Δ ^ r`. -/
theorem altSuffixCount_le_pow {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph} {Δ d : ℕ}
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ) :
    ∀ r u, altSuffixCount H side M d r u ≤ Δ ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    intro u; dsimp only [altSuffixCount]; split_ifs <;> simp
  | succ r ih =>
    intro u
    dsimp only [altSuffixCount]
    split_ifs with hu
    · calc ∑ v : V, (if altLayer H side M (d - (r + 1) + 1) v ∧ altStep H M (d - (r + 1)) u v
              then altSuffixCount H side M d r v else 0)
          ≤ ∑ v : V, (if H.Adj u v then Δ ^ r else 0) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            split_ifs with h1 h2
            · exact ih v
            · exfalso; apply h2
              have hs := h1.2; dsimp only [altStep] at hs
              split_ifs at hs
              · exact hs.1
              · exact M.adj_sub hs
            · exact Nat.zero_le _
            · exact le_rfl
        _ = (Finset.univ.filter fun v ↦ H.Adj u v).card * Δ ^ r := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ Δ * Δ ^ r := Nat.mul_le_mul_right _ (hΔ u)
        _ = Δ ^ (r + 1) := by ring
    · exact Nat.zero_le _

/-- `altPrefixCount H side M i v` equals the exact cardinality of layered alternating paths of
length `i` from `L_0` ending at `v`. -/
theorem altPrefixCount_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph} :
    ∀ i v, altPrefixCount H side M i v =
      (by classical exact (Finset.univ.filter fun q : Fin (i + 1) → V ↦
        (∀ j : Fin (i + 1), altLayer H side M j.val (q j)) ∧
        (∀ j : Fin i, altStep H M j.val (q j.castSucc) (q j.succ)) ∧
        q ⟨i, Nat.lt_succ_self i⟩ = v).card) := by
  classical
  intro i
  induction i with
  | zero =>
    intro v
    dsimp only [altPrefixCount]
    split_ifs with hv
    · have hset : (Finset.univ.filter fun q : Fin 1 → V ↦
          (∀ j : Fin 1, altLayer H side M j.val (q j)) ∧
          (∀ j : Fin 0, altStep H M j.val (q j.castSucc) (q j.succ)) ∧
          q ⟨0, Nat.lt_succ_self 0⟩ = v) = {fun _ ↦ v} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, -, hq0⟩; funext j; have : j = 0 := Fin.ext (by omega); subst this; exact hq0
        · rintro rfl
          exact ⟨(fun j ↦ by have : j = 0 := Fin.ext (by omega); subst this; exact hv),
            fun j ↦ Fin.elim0 j, rfl⟩
      rw [hset, Finset.card_singleton]
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨hlay, -, hq0⟩; exact hv (hq0 ▸ hlay 0)
  | succ i ih =>
    intro v
    dsimp only [altPrefixCount]
    split_ifs with hv
    · set F : V → Finset (Fin (i + 2) → V) := fun u ↦
        Finset.univ.filter fun q : Fin (i + 2) → V ↦
          (∀ j : Fin (i + 2), altLayer H side M j.val (q j)) ∧
          (∀ j : Fin (i + 1), altStep H M j.val (q j.castSucc) (q j.succ)) ∧
          q ⟨i + 1, Nat.lt_succ_self (i + 1)⟩ = v ∧ q ⟨i, by omega⟩ = u
      have hpart : (Finset.univ.filter fun q : Fin (i + 2) → V ↦
          (∀ j : Fin (i + 2), altLayer H side M j.val (q j)) ∧
          (∀ j : Fin (i + 1), altStep H M j.val (q j.castSucc) (q j.succ)) ∧
          q ⟨i + 1, Nat.lt_succ_self (i + 1)⟩ = v) = Finset.univ.biUnion F := by
        ext q
        simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨q ⟨i, by omega⟩, h1, h2, h3, rfl⟩,
          fun ⟨_, h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) F := by
        intro u₁ _ u₂ _ hne
        change Disjoint (F u₁) (F u₂)
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.2.2.2.symm.trans (Finset.mem_filter.1 h2).2.2.2.2)
      rw [hpart, Finset.card_biUnion (fun u₁ h1 u₂ h2 hne ↦ hdisj h1 h2 hne)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with hu
      · rw [ih u]
        refine Finset.card_bij (fun q _ ↦ Fin.snoc q v) ?_ ?_ ?_
        · intro q hq
          obtain ⟨hlay, hst, hqi⟩ := (Finset.mem_filter.1 hq).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ ?_, fun j ↦ ?_,
            by simp [Fin.snoc], ?_⟩
          · have hj_lt : j.val < i + 2 := j.isLt
            by_cases hj : j.val ≤ i
            · have : j = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [this, Fin.snoc_castSucc]; exact hlay ⟨j.val, by omega⟩
            · have : j = Fin.last (i + 1) := Fin.ext (by dsimp; omega)
              rw [this, Fin.snoc_last]; exact hv
          · have hj_lt : j.val < i + 1 := j.isLt
            by_cases hj : j.val < i
            · have h1 : j.castSucc = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
              have h2 : j.succ = Fin.castSucc ⟨j.val + 1, by omega⟩ := Fin.ext rfl
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hst ⟨j.val, hj⟩
            · have hjeq : j.val = i := by omega
              have h1 : j.castSucc = Fin.castSucc ⟨i, Nat.lt_succ_self i⟩ := Fin.ext hjeq
              have h2 : j.succ = Fin.last (i + 1) := Fin.ext (by dsimp; omega)
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hqi, hjeq]
              exact hu.2
          · have : (⟨i, by omega⟩ : Fin (i + 2)) =
                Fin.castSucc ⟨i, Nat.lt_succ_self i⟩ := Fin.ext rfl
            rw [this, Fin.snoc_castSucc]; exact hqi
        · intro q₁ _ q₂ _ heq
          funext j
          have := congrFun heq j.castSucc
          simpa using this
        · intro q hq
          obtain ⟨hlay, hst, hqv, hqu⟩ := (Finset.mem_filter.1 hq).2
          refine ⟨fun j ↦ q j.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun j ↦ hlay j.castSucc, fun j ↦ hst j.castSucc, hqu⟩, ?_⟩
          funext j
          have hj_lt : j.val < i + 2 := j.isLt
          by_cases hj : j.val ≤ i
          · have : j = Fin.castSucc ⟨j.val, by omega⟩ := Fin.ext rfl
            rw [this, Fin.snoc_castSucc]
          · have : j = Fin.last (i + 1) := Fin.ext (by dsimp; omega)
            rw [this, Fin.snoc_last]; exact hqv.symm
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro q _ ⟨hlay, hst, hqv, hqu⟩
        exact hu ⟨hqu ▸ hlay ⟨i, by omega⟩, hqu ▸ hqv ▸ hst ⟨i, Nat.lt_succ_self i⟩⟩
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨hlay, -, hqv⟩
      exact hv (hqv ▸ hlay ⟨i + 1, Nat.lt_succ_self (i + 1)⟩)

/-- `altSuffixCount H side M d r u` equals the exact cardinality of layered alternating suffixes of
`r` steps starting at `u ∈ L_{d - r}` and ending at an unmatched vertex in `L_d` (for `r ≤ d`). -/
theorem altSuffixCount_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} {M : H.spanningCoe.Subgraph} {d : ℕ} :
    ∀ r ≤ d, ∀ u, altSuffixCount H side M d r u =
      (by classical exact (Finset.univ.filter fun q : Fin (r + 1) → V ↦
        q 0 = u ∧
        (∀ j : Fin (r + 1), altLayer H side M (d - r + j.val) (q j)) ∧
        (∀ j : Fin r, altStep H M (d - r + j.val) (q j.castSucc) (q j.succ)) ∧
        q ⟨r, Nat.lt_succ_self r⟩ ∉ M.verts).card) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ u
    dsimp only [altSuffixCount]
    split_ifs with hu
    · have hset : (Finset.univ.filter fun q : Fin 1 → V ↦
          q 0 = u ∧ (∀ j : Fin 1, altLayer H side M (d - 0 + j.val) (q j)) ∧
          (∀ j : Fin 0, altStep H M (d - 0 + j.val) (q j.castSucc) (q j.succ)) ∧
          q ⟨0, Nat.lt_succ_self 0⟩ ∉ M.verts) = {fun _ ↦ u} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hq0, -, -, -⟩; funext j; have : j = 0 := Fin.ext (by omega); subst this; exact hq0
        · rintro rfl
          exact ⟨rfl, (fun j ↦ by have : j = 0 := Fin.ext (by omega); subst this; simpa using hu.1),
            fun j ↦ Fin.elim0 j, hu.2⟩
      rw [hset, Finset.card_singleton]
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨hq0, hlay, -, hqu⟩
      exact hu ⟨by simpa [hq0] using hlay 0, hq0 ▸ hqu⟩
  | succ r ih =>
    intro hr u
    dsimp only [altSuffixCount]
    let i := d - (r + 1)
    have hi1 : i + 1 = d - r := by omega
    split_ifs with hu
    · set F : V → Finset (Fin (r + 2) → V) := fun v ↦
        Finset.univ.filter fun q : Fin (r + 2) → V ↦
          q 0 = u ∧ q ⟨1, by omega⟩ = v ∧
          (∀ j : Fin (r + 2), altLayer H side M (i + j.val) (q j)) ∧
          (∀ j : Fin (r + 1), altStep H M (i + j.val) (q j.castSucc) (q j.succ)) ∧
          q ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ ∉ M.verts
      have hpart : (Finset.univ.filter fun q : Fin (r + 2) → V ↦
          q 0 = u ∧ (∀ j : Fin (r + 2), altLayer H side M (i + j.val) (q j)) ∧
          (∀ j : Fin (r + 1), altStep H M (i + j.val) (q j.castSucc) (q j.succ)) ∧
          q ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ ∉ M.verts) = Finset.univ.biUnion F := by
        ext q
        simp only [F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨q ⟨1, by omega⟩, h1, rfl, h2, h3, h4⟩,
          fun ⟨_, h1, _, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) F := by
        intro v₁ _ v₂ _ hne
        change Disjoint (F v₁) (F v₂)
        rw [Finset.disjoint_left]
        intro q h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.2.1.symm.trans (Finset.mem_filter.1 h2).2.2.1)
      rw [hpart, Finset.card_biUnion (fun v₁ h1 v₂ h2 hne ↦ hdisj h1 h2 hne)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hv
      · rw [ih (by omega) v]
        refine Finset.card_bij (fun q _ ↦ Fin.cons u q) ?_ ?_ ?_
        · intro q hq
          obtain ⟨hq0, hlay, hst, hqu⟩ := (Finset.mem_filter.1 hq).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp [hq0], fun j ↦ ?_,
            fun j ↦ ?_, ?_⟩
          · refine Fin.cases ?_ ?_ j
            · simpa using hu
            · intro j'
              have heq : i + (j'.val + 1) = d - r + j'.val := by omega
              simpa [heq] using hlay j'
          · refine Fin.cases ?_ ?_ j
            · simpa [hq0] using hv.2
            · intro j'
              have heq : i + (j'.val + 1) = d - r + j'.val := by omega
              simpa [heq] using hst j'
          · have : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) =
                Fin.succ ⟨r, Nat.lt_succ_self r⟩ := Fin.ext rfl
            rw [this, Fin.cons_succ]; exact hqu
        · intro q₁ _ q₂ _ heq
          funext j
          have := congrFun heq j.succ
          simpa using this
        · intro q hq
          obtain ⟨hq0, hq1, hlay, hst, hqu⟩ := (Finset.mem_filter.1 hq).2
          refine ⟨fun j ↦ q j.succ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq1, fun j ↦ ?_,
            fun j ↦ ?_, hqu⟩, ?_⟩
          · have heq : d - r + j.val = i + (j.val + 1) := by omega
            simpa [heq] using hlay j.succ
          · have heq : d - r + j.val = i + (j.val + 1) := by omega
            simpa [heq] using hst j.succ
          · funext j
            refine Fin.cases (by simpa using hq0.symm) (fun _ ↦ rfl) j
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro q _ ⟨hq0, hq1, hlay, hst, -⟩
        have hlay1 := hlay ⟨1, by omega⟩
        have hst0 := hst 0
        have hq0s : q (0 : Fin (r + 1)).castSucc = u := hq0
        have hq1s : q (0 : Fin (r + 1)).succ = v := hq1
        rw [hq1] at hlay1
        rw [hq0s, hq1s] at hst0
        exact hv ⟨hlay1, by simpa [i] using hst0⟩
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro q _ ⟨hq0, hlay, -, -⟩
      exact hu (by simpa [hq0] using hlay 0)

/-- Exact product formula: for `altLayer H side M i v` (`i ≤ d`),
`augPathCount H side M d v = x_v * y_v`; for `∀ i ≤ d, ¬ altLayer H side M i v`,
`augPathCount H side M d v = 0`. -/
theorem augPathCount_eq_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph}
    {d : ℕ} (hd_odd : d % 2 = 1) (hno : HasNoShorterAugPath H side M d) :
    (∀ i ≤ d, ∀ v, altLayer H side M i v →
      augPathCount H side M d v =
        altPrefixCount H side M i v * altSuffixCount H side M d (d - i) v) ∧
    (∀ v, (∀ i ≤ d, ¬ altLayer H side M i v) → augPathCount H side M d v = 0) := by
  classical
  constructor
  · intro i hi v hv
    rw [augPathCount, altPrefixCount_eq_card i v, altSuffixCount_eq_card (d - i) (by omega) v]
    set P1 := Finset.univ.filter fun q : Fin (i + 1) → V ↦
      (∀ j : Fin (i + 1), altLayer H side M j.val (q j)) ∧
      (∀ j : Fin i, altStep H M j.val (q j.castSucc) (q j.succ)) ∧
      q ⟨i, Nat.lt_succ_self i⟩ = v
    set P2 := Finset.univ.filter fun q : Fin (d - i + 1) → V ↦
      q 0 = v ∧
      (∀ j : Fin (d - i + 1), altLayer H side M (d - (d - i) + j.val) (q j)) ∧
      (∀ j : Fin (d - i), altStep H M (d - (d - i) + j.val) (q j.castSucc) (q j.succ)) ∧
      q ⟨d - i, Nat.lt_succ_self (d - i)⟩ ∉ M.verts
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun p _ ↦
        ((fun j : Fin (i + 1) ↦ p ⟨j.val, by omega⟩),
         (fun j : Fin (d - i + 1) ↦ p ⟨i + j.val, by omega⟩))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨haug, idx, hidx⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨hlay, hst, hud⟩ := (isAugPathOfLen_iff_layered hbip hd_odd hno p).1 haug
      have hidx_eq : idx.val = i := by
        by_contra hne
        exact altLayer_disjoint hne (hidx ▸ hlay idx) hv
      have hp_i : p ⟨i, by omega⟩ = v := by
        have : (⟨i, by omega⟩ : Fin (d + 1)) = idx := Fin.ext hidx_eq.symm
        rw [this]; exact hidx
      refine Finset.mem_product.2 ⟨?_, ?_⟩
      · dsimp only
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ hlay ⟨j.val, by omega⟩,
          fun j ↦ hst ⟨j.val, by omega⟩, hp_i⟩
      · dsimp only
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hp_i, fun j ↦ ?_,
          fun j ↦ ?_, ?_⟩
        · have hj_lt : j.val < d - i + 1 := j.isLt
          have heq : d - (d - i) + j.val = i + j.val := by omega
          simpa [heq] using hlay ⟨i + j.val, by omega⟩
        · have hj_lt : j.val < d - i := j.isLt
          have heq : d - (d - i) + j.val = i + j.val := by omega
          have hs := hst ⟨i + j.val, by omega⟩
          have h1 : (⟨i + j.val, by omega⟩ : Fin d).castSucc = ⟨i + j.castSucc.val, by omega⟩ :=
            Fin.ext rfl
          have h2 : (⟨i + j.val, by omega⟩ : Fin d).succ = ⟨i + j.succ.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2] at hs
          simpa [heq] using hs
        · dsimp only
          have : (⟨i + (d - i), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [this]
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext t
      have ht_lt : t.val < d + 1 := t.isLt
      by_cases ht : t.val ≤ i
      · exact congrFun h1 ⟨t.val, by omega⟩
      · have := congrFun h2 ⟨t.val - i, by omega⟩
        have ht' : (⟨i + (t.val - i), by omega⟩ : Fin (d + 1)) = t := Fin.ext (by dsimp; omega)
        simpa [ht'] using this
    · rintro ⟨q₁, q₂⟩ hq
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.1 hq
      dsimp only at hq₁ hq₂
      obtain ⟨h1lay, h1st, h1v⟩ := (Finset.mem_filter.1 hq₁).2
      obtain ⟨h2v, h2lay, h2st, h2u⟩ := (Finset.mem_filter.1 hq₂).2
      let p : Fin (d + 1) → V := fun t ↦
        if ht : t.val ≤ i then q₁ ⟨t.val, by omega⟩ else q₂ ⟨t.val - i, by omega⟩
      have hp_i : p ⟨i, by omega⟩ = v := by simp [p, h1v]
      have hp_lay : ∀ t : Fin (d + 1), altLayer H side M t.val (p t) := by
        intro t
        have ht_lt : t.val < d + 1 := t.isLt
        dsimp only [p]; split_ifs with ht
        · exact h1lay ⟨t.val, by omega⟩
        · have heq : d - (d - i) + (t.val - i) = t.val := by omega
          simpa [heq] using h2lay ⟨t.val - i, by omega⟩
      have hp_st : ∀ t : Fin d, altStep H M t.val (p t.castSucc) (p t.succ) := by
        intro t
        have ht_lt : t.val < d := t.isLt
        by_cases ht1 : t.val < i
        · simp only [p, Fin.val_castSucc, Fin.val_succ, show t.val ≤ i by omega,
            show t.val + 1 ≤ i by omega, ↓reduceDIte]
          exact h1st ⟨t.val, ht1⟩
        · by_cases ht2 : t.val = i
          · have ha : p t.castSucc = q₂ 0 := by
              have : t.castSucc = ⟨i, by omega⟩ := Fin.ext ht2
              rw [this, hp_i, h2v]
            have hb : p t.succ = q₂ ⟨1, by omega⟩ := by
              have hgt : ¬ t.val + 1 ≤ i := by omega
              simp only [p, Fin.val_succ, hgt, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [ha, hb]
            have heq : d - (d - i) + 0 = t.val := by omega
            have hs := h2st ⟨0, by omega⟩
            have hc : (⟨0, by omega⟩ : Fin (d - i)).castSucc = 0 := Fin.ext rfl
            have hsuc : (⟨0, by omega⟩ : Fin (d - i)).succ = ⟨1, by omega⟩ := Fin.ext rfl
            rw [hc, hsuc] at hs
            simpa [heq] using hs
          · have ha : p t.castSucc = q₂ ⟨t.val - i, by omega⟩ := by
              simp [p, show ¬ t.val ≤ i by omega]
            have hb : p t.succ = q₂ ⟨t.val - i + 1, by omega⟩ := by
              have hgt : ¬ t.val + 1 ≤ i := by omega
              simp only [p, Fin.val_succ, hgt, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [ha, hb]
            have heq : d - (d - i) + (t.val - i) = t.val := by omega
            have hs := h2st ⟨t.val - i, by omega⟩
            have hc : (⟨t.val - i, by omega⟩ : Fin (d - i)).castSucc = ⟨t.val - i, by omega⟩ :=
              Fin.ext rfl
            have hsuc : (⟨t.val - i, by omega⟩ : Fin (d - i)).succ = ⟨t.val - i + 1, by omega⟩ :=
              Fin.ext rfl
            rw [hc, hsuc] at hs
            simpa [heq] using hs
      have hp_ud : p ⟨d, Nat.lt_succ_self d⟩ ∉ M.verts := by
        by_cases hid : i = d
        · have h0 : (⟨d - i, Nat.lt_succ_self (d - i)⟩ : Fin (d - i + 1)) = 0 :=
            Fin.ext (by dsimp; omega)
          rw [h0] at h2u
          have hpi : p ⟨d, Nat.lt_succ_self d⟩ = v := by
            have : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := Fin.ext hid.symm
            rw [this, hp_i]
          rwa [hpi, ← h2v]
        · have hgt : ¬ d ≤ i := by omega
          simpa [p, hgt] using h2u
      refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isAugPathOfLen_iff_layered hbip hd_odd hno p).2 ⟨hp_lay, hp_st, hp_ud⟩,
        ⟨⟨i, by omega⟩, hp_i⟩⟩, Prod.ext ?_ ?_⟩
      · funext j
        have hj : j.val ≤ i := by omega
        simp [p, hj]
      · funext j
        have hj_lt : j.val < d - i + 1 := j.isLt
        by_cases hj0 : j.val = 0
        · have : j = 0 := Fin.ext hj0; subst this; simp [p, h1v, h2v]
        · have hgt : ¬ i + j.val ≤ i := by omega
          simp only [p, hgt, ↓reduceDIte]
          congr 1; exact Fin.ext (Nat.add_sub_cancel_left i j.val)
  · intro v hv
    rw [augPathCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨haug, idx, hidx⟩
    obtain ⟨hlay, -, -⟩ := (isAugPathOfLen_iff_layered hbip hd_odd hno p).1 haug
    exact hv idx.val (by omega) (hidx ▸ hlay idx)

/-- For a matching edge `M.Adj u v` with `u` in odd layer `L_i` (`i < d`), its matched partner
`v` lies in layer `L_{i + 1}` and every length-`d` augmenting path through `u` traverses `(u, v)`
(and conversely). -/
theorem augPath_matched_edge_iff {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {side : V → Bool} (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    {M : H.spanningCoe.Subgraph} (hM : M.IsMatching)
    {d : ℕ} (hd_odd : d % 2 = 1) (hno : HasNoShorterAugPath H side M d)
    {i : ℕ} (hi_odd : i % 2 = 1) (hi_lt : i < d) {u v : V}
    (hu : altLayer H side M i u) (huv : M.Adj u v) :
    altLayer H side M (i + 1) v ∧
    ∀ p : Fin (d + 1) → V, IsAugPathOfLen H side M d p →
      ((∃ t : Fin (d + 1), p t = u) ↔ (∃ t : Fin (d + 1), p t = v)) := by
  have hv_lay : altLayer H side M (i + 1) v := by
    refine altLayer_succ.2 ⟨H.edge_vert (M.adj_sub huv).symm, fun j hj hvj ↦ ?_, u, hu, by
      simp only [altStep, show i % 2 ≠ 0 by omega, ↓reduceIte]; exact huv⟩
    cases j with
    | zero => exact (altLayer_zero.1 hvj).2.2 (M.edge_vert huv.symm)
    | succ k =>
      obtain ⟨-, -, w, hw, hst⟩ := altLayer_succ.1 hvj
      have hpar_v : side v = decide ((k + 1) % 2 = 1) := altLayer_side hbip (k + 1) v hvj
      have hpar_u : side u = decide (i % 2 = 1) := altLayer_side hbip i u hu
      have hne := hbip u v (M.adj_sub huv)
      have hk_odd : k % 2 = 1 := by
        simp only [hi_odd, decide_true] at hpar_u
        rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
        · have : (k + 1) % 2 = 1 := by omega
          simp only [this, decide_true] at hpar_v
          exact absurd (hpar_u.trans hpar_v.symm) hne
        · exact hk2
      have hMwv : M.Adj w v := by simpa [altStep, show k % 2 ≠ 0 by omega] using hst
      obtain ⟨z, hz, huniq⟩ := hM (M.edge_vert huv.symm)
      have hwu : w = u := (huniq w hMwv.symm).trans (huniq u huv.symm).symm
      exact altLayer_disjoint (by omega) (hwu ▸ hw) hu
  refine ⟨hv_lay, fun p hp ↦ ?_⟩
  obtain ⟨hlay, hst, -⟩ := (isAugPathOfLen_iff_layered hbip hd_odd hno p).1 hp
  constructor
  · rintro ⟨t, rfl⟩
    have hti : t.val = i := by
      by_contra hne; exact altLayer_disjoint hne (hlay t) hu
    have hstep := hst ⟨i, hi_lt⟩
    have hMi : M.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by
      simpa [altStep, show i % 2 ≠ 0 by omega] using hstep
    have hpt : p ⟨i, by omega⟩ = p t := congrArg p (Fin.ext hti.symm)
    rw [hpt] at hMi
    obtain ⟨z, -, huniq⟩ := hM (M.edge_vert huv)
    have hv_eq : p ⟨i + 1, by omega⟩ = v := (huniq _ hMi).trans (huniq _ huv).symm
    exact ⟨⟨i + 1, by omega⟩, hv_eq⟩
  · rintro ⟨t, rfl⟩
    have hti : t.val = i + 1 := by
      by_contra hne; exact altLayer_disjoint hne (hlay t) hv_lay
    have hstep := hst ⟨i, hi_lt⟩
    have hMi : M.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := by
      simpa [altStep, show i % 2 ≠ 0 by omega] using hstep
    have hpt : p ⟨i + 1, by omega⟩ = p t := congrArg p (Fin.ext hti.symm)
    rw [hpt] at hMi
    obtain ⟨z, -, huniq⟩ := hM (M.edge_vert huv.symm)
    have hu_eq : p ⟨i, by omega⟩ = u := (huniq _ hMi.symm).trans (huniq _ huv.symm).symm
    exact ⟨⟨i, by omega⟩, hu_eq⟩

/-! ### Base-`B` Digit Expansion Helper -/

/-- Exact base-`base` `d`-digit reconstruction for any `x < base ^ d`. -/
theorem sum_base_digits_eq {base d x : ℕ} (hbase : 2 ≤ base) (hx : x < base ^ d) :
    ∑ c ∈ Finset.range d, ((x / base ^ c) % base) * base ^ c = x := by
  induction d generalizing x with
  | zero => simp at hx; simp [hx]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hbd_pos : 0 < base ^ d := pow_pos (by omega) d
    have hq_lt : x / base ^ d < base := by
      rw [Nat.div_lt_iff_lt_mul hbd_pos]
      rwa [← pow_succ']
    have hrem_lt : x % base ^ d < base ^ d := Nat.mod_lt x hbd_pos
    have hcongr : ∑ c ∈ Finset.range d, ((x / base ^ c) % base) * base ^ c =
        ∑ c ∈ Finset.range d, (((x % base ^ d) / base ^ c) % base) * base ^ c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcd : c < d := Finset.mem_range.1 hc
      have hbc_pos : 0 < base ^ c := pow_pos (by omega) c
      have hpow_split : base ^ d = base ^ c * base ^ (d - c) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv_eq :
          x / base ^ c = (x / base ^ d) * base ^ (d - c) + (x % base ^ d) / base ^ c := by
        have hdecomp : x = base ^ c * ((x / base ^ d) * base ^ (d - c)) + x % base ^ d := by
          calc x = base ^ d * (x / base ^ d) + x % base ^ d := (Nat.div_add_mod x (base ^ d)).symm
            _ = base ^ c * base ^ (d - c) * (x / base ^ d) + x % base ^ d := by rw [hpow_split]
            _ = base ^ c * ((x / base ^ d) * base ^ (d - c)) + x % base ^ d := by ring
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hbc_pos]
      have hdvd : base ∣ base ^ (d - c) := dvd_pow_self base (by omega)
      obtain ⟨k, hk⟩ := hdvd
      rw [hdiv_eq, hk, show x / base ^ d * (base * k) = base * (x / base ^ d * k) by ring,
        Nat.mul_add_mod]
    rw [hcongr, ih hrem_lt, Nat.mod_eq_of_lt hq_lt, mul_comm (x / base ^ d),
      Nat.mod_add_div x (base ^ d)]

end Papers.arxiv_2011_10014
