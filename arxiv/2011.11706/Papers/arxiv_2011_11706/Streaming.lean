module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2011_11706.Planar
public import Papers.arxiv_2011_11706.EdgeSampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Vertex-Arrival Streaming Algorithm for Planar Matching Size (`thm:planar`)

This module formalizes Section 3.1 and Theorem `thm:planar` of Hossein Jowhari, *An Estimator for
Matching Size in Low Arboricity Graphs with Two Applications* (`arXiv:2011.11706`,
`main.tex:910-948`), instantiated directly on `Cslib.Streaming.Algorithm` and
`Cslib.Streaming.Randomized` from `CslibFrontier.Computability.Streaming.Basic`.

## Main definitions

* `Papers.arxiv_2011_11706.IsVertexArrivalStream`: predicate asserting that a stream
  `s : List (Fin n × Finset (Fin n))` presents every vertex of `G` exactly once together with its
  neighborhood `G.neighborFinset u` (`main.tex:123-127`).
* `Papers.arxiv_2011_11706.StreamState`: concrete bounded-bit memory state combining Thread 1
  (degree and minimum-neighbor-degree trackers for `r` parallel samples of size `s = ⌈√n⌉`) and
  Thread 2 (greedy maximal matching capped at `s` edges).
* `Papers.arxiv_2011_11706.planarMatchingStream`: the randomized one-pass streaming algorithm
  `Cslib.Streaming.Randomized` (`main.tex:924-930`).
* `Papers.arxiv_2011_11706.streamSpaceBits`: explicit bit-complexity upper bound
  `2 * (r + 1) * s * Nat.clog 2 (n + 2) = O((√n / ε²) log n)` bits (`O(√n / ε²)` words).

## Main results

* `Papers.arxiv_2011_11706.planarMatchingStream_spaceLE`: bit-space complexity guarantee
  `(planarMatchingStream n ε hn).SpaceLE n (streamSpaceBits n ε)`.
* `Papers.arxiv_2011_11706.streaming_planar_matching_approx`: **Theorem `thm:planar`**
  (`main.tex:943-948`), proving that on every finite topologically planar graph `G` on `Fin n`
  (`n ≥ 1`) and every vertex-arrival stream of `G`, `planarMatchingStream` returns an estimate
  `est` satisfying `m(G) ≤ est ≤ (3.5 + ε) * m(G)` with error probability at most `1 / 8`
  (success probability at least `7 / 8`) while using at most `streamSpaceBits n ε` bits of space.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph Cslib.Streaming Cslib.Probability.PMF

section StreamingDefs

/-- A **vertex-arrival stream** (adjacency-list stream) of a graph `G` on `Fin n` presents every
vertex `u : Fin n` exactly once, accompanied by its neighborhood `G.neighborFinset u`
(`main.tex:123-127`). -/
def IsVertexArrivalStream {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : List (Fin n × Finset (Fin n))) : Prop :=
  (s.map Prod.fst).Nodup ∧
    (∀ u : Fin n, u ∈ s.map Prod.fst) ∧
    (∀ p ∈ s, p.2 = G.neighborFinset p.1)

/-- Characterization of `IsVertexArrivalStream G s`. -/
theorem isVertexArrivalStream_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : List (Fin n × Finset (Fin n))) :
    IsVertexArrivalStream G s ↔
      (s.map Prod.fst).Nodup ∧
        (∀ u : Fin n, u ∈ s.map Prod.fst) ∧
        (∀ p ∈ s, p.2 = G.neighborFinset p.1) := by
  rfl

/-- Every valid vertex-arrival stream of a graph on `Fin n` has length `n`. -/
theorem IsVertexArrivalStream.length_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : List (Fin n × Finset (Fin n))} (hs : IsVertexArrivalStream G s) :
    s.length = n := by
  have hnodup : (s.map Prod.fst).Nodup := hs.1
  have htoFinset : (s.map Prod.fst).toFinset = Finset.univ := by
    ext u
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hs.2.1 u
  have hlen : (s.map Prod.fst).length = (s.map Prod.fst).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [List.length_map, htoFinset, Finset.card_univ, Fintype.card_fin] at hlen
  exact hlen

/-- Sample size `s = ⌈√n⌉` for Thread 1 and the greedy cap for Thread 2 (`main.tex:926-930`). -/
noncomputable def streamSampleSize (n : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (n : ℝ))

/-- Rescaled relative accuracy parameter `ε' = min (ε / 16) (1 / 2)` ensuring that a
`(1 ± ε')`-approximation to `ℓ(G) ∈ [m(G), 3.5 m(G)]` rescales into `[m(G), (3.5 + ε) m(G)]`. -/
noncomputable def streamInnerEps (ε : ℝ) : ℝ :=
  min (ε / 16) (1 / 2)

/-- Parallel repetition count `r = ⌈8 / (ε')²⌉` for Thread 1 (`main.tex:859`, `926`). -/
noncomputable def streamReps (ε : ℝ) : ℕ :=
  Nat.ceil (8 / (streamInnerEps ε) ^ 2)

/-- Positivity of `streamInnerEps ε` when `0 < ε`. -/
theorem streamInnerEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < streamInnerEps ε :=
  lt_min (by positivity) (by norm_num)

/-- Upper bound `streamInnerEps ε ≤ 1 / 2`. -/
theorem streamInnerEps_le_half (ε : ℝ) : streamInnerEps ε ≤ 1 / 2 :=
  min_le_right _ _

/-- Upper bound `streamInnerEps ε ≤ ε / 16`. -/
theorem streamInnerEps_le_div (ε : ℝ) : streamInnerEps ε ≤ ε / 16 :=
  min_le_left _ _

/-- Explicit ceiling characterization of `streamReps ε`. -/
theorem streamReps_eq_ceil (ε : ℝ) : streamReps ε = Nat.ceil (8 / (streamInnerEps ε) ^ 2) := by
  rfl

/-- Explicit bit-space upper bound `2 * (r + 1) * s * ⌈log₂(n + 2)⌉` (`O((√n / ε²) log n)` bits,
equivalently `O(√n / ε²)` words of `⌈log₂(n + 2)⌉` bits; `main.tex:85`, `250`, `913`, `947`). -/
noncomputable def streamSpaceBits (n : ℕ) (ε : ℝ) : ℕ :=
  2 * (streamReps ε + 1) * streamSampleSize n * Nat.clog 2 (n + 2)

/-- Basic bounds on `streamSampleSize n`: for `1 ≤ n`, `1 ≤ s ≤ n` and `n ≤ s²`. -/
theorem streamSampleSize_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ streamSampleSize n ∧ streamSampleSize n ≤ n ∧ (n : ℝ) ≤ (streamSampleSize n : ℝ) ^ 2 := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_pos
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 1 ≤ streamSampleSize n := by
    have : (1 : ℝ) ≤ (streamSampleSize n : ℝ) := hsqrt_ge.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h2 : streamSampleSize n ≤ n := by
    exact Nat.ceil_le.mpr hsqrt_le
  have h3 : (n : ℝ) ≤ (streamSampleSize n : ℝ) ^ 2 := by
    have hle : Real.sqrt (n : ℝ) ≤ (streamSampleSize n : ℝ) := Nat.le_ceil _
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (n : ℝ)]) hle
    rwa [Real.sq_sqrt (by linarith)] at hsq
  exact ⟨h1, h2, h3⟩

/-- Concrete bounded memory state for the two-thread streaming algorithm:
* `tracker j i`: `(deg, minNbrDeg)` for the `i`-th sampled vertex of repetition `j`,
* `greedy`: up to `s` matched edges discovered greedily in Thread 2. -/
structure StreamState (n s r : ℕ) where
  /-- Degree and minimum observed neighbor degree for each repetition `j` and sampled slot `i`. -/
  tracker : Fin r → Fin s → Fin (n + 1) × Fin (n + 2)
  /-- Up to `s` edges stored by the capped greedy maximal matching thread. -/
  greedy : Fin s → Option (Fin n × Fin n)

/-- `Fintype` instance on `StreamState n s r` via its canonical product equivalence. -/
private def streamStateEquiv (n s r : ℕ) :
    StreamState n s r ≃
      (Fin r → Fin s → Fin (n + 1) × Fin (n + 2)) × (Fin s → Option (Fin n × Fin n)) where
  toFun st := (st.tracker, st.greedy)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality bound on `StreamState n s r`: at most `2 ^ (2 * (r + 1) * s * ⌈log₂(n + 2)⌉)`. -/
private lemma card_streamState_le (n s r : ℕ) :
    let _ : Fintype (StreamState n s r) := Fintype.ofEquiv _ (streamStateEquiv n s r).symm
    Fintype.card (StreamState n s r) ≤ 2 ^ (2 * (r + 1) * s * Nat.clog 2 (n + 2)) := by
  intro _
  rw [Fintype.card_congr (streamStateEquiv n s r), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have h1 : (n + 1) * (n + 2) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : n * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
  have hpow1 : (((n + 1) * (n + 2)) ^ s) ^ r ≤ ((n + 2) ^ 2) ^ (s * r) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_left h1 (s * r)
  have hpow2 : (n * n + 1) ^ s ≤ ((n + 2) ^ 2) ^ s := Nat.pow_le_pow_left h2 s
  have hprod : (((n + 1) * (n + 2)) ^ s) ^ r * (n * n + 1) ^ s ≤
      (n + 2) ^ (2 * (r + 1) * s) := by
    calc
      (((n + 1) * (n + 2)) ^ s) ^ r * (n * n + 1) ^ s
          ≤ ((n + 2) ^ 2) ^ (s * r) * ((n + 2) ^ 2) ^ s := Nat.mul_le_mul hpow1 hpow2
      _ = ((n + 2) ^ 2) ^ (s * r + s) := (pow_add _ _ _).symm
      _ = (n + 2) ^ (2 * (s * r + s)) := (pow_mul _ _ _).symm
      _ = (n + 2) ^ (2 * (r + 1) * s) := by congr 1; ring
  have hclog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega) (n + 2)
  calc
    (((n + 1) * (n + 2)) ^ s) ^ r * (n * n + 1) ^ s
        ≤ (n + 2) ^ (2 * (r + 1) * s) := hprod
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (2 * (r + 1) * s) := Nat.pow_le_pow_left hclog _
    _ = 2 ^ (2 * (r + 1) * s * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]

/-- Matched vertices currently present in the greedy matching state `F`. -/
def greedyMatchedVerts {n s : ℕ} (F : Fin s → Option (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion fun idx : Fin s ↦
    match F idx with
    | some (a, b) => {a, b}
    | none => ∅

/-- Number of edges currently stored in the greedy matching state `F`. -/
def greedyCount {n s : ℕ} (F : Fin s → Option (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter fun idx : Fin s ↦ (F idx).isSome).card

/-- Greedy update step for Thread 2 upon arrival of vertex `u` and its adjacency set `adj`. -/
def greedyUpdate {n s : ℕ} (F : Fin s → Option (Fin n × Fin n))
    (item : Fin n × Finset (Fin n)) : Fin s → Option (Fin n × Fin n) :=
  let u := item.1
  let adj := item.2
  let matched := greedyMatchedVerts F
  let freeSlots := Finset.univ.filter fun idx : Fin s ↦ F idx = none
  let availNbrs := adj.filter fun v ↦ v ∉ matched ∧ v ≠ u
  if h : freeSlots.Nonempty ∧ u ∉ matched ∧ availNbrs.Nonempty then
    let idx₀ := freeSlots.min' h.1
    let v₀ := availNbrs.min' h.2.2
    Function.update F idx₀ (some (u, v₀))
  else F

/-- Deterministic one-pass streaming algorithm for fixed sampled subsets
`ω : Fin r → SubsetsCard (Fin n) s` (`main.tex:914-937`). -/
noncomputable def planarMatchingStreamDet (n : ℕ) (ε : ℝ)
    (ω : Fin (streamReps ε) → SubsetsCard (Fin n) (streamSampleSize n)) :
    Algorithm (StreamState n (streamSampleSize n) (streamReps ε))
      (Fin n × Finset (Fin n)) ℝ :=
  let s := streamSampleSize n
  let r := streamReps ε
  let eps' := streamInnerEps ε
  let sampled : Fin r → Fin s → Fin n := fun j i ↦ (ω j).1.orderEmbOfFin (ω j).2 i
  { init :=
      { tracker := fun _ _ ↦ (⟨0, Nat.zero_lt_succ n⟩, ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
        greedy := fun _ ↦ none }
    update := fun st item ↦
      let u := item.1
      let adj := item.2
      let deg_u : Fin (n + 1) := ⟨adj.card, Nat.lt_succ_of_le (by
        have := Finset.card_le_univ adj; simpa using this)⟩
      let deg_u' : Fin (n + 2) := ⟨adj.card, Nat.lt_succ_of_lt deg_u.2⟩
      { tracker := fun j i ↦
          let x := sampled j i
          let cur := st.tracker j i
          let newDeg := if u = x then deg_u else cur.1
          let newMin := if x ∈ adj then min cur.2 deg_u' else cur.2
          (newDeg, newMin)
        greedy := greedyUpdate st.greedy item }
    output := fun st ↦
      let k := greedyCount st.greedy
      if k < s then 2 * (k : ℝ)
      else
        let raw := ((n : ℝ) / (s : ℝ)) *
          ((∑ j : Fin r,
            ((Finset.univ.filter fun i : Fin s ↦
              (st.tracker j i).2.1 ≤ (st.tracker j i).1.1).card : ℝ)) / (r : ℝ))
        raw / (1 - eps') }

/-- The randomized one-pass vertex-arrival streaming algorithm (`main.tex:924-930`) as a
`Cslib.Streaming.Randomized` distribution over `planarMatchingStreamDet`. -/
noncomputable def planarMatchingStream (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) :
    Randomized (StreamState n (streamSampleSize n) (streamReps ε))
      (Fin n × Finset (Fin n)) ℝ :=
  have : Nonempty (SubsetsCard (Fin n) (streamSampleSize n)) :=
    nonempty_subsetsCard (by simpa using (streamSampleSize_bounds hn).2.1)
  (uniformOfFintype (Fin (streamReps ε) → SubsetsCard (Fin n) (streamSampleSize n))).map
    (planarMatchingStreamDet n ε)

end StreamingDefs

section StreamingProofs

/-- Space complexity bound: every drawn deterministic algorithm uses at most `streamSpaceBits n ε`
bits of memory (`main.tex:913`, `922`, `947`). -/
theorem planarMatchingStream_spaceLE (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) :
    (planarMatchingStream n ε hn).SpaceLE n (streamSpaceBits n ε) := by
  intro A _
  let _ : Fintype (StreamState n (streamSampleSize n) (streamReps ε)) :=
    Fintype.ofEquiv _ (streamStateEquiv n (streamSampleSize n) (streamReps ε)).symm
  exact Algorithm.spaceLE_of_card_le (card_streamState_le n (streamSampleSize n) (streamReps ε))

/-- Thread 1 fold invariant: after reading a prefix `p` of a valid vertex-arrival stream of `G`,
each tracker slot `(j, i)` records `G.degree x` once `x` arrives and the exact minimum neighbor
degree among arrived neighbors of `x`. -/
private lemma tracker_foldl_inv {n : ℕ} (ε : ℝ)
    (ω : Fin (streamReps ε) → SubsetsCard (Fin n) (streamSampleSize n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (j : Fin (streamReps ε)) (i : Fin (streamSampleSize n)) :
    let A := planarMatchingStreamDet n ε ω
    let x := (ω j).1.orderEmbOfFin (ω j).2 i
    ∀ p : List (Fin n × Finset (Fin n)), (∀ q ∈ p, q.2 = G.neighborFinset q.1) →
      let tr := (A.state p).tracker j i
      (x ∈ p.map Prod.fst → tr.1.1 = G.degree x) ∧
      (∀ v ∈ p.map Prod.fst, G.Adj x v → tr.2.1 ≤ G.degree v) ∧
      (tr.2.1 = n + 1 ∨ ∃ v ∈ p.map Prod.fst, G.Adj x v ∧ tr.2.1 = G.degree v) := by
  intro A x p hp
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, by simp, Or.inl rfl⟩
  | append_singleton p item ih =>
    have hp' : ∀ q ∈ p, q.2 = G.neighborFinset q.1 :=
      fun q hq ↦ hp q (List.mem_append_left _ hq)
    have hitem : item.2 = G.neighborFinset item.1 :=
      hp item (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨hdeg_ih, hmin_le_ih, hmin_wit_ih⟩ := ih hp'
    have hst : A.state (p ++ [item]) = A.update (A.state p) item := by
      simp [Algorithm.state, Algorithm.stateFrom, List.foldl_append]
    rw [hst]
    simp only [A, planarMatchingStreamDet, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton]
    refine ⟨?_, ?_, ?_⟩
    · rintro (hxp | hxe)
      · by_cases hux : item.1 = x
        · change (if item.1 = x then ⟨item.2.card, _⟩ else ((A.state p).tracker j i).1).1 =
            G.degree x
          rw [ite_eq_left hux]
          dsimp only
          rw [hitem, hux, G.card_neighborFinset_eq_degree]
        · change (if item.1 = x then ⟨item.2.card, _⟩ else ((A.state p).tracker j i).1).1 =
            G.degree x
          rw [ite_eq_right hux]
          exact hdeg_ih hxp
      · change (if item.1 = x then ⟨item.2.card, _⟩ else ((A.state p).tracker j i).1).1 =
          G.degree x
        rw [ite_eq_left hxe.symm]
        dsimp only
        rw [hitem, ← hxe, G.card_neighborFinset_eq_degree]
    · intro v hv hxv
      have hadj_iff : x ∈ item.2 ↔ G.Adj x item.1 := by
        rw [hitem, mem_neighborFinset]; exact G.adj_comm _ _
      change (if x ∈ item.2 then min ((A.state p).tracker j i).2 ⟨item.2.card, _⟩
        else ((A.state p).tracker j i).2).1 ≤ G.degree v
      rcases hv with hvp | rfl
      · by_cases hmem : x ∈ item.2
        · rw [ite_eq_left hmem]
          exact (min_le_left _ _).trans (hmin_le_ih v hvp hxv)
        · rw [ite_eq_right hmem]
          exact hmin_le_ih v hvp hxv
      · have hmem : x ∈ item.2 := hadj_iff.mpr hxv
        rw [ite_eq_left hmem]
        have hle : (min ((A.state p).tracker j i).2
            ⟨item.2.card, Nat.lt_succ_of_lt (Nat.lt_succ_of_le (by
              have := Finset.card_le_univ item.2; simpa using this))⟩).1 ≤ item.2.card :=
          min_le_right _ _
        exact hle.trans_eq (by rw [hitem, G.card_neighborFinset_eq_degree])
    · have hadj_iff : x ∈ item.2 ↔ G.Adj x item.1 := by
        rw [hitem, mem_neighborFinset]; exact G.adj_comm _ _
      change (if x ∈ item.2 then min ((A.state p).tracker j i).2 ⟨item.2.card, _⟩
          else ((A.state p).tracker j i).2).1 = n + 1 ∨
        ∃ v, (v ∈ p.map Prod.fst ∨ v = item.1) ∧ G.Adj x v ∧
          (if x ∈ item.2 then min ((A.state p).tracker j i).2 ⟨item.2.card, _⟩
            else ((A.state p).tracker j i).2).1 = G.degree v
      by_cases hmem : x ∈ item.2
      · rw [ite_eq_left hmem]
        have hcases : min ((A.state p).tracker j i).2.1 item.2.card =
            ((A.state p).tracker j i).2.1 ∨
            min ((A.state p).tracker j i).2.1 item.2.card = item.2.card :=
          min_choice _ _
        have hlt2 : item.2.card < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_of_le (by
          have := Finset.card_le_univ item.2; simpa using this))
        rcases hcases with h1 | h2
        · have hval : (min ((A.state p).tracker j i).2 ⟨item.2.card, hlt2⟩).1 =
              ((A.state p).tracker j i).2.1 := by simpa [Fin.val_min] using h1
          rw [hval]
          rcases hmin_wit_ih with htop | ⟨v, hvp, hxv, hveq⟩
          · exact Or.inl htop
          · exact Or.inr ⟨v, Or.inl hvp, hxv, hveq⟩
        · right
          refine ⟨item.1, Or.inr rfl, hadj_iff.mp hmem, ?_⟩
          have hval : (min ((A.state p).tracker j i).2 ⟨item.2.card, hlt2⟩).1 = item.2.card := by
            simpa [Fin.val_min] using h2
          rw [hval, hitem, G.card_neighborFinset_eq_degree]
      · rw [ite_eq_right hmem]
        rcases hmin_wit_ih with htop | ⟨v, hvp, hxv, hveq⟩
        · exact Or.inl htop
        · exact Or.inr ⟨v, Or.inl hvp, hxv, hveq⟩

/-- After a complete vertex-arrival stream of `G`, Thread 1's raw average equals
`avgEstimate G (streamSampleSize n) (streamReps ε) ω`. -/
private lemma stream_thread1_eq_avgEstimate {n : ℕ} (ε : ℝ)
    (ω : Fin (streamReps ε) → SubsetsCard (Fin n) (streamSampleSize n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s_stream : List (Fin n × Finset (Fin n))} (hs : IsVertexArrivalStream G s_stream) :
    let A := planarMatchingStreamDet n ε ω
    let st := A.state s_stream
    ((n : ℝ) / (streamSampleSize n : ℝ)) *
        ((∑ j : Fin (streamReps ε),
          ((Finset.univ.filter fun i : Fin (streamSampleSize n) ↦
            (st.tracker j i).2.1 ≤ (st.tracker j i).1.1).card : ℝ)) / (streamReps ε : ℝ)) =
      avgEstimate G (streamSampleSize n) (streamReps ε) ω := by
  classical
  intro A st
  rw [avgEstimate_eq_sum_div]
  simp_rw [singleTrialEstimate_eq_mul_card, Fintype.card_fin]
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let emb := (ω j).1.orderEmbOfFin (ω j).2
  have hiff : ∀ i : Fin (streamSampleSize n),
      (st.tracker j i).2.1 ≤ (st.tracker j i).1.1 ↔ IsLocallySuperior G (emb i) := by
    intro i
    obtain ⟨hdeg, hmin_le, hmin_wit⟩ := tracker_foldl_inv ε ω G j i s_stream hs.2.2
    have hdeg_eq : (st.tracker j i).1.1 = G.degree (emb i) := hdeg (hs.2.1 (emb i))
    rw [hdeg_eq, isLocallySuperior_iff_degree]
    constructor
    · intro hle
      have hne_top : (st.tracker j i).2.1 ≠ n + 1 := by
        have hlt : G.degree (emb i) ≤ n := by
          rw [← G.card_neighborFinset_eq_degree]
          simpa using Finset.card_le_univ (G.neighborFinset (emb i))
        omega
      rcases hmin_wit with htop | ⟨v, _, hxv, hveq⟩
      · exact False.elim (hne_top htop)
      · exact ⟨v, hxv, hveq ▸ hle⟩
    · rintro ⟨v, hxv, hvdeg⟩
      exact (hmin_le v (hs.2.1 v) hxv).trans hvdeg
  let f : ↥(Finset.univ.filter fun i : Fin (streamSampleSize n) ↦
        (st.tracker j i).2.1 ≤ (st.tracker j i).1.1) →
      ↥((ω j).1.filter (IsLocallySuperior G)) := fun ⟨i, hi⟩ ↦
    ⟨emb i, Finset.mem_filter.mpr
      ⟨(ω j).1.orderEmbOfFin_mem (ω j).2 i, (hiff i).mp (Finset.mem_filter.mp hi).2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨i₁, _⟩ ⟨i₂, _⟩ h ↦
        Subtype.ext (emb.injective (by simpa [f] using congrArg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨hxω, hxL⟩ := Finset.mem_filter.mp hx
    have hrange : Set.range emb = ((ω j).1 : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
    have hx_ran : x ∈ Set.range emb := hrange.symm ▸ hxω
    obtain ⟨i, rfl⟩ := hx_ran
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff i).mpr hxL⟩⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- Thread 2 invariant: the greedy state always stores pairwise vertex-disjoint edges of `G`,
and its matched vertices grow monotonically. -/
private def GreedyValid {n s : ℕ} (G : SimpleGraph (Fin n))
    (F : Fin s → Option (Fin n × Fin n)) : Prop :=
  (∀ idx a b, F idx = some (a, b) → G.Adj a b) ∧
    (∀ idx₁ idx₂ a₁ b₁ a₂ b₂, F idx₁ = some (a₁, b₁) → F idx₂ = some (a₂, b₂) →
      idx₁ ≠ idx₂ → a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂)

/-- `greedyUpdate` preserves `GreedyValid` and never removes already-matched vertices or edges. -/
private lemma greedyUpdate_inv {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Fin s → Option (Fin n × Fin n)} (hvalid : GreedyValid G F)
    {item : Fin n × Finset (Fin n)} (hitem : item.2 = G.neighborFinset item.1) :
    GreedyValid G (greedyUpdate F item) ∧
      greedyMatchedVerts F ⊆ greedyMatchedVerts (greedyUpdate F item) ∧
      (∀ idx e, F idx = some e → greedyUpdate F item idx = some e) ∧
      (greedyCount (greedyUpdate F item) < s →
        item.1 ∈ greedyMatchedVerts (greedyUpdate F item) ∨
          ∀ v : Fin n, G.Adj item.1 v → v ∈ greedyMatchedVerts (greedyUpdate F item)) := by
  classical
  unfold greedyUpdate
  dsimp only
  split_ifs with h
  · obtain ⟨hfree, hu_not, havail⟩ := h
    let idx₀ := (Finset.univ.filter fun idx : Fin s ↦ F idx = none).min' hfree
    let v₀ := (item.2.filter fun v ↦ v ∉ greedyMatchedVerts F ∧ v ≠ item.1).min' havail
    have hidx₀_none : F idx₀ = none := (Finset.mem_filter.mp (Finset.min'_mem _ hfree)).2
    have hv₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ havail)
    have huv₀ : G.Adj item.1 v₀ := (mem_neighborFinset G item.1 v₀).mp (hitem ▸ hv₀_mem.1)
    have hv₀_not : v₀ ∉ greedyMatchedVerts F := hv₀_mem.2.1
    have hnot_in : ∀ w, w ∉ greedyMatchedVerts F → ∀ idx a b, F idx = some (a, b) →
        w ≠ a ∧ w ≠ b := by
      intro w hw idx a b hF
      constructor <;> intro heq <;> apply hw <;>
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, by simp [hF, heq]⟩
    have hvalid' : GreedyValid G (Function.update F idx₀ (some (item.1, v₀))) := by
      refine ⟨fun idx a b hF ↦ ?_, fun idx₁ idx₂ a₁ b₁ a₂ b₂ h1 h2 hne ↦ ?_⟩
      · by_cases hi : idx = idx₀
        · subst hi; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hF
          rcases hF with ⟨rfl, rfl⟩; exact huv₀
        · rw [Function.update_of_ne hi] at hF; exact hvalid.1 idx a b hF
      · by_cases hi1 : idx₁ = idx₀
        · subst hi1
          have hi2 : idx₂ ≠ idx₀ := hne.symm
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h1
          rw [Function.update_of_ne hi2] at h2
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨(hnot_in item.1 hu_not idx₂ a₂ b₂ h2).1, (hnot_in item.1 hu_not idx₂ a₂ b₂ h2).2,
            (hnot_in v₀ hv₀_not idx₂ a₂ b₂ h2).1, (hnot_in v₀ hv₀_not idx₂ a₂ b₂ h2).2⟩
        · by_cases hi2 : idx₂ = idx₀
          · subst hi2
            rw [Function.update_of_ne hi1] at h1
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact ⟨(hnot_in item.1 hu_not idx₁ a₁ b₁ h1).1.symm,
              (hnot_in v₀ hv₀_not idx₁ a₁ b₁ h1).1.symm,
              (hnot_in item.1 hu_not idx₁ a₁ b₁ h1).2.symm,
              (hnot_in v₀ hv₀_not idx₁ a₁ b₁ h1).2.symm⟩
          · rw [Function.update_of_ne hi1] at h1
            rw [Function.update_of_ne hi2] at h2
            exact hvalid.2 idx₁ idx₂ a₁ b₁ a₂ b₂ h1 h2 hne
    have hmono_slot : ∀ idx e, F idx = some e →
        Function.update F idx₀ (some (item.1, v₀)) idx = some e := by
      intro idx e hF
      have hne : idx ≠ idx₀ := fun h' ↦ by rw [h', hidx₀_none] at hF; simp at hF
      rw [Function.update_of_ne hne, hF]
    have hmono_verts : greedyMatchedVerts F ⊆
        greedyMatchedVerts (Function.update F idx₀ (some (item.1, v₀))) := by
      intro w hw
      obtain ⟨idx, _, hwidx⟩ := Finset.mem_biUnion.mp hw
      cases hF : F idx with
      | none => rw [hF] at hwidx; exact False.elim (Finset.notMem_empty _ hwidx)
      | some e =>
        rw [hF] at hwidx
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
          by rw [hmono_slot idx e hF]; exact hwidx⟩
    refine ⟨hvalid', hmono_verts, hmono_slot, fun _ ↦ Or.inl ?_⟩
    refine Finset.mem_biUnion.mpr ⟨idx₀, Finset.mem_univ _, ?_⟩
    change item.1 ∈ match Function.update F idx₀ (some (item.1, v₀)) idx₀ with
      | some (a, b) => ({a, b} : Finset (Fin n))
      | none => ∅
    simp
  · refine ⟨hvalid, Finset.Subset.rfl, fun _ _ hF ↦ hF, fun hlt ↦ ?_⟩
    have hfree : (Finset.univ.filter fun idx : Fin s ↦ F idx = none).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      have hall : (Finset.univ.filter fun idx : Fin s ↦ (F idx).isSome) = Finset.univ := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases hF : F idx with
        | none => exact False.elim (hempty (Finset.mem_univ idx) hF)
        | some _ => rfl
      have : greedyCount F = s := by simp [greedyCount, hall]
      omega
    by_cases hum : item.1 ∈ greedyMatchedVerts F
    · exact Or.inl hum
    · right
      intro v huv
      by_contra hvm
      apply h
      refine ⟨hfree, hum, ⟨v, Finset.mem_filter.mpr
        ⟨hitem.symm ▸ (mem_neighborFinset G item.1 v).mpr huv, hvm, huv.ne.symm⟩⟩⟩

/-- Every valid `GreedyValid` state encodes a matching of `G` of size `greedyCount F`,
hence `greedyCount F ≤ matchingSize G`, and if every edge of `G` meets `greedyMatchedVerts F`,
then `matchingSize G ≤ 2 * greedyCount F`. -/
private lemma greedyValid_matching_bounds {n s : ℕ} {G : SimpleGraph (Fin n)}
    {F : Fin s → Option (Fin n × Fin n)} (hvalid : GreedyValid G F) :
    greedyCount F ≤ matchingSize G ∧
      ((∀ u v : Fin n, G.Adj u v → u ∈ greedyMatchedVerts F ∨ v ∈ greedyMatchedVerts F) →
        matchingSize G ≤ 2 * greedyCount F) := by
  classical
  let E : Finset (Sym2 (Fin n)) :=
    Finset.univ.biUnion fun idx : Fin s ↦
      match F idx with
      | some (a, b) => {s(a, b)}
      | none => ∅
  have hmemE : ∀ e : Sym2 (Fin n), e ∈ E ↔ ∃ idx a b, F idx = some (a, b) ∧ e = s(a, b) := by
    intro e
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, hidx⟩
      cases h : F idx with
      | none => rw [h] at hidx; exact False.elim (Finset.notMem_empty _ hidx)
      | some p =>
        rcases p with ⟨a, b⟩
        rw [h, Finset.mem_singleton] at hidx
        exact ⟨idx, a, b, h, hidx⟩
    · rintro ⟨idx, a, b, h, rfl⟩
      exact ⟨idx, by rw [h, Finset.mem_singleton]⟩
  have hE_card : E.card = greedyCount F := by
    let S := Finset.univ.filter fun idx : Fin s ↦ (F idx).isSome
    have hex : ∀ idx : S, ∃ a b, F idx.1 = some (a, b) := fun ⟨idx, hidx⟩ ↦ by
      cases h : F idx with
      | none => have := (Finset.mem_filter.mp hidx).2; rw [h] at this; simp at this
      | some p => exact ⟨p.1, p.2, rfl⟩
    let g : S → E := fun idx ↦
      let a := Classical.choose (hex idx)
      let b := Classical.choose (Classical.choose_spec (hex idx))
      ⟨s(a, b), (hmemE _).mpr ⟨idx.1, a, b, Classical.choose_spec (Classical.choose_spec (hex idx)),
        rfl⟩⟩
    have hg : Function.Bijective g := by
      refine ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hs1 := Classical.choose_spec (Classical.choose_spec (hex ⟨i₁, hi₁⟩))
        have hs2 := Classical.choose_spec (Classical.choose_spec (hex ⟨i₂, hi₂⟩))
        have heq' : s(Classical.choose (hex ⟨i₁, hi₁⟩),
            Classical.choose (Classical.choose_spec (hex ⟨i₁, hi₁⟩))) =
            s(Classical.choose (hex ⟨i₂, hi₂⟩),
              Classical.choose (Classical.choose_spec (hex ⟨i₂, hi₂⟩))) := by
          simpa [g] using congrArg Subtype.val heq
        by_contra hne
        have hsep := hvalid.2 i₁ i₂ _ _ _ _ hs1 hs2 (fun h ↦ hne (Subtype.ext h))
        rcases Sym2.eq_iff.mp heq' with ⟨h, _⟩ | ⟨h, _⟩
        · exact hsep.1 h
        · exact hsep.2.1 h
      · obtain ⟨idx, a, b, hF, rfl⟩ := (hmemE e).mp he
        have hidx : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hF]⟩
        refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
        dsimp only [g]
        have hs' := Classical.choose_spec (Classical.choose_spec (hex ⟨idx, hidx⟩))
        have heq : some (Classical.choose (hex ⟨idx, hidx⟩),
            Classical.choose (Classical.choose_spec (hex ⟨idx, hidx⟩))) = some (a, b) :=
          hs'.symm.trans hF
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact congrArg₂ (fun x y ↦ s(x, y)) heq.1 heq.2
    have hcard := Fintype.card_of_bijective hg
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard.symm
  have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨idx, a, b, hF, rfl⟩ := (hmemE e).mp he
    exact G.mem_edgeSet.mpr (hvalid.1 idx a b hF)
  have hE_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ v : Fin n, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    obtain ⟨i₁, a₁, b₁, h1, rfl⟩ := (hmemE e₁).mp he₁
    obtain ⟨i₂, a₂, b₂, h2, rfl⟩ := (hmemE e₂).mp he₂
    by_cases hEq : i₁ = i₂
    · subst hEq; rw [h1] at h2; cases h2; rfl
    · have hsep := hvalid.2 i₁ i₂ a₁ b₁ a₂ b₂ h1 h2 hEq
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
      · exact False.elim (hsep.1 h)
      · exact False.elim (hsep.2.1 h)
      · exact False.elim (hsep.2.2.1 h)
      · exact False.elim (hsep.2.2.2 h)
  let M := matchingOfEdgeFinset G E hE_sub
  have hM : M.IsMatching := isMatching_matchingOfEdgeFinset G E hE_sub hE_disj
  have hM_card : M.edgeSet.ncard = greedyCount F := by
    rw [edgeSet_matchingOfEdgeFinset, Set.ncard_coe_finset, hE_card]
  have hM_verts : M.verts = (greedyMatchedVerts F : Set (Fin n)) := by
    ext v
    rw [show M.verts = (matchingOfEdgeFinset G E hE_sub).verts from rfl,
      mem_verts_matchingOfEdgeFinset_iff]
    simp only [Finset.mem_coe, greedyMatchedVerts, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heE, hve⟩
      obtain ⟨idx, a, b, hF, rfl⟩ := (hmemE e).mp heE
      exact ⟨idx, by rw [hF]; simpa [Sym2.mem_iff] using hve⟩
    · rintro ⟨idx, hvidx⟩
      cases h : F idx with
      | none => rw [h] at hvidx; exact False.elim (Finset.notMem_empty _ hvidx)
      | some p =>
        rcases p with ⟨a, b⟩
        rw [h] at hvidx
        exact ⟨s(a, b), (hmemE _).mpr ⟨idx, a, b, h, rfl⟩, by simpa [Sym2.mem_iff] using hvidx⟩
  refine ⟨hM_card ▸ ncard_edgeSet_le_matchingSize hM, fun hcov ↦ ?_⟩
  rw [← hM_card]
  exact matchingSize_le_two_mul_maximal hM fun u v huv ↦ by
    rw [hM_verts]; exact hcov u v huv

/-- Full Thread 2 fold correctness over any vertex-arrival stream of `G`. -/
private lemma stream_thread2_correct {n : ℕ} (ε : ℝ)
    (ω : Fin (streamReps ε) → SubsetsCard (Fin n) (streamSampleSize n))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s_stream : List (Fin n × Finset (Fin n))} (hs : IsVertexArrivalStream G s_stream) :
    let F := ((planarMatchingStreamDet n ε ω).state s_stream).greedy
    greedyCount F ≤ matchingSize G ∧
      (greedyCount F < streamSampleSize n → matchingSize G ≤ 2 * greedyCount F) := by
  let A := planarMatchingStreamDet n ε ω
  have hfold : ∀ p : List (Fin n × Finset (Fin n)), (∀ q ∈ p, q.2 = G.neighborFinset q.1) →
      GreedyValid G (A.state p).greedy ∧
        (greedyCount (A.state p).greedy < streamSampleSize n →
          ∀ u ∈ p.map Prod.fst,
            u ∈ greedyMatchedVerts (A.state p).greedy ∨
              ∀ v : Fin n, G.Adj u v → v ∈ greedyMatchedVerts (A.state p).greedy) := by
    intro p hp
    induction p using List.reverseRecOn with
    | nil =>
      refine ⟨⟨by simp [A, planarMatchingStreamDet, Algorithm.state, Algorithm.stateFrom],
        by simp [A, planarMatchingStreamDet, Algorithm.state, Algorithm.stateFrom]⟩, by simp⟩
    | append_singleton p item ih =>
      have hp' : ∀ q ∈ p, q.2 = G.neighborFinset q.1 :=
        fun q hq ↦ hp q (List.mem_append_left _ hq)
      have hitem : item.2 = G.neighborFinset item.1 :=
        hp item (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨hval_p, hcov_p⟩ := ih hp'
      have hst : (A.state (p ++ [item])).greedy = greedyUpdate (A.state p).greedy item := by
        simp [A, Algorithm.state, Algorithm.stateFrom, List.foldl_append, planarMatchingStreamDet]
      rw [hst]
      obtain ⟨hval', hmono_v, hmono_s, hstep⟩ := greedyUpdate_inv hval_p hitem
      refine ⟨hval', fun hlt u hu ↦ ?_⟩
      have hlt_p : greedyCount (A.state p).greedy < streamSampleSize n := by
        have hle : greedyCount (A.state p).greedy ≤
            greedyCount (greedyUpdate (A.state p).greedy item) := by
          refine Finset.card_le_card fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases hF : (A.state p).greedy idx with
          | none => have := (Finset.mem_filter.mp hidx).2; rw [hF] at this; simp at this
          | some e => rw [hmono_s idx e hF]; rfl
        omega
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hu
      rcases hu with hup | rfl
      · rcases hcov_p hlt_p u hup with hum | hvn
        · exact Or.inl (hmono_v hum)
        · exact Or.inr fun v huv ↦ hmono_v (hvn v huv)
      · exact hstep hlt
  obtain ⟨hval, hcov⟩ := hfold s_stream hs.2.2
  have hbounds := greedyValid_matching_bounds hval
  refine ⟨hbounds.1, fun hlt ↦ hbounds.2 fun u v huv ↦ ?_⟩
  rcases hcov hlt u (hs.2.1 u) with hum | hvn
  · exact Or.inl hum
  · exact Or.inr (hvn v huv)

/-- **Theorem `thm:planar`** (`main.tex:943-948`): for every `n ≥ 1`, `ε > 0`, every finite
topologically planar simple graph `G` on `Fin n`, and every valid vertex-arrival stream `s` of `G`,
the one-pass randomized streaming algorithm `planarMatchingStream n ε hn` outputs an estimate
`est` satisfying `m(G) ≤ est ≤ (3.5 + ε) * m(G)` with error probability at most `1 / 8` (success
probability at least `7 / 8`), using at most `streamSpaceBits n ε` bits of space
(`O((√n / ε²) log n)` bits, or `O(√n / ε²)` words). -/
theorem streaming_planar_matching_approx {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hP : G.IsTopologicallyPlanar)
    {s_stream : List (Fin n × Finset (Fin n))} (hs : IsVertexArrivalStream G s_stream) :
    (planarMatchingStream n ε hn).SpaceLE n (streamSpaceBits n ε) ∧
      (planarMatchingStream n ε hn).errorProb
        (fun _ est ↦ (matchingSize G : ℝ) ≤ est ∧ est ≤ (3.5 + ε) * (matchingSize G : ℝ))
        s_stream ≤ 1 / 8 := by
  classical
  refine ⟨planarMatchingStream_spaceLE n ε hn, ?_⟩
  let s := streamSampleSize n
  let r := streamReps ε
  let eps' := streamInnerEps ε
  have ⟨hs_pos, hs_le, hs_sq⟩ := streamSampleSize_bounds hn
  have heps'_pos : 0 < eps' := lt_min (by positivity) (by norm_num)
  have heps'_half : eps' ≤ 1 / 2 := min_le_right _ _
  have heps'_eps : eps' ≤ ε / 16 := min_le_left _ _
  have h1m_pos : 0 < 1 - eps' := by linarith
  -- Note that Thread 2's greedy matching is deterministic (independent of `ω`)!
  have : Nonempty (SubsetsCard (Fin n) s) := nonempty_subsetsCard (by simpa using hs_le)
  obtain ⟨ω₀⟩ : Nonempty (Fin r → SubsetsCard (Fin n) s) := inferInstance
  have hgreedy_indep : ∀ ω : Fin r → SubsetsCard (Fin n) s,
      ((planarMatchingStreamDet n ε ω).state s_stream).greedy =
        ((planarMatchingStreamDet n ε ω₀).state s_stream).greedy := by
    intro ω
    have hgen : ∀ p : List (Fin n × Finset (Fin n)),
        ((planarMatchingStreamDet n ε ω).state p).greedy =
          ((planarMatchingStreamDet n ε ω₀).state p).greedy := by
      intro p
      induction p using List.reverseRecOn with
      | nil => rfl
      | append_singleton p item ih =>
        have h1 : ((planarMatchingStreamDet n ε ω).state (p ++ [item])).greedy =
            greedyUpdate ((planarMatchingStreamDet n ε ω).state p).greedy item := by
          simp [Algorithm.state, Algorithm.stateFrom, List.foldl_append, planarMatchingStreamDet]
        have h2 : ((planarMatchingStreamDet n ε ω₀).state (p ++ [item])).greedy =
            greedyUpdate ((planarMatchingStreamDet n ε ω₀).state p).greedy item := by
          simp [Algorithm.state, Algorithm.stateFrom, List.foldl_append, planarMatchingStreamDet]
        rw [h1, h2, ih]
    exact hgen s_stream
  let k := greedyCount ((planarMatchingStreamDet n ε ω₀).state s_stream).greedy
  have ⟨hk_le, hk_max⟩ := stream_thread2_correct ε ω₀ G hs
  by_cases hsmall : k < s
  · -- Small matching branch (`k < s`): Thread 2 outputs `2 * k` deterministically with error `0`.
    have happrox : (matchingSize G : ℝ) ≤ 2 * (k : ℝ) ∧
        2 * (k : ℝ) ≤ (3.5 + ε) * (matchingSize G : ℝ) := by
      have h1 : (matchingSize G : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk_max hsmall
      have h2 : (k : ℝ) ≤ (matchingSize G : ℝ) := by exact_mod_cast hk_le
      have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
      exact ⟨h1, by nlinarith⟩
    have herr0 : (planarMatchingStream n ε hn).errorProb
        (fun _ est ↦ (matchingSize G : ℝ) ≤ est ∧ est ≤ (3.5 + ε) * (matchingSize G : ℝ))
        s_stream = 0 := by
      unfold planarMatchingStream Randomized.errorProb
      rw [PMF.toOuterMeasure_map_apply]
      have hempty : planarMatchingStreamDet n ε ⁻¹'
          {A | ¬((matchingSize G : ℝ) ≤ A.run s_stream ∧
            A.run s_stream ≤ (3.5 + ε) * (matchingSize G : ℝ))} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not]
        have hrun : (planarMatchingStreamDet n ε ω).run s_stream = 2 * (k : ℝ) := by
          have hst_eq := hgreedy_indep ω
          change (if greedyCount ((planarMatchingStreamDet n ε ω).state s_stream).greedy < s then
            2 * (greedyCount ((planarMatchingStreamDet n ε ω).state s_stream).greedy : ℝ) else _) =
            2 * (k : ℝ)
          rw [hst_eq]
          exact ite_eq_left hsmall
        rwa [hrun]
      rw [hempty]
      simp
    rw [herr0]
    norm_num
  · -- Large matching branch (`s ≤ k`): `s ≤ m(G) ≤ ℓ(G)`, so `s ≥ n / ℓ(G)` and Thread 1 succeeds.
    have hs_le_m : s ≤ matchingSize G := by omega
    have hm_le_L : matchingSize G ≤ locallySuperiorCount G := matchingSize_le_locallySuperiorCount G
    have hL_le_planar : (locallySuperiorCount G : ℝ) ≤ 3.5 * (matchingSize G : ℝ) :=
      (locallySuperiorCount_le_planar hP).2
    have hL_pos : 0 < locallySuperiorCount G := by omega
    have hs_ge : (Fintype.card (Fin n) : ℝ) / (locallySuperiorCount G : ℝ) ≤ (s : ℝ) := by
      rw [Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.mpr hL_pos)]
      have hs_le_L : (s : ℝ) ≤ (locallySuperiorCount G : ℝ) := by
        exact_mod_cast hs_le_m.trans hm_le_L
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith
    have halg := (highLevelEstimator_prob_bound G heps'_pos hL_pos (by simpa using hs_le) hs_ge).1
    -- Compare the error event of `planarMatchingStream` to the error event of
    -- `highLevelEstimatorPMF`.
    have hsub : {ω : Fin r → SubsetsCard (Fin n) s |
        ¬((matchingSize G : ℝ) ≤ (planarMatchingStreamDet n ε ω).run s_stream ∧
          (planarMatchingStreamDet n ε ω).run s_stream ≤ (3.5 + ε) * (matchingSize G : ℝ))} ⊆
        {ω : Fin r → SubsetsCard (Fin n) s |
          eps' * (locallySuperiorCount G : ℝ) <
            |avgEstimate G s r ω - (locallySuperiorCount G : ℝ)|} := by
      intro ω hbad
      by_contra hgood
      simp only [Set.mem_ofPred_eq, not_lt] at hgood
      apply hbad
      have hrun : (planarMatchingStreamDet n ε ω).run s_stream =
          avgEstimate G s r ω / (1 - eps') := by
        have hst_eq := hgreedy_indep ω
        change (if greedyCount ((planarMatchingStreamDet n ε ω).state s_stream).greedy < s then _
          else (((n : ℝ) / (s : ℝ)) *
            ((∑ j : Fin r,
              ((Finset.univ.filter fun i : Fin s ↦
                (((planarMatchingStreamDet n ε ω).state s_stream).tracker j i).2.1 ≤
                  (((planarMatchingStreamDet n ε ω).state s_stream).tracker j i).1.1).card : ℝ)) /
              (r : ℝ))) / (1 - eps')) = avgEstimate G s r ω / (1 - eps')
        rw [hst_eq, ite_eq_right hsmall]
        congr 1
        exact stream_thread1_eq_avgEstimate ε ω G hs
      rw [hrun]
      have habs := abs_le.mp hgood
      have hlow_Y : (1 - eps') * (locallySuperiorCount G : ℝ) ≤ avgEstimate G s r ω := by linarith
      have hhigh_Y : avgEstimate G s r ω ≤ (1 + eps') * (locallySuperiorCount G : ℝ) := by linarith
      have hm_le_Lr : (matchingSize G : ℝ) ≤ (locallySuperiorCount G : ℝ) := by
        exact_mod_cast hm_le_L
      have hm_nonneg : (0 : ℝ) ≤ (matchingSize G : ℝ) := Nat.cast_nonneg _
      constructor
      · rw [le_div_iff₀ h1m_pos]
        nlinarith
      · rw [div_le_iff₀ h1m_pos]
        -- Need `(1 + eps') * 3.5 ≤ (3.5 + ε) * (1 - eps')`, i.e., `7 * eps' ≤ ε * (1 - eps')`.
        have hcoeff : (1 + eps') * 3.5 ≤ (3.5 + ε) * (1 - eps') := by nlinarith
        have h1 : (1 + eps') * (locallySuperiorCount G : ℝ) ≤
            (1 + eps') * (3.5 * (matchingSize G : ℝ)) := by nlinarith
        have h2 : (1 + eps') * (3.5 * (matchingSize G : ℝ)) ≤
            (3.5 + ε) * (matchingSize G : ℝ) * (1 - eps') := by
          have : (1 + eps') * 3.5 * (matchingSize G : ℝ) ≤
              (3.5 + ε) * (1 - eps') * (matchingSize G : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hm_nonneg
          linarith
        linarith
    unfold planarMatchingStream Randomized.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    rw [highLevelEstimatorPMF_toOuterMeasure] at halg
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((uniformOfFintype (Fin r → SubsetsCard (Fin n) s)).toOuterMeasure.mono hsub)
    exact hmono.trans halg

end StreamingProofs

end Papers.arxiv_2011_11706
