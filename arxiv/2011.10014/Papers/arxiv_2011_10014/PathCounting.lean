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
public import Papers.arxiv_2011_10014.PathCountingCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(d^2)`-Round CONGEST Path-Counting Protocol (Lemma 3.2)

Formalizes Lemma 3.2 (`lemma:pathcounting`, following Lotker–Patt-Shamir–Pettie 2015 and
Bar-Yehuda–Censor-Hillel–Ghaffari–Schwartzman 2017): a deterministic `(2 * d^2 + d)`-round
`CONGEST` protocol with bandwidth `⌈log₂ (Δ + 2)⌉` bits computing both the alternating BFS layer
`L_i` and the exact count `p_v = augPathCount H side M d v` of shortest augmenting paths of length
`d` through every vertex `v`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Deterministic `O(d^2)`-Round CONGEST Path-Counting Protocol -/

/-- Local node input for `pathCountProtocol`: subgraph view `H`, bipartition side, and local
matching port. -/
@[ext] structure PathCountInput where
  /-- Local subgraph incidence view of `H`. -/
  sub : LocalSubgraphInput
  /-- Bipartition side (`false = U_H`, `true = V_H`). -/
  side : Bool
  /-- Local matching partner port in `M_H` (`none` if unmatched). -/
  matchedPort : Option ℕ

/-- Local state of `pathCountProtocol`. -/
structure PathCountState where
  /-- Original local input. -/
  inp : PathCountInput
  /-- Discovered alternating BFS layer (`some i` for `0 ≤ i ≤ d`, `none` if unreached). -/
  layer : Option ℕ
  /-- Top-down path count `x_v`. -/
  xVal : ℕ
  /-- Bottom-up path count `y_v` (for layers `< d`; unmatched `L_d` nodes use `1`). -/
  yVal : ℕ

/-- Helper: effective `y`-value (`1` for unmatched nodes in `L_d`, `yVal` otherwise). -/
@[expose] def pathCountYEff (d : ℕ) (s : PathCountState) : ℕ :=
  if (s.layer == some d) && s.inp.matchedPort.isNone then 1 else s.yVal

/-- Helper: alternating edge-filter predicate for port `p` at step parity `parity`. -/
@[expose] def pathCountEdgeOk (inp : PathCountInput) (parity : ℕ) (p : ℕ) : Bool :=
  inp.sub.inV' && inp.sub.edgeInE' p &&
    (if parity % 2 = 0 then inp.matchedPort != some p else inp.matchedPort == some p)

/-- Deterministic `(2 * d^2 + d)`-round `CONGEST` protocol computing `(layer u, p_u)` for every
vertex `u` using `B`-bit messages whenever `Δ + 2 ≤ 2 ^ B`. -/
@[expose] def pathCountProtocol (Δ d B : ℕ) (hfit : Δ + 2 ≤ 2 ^ B) :
    CongestProtocol B PathCountInput PathCountState (Option ℕ × ℕ) where
  init _ inp :=
    let isL0 : Bool := inp.sub.inV' && !inp.side && inp.matchedPort.isNone
    { inp := inp
      layer := if isL0 then some 0 else none
      xVal := if isL0 then 1 else 0
      yVal := 0 }
  send r _ s p :=
    let base := Δ + 2
    let h1 : 1 < 2 ^ B := lt_of_lt_of_le (by omega : 1 < Δ + 2) hfit
    if r < d then
      if (s.layer == some r) && pathCountEdgeOk s.inp r p.val then ⟨1, h1⟩
      else ⟨0, Nat.two_pow_pos B⟩
    else if r < d + d * d then
      let off := r - d
      let i := off / d
      let c := off % d
      if (s.layer == some i) && pathCountEdgeOk s.inp i p.val then
        ⟨(s.xVal / base ^ c) % base, lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < base)) hfit⟩
      else ⟨0, Nat.two_pow_pos B⟩
    else if r < d + d * d + d * d then
      let off := r - (d + d * d)
      let sIdx := off / d
      let c := off % d
      if (s.layer == some (d - sIdx)) && pathCountEdgeOk s.inp (d - 1 - sIdx) p.val then
        ⟨(pathCountYEff d s / base ^ c) % base,
          lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < base)) hfit⟩
      else ⟨0, Nat.two_pow_pos B⟩
    else ⟨0, Nat.two_pow_pos B⟩
  recv r deg s incoming :=
    let base := Δ + 2
    if r < d then
      if s.inp.sub.inV' && s.layer.isNone &&
          (List.finRange deg).any (fun p ↦ s.inp.sub.edgeInE' p.val && ((incoming p).val == 1))
      then { s with layer := some (r + 1) }
      else s
    else if r < d + d * d then
      let off := r - d
      let i := off / d
      let c := off % d
      if s.layer == some (i + 1) then
        let digSum := (List.finRange deg).foldl
          (fun acc p ↦ acc + if s.inp.sub.edgeInE' p.val then (incoming p).val else 0) 0
        { s with xVal := s.xVal + digSum * base ^ c }
      else s
    else if r < d + d * d + d * d then
      let off := r - (d + d * d)
      let sIdx := off / d
      let c := off % d
      if s.layer == some (d - 1 - sIdx) then
        let digSum := (List.finRange deg).foldl
          (fun acc p ↦ acc + if s.inp.sub.edgeInE' p.val then (incoming p).val else 0) 0
        { s with yVal := s.yVal + digSum * base ^ c }
      else s
    else s
  output s := (s.layer, s.xVal * pathCountYEff d s)

/-! ### Phase-Scoped Helper Lemmas (Keeping `whnf` Light) -/

private theorem foldl_add_finRange (deg : ℕ) (f : Fin deg → ℕ) (init : ℕ) :
    (List.finRange deg).foldl (fun acc p ↦ acc + f p) init = init + ∑ p : Fin deg, f p := by
  have hgen : ∀ (l : List (Fin deg)) (a : ℕ),
      l.foldl (fun acc p ↦ acc + f p) a = a + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen]
  rfl

private theorem sum_ports_H_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (H : G.Subgraph) (u : V) (f : V → ℕ) :
    (by classical exact ∑ p : Fin (G.degree u),
      (if decide (H.Adj u ((N.port u).symm p).1) = true then f ((N.port u).symm p).1 else 0)) =
    (by classical exact ∑ w : V, if H.Adj u w then f w else 0) := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ ((N.port u).symm p).1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hp).2⟩
  · intro p₁ _ p₂ _ heq
    exact (N.port u).symm.injective (Subtype.ext heq)
  · intro w hw
    have hadj : H.Adj u w := (Finset.mem_filter.1 hw).2
    let p : Fin (G.degree u) := N.port u ⟨w, H.adj_sub hadj⟩
    refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [p, hadj]⟩, by simp [p]⟩
  · intro _ _; rfl

private theorem pathCount_send_phase1 {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr : r < d) (s : PathCountState) (p : Fin deg) :
    ((pathCountProtocol Δ d B hfit).send r deg s p).val =
      if (s.layer == some r) && pathCountEdgeOk s.inp r p.val then 1 else 0 := by
  dsimp only [pathCountProtocol]
  simp only [hr, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_send_phase2 {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr1 : ¬ r < d) (hr2 : r < d + d * d) (s : PathCountState) (p : Fin deg) :
    ((pathCountProtocol Δ d B hfit).send r deg s p).val =
      let i := (r - d) / d
      let c := (r - d) % d
      if (s.layer == some i) && pathCountEdgeOk s.inp i p.val then
        (s.xVal / (Δ + 2) ^ c) % (Δ + 2)
      else 0 := by
  dsimp only [pathCountProtocol]
  simp only [hr1, hr2, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_send_phase3 {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr1 : ¬ r < d) (hr2 : ¬ r < d + d * d) (hr3 : r < d + d * d + d * d)
    (s : PathCountState) (p : Fin deg) :
    ((pathCountProtocol Δ d B hfit).send r deg s p).val =
      let sIdx := (r - (d + d * d)) / d
      let c := (r - (d + d * d)) % d
      if (s.layer == some (d - sIdx)) && pathCountEdgeOk s.inp (d - 1 - sIdx) p.val then
        (pathCountYEff d s / (Δ + 2) ^ c) % (Δ + 2)
      else 0 := by
  dsimp only [pathCountProtocol]
  simp only [hr1, hr2, hr3, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_recv_inp {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    (r deg : ℕ) (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).inp = s.inp := by
  dsimp only [pathCountProtocol]
  split_ifs <;> rfl

private theorem pathCount_recv_layer_ge {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr : ¬ r < d) (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).layer = s.layer := by
  dsimp only [pathCountProtocol]
  simp only [hr, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_recv_xVal_lt {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr : r < d) (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).xVal = s.xVal := by
  dsimp only [pathCountProtocol]
  simp only [hr, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_recv_xVal_ge2 {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr1 : ¬ r < d) (hr2 : ¬ r < d + d * d) (s : PathCountState)
    (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).xVal = s.xVal := by
  dsimp only [pathCountProtocol]
  simp only [hr1, hr2, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_recv_yVal_lt2 {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr : r < d + d * d) (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).yVal = s.yVal := by
  dsimp only [pathCountProtocol]
  split_ifs <;> rfl

private theorem pathCount_recv_phase1_layer {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr : r < d) (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).layer =
      if s.inp.sub.inV' && s.layer.isNone &&
          (List.finRange deg).any (fun p ↦ s.inp.sub.edgeInE' p.val && ((inc p).val == 1))
      then some (r + 1) else s.layer := by
  dsimp only [pathCountProtocol]
  simp only [hr, ↓reduceIte]
  split_ifs <;> rfl

private theorem pathCount_recv_phase2_xVal {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr1 : ¬ r < d) (hr2 : r < d + d * d) (s : PathCountState)
    (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).xVal =
      if s.layer == some ((r - d) / d + 1) then
        s.xVal + (∑ p : Fin deg, if s.inp.sub.edgeInE' p.val then (inc p).val else 0) *
          (Δ + 2) ^ ((r - d) % d)
      else s.xVal := by
  dsimp only [pathCountProtocol]
  simp only [hr1, hr2, ↓reduceIte]
  split_ifs <;> simp [foldl_add_finRange]

private theorem pathCount_recv_phase3_yVal {Δ d B : ℕ} (hfit : Δ + 2 ≤ 2 ^ B)
    {r deg : ℕ} (hr1 : ¬ r < d) (hr2 : ¬ r < d + d * d) (hr3 : r < d + d * d + d * d)
    (s : PathCountState) (inc : Fin deg → Fin (2 ^ B)) :
    ((pathCountProtocol Δ d B hfit).recv r deg s inc).yVal =
      if s.layer == some (d - 1 - (r - (d + d * d)) / d) then
        s.yVal + (∑ p : Fin deg, if s.inp.sub.edgeInE' p.val then (inc p).val else 0) *
          (Δ + 2) ^ ((r - (d + d * d)) % d)
      else s.yVal := by
  dsimp only [pathCountProtocol]
  simp only [hr1, hr2, hr3, ↓reduceIte]
  split_ifs <;> simp [foldl_add_finRange]

/-! ### Full Protocol Specification & Lemma 3.2 -/

/-- Full specification of `pathCountProtocol`: after `2 * d^2 + d` rounds, every node `u` knows its
exact alternating BFS layer (`some i` if `altLayer H side M i u` for `i ≤ d`, `none` otherwise) and
the exact number `augPathCount H side M d u` of shortest augmenting paths of length `d` passing
through `u`. -/
theorem pathCountProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {Δ d B : ℕ} (hd_odd : d % 2 = 1) (hfit : Δ + 2 ≤ 2 ^ B)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    (hno : HasNoShorterAugPath H side (portMatchingSubgraph N H matchedPort hvalid) d) :
    let M := portMatchingSubgraph N H matchedPort hvalid
    let x : V → PathCountInput := fun u ↦
      { sub := mkLocalSubgraphInput N uid H u, side := side u, matchedPort := matchedPort u }
    let out := (pathCountProtocol Δ d B hfit).run N x (d + d * d + d * d)
    ∀ u : V,
      ((∀ i ≤ d, (out u).1 = some i ↔ altLayer H side M i u) ∧
       ((out u).1 = none ↔ ∀ i ≤ d, ¬ altLayer H side M i u)) ∧
      (out u).2 = augPathCount H side M d u := by
  classical
  intro M x out
  have hd_pos : 1 ≤ d := by omega
  let P := pathCountProtocol Δ d B hfit
  let base := Δ + 2
  have hinp : ∀ r u, (P.state N x r u).inp = x u := by
    intro r; induction r with
    | zero => intro u; rfl
    | succ r ih =>
      intro u; rw [PortProtocol.state_succ]
      exact (pathCount_recv_inp hfit r _ _ _).trans (ih u)
  have hok_iff : ∀ (parity : ℕ) (u : V) (p : Fin (G.degree u)),
      pathCountEdgeOk (x ((N.port u).symm p).1) parity
        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val = true ↔
      altStep H M parity ((N.port u).symm p).1 u := by
    intro parity u p
    let w := ((N.port u).symm p).1
    let q := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
    have hqw : ((N.port w).symm q).1 = u := by simp [q]
    have hM_iff : M.Adj w u ↔ matchedPort w = some q.val := by
      simpa [hqw] using portMatchingSubgraph_adj_port N hvalid w q
    change pathCountEdgeOk (x w) parity q.val = true ↔ altStep H M parity w u
    rw [altStep_iff]
    dsimp only [pathCountEdgeOk, x]
    rw [mkLocalSubgraphInput_inV', mkLocalSubgraphInput_edgeInE']
    simp only [q.isLt, ↓reduceDIte, hqw, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hp
    · constructor
      · rintro ⟨⟨-, hwu⟩, hne⟩
        refine ⟨hwu, fun hM ↦ ?_⟩
        rw [hM_iff.1 hM] at hne; simp at hne
      · rintro ⟨hwu, hnotM⟩
        refine ⟨⟨H.edge_vert hwu, hwu⟩, ?_⟩
        have hne : matchedPort w ≠ some q.val := fun h ↦ hnotM (hM_iff.2 h)
        simp [bne_iff_ne, hne]
    · constructor
      · rintro ⟨⟨-, -⟩, heq⟩
        exact hM_iff.2 (by simpa using heq)
      · intro hM
        have hwu : H.Adj w u := M.adj_sub hM
        exact ⟨⟨H.edge_vert hwu, hwu⟩, by simp [hM_iff.1 hM]⟩
  -- Phase 1 (`r ≤ d`): alternating BFS computes `layer` exactly.
  have hbfs : ∀ r ≤ d, ∀ u,
      (∀ i ≤ r, (P.state N x r u).layer = some i ↔ altLayer H side M i u) ∧
      ((P.state N x r u).layer = none ↔ ∀ i ≤ r, ¬ altLayer H side M i u) ∧
      (∀ i, (P.state N x r u).layer = some i → i ≤ r) ∧
      (P.state N x r u).xVal = (if altLayer H side M 0 u then 1 else 0) ∧
      (P.state N x r u).yVal = 0 := by
    intro r hr
    induction r with
    | zero =>
      intro u
      have hL0 : ((x u).sub.inV' && !(x u).side && (x u).matchedPort.isNone) = true ↔
          altLayer H side M 0 u := by
        rw [altLayer_zero]
        dsimp only [x, M]
        rw [mkLocalSubgraphInput_inV', mem_portMatchingSubgraph_verts]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by simp [h3]⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          cases hm : matchedPort u with
          | none => rfl
          | some p => simp [hm] at h3
      have hlay0 : (P.state N x 0 u).layer =
          if (x u).sub.inV' && !(x u).side && (x u).matchedPort.isNone then some 0 else none := rfl
      have hx0 : (P.state N x 0 u).xVal =
          if (x u).sub.inV' && !(x u).side && (x u).matchedPort.isNone then 1 else 0 := rfl
      have hy0 : (P.state N x 0 u).yVal = 0 := rfl
      refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, hy0⟩
      · obtain rfl : i = 0 := by omega
        rw [hlay0]; split_ifs with h
        · simp [hL0.1 h]
        · simp [show ¬ altLayer H side M 0 u from fun hu ↦ h (hL0.2 hu)]
      · rw [hlay0]; split_ifs with h
        · simp only [false_iff, not_forall, not_not]
          exact ⟨0, le_rfl, hL0.1 h⟩
        · simp only [true_iff]
          intro i hi; obtain rfl : i = 0 := by omega
          exact fun hu ↦ h (hL0.2 hu)
      · rw [hlay0] at hi; split_ifs at hi with h
        exact (Option.some.inj hi).symm ▸ le_rfl
      · rw [hx0]
        by_cases h1 : ((x u).sub.inV' && !(x u).side && (x u).matchedPort.isNone) = true
        · simp [h1, hL0.1 h1]
        · have h2 : ¬ altLayer H side M 0 u := fun h ↦ h1 (hL0.2 h)
          simp [h1, h2]
    | succ r ih =>
      obtain hih := ih (by omega)
      intro u
      have hr_lt : r < d := by omega
      have hlay_s : (P.state N x (r + 1) u).layer =
          if (x u).sub.inV' && (P.state N x r u).layer.isNone &&
            (List.finRange (G.degree u)).any (fun p ↦ (x u).sub.edgeInE' p.val &&
              ((P.send r (G.degree ((N.port u).symm p).1) (P.state N x r ((N.port u).symm p).1)
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1))
          then some (r + 1) else (P.state N x r u).layer := by
        rw [PortProtocol.state_succ, pathCount_recv_phase1_layer hfit hr_lt, hinp r u]
      have hx_s : (P.state N x (r + 1) u).xVal = (P.state N x r u).xVal := by
        rw [PortProtocol.state_succ, pathCount_recv_xVal_lt hfit hr_lt]
      have hy_s : (P.state N x (r + 1) u).yVal = (P.state N x r u).yVal := by
        rw [PortProtocol.state_succ, pathCount_recv_yVal_lt2 hfit (by omega)]
      have hping : (List.finRange (G.degree u)).any (fun p ↦
          (x u).sub.edgeInE' p.val &&
            ((P.send r (G.degree ((N.port u).symm p).1) (P.state N x r ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1)) = true ↔
          ∃ w, altLayer H side M r w ∧ altStep H M r w u := by
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨p, -, -, hp1⟩
          let w := ((N.port u).symm p).1
          rw [pathCount_send_phase1 hfit hr_lt, hinp r w] at hp1
          split_ifs at hp1 with hc
          rw [Bool.and_eq_true] at hc
          obtain ⟨hc1, hc2⟩ := hc
          exact ⟨w, ((hih w).1 r le_rfl).1 (by simpa using hc1), (hok_iff r u p).1 hc2⟩
        · rintro ⟨w, hw, hst⟩
          have hadj : H.Adj u w := by
            rw [altStep_iff] at hst; split_ifs at hst
            · exact hst.1.symm
            · exact (M.adj_sub hst).symm
          let p : Fin (G.degree u) := N.port u ⟨w, H.adj_sub hadj⟩
          have hpw : ((N.port u).symm p).1 = w := by simp [p]
          refine ⟨p, List.mem_finRange p, ?_, ?_⟩
          · dsimp only [x]; rw [mkLocalSubgraphInput_edgeInE']; simp [p.isLt, hpw, hadj]
          · rw [pathCount_send_phase1 hfit hr_lt, hinp r ((N.port u).symm p).1]
            have hlayw : (P.state N x r ((N.port u).symm p).1).layer = some r := by
              rw [hpw]; exact ((hih w).1 r le_rfl).2 hw
            have hokw : pathCountEdgeOk (x ((N.port u).symm p).1) r
                (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val = true :=
              (hok_iff r u p).2 (by rwa [hpw])
            simp [hlayw, hokw]
      have hcond_iff : ((x u).sub.inV' && (P.state N x r u).layer.isNone &&
          (List.finRange (G.degree u)).any (fun p ↦ (x u).sub.edgeInE' p.val &&
            ((P.send r (G.degree ((N.port u).symm p).1) (P.state N x r ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1))) = true ↔
          altLayer H side M (r + 1) u := by
        rw [altLayer_succ]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, hping, (hih u).2.1]
        have huV : (x u).sub.inV' = true ↔ u ∈ H.verts :=
        mkLocalSubgraphInput_inV'_eq_true N uid H u
        rw [huV, and_assoc]
      rw [hlay_s, hx_s, hy_s]
      by_cases htrig : ((x u).sub.inV' && (P.state N x r u).layer.isNone &&
          (List.finRange (G.degree u)).any (fun p ↦ (x u).sub.edgeInE' p.val &&
            ((P.send r (G.degree ((N.port u).symm p).1) (P.state N x r ((N.port u).symm p).1)
              (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val == 1))) = true
      · simp only [htrig, ↓reduceIte]
        have hu_r1 : altLayer H side M (r + 1) u := hcond_iff.1 htrig
        refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, (hih u).2.2.2.1, (hih u).2.2.2.2⟩
        · by_cases hir : i = r + 1
          · subst hir; simp [hu_r1]
          · have hne : some (r + 1) ≠ some i := fun h ↦ hir (Option.some.inj h).symm
            have hnot : ¬ altLayer H side M i u := fun h ↦ altLayer_disjoint hir h hu_r1
            simp [hne, hnot]
        · simp only [Option.some_ne_none, false_iff, not_forall, not_not]
          exact ⟨r + 1, le_rfl, hu_r1⟩
        · exact (Option.some.inj hi) ▸ le_rfl
      · simp only [htrig, Bool.false_eq_true, ↓reduceIte]
        have hu_not_r1 : ¬ altLayer H side M (r + 1) u := fun h ↦ htrig (hcond_iff.2 h)
        refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ le_trans ((hih u).2.2.1 i hi) (Nat.le_succ r),
          (hih u).2.2.2.1, (hih u).2.2.2.2⟩
        · by_cases hir : i ≤ r
          · exact (hih u).1 i hir
          · have heq : i = r + 1 := by omega
            subst heq
            have hne : (P.state N x r u).layer ≠ some (r + 1) := fun h ↦ by
              have := (hih u).2.2.1 (r + 1) h; omega
            simp [hne, hu_not_r1]
        · rw [(hih u).2.1]
          constructor
          · intro hall i hi
            by_cases hir : i ≤ r
            · exact hall i hir
            · obtain rfl : i = r + 1 := by omega
              exact hu_not_r1
          · intro hall i hi; exact hall i (by omega)
  have hlay_ge : ∀ t u, (P.state N x (d + t) u).layer = (P.state N x d u).layer := by
    intro t; induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u; rw [← Nat.add_assoc, PortProtocol.state_succ]
      exact (pathCount_recv_layer_ge hfit (by omega) _ _).trans (ih u)
  have hy_phase2 : ∀ t ≤ d * d, ∀ u, (P.state N x (d + t) u).yVal = 0 := by
    intro t ht; induction t with
    | zero => intro u; exact (hbfs d le_rfl u).2.2.2.2
    | succ t ih =>
      intro u; rw [← Nat.add_assoc, PortProtocol.state_succ]
      exact (pathCount_recv_yVal_lt2 hfit (by omega) _ _).trans (ih (by omega) u)
  -- Phase 2 (`i = 0 .. d`): top-down `xVal`.
  have hphase2 : ∀ i ≤ d, ∀ u,
      (∀ k ≤ i, altLayer H side M k u →
        (P.state N x (d + i * d) u).xVal = altPrefixCount H side M k u) ∧
      ((∀ k ≤ i, ¬ altLayer H side M k u) → (P.state N x (d + i * d) u).xVal = 0) := by
    intro i hi
    induction i with
    | zero =>
      intro u
      rw [Nat.zero_mul, Nat.add_zero, (hbfs d le_rfl u).2.2.2.1]
      refine ⟨fun k hk hu ↦ ?_, fun hnot ↦ ?_⟩
      · obtain rfl : k = 0 := by omega
        simp [altPrefixCount_zero, hu]
      · simp [hnot 0 le_rfl]
    | succ i ih =>
      obtain hih := ih (by omega)
      have hstage : ∀ c ≤ d, ∀ u,
          (altLayer H side M (i + 1) u →
            (P.state N x (d + i * d + c) u).xVal =
              ∑ j ∈ Finset.range c,
                (∑ w : V, if altLayer H side M i w ∧ altStep H M i w u then
                  (altPrefixCount H side M i w / base ^ j) % base else 0) * base ^ j) ∧
          (¬ altLayer H side M (i + 1) u →
            (P.state N x (d + i * d + c) u).xVal = (P.state N x (d + i * d) u).xVal) := by
        intro c hc
        induction c with
        | zero =>
          intro u
          refine ⟨fun hu ↦ ?_, fun _ ↦ rfl⟩
          rw [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
          exact (hih u).2 fun k hk hku ↦ altLayer_disjoint (by omega) hku hu
        | succ c ihc =>
          intro u
          have hr1 : ¬ d + i * d + c < d := by omega
          have hr2 : d + i * d + c < d + d * d := by
            have : (i + 1) * d ≤ d * d := Nat.mul_le_mul_right d hi
            rw [Nat.add_mul, one_mul] at this; omega
          have hoff : d + i * d + c - d = i * d + c := by omega
          have hdiv : (i * d + c) / d = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
              Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (i * d + c) % d = c := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hlay_u : (P.state N x (d + i * d + c) u).layer = (P.state N x d u).layer := by
            rw [show d + i * d + c = d + (i * d + c) by omega, hlay_ge]
          rw [← Nat.add_assoc, PortProtocol.state_succ,
            pathCount_recv_phase2_xVal hfit hr1 hr2, hoff, hdiv, hmod, hlay_u, hinp]
          constructor
          · intro hu
            have hl : (P.state N x d u).layer = some (i + 1) :=
              ((hbfs d le_rfl u).1 (i + 1) hi).2 hu
            simp only [hl, beq_self_eq_true, ↓reduceIte, Finset.sum_range_succ,
              (ihc (by omega) u).1 hu]
            congr 1; congr 1
            have hmsg : ∀ p : Fin (G.degree u),
                (if (x u).sub.edgeInE' p.val = true then
                  (P.send (d + i * d + c) (G.degree ((N.port u).symm p).1)
                    (P.state N x (d + i * d + c) ((N.port u).symm p).1)
                    (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val
                else 0) =
                if decide (H.Adj u ((N.port u).symm p).1) = true then
                  (if altLayer H side M i ((N.port u).symm p).1 ∧
                      altStep H M i ((N.port u).symm p).1 u then
                    (altPrefixCount H side M i ((N.port u).symm p).1 / base ^ c) % base
                  else 0)
                else 0 := by
              intro p
              have hpE : (x u).sub.edgeInE' p.val = decide (H.Adj u ((N.port u).symm p).1) := by
                dsimp only [x]; rw [mkLocalSubgraphInput_edgeInE']; simp [p.isLt]
              rw [hpE]
              by_cases hH : decide (H.Adj u ((N.port u).symm p).1) = true
              · simp only [hH, ↓reduceIte]
                rw [pathCount_send_phase2 hfit hr1 hr2, hoff, hdiv, hmod, hinp]
                have hlay_w : (P.state N x (d + i * d + c) ((N.port u).symm p).1).layer =
                    (P.state N x d ((N.port u).symm p).1).layer := by
                  rw [show d + i * d + c = d + (i * d + c) by omega, hlay_ge]
                rw [hlay_w]
                have hcond : (((P.state N x d ((N.port u).symm p).1).layer == some i) &&
                    pathCountEdgeOk (x ((N.port u).symm p).1) i
                      (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val) = true ↔
                    altLayer H side M i ((N.port u).symm p).1 ∧
                    altStep H M i ((N.port u).symm p).1 u := by
                  rw [Bool.and_eq_true, beq_iff_eq,
                    (hbfs d le_rfl ((N.port u).symm p).1).1 i (by omega), hok_iff i u p]
                dsimp only
                by_cases hw : altLayer H side M i ((N.port u).symm p).1 ∧
                    altStep H M i ((N.port u).symm p).1 u
                · simp only [hw, hcond.2 hw, and_self, ↓reduceIte]
                  have hwL : altLayer H side M i ((N.port u).symm p).1 := hw.1
                  have hnot_i1 : ¬ altLayer H side M (i + 1) ((N.port u).symm p).1 :=
                    fun h ↦ altLayer_disjoint (by omega) hwL h
                  rw [(ihc (by omega) ((N.port u).symm p).1).2 hnot_i1,
                    (hih ((N.port u).symm p).1).1 i le_rfl hwL]
                · have hcf : (((P.state N x d ((N.port u).symm p).1).layer == some i) &&
                      pathCountEdgeOk (x ((N.port u).symm p).1) i
                        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val) =
                      false :=
                    Bool.eq_false_iff.2 fun h ↦ hw (hcond.1 h)
                  simp only [hw, hcf, Bool.false_eq_true, ↓reduceIte]
              · simp only [hH, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.sum_congr rfl fun p _ ↦ hmsg p,
              sum_ports_H_adj N H u (fun w ↦
                if altLayer H side M i w ∧ altStep H M i w u then
                  (altPrefixCount H side M i w / base ^ c) % base else 0)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · exfalso; apply h1
              have hs := h3.2; rw [altStep_iff] at hs
              split_ifs at hs
              · exact hs.1.symm
              · exact (M.adj_sub hs).symm
            · rfl
          · intro hnot
            have hne : (P.state N x d u).layer ≠ some (i + 1) := fun h ↦
              hnot (((hbfs d le_rfl u).1 (i + 1) hi).1 h)
            simp only [beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, ↓reduceIte]
            exact (ihc (by omega) u).2 hnot
      intro u
      have hstep_eq : d + (i + 1) * d = d + i * d + d := by ring
      rw [hstep_eq]
      refine ⟨fun k hk hu ↦ ?_, fun hnot ↦ ?_⟩
      · by_cases hki : k ≤ i
        · have hnot_i1 : ¬ altLayer H side M (i + 1) u :=
            fun h ↦ altLayer_disjoint (by omega) hu h
          rw [(hstage d le_rfl u).2 hnot_i1]
          exact (hih u).1 k hki hu
        · obtain rfl : k = i + 1 := by omega
          rw [(hstage d le_rfl u).1 hu]
          have hswap : ∑ j ∈ Finset.range d,
              (∑ w : V, if altLayer H side M i w ∧ altStep H M i w u then
                (altPrefixCount H side M i w / base ^ j) % base else 0) * base ^ j =
              ∑ w : V, if altLayer H side M i w ∧ altStep H M i w u then
                ∑ j ∈ Finset.range d, ((altPrefixCount H side M i w / base ^ j) % base) * base ^ j
              else 0 := by
            simp_rw [Finset.sum_mul, ite_mul, zero_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hw : altLayer H side M i w ∧ altStep H M i w u <;> simp [hw]
          rw [hswap]
          rw [altPrefixCount_succ]
          simp only [hu, ↓reduceIte]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hw
          · have hlt : altPrefixCount H side M i w < base ^ d := by
              have h1 : altPrefixCount H side M i w ≤ Δ ^ i := altPrefixCount_le_pow hΔ i w
              have h2 : Δ ^ i ≤ (Δ + 1) ^ i := Nat.pow_le_pow_left (by omega) i
              have h3 : (Δ + 1) ^ i ≤ (Δ + 1) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
              have h4 : (Δ + 1) ^ d < base ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
              omega
            exact sum_base_digits_eq (by omega) hlt
          · rfl
      · rw [(hstage d le_rfl u).2 (hnot (i + 1) le_rfl)]
        exact (hih u).2 fun k hk ↦ hnot k (by omega)
  have hx_ge : ∀ t u, (P.state N x (d + d * d + t) u).xVal = (P.state N x (d + d * d) u).xVal := by
    intro t; induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u; rw [← Nat.add_assoc, PortProtocol.state_succ]
      exact (pathCount_recv_xVal_ge2 hfit (by omega) (by omega) _ _).trans (ih u)
  -- Phase 3 (`sIdx = 0 .. d`): bottom-up `pathCountYEff d`.
  have hphase3 : ∀ sIdx ≤ d, ∀ u,
      (∀ r ≤ sIdx, altLayer H side M (d - r) u →
        pathCountYEff d (P.state N x (d + d * d + sIdx * d) u) =
          altSuffixCount H side M d r u) ∧
      ((∀ r ≤ sIdx, ¬ altLayer H side M (d - r) u) →
        (P.state N x (d + d * d + sIdx * d) u).yVal = 0) := by
    intro sIdx hsIdx
    induction sIdx with
    | zero =>
      intro u
      rw [Nat.zero_mul, Nat.add_zero]
      have hy0 := hy_phase2 (d * d) le_rfl u
      have hlu : (P.state N x (d + d * d) u).layer = (P.state N x d u).layer := hlay_ge (d * d) u
      refine ⟨fun r hr hu ↦ ?_, fun _ ↦ hy0⟩
      obtain rfl : r = 0 := by omega
      rw [Nat.sub_zero] at hu
      have hld : (P.state N x d u).layer = some d := ((hbfs d le_rfl u).1 d le_rfl).2 hu
      dsimp only [pathCountYEff]
      rw [altSuffixCount_zero, hlu, hld, hinp, hy0]
      have hunm : (x u).matchedPort.isNone = true ↔ u ∉ M.verts := by
        dsimp only [x, M]
        rw [mem_portMatchingSubgraph_verts]
        cases hm : matchedPort u <;> simp
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; exact h2 ⟨hu, hunm.1 (by simpa using h1)⟩
      · exfalso; exact h1 (by simp [hunm.2 h3.2])
      · rfl
    | succ sIdx ih =>
      obtain hih := ih (by omega)
      let dst := d - 1 - sIdx
      have hdst_eq : d - (sIdx + 1) = dst := by omega
      have hstage : ∀ c ≤ d, ∀ u,
          (altLayer H side M dst u →
            (P.state N x (d + d * d + sIdx * d + c) u).yVal =
              ∑ j ∈ Finset.range c,
                (∑ w : V, if altLayer H side M (dst + 1) w ∧ altStep H M dst u w then
                  (altSuffixCount H side M d sIdx w / base ^ j) % base else 0) * base ^ j) ∧
          (¬ altLayer H side M dst u →
            (P.state N x (d + d * d + sIdx * d + c) u).yVal =
              (P.state N x (d + d * d + sIdx * d) u).yVal) := by
        intro c hc
        induction c with
        | zero =>
          intro u
          refine ⟨fun hu ↦ ?_, fun _ ↦ rfl⟩
          rw [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
          exact (hih u).2 fun r hr hru ↦ altLayer_disjoint (by omega) hru hu
        | succ c ihc =>
          intro u
          have hr1 : ¬ d + d * d + sIdx * d + c < d := by omega
          have hr2 : ¬ d + d * d + sIdx * d + c < d + d * d := by omega
          have hr3 : d + d * d + sIdx * d + c < d + d * d + d * d := by
            have : (sIdx + 1) * d ≤ d * d := Nat.mul_le_mul_right d hsIdx
            rw [Nat.add_mul, one_mul] at this; omega
          have hoff : d + d * d + sIdx * d + c - (d + d * d) = sIdx * d + c := by omega
          have hdiv : (sIdx * d + c) / d = sIdx := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
              Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (sIdx * d + c) % d = c := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hlay_u : (P.state N x (d + d * d + sIdx * d + c) u).layer =
              (P.state N x d u).layer := by
            rw [show d + d * d + sIdx * d + c = d + (d * d + sIdx * d + c) by omega, hlay_ge]
          rw [← Nat.add_assoc, PortProtocol.state_succ,
            pathCount_recv_phase3_yVal hfit hr1 hr2 hr3, hoff, hdiv, hmod, hlay_u, hinp]
          constructor
          · intro hu
            have hl : (P.state N x d u).layer = some dst :=
              ((hbfs d le_rfl u).1 dst (by omega)).2 hu
            simp only [hl, dst, beq_self_eq_true, ↓reduceIte, Finset.sum_range_succ,
              (ihc (by omega) u).1 hu]
            congr 1; congr 1
            have hmsg : ∀ p : Fin (G.degree u),
                (if (x u).sub.edgeInE' p.val = true then
                  (P.send (d + d * d + sIdx * d + c) (G.degree ((N.port u).symm p).1)
                    (P.state N x (d + d * d + sIdx * d + c) ((N.port u).symm p).1)
                    (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩)).val
                else 0) =
                if decide (H.Adj u ((N.port u).symm p).1) = true then
                  (if altLayer H side M (dst + 1) ((N.port u).symm p).1 ∧
                      altStep H M dst u ((N.port u).symm p).1 then
                    (altSuffixCount H side M d sIdx ((N.port u).symm p).1 / base ^ c) % base
                  else 0)
                else 0 := by
              intro p
              have hpE : (x u).sub.edgeInE' p.val = decide (H.Adj u ((N.port u).symm p).1) := by
                dsimp only [x]; rw [mkLocalSubgraphInput_edgeInE']; simp [p.isLt]
              rw [hpE]
              by_cases hH : decide (H.Adj u ((N.port u).symm p).1) = true
              · simp only [hH, ↓reduceIte]
                rw [pathCount_send_phase3 hfit hr1 hr2 hr3, hoff, hdiv, hmod, hinp]
                have hlay_w : (P.state N x (d + d * d + sIdx * d + c) ((N.port u).symm p).1).layer =
                    (P.state N x d ((N.port u).symm p).1).layer := by
                  rw [show d + d * d + sIdx * d + c = d + (d * d + sIdx * d + c) by omega, hlay_ge]
                have hsrc_eq : d - sIdx = dst + 1 := by omega
                have hsymm_step : altStep H M dst ((N.port u).symm p).1 u ↔
                    altStep H M dst u ((N.port u).symm p).1 := by
                  rw [altStep_iff, altStep_iff]; split_ifs
                  · exact ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, fun h ↦ b h.symm⟩,
                      fun ⟨a, b⟩ ↦ ⟨a.symm, fun h ↦ b h.symm⟩⟩
                  · exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
                have hcond : (((P.state N x (d + d * d + sIdx * d + c)
                      ((N.port u).symm p).1).layer == some (d - sIdx)) &&
                    pathCountEdgeOk (x ((N.port u).symm p).1) (d - 1 - sIdx)
                      (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val) = true ↔
                    altLayer H side M (dst + 1) ((N.port u).symm p).1 ∧
                    altStep H M dst u ((N.port u).symm p).1 := by
                  rw [hlay_w, Bool.and_eq_true, beq_iff_eq, hsrc_eq,
                    (hbfs d le_rfl ((N.port u).symm p).1).1 (dst + 1) (by omega),
                    hok_iff dst u p, hsymm_step]
                dsimp only
                by_cases hw : altLayer H side M (dst + 1) ((N.port u).symm p).1 ∧
                    altStep H M dst u ((N.port u).symm p).1
                · simp only [hw, hcond.2 hw, and_self, ↓reduceIte]
                  have hwL : altLayer H side M (d - sIdx) ((N.port u).symm p).1 := hsrc_eq ▸ hw.1
                  have hnot_dst : ¬ altLayer H side M dst ((N.port u).symm p).1 :=
                    fun h ↦ altLayer_disjoint (by omega) hwL h
                  have hy_w := (ihc (by omega) ((N.port u).symm p).1).2 hnot_dst
                  have hlay_w' : (P.state N x (d + d * d + sIdx * d) ((N.port u).symm p).1).layer =
                      (P.state N x d ((N.port u).symm p).1).layer := by
                    rw [show d + d * d + sIdx * d = d + (d * d + sIdx * d) by omega, hlay_ge]
                  have heff : pathCountYEff d
                        (P.state N x (d + d * d + sIdx * d + c) ((N.port u).symm p).1) =
                      pathCountYEff d
                        (P.state N x (d + d * d + sIdx * d) ((N.port u).symm p).1) := by
                    dsimp only [pathCountYEff]
                    rw [hlay_w, hlay_w', hinp, hinp, hy_w]
                  rw [heff, (hih ((N.port u).symm p).1).1 sIdx le_rfl hwL]
                · have hcf : (((P.state N x (d + d * d + sIdx * d + c)
                        ((N.port u).symm p).1).layer == some (d - sIdx)) &&
                      pathCountEdgeOk (x ((N.port u).symm p).1) (d - 1 - sIdx)
                        (N.port ((N.port u).symm p).1 ⟨u, ((N.port u).symm p).2.symm⟩).val) =
                      false :=
                    Bool.eq_false_iff.2 fun h ↦ hw (hcond.1 h)
                  simp only [hw, hcf, Bool.false_eq_true, ↓reduceIte]
              · simp only [hH, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.sum_congr rfl fun p _ ↦ hmsg p,
              sum_ports_H_adj N H u (fun w ↦
                if altLayer H side M (dst + 1) w ∧ altStep H M dst u w then
                  (altSuffixCount H side M d sIdx w / base ^ c) % base else 0)]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · exfalso; apply h1
              have hs := h3.2; rw [altStep_iff] at hs
              split_ifs at hs
              · exact hs.1
              · exact M.adj_sub hs
            · rfl
          · intro hnot
            have hne : (P.state N x d u).layer ≠ some dst := fun h ↦
              hnot (((hbfs d le_rfl u).1 dst (by omega)).1 h)
            have hbeq : ((P.state N x d u).layer == some (d - 1 - sIdx)) = false :=
              beq_eq_false_iff_ne.2 hne
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact (ihc (by omega) u).2 hnot
      intro u
      have hstep_eq : d + d * d + (sIdx + 1) * d = d + d * d + sIdx * d + d := by ring
      rw [hstep_eq]
      have hlay_u : (P.state N x (d + d * d + sIdx * d + d) u).layer = (P.state N x d u).layer := by
        rw [show d + d * d + sIdx * d + d = d + (d * d + sIdx * d + d) by omega, hlay_ge]
      refine ⟨fun r hr hu ↦ ?_, fun hnot ↦ ?_⟩
      · by_cases hrs : r ≤ sIdx
        · have hnot_dst : ¬ altLayer H side M dst u :=
            fun h ↦ altLayer_disjoint (by omega) hu h
          have hlay_u' : (P.state N x (d + d * d + sIdx * d) u).layer =
              (P.state N x d u).layer := by
            rw [show d + d * d + sIdx * d = d + (d * d + sIdx * d) by omega, hlay_ge]
          have heff : pathCountYEff d (P.state N x (d + d * d + sIdx * d + d) u) =
              pathCountYEff d (P.state N x (d + d * d + sIdx * d) u) := by
            dsimp only [pathCountYEff]
            rw [hlay_u, hlay_u', hinp, hinp, (hstage d le_rfl u).2 hnot_dst]
          rw [heff]
          exact (hih u).1 r hrs hu
        · obtain rfl : r = sIdx + 1 := by omega
          rw [hdst_eq] at hu
          have hne_d : (P.state N x d u).layer ≠ some d := fun h ↦
            altLayer_disjoint (by omega) hu (((hbfs d le_rfl u).1 d le_rfl).1 h)
          dsimp only [pathCountYEff]
          rw [hlay_u, show ((P.state N x d u).layer == some d) = false from
            beq_eq_false_iff_ne.2 hne_d]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [(hstage d le_rfl u).1 hu]
          have hswap : ∑ j ∈ Finset.range d,
              (∑ w : V, if altLayer H side M (dst + 1) w ∧ altStep H M dst u w then
                (altSuffixCount H side M d sIdx w / base ^ j) % base else 0) * base ^ j =
              ∑ w : V, if altLayer H side M (dst + 1) w ∧ altStep H M dst u w then
                ∑ j ∈ Finset.range d,
                  ((altSuffixCount H side M d sIdx w / base ^ j) % base) * base ^ j
              else 0 := by
            simp_rw [Finset.sum_mul, ite_mul, zero_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hw : altLayer H side M (dst + 1) w ∧ altStep H M dst u w <;> simp [hw]
          rw [hswap]
          rw [altSuffixCount_succ]
          simp only [hdst_eq, hu, ↓reduceIte]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hw
          · have hlt : altSuffixCount H side M d sIdx w < base ^ d := by
              have h1 : altSuffixCount H side M d sIdx w ≤ Δ ^ sIdx :=
                altSuffixCount_le_pow hΔ sIdx w
              have h2 : Δ ^ sIdx ≤ (Δ + 1) ^ sIdx := Nat.pow_le_pow_left (by omega) sIdx
              have h3 : (Δ + 1) ^ sIdx ≤ (Δ + 1) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
              have h4 : (Δ + 1) ^ d < base ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
              omega
            exact sum_base_digits_eq (by omega) hlt
          · rfl
      · rw [(hstage d le_rfl u).2 (hdst_eq ▸ hnot (sIdx + 1) le_rfl)]
        exact (hih u).2 fun r hr ↦ hnot r (by omega)
  -- Assemble final output at round `d + d * d + d * d`.
  intro u
  have hlay_fin : (P.state N x (d + d * d + d * d) u).layer = (P.state N x d u).layer := by
    rw [show d + d * d + d * d = d + (d * d + d * d) by omega, hlay_ge]
  have hx_fin : (P.state N x (d + d * d + d * d) u).xVal = (P.state N x (d + d * d) u).xVal :=
    hx_ge (d * d) u
  have hmul := augPathCount_eq_mul hbip hd_odd hno
  constructor
  · change (∀ i ≤ d, (P.state N x (d + d * d + d * d) u).layer = some i ↔ altLayer H side M i u) ∧
      ((P.state N x (d + d * d + d * d) u).layer = none ↔ ∀ i ≤ d, ¬ altLayer H side M i u)
    rw [hlay_fin]
    exact ⟨(hbfs d le_rfl u).1, (hbfs d le_rfl u).2.1⟩
  · change (P.state N x (d + d * d + d * d) u).xVal *
        pathCountYEff d (P.state N x (d + d * d + d * d) u) = augPathCount H side M d u
    rw [hx_fin]
    by_cases hex : ∃ i ≤ d, altLayer H side M i u
    · obtain ⟨i, hi, hui⟩ := hex
      rw [hmul.1 i hi u hui]
      have hx_eq := (hphase2 d le_rfl u).1 i hi hui
      have hy_eq := (hphase3 d le_rfl u).1 (d - i) (by omega) (by rwa [Nat.sub_sub_self hi])
      rw [hx_eq, hy_eq]
    · push Not at hex
      rw [hmul.2 u hex, (hphase2 d le_rfl u).2 hex, zero_mul]

/-- **Lemma 3.2 (`lemma:pathcounting`)** (Faour–Kuhn 2020; Lotker–Patt-Shamir–Pettie 2015;
Bar-Yehuda–Censor-Hillel–Ghaffari–Schwartzman 2017):
In a bipartite graph `H = (U_H ∪ V_H, E_H)` of maximum degree at most `Δ` with matching `M_H` and
no augmenting path shorter than odd `d ≥ 1`, there is a deterministic `O(d^2)`-round (`2 * d^2 + d`
rounds) `CONGEST` protocol with bandwidth `⌈log₂ (Δ + 2)⌉` bits computing the exact number of
shortest augmenting paths of length `d` passing through every vertex `v ∈ U_H ∪ V_H`. -/
theorem lemma_pathcounting {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {Δ d : ℕ} (hd_odd : d % 2 = 1)
    (uid : V → ℕ) (H : G.Subgraph) (side : V → Bool)
    (hbip : ∀ u v, H.Adj u v → side u ≠ side v)
    (hΔ : ∀ w : V, (by classical exact (Finset.univ.filter fun u ↦ H.Adj w u).card) ≤ Δ)
    (matchedPort : V → Option ℕ) (hvalid : IsValidPortMatching N H matchedPort)
    (hno : HasNoShorterAugPath H side (portMatchingSubgraph N H matchedPort hvalid) d) :
    let B := Nat.clog 2 (Δ + 2)
    let hfit : Δ + 2 ≤ 2 ^ B := Nat.le_pow_clog one_lt_two (Δ + 2)
    let M := portMatchingSubgraph N H matchedPort hvalid
    let x : V → PathCountInput := fun u ↦
      { sub := mkLocalSubgraphInput N uid H u, side := side u, matchedPort := matchedPort u }
    ∀ u : V,
      ((pathCountProtocol Δ d B hfit).run N x (2 * d ^ 2 + d) u).2 =
        augPathCount H side M d u := by
  intro B hfit M x u
  have hT : 2 * d ^ 2 + d = d + d * d + d * d := by ring
  rw [hT]
  exact (pathCountProtocol_spec N hd_odd hfit uid H side hbip hΔ matchedPort hvalid hno u).2

end Papers.arxiv_2011_10014
