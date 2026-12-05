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

public import Papers.arxiv_2011_10014.DiameterApprox
public import Papers.arxiv_2011_10014.Model
public import Papers.arxiv_2011_10014.Primitives
public import Papers.arxiv_2011_10014.PushRelabelCore

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_10014.MatchingHelpers

/-!
# Push-Relabel CONGEST Compilers (Deterministic and Randomized)

Implements the deterministic and randomized `O(log n)`-bit `CONGEST` compilers turning any
bipartite maximal-matching protocol into a `(1 + ε)`-approximate minimum vertex cover on a
subgraph `G'` of a diameter-`D` bipartite graph `G`.

## Main definitions

* `Papers.arxiv_2011_10014.PRPhaseData`, `prEligProtocol`, `prUpdateProtocol`,
  `coverRepairProtocol`, `prFinalizeProtocol`: `CONGEST` push-relabel phase & aggregation modules.
* `Papers.arxiv_2011_10014.pushRelabelDetProtocol`, `pushRelabelRandProtocol`: deterministic and
  randomized `CONGEST` compilers.

## Main results

* `Papers.arxiv_2011_10014.pushRelabelDet_spec`: deterministic `(1 + 2 / (k - 1))`-approx MVC.
* `Papers.arxiv_2011_10014.pushRelabelRand_spec`: randomized `(1 + 2 / (k - 1))`-approx MVC with
  probability-1 vertex-cover validity and failure probability at most `(k' + k'^3) * p_fail`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph

/-! ### `CONGEST` Sub-Protocols for Push-Relabel Phases & Cover Repair -/

/-- Per-vertex state carried across push-relabel phases. -/
structure PRPhaseData where
  /-- Read-only subgraph input (`uid`, `inV'`, `edgeInE'`). -/
  sub : LocalSubgraphInput
  /-- BFS tree & bipartition output from Stage 1. -/
  bfs : BFSTreeOutput
  /-- Current phase index `t`. -/
  phase : ℕ
  /-- Current push-relabel label. -/
  label : ℕ
  /-- Current matching port in `G`. -/
  matchedPort : Option ℕ
  /-- Saved `(label, matchedPort)` snapshot at the start of every phase `t`. -/
  snap : ℕ → ℕ × Option ℕ

/-- 1-round `CONGEST` protocol computing the eligible edge mask `eligEdge : ℕ → Bool` of
`eligibleSubgraph G' side k' cfg` when `2 * (k' + 1) ≤ 2 ^ B`. -/
@[expose] def prEligProtocol (k' B : ℕ) (_hfit : 2 * (k' + 1) ≤ 2 ^ B) :
    CongestProtocol B PRPhaseData (PRPhaseData × (ℕ → Bool))
      (PRPhaseData × (LocalSubgraphInput × Bool)) where
  init _ d := (d, fun _ ↦ false)
  send _ _ s _ :=
    let d := s.1
    let activeU : Bool := d.sub.inV' && !d.bfs.side && d.matchedPort.isNone && decide (d.label < k')
    let code : ℕ :=
      if !d.sub.inV' then 0
      else if !d.bfs.side then
        if activeU then d.label + 1 else 0
      else
        if d.label < k' then (k' + 1) + d.label else 0
    if h : code < 2 ^ B then ⟨code, h⟩ else ⟨0, Nat.two_pow_pos B⟩
  recv _ deg s incoming :=
    let d := s.1
    let activeU : Bool := d.sub.inV' && !d.bfs.side && d.matchedPort.isNone && decide (d.label < k')
    let elig : ℕ → Bool := fun p ↦
      if hp : p < deg then
        if d.sub.inV' && d.sub.edgeInE' p then
          let code := (incoming ⟨p, hp⟩).val
          if !d.bfs.side then
            activeU && decide (k' + 1 ≤ code) && decide (d.label = (code - (k' + 1)) + 1)
          else
            decide (1 ≤ code) && decide (code ≤ k') && decide (code - 1 = d.label + 1)
        else false
      else false
    (d, elig)
  output s :=
    let d := s.1
    (d, ({ uid := d.sub.uid, inV' := d.sub.inV', edgeInE' := s.2 }, d.bfs.side))

/-- 1-round `CONGEST` protocol propagating stolen-partner notifications and advancing
`PRPhaseData` by one push-relabel step. -/
@[expose] def prUpdateProtocol (k' B : ℕ) (hB : 1 ≤ B) :
    CongestProtocol B (PRPhaseData × Option ℕ) (PRPhaseData × Option ℕ × Bool × Bool)
      PRPhaseData where
  init _ dn := (dn.1, dn.2, false, false)
  send _ _ s p :=
    let d := s.1
    let newM := s.2.1
    if d.bfs.side && newM.isSome && (d.matchedPort == some p.val) then
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right two_pos hB)⟩
    else ⟨0, Nat.two_pow_pos B⟩
  recv _ deg s incoming :=
    let d := s.1
    let stolen : Bool :=
      match d.matchedPort with
      | none => false
      | some p => if hp : p < deg then (incoming ⟨p, hp⟩).val == 1 else false
    (d, s.2.1, stolen, true)
  output s :=
    let d := s.1
    if !s.2.2.2 then d
    else
      let newM := s.2.1
      let stolen := s.2.2.1
      let snap' := Function.update d.snap d.phase (d.label, d.matchedPort)
      if !d.bfs.side then
        match newM with
        | some p => { d with phase := d.phase + 1, matchedPort := some p, snap := snap' }
        | none =>
          match d.matchedPort with
          | none =>
            let lab' := if d.sub.inV' && decide (d.label < k') then d.label + 1 else d.label
            { d with phase := d.phase + 1, label := lab', snap := snap' }
          | some p =>
            { d with phase := d.phase + 1, matchedPort := if stolen then none else some p,
                     snap := snap' }
      else
        match newM with
        | some p =>
          { d with phase := d.phase + 1, label := d.label + 1, matchedPort := some p,
                   snap := snap' }
        | none => { d with phase := d.phase + 1, snap := snap' }

/-- 1-round `CONGEST` cover-repair protocol: adds any `V'`-vertex incident to an uncovered `E'`-edge
so the output is ALWAYS a valid vertex cover of `G'` (and unchanged whenever input already covers
all edges of `G'`). -/
@[expose] def coverRepairProtocol (B : ℕ) (hB : 1 ≤ B) :
    CongestProtocol B (LocalSubgraphInput × Bool) (LocalSubgraphInput × Bool) Bool where
  init _ x := x
  send _ _ s _ :=
    if s.2 then
      ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right two_pos hB)⟩
    else ⟨0, Nat.two_pow_pos B⟩
  recv _ deg s incoming :=
    if s.2 then s
    else if s.1.inV' &&
        (List.finRange deg).any (fun p ↦ s.1.edgeInE' p.val && ((incoming p).val == 0)) then
      (s.1, true)
    else s
  output s := s.2

/-- `coverRepairProtocol` always produces a valid vertex cover of `G'.spanningCoe` inside
`G'.verts`, and is the identity whenever the input already covers all edges of `G'`. -/
theorem coverRepairProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {B : ℕ} (hB : 1 ≤ B) (uid : V → ℕ) (G' : G.Subgraph)
    (inC : V → Bool) :
    let x := fun u ↦ (mkLocalSubgraphInput N uid G' u, inC u)
    let out := (coverRepairProtocol B hB).run N x 1
    let C : Finset V := Finset.univ.filter fun u ↦ out u = true
    (G'.spanningCoe.IsVertexCover (C : Set V) ∧ (∀ u ∈ C, u ∈ G'.verts ∨ inC u = true)) ∧
    (G'.spanningCoe.IsVertexCover {u : V | inC u = true} → ∀ u, out u = inC u) := by
  classical
  intro x out C
  have hout : ∀ u : V, out u =
      (inC u || ((mkLocalSubgraphInput N uid G' u).inV' &&
        (List.finRange (G.degree u)).any
          (fun p ↦ (mkLocalSubgraphInput N uid G' u).edgeInE' p.val &&
            !inC ((N.port u).symm p).1))) := by
    intro u
    unfold out
    rw [PortProtocol.run, PortProtocol.state_succ]
    change ((coverRepairProtocol B hB).recv 0 (G.degree u) (x u)
      (fun i ↦ (coverRepairProtocol B hB).send 0 (G.degree ((N.port u).symm i).1)
        (x ((N.port u).symm i).1)
        (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩))).2 = _
    dsimp only [coverRepairProtocol, x]
    have hmsg : ∀ p : Fin (G.degree u),
        ((if inC ((N.port u).symm p).1 = true then
          (⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right two_pos hB)⟩ :
            Fin (2 ^ B))
          else ⟨0, Nat.two_pow_pos B⟩).val == 0) = !inC ((N.port u).symm p).1 := by
      intro p; cases inC ((N.port u).symm p).1 <;> rfl
    cases h : inC u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      have hcongr : (List.finRange (G.degree u)).any (fun p ↦
          (mkLocalSubgraphInput N uid G' u).edgeInE' p.val &&
            ((if inC ((N.port u).symm p).1 = true then
              (⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right two_pos hB)⟩ :
                Fin (2 ^ B))
              else ⟨0, Nat.two_pow_pos B⟩).val == 0)) =
          (List.finRange (G.degree u)).any (fun p ↦
            (mkLocalSubgraphInput N uid G' u).edgeInE' p.val && !inC ((N.port u).symm p).1) := by
        congr 1; funext p; rw [hmsg p]
      rw [hcongr]
      split_ifs with ha <;> simp [ha]
    · simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    have huv' : G'.Adj u v := huv
    by_cases hv : inC v = true
    · right; rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hout v, hv]; rfl⟩
    · left; rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hout u]
      have hvf : inC v = false := by cases h : inC v <;> [rfl; exact absurd h hv]
      have hadjG : G.Adj u v := G'.adj_sub huv'
      let p : Fin (G.degree u) := N.port u ⟨v, hadjG⟩
      have hp_nb : ((N.port u).symm p).1 = v := by simp [p]
      have huV : (mkLocalSubgraphInput N uid G' u).inV' = true :=
        (mkLocalSubgraphInput_inV'_eq_true N uid G' u).2 (G'.edge_vert huv')
      have huE : (mkLocalSubgraphInput N uid G' u).edgeInE' p.val = true :=
        (mkLocalSubgraphInput_edgeInE'_eq_true N uid G' u p).2 (hp_nb.symm ▸ huv')
      have hany : (List.finRange (G.degree u)).any (fun q ↦
          (mkLocalSubgraphInput N uid G' u).edgeInE' q.val && !inC ((N.port u).symm q).1) = true :=
        List.any_eq_true.2 ⟨p, List.mem_finRange p, by simp [huE, hp_nb, hvf]⟩
      simp [huV, hany]
  · intro u hu
    have h1 := (Finset.mem_filter.1 hu).2
    rw [hout u] at h1
    cases h : inC u
    · left
      simp only [h, Bool.false_or, Bool.and_eq_true] at h1
      exact (mkLocalSubgraphInput_inV'_eq_true N uid G' u).1 h1.1
    · exact Or.inr rfl
  · intro hvc u
    rw [hout u]
    cases hu : inC u
    · simp only [Bool.false_or]
      cases h2 : ((mkLocalSubgraphInput N uid G' u).inV' &&
          (List.finRange (G.degree u)).any (fun p ↦
            (mkLocalSubgraphInput N uid G' u).edgeInE' p.val && !inC ((N.port u).symm p).1))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, List.any_eq_true] at h2
        obtain ⟨_, p, -, hpE, hpC⟩ := h2
        have huv : G'.Adj u ((N.port u).symm p).1 :=
          (mkLocalSubgraphInput_edgeInE'_eq_true N uid G' u p).1 hpE
        rcases hvc huv with hu1 | hv1
        · rw [Set.mem_ofPred_eq, hu] at hu1; exact nomatch hu1
        · rw [Set.mem_ofPred_eq] at hv1; rw [hv1] at hpC; exact nomatch hpC
    · rfl

/-! ### Phase Coupling Lemmas for `prEligProtocol` and `prUpdateProtocol` -/

/-- Specification of `prEligProtocol`: computes `eligibleSubgraph` local views in 1 round. -/
theorem prEligProtocol_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k' B : ℕ} (hfit : 2 * (k' + 1) ≤ 2 ^ B)
    {G' : G.Subgraph} {uid : V → ℕ} {side : V → Bool}
    (hbip : ∀ u v, G'.Adj u v → side u ≠ side v)
    {cfg : PRConfig V} (hinv : PRInvariant G' side k' cfg)
    {d : V → PRPhaseData}
    (hsub : ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u)
    (hside : ∀ u, (d u).bfs.side = side u)
    (hlab : ∀ u, (d u).label = cfg.label u)
    (_hmp : ∀ u, portToPartner N (fun w ↦ (d w).matchedPort) u = cfg.partner u)
    (hmp_none : ∀ u, (d u).matchedPort = none ↔ cfg.partner u = none) :
    let H := eligibleSubgraph G' side k' cfg
    ∀ u, ((prEligProtocol k' B hfit).run N d 1 u) =
      (d u, (mkLocalSubgraphInput N uid H u, side u)) := by
  classical
  intro H u
  change (d u, ({ uid := (d u).sub.uid, inV' := (d u).sub.inV', edgeInE' := _ }, (d u).bfs.side)) =
    (d u, (mkLocalSubgraphInput N uid H u, side u))
  refine Prod.ext rfl (Prod.ext ?_ (hside u))
  have h1 : (d u).sub.uid = (mkLocalSubgraphInput N uid H u).uid := by rw [hsub u]; rfl
  have h2 : (d u).sub.inV' = (mkLocalSubgraphInput N uid H u).inV' := by rw [hsub u]; rfl
  have h3 : (fun p : ℕ ↦
      if hp : p < G.degree u then
        if ((d u).sub.inV' && (d u).sub.edgeInE' p) = true then
          let code := (((prEligProtocol k' B hfit).send 0 (G.degree ((N.port u).symm ⟨p, hp⟩).1)
            (d ((N.port u).symm ⟨p, hp⟩).1, fun _ ↦ false)
            (N.port ((N.port u).symm ⟨p, hp⟩).1 ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩)).val)
          if !(d u).bfs.side = true then
            ((d u).sub.inV' && !(d u).bfs.side && (d u).matchedPort.isNone &&
              decide ((d u).label < k')) && decide (k' + 1 ≤ code) &&
              decide ((d u).label = code - (k' + 1) + 1)
          else
            decide (1 ≤ code) && decide (code ≤ k') && decide (code - 1 = (d u).label + 1)
        else false
      else false) = (mkLocalSubgraphInput N uid H u).edgeInE' := by
    funext p
    rw [mkLocalSubgraphInput_edgeInE']
    dsimp only [prEligProtocol]
    by_cases hp : p < G.degree u
    · simp only [hp, ↓reduceDIte, H]
      set w := ((N.port u).symm ⟨p, hp⟩).1
      have huV : (d u).sub.inV' = decide (u ∈ G'.verts) := by
        rw [hsub u, mkLocalSubgraphInput_inV']
      have huE : (d u).sub.edgeInE' p = decide (G'.Adj u w) := by
        rw [hsub u, mkLocalSubgraphInput_edgeInE']; simp [hp, w]
      rw [huV, huE]
      by_cases huv : G'.Adj u w
      · have hu_in : u ∈ G'.verts := G'.edge_vert huv
        have hw_in : w ∈ G'.verts := G'.edge_vert huv.symm
        have hne := hbip u w huv
        have hwV : (d w).sub.inV' = true := by
          rw [hsub w]; exact (mkLocalSubgraphInput_inV'_eq_true N uid G' w).2 hw_in
        simp only [hu_in, huv, decide_true, Bool.and_self, ↓reduceIte, hside u, hside w,
          hlab u, hlab w]
        rcases (show side u = false ∨ side u = true by cases side u <;> simp) with hsu | hsu <;>
          rcases (show side w = false ∨ side w = true by cases side w <;> simp) with hsw | hsw
        · exact absurd (hsu.trans hsw.symm) hne
        · -- `u ∈ U'`, `w ∈ V'`.
          by_cases hk0 : k' = 0
          · subst hk0
            have hnot : ¬ (eligibleSubgraph G' side 0 cfg).Adj u w := by
              rintro ⟨-, (h1 | h2)⟩
              · exact Nat.not_lt_zero _ h1.2.2.2.1
              · rw [hsu] at h2; exact nomatch h2.2.1
            simp [hnot]
          · have hlw_lt : cfg.label w < k' := by
              have := hinv.2.2.2.2.2 w hsw; omega
            have hcode_lt : (k' + 1) + cfg.label w < 2 ^ B := by omega
            simp only [hwV, hsw, hsu, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              hlw_lt, hcode_lt, ↓reduceDIte, Fin.val_mk,
              show k' + 1 ≤ k' + 1 + cfg.label w by omega, decide_true, Nat.add_sub_cancel_left]
            have hmp_u : (d u).matchedPort.isNone = decide (cfg.partner u = none) := by
              cases h : (d u).matchedPort
              · simp [(hmp_none u).1 h]
              · have hne' : cfg.partner u ≠ none := fun hn ↦ by
                  have := (hmp_none u).2 hn; rw [h] at this; exact nomatch this
                simp [hne']
            rw [hmp_u]
            by_cases hcond : cfg.partner u = none ∧ cfg.label u < k' ∧
                cfg.label u = cfg.label w + 1
            · simp [hcond.1, hcond.2.2, eligibleSubgraph_adj, huv, hsu, hsw]
            · have hnot : ¬ (eligibleSubgraph G' side k' cfg).Adj u w := by
                rintro ⟨-, (h1 | h2)⟩
                · exact hcond ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
                · rw [hsu] at h2; exact nomatch h2.2.1
              have hbf : (decide (cfg.partner u = none) && decide (cfg.label u < k') &&
                  decide (cfg.label u = cfg.label w + 1)) = false := by
                cases h1 : (decide (cfg.partner u = none) && decide (cfg.label u < k') &&
                    decide (cfg.label u = cfg.label w + 1))
                · rfl
                · exfalso
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact hcond ⟨h1.1.1, h1.1.2, h1.2⟩
              simp [hnot, hbf]
        · -- `u ∈ V'`, `w ∈ U'`.
          have hmp_w : (d w).matchedPort.isNone = decide (cfg.partner w = none) := by
            cases h : (d w).matchedPort
            · simp [(hmp_none w).1 h]
            · have hne' : cfg.partner w ≠ none := fun hn ↦ by
                have := (hmp_none w).2 hn; rw [h] at this; exact nomatch this
              simp [hne']
          simp only [hwV, hsw, hsu, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            hmp_w, Bool.true_and]
          by_cases hactW : cfg.partner w = none ∧ cfg.label w < k'
          · have hcode_lt : cfg.label w + 1 < 2 ^ B := by omega
            simp only [hactW.1, hactW.2, decide_true, Bool.and_self, ↓reduceIte, hcode_lt,
              ↓reduceDIte, Fin.val_mk, show 1 ≤ cfg.label w + 1 by omega,
              show cfg.label w + 1 ≤ k' by omega, Nat.add_sub_cancel]
            by_cases heq : cfg.label w = cfg.label u + 1
            · simp [heq, eligibleSubgraph_adj, huv, hsu, hsw, hactW.1]; omega
            · have hnot : ¬ (eligibleSubgraph G' side k' cfg).Adj u w := by
                rintro ⟨-, (h1 | h2)⟩
                · rw [hsu] at h1; exact nomatch h1.1
                · exact heq h2.2.2.2.2
              simp [heq, hnot]
          · have hbf : (decide (cfg.partner w = none) && decide (cfg.label w < k')) = false := by
              cases h : (decide (cfg.partner w = none) && decide (cfg.label w < k'))
              · rfl
              · exfalso
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                exact hactW h
            have hnot : ¬ (eligibleSubgraph G' side k' cfg).Adj u w := by
              rintro ⟨-, (h1 | h2)⟩
              · rw [hsu] at h1; exact nomatch h1.1
              · exact hactW ⟨h2.2.2.1, h2.2.2.2.1⟩
            simp [hbf, hnot, Nat.two_pow_pos B]
        · exact absurd (hsu.trans hsw.symm) hne
      · have hnot : ¬ (eligibleSubgraph G' side k' cfg).Adj u w := fun h ↦ huv h.1
        simp [huv, hnot]
    · simp [hp]
  exact LocalSubgraphInput.ext h1 h2 h3

/-- Specification of `prUpdateProtocol`: propagates stolen-partner flags and executes `prStep`. -/
theorem prUpdateProtocol_spec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k' B : ℕ} (hB : 1 ≤ B)
    {G' : G.Subgraph} {uid : V → ℕ} {side : V → Bool}
    (hbip : ∀ u v, G'.Adj u v → side u ≠ side v)
    {cfg : PRConfig V} (hinv : PRInvariant G' side k' cfg)
    {d : V → PRPhaseData}
    (hsub : ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u)
    (hside : ∀ u, (d u).bfs.side = side u)
    (hlab : ∀ u, (d u).label = cfg.label u)
    (hmp_lt : ∀ u p, (d u).matchedPort = some p → p < G.degree u)
    (hmp : ∀ u, portToPartner N (fun w ↦ (d w).matchedPort) u = cfg.partner u)
    (newM : V → Option ℕ)
    (hnew : IsMaximalPortMatching N (eligibleSubgraph G' side k' cfg) newM) :
    let mNew := portToPartner N newM
    let cfg' := prStep G' side k' cfg mNew
    let d' := (prUpdateProtocol k' B hB).run N (fun u ↦ (d u, newM u)) 1
    ValidPartner (eligibleSubgraph G' side k' cfg) mNew ∧
    (∀ u v, (eligibleSubgraph G' side k' cfg).Adj u v → (mNew u).isSome ∨ (mNew v).isSome) ∧
    (∀ u, (d' u).sub = (d u).sub ∧ (d' u).bfs = (d u).bfs ∧ (d' u).phase = (d u).phase + 1 ∧
      (d' u).snap = Function.update (d u).snap (d u).phase ((d u).label, (d u).matchedPort) ∧
      (d' u).label = cfg'.label u ∧
      (∀ p, (d' u).matchedPort = some p → p < G.degree u) ∧
      portToPartner N (fun w ↦ (d' w).matchedPort) u = cfg'.partner u) := by
  classical
  intro mNew cfg' d'
  have hm_valid : ValidPartner (eligibleSubgraph G' side k' cfg) mNew := by
    intro u v huv
    dsimp only [mNew] at huv
    rw [portToPartner_eq] at huv
    cases hm : newM u with
    | none => simp only [hm] at huv; exact nomatch huv
    | some p =>
      simp only [hm] at huv
      split_ifs at huv with hp
      obtain rfl : ((N.port u).symm ⟨p, hp⟩).1 = v := Option.some.inj huv
      obtain ⟨hp', hadj, hmv⟩ := hnew.1 u p hm
      have hpeq : (⟨p, hp⟩ : Fin (G.degree u)) = ⟨p, hp'⟩ := Fin.ext rfl
      refine ⟨hpeq ▸ hadj, ?_⟩
      dsimp only [mNew]
      rw [portToPartner_eq, hmv]
      simp
  have hm_max : ∀ u v, (eligibleSubgraph G' side k' cfg).Adj u v →
      (mNew u).isSome ∨ (mNew v).isSome := by
    intro u v huv
    rcases hnew.2 u v huv with hu | hv
    · left
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hu
      obtain ⟨hlt, -⟩ := hnew.1 u p hp
      simp [mNew, portToPartner_some N hp hlt]
    · right
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hv
      obtain ⟨hlt, -⟩ := hnew.1 v p hp
      simp [mNew, portToPartner_some N hp hlt]
  have hm_isSome_iff : ∀ u, (newM u).isSome = (mNew u).isSome := fun u ↦ by
    cases h : newM u with
    | none => simp [mNew, portToPartner_none N h]
    | some p =>
      obtain ⟨hlt, -⟩ := hnew.1 u p h
      simp [mNew, portToPartner_some N h hlt]
  have hmp_none : ∀ u, (d u).matchedPort = none ↔ cfg.partner u = none := fun u ↦ by
    rw [← hmp u]
    cases h : (d u).matchedPort with
    | none => simp [portToPartner_none N (out := fun v ↦ (d v).matchedPort) h]
    | some p => simp [portToPartner_some N (out := fun v ↦ (d v).matchedPort) h (hmp_lt u p h)]
  refine ⟨hm_valid, hm_max, fun u ↦ ?_⟩
  have hstolen : ∀ p (hp : p < G.degree u), side u = false → (d u).matchedPort = some p →
      let w := ((N.port u).symm ⟨p, hp⟩).1
      (((prUpdateProtocol k' B hB).send 0 (G.degree w) (d w, newM w, false, false)
        (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩)).val == 1) = (mNew w).isSome := by
    intro p hp hsu hpu w
    have hpu' : cfg.partner u = some w := by
      rw [← hmp u]; simp [portToPartner_some N (out := fun v ↦ (d v).matchedPort) hpu hp, w]
    have hpw' : cfg.partner w = some u := (hinv.1 u w hpu').2
    have hsw : side w = true := by
      cases h : side w <;> [exact absurd (hsu.trans h.symm) (hbip u w (hinv.1 u w hpu').1); rfl]
    have hdw_mp : (d w).matchedPort =
        some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val := by
      have hpw_p := hmp w
      rw [hpw'] at hpw_p
      cases h : (d w).matchedPort with
      | none => simp [portToPartner_none N (out := fun v ↦ (d v).matchedPort) h] at hpw_p
      | some q =>
        have hq := hmp_lt w q h
        rw [portToPartner_some N (out := fun v ↦ (d v).matchedPort) h hq] at hpw_p
        have hu_eq : ((N.port w).symm ⟨q, hq⟩).1 = u := Option.some.inj hpw_p
        have hsub' : (N.port w).symm ⟨q, hq⟩ = ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩ :=
          Subtype.ext hu_eq
        have hfin : (⟨q, hq⟩ : Fin (G.degree w)) =
            N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩ :=
          (N.port w).symm.injective (hsub'.trans (Equiv.symm_apply_apply _ _).symm)
        exact congrArg some (congrArg Fin.val hfin)
    change ((if (d w).bfs.side && (newM w).isSome &&
        ((d w).matchedPort == some (N.port w ⟨u, ((N.port u).symm ⟨p, hp⟩).2.symm⟩).val) then
      (⟨1, _⟩ : Fin (2 ^ B)) else ⟨0, _⟩).val == 1) = (mNew w).isSome
    rw [hside w, hsw, hdw_mp, hm_isSome_iff w]
    cases (mNew w).isSome <;> simp
  -- Compute `(d' u)` directly by cases on `side u` and `newM u`.
  have hrun_u : d' u = (prUpdateProtocol k' B hB).output
      ((prUpdateProtocol k' B hB).recv 0 (G.degree u) (d u, newM u, false, false)
        (fun i ↦ (prUpdateProtocol k' B hB).send 0 (G.degree ((N.port u).symm i).1)
          (d ((N.port u).symm i).1, newM ((N.port u).symm i).1, false, false)
          (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩))) := by
    dsimp only [d']
    rw [PortProtocol.run, PortProtocol.state_succ]
    rfl
  rw [hrun_u]
  dsimp only [prUpdateProtocol, cfg']
  rw [prStep_label, prStep_partner]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hsu : side u
  · simp only [hside u, hsu, Bool.not_false, ↓reduceIte]
    cases hmu : newM u with
    | some p =>
      obtain ⟨hp, -, -⟩ := hnew.1 u p hmu
      have hm_u : mNew u = some ((N.port u).symm ⟨p, hp⟩).1 :=
        portToPartner_some N hmu hp
      refine ⟨rfl, rfl, rfl, rfl, ?_, fun q hq ↦ Option.some.inj hq ▸ hp, ?_⟩
      · simp [hm_u, hlab u]
      · simp [portToPartner_eq, hp, hrun_u, prUpdateProtocol, hside u, hsu, hmu, hm_u]
    | none =>
      have hm_u : mNew u = none := portToPartner_none N hmu
      cases hpu : (d u).matchedPort with
      | none =>
        have hcu : cfg.partner u = none := (hmp_none u).1 hpu
        have hinV : (d u).sub.inV' = decide (u ∈ G'.verts) := by rw [hsub u]; rfl
        refine ⟨rfl, rfl, rfl, rfl, ?_, (fun _ h ↦ nomatch h), ?_⟩
        · simp only [hm_u, hcu, hlab u, hinV, true_and, decide_eq_true_eq]
          by_cases h1 : u ∈ G'.verts ∧ cfg.label u < k'
          · simp [h1.1, h1.2]
          · have hbf : (decide (u ∈ G'.verts) && decide (cfg.label u < k')) = false := by
              cases h : (decide (u ∈ G'.verts) && decide (cfg.label u < k'))
              · rfl
              · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h1 h
            simp [h1, hbf]
        · simp [portToPartner_eq, hrun_u, prUpdateProtocol, hside u, hsu, hmu, hpu, hm_u, hcu]
      | some p =>
        have hp : p < G.degree u := hmp_lt u p hpu
        set w := ((N.port u).symm ⟨p, hp⟩).1
        have hcu : cfg.partner u = some w := by
          rw [← hmp u]; exact portToPartner_some N hpu hp
        have hst := hstolen p hp hsu hpu
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · simp [hm_u, hcu, hlab u]
        · intro q hq
          simp only [hp, ↓reduceDIte] at hq
          split_ifs at hq <;> exact Option.some.inj hq ▸ hp
        · rw [portToPartner_eq]
          have hdu_mp : (d' u).matchedPort = if (mNew w).isSome then none else some p := by
            rw [hrun_u]; dsimp only [prUpdateProtocol]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hside u, hsu, Bool.not_false,
              hmu, hpu, hp, ↓reduceDIte]
            exact congrArg (fun b ↦ if b = true then none else some p) hst
          rw [hdu_mp]
          simp only [hm_u, hcu]
          cases (mNew w).isSome <;> simp [hp, w]
  · simp only [hside u, hsu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hmu : newM u with
    | some p =>
      obtain ⟨hp, -, -⟩ := hnew.1 u p hmu
      have hm_u : mNew u = some ((N.port u).symm ⟨p, hp⟩).1 :=
        portToPartner_some N hmu hp
      refine ⟨rfl, rfl, rfl, rfl, ?_, fun q hq ↦ Option.some.inj hq ▸ hp, ?_⟩
      · simp [hm_u, hlab u]
      · simp [portToPartner_eq, hp, hrun_u, prUpdateProtocol, hside u, hsu, hmu, hm_u]
    | none =>
      have hm_u : mNew u = none := portToPartner_none N hmu
      refine ⟨rfl, rfl, rfl, rfl, ?_, hmp_lt u, ?_⟩
      · simp [hm_u, hlab u]
      · have hdu_mp : (d' u).matchedPort = (d u).matchedPort := by
          rw [hrun_u]; dsimp only [prUpdateProtocol]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hside u, hsu, hmu]
        simp only [hm_u, ← hmp u, portToPartner_eq, hdu_mp, Bool.true_eq_false, ↓reduceIte]

/-- `prUpdateProtocol` preserves the `.sub` field unconditionally in 1 round. -/
theorem prUpdateProtocol_run_sub {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k' B : ℕ} (hB : 1 ≤ B) (d : V → PRPhaseData) (newM : V → Option ℕ)
    (u : V) :
    ((prUpdateProtocol k' B hB).run N (fun w ↦ (d w, newM w)) 1 u).sub = (d u).sub := by
  have hrun : (prUpdateProtocol k' B hB).run N (fun w ↦ (d w, newM w)) 1 u =
      (prUpdateProtocol k' B hB).output
        ((prUpdateProtocol k' B hB).recv 0 (G.degree u) (d u, newM u, false, false)
          (fun i ↦ (prUpdateProtocol k' B hB).send 0 (G.degree ((N.port u).symm i).1)
            (d ((N.port u).symm i).1, newM ((N.port u).symm i).1, false, false)
            (N.port ((N.port u).symm i).1 ⟨u, ((N.port u).symm i).2.symm⟩))) := by
    rw [PortProtocol.run, PortProtocol.state_succ]; rfl
  rw [hrun]
  dsimp only [prUpdateProtocol]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases (d u).bfs.side <;> cases newM u <;> cases (d u).matchedPort <;> rfl

/-! ### Deterministic & Randomized Push-Relabel Compilers -/

/-- Bandwidth fit for `prEligProtocol` messages. -/
theorem pr_elig_fit (n c_id k : ℕ) :
    2 * (min k (n + 2) + 1) ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : 2 * (min k (n + 2) + 1) ≤ (n + 2) ^ (c_id + 4) := by
    have hmin : min k (n + 2) ≤ n + 2 := min_le_right _ _
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    have h4 : 2 * (min k (n + 2) + 1) ≤ (n + 2) ^ 4 := by nlinarith
    exact h4.trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem pr_tStar_fit (n c_id k : ℕ) :
    min k (n + 2) ^ 3 + 1 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : min k (n + 2) ^ 3 + 1 ≤ (n + 2) ^ (c_id + 4) := by
    have hmin : min k (n + 2) ≤ n + 2 := min_le_right _ _
    have hcube : min k (n + 2) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hmin 3
    have h4 : (n + 2) ^ 3 + 1 ≤ (n + 2) ^ 4 := by
      have : (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 := by ring
      have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact (by omega : min k (n + 2) ^ 3 + 1 ≤ (n + 2) ^ 3 + 1).trans
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem pr_iStar_fit (n c_id k : ℕ) :
    (min k (n + 2) - 1) + 1 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : (min k (n + 2) - 1) + 1 ≤ (n + 2) ^ (c_id + 4) := by
    have hmin : min k (n + 2) ≤ n + 2 := min_le_right _ _
    have h4 : (min k (n + 2) - 1) + 1 ≤ (n + 2) ^ 4 := by
      have h1 : (min k (n + 2) - 1) + 1 ≤ n + 3 := by omega
      have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
      nlinarith
    exact h4.trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

/-- Bandwidth fit for `bfsTreeProtocol` messages in push-relabel. -/
theorem pr_bfs_fit (n c_id D : ℕ) :
    (n + 2) ^ c_id * (min D n + 1) ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : (n + 2) ^ c_id * (min D n + 1) ≤ (n + 2) ^ (c_id + 4) := by
    rw [pow_add]
    refine Nat.mul_le_mul_left _ ?_
    have hmin : min D n ≤ n := min_le_right _ _
    have hpoly : (n + 2) ^ 4 = n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 32 * n + 16 := by ring
    nlinarith
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

private theorem pr_sum_fit (n c_id : ℕ) :
    n + 2 ≤ 2 ^ diameterApproxBandwidth n c_id := by
  have h1 : n + 2 ≤ (n + 2) ^ (c_id + 4) := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ (c_id + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (pow_le_two_pow_mul_clog n (c_id + 4))

/-- `diameterApproxBandwidth n c_id ≥ 1`. -/
theorem pr_bandwidth_pos (n c_id : ℕ) : 1 ≤ diameterApproxBandwidth n c_id := by
  have hc : 1 ≤ Nat.clog 2 (n + 2) := Nat.one_le_iff_ne_zero.2 fun h ↦ by
    have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h] at this; omega
  change 1 ≤ (c_id + 4) * Nat.clog 2 (n + 2)
  nlinarith

/-- Post-phase deterministic CONGEST aggregation (`4` stages: `pipelinedSum` for `t*`, broadcast
`t*`, `pipelinedSum` for `i*`, broadcast `i*`, and local output + 1-round `coverRepairProtocol`)
taking `3 * D' + k'^3 + k'` rounds. -/
def prFinalizeProtocol (n c_id D k : ℕ) (hk : 2 ≤ k) :=
  let D' := min D n
  let k' := min k (n + 2)
  let hk'3 : 0 < k' ^ 3 := by
    have : 2 ≤ k' := by omega
    exact pow_pos (by omega) 3
  let hk'm1 : 0 < k' - 1 := by omega
  let B := diameterApproxBandwidth n c_id
  let hB : 1 ≤ B := pr_bandwidth_pos n c_id
  -- Stage A (`D' + k'^3` rounds): sum `|U_{k' + j}|` for `j : Fin (k'^3)`.
  let stA := portComapInput
    (fun d : PRPhaseData ↦
      (d, { depth := d.bfs.depth, parentPort := d.bfs.parentPort,
            vals := fun j : Fin (k' ^ 3) ↦
              let sn := d.snap (k' + j.val)
              if d.sub.inV' && !d.bfs.side && sn.2.isNone && decide (sn.1 < k') then 1 else 0 }))
    (portCarry (pipelinedSumProtocol D' (k' ^ 3) n B (pr_sum_fit n c_id)))
  -- Stage B (`D'` rounds): broadcast `tStar : Fin (k'^3)` from BFS root.
  let stB := portComapInput
    (fun p : PRPhaseData × (Fin (k' ^ 3) → ℕ) ↦
      (p.1, { parentPort := p.1.bfs.parentPort,
              initVal := if p.1.bfs.depth = 0 then some (argminFin hk'3 p.2) else none }))
    (portCarry (treeBroadcastProtocol (k' ^ 3) B (pr_tStar_fit n c_id k)))
  -- Stage C (`D' + (k' - 1)` rounds): sum `|{v ∈ V' : label_{k'+t*} v = i + 1}|` for `i < k' - 1`.
  let stC := portComapInput
    (fun q : PRPhaseData × Option (Fin (k' ^ 3)) ↦
      let tOff := (q.2.map Fin.val).getD 0
      let sn := q.1.snap (k' + tOff)
      (q, { depth := q.1.bfs.depth, parentPort := q.1.bfs.parentPort,
            vals := fun i : Fin (k' - 1) ↦
              if q.1.sub.inV' && q.1.bfs.side && decide (sn.1 = i.val + 1) then 1 else 0 }))
    (portCarry (pipelinedSumProtocol D' (k' - 1) n B (pr_sum_fit n c_id)))
  -- Stage D (`D'` rounds): broadcast `iStar : Fin (k' - 1)` from BFS root.
  let stD := portMapOutput
    (fun r : (PRPhaseData × Option (Fin (k' ^ 3))) × Option (Fin (k' - 1)) ↦
      let tOff := (r.1.2.map Fin.val).getD 0
      let sVal := (r.2.map Fin.val).getD 0 + 1
      let sn := r.1.1.snap (k' + tOff)
      (r.1.1.sub, prCoverPred r.1.1.sub.inV' r.1.1.bfs.side sn.1 sVal))
    (portComapInput
      (fun w : (PRPhaseData × Option (Fin (k' ^ 3))) × (Fin (k' - 1) → ℕ) ↦
        (w.1, { parentPort := w.1.1.bfs.parentPort,
                initVal := if w.1.1.bfs.depth = 0 then some (argminFin hk'm1 w.2) else none }))
      (portCarry (treeBroadcastProtocol (k' - 1) B (pr_iStar_fit n c_id k))))
  -- Stage E (`1` round): cover-repair ensuring probability-1 vertex-cover validity.
  let tA := D' + k' ^ 3
  let tB := tA + D'
  let tC := tB + (D' + (k' - 1))
  let tD := tC + D'
  portSeq (portSeq (portSeq (portSeq stA tA stB) tB stC) tC stD) tD (coverRepairProtocol B hB)

/-- Specification of `prFinalizeProtocol`: outputs a valid vertex cover in `3 * D' + k'^3 + k'`
rounds; whenever `d` is the final state of a valid `T`-phase push-relabel trace, the output is a
`(1 + 2 / (k - 1))`-approximate minimum vertex cover of `G'` contained in `G'.verts`. -/
theorem prFinalizeProtocol_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id D k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V ≤ n) (hconn : G.Connected) (hdiam : G.diam ≤ D)
    (_hbip : G.IsBipartite) {uid : V → ℕ} (G' : G.Subgraph)
    (d : V → PRPhaseData)
    (hsub : ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u) :
    let D' := min D n
    let k' := min k (n + 2)
    let T_fin := (D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1
    let out := (prFinalizeProtocol n c_id D k hk).run N d T_fin
    let C : Finset V := Finset.univ.filter fun u ↦ out u = true
    (G'.spanningCoe.IsVertexCover (C : Set V) ∧ (∀ u ∈ C, u ∈ G'.verts)) ∧
    (∀ (ℓ : V), (∀ u, (d u).bfs.depth = G.dist ℓ u) →
      (d ℓ).bfs.parentPort = none →
      (∀ u, u ≠ ℓ → ∃ p : Fin (G.degree u),
        (d u).bfs.parentPort = some p.val ∧ G.dist ℓ ((N.port u).symm p).1 + 1 = G.dist ℓ u) →
      (∀ u v, G'.Adj u v → (d u).bfs.side ≠ (d v).bfs.side) →
      ∀ (cfg : ℕ → PRConfig V) (mNew : ℕ → V → Option V),
      cfg 0 = prInit V →
      (∀ t < k' + k' ^ 3,
        ValidPartner (eligibleSubgraph G' (fun u ↦ (d u).bfs.side) k' (cfg t)) (mNew t) ∧
        (∀ u v, (eligibleSubgraph G' (fun u ↦ (d u).bfs.side) k' (cfg t)).Adj u v →
          (mNew t u).isSome ∨ (mNew t v).isSome) ∧
        cfg (t + 1) = prStep G' (fun u ↦ (d u).bfs.side) k' (cfg t) (mNew t)) →
      (∀ u (j : Fin (k' ^ 3)),
        ((d u).snap (k' + j.val)).1 = (cfg (k' + j.val)).label u ∧
        (((d u).snap (k' + j.val)).2 = none ↔ (cfg (k' + j.val)).partner u = none)) →
      IsApproxMVC G'.spanningCoe (1 + 2 / ((k - 1 : ℕ) : ℝ)) C) := by
  classical
  set D' := min D n
  set k' := min k (n + 2)
  set B := diameterApproxBandwidth n c_id
  have hB : 1 ≤ B := pr_bandwidth_pos n c_id
  have hk'3 : 0 < k' ^ 3 := pow_pos (by omega) 3
  have hk'm1 : 0 < k' - 1 := by omega
  set tA := D' + k' ^ 3
  set tB := tA + D'
  set tC := tB + (D' + (k' - 1))
  set tD := tC + D'
  -- Unfold final `coverRepairProtocol` step: output of `stD` is always `(d u).sub, pred u`.
  set preOut := (portSeq (portSeq (portSeq
      (portComapInput (fun d : PRPhaseData ↦
        (d, { depth := d.bfs.depth, parentPort := d.bfs.parentPort,
              vals := fun j : Fin (k' ^ 3) ↦
                let sn := d.snap (k' + j.val)
                if d.sub.inV' && !d.bfs.side && sn.2.isNone && decide (sn.1 < k') then 1 else 0 }))
        (portCarry (pipelinedSumProtocol D' (k' ^ 3) n B (pr_sum_fit n c_id)))) tA
      (portComapInput (fun p : PRPhaseData × (Fin (k' ^ 3) → ℕ) ↦
        (p.1, { parentPort := p.1.bfs.parentPort,
                initVal := if p.1.bfs.depth = 0 then some (argminFin hk'3 p.2) else none }))
        (portCarry (treeBroadcastProtocol (k' ^ 3) B (pr_tStar_fit n c_id k))))) tB
      (portComapInput (fun q : PRPhaseData × Option (Fin (k' ^ 3)) ↦
        let tOff := (q.2.map Fin.val).getD 0
        let sn := q.1.snap (k' + tOff)
        (q, { depth := q.1.bfs.depth, parentPort := q.1.bfs.parentPort,
              vals := fun i : Fin (k' - 1) ↦
                if q.1.sub.inV' && q.1.bfs.side && decide (sn.1 = i.val + 1) then 1 else 0 }))
        (portCarry (pipelinedSumProtocol D' (k' - 1) n B (pr_sum_fit n c_id))))) tC
      (portMapOutput
        (fun r : (PRPhaseData × Option (Fin (k' ^ 3))) × Option (Fin (k' - 1)) ↦
          let tOff := (r.1.2.map Fin.val).getD 0
          let sVal := (r.2.map Fin.val).getD 0 + 1
          let sn := r.1.1.snap (k' + tOff)
          (r.1.1.sub, prCoverPred r.1.1.sub.inV' r.1.1.bfs.side sn.1 sVal))
        (portComapInput (fun w : (PRPhaseData × Option (Fin (k' ^ 3))) × (Fin (k' - 1) → ℕ) ↦
          (w.1, { parentPort := w.1.1.bfs.parentPort,
                  initVal := if w.1.1.bfs.depth = 0 then some (argminFin hk'm1 w.2) else none }))
          (portCarry (treeBroadcastProtocol (k' - 1) B (pr_iStar_fit n c_id k)))))).run N d tD
  have hpre_fst : ∀ u, (preOut u).1 = mkLocalSubgraphInput N uid G' u := fun u ↦ by
    dsimp only [preOut]
    rw [show tD = tC + D' from rfl, portSeq_run, portMapOutput_run, portComapInput_run,
      portCarry_run]
    dsimp only [Function.comp_apply]
    rw [show tC = tB + (D' + (k' - 1)) from rfl, portSeq_run, portComapInput_run, portCarry_run]
    dsimp only [Function.comp_apply]
    rw [show tB = tA + D' from rfl, portSeq_run, portComapInput_run, portCarry_run]
    dsimp only [Function.comp_apply]
    rw [portComapInput_run, portCarry_run]
    exact hsub u
  have hpre_inV' : ∀ u, (preOut u).2 = true → u ∈ G'.verts := fun u hu ↦ by
    dsimp only [preOut] at hu
    rw [show tD = tC + D' from rfl, portSeq_run, portMapOutput_run, portComapInput_run,
      portCarry_run] at hu
    dsimp only [Function.comp_apply] at hu
    rw [show tC = tB + (D' + (k' - 1)) from rfl, portSeq_run, portComapInput_run,
      portCarry_run] at hu
    dsimp only [Function.comp_apply] at hu
    rw [show tB = tA + D' from rfl, portSeq_run, portComapInput_run, portCarry_run] at hu
    dsimp only [Function.comp_apply] at hu
    rw [portComapInput_run, portCarry_run] at hu
    dsimp only at hu
    by_contra hnot
    have hV : (d u).sub.inV' = false := by
      rw [hsub u, mkLocalSubgraphInput_inV']; simp [hnot]
    simp [hV, prCoverPred_false] at hu
  have hfin_eq : (prFinalizeProtocol n c_id D k hk).run N d (tD + 1) =
      (coverRepairProtocol B hB).run N (fun u ↦ (mkLocalSubgraphInput N uid G' u, (preOut u).2))
        1 := by
    funext u
    unfold prFinalizeProtocol
    dsimp only
    rw [portSeq_run]
    have hfn : preOut = fun w ↦ (mkLocalSubgraphInput N uid G' w, (preOut w).2) :=
      funext fun w ↦ Prod.ext (hpre_fst w) rfl
    change (coverRepairProtocol B hB).run N preOut 1 u = _
    rw [hfn]
  have hrep := coverRepairProtocol_spec N hB uid G' (fun u ↦ (preOut u).2)
  dsimp only
  rw [show (D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1 = tD + 1 from rfl, hfin_eq]
  constructor
  · refine ⟨hrep.1.1, fun u hu ↦ ?_⟩
    rcases hrep.1.2 u hu with h1 | h2
    · exact h1
    · exact hpre_inV' u h2
  · intro ℓ hbfs_d hbfs_p0 hbfs_ps hbfs_bip cfg mNew h0 hstep hsnap
    have hdiam' : G.diam ≤ D' := le_min hdiam ((diam_le_card hconn).trans hcard)
    have hdepth_root : (d ℓ).bfs.depth = 0 := by rw [hbfs_d ℓ, SimpleGraph.dist_self]
    have hdepth_le : ∀ u, (d u).bfs.depth ≤ D' := fun u ↦ by
      have : Nonempty V := ⟨ℓ⟩
      rw [hbfs_d u]
      have hne : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).1 hconn
      exact (SimpleGraph.dist_le_diam hne).trans hdiam'
    have hpar_spec : ∀ u, u ≠ ℓ → ∃ p : Fin (G.degree u),
        (d u).bfs.parentPort = some p.val ∧
        (d ((N.port u).symm p).1).bfs.depth + 1 = (d u).bfs.depth := fun u hu ↦ by
      obtain ⟨p, hp, hd⟩ := hbfs_ps u hu
      exact ⟨p, hp, by rw [hbfs_d _, hbfs_d u]; exact hd⟩
    -- Stage A sums.
    set sumAIn : V → PipelinedSumInput (k' ^ 3) := fun u ↦
      { depth := (d u).bfs.depth, parentPort := (d u).bfs.parentPort,
        vals := fun j : Fin (k' ^ 3) ↦
          let sn := (d u).snap (k' + j.val)
          if (d u).sub.inV' && !(d u).bfs.side && sn.2.isNone && decide (sn.1 < k') then 1 else 0 }
    have hsumA_bd : ∀ j : Fin (k' ^ 3), ∑ v : V, (sumAIn v).vals j ≤ n := fun j ↦ by
      calc ∑ v : V, (sumAIn v).vals j ≤ ∑ _v : V, 1 :=
            Finset.sum_le_sum fun v _ ↦ by dsimp only [sumAIn]; split_ifs <;> omega
        _ = Fintype.card V := by simp
        _ ≤ n := hcard
    set sumAOut := (pipelinedSumProtocol D' (k' ^ 3) n B (pr_sum_fit n c_id)).run N sumAIn tA
    have hsumA_root : ∀ j : Fin (k' ^ 3),
        sumAOut ℓ j = (prActiveU G' (fun u ↦ (d u).bfs.side) k' (cfg (k' + j.val))).card := by
      intro j
      dsimp only [sumAOut, tA]
      rw [pipelinedSumProtocol_spec N (pr_sum_fit n c_id)
        (depth := fun u ↦ (d u).bfs.depth) (parentPort := fun u ↦ (d u).bfs.parentPort)
        hdepth_root hbfs_p0 hdepth_le hpar_spec sumAIn (fun _ ↦ rfl) (fun _ ↦ rfl) hsumA_bd j]
      rw [prActiveU_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [sumAIn]
      have hV : (d v).sub.inV' = decide (v ∈ G'.verts) := by rw [hsub v]; rfl
      obtain ⟨hl, hp⟩ := hsnap v j
      have hp_b : ((d v).snap (k' + j.val)).2.isNone =
          decide ((cfg (k' + j.val)).partner v = none) := by
        cases h : ((d v).snap (k' + j.val)).2
        · exact (decide_eq_true (hp.1 h)).symm
        · have : (cfg (k' + j.val)).partner v ≠ none := fun hn ↦ by
            have := hp.2 hn; rw [h] at this; exact nomatch this
          simp [this]
      rw [hV, hl, hp_b]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
        exact h2 ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      · exfalso
        exact h1 (by simp [k', h3.1, h3.2.1, h3.2.2.1, h3.2.2.2])
      · rfl
    -- Stage B broadcast `tStar`.
    set tStar : Fin (k' ^ 3) := argminFin hk'3 (sumAOut ℓ)
    set bcBIn : V → TreeBroadcastInput (Fin (k' ^ 3)) := fun u ↦
      { parentPort := (d u).bfs.parentPort,
        initVal := if (d u).bfs.depth = 0 then some (argminFin hk'3 (sumAOut u)) else none }
    have hbcB_all : ∀ u, (treeBroadcastProtocol (k' ^ 3) B (pr_tStar_fit n c_id k)).run N bcBIn D'
        u = some tStar := fun u ↦ by
      rw [treeBroadcastProtocol_run N (pr_tStar_fit n c_id k)]
      exact treeBroadcastRawProtocol_spec N (depth := fun u ↦ (d u).bfs.depth)
        (parentPort := fun u ↦ (d u).bfs.parentPort)
        hpar_spec hdepth_root tStar bcBIn (fun _ ↦ rfl)
        (by simp [bcBIn, hdepth_root, tStar])
        (fun v hv ↦ by
          have hpos : 0 < (d v).bfs.depth := by
            rw [hbfs_d v]; exact hconn.pos_dist_of_ne (Ne.symm hv)
          simp [bcBIn, show (d v).bfs.depth ≠ 0 by omega])
        u (hdepth_le u)
    -- Stage C sums at `k' + tStar.val`.
    set sumCIn : V → PipelinedSumInput (k' - 1) := fun u ↦
      let sn := (d u).snap (k' + tStar.val)
      { depth := (d u).bfs.depth, parentPort := (d u).bfs.parentPort,
        vals := fun i : Fin (k' - 1) ↦
          if (d u).sub.inV' && (d u).bfs.side && decide (sn.1 = i.val + 1) then 1 else 0 }
    have hsumC_bd : ∀ i : Fin (k' - 1), ∑ v : V, (sumCIn v).vals i ≤ n := fun i ↦ by
      calc ∑ v : V, (sumCIn v).vals i ≤ ∑ _v : V, 1 :=
            Finset.sum_le_sum fun v _ ↦ by dsimp only [sumCIn]; split_ifs <;> omega
        _ = Fintype.card V := by simp
        _ ≤ n := hcard
    set sumCOut := (pipelinedSumProtocol D' (k' - 1) n B (pr_sum_fit n c_id)).run N sumCIn
      (D' + (k' - 1))
    have hsumC_root : ∀ i : Fin (k' - 1), sumCOut ℓ i =
        (Finset.univ.filter fun v : V ↦
          v ∈ G'.verts ∧ (d v).bfs.side = true ∧
            (cfg (k' + tStar.val)).label v = i.val + 1).card := by
      intro i
      dsimp only [sumCOut]
      rw [pipelinedSumProtocol_spec N (pr_sum_fit n c_id)
        (depth := fun u ↦ (d u).bfs.depth) (parentPort := fun u ↦ (d u).bfs.parentPort)
        hdepth_root hbfs_p0 hdepth_le hpar_spec sumCIn (fun _ ↦ rfl) (fun _ ↦ rfl) hsumC_bd i]
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [sumCIn]
      have hV : (d v).sub.inV' = decide (v ∈ G'.verts) := by rw [hsub v]; rfl
      rw [hV, (hsnap v tStar).1]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h2 ⟨h1.1.1, h1.1.2, h1.2⟩
      · exfalso
        exact h1 (by simp [k', h3.1, h3.2.1, h3.2.2])
      · rfl
    -- Stage D broadcast `iStar`.
    set iStar : Fin (k' - 1) := argminFin hk'm1 (sumCOut ℓ)
    set bcDIn : V → TreeBroadcastInput (Fin (k' - 1)) := fun u ↦
      { parentPort := (d u).bfs.parentPort,
        initVal := if (d u).bfs.depth = 0 then some (argminFin hk'm1 (sumCOut u)) else none }
    have hbcD_all : ∀ u, (treeBroadcastProtocol (k' - 1) B (pr_iStar_fit n c_id k)).run N bcDIn D'
        u = some iStar := fun u ↦ by
      rw [treeBroadcastProtocol_run N (pr_iStar_fit n c_id k)]
      exact treeBroadcastRawProtocol_spec N (depth := fun u ↦ (d u).bfs.depth)
        (parentPort := fun u ↦ (d u).bfs.parentPort)
        hpar_spec hdepth_root iStar bcDIn (fun _ ↦ rfl)
        (by simp [bcDIn, hdepth_root, iStar])
        (fun v hv ↦ by
          have hpos : 0 < (d v).bfs.depth := by
            rw [hbfs_d v]; exact hconn.pos_dist_of_ne (Ne.symm hv)
          simp [bcDIn, show (d v).bfs.depth ≠ 0 by omega])
        u (hdepth_le u)
    -- Match `preOut u` to `prCoverPred ... (cfg (k' + tStar.val)).label u (iStar.val + 1)`.
    have hpre_eq : ∀ u, (preOut u).2 =
        prCoverPred (decide (u ∈ G'.verts)) (d u).bfs.side
          ((cfg (k' + tStar.val)).label u) (iStar.val + 1) := by
      intro u
      have hstA : ∀ v, (portComapInput (fun d : PRPhaseData ↦
          (d, { depth := d.bfs.depth, parentPort := d.bfs.parentPort,
                vals := fun j : Fin (k' ^ 3) ↦
                  let sn := d.snap (k' + j.val)
                  if d.sub.inV' && !d.bfs.side && sn.2.isNone && decide (sn.1 < k') then 1
                  else 0 }))
          (portCarry (pipelinedSumProtocol D' (k' ^ 3) n B (pr_sum_fit n c_id)))).run N d tA v =
          (d v, sumAOut v) := fun v ↦ by rw [portComapInput_run, portCarry_run]; rfl
      have hstB : ∀ v, (portSeq _ tA (portComapInput
          (fun p : PRPhaseData × (Fin (k' ^ 3) → ℕ) ↦
            (p.1, { parentPort := p.1.bfs.parentPort,
                    initVal := if p.1.bfs.depth = 0 then some (argminFin hk'3 p.2) else none }))
          (portCarry (treeBroadcastProtocol (k' ^ 3) B (pr_tStar_fit n c_id k))))).run N d tB v =
          (d v, some tStar) := fun v ↦ by
        rw [show tB = tA + D' from rfl, portSeq_run,
          show _ = fun w ↦ (d w, sumAOut w) from funext hstA,
          portComapInput_run, portCarry_run]
        exact Prod.ext rfl (hbcB_all v)
      have hstC : ∀ v, (portSeq _ tB (portComapInput
          (fun q : PRPhaseData × Option (Fin (k' ^ 3)) ↦
            let tOff := (q.2.map Fin.val).getD 0
            let sn := q.1.snap (k' + tOff)
            (q, { depth := q.1.bfs.depth, parentPort := q.1.bfs.parentPort,
                  vals := fun i : Fin (k' - 1) ↦
                    if q.1.sub.inV' && q.1.bfs.side && decide (sn.1 = i.val + 1) then 1 else 0 }))
          (portCarry (pipelinedSumProtocol D' (k' - 1) n B (pr_sum_fit n c_id))))).run N d tC v =
          ((d v, some tStar), sumCOut v) := fun v ↦ by
        rw [show tC = tB + (D' + (k' - 1)) from rfl, portSeq_run,
          show _ = fun w ↦ (d w, some tStar) from funext hstB,
          portComapInput_run, portCarry_run]
        rfl
      dsimp only [preOut]
      rw [show tD = tC + D' from rfl, portSeq_run,
        show _ = fun w ↦ ((d w, some tStar), sumCOut w) from funext hstC,
        portMapOutput_run, portComapInput_run, portCarry_run]
      dsimp only
      have hD_u := hbcD_all u
      change prCoverPred (d u).sub.inV' (d u).bfs.side
        (((d u).snap (k' + tStar.val)).1)
        ((((treeBroadcastProtocol (k' - 1) B (pr_iStar_fit n c_id k)).run N bcDIn D' u).map
          Fin.val).getD 0 + 1) = _
      rw [hD_u, (hsnap u tStar).1, hsub u]
      rfl
    have htr := prTrace_approxMVC hbfs_bip hcard hk rfl
      h0 hstep tStar
      (fun j ↦ by
        have h1 : sumAOut ℓ tStar ≤ sumAOut ℓ j := argminFin_spec hk'3 (sumAOut ℓ) j
        rwa [hsumA_root tStar, hsumA_root j] at h1)
      iStar
      (fun i ↦ by
        have h1 : sumCOut ℓ iStar ≤ sumCOut ℓ i := argminFin_spec hk'm1 (sumCOut ℓ) i
        rwa [hsumC_root iStar, hsumC_root i] at h1)
    have hvc_pre : G'.spanningCoe.IsVertexCover {u : V | (preOut u).2 = true} := by
      have hset : ({u : V | (preOut u).2 = true} : Set V) =
          ((Finset.univ.filter fun u : V ↦
            prCoverPred (decide (u ∈ G'.verts)) (d u).bfs.side
              ((cfg (k' + tStar.val)).label u) (iStar.val + 1) = true) : Set V) := by
        ext u; simp [hpre_eq u]
      rw [hset]; exact htr.1.1
    have hC_eq : (Finset.univ.filter fun u : V ↦
        (coverRepairProtocol B hB).run N
          (fun w ↦ (mkLocalSubgraphInput N uid G' w, (preOut w).2)) 1 u = true) =
        (Finset.univ.filter fun u : V ↦
          prCoverPred (decide (u ∈ G'.verts)) (d u).bfs.side
            ((cfg (k' + tStar.val)).label u) (iStar.val + 1) = true) := by
      ext u; simp [hrep.2 hvc_pre u, hpre_eq u]
    rw [hC_eq]
    exact htr.1

/-- Single deterministic push-relabel phase built from a deterministic maximal-matching protocol
`MM` of duration `T_mm`. -/
def prOnePhaseDet (n c_id k T_mm : ℕ) {S_mm : Type}
    (MM : CongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool) S_mm
      (Option ℕ)) :=
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let hB := pr_bandwidth_pos n c_id
  portSeq (portSeq (prEligProtocol k' B (pr_elig_fit n c_id k)) 1 (portCarry MM))
    (1 + T_mm) (prUpdateProtocol k' B hB)

/-- Deterministic push-relabel protocol compiling any deterministic bipartite maximal-matching
subroutine `MM` (`T_mm` rounds) into a `(1 + 2 / (k - 1))`-approximate MVC protocol on `G'`. -/
def pushRelabelDetProtocol (n c_id D k T_mm : ℕ) (hk : 2 ≤ k) {S_mm : Type}
    (MM : CongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool) S_mm
      (Option ℕ)) :=
  let D' := min D n
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let T_phases := k' + k' ^ 3
  let stBFS :=
    portMapOutput
      (fun p : LocalSubgraphInput × BFSTreeOutput ↦
        { sub := p.1, bfs := p.2, phase := 0, label := 0, matchedPort := none,
          snap := fun _ ↦ (0, none) })
      (portComapInput (fun x : LocalSubgraphInput ↦ (x, x.uid))
        (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D))))
  let phaseLoop := portRepeat (1 + T_mm + 1) (prOnePhaseDet n c_id k T_mm MM)
  portSeq (portSeq stBFS D' phaseLoop) (D' + T_phases * (1 + T_mm + 1))
    (prFinalizeProtocol n c_id D k hk)

/-- **Deterministic Push-Relabel Theorem**: given any deterministic `O(log n)`-bit CONGEST
maximal-matching protocol `MM` running in `T_mm` rounds on bipartite subgraphs `H` of `G`,
`pushRelabelDetProtocol` computes a `(1 + 2 / (k - 1))`-approximate minimum vertex cover of `G'`
(contained in `G'.verts`) in `4 * min D n + (k' + k'^3) * (T_mm + 2) + k'^3 + k'` rounds. -/
theorem pushRelabelDet_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id D k T_mm : ℕ} (hk : 2 ≤ k) {S_mm : Type}
    (MM : CongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool) S_mm
      (Option ℕ))
    (hcard : Fintype.card V ≤ n) (hconn : G.Connected) (hdiam : G.diam ≤ D)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id)
    (hMM : ∀ (H : G.Subgraph) (side : V → Bool), (∀ u v, H.Adj u v → side u ≠ side v) →
      IsMaximalPortMatching N H
        (MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm))
    (G' : G.Subgraph) :
    let D' := min D n
    let k' := min k (n + 2)
    let T_tot := D' + (k' + k' ^ 3) * (1 + T_mm + 1) +
      ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1)
    let x := mkLocalSubgraphInput N uid G'
    let C : Finset V := Finset.univ.filter fun u ↦
      (pushRelabelDetProtocol n c_id D k T_mm hk MM).run N x T_tot u = true
    IsApproxMVC G'.spanningCoe (1 + 2 / ((k - 1 : ℕ) : ℝ)) C ∧ (∀ u ∈ C, u ∈ G'.verts) := by
  classical
  let D' := min D n
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let L := 1 + T_mm + 1
  let T_phases := k' + k' ^ 3
  let T_fin := (D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1
  have hB : 1 ≤ B := pr_bandwidth_pos n c_id
  have hdiam' : G.diam ≤ D' := le_min hdiam ((diam_le_card hconn).trans hcard)
  obtain ⟨ℓ, -, hℓ_spec, hℓ_bip⟩ := bfsTreeProtocol_spec N hconn (pr_bfs_fit n c_id D) hdiam'
    huid_inj huid_lt
  let bfsOut := (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D)).run N uid D'
  let side : V → Bool := fun u ↦ (bfsOut u).side
  have hside_bip : ∀ u v, G'.Adj u v → side u ≠ side v :=
    fun u v huv ↦ hℓ_bip hbip u v (G'.adj_sub huv)
  let d0 : V → PRPhaseData := fun u ↦
    { sub := mkLocalSubgraphInput N uid G' u, bfs := bfsOut u, phase := 0, label := 0,
      matchedPort := none, snap := fun _ ↦ (0, none) }
  let stepF : (V → PRPhaseData) → (V → PRPhaseData) :=
    fun y ↦ (prOnePhaseDet n c_id k T_mm MM).run N y L
  -- Define pure trace `cfg t` and `mNew t` synchronized with `stepF^[t] d0`.
  let dAt : ℕ → V → PRPhaseData := fun t ↦ stepF^[t] d0
  let cfg : ℕ → PRConfig V := fun t ↦
    { label := fun u ↦ (dAt t u).label
      partner := portToPartner N fun u ↦ (dAt t u).matchedPort }
  let mNew : ℕ → V → Option V := fun t ↦
    let H := eligibleSubgraph G' side k' (cfg t)
    portToPartner N (MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm)
  have h0 : cfg 0 = prInit V := by
    exact congrArg₂ PRConfig.mk rfl rfl
  have htrace : ∀ t ≤ T_phases,
      PRInvariant G' side k' (cfg t) ∧
      (∀ u, (dAt t u).sub = mkLocalSubgraphInput N uid G' u ∧ (dAt t u).bfs = bfsOut u ∧
        (dAt t u).phase = t ∧ (∀ p, (dAt t u).matchedPort = some p → p < G.degree u) ∧
        (∀ s < t, ((dAt t u).snap s).1 = (cfg s).label u ∧
          (((dAt t u).snap s).2 = none ↔ (cfg s).partner u = none))) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨h0 ▸ prInit_invariant G' side k', fun _ ↦
        ⟨rfl, rfl, rfl, (fun _ h ↦ nomatch h), fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩⟩
    | succ t ih =>
      obtain ⟨hinv_t, hd_t⟩ := ih (by omega)
      have hsub_t : ∀ u, (dAt t u).sub = mkLocalSubgraphInput N uid G' u := fun u ↦ (hd_t u).1
      have hside_t : ∀ u, (dAt t u).bfs.side = side u :=
        fun u ↦ congrArg BFSTreeOutput.side (hd_t u).2.1
      have hmp_lt_t : ∀ u p, (dAt t u).matchedPort = some p → p < G.degree u :=
        fun u ↦ (hd_t u).2.2.2.1
      have hmp_none_t : ∀ u, (dAt t u).matchedPort = none ↔ (cfg t).partner u = none := fun u ↦ by
        dsimp only [cfg]
        cases h : (dAt t u).matchedPort
        · simp [portToPartner_none N (out := fun v ↦ (dAt t v).matchedPort) h]
        · simp [portToPartner_some N (out := fun v ↦ (dAt t v).matchedPort) h (hmp_lt_t u _ h)]
      set H := eligibleSubgraph G' side k' (cfg t)
      have hH_bip : ∀ u v, H.Adj u v → side u ≠ side v := fun u v huv ↦ hside_bip u v huv.1
      have helig := prEligProtocol_spec N (pr_elig_fit n c_id k) hside_bip hinv_t hsub_t hside_t
        (fun _ ↦ rfl) (fun _ ↦ rfl) hmp_none_t
      set mmOut := MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm
      have hmm_max := hMM H side hH_bip
      have hupd := prUpdateProtocol_spec N hB hside_bip hinv_t hsub_t hside_t (fun _ ↦ rfl)
        hmp_lt_t (fun _ ↦ rfl) mmOut hmm_max
      have hd_succ : dAt (t + 1) =
          (prUpdateProtocol k' B hB).run N (fun u ↦ (dAt t u, mmOut u)) 1 := by
        funext u
        dsimp only [dAt]
        rw [Function.iterate_succ_apply' stepF t d0]
        dsimp only [stepF, prOnePhaseDet, L]
        rw [portSeq_run]
        have h12 : (portSeq (prEligProtocol k' B (pr_elig_fit n c_id k)) 1 (portCarry MM)).run
            N (dAt t) (1 + T_mm) = fun w ↦ (dAt t w, mmOut w) := by
          funext w
          rw [portSeq_run, show (prEligProtocol k' B (pr_elig_fit n c_id k)).run N (dAt t) 1 =
            fun z ↦ (dAt t z, (mkLocalSubgraphInput N uid H z, side z)) from funext helig,
            portCarry_run]
        exact congrFun (congrArg (fun f ↦ (prUpdateProtocol k' B hB).run N f 1) h12) u
      have hcfg_succ : cfg (t + 1) = prStep G' side k' (cfg t) (mNew t) := by
        have h1 : ∀ u, (cfg (t + 1)).label u = (prStep G' side k' (cfg t) (mNew t)).label u :=
          fun u ↦ by dsimp only [cfg]; rw [hd_succ]; exact (hupd.2.2 u).2.2.2.2.1
        have h2 : ∀ u, (cfg (t + 1)).partner u = (prStep G' side k' (cfg t) (mNew t)).partner u :=
          fun u ↦ by dsimp only [cfg]; rw [hd_succ]; exact (hupd.2.2 u).2.2.2.2.2.2
        cases hca : cfg (t + 1); cases hcb : prStep G' side k' (cfg t) (mNew t)
        congr 1
        · funext u; simpa [hca, hcb] using h1 u
        · funext u; simpa [hca, hcb] using h2 u
      refine ⟨hcfg_succ ▸ prStep_invariant hside_bip hinv_t hupd.1 hupd.2.1, fun u ↦ ?_⟩
      obtain ⟨hs1, hs2, hs3, hs4, -, hs6, -⟩ := hupd.2.2 u
      rw [hd_succ]
      refine ⟨hs1.trans (hd_t u).1, hs2.trans (hd_t u).2.1, by rw [hs3, (hd_t u).2.2.1], hs6, ?_⟩
      intro s hs
      rw [hs4, (hd_t u).2.2.1]
      by_cases hst : s = t
      · subst hst; simp only [Function.update_self]; exact ⟨rfl, hmp_none_t u⟩
      · rw [Function.update_of_ne hst]
        exact (hd_t u).2.2.2.2 s (by omega)
  -- Wire the `portRepeat` run to `dAt T_phases` and apply `prFinalizeProtocol_spec`.
  have hstep_all : ∀ t < T_phases,
      ValidPartner (eligibleSubgraph G' side k' (cfg t)) (mNew t) ∧
      (∀ u v, (eligibleSubgraph G' side k' (cfg t)).Adj u v →
        (mNew t u).isSome ∨ (mNew t v).isSome) ∧
      cfg (t + 1) = prStep G' side k' (cfg t) (mNew t) := by
    intro t ht
    obtain ⟨hinv_t, hd_t⟩ := htrace t (by omega)
    have hsub_t : ∀ u, (dAt t u).sub = mkLocalSubgraphInput N uid G' u := fun u ↦ (hd_t u).1
    have hside_t : ∀ u, (dAt t u).bfs.side = side u :=
      fun u ↦ congrArg BFSTreeOutput.side (hd_t u).2.1
    have hmp_lt_t : ∀ u p, (dAt t u).matchedPort = some p → p < G.degree u :=
      fun u ↦ (hd_t u).2.2.2.1
    have hmp_none_t : ∀ u, (dAt t u).matchedPort = none ↔ (cfg t).partner u = none := fun u ↦ by
      dsimp only [cfg]
      cases h : (dAt t u).matchedPort with
      | none => simp [portToPartner_none N (out := fun v ↦ (dAt t v).matchedPort) h]
      | some p =>
        simp [portToPartner_some N (out := fun v ↦ (dAt t v).matchedPort) h (hmp_lt_t u p h)]
    set H := eligibleSubgraph G' side k' (cfg t)
    have hH_bip : ∀ u v, H.Adj u v → side u ≠ side v := fun u v huv ↦ hside_bip u v huv.1
    have helig := prEligProtocol_spec N (pr_elig_fit n c_id k) hside_bip hinv_t hsub_t hside_t
      (fun _ ↦ rfl) (fun _ ↦ rfl) hmp_none_t
    set mmOut := MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm
    have hupd := prUpdateProtocol_spec N hB hside_bip hinv_t hsub_t hside_t (fun _ ↦ rfl)
      hmp_lt_t (fun _ ↦ rfl) mmOut (hMM H side hH_bip)
    have hd_succ : dAt (t + 1) =
        (prUpdateProtocol k' B hB).run N (fun u ↦ (dAt t u, mmOut u)) 1 := by
      funext u
      dsimp only [dAt]
      rw [Function.iterate_succ_apply' stepF t d0]
      dsimp only [stepF, prOnePhaseDet, L]
      rw [portSeq_run]
      have h12 : (portSeq (prEligProtocol k' B (pr_elig_fit n c_id k)) 1 (portCarry MM)).run
          N (dAt t) (1 + T_mm) = fun w ↦ (dAt t w, mmOut w) := by
        funext w
        rw [portSeq_run, show (prEligProtocol k' B (pr_elig_fit n c_id k)).run N (dAt t) 1 =
          fun z ↦ (dAt t z, (mkLocalSubgraphInput N uid H z, side z)) from funext helig,
          portCarry_run]
      exact congrFun (congrArg (fun f ↦ (prUpdateProtocol k' B hB).run N f 1) h12) u
    refine ⟨hupd.1, hupd.2.1, ?_⟩
    cases hca : cfg (t + 1); cases hcb : prStep G' side k' (cfg t) (mNew t)
    congr 1
    · funext u
      have h1 : (cfg (t + 1)).label u = (prStep G' side k' (cfg t) (mNew t)).label u := by
        dsimp only [cfg]; rw [hd_succ]; exact (hupd.2.2 u).2.2.2.2.1
      simpa [hca, hcb] using h1
    · funext u
      have h2 : (cfg (t + 1)).partner u = (prStep G' side k' (cfg t) (mNew t)).partner u := by
        dsimp only [cfg]; rw [hd_succ]; exact (hupd.2.2 u).2.2.2.2.2.2
      simpa [hca, hcb] using h2
  have hfin_spec := prFinalizeProtocol_spec N (c_id := c_id) hk hcard hconn hdiam hbip G'
    (dAt T_phases) (fun u ↦ ((htrace T_phases le_rfl).2 u).1)
  have hrun_tot : (pushRelabelDetProtocol n c_id D k T_mm hk MM).run N
      (mkLocalSubgraphInput N uid G') (D' + T_phases * L + T_fin) =
      (prFinalizeProtocol n c_id D k hk).run N (dAt T_phases) T_fin := by
    funext u
    unfold pushRelabelDetProtocol
    dsimp only
    rw [portSeq_run]
    have h12 : (portSeq
        (portMapOutput
          (fun p : LocalSubgraphInput × BFSTreeOutput ↦
            { sub := p.1, bfs := p.2, phase := 0, label := 0, matchedPort := none,
              snap := fun _ ↦ (0, none) })
          (portComapInput (fun x : LocalSubgraphInput ↦ (x, x.uid))
            (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D)))))
        D' (portRepeat L (prOnePhaseDet n c_id k T_mm MM))).run N
        (mkLocalSubgraphInput N uid G') (D' + T_phases * L) = dAt T_phases := by
      funext w
      rw [portSeq_run]
      have hbfs_fn : (portMapOutput
          (fun p : LocalSubgraphInput × BFSTreeOutput ↦
            { sub := p.1, bfs := p.2, phase := 0, label := 0, matchedPort := none,
              snap := fun _ ↦ (0, none) })
          (portComapInput (fun x : LocalSubgraphInput ↦ (x, x.uid))
            (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D))))).run N
          (mkLocalSubgraphInput N uid G') D' = d0 := by
        funext z; rw [portMapOutput_run, portComapInput_run, portCarry_run]; rfl
      rw [hbfs_fn]
      have hinit_id : ∀ deg y, (prOnePhaseDet n c_id k T_mm MM).output
          ((prOnePhaseDet n c_id k T_mm MM).init deg y) = y := fun _ _ ↦ rfl
      exact congrFun (portRepeat_run N (by omega : 0 < L) _ hinit_id T_phases d0) w
    rw [h12]
  dsimp only
  rw [hrun_tot]
  refine ⟨hfin_spec.2 ℓ
    (fun u ↦ by rw [((htrace T_phases le_rfl).2 u).2.1]; exact (hℓ_spec u).2.1)
    (by rw [((htrace T_phases le_rfl).2 ℓ).2.1]; exact (hℓ_spec ℓ).2.2.2.1 rfl)
    (fun u hu ↦ by
      rw [((htrace T_phases le_rfl).2 u).2.1]
      exact (hℓ_spec u).2.2.2.2 hu)
    (fun u v huv ↦ by
      rw [((htrace T_phases le_rfl).2 u).2.1, ((htrace T_phases le_rfl).2 v).2.1]
      exact hside_bip u v huv)
    cfg mNew h0
    (fun t ht ↦ by
      have hs : (fun u ↦ (dAt T_phases u).bfs.side) = side :=
        funext fun u ↦ congrArg BFSTreeOutput.side ((htrace T_phases le_rfl).2 u).2.1
      rw [hs]; exact hstep_all t ht)
    (fun u j ↦ by
      have hj : j.val < k' ^ 3 := j.isLt
      exact ((htrace T_phases le_rfl).2 u).2.2.2.2 (k' + j.val) (by omega)),
    hfin_spec.1.2⟩

end Papers.arxiv_2011_10014
