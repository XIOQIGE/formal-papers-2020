module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Papers.arxiv_2012_02701.DomSequences

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card

/-!
# Section 6: Constant-Round Distributed Domination Protocol

Formalization of the 3-phase constant-round deterministic `LOCAL` broadcast protocol of
Section 6 (`main.tex:868-892`) on `Cslib.Distributed.LocalGraph.BroadcastProtocol`, running in
**10 synchronous broadcast rounds** (3 rounds for Phase 1, 7 rounds for Phases 2–3):

- **Phase 1 (Rounds 1–3)**: learn $N_2[v]$ in 2 rounds, locally decide $v \in D_1$, and mark
  $N[D_1]$ in 1 round (removing $D_1$ from the residual graph $G_{\mathrm{rem}} = G \setminus D_1$).
- **Phase 2 (Rounds 4–10)**: on $G_{\mathrm{rem}}$, learn $N_2[v]$ and compute $\mathcal{P}(v)$
  (Rounds 4–5), gather $(N(w), \mathcal{P}(w))$ across $N_2[v]$ and compute maximal
  $k$-dominating-sequences starting at $v$ (Rounds 6–7), report sequence endpoints $v_s \in D_2$
  across 2 hops (Rounds 8–9), and mark $N[D_2]$ (Round 10).
- **Phase 3 (local output)**: output $D_1 \cup D_2 \cup D_3$, where
  $D_3 = V(G) \setminus N[D_1 \cup D_2]$.

The Case-2 refutation of the Section 6 approximation ratio claim (`main.tex:894-900`) is proved
in `Papers.arxiv_2012_02701.AlgorithmRefutation`.

## Main definitions

- `localDomProtocol`: the 10-round `Cslib.Distributed.LocalGraph.BroadcastProtocol` implementing
  the 3-phase algorithm (`main.tex:872-892`).

## Main results

- `localDomProtocol_isDominatingSet`: for every locally finite simple graph `G` and every node
  labeling `uid : V → ℕ`, the 10-round output of `localDomProtocol k t` is a valid dominating set
  (`G.IsDominatingSet`).
- `localDomProtocol_run_eq`: for every finite simple graph `G` excluding $K_{t,t}$ ($k \ge 1$,
  $t \ge 1$) and injective `uid : V → ℕ`, the 10-round output equals
  $D_1 \cup D_2 \cup \mathrm{phase3Set}(G, D_1 \cup D_2)$ (with $D_2$ computed on
  $G \setminus D_1$).
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph Cslib.Distributed.LocalGraph

section LocalViewHelpers

/-- Local Phase-1 decision from a node's 2-hop ID view `(myId, N1, tbl)`:
returns `true` iff `N1` cannot be covered by at most `k` IDs in `N2 \ {myId}`. -/
private noncomputable def localInD1 (k : ℕ) (view : ℕ × Finset ℕ × Finset (ℕ × Finset ℕ)) : Bool :=
  let myId := view.1
  let tbl := view.2.2
  let N2 : Finset ℕ := tbl.biUnion fun p ↦ insert p.1 p.2
  @decide (¬ ∃ Z : Finset ℕ, Z ⊆ N2.erase myId ∧ Z.card ≤ k ∧
    ∀ p ∈ tbl, p.1 ∈ Z ∨ ∃ z ∈ Z, z ∈ p.2) (Classical.propDecidable _)

/-- IDs in `W` covered by ID `z` according to the 2-hop neighbor table `tbl`. -/
private def idClosedInter (tbl : Finset (ℕ × Finset ℕ)) (z : ℕ) (W : Finset ℕ) : Finset ℕ :=
  (tbl.filter fun p ↦ p.1 ∈ W ∧ (p.1 = z ∨ z ∈ p.2)).image Prod.fst

/-- IDs in `W` remaining uncovered after removing the closed neighborhoods of `L`. -/
private def idUncoveredAfter (tbl : Finset (ℕ × Finset ℕ)) (W : Finset ℕ) (L : List ℕ) :
    Finset ℕ :=
  (tbl.filter fun p ↦ p.1 ∈ W ∧ ∀ z ∈ L, p.1 ≠ z ∧ z ∉ p.2).image Prod.fst

/-- Local ID-level pseudo-cover predicate on `(N1, tbl)`. -/
private def IdIsPseudoCover (k : ℕ) (N1 : Finset ℕ) (tbl : Finset (ℕ × Finset ℕ))
    (L : List ℕ) : Prop :=
  let N2 : Finset ℕ := tbl.biUnion fun p ↦ insert p.1 p.2
  (∀ z ∈ L, z ∈ N2) ∧
  (idUncoveredAfter tbl N1 L).card ≤ paramQ k ∧
  L.length ≤ k ∧
  ∀ (i : ℕ) (hi : i < L.length),
    let Wprev := idUncoveredAfter tbl N1 (L.take i)
    ((k : ℝ)⁻¹ * (Wprev.card : ℝ) ≤ ((idClosedInter tbl (L[i]'hi) Wprev).card : ℝ)) ∧
      paramEll k ≤ (idClosedInter tbl (L[i]'hi) Wprev).card

/-- Local computation of $\mathcal{P}(v)$ (as a `Finset ℕ` of IDs) from `(N1, tbl)`. -/
private noncomputable def localPIds (k : ℕ) (N1 : Finset ℕ) (tbl : Finset (ℕ × Finset ℕ)) :
    Finset ℕ :=
  let N2 : Finset ℕ := tbl.biUnion fun p ↦ insert p.1 p.2
  if paramEll k < N1.card then
    @Finset.filter ℕ (fun z ↦ ∃ L : List ℕ, IdIsPseudoCover k N1 tbl L ∧ z ∈ L)
      (fun _ ↦ Classical.propDecidable _) N2
  else
    ∅

/-- Lookup `N1` for ID `x` in the gathered 2-ball table `ball2`. -/
private def lookupN1 (ball2 : Finset (ℕ × Finset ℕ × Finset ℕ)) (x : ℕ) : Finset ℕ :=
  (ball2.filter fun p ↦ p.1 = x).biUnion fun p ↦ p.2.1

/-- Lookup `P` for ID `x` in the gathered 2-ball table `ball2`. -/
private def lookupP (ball2 : Finset (ℕ × Finset ℕ × Finset ℕ)) (x : ℕ) : Finset ℕ :=
  (ball2.filter fun p ↦ p.1 = x).biUnion fun p ↦ p.2.2

/-- Local ID-level $k$-dominating-sequence predicate on `ball2` (via `IsDomSequenceEq`). -/
private def IdIsDomSeq (k t : ℕ) (myId : ℕ) (ball2 : Finset (ℕ × Finset ℕ × Finset ℕ))
    (L : List ℕ) : Prop :=
  L.Nodup ∧
  (∀ z ∈ L, ∃ p ∈ ball2, p.1 = z) ∧
  ∃ (h0 : 0 < L.length), L[0]'h0 = myId ∧
  (∀ (i : ℕ) (hi : i + 1 < L.length),
    L[i + 1]'hi ∈ lookupP ball2 (L[i]'(Nat.lt_of_succ_lt hi))) ∧
  ∀ i : Fin L.length,
    domSeqBound k t (i.1 + 1) ≤
      ((lookupN1 ball2 myId).filter fun x ↦
        ∀ j : Fin (i.1 + 1), x ∈ lookupN1 ball2 (L[j.1]'(by omega))).card

/-- Local ID-level maximal $k$-dominating-sequence predicate on `ball2`. -/
private def IdIsMaxDomSeq (k t : ℕ) (myId : ℕ) (ball2 : Finset (ℕ × Finset ℕ × Finset ℕ))
    (L : List ℕ) : Prop :=
  IdIsDomSeq k t myId ball2 L ∧ ∀ u : ℕ, ¬ IdIsDomSeq k t myId ball2 (L ++ [u])

/-- Local computation of all endpoints `L.getLast` of maximal $k$-dominating-sequences of `myId`. -/
private noncomputable def localEndsIds (k t : ℕ) (myId : ℕ)
    (ball2 : Finset (ℕ × Finset ℕ × Finset ℕ)) : Finset ℕ :=
  @Finset.filter ℕ (fun u ↦ ∃ L : List ℕ, IdIsMaxDomSeq k t myId ball2 L ∧ L.getLast? = some u)
    (fun _ ↦ Classical.propDecidable _) (ball2.image Prod.fst)

end LocalViewHelpers

section ProtocolDef

/-- Stage 1 (2 rounds): learn `(myId, N1, tbl1)` and decide `(myId, localInD1 k view)`. -/
private noncomputable def stage1Proto (k : ℕ) :
    BroadcastProtocol ℕ (ℕ × Finset ℕ × Finset (ℕ × Finset ℕ)) (ℕ × Finset ℕ) (ℕ × Bool) where
  init id := (id, ∅, ∅)
  send _ s := (s.1, s.2.1)
  recv r s ms :=
    if r = 0 then
      (s.1, (ms.map Prod.fst).toFinset, ∅)
    else
      (s.1, s.2.1, ms.toFinset)
  output s := (s.1, localInD1 k s)

/-- Stage 2 (1 round): broadcast `inD1` to mark `domByD1`. -/
private def stage2Proto :
    BroadcastProtocol (ℕ × Bool) (ℕ × Bool × Bool) Bool (ℕ × Bool × Bool) where
  init p := (p.1, p.2, p.2)
  send _ s := s.2.1
  recv _ s ms := (s.1, s.2.1, s.2.1 || decide (true ∈ ms))
  output s := s

/-- Stage 3 (2 rounds): alive nodes (`!inD1`) learn alive `(N1_alive, tbl_alive)` and compute
`P_ids = localPIds k N1_alive tbl_alive`. -/
private noncomputable def stage3Proto (k : ℕ) :
    BroadcastProtocol
      (ℕ × Bool × Bool)
      (ℕ × Bool × Bool × Finset ℕ × Finset (ℕ × Finset ℕ))
      (ℕ × Bool × Finset ℕ)
      (ℕ × Bool × Bool × Finset ℕ × Finset ℕ) where
  init p := (p.1, p.2.1, p.2.2, ∅, ∅)
  send _ s := (s.1, s.2.1, s.2.2.2.1)
  recv r s ms :=
    let aliveMs := ms.filter fun m ↦ !m.2.1
    if r = 0 then
      (s.1, s.2.1, s.2.2.1, (aliveMs.map Prod.fst).toFinset, ∅)
    else
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, (aliveMs.map fun m ↦ (m.1, m.2.2)).toFinset)
  output s := (s.1, s.2.1, s.2.2.1, s.2.2.2.1, localPIds k s.2.2.2.1 s.2.2.2.2)

/-- Stage 4 (2 rounds): alive nodes gather `(uid w, N1_alive w, P_ids w)` across `N_2[v]` in
$G_{\mathrm{rem}}$ and locally compute `endsIds = localEndsIds k t myId ball2`. -/
private noncomputable def stage4Proto (k t : ℕ) :
    BroadcastProtocol
      (ℕ × Bool × Bool × Finset ℕ × Finset ℕ)
      (ℕ × Bool × Bool × Finset (ℕ × Finset ℕ × Finset ℕ))
      (Bool × Finset (ℕ × Finset ℕ × Finset ℕ))
      (ℕ × Bool × Bool × Finset ℕ) where
  init p := (p.1, p.2.1, p.2.2.1, {(p.1, p.2.2.2.1, p.2.2.2.2)})
  send _ s := (s.2.1, s.2.2.2)
  recv _ s ms :=
    let aliveMs := ms.filter fun m ↦ !m.1
    let gathered := aliveMs.toFinset.biUnion Prod.snd
    (s.1, s.2.1, s.2.2.1, s.2.2.2 ∪ gathered)
  output s := (s.1, s.2.1, s.2.2.1, localEndsIds k t s.1 s.2.2.2)

/-- Stage 5 (2 rounds): alive nodes propagate `endsIds` across 2 hops in $G_{\mathrm{rem}}$ and
decide `inD2 = !inD1 && (myId ∈ rep2)`. -/
private def stage5Proto :
    BroadcastProtocol
      (ℕ × Bool × Bool × Finset ℕ)
      (ℕ × Bool × Bool × Finset ℕ)
      (Bool × Finset ℕ)
      (ℕ × Bool × Bool × Bool) where
  init p := p
  send _ s := (s.2.1, s.2.2.2)
  recv _ s ms :=
    let aliveMs := ms.filter fun m ↦ !m.1
    let gathered := aliveMs.toFinset.biUnion Prod.snd
    (s.1, s.2.1, s.2.2.1, s.2.2.2 ∪ gathered)
  output s := (s.1, s.2.1, s.2.2.1, !s.2.1 && decide (s.1 ∈ s.2.2.2))

/-- Stage 6 (1 round): broadcast `inD2` to mark `domByD2`, then output
`inD1 || inD2 || !(domByD1 || domByD2)`. -/
private def stage6Proto :
    BroadcastProtocol (ℕ × Bool × Bool × Bool) (ℕ × Bool × Bool × Bool × Bool) Bool Bool where
  init p := (p.1, p.2.1, p.2.2.1, p.2.2.2, p.2.2.2)
  send _ s := s.2.2.2.1
  recv _ s ms := (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.1 || decide (true ∈ ms))
  output s := s.2.1 || s.2.2.2.1 || !(s.2.2.1 || s.2.2.2.2)

/-- The 10-round deterministic `LOCAL` broadcast protocol (`main.tex:868-892`) built by sequential
composition (`BroadcastProtocol.seq`) of the 6 stages (2 + 1 + 2 + 2 + 2 + 1 = 10 rounds). -/
noncomputable def localDomProtocol (k t : ℕ) :=
  ((((((stage1Proto k).seq 2 stage2Proto).seq 3 (stage3Proto k)).seq 5
    (stage4Proto k t)).seq 7 stage5Proto).seq 9 stage6Proto)

end ProtocolDef

section StageInvariants

variable {V : Type*}

private lemma multiset_map_val_toFinset {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (s.val.map f).toFinset = s.image f := by
  ext b
  simp [Multiset.mem_toFinset, Finset.mem_image]

private lemma seq_run_fun {α σ₁ μ₁ β σ₂ μ₂ γ : Type*}
    (A : BroadcastProtocol α σ₁ μ₁ β) (t : ℕ) (B : BroadcastProtocol β σ₂ μ₂ γ)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → α) (r : ℕ) :
    (A.seq t B).run G x (t + r) = B.run G (A.run G x t) r :=
  funext fun _ ↦ by rw [BroadcastProtocol.seq_run]

private lemma stage6Proto_run_one (G : SimpleGraph V) [G.LocallyFinite]
    (inp : V → ℕ × Bool × Bool × Bool) (u : V) :
    stage6Proto.run G inp 1 u =
      ((inp u).2.1 || (inp u).2.2.2 ||
        !((inp u).2.2.1 || ((inp u).2.2.2 ||
          decide (∃ w ∈ G.neighborFinset u, (inp w).2.2.2 = true)))) := by
  simp only [BroadcastProtocol.run, BroadcastProtocol.state_succ, BroadcastProtocol.state_zero,
    stage6Proto, Multiset.mem_map, Finset.mem_val]

/-- Unconditional round-10 decomposition of `localDomProtocol`: expresses the final boolean output
in terms of the outputs of Stage 1 (`inD1`) and Stage 5 (`inD2`). -/
private lemma localDomProtocol_run_ten_decomp (G : SimpleGraph V) [G.LocallyFinite]
    (k t : ℕ) (uid : V → ℕ) (u : V) :
    let out1 := (stage1Proto k).run G uid 2
    let out2 := stage2Proto.run G out1 1
    let out3 := (stage3Proto k).run G out2 2
    let out4 := (stage4Proto k t).run G out3 2
    let out5 := stage5Proto.run G out4 2
    (localDomProtocol k t).run G uid 10 u =
      ((out5 u).2.1 || (out5 u).2.2.2 ||
        !((out5 u).2.2.1 || ((out5 u).2.2.2 ||
          decide (∃ w ∈ G.neighborFinset u, (out5 w).2.2.2 = true)))) := by
  dsimp only [localDomProtocol]
  rw [show (10 : ℕ) = 9 + 1 from rfl, BroadcastProtocol.seq_run]
  rw [show (9 : ℕ) = 7 + 2 from rfl, seq_run_fun]
  rw [show (7 : ℕ) = 5 + 2 from rfl, seq_run_fun]
  rw [show (5 : ℕ) = 3 + 2 from rfl, seq_run_fun]
  rw [show (3 : ℕ) = 2 + 1 from rfl, seq_run_fun]
  exact stage6Proto_run_one G _ u

private lemma stage1Proto_fst (G : SimpleGraph V) [G.LocallyFinite]
    (k : ℕ) (uid : V → ℕ) (u : V) : ((stage1Proto k).run G uid 2 u).1 = uid u := by
  simp only [BroadcastProtocol.run, BroadcastProtocol.state_succ, BroadcastProtocol.state_zero,
    stage1Proto, Nat.one_ne_zero, ↓reduceIte]

private lemma stage2Proto_spec (G : SimpleGraph V) [G.LocallyFinite]
    (inp : V → ℕ × Bool) (u : V) :
    (stage2Proto.run G inp 1 u).1 = (inp u).1 ∧
    (stage2Proto.run G inp 1 u).2.1 = (inp u).2 ∧
    ((stage2Proto.run G inp 1 u).2.2 = true ↔
      (inp u).2 = true ∨ ∃ w ∈ G.neighborFinset u, (inp w).2 = true) := by
  simp only [BroadcastProtocol.run, BroadcastProtocol.state_succ, BroadcastProtocol.state_zero,
    stage2Proto, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_map, Finset.mem_val, and_self]

private lemma stage3Proto_state_preserves (G : SimpleGraph V) [G.LocallyFinite]
    (k : ℕ) (inp : V → ℕ × Bool × Bool) (r : ℕ) (u : V) :
    ((stage3Proto k).state G inp r u).1 = (inp u).1 ∧
    ((stage3Proto k).state G inp r u).2.1 = (inp u).2.1 ∧
    ((stage3Proto k).state G inp r u).2.2.1 = (inp u).2.2 := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih =>
    simp only [BroadcastProtocol.state_succ, stage3Proto]
    split_ifs <;> exact ih

private lemma stage4Proto_state_preserves (G : SimpleGraph V) [G.LocallyFinite]
    (k t : ℕ) (inp : V → ℕ × Bool × Bool × Finset ℕ × Finset ℕ) (r : ℕ) (u : V) :
    ((stage4Proto k t).state G inp r u).1 = (inp u).1 ∧
    ((stage4Proto k t).state G inp r u).2.1 = (inp u).2.1 ∧
    ((stage4Proto k t).state G inp r u).2.2.1 = (inp u).2.2.1 := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih => exact ih

private lemma stage5Proto_state_preserves (G : SimpleGraph V) [G.LocallyFinite]
    (inp : V → ℕ × Bool × Bool × Finset ℕ) (r : ℕ) (u : V) :
    (stage5Proto.state G inp r u).1 = (inp u).1 ∧
    (stage5Proto.state G inp r u).2.1 = (inp u).2.1 ∧
    (stage5Proto.state G inp r u).2.2.1 = (inp u).2.2.1 := by
  induction r with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ r ih => exact ih

private lemma stage4Proto_state_succ (G : SimpleGraph V) [G.LocallyFinite]
    (k t : ℕ) (inp : V → ℕ × Bool × Bool × Finset ℕ × Finset ℕ) (r : ℕ) (u : V) :
    ((stage4Proto k t).state G inp (r + 1) u).2.2.2 =
      ((stage4Proto k t).state G inp r u).2.2.2 ∪
        (((G.neighborFinset u).val.map fun w ↦
          (((stage4Proto k t).state G inp r w).2.1,
            ((stage4Proto k t).state G inp r w).2.2.2)).filter
              fun m ↦ !m.1).toFinset.biUnion Prod.snd := rfl

private lemma stage5Proto_state_succ (G : SimpleGraph V) [G.LocallyFinite]
    (inp : V → ℕ × Bool × Bool × Finset ℕ) (r : ℕ) (u : V) :
    (stage5Proto.state G inp (r + 1) u).2.2.2 =
      (stage5Proto.state G inp r u).2.2.2 ∪
        (((G.neighborFinset u).val.map fun w ↦
          ((stage5Proto.state G inp r w).2.1,
            (stage5Proto.state G inp r w).2.2.2)).filter
              fun m ↦ !m.1).toFinset.biUnion Prod.snd := rfl

/-- Every intermediate stage preserves `(myId, inD1, domByD1)`. -/
private lemma stages_preserve_phase1 (G : SimpleGraph V) [G.LocallyFinite]
    (k t : ℕ) (uid : V → ℕ) (u : V) :
    let out1 := (stage1Proto k).run G uid 2
    let out2 := stage2Proto.run G out1 1
    let out3 := (stage3Proto k).run G out2 2
    let out4 := (stage4Proto k t).run G out3 2
    let out5 := stage5Proto.run G out4 2
    (out1 u).1 = uid u ∧
    (out2 u).1 = uid u ∧
    (out2 u).2.1 = (out1 u).2 ∧
    ((out2 u).2.2 = true ↔
      (out1 u).2 = true ∨ ∃ w ∈ G.neighborFinset u, (out1 w).2 = true) ∧
    (out3 u).1 = uid u ∧ (out3 u).2.1 = (out1 u).2 ∧ (out3 u).2.2.1 = (out2 u).2.2 ∧
    (out4 u).1 = uid u ∧ (out4 u).2.1 = (out1 u).2 ∧ (out4 u).2.2.1 = (out2 u).2.2 ∧
    (out5 u).1 = uid u ∧ (out5 u).2.1 = (out1 u).2 ∧ (out5 u).2.2.1 = (out2 u).2.2 := by
  intro out1 out2 out3 out4 out5
  have h1 := stage1Proto_fst G k uid u
  have h2 := stage2Proto_spec G out1 u
  have h3 := stage3Proto_state_preserves G k out2 2 u
  have h4 := stage4Proto_state_preserves G k t out3 2 u
  have h5 := stage5Proto_state_preserves G out4 2 u
  refine ⟨h1, h2.1.trans h1, h2.2.1, h2.2.2,
    h3.1.trans (h2.1.trans h1), h3.2.1.trans h2.2.1, h3.2.2,
    h4.1.trans (h3.1.trans (h2.1.trans h1)), h4.2.1.trans (h3.2.1.trans h2.2.1),
    h4.2.2.trans h3.2.2,
    h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1))),
    h5.2.1.trans (h4.2.1.trans (h3.2.1.trans h2.2.1)),
    h5.2.2.trans (h4.2.2.trans h3.2.2)⟩

/-- **Dominating-set soundness (`main.tex:890-891`)**: for every locally finite simple graph `G`
and every labeling `uid : V → ℕ`, the 10-round output of `localDomProtocol k t` is always a valid
dominating set of `G`. -/
theorem localDomProtocol_isDominatingSet (G : SimpleGraph V) [G.LocallyFinite]
    (k t : ℕ) (uid : V → ℕ) :
    G.IsDominatingSet {u : V | (localDomProtocol k t).run G uid 10 u = true} := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro u
  by_cases hu : (localDomProtocol k t).run G uid 10 u = true
  · exact Or.inl hu
  · right
    have hdec := localDomProtocol_run_ten_decomp G k t uid u
    have hpres := stages_preserve_phase1 G k t uid u
    let out1 := (stage1Proto k).run G uid 2
    let out2 := stage2Proto.run G out1 1
    let out3 := (stage3Proto k).run G out2 2
    let out4 := (stage4Proto k t).run G out3 2
    let out5 := stage5Proto.run G out4 2
    change (localDomProtocol k t).run G uid 10 u =
      ((out5 u).2.1 || (out5 u).2.2.2 ||
        !((out5 u).2.2.1 || ((out5 u).2.2.2 ||
          decide (∃ w ∈ G.neighborFinset u, (out5 w).2.2.2 = true)))) at hdec
    have h1f : (out5 u).2.1 ≠ true := fun h ↦ hu (by rw [hdec, h]; simp)
    have h2f : (out5 u).2.2.2 ≠ true := fun h ↦ hu (by rw [hdec, h]; simp)
    have hdom_or : (out5 u).2.2.1 = true ∨
        ∃ w ∈ G.neighborFinset u, (out5 w).2.2.2 = true := by
      by_contra hnot
      push Not at hnot
      have ha : (out5 u).2.2.1 = false := Bool.eq_false_iff.mpr hnot.1
      have hb : (out5 u).2.2.2 = false := Bool.eq_false_iff.mpr h2f
      have hc : decide (∃ w ∈ G.neighborFinset u, (out5 w).2.2.2 = true) = false :=
        decide_eq_false (by push Not; exact hnot.2)
      exact hu (by rw [hdec, ha, hb, hc]; simp)
    rcases hdom_or with hdom1 | ⟨w, hw, hw2⟩
    · rw [hpres.2.2.2.2.2.2.2.2.2.2.2.2] at hdom1
      rcases hpres.2.2.2.1.mp hdom1 with hu1 | ⟨w, hw, hw1⟩
      · exact (h1f (hpres.2.2.2.2.2.2.2.2.2.2.2.1.trans hu1)).elim
      · refine ⟨w, ?_, (G.mem_neighborFinset _ _).mp hw⟩
        have hdec_w := localDomProtocol_run_ten_decomp G k t uid w
        have hpres_w := stages_preserve_phase1 G k t uid w
        change (localDomProtocol k t).run G uid 10 w = true
        rw [hdec_w, hpres_w.2.2.2.2.2.2.2.2.2.2.2.1, hw1]
        simp
    · refine ⟨w, ?_, (G.mem_neighborFinset _ _).mp hw⟩
      have hdec_w := localDomProtocol_run_ten_decomp G k t uid w
      change (localDomProtocol k t).run G uid 10 w = true
      rw [hdec_w, hw2]
      simp

/-- Stage-1 exactness: for injective `uid : V → ℕ`, `((stage1Proto k).run G uid 2 u).2 = true`
iff `u ∈ badDomAllSet G (k : ℝ)`. -/
private lemma stage1Proto_exact [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (k : ℕ) {uid : V → ℕ} (huid : Function.Injective uid) (u : V) :
    ((stage1Proto k).run G uid 2 u).2 = true ↔ u ∈ badDomAllSet G (k : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Evaluate the 2-round state of `stage1Proto k` explicitly.
  have hst1 : ∀ x : V, (stage1Proto k).state G uid 1 x =
      (uid x, (G.neighborFinset x).image uid, ∅) := fun x ↦ by
    simp only [BroadcastProtocol.state_succ, BroadcastProtocol.state_zero, stage1Proto, ↓reduceIte,
      Multiset.map_map, Function.comp_def, multiset_map_val_toFinset]
  have hst2 : (stage1Proto k).state G uid 2 u =
      (uid u, (G.neighborFinset u).image uid,
        (G.neighborFinset u).image fun w ↦ (uid w, (G.neighborFinset w).image uid)) := by
    have hstep : (stage1Proto k).state G uid 2 u =
        (((stage1Proto k).state G uid 1 u).1,
          ((stage1Proto k).state G uid 1 u).2.1,
          ((G.neighborFinset u).val.map fun w ↦
            (((stage1Proto k).state G uid 1 w).1,
              ((stage1Proto k).state G uid 1 w).2.1)).toFinset) := rfl
    rw [hstep]
    simp_rw [hst1]
    exact Prod.ext rfl (Prod.ext rfl (multiset_map_val_toFinset (G.neighborFinset u) fun w ↦
      (uid w, (G.neighborFinset w).image uid)))
  change localInD1 k ((stage1Proto k).state G uid 2 u) = true ↔ _
  rw [hst2, localInD1, @decide_eq_true_eq _ (Classical.propDecidable _), mem_badDomAllSet_iff]
  let tbl : Finset (ℕ × Finset ℕ) :=
    (G.neighborFinset u).image fun w ↦ (uid w, (G.neighborFinset w).image uid)
  let N2 : Finset ℕ := tbl.biUnion fun p ↦ insert p.1 p.2
  have hiff : (∃ Z : Finset ℕ, Z ⊆ N2.erase (uid u) ∧ Z.card ≤ k ∧
        ∀ p ∈ tbl, p.1 ∈ Z ∨ ∃ z ∈ Z, z ∈ p.2) ↔
      (∃ Z : Set V, Z.Finite ∧ u ∉ Z ∧ (Z.ncard : ℝ) ≤ (k : ℝ) ∧
        IsCover G Z (G.neighborSet u)) := by
    constructor
    · rintro ⟨Z, hZsub, hZcard, hZcov⟩
      let Zv : Finset V := Finset.univ.filter fun x ↦ uid x ∈ Z
      refine ⟨(Zv : Set V), Set.toFinite _, ?_, ?_, ?_⟩
      · intro huZ
        have h1 : uid u ∈ Z := (Finset.mem_filter.mp huZ).2
        exact (Finset.mem_erase.mp (hZsub h1)).1 rfl
      · have hinj : Set.InjOn uid (Zv : Set V) := huid.injOn
        have himg_sub : Zv.image uid ⊆ Z := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        have hle : Zv.card ≤ k := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg_sub).trans hZcard
        rw [Set.ncard_coe_finset]
        exact_mod_cast hle
      · rw [isCover_iff]
        intro w hw
        have hw' : w ∈ G.neighborFinset u := (G.mem_neighborFinset _ _).mpr hw
        have hp : (uid w, (G.neighborFinset w).image uid) ∈ tbl :=
          Finset.mem_image.mpr ⟨w, hw', rfl⟩
        rcases hZcov _ hp with hself | ⟨z, hzZ, hzn⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself⟩)
        · rcases Finset.mem_image.mp hzn with ⟨y, hyw, rfl⟩
          refine Or.inr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzZ⟩,
            ((G.mem_neighborFinset _ _).mp hyw).symm⟩
    · rintro ⟨Z, _, huZ, hZcard_real, hZcov⟩
      have hZcard : Z.ncard ≤ k := by exact_mod_cast hZcard_real
      -- Restrict `Z` to vertices whose closed neighborhood hits `G.neighborSet u` (hence in `N2`).
      let Z' : Finset V := Z.toFinset.filter fun y ↦ ∃ w ∈ G.neighborFinset u,
        w = y ∨ G.Adj y w
      refine ⟨Z'.image uid, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp hy
        have hyZ : y ∈ Z := Set.mem_toFinset.mp hy'.1
        obtain ⟨w, hw, hwy⟩ := hy'.2
        refine Finset.mem_erase.mpr ⟨fun h ↦ huZ (huid h.symm ▸ hyZ), ?_⟩
        refine Finset.mem_biUnion.mpr ⟨(uid w, (G.neighborFinset w).image uid),
          Finset.mem_image.mpr ⟨w, hw, rfl⟩, ?_⟩
        rcases hwy with rfl | hadj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hadj.symm, rfl⟩)
      · calc (Z'.image uid).card ≤ Z'.card := Finset.card_image_le
          _ ≤ Z.toFinset.card := Finset.card_filter_le _ _
          _ = Z.ncard := (Set.ncard_eq_toFinset_card' Z).symm
          _ ≤ k := hZcard
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rcases isCover_iff.mp hZcov w ((G.mem_neighborFinset _ _).mp hw) with
          hwZ | ⟨y, hyZ, hyw⟩
        · left
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨Set.mem_toFinset.mpr hwZ, w, hw, Or.inl rfl⟩, rfl⟩
        · right
          refine ⟨uid y, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
            ⟨Set.mem_toFinset.mpr hyZ, w, hw, Or.inr hyw⟩, rfl⟩,
            Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hyw.symm, rfl⟩⟩
  exact not_congr hiff

private noncomputable abbrev stage1Out (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ)
    (uid : V → ℕ) :=
  (stage1Proto k).run G uid 2

private noncomputable abbrev stage2Out (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ)
    (uid : V → ℕ) :=
  stage2Proto.run G (stage1Out G k uid) 1

private noncomputable abbrev stage3Out (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ)
    (uid : V → ℕ) :=
  (stage3Proto k).run G (stage2Out G k uid) 2

private noncomputable abbrev stage4Out (G : SimpleGraph V) [G.LocallyFinite] (k t : ℕ)
    (uid : V → ℕ) :=
  (stage4Proto k t).run G (stage3Out G k uid) 2

private noncomputable abbrev stage5Out (G : SimpleGraph V) [G.LocallyFinite] (k t : ℕ)
    (uid : V → ℕ) :=
  stage5Proto.run G (stage4Out G k t uid) 2

private lemma not_ktt_induce {G : SimpleGraph V} {S : Set V} {t : ℕ}
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G) :
    ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G.induce S := by
  rintro ⟨φ⟩
  exact hKt ⟨⟨⟨fun x ↦ (φ x).1, fun {a b} h ↦ φ.toHom.map_rel h⟩,
    fun a b h ↦ φ.injective (Subtype.ext h)⟩⟩

/-- Stage-3 exactness: on the residual graph $G_{\mathrm{rem}} = G \setminus D_1$, for injective
`uid` and any alive vertex `u`, Stage 3 computes the exact alive neighborhood IDs and the exact
image under `uid` of `pseudoCoverElemsAt Grem k ⟨u, hu⟩`. -/
private lemma stage3Proto_exact [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (k : ℕ) {uid : V → ℕ} (huid : Function.Injective uid)
    (u : V) (hu : u ∉ badDomAllSet G (k : ℝ)) :
    ((stage3Out G k uid u).2.2.2.1 : Set ℕ) =
      (fun w ↦ uid w.1) '' (G.induce {x : V | x ∉ badDomAllSet G (k : ℝ)}).neighborSet ⟨u, hu⟩ ∧
    ((stage3Out G k uid u).2.2.2.2 : Set ℕ) =
      (fun w ↦ uid w.1) ''
        pseudoCoverElemsAt (G.induce {x : V | x ∉ badDomAllSet G (k : ℝ)}) k ⟨u, hu⟩ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let D1 := badDomAllSet G (k : ℝ)
  let Grem := G.induce {x : V | x ∉ D1}
  let out1 := stage1Out G k uid
  let out2 := stage2Out G k uid
  have hinD1 : ∀ x : V, (out1 x).2 = true ↔ x ∈ D1 := stage1Proto_exact G k huid
  have halive_iff : ∀ x : V, (!(out2 x).2.1) = true ↔ x ∉ D1 := fun x ↦ by
    have hpres := stages_preserve_phase1 G k 0 uid x
    change (!(out2 x).2.1) = true ↔ x ∉ D1
    rw [hpres.2.2.1, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (hinD1 x)
  -- Helper: alive neighbors of `x` in `G` correspond 1:1 with `Grem.neighborFinset ⟨x, hx⟩`.
  have hN1_eq : ∀ (x : V) (hx : x ∉ D1),
      ((((G.neighborFinset x).val.map fun w ↦ (uid w, (out2 w).2.1, (∅ : Finset ℕ))).filter
        fun m ↦ !m.2.1).map Prod.fst).toFinset =
      (Grem.neighborFinset ⟨x, hx⟩).image fun w ↦ uid w.1 := by
    intro x hx
    ext a
    simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter, Finset.mem_val,
      Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨⟨w, hwx, rfl⟩, hal⟩, rfl⟩
      exact ⟨w, (halive_iff w).mp hal, hwx, rfl⟩
    · rintro ⟨w, hw, hwx, rfl⟩
      exact ⟨(uid w, (out2 w).2.1, ∅), ⟨⟨w, hwx, rfl⟩, (halive_iff w).mpr hw⟩, rfl⟩
  have hst1 : ∀ (x : V) (hx : x ∉ D1),
      ((stage3Proto k).state G out2 1 x).2.2.2.1 =
        (Grem.neighborFinset ⟨x, hx⟩).image fun w ↦ uid w.1 := fun x hx ↦ by
    simp only [BroadcastProtocol.state_succ, BroadcastProtocol.state_zero, stage3Proto, ↓reduceIte]
    have hpres : ∀ w, (out2 w).1 = uid w := fun w ↦ (stages_preserve_phase1 G k 0 uid w).2.1
    simp_rw [hpres]
    exact hN1_eq x hx
  have hst2_N1 : ((stage3Proto k).state G out2 2 u).2.2.2.1 =
      (Grem.neighborFinset ⟨u, hu⟩).image fun w ↦ uid w.1 := by
    simp only [BroadcastProtocol.state_succ, stage3Proto, Nat.one_ne_zero, ↓reduceIte]
    exact hst1 u hu
  have hst2_tbl : ((stage3Proto k).state G out2 2 u).2.2.2.2 =
      (Grem.neighborFinset ⟨u, hu⟩).image fun w ↦
        (uid w.1, (Grem.neighborFinset w).image fun y ↦ uid y.1) := by
    rw [BroadcastProtocol.state_succ]
    change (((((G.neighborFinset u).val.map fun w ↦
      (((stage3Proto k).state G out2 1 w).1,
        ((stage3Proto k).state G out2 1 w).2.1,
        ((stage3Proto k).state G out2 1 w).2.2.2.1)).filter
          fun m ↦ !m.2.1).map fun m ↦ (m.1, m.2.2)).toFinset) = _
    ext p
    simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter, Finset.mem_val,
      Finset.mem_image, SimpleGraph.mem_neighborFinset, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨⟨w, hwu, rfl⟩, hal⟩, rfl⟩
      have hpres_w := stage3Proto_state_preserves G k out2 1 w
      have hw_id : ((stage3Proto k).state G out2 1 w).1 = uid w :=
        hpres_w.1.trans (stages_preserve_phase1 G k 0 uid w).2.1
      rw [hpres_w.2.1] at hal
      have hw_alive : w ∉ D1 := (halive_iff w).mp hal
      refine ⟨w, hw_alive, hwu, Prod.ext hw_id.symm (hst1 w hw_alive).symm⟩
    · rintro ⟨w, hw_alive, hwu, rfl⟩
      have hpres_w := stage3Proto_state_preserves G k out2 1 w
      have hw_id : ((stage3Proto k).state G out2 1 w).1 = uid w :=
        hpres_w.1.trans (stages_preserve_phase1 G k 0 uid w).2.1
      refine ⟨(((stage3Proto k).state G out2 1 w).1, ((stage3Proto k).state G out2 1 w).2.1,
        ((stage3Proto k).state G out2 1 w).2.2.2.1),
        ⟨⟨w, hwu, rfl⟩, by rw [hpres_w.2.1]; exact (halive_iff w).mpr hw_alive⟩,
        Prod.ext hw_id (hst1 w hw_alive)⟩
  refine ⟨?_, ?_⟩
  · change (((stage3Proto k).state G out2 2 u).2.2.2.1 : Set ℕ) = _
    rw [hst2_N1, Finset.coe_image, SimpleGraph.coe_neighborFinset]
  -- Prove `localPIds k N1 tbl = (pseudoCoverElemsAt Grem k ⟨u, hu⟩).toFinset.image f`.
  change (localPIds k ((stage3Proto k).state G out2 2 u).2.2.2.1
    ((stage3Proto k).state G out2 2 u).2.2.2.2 : Set ℕ) = _
  rw [hst2_N1, hst2_tbl]
  let u' : {x : V // x ∉ D1} := ⟨u, hu⟩
  let f : {x : V // x ∉ D1} → ℕ := fun w ↦ uid w.1
  have hfinj : Function.Injective f := fun a b h ↦ Subtype.ext (huid h)
  let N1 := (Grem.neighborFinset u').image f
  let tbl := (Grem.neighborFinset u').image fun w ↦ (f w, (Grem.neighborFinset w).image f)
  let N2 := tbl.biUnion fun p ↦ insert p.1 p.2
  have hN1_card : N1.card = (Grem.neighborSet u').ncard := by
    rw [Finset.card_image_of_injective _ hfinj, ← Set.ncard_coe_finset, coe_neighborFinset]
  -- Correspondence between `idUncoveredAfter tbl N1 (L.map f)` and `uncoveredAfter`.
  have hunc_eq : ∀ L : List {x : V // x ∉ D1},
      idUncoveredAfter tbl N1 (L.map f) =
        (uncoveredAfter Grem (Grem.neighborSet u') L).toFinset.image f := by
    intro L
    ext a
    simp only [idUncoveredAfter, Finset.mem_image, Finset.mem_filter, Set.mem_toFinset,
      mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, tbl, N1]
    constructor
    · rintro ⟨p, ⟨⟨w, hw, rfl⟩, _, hnot⟩, rfl⟩
      refine ⟨w, ⟨(Grem.mem_neighborFinset _ _).mp hw, ?_⟩, rfl⟩
      rintro (hwL | ⟨z, hzL, hzw⟩)
      · exact (hnot w hwL).1 rfl
      · exact (hnot z hzL).2 (Finset.mem_image.mpr
          ⟨z, (Grem.mem_neighborFinset _ _).mpr hzw.symm, rfl⟩)
    · rintro ⟨w, ⟨hw, hnot⟩, rfl⟩
      have hw' : w ∈ Grem.neighborFinset u' := (Grem.mem_neighborFinset _ _).mpr hw
      refine ⟨(f w, (Grem.neighborFinset w).image f),
        ⟨⟨w, hw', rfl⟩, ⟨w, hw', rfl⟩, fun z hzL ↦ ⟨fun h ↦ hnot (Or.inl (hfinj h ▸ hzL)),
          fun h ↦ ?_⟩⟩, rfl⟩
      rcases Finset.mem_image.mp h with ⟨y, hyw, hyz⟩
      have hyz' : y = z := hfinj hyz
      subst hyz'
      exact hnot (Or.inr ⟨y, hzL, ((Grem.mem_neighborFinset _ _).mp hyw).symm⟩)
  -- Helper: correspondence for `idClosedInter`.
  have hcov_eq : ∀ (z : {x : V // x ∉ D1}) (W : Set {x : V // x ∉ D1}),
      W ⊆ Grem.neighborSet u' →
      idClosedInter tbl (f z) (W.toFinset.image f) =
        (closedNeighborSet Grem z ∩ W).toFinset.image f := by
    intro z W hWsub
    ext a
    simp only [idClosedInter, Finset.mem_image, Finset.mem_filter, Set.mem_toFinset,
      Set.mem_inter_iff, mem_closedNeighborSet, tbl]
    constructor
    · rintro ⟨p, ⟨⟨w, _, rfl⟩, ⟨w', hw'W, hww'⟩, hhit⟩, rfl⟩
      rcases hfinj hww' with rfl
      refine ⟨w', ⟨?_, hw'W⟩, rfl⟩
      rcases hhit with h | h
      · exact Or.inl (hfinj h)
      · rcases Finset.mem_image.mp h with ⟨y, hyw, hyz⟩
        rcases hfinj hyz with rfl
        exact Or.inr ((Grem.mem_neighborFinset _ _).mp hyw).symm
    · rintro ⟨w, ⟨hzw, hwW⟩, rfl⟩
      have hw' : w ∈ Grem.neighborFinset u' :=
        (Grem.mem_neighborFinset _ _).mpr (hWsub hwW)
      refine ⟨(f w, (Grem.neighborFinset w).image f), ⟨⟨w, hw', rfl⟩, ⟨w, hwW, rfl⟩, ?_⟩, rfl⟩
      rcases hzw with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image.mpr
          ⟨z, (Grem.mem_neighborFinset _ _).mpr hadj.symm, rfl⟩)
  -- Every ID in `N2` comes from a unique vertex in `{x // x ∉ D1}`.
  have hN2_range : ∀ a ∈ N2, ∃ z : {x : V // x ∉ D1}, f z = a := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨p, hp, hap⟩
    rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
    rcases Finset.mem_insert.mp hap with rfl | h2
    · exact ⟨w, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
  -- Equivalence of `IdIsPseudoCover` and `IsPseudoCover` along `List.map f`.
  have hpc_iff : ∀ L : List {x : V // x ∉ D1},
      IdIsPseudoCover k N1 tbl (L.map f) ↔
        IsPseudoCover Grem ((k : ℝ)⁻¹) (paramEll k) (paramQ k) k (Grem.neighborSet u') L := by
    intro L
    rw [IdIsPseudoCover, isPseudoCover_iff]
    constructor
    · rintro ⟨_, hrem, hlen, hstep⟩
      rw [hunc_eq, Finset.card_image_of_injective _ hfinj, ← Set.ncard_eq_toFinset_card'] at hrem
      rw [List.length_map] at hlen
      refine ⟨hrem, hlen, fun i hi ↦ ?_⟩
      have hi' : i < (L.map f).length := by rw [List.length_map]; exact hi
      have hs := hstep i hi'
      dsimp only at hs
      have htake : (L.map f).take i = (L.take i).map f := List.map_take.symm
      have hget : (L.map f)[i]'hi' = f (L[i]'hi) := List.getElem_map f
      rw [htake, hget, hunc_eq, hcov_eq _ _ (uncoveredAfter_subset _ _ _),
        Finset.card_image_of_injective _ hfinj, Finset.card_image_of_injective _ hfinj,
        ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at hs
      exact ⟨isAlphaStrong_iff.mpr hs.1, hs.2⟩
    · rintro ⟨hrem, hlen, hstep⟩
      refine ⟨?_, ?_, by rw [List.length_map]; exact hlen, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨z, hzL, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzL
        have hpos : 0 < (closedNeighborSet Grem (L[i]'hi) ∩
            uncoveredAfter Grem (Grem.neighborSet u') (L.take i)).ncard :=
          lt_of_lt_of_le (one_le_paramEll k) (hstep i hi).2
        obtain ⟨w, hzw, hwU⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
        have hwN : w ∈ Grem.neighborFinset u' :=
          (Grem.mem_neighborFinset _ _).mpr (uncoveredAfter_subset _ _ _ hwU)
        refine Finset.mem_biUnion.mpr ⟨(f w, (Grem.neighborFinset w).image f),
          Finset.mem_image.mpr ⟨w, hwN, rfl⟩, ?_⟩
        rcases mem_closedNeighborSet.mp hzw with rfl | hadj
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨L[i]'hi, (Grem.mem_neighborFinset _ _).mpr hadj.symm, rfl⟩)
      · rw [hunc_eq, Finset.card_image_of_injective _ hfinj, ← Set.ncard_eq_toFinset_card']
        exact hrem
      · intro i hi'
        dsimp only
        have hi : i < L.length := by rw [List.length_map] at hi'; exact hi'
        have htake : (L.map f).take i = (L.take i).map f := List.map_take.symm
        have hget : (L.map f)[i]'hi' = f (L[i]'hi) := List.getElem_map f
        rw [htake, hget, hunc_eq, hcov_eq _ _ (uncoveredAfter_subset _ _ _),
          Finset.card_image_of_injective _ hfinj, Finset.card_image_of_injective _ hfinj,
          ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
        exact ⟨isAlphaStrong_iff.mp (hstep i hi).1, (hstep i hi).2⟩
  -- Finish by matching `localPIds` with `f '' pseudoCoverElemsAt Grem k u'`.
  have hfin : localPIds k N1 tbl = (pseudoCoverElemsAt Grem k u').toFinset.image f := by
    dsimp only [localPIds]
    rw [hN1_card]
    split_ifs with hdeg
    · ext a
      simp only [Finset.mem_filter, Finset.mem_image, Set.mem_toFinset, mem_pseudoCoverElemsAt_iff,
        mem_pseudoCoversAt_iff, hdeg, true_and]
      constructor
      · rintro ⟨haN2, L, hLpc, haL⟩
        have hlift : ∀ L' : List ℕ, (∀ b ∈ L', b ∈ N2) →
            ∃ L0 : List {x : V // x ∉ D1}, L0.map f = L' := by
          intro L'
          induction L' with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons b bs ih =>
            intro hall
            obtain ⟨z, rfl⟩ := hN2_range b (hall b (by simp))
            obtain ⟨bs0, rfl⟩ := ih fun c hc ↦ hall c (by simp [hc])
            exact ⟨z :: bs0, rfl⟩
        obtain ⟨L0, rfl⟩ := hlift L hLpc.1
        rcases List.mem_map.mp haL with ⟨z, hzL0, rfl⟩
        exact ⟨z, ⟨L0, (hpc_iff L0).mp hLpc, hzL0⟩, rfl⟩
      · rintro ⟨z, ⟨L0, hL0pc, hzL0⟩, rfl⟩
        have hLpc := (hpc_iff L0).mpr hL0pc
        exact ⟨hLpc.1 (f z) (List.mem_map.mpr ⟨z, hzL0, rfl⟩), L0.map f, hLpc,
          List.mem_map.mpr ⟨z, hzL0, rfl⟩⟩
    · have hemp : pseudoCoverElemsAt Grem k u' = ∅ :=
        pseudoCoverElemsAt_eq_empty_of_le (not_lt.mp hdeg)
      simp only [hemp, Set.toFinset_empty, Finset.image_empty]
  change (localPIds k N1 tbl : Set ℕ) = f '' pseudoCoverElemsAt Grem k u'
  rw [hfin, Finset.coe_image, Set.coe_toFinset]

/-- Every vertex appearing in a `k`-dominating-sequence `L` (of length `≤ t`) in `H` lies within
distance 2 of `v` (`w ∈ ballSet H 2 v`) whenever `1 ≤ k`, `1 ≤ t`, and `L.length ≤ t`. -/
private lemma mem_ballSet_two_of_domSeq {W : Type*} [Finite W] {H : SimpleGraph W} {k t : ℕ}
    {v : W} {L : List W} (hk : 1 ≤ k) (ht : 1 ≤ t) (hlen : L.length ≤ t)
    (hseq : IsDomSequence H k t v L) :
    ∀ w ∈ L, w ∈ ballSet H 2 v := by
  have heq := isDomSequence_iff_isDomSequenceEq.mp hseq
  obtain ⟨_, h0, hv0, _, hcard⟩ := isDomSequenceEq_iff.mp heq
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have hbound : 1 ≤ domSeqBound k t (i + 1) := by
    rw [domSeqBound_eq]
    have h1 : 1 ≤ k ^ (t - (i + 1)) := Nat.one_le_pow _ _ hk
    have h2 : 1 ≤ 2 * t - (i + 1) := by omega
    exact Nat.mul_pos h1 (by omega)
  have hpos : 0 < (⋂ j : Fin (i + 1), H.neighborSet (L[j.1]'(by omega))).ncard :=
    lt_of_lt_of_le hbound (hcard ⟨i, hi⟩)
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  simp only [Set.mem_iInter, mem_neighborSet] at hx
  have hxv : H.Adj v x := by
    have h := hx ⟨0, Nat.zero_lt_succ i⟩
    simpa [hv0] using h
  have hxw : H.Adj x (L[i]'hi) := (hx ⟨i, Nat.lt_succ_self i⟩).symm
  rw [mem_ballSet]
  let p : H.Walk v (L[i]'hi) := .cons hxv (.cons hxw .nil)
  exact (SimpleGraph.edist_le p).trans (by simp [p])

/-- Distance-2 ball characterization on any simple graph. -/
private lemma mem_ballSet_two_iff {W : Type*} (H : SimpleGraph W) (u v : W) :
    v ∈ ballSet H 2 u ↔ v = u ∨ H.Adj u v ∨ ∃ w : W, H.Adj u w ∧ H.Adj w v := by
  rw [mem_ballSet]
  constructor
  · intro hle
    have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ 2 := by
      rw [← hp] at hle
      exact_mod_cast hle
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ huw p1 =>
      cases p1 with
      | nil => exact Or.inr (Or.inl huw)
      | @cons _ z _ hwz p2 =>
        cases p2 with
        | nil => exact Or.inr (Or.inr ⟨w, huw, hwz⟩)
        | cons _ _ => simp at hlen
  · rintro (rfl | huv | ⟨w, huw, hwv⟩)
    · simp
    · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons huv .nil)).trans (by simp)
    · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons huw (.cons hwv .nil))).trans (by simp)

/-- Stage-4 exactness: for alive `v`, membership in `(stage4Out G k t uid v).2.2.2` holds iff
`a = uid w` for the endpoint `w` of a maximal `k`-dominating-sequence starting at `⟨v, hv⟩` in
`Grem = G \ D1`. -/
private lemma stage4Proto_exact [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    {uid : V → ℕ} (huid : Function.Injective uid)
    (v : V) (hv : v ∉ badDomAllSet G (k : ℝ)) (a : ℕ) :
    let Grem := G.induce {x : V | x ∉ badDomAllSet G (k : ℝ)}
    a ∈ (stage4Out G k t uid v).2.2.2 ↔
      ∃ (w : {x : V // x ∉ badDomAllSet G (k : ℝ)})
        (L : List {x : V // x ∉ badDomAllSet G (k : ℝ)})
        (h : IsMaxDomSequence Grem k t ⟨v, hv⟩ L),
        L.getLast (List.ne_nil_of_length_pos h.length_pos) = w ∧ uid w.1 = a := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro Grem
  let D1 := badDomAllSet G (k : ℝ)
  let out3 := stage3Out G k uid
  have hKt_rem : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ Grem := not_ktt_induce hKt
  have hinD1 : ∀ x : V, (stage1Out G k uid x).2 = true ↔ x ∈ D1 := stage1Proto_exact G k huid
  have halive_iff : ∀ x : V, (!(out3 x).2.1) = true ↔ x ∉ D1 := fun x ↦ by
    have hpres := stages_preserve_phase1 G k t uid x
    change (!(out3 x).2.1) = true ↔ x ∉ D1
    rw [hpres.2.2.2.2.2.1, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (hinD1 x)
  let f : {x : V // x ∉ D1} → ℕ := fun w ↦ uid w.1
  have hfinj : Function.Injective f := fun a b h ↦ Subtype.ext (huid h)
  let info : {x : V // x ∉ D1} → ℕ × Finset ℕ × Finset ℕ := fun w ↦
    (f w, (Grem.neighborFinset w).image f, (pseudoCoverElemsAt Grem k w).toFinset.image f)
  -- Stage-4 round-2 state for any alive `v`: `ball2 v` is the exact image of `ballSet Grem 2 v`.
  have hst4_ball2 : ∀ (v : V) (hv : v ∉ D1),
      ((stage4Proto k t).state G out3 2 v).2.2.2 =
        (ballSet Grem 2 ⟨v, hv⟩).toFinset.image info := by
    intro v hv
    have hinit : ∀ (x : V) (hx : x ∉ D1),
        ((stage4Proto k t).state G out3 0 x).2.2.2 = {info ⟨x, hx⟩} := fun x hx ↦ by
      have h3 := stage3Proto_exact G k huid x hx
      have hpres := stages_preserve_phase1 G k t uid x
      have h3_1 : (out3 x).2.2.2.1 = (Grem.neighborFinset ⟨x, hx⟩).image f := by
        rw [← Finset.coe_inj, h3.1, Finset.coe_image, SimpleGraph.coe_neighborFinset]
        rfl
      have h3_2 : (out3 x).2.2.2.2 = (pseudoCoverElemsAt Grem k ⟨x, hx⟩).toFinset.image f := by
        rw [← Finset.coe_inj, h3.2, Finset.coe_image, Set.coe_toFinset]
        rfl
      change {((out3 x).1, (out3 x).2.2.2.1, (out3 x).2.2.2.2)} = {info ⟨x, hx⟩}
      rw [hpres.2.2.2.2.1, h3_1, h3_2]
    have hst1 : ∀ (x : V) (hx : x ∉ D1),
        ∀ p, p ∈ ((stage4Proto k t).state G out3 1 x).2.2.2 ↔
          p = info ⟨x, hx⟩ ∨ ∃ w : {y : V // y ∉ D1}, Grem.Adj ⟨x, hx⟩ w ∧ p = info w := by
      intro x hx p
      rw [stage4Proto_state_succ]
      simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
        Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, hinit x hx,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨m, ⟨⟨w, hxw, rfl⟩, hal⟩, hpm⟩)
        · exact Or.inl rfl
        · have hw : w ∉ D1 := (halive_iff w).mp hal
          rw [hinit w hw, Finset.mem_singleton] at hpm
          exact Or.inr ⟨⟨w, hw⟩, hxw, hpm⟩
      · rintro (rfl | ⟨⟨w, hw⟩, hxw, rfl⟩)
        · exact Or.inl rfl
        · right
          refine ⟨(((stage4Proto k t).state G out3 0 w).2.1,
            ((stage4Proto k t).state G out3 0 w).2.2.2),
            ⟨⟨w, hxw, rfl⟩, (halive_iff w).mpr hw⟩, ?_⟩
          rw [hinit w hw]
          exact Finset.mem_singleton_self _
    ext p
    rw [stage4Proto_state_succ]
    simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
      Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, Finset.mem_image,
      Set.mem_toFinset, mem_ballSet_two_iff]
    constructor
    · rintro (hp1 | ⟨m, ⟨⟨w, hvw, rfl⟩, hal⟩, hpm⟩)
      · rcases (hst1 v hv p).mp hp1 with rfl | ⟨w, hvw, rfl⟩
        · exact ⟨⟨v, hv⟩, Or.inl rfl, rfl⟩
        · exact ⟨w, Or.inr (Or.inl hvw), rfl⟩
      · have hw_d1 := (stage4Proto_state_preserves G k t out3 1 w).2.1
        rw [hw_d1] at hal
        have hw : w ∉ D1 := (halive_iff w).mp hal
        rcases (hst1 w hw p).mp hpm with rfl | ⟨z, hwz, rfl⟩
        · exact ⟨⟨w, hw⟩, Or.inr (Or.inl hvw), rfl⟩
        · exact ⟨z, Or.inr (Or.inr ⟨⟨w, hw⟩, hvw, hwz⟩), rfl⟩
    · rintro ⟨w, (rfl | hvw | ⟨y, hvy, hyw⟩), rfl⟩
      · exact Or.inl ((hst1 v hv _).mpr (Or.inl rfl))
      · exact Or.inl ((hst1 v hv _).mpr (Or.inr ⟨w, hvw, rfl⟩))
      · right
        have hy_d1 := (stage4Proto_state_preserves G k t out3 1 y.1).2.1
        refine ⟨(((stage4Proto k t).state G out3 1 y.1).2.1,
          ((stage4Proto k t).state G out3 1 y.1).2.2.2),
          ⟨⟨y.1, hvy, rfl⟩, by rw [hy_d1]; exact (halive_iff y.1).mpr y.2⟩,
          (hst1 y.1 y.2 _).mpr (Or.inr ⟨w, hyw, rfl⟩)⟩
  let v' : {x : V // x ∉ D1} := ⟨v, hv⟩
  let ball2 := ((stage4Proto k t).state G out3 2 v).2.2.2
  have hball2 : ball2 = (ballSet Grem 2 v').toFinset.image info := hst4_ball2 v hv
  have hv'_id : ((stage4Proto k t).state G out3 2 v).1 = f v' :=
    (stages_preserve_phase1 G k t uid v).2.2.2.2.2.2.2.1
  change a ∈ localEndsIds k t ((stage4Proto k t).state G out3 2 v).1 ball2 ↔ _
  rw [hv'_id]
  -- Lookup lemmas on `ball2` for vertices `w ∈ ballSet Grem 2 v'`.
  have hlookN1 : ∀ w ∈ ballSet Grem 2 v',
      lookupN1 ball2 (f w) = (Grem.neighborFinset w).image f := by
    intro w hw
    ext a
    rw [lookupN1, hball2]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨⟨w', _, rfl⟩, heq⟩, ha⟩
      rcases hfinj heq with rfl
      exact Finset.mem_image.mp ha
    · intro ha
      exact ⟨info w, ⟨⟨w, hw, rfl⟩, rfl⟩, Finset.mem_image.mpr ha⟩
  have hlookP : ∀ w ∈ ballSet Grem 2 v',
      lookupP ball2 (f w) = (pseudoCoverElemsAt Grem k w).toFinset.image f := by
    intro w hw
    ext a
    rw [lookupP, hball2]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨⟨w', _, rfl⟩, heq⟩, ha⟩
      rcases hfinj heq with rfl
      simpa [Set.mem_toFinset] using Finset.mem_image.mp ha
    · intro ha
      exact ⟨info w, ⟨⟨w, hw, rfl⟩, rfl⟩,
        Finset.mem_image.mpr (by simpa [Set.mem_toFinset] using ha)⟩
  -- Helper: filtered common-neighbor set matches `f`-image of `⋂ j ≤ i, Grem.neighborSet L[j]`.
  have hcommon_eq : ∀ (L : List {x : V // x ∉ D1}) (h0 : 0 < L.length),
      L[0]'h0 = v' → (∀ w ∈ L, w ∈ ballSet Grem 2 v') →
      ∀ (i : ℕ) (hi : i < L.length),
        ((lookupN1 ball2 (f v')).filter fun x ↦
          ∀ j : Fin (i + 1), x ∈ lookupN1 ball2 ((L.map f)[j.1]'(by simp; omega))) =
        (⋂ j : Fin (i + 1), Grem.neighborSet (L[j.1]'(by omega))).toFinset.image f := by
    intro L h0 hv0' hmem_ball i hi
    ext a
    rw [hlookN1 v' (by simp)]
    simp only [Finset.mem_filter, Finset.mem_image, Set.mem_toFinset, Set.mem_iInter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨x, _, rfl⟩, hall⟩
      refine ⟨x, fun j ↦ ?_, rfl⟩
      have hj := hall j
      have hget : (L.map f)[j.1]'(by simp; omega) = f (L[j.1]'(by omega)) := List.getElem_map f
      rw [hget, hlookN1 _ (hmem_ball _ (List.getElem_mem _))] at hj
      rcases Finset.mem_image.mp hj with ⟨y, hy, hyx⟩
      rcases hfinj hyx with rfl
      exact (Grem.mem_neighborFinset _ _).mp hy
    · rintro ⟨x, hall, rfl⟩
      refine ⟨⟨x, by simpa [hv0'] using hall ⟨0, Nat.zero_lt_succ _⟩, rfl⟩, fun j ↦ ?_⟩
      have hget : (L.map f)[j.1]'(by simp; omega) = f (L[j.1]'(by omega)) := List.getElem_map f
      rw [hget, hlookN1 _ (hmem_ball _ (List.getElem_mem _))]
      exact Finset.mem_image.mpr
        ⟨x, (Grem.mem_neighborFinset _ _).mpr (hall j), rfl⟩
  -- Equivalence between `IdIsDomSeq` and `IsDomSequence Grem k t v' L`.
  have hdom_iff : ∀ L : List {x : V // x ∉ D1},
      L.length ≤ t →
      (IdIsDomSeq k t (f v') ball2 (L.map f) ↔ IsDomSequence Grem k t v' L) := by
    intro L hlen
    rw [isDomSequence_iff_isDomSequenceEq, IdIsDomSeq, isDomSequenceEq_iff]
    constructor
    · rintro ⟨hnd, hball, h0, hv0, hP, hcard⟩
      have hnd' : L.Nodup := (List.nodup_map_iff hfinj).mp hnd
      have h0' : 0 < L.length := by simpa using h0
      have hv0' : L[0]'h0' = v' := hfinj (by simpa using hv0)
      have hmem_ball : ∀ w ∈ L, w ∈ ballSet Grem 2 v' := by
        intro w hw
        obtain ⟨p, hp, hpf⟩ := hball (f w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
        rw [hball2] at hp
        rcases Finset.mem_image.mp hp with ⟨w', hw', rfl⟩
        exact hfinj hpf ▸ Set.mem_toFinset.mp hw'
      refine ⟨hnd', h0', hv0', ?_, ?_⟩
      · intro i hi
        have hi' : i + 1 < (L.map f).length := by simpa using hi
        have hp := hP i hi'
        have hget0 : (L.map f)[i]'(Nat.lt_of_succ_lt hi') = f (L[i]'(Nat.lt_of_succ_lt hi)) :=
          List.getElem_map f
        have hget1 : (L.map f)[i + 1]'hi' = f (L[i + 1]'hi) := List.getElem_map f
        rw [hget0, hget1, hlookP _ (hmem_ball _ (List.getElem_mem _))] at hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, hzf⟩
        exact hfinj hzf ▸ Set.mem_toFinset.mp hz
      · intro i
        have hc := hcard ⟨i.1, by simp [i.2]⟩
        rw [hcommon_eq L h0' hv0' hmem_ball i.1 i.2,
          Finset.card_image_of_injective _ hfinj, ← Set.ncard_eq_toFinset_card'] at hc
        exact hc
    · rintro ⟨hnd', h0', hv0', hP', hcard'⟩
      have hseq : IsDomSequence Grem k t v' L :=
        isDomSequence_iff_isDomSequenceEq.mpr
          (isDomSequenceEq_iff.mpr ⟨hnd', h0', hv0', hP', hcard'⟩)
      have hmem_ball : ∀ w ∈ L, w ∈ ballSet Grem 2 v' :=
        mem_ballSet_two_of_domSeq hk ht hlen hseq
      refine ⟨(List.nodup_map_iff hfinj).mpr hnd', ?_, by simpa using h0',
        by rw [List.getElem_map f, hv0'], ?_, ?_⟩
      · intro z hz
        rcases List.mem_map.mp hz with ⟨w, hwL, rfl⟩
        exact ⟨info w, hball2 ▸ Finset.mem_image.mpr
          ⟨w, Set.mem_toFinset.mpr (hmem_ball w hwL), rfl⟩, rfl⟩
      · intro i hi'
        have hi : i + 1 < L.length := by simpa using hi'
        have hget0 : (L.map f)[i]'(Nat.lt_of_succ_lt hi') = f (L[i]'(Nat.lt_of_succ_lt hi)) :=
          List.getElem_map f
        have hget1 : (L.map f)[i + 1]'hi' = f (L[i + 1]'hi) := List.getElem_map f
        rw [hget0, hget1, hlookP _ (hmem_ball _ (List.getElem_mem _))]
        exact Finset.mem_image.mpr ⟨L[i + 1]'hi, Set.mem_toFinset.mpr (hP' i hi), rfl⟩
      · intro i
        have hi : i.1 < L.length := by simpa using i.2
        rw [hcommon_eq L h0' hv0' hmem_ball i.1 hi,
          Finset.card_image_of_injective _ hfinj, ← Set.ncard_eq_toFinset_card']
        exact hcard' ⟨i.1, hi⟩
  -- Lift any ID list supported in `ball2` back to `List {x // x ∉ D1}`.
  have hlift_ball2 : ∀ L' : List ℕ, (∀ z ∈ L', ∃ p ∈ ball2, p.1 = z) →
      ∃ L0 : List {x : V // x ∉ D1}, L0.map f = L' := by
    intro L'
    induction L' with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons a as ih =>
      intro hall
      obtain ⟨p, hp, rfl⟩ := hall a (by simp)
      rw [hball2] at hp
      rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
      obtain ⟨as0, rfl⟩ := ih fun b hb ↦ hall b (by simp [hb])
      exact ⟨w :: as0, rfl⟩
  -- Moreover, ANY `IdIsDomSeq` has length `< t`.
  have hid_lt : ∀ L' : List ℕ, IdIsDomSeq k t (f v') ball2 L' → L'.length < t := by
    intro L' hL'
    by_contra hge
    push Not at hge
    have htake_dom : IdIsDomSeq k t (f v') ball2 (L'.take t) := by
      obtain ⟨hnd, hball, h0, hv0, hP, hcard⟩ := hL'
      have hlen_t : (L'.take t).length = t := List.length_take_of_le hge
      refine ⟨hnd.take, fun z hz ↦ hball z (List.mem_of_mem_take hz), by omega,
        by rw [List.getElem_take]; exact hv0, ?_, ?_⟩
      · intro i hi
        have hi' : i + 1 < L'.length := by omega
        simpa [List.getElem_take] using hP i hi'
      · intro i
        have hi' : i.1 < L'.length := by omega
        have hc := hcard ⟨i.1, hi'⟩
        simpa [List.getElem_take] using hc
    obtain ⟨L0, hL0eq⟩ := hlift_ball2 (L'.take t) htake_dom.2.1
    have hL0len : L0.length = t := by
      have := congrArg List.length hL0eq
      rw [List.length_map, List.length_take_of_le hge] at this
      exact this
    have hdom0 : IsDomSequence Grem k t v' L0 :=
      (hdom_iff L0 hL0len.le).mp (hL0eq.symm ▸ htake_dom)
    have hlt0 := domSequence_length_lt hKt_rem hdom0
    omega
  -- Now prove membership equivalence in `localEndsIds`!
  simp only [localEndsIds, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, L', ⟨hL'dom, hL'max⟩, hlast⟩
    have hL'lt := hid_lt L' hL'dom
    obtain ⟨L0, rfl⟩ := hlift_ball2 L' hL'dom.2.1
    have hL0len : L0.length < t := by simpa using hL'lt
    have hdom0 : IsDomSequence Grem k t v' L0 := (hdom_iff L0 hL0len.le).mp hL'dom
    have hmax0 : IsMaxDomSequence Grem k t v' L0 := by
      refine isMaxDomSequence_iff.mpr ⟨hdom0, fun w hdom_ext ↦ ?_⟩
      have hlen_ext : (L0 ++ [w]).length ≤ t := by simp; omega
      exact hL'max (f w)
        (by simpa [List.map_append] using (hdom_iff (L0 ++ [w]) hlen_ext).mpr hdom_ext)
    have hne0 : L0 ≠ [] := List.ne_nil_of_length_pos hmax0.length_pos
    have hfeq : f (L0.getLast hne0) = p.1 := by
      have h1 : (L0.map f).getLast? = some (f (L0.getLast hne0)) := by
        rw [List.getLast?_eq_some_getLast (by simp [hne0]), List.getLast_map]
      exact Option.some.inj (h1.symm.trans hlast)
    exact ⟨L0.getLast hne0, L0, hmax0, rfl, hfeq⟩
  · rintro ⟨w, L0, hmax0, rfl, rfl⟩
    have hdom0 := (isMaxDomSequence_iff.mp hmax0).1
    have hL0lt := domSequence_length_lt hKt_rem hdom0
    have hL'dom : IdIsDomSeq k t (f v') ball2 (L0.map f) := (hdom_iff L0 hL0lt.le).mpr hdom0
    have hL'max : IdIsMaxDomSeq k t (f v') ball2 (L0.map f) := by
      refine ⟨hL'dom, fun u_id hdom_ext ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := hdom_ext.2.1 u_id (by simp)
      rw [hball2] at hp
      rcases Finset.mem_image.mp hp with ⟨u', _, rfl⟩
      have hlen_ext : (L0 ++ [u']).length ≤ t := by simp; omega
      have hdom_u' : IsDomSequence Grem k t v' (L0 ++ [u']) :=
        (hdom_iff (L0 ++ [u']) hlen_ext).mp (by simpa [List.map_append] using hdom_ext)
      exact (isMaxDomSequence_iff.mp hmax0).2 u' hdom_u'
    have hne0 : L0 ≠ [] := List.ne_nil_of_length_pos hmax0.length_pos
    have hlast_mem : L0.getLast hne0 ∈ ballSet Grem 2 v' :=
      mem_ballSet_two_of_domSeq hk ht hL0lt.le hdom0 _ (List.getLast_mem hne0)
    refine ⟨⟨info (L0.getLast hne0),
      hball2 ▸ Finset.mem_image.mpr ⟨_, Set.mem_toFinset.mpr hlast_mem, rfl⟩, rfl⟩,
      L0.map f, hL'max, ?_⟩
    rw [List.getLast?_eq_some_getLast (by simp [hne0]), List.getLast_map]

/-- Generic 2-round alive flooding characterization for `stage5Proto` on an opaque input `inp`. -/
private lemma stage5Proto_run_iff (G : SimpleGraph V) [G.LocallyFinite]
    (inp : V → ℕ × Bool × Bool × Finset ℕ) (D1 : Set V)
    (halive : ∀ x : V, (!(inp x).2.1) = true ↔ x ∉ D1) (u : V) :
    (stage5Proto.run G inp 2 u).2.2.2 = true ↔
      ∃ (hu : u ∉ D1) (v : {y : V // y ∉ D1}),
        v ∈ ballSet (G.induce {y : V | y ∉ D1}) 2 ⟨u, hu⟩ ∧ (inp u).1 ∈ (inp v.1).2.2.2 := by
  let Grem := G.induce {y : V | y ∉ D1}
  have hst5_d1 : (stage5Proto.state G inp 2 u).2.1 = (inp u).2.1 :=
    (stage5Proto_state_preserves G inp 2 u).2.1
  have hst5_id : (stage5Proto.state G inp 2 u).1 = (inp u).1 :=
    (stage5Proto_state_preserves G inp 2 u).1
  change (!(stage5Proto.state G inp 2 u).2.1 &&
    decide ((stage5Proto.state G inp 2 u).1 ∈ (stage5Proto.state G inp 2 u).2.2.2)) = true ↔ _
  rw [hst5_d1, hst5_id, Bool.and_eq_true, decide_eq_true_eq, halive u]
  constructor
  · rintro ⟨hu, hmem⟩
    have hst1_mem : ∀ (x : V) (hx : x ∉ D1),
        (inp u).1 ∈ (stage5Proto.state G inp 1 x).2.2.2 →
          ∃ v : {y : V // y ∉ D1}, (v = ⟨x, hx⟩ ∨ Grem.Adj ⟨x, hx⟩ v) ∧
            (inp u).1 ∈ (inp v.1).2.2.2 := by
      intro x hx h1
      rw [stage5Proto_state_succ] at h1
      simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
        Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset] at h1
      rcases h1 with hself | ⟨m, ⟨⟨w, hxw, rfl⟩, hal⟩, hwm⟩
      · exact ⟨⟨x, hx⟩, Or.inl rfl, hself⟩
      · exact ⟨⟨w, (halive w).mp hal⟩, Or.inr hxw, hwm⟩
    rw [stage5Proto_state_succ] at hmem
    simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
      Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset] at hmem
    rcases hmem with h1 | ⟨m, ⟨⟨w, huw, rfl⟩, hal⟩, hwm⟩
    · obtain ⟨v, hv1, hvmem⟩ := hst1_mem u hu h1
      refine ⟨hu, v, (mem_ballSet_two_iff Grem ⟨u, hu⟩ v).mpr ?_, hvmem⟩
      rcases hv1 with rfl | huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl huv)
    · have hw_d1 := (stage5Proto_state_preserves G inp 1 w).2.1
      rw [hw_d1] at hal
      have hw : w ∉ D1 := (halive w).mp hal
      obtain ⟨v, hv1, hvmem⟩ := hst1_mem w hw hwm
      refine ⟨hu, v, (mem_ballSet_two_iff Grem ⟨u, hu⟩ v).mpr ?_, hvmem⟩
      rcases hv1 with rfl | hwv
      · exact Or.inr (Or.inl huw)
      · exact Or.inr (Or.inr ⟨⟨w, hw⟩, huw, hwv⟩)
  · rintro ⟨hu, v, hv_ball, hvmem⟩
    refine ⟨hu, ?_⟩
    have hst1_in : ∀ (x : V) (hx : x ∉ D1),
        (v = ⟨x, hx⟩ ∨ Grem.Adj ⟨x, hx⟩ v) →
        (inp u).1 ∈ (stage5Proto.state G inp 1 x).2.2.2 := by
      intro x hx hxv
      rw [stage5Proto_state_succ]
      simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
        Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
      rcases hxv with rfl | hxv
      · exact Or.inl hvmem
      · right
        exact ⟨((inp v.1).2.1, (inp v.1).2.2.2),
          ⟨⟨v.1, hxv, rfl⟩, (halive v.1).mpr v.2⟩, hvmem⟩
    rw [stage5Proto_state_succ]
    simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter,
      Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
    rcases (mem_ballSet_two_iff Grem ⟨u, hu⟩ v).mp hv_ball with hv_eq | huv | ⟨w, huw, hwv⟩
    · exact Or.inl (hst1_in u hu (Or.inl hv_eq))
    · exact Or.inl (hst1_in u hu (Or.inr huv))
    · right
      have hw_d1 := (stage5Proto_state_preserves G inp 1 w.1).2.1
      exact ⟨((stage5Proto.state G inp 1 w.1).2.1, (stage5Proto.state G inp 1 w.1).2.2.2),
        ⟨⟨w.1, huw, rfl⟩, by rw [hw_d1]; exact (halive w.1).mpr w.2⟩,
        hst1_in w.1 w.2 (Or.inr hwv)⟩

/-- Stage-5 exactness: on $G_{\mathrm{rem}} = G \setminus D_1$ when `1 ≤ k`, `1 ≤ t`,
`¬ K_{t,t} ⊑ G`, and `uid` is injective, Stage 5 outputs `inD2 u = true` iff `u ∉ D1` and
`⟨u, hu⟩ ∈ phase2Set Grem k t`. -/
private lemma stage5Proto_exact [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    {uid : V → ℕ} (huid : Function.Injective uid) (u : V) :
    (stage5Out G k t uid u).2.2.2 = true ↔
      ∃ hu : u ∉ badDomAllSet G (k : ℝ),
        (⟨u, hu⟩ : {x : V // x ∉ badDomAllSet G (k : ℝ)}) ∈
          phase2Set (G.induce {x : V | x ∉ badDomAllSet G (k : ℝ)}) k t := by
  let D1 := badDomAllSet G (k : ℝ)
  let Grem := G.induce {x : V | x ∉ D1}
  let out4 := stage4Out G k t uid
  have hKt_rem : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ Grem := not_ktt_induce hKt
  have hinD1 : ∀ x : V, (stage1Out G k uid x).2 = true ↔ x ∈ D1 := stage1Proto_exact G k huid
  have halive4_iff : ∀ x : V, (!(out4 x).2.1) = true ↔ x ∉ D1 := fun x ↦ by
    have hpres := stages_preserve_phase1 G k t uid x
    change (!(out4 x).2.1) = true ↔ x ∉ D1
    rw [hpres.2.2.2.2.2.2.2.2.1, Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (hinD1 x)
  have hout4_eq := stage4Proto_exact G hk ht hKt huid
  rw [stage5Proto_run_iff G out4 D1 halive4_iff u]
  have huid_u : (out4 u).1 = uid u := (stages_preserve_phase1 G k t uid u).2.2.2.2.2.2.2.1
  rw [huid_u]
  constructor
  · rintro ⟨hu, v, _, hmem⟩
    obtain ⟨w, L, hmax, hlast, hwf⟩ := (hout4_eq v.1 v.2 (uid u)).mp hmem
    have hwu : w = ⟨u, hu⟩ := Subtype.ext (huid hwf)
    exact ⟨hu, mem_phase2Set_iff.mpr ⟨v, L, hmax, hlast.trans hwu⟩⟩
  · rintro ⟨hu, hmem⟩
    obtain ⟨v, L, hmax, hlast⟩ := mem_phase2Set_iff.mp hmem
    have hdom := (isMaxDomSequence_iff.mp hmax).1
    have hlt := domSequence_length_lt hKt_rem hdom
    have hu_ball : ⟨u, hu⟩ ∈ ballSet Grem 2 v :=
      hlast ▸ mem_ballSet_two_of_domSeq hk ht hlt.le hdom _
        (List.getLast_mem (List.ne_nil_of_length_pos hmax.length_pos))
    have hv_ball : v ∈ ballSet Grem 2 ⟨u, hu⟩ := by
      rw [mem_ballSet, SimpleGraph.edist_comm]
      exact mem_ballSet.mp hu_ball
    exact ⟨hu, v, hv_ball, (hout4_eq v.1 v.2 (uid u)).mpr ⟨⟨u, hu⟩, L, hmax, hlast, rfl⟩⟩

/-- **Exactness of the 10-round `LOCAL` protocol (`main.tex:872-892`)**:
for every finite locally finite simple graph `G` excluding $K_{t,t}$ ($k \ge 1$, $t \ge 1$) and
every injective labeling `uid : V → ℕ`, the 10-round output of `localDomProtocol k t` is
precisely $D_1 \cup D_2 \cup \mathrm{phase3Set}(G, D_1 \cup D_2)$, where
$D_1 = \mathrm{badDomAllSet}(G, k)$ and $D_2$ is `phase2Set` on the residual graph
$G \setminus D_1$. -/
theorem localDomProtocol_run_eq [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    {uid : V → ℕ} (huid : Function.Injective uid) :
    let D1 := badDomAllSet G (k : ℝ)
    let D2 : Set V := Subtype.val '' phase2Set (G.induce {x : V | x ∉ D1}) k t
    {u : V | (localDomProtocol k t).run G uid 10 u = true} =
      D1 ∪ D2 ∪ phase3Set G (D1 ∪ D2) := by
  intro D1 D2
  have h1 := stage1Proto_exact G k huid
  have h5 := stage5Proto_exact G hk ht hKt huid
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_phase3Set_iff, mem_setClosedNeighborSet_iff]
  rw [localDomProtocol_run_ten_decomp G k t uid u]
  have hpres := stages_preserve_phase1 G k t uid u
  have hu1 : ((stage5Proto.run G ((stage4Proto k t).run G ((stage3Proto k).run G
      (stage2Proto.run G ((stage1Proto k).run G uid 2) 1) 2) 2) 2 u).2.1 = true) ↔ u ∈ D1 := by
    rw [hpres.2.2.2.2.2.2.2.2.2.2.2.1, h1 u]
  have hu2 : ∀ x : V, ((stage5Proto.run G ((stage4Proto k t).run G ((stage3Proto k).run G
      (stage2Proto.run G ((stage1Proto k).run G uid 2) 1) 2) 2) 2 x).2.2.2 = true) ↔ x ∈ D2 := by
    intro x
    rw [h5 x]
    constructor
    · rintro ⟨hx, hmem⟩; exact ⟨⟨x, hx⟩, hmem, rfl⟩
    · rintro ⟨⟨y, hy⟩, hmem, rfl⟩; exact ⟨hy, hmem⟩
  have hdom1 : ((stage5Proto.run G ((stage4Proto k t).run G ((stage3Proto k).run G
      (stage2Proto.run G ((stage1Proto k).run G uid 2) 1) 2) 2) 2 u).2.2.1 = true) ↔
      u ∈ D1 ∨ ∃ w, w ∈ D1 ∧ G.Adj w u := by
    rw [hpres.2.2.2.2.2.2.2.2.2.2.2.2, hpres.2.2.2.1, h1 u]
    constructor
    · rintro (h | ⟨w, hw, hw1⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, (h1 w).mp hw1, ((G.mem_neighborFinset _ _).mp hw).symm⟩
    · rintro (h | ⟨w, hwD1, hwu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, (G.mem_neighborFinset _ _).mpr hwu.symm, (h1 w).mpr hwD1⟩
  have hdom2 : ((stage5Proto.run G ((stage4Proto k t).run G ((stage3Proto k).run G
      (stage2Proto.run G ((stage1Proto k).run G uid 2) 1) 2) 2) 2 u).2.2.2 = true ∨
      ∃ w ∈ G.neighborFinset u,
        (stage5Proto.run G ((stage4Proto k t).run G ((stage3Proto k).run G
          (stage2Proto.run G ((stage1Proto k).run G uid 2) 1) 2) 2) 2 w).2.2.2 = true) ↔
      u ∈ D2 ∨ ∃ w, w ∈ D2 ∧ G.Adj w u := by
    rw [hu2 u]
    constructor
    · rintro (h | ⟨w, hw, hw2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, (hu2 w).mp hw2, ((G.mem_neighborFinset _ _).mp hw).symm⟩
    · rintro (h | ⟨w, hwD2, hwu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, (G.mem_neighborFinset _ _).mpr hwu.symm, (hu2 w).mpr hwD2⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
  rw [← not_or, hdom2, hu1, hu2 u, hdom1]
  have hcov : ((u ∈ D1 ∨ u ∈ D2) ∨ ∃ v, (v ∈ D1 ∨ v ∈ D2) ∧ G.Adj v u) ↔
      (u ∈ D1 ∨ ∃ w, w ∈ D1 ∧ G.Adj w u) ∨ (u ∈ D2 ∨ ∃ w, w ∈ D2 ∧ G.Adj w u) := by
    constructor
    · rintro ((h | h) | ⟨w, h | h, hadj⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨w, h, hadj⟩)
      · exact Or.inr (Or.inr ⟨w, h, hadj⟩)
    · rintro ((h | ⟨w, h, hadj⟩) | (h | ⟨w, h, hadj⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨w, Or.inl h, hadj⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨w, Or.inr h, hadj⟩
  rw [hcov]
  simp only [not_or]

end StageInvariants

end Papers.arxiv_2012_02701
