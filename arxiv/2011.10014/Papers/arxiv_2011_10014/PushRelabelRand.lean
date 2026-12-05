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
public import Papers.arxiv_2011_10014.PushRelabel
public import Papers.arxiv_2011_10014.PushRelabelCore

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized Push-Relabel Compiler

Compiles any randomized `O(log n)`-bit `CONGEST` maximal-matching protocol `MM` (succeeding with
failure probability at most `p_fail` on every bipartite subgraph) into a randomized `CONGEST`
`(1 + 2 / (k - 1))`-approximate minimum vertex cover protocol that ALWAYS outputs a valid vertex
cover contained in `G'.verts` (probability-1 validity) and achieves the approximation guarantee
with failure probability at most `(k' + k'^3) * p_fail`.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib Cslib.Distributed.LocalGraph SimpleGraph
open scoped ENNReal

/-! ### Generic PMF Markov-Chain Union Bound & Support Helpers -/

private theorem pmf_toOuterMeasure_bind_le {α β : Type*} (p : PMF α) (f : α → PMF β)
    (A : Set α) (B : Set β) {q : ℝ≥0∞}
    (hf : ∀ a ∈ A, (f a).toOuterMeasure B ≤ q) :
    (p.bind f).toOuterMeasure B ≤ p.toOuterMeasure Aᶜ + q := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  have hle : ∀ a : α, p a * (f a).toOuterMeasure B ≤ Aᶜ.indicator p a + p a * q := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : p a * (f a).toOuterMeasure B ≤ p a * q := by gcongr; exact hf a ha
      exact h1.trans (le_add_left le_rfl)
    · have h1 : p a * (f a).toOuterMeasure B ≤ p a * 1 := by
        gcongr; exact Cslib.Probability.PMF.toOuterMeasure_le_one (f a) B
      rw [mul_one] at h1
      have hind : Aᶜ.indicator p a = p a := Set.indicator_of_mem ha p
      rw [hind]
      exact h1.trans (le_add_right le_rfl)
  calc ∑' a, p a * (f a).toOuterMeasure B
      ≤ ∑' a, (Aᶜ.indicator p a + p a * q) := tsum_le_tsum hle
    _ = (∑' a, Aᶜ.indicator p a) + ∑' a, p a * q :=
        Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
    _ = p.toOuterMeasure Aᶜ + (∑' a, p a) * q := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ = p.toOuterMeasure Aᶜ + q := by rw [p.tsum_coe, one_mul]

private theorem pmfIter_toOuterMeasure_compl_le {α : Type*} (K : α → PMF α)
    (Good : ℕ → α → Prop) {q : ℝ≥0∞} {x : α} (h0 : Good 0 x)
    (hstep : ∀ t a, Good t a → (K a).toOuterMeasure {b | ¬ Good (t + 1) b} ≤ q)
    (m : ℕ) :
    (RandPortProtocol.pmfIter K m x).toOuterMeasure {b | ¬ Good m b} ≤ (m : ℝ≥0∞) * q := by
  induction m with
  | zero =>
    simp only [RandPortProtocol.pmfIter_zero, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_pure_apply]
    have hx : x ∉ ({b | ¬ Good 0 b} : Set α) := fun h ↦ h h0
    simp [hx]
  | succ m ih =>
    rw [RandPortProtocol.pmfIter_succ]
    have h1 := pmf_toOuterMeasure_bind_le (RandPortProtocol.pmfIter K m x) K
      {a | Good m a} {b | ¬ Good (m + 1) b} (fun a ha ↦ hstep m a ha)
    have hcompl : ({a | Good m a} : Set α)ᶜ = {a | ¬ Good m a} := rfl
    rw [hcompl] at h1
    calc ((RandPortProtocol.pmfIter K m x).bind K).toOuterMeasure {b | ¬ Good (m + 1) b}
        ≤ (RandPortProtocol.pmfIter K m x).toOuterMeasure {a | ¬ Good m a} + q := h1
      _ ≤ (m : ℝ≥0∞) * q + q := add_le_add ih le_rfl
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * q := by push_cast; ring

private theorem pmfIter_support_invariant {α : Type*} (K : α → PMF α)
    (Inv : α → Prop) {x : α} (h0 : Inv x)
    (hstep : ∀ a, Inv a → ∀ b ∈ (K a).support, Inv b)
    (m : ℕ) :
    ∀ b ∈ (RandPortProtocol.pmfIter K m x).support, Inv b := by
  induction m with
  | zero =>
    intro b hb
    rw [RandPortProtocol.pmfIter_zero, PMF.mem_support_pure_iff] at hb
    exact hb ▸ h0
  | succ m ih =>
    intro b hb
    rw [RandPortProtocol.pmfIter_succ, PMF.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hba⟩ := hb
    exact hstep a (ih a ha) b hba

/-! ### Randomized Push-Relabel Protocol Construction -/

/-- Single randomized push-relabel phase built from a randomized maximal-matching protocol `MM`
of duration `T_mm`. -/
def prOnePhaseRand (n c_id k T_mm : ℕ) {S_mm R_mm : Type}
    (MM : RandCongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool)
      S_mm R_mm (Option ℕ)) :=
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let hB := pr_bandwidth_pos n c_id
  have : NeZero (2 ^ B) := ⟨Nat.ne_of_gt (Nat.two_pow_pos B)⟩
  RandPortProtocol.seq
    (RandPortProtocol.seq
      (RandPortProtocol.ofDet (prEligProtocol k' B (pr_elig_fit n c_id k)))
      1 (RandPortProtocol.carry MM))
    (1 + T_mm) (RandPortProtocol.ofDet (prUpdateProtocol k' B hB))

/-- Randomized push-relabel protocol compiling any randomized bipartite maximal-matching
subroutine `MM` (`T_mm` rounds) into a `(1 + 2 / (k - 1))`-approximate MVC protocol on `G'`. -/
def pushRelabelRandProtocol (n c_id D k T_mm : ℕ) (hk : 2 ≤ k) {S_mm R_mm : Type}
    (MM : RandCongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool)
      S_mm R_mm (Option ℕ)) :=
  let D' := min D n
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let T_phases := k' + k' ^ 3
  have : NeZero (2 ^ B) := ⟨Nat.ne_of_gt (Nat.two_pow_pos B)⟩
  let stBFS :=
    RandPortProtocol.ofDet
      (portMapOutput
        (fun p : LocalSubgraphInput × BFSTreeOutput ↦
          { sub := p.1, bfs := p.2, phase := 0, label := 0, matchedPort := none,
            snap := fun _ ↦ (0, none) })
        (portComapInput (fun x : LocalSubgraphInput ↦ (x, x.uid))
          (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D)))))
  let phaseLoop := RandPortProtocol.repeatLoop (1 + T_mm + 1) (prOnePhaseRand n c_id k T_mm MM)
  RandPortProtocol.seq
    (RandPortProtocol.seq stBFS D' phaseLoop)
    (D' + T_phases * (1 + T_mm + 1))
    (RandPortProtocol.ofDet (prFinalizeProtocol n c_id D k hk))

/-- Every run of `prUpdateProtocol` preserves `(d u).sub` deterministically (for any `newM`). -/
private theorem prUpdateProtocol_sub_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {k' B : ℕ} (hB : 1 ≤ B) (d : V → PRPhaseData)
    (newM : V → Option ℕ) (u : V) :
    ((prUpdateProtocol k' B hB).run N (fun w ↦ (d w, newM w)) 1 u).sub = (d u).sub :=
  prUpdateProtocol_run_sub N hB d newM u

/-- **Randomized Push-Relabel Theorem**: given any randomized `O(log n)`-bit CONGEST
maximal-matching protocol `MM` running in `T_mm` rounds on bipartite subgraphs `H` of `G` with
failure probability at most `p_fail`, `pushRelabelRandProtocol` ALWAYS outputs a valid vertex cover
contained in `G'.verts`, and outputs a `(1 + 2 / (k - 1))`-approximate minimum vertex cover with
failure probability at most `(k' + k'^3) * p_fail`. -/
theorem pushRelabelRand_spec {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {n c_id D k T_mm : ℕ} (hk : 2 ≤ k) {S_mm R_mm : Type} [Finite R_mm]
    (MM : RandCongestProtocol (diameterApproxBandwidth n c_id) (LocalSubgraphInput × Bool)
      S_mm R_mm (Option ℕ))
    {p_fail : ℝ≥0∞}
    (hcard : Fintype.card V ≤ n) (hconn : G.Connected) (hdiam : G.diam ≤ D)
    (hbip : G.IsBipartite) {uid : V → ℕ} (huid_inj : Function.Injective uid)
    (huid_lt : ∀ u, uid u < (n + 2) ^ c_id)
    (hMM : ∀ (H : G.Subgraph) (side : V → Bool), (∀ u v, H.Adj u v → side u ≠ side v) →
      (ProbComp.eval
        (MM.run N (fun u ↦ (mkLocalSubgraphInput N uid H u, side u)) T_mm)).toOuterMeasure
        {out | ¬ IsMaximalPortMatching N H out} ≤ p_fail)
    (G' : G.Subgraph) :
    let D' := min D n
    let k' := min k (n + 2)
    let T_tot := D' + (k' + k' ^ 3) * (1 + T_mm + 1) +
      ((D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1)
    let x := mkLocalSubgraphInput N uid G'
    let μ := ProbComp.eval ((pushRelabelRandProtocol n c_id D k T_mm hk MM).run N x T_tot)
    (∀ out ∈ μ.support,
      let C : Finset V := Finset.univ.filter fun u ↦ out u = true
      G'.spanningCoe.IsVertexCover (C : Set V) ∧ ∀ u ∈ C, u ∈ G'.verts) ∧
    μ.toOuterMeasure
      {out | ¬ IsApproxMVC G'.spanningCoe (1 + 2 / ((k - 1 : ℕ) : ℝ))
        (Finset.univ.filter fun u ↦ out u = true)} ≤
      ((k' + k' ^ 3 : ℕ) : ℝ≥0∞) * p_fail := by
  classical
  let D' := min D n
  let k' := min k (n + 2)
  let B := diameterApproxBandwidth n c_id
  let L := 1 + T_mm + 1
  let T_phases := k' + k' ^ 3
  let T_fin := (D' + k' ^ 3) + D' + (D' + (k' - 1)) + D' + 1
  have hB : 1 ≤ B := pr_bandwidth_pos n c_id
  have : NeZero (2 ^ B) := ⟨Nat.ne_of_gt (Nat.two_pow_pos B)⟩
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
  -- Unfold full protocol distribution as `pmfIter` followed by deterministic `prFinalizeProtocol`.
  let K : (V → PRPhaseData) → PMF (V → PRPhaseData) :=
    fun y ↦ ProbComp.eval ((prOnePhaseRand n c_id k T_mm MM).run N y L)
  have hK_eq : ∀ y : V → PRPhaseData,
      K y = (ProbComp.eval (MM.run N
        (fun u ↦ ((prEligProtocol k' B (pr_elig_fit n c_id k)).run N y 1 u).2) T_mm)).map
        (fun mmOut ↦ (prUpdateProtocol k' B hB).run N (fun u ↦ (y u, mmOut u)) 1) := by
    intro y
    dsimp only [K, prOnePhaseRand, L]
    rw [RandPortProtocol.eval_seq_run, RandPortProtocol.eval_seq_run,
      RandPortProtocol.eval_ofDet_run, PMF.pure_bind, RandPortProtocol.eval_carry_run]
    rw [PMF.bind_map, PMF.map]
    congr 1; funext mmOut
    dsimp only [Function.comp_apply]
    rw [RandPortProtocol.eval_ofDet_run]
    rfl
  have hμ_eq : ProbComp.eval ((pushRelabelRandProtocol n c_id D k T_mm hk MM).run N
      (mkLocalSubgraphInput N uid G') (D' + T_phases * L + T_fin)) =
      (RandPortProtocol.pmfIter K T_phases d0).map
        (fun d ↦ (prFinalizeProtocol n c_id D k hk).run N d T_fin) := by
    unfold pushRelabelRandProtocol
    dsimp only
    rw [RandPortProtocol.eval_seq_run, RandPortProtocol.eval_seq_run,
      RandPortProtocol.eval_ofDet_run, PMF.pure_bind]
    have hbfs_fn : (portMapOutput
        (fun p : LocalSubgraphInput × BFSTreeOutput ↦
          { sub := p.1, bfs := p.2, phase := 0, label := 0, matchedPort := none,
            snap := fun _ ↦ (0, none) })
        (portComapInput (fun x : LocalSubgraphInput ↦ (x, x.uid))
          (portCarry (bfsTreeProtocol ((n + 2) ^ c_id) D' B (pr_bfs_fit n c_id D))))).run N
        (mkLocalSubgraphInput N uid G') D' = d0 := by
      funext z; rw [portMapOutput_run, portComapInput_run, portCarry_run]; rfl
    rw [hbfs_fn]
    have hinit_id : ∀ deg y, (prOnePhaseRand n c_id k T_mm MM).output
        ((prOnePhaseRand n c_id k T_mm MM).init deg y) = y := fun _ _ ↦ rfl
    rw [RandPortProtocol.eval_repeatLoop_run N (by omega : 0 < L) _ hinit_id d0 T_phases]
    have hfin : (fun d : V → PRPhaseData ↦
        ProbComp.eval ((RandPortProtocol.ofDet (prFinalizeProtocol n c_id D k hk)).run N d T_fin)) =
        (fun d ↦ PMF.pure ((prFinalizeProtocol n c_id D k hk).run N d T_fin)) := by
      funext d; exact RandPortProtocol.eval_ofDet_run N _ d T_fin
    rw [hfin]
    rfl
  -- Part 1: probability-1 validity (every `d` in `pmfIter` support preserves `.sub`).
  have hsub_inv : ∀ d ∈ (RandPortProtocol.pmfIter K T_phases d0).support,
      ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u := by
    refine pmfIter_support_invariant K (fun d ↦ ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u)
      (fun _ ↦ rfl) (fun y hy d' hd' ↦ ?_) T_phases
    rw [hK_eq y, PMF.mem_support_map_iff] at hd'
    obtain ⟨mmOut, -, rfl⟩ := hd'
    intro u
    exact (prUpdateProtocol_sub_eq N hB y mmOut u).trans (hy u)
  -- Part 2: Markov invariant `Good t d` holds with failure probability `≤ T_phases * p_fail`.
  let Good : ℕ → (V → PRPhaseData) → Prop := fun t d ↦
    ∃ (cfg : ℕ → PRConfig V) (mNew : ℕ → V → Option V),
      cfg 0 = prInit V ∧
      (∀ s < t, ValidPartner (eligibleSubgraph G' side k' (cfg s)) (mNew s) ∧
        (∀ u v, (eligibleSubgraph G' side k' (cfg s)).Adj u v →
          (mNew s u).isSome ∨ (mNew s v).isSome) ∧
        cfg (s + 1) = prStep G' side k' (cfg s) (mNew s)) ∧
      PRInvariant G' side k' (cfg t) ∧
      (∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u ∧
        (d u).bfs = bfsOut u ∧
        (d u).phase = t ∧
        (d u).label = (cfg t).label u ∧
        (∀ p, (d u).matchedPort = some p → p < G.degree u) ∧
        portToPartner N (fun w ↦ (d w).matchedPort) u = (cfg t).partner u ∧
        ∀ s < t, ((d u).snap s).1 = (cfg s).label u ∧
          (((d u).snap s).2 = none ↔ (cfg s).partner u = none))
  have hGood0 : Good 0 d0 := by
    refine ⟨fun _ ↦ prInit V, fun _ _ ↦ none, rfl, fun _ hs ↦ absurd hs (Nat.not_lt_zero _),
      prInit_invariant G' side k', fun u ↦ ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, (fun _ h ↦ nomatch h), rfl,
      fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  have hGoodStep : ∀ t d, Good t d → (K d).toOuterMeasure {d' | ¬ Good (t + 1) d'} ≤ p_fail := by
    intro t d ⟨cfg, mNew, h0, hsteps, hinv, hd⟩
    have hsub_d : ∀ u, (d u).sub = mkLocalSubgraphInput N uid G' u := fun u ↦ (hd u).1
    have hside_d : ∀ u, (d u).bfs.side = side u := fun u ↦ congrArg BFSTreeOutput.side (hd u).2.1
    have hlab_d : ∀ u, (d u).label = (cfg t).label u := fun u ↦ (hd u).2.2.2.1
    have hmp_lt_d : ∀ u p, (d u).matchedPort = some p → p < G.degree u :=
      fun u ↦ (hd u).2.2.2.2.1
    have hmp_d : ∀ u, portToPartner N (fun w ↦ (d w).matchedPort) u = (cfg t).partner u :=
      fun u ↦ (hd u).2.2.2.2.2.1
    have hmp_none_d : ∀ u, (d u).matchedPort = none ↔ (cfg t).partner u = none := fun u ↦ by
      rw [← hmp_d u]
      cases h : (d u).matchedPort
      · simp [portToPartner_none N (out := fun w ↦ (d w).matchedPort) h]
      · simp [portToPartner_some N (out := fun w ↦ (d w).matchedPort) h (hmp_lt_d u _ h)]
    set H := eligibleSubgraph G' side k' (cfg t)
    have hH_bip : ∀ u v, H.Adj u v → side u ≠ side v := fun u v huv ↦ hside_bip u v huv.1
    have helig := prEligProtocol_spec N (pr_elig_fit n c_id k) hside_bip hinv hsub_d hside_d
      hlab_d hmp_d hmp_none_d
    have helig_snd : (fun u ↦ ((prEligProtocol k' B (pr_elig_fit n c_id k)).run N d 1 u).2) =
        fun u ↦ (mkLocalSubgraphInput N uid H u, side u) :=
      funext fun u ↦ congrArg Prod.snd (helig u)
    rw [hK_eq d, helig_snd, PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ (hMM H side hH_bip)
    refine MeasureTheory.OuterMeasure.mono _ fun mmOut hmm ↦ ?_
    intro hmax
    apply hmm
    have hupd := prUpdateProtocol_spec N hB hside_bip hinv hsub_d hside_d hlab_d hmp_lt_d hmp_d
      mmOut hmax
    set mNew' := Function.update mNew t (portToPartner N mmOut)
    set cfg' := Function.update cfg (t + 1) (prStep G' side k' (cfg t) (portToPartner N mmOut))
    have hcfg'_le : ∀ s ≤ t, cfg' s = cfg s := fun s hs ↦
      Function.update_of_ne (by omega) _ cfg
    have hmNew'_lt : ∀ s < t, mNew' s = mNew s := fun s hs ↦
      Function.update_of_ne (by omega) _ mNew
    refine ⟨cfg', mNew', by rw [hcfg'_le 0 (Nat.zero_le t), h0], ?_, ?_, fun u ↦ ?_⟩
    · intro s hs
      by_cases hst : s = t
      · subst hst
        simp only [cfg', mNew', Function.update_self, Function.update_of_ne (by omega : s ≠ s + 1)]
        exact ⟨hupd.1, hupd.2.1, trivial⟩
      · have hs' : s < t := by omega
        rw [hcfg'_le s (by omega), hcfg'_le (s + 1) (by omega), hmNew'_lt s hs']
        exact hsteps s hs'
    · simp only [cfg', Function.update_self]
      exact prStep_invariant hside_bip hinv hupd.1 hupd.2.1
    · obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hupd.2.2 u
      simp only [cfg', Function.update_self]
      refine ⟨hs1.trans (hd u).1, hs2.trans (hd u).2.1, by rw [hs3, (hd u).2.2.1], hs5, hs6, hs7,
        fun s hs ↦ ?_⟩
      rw [hs4, (hd u).2.2.1, Function.update_of_ne (by omega : s ≠ t + 1)]
      by_cases hst : s = t
      · subst hst; simp only [Function.update_self]; exact ⟨hlab_d u, hmp_none_d u⟩
      · rw [Function.update_of_ne hst]
        exact (hd u).2.2.2.2.2.2 s (by omega)
  have hGood_final := pmfIter_toOuterMeasure_compl_le K Good hGood0 hGoodStep T_phases
  -- Assemble Parts 1 & 2 from `hμ_eq`, `hsub_inv`, `hGood_final`, and `prFinalizeProtocol_spec`.
  dsimp only
  rw [hμ_eq]
  refine ⟨?_, ?_⟩
  · intro out hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨d, hd_supp, rfl⟩ := hout
    exact (prFinalizeProtocol_spec N (c_id := c_id) hk hcard hconn hdiam hbip G' d
      (hsub_inv d hd_supp)).1
  · rw [PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ hGood_final
    refine MeasureTheory.OuterMeasure.mono _ fun d hd ↦ ?_
    intro hgood
    apply hd
    obtain ⟨cfg, mNew, h0, hsteps, -, hd_prop⟩ := hgood
    have hfin := prFinalizeProtocol_spec N (c_id := c_id) hk hcard hconn hdiam hbip G' d
      (fun u ↦ (hd_prop u).1)
    have hside_eq : (fun u ↦ (d u).bfs.side) = side :=
      funext fun u ↦ congrArg BFSTreeOutput.side (hd_prop u).2.1
    exact hfin.2 ℓ
      (fun u ↦ by rw [(hd_prop u).2.1]; exact (hℓ_spec u).2.1)
      (by rw [(hd_prop ℓ).2.1]; exact (hℓ_spec ℓ).2.2.2.1 rfl)
      (fun u hu ↦ by rw [(hd_prop u).2.1]; exact (hℓ_spec u).2.2.2.2 hu)
      (fun u v huv ↦ by rw [(hd_prop u).2.1, (hd_prop v).2.1]; exact hside_bip u v huv)
      cfg mNew h0
      (fun t ht ↦ by rw [hside_eq]; exact hsteps t ht)
      (fun u j ↦ by
        have hj : j.val < k' ^ 3 := j.isLt
        exact (hd_prop u).2.2.2.2.2.2 (k' + j.val) (by omega))

end Papers.arxiv_2011_10014
