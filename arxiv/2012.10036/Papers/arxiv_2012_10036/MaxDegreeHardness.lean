module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.MaxDegreeGadget
public import Papers.arxiv_2012_10036.ParaNP
public import Papers.arxiv_2012_10036.SubcubicVertexCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2012_10036.SetCoverGadget

/-!
# Theorem 2: Max-Degree Bounded `NP`-Hardness and `para-NP`-Hardness (`arXiv:2012.10036`)

Proves polynomial-time computability of `vcToMaxDegTMCV` and combines `SubcubicVertexCover`
(`Δ ≤ 3`) with `MaxDegreeGadget` (`Δ ≤ 6`) to establish Theorem 2 (`\label{thm:tmcv_para_deg}`,
`main.tex:495-515`):

- `tmcv_maxDegree_le_six_npHard`: TMCV is `NP`-hard on graphs of maximum degree `Δ(G) ≤ 6`.
- `tmcv_paraNPHard_maxDegree`: TMCV is `para-NP`-hard parameterized by `Δ(G)`.
-/

public section

namespace Papers.arxiv_2012_10036

open Cslib.Complexity Turing.MultiTapeTM

section Theorem2

private lemma computableInPolyTime_scVertP' :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertP p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.binary_pair.comp' (h1.prod h2))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scVertQ' :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertQ p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 1)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scVertR' :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertR p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 2)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_undirectedEdges :
    ComputableInPolyTime undirectedEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hbody : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range G.distinctVertices.length).flatMap fun a =>
          ((List.range G.distinctVertices.length).filter fun b =>
            decide (a < b) &&
              G.adjBool (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)).map
            fun b => (a, b))
      encGraph (encList (encPair encUnary encUnary)) := by
    have hV := Graph.computableInPolyTime_distinctVertices
    have hm := (ComputableInPolyTime.length_list encNat).comp' hV
    have hrng := ComputableInPolyTime.range.comp' hm
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun b =>
            decide (p.2 < b) && p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD b 0))
        (encPair encGraph encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrng.comp' (ComputableInPolyTime.fst encGraph encUnary)) ?_
      have hG := (ComputableInPolyTime.fst encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
      have hV' := hV.comp' hG
      have ha := (ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
      have hb := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
      have hVa := ComputableInPolyTime.listGetDWithInput hV' ha 0
      have hVb := ComputableInPolyTime.listGetDWithInput hV' hb 0
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' ha hb)
        (Graph.computableInPolyTime_adjBool.comp' ((hG.prod hVa).prod hVb))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ((ComputableInPolyTime.snd encGraph encUnary).comp'
      (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
      (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary)
  exact hbody.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_maxDegGadgetGraph :
    ComputableInPolyTime maxDegGadgetGraph encGraph encGraph := by
  have hm : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => H.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' Graph.computableInPolyTime_distinctVertices
  have hE := computableInPolyTime_undirectedEdges
  have hn : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => (undirectedEdges H).length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' hE
  have hvP : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range H.distinctVertices.length).flatMap fun i =>
        (List.range 4).map fun t => scVertP i t)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    exact computableInPolyTime_scVertP'.comp'
      (((ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary))
  have hvQ : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range (undirectedEdges H).length).flatMap fun j =>
        (List.range 2).map fun s => scVertQ j s)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 2)) ?_
    exact computableInPolyTime_scVertQ'.comp'
      (((ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary))
  have hvR : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range (undirectedEdges H).length).flatMap fun j =>
        (List.range 4).map fun t => scVertR j t)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    exact computableInPolyTime_scVertR'.comp'
      (((ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary))
  have heP : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range H.distinctVertices.length).flatMap fun i =>
        (List.range 4).flatMap fun s =>
          (List.range 4).flatMap fun t => if s < t then [(scVertP i s, scVertP i t)] else [])
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    have hi : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encGraph encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp'
          (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary))
    have hs : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary).comp'
        (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary)
    have ht : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hs ht)
      (ComputableInPolyTime.cons'
        ((computableInPolyTime_scVertP'.comp' (hi.prod hs)).prod
          (computableInPolyTime_scVertP'.comp' (hi.prod ht)))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => by simp
  have heR : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range (undirectedEdges H).length).flatMap fun j =>
        (List.range 4).flatMap fun s =>
          (List.range 4).flatMap fun t => if s < t then [(scVertR j s, scVertR j t)] else [])
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 4)) ?_
    have hj : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encGraph encUnary).comp'
        ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp'
          (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary))
    have hs : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary).comp'
        (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary)
    have ht : ComputableInPolyTime (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hs ht)
      (ComputableInPolyTime.cons'
        ((computableInPolyTime_scVertR'.comp' (hj.prod hs)).prod
          (computableInPolyTime_scVertR'.comp' (hj.prod ht)))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => by simp
  have heQ : ComputableInPolyTime
      (fun H : Cslib.Complexity.Graph => (List.range (undirectedEdges H).length).flatMap fun j =>
        let e := (undirectedEdges H).getD j (0, 0)
        [(scVertQ j 0, scVertQ j 1), (scVertQ j 0, scVertP e.1 0), (scVertQ j 1, scVertP e.2 0),
         (scVertQ j 0, scVertR j 0), (scVertQ j 1, scVertR j 0)])
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    have hj := ComputableInPolyTime.snd encGraph encUnary
    have he := ComputableInPolyTime.listGetDWithInput
      (hE.comp' (ComputableInPolyTime.fst encGraph encUnary)) hj (0, 0)
    have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp' he
    have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp' he
    have hq0 := computableInPolyTime_scVertQ'.comp' (hj.prod (ComputableInPolyTime.const 0))
    have hq1 := computableInPolyTime_scVertQ'.comp' (hj.prod (ComputableInPolyTime.const 1))
    have hp1 := computableInPolyTime_scVertP'.comp' (he1.prod (ComputableInPolyTime.const 0))
    have hp2 := computableInPolyTime_scVertP'.comp' (he2.prod (ComputableInPolyTime.const 0))
    have hr0 := computableInPolyTime_scVertR'.comp' (hj.prod (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.cons' (hq0.prod hq1)
      (ComputableInPolyTime.cons' (hq0.prod hp1)
        (ComputableInPolyTime.cons' (hq1.prod hp2)
          (ComputableInPolyTime.cons' (hq0.prod hr0)
            (ComputableInPolyTime.cons' (hq1.prod hr0) (ComputableInPolyTime.const [])))))
  have hres := encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hvP hvQ) hvR)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' heP heR) heQ)
  exact hres.of_enc_eq fun _ => rfl

/-- `vcToMaxDegTMCV` is computable in polynomial time. -/
theorem computableInPolyTime_vcToMaxDegTMCV :
    ComputableInPolyTime vcToMaxDegTMCV encVertexCoverInstance encTMCVDecisionInstance := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => (undirectedEdges x.graph).length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
      (computableInPolyTime_undirectedEdges.comp' hG)
  have hmk := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp' hm) hk
  have hn0 := ComputableInPolyTime.unary_beq hn (ComputableInPolyTime.const 0)
  have hcands : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).map fun i => scVertP i 0)
      encVertexCoverInstance (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm)
      (computableInPolyTime_scVertP'.comp'
        ((ComputableInPolyTime.snd encVertexCoverInstance encUnary).prod
          (ComputableInPolyTime.const 0)))
  have hthr : ComputableInPolyTime
      (fun x : VertexCoverInstance => 3 * x.k + 2 * (undirectedEdges x.graph).length)
      encVertexCoverInstance encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hk)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_to_binary.comp' hn))
  have hgad : ComputableInPolyTime (fun x : VertexCoverInstance => maxDegGadget x.graph x.k)
      encVertexCoverInstance encTMCVDecisionInstance :=
    encTMCVDecisionInstance_mk_polyTime
      (encTMCVInstance_mk_polyTime (computableInPolyTime_maxDegGadgetGraph.comp' hG) hcands hk)
      hthr
  have hres := ComputableInPolyTime.ite' hmk (ComputableInPolyTime.const (fixedNoTMCV 3))
    (ComputableInPolyTime.ite' hn0 (ComputableInPolyTime.const (fixedYesTMCV 3)) hgad)
  exact hres.of_enc_eq fun x => by
    apply congrArg encTMCVDecisionInstance
    change (if x.graph.distinctVertices.length < x.k then fixedNoTMCV 3
      else if (undirectedEdges x.graph).length == 0 then fixedYesTMCV 3
      else maxDegGadget x.graph x.k) =
      (if decide (x.graph.distinctVertices.length < x.k) = true then fixedNoTMCV 3
      else if ((undirectedEdges x.graph).length == 0) = true then fixedYesTMCV 3
      else maxDegGadget x.graph x.k)
    simp only [decide_eq_true_eq]

/-- **Theorem 2 (`\label{thm:tmcv_para_deg}`, `main.tex:495-515`) — bounded-degree slice**:
TMCV is `NP`-hard even when restricted to graphs of maximum degree `Δ(G) ≤ 6`. -/
theorem tmcv_maxDegree_le_six_npHard :
    NPHard encTMCVDecisionInstance (TMCV ∩ {x | x.inst.maxDegree ≤ 6}) :=
  VertexCover_npHard.trans
    ⟨vcToMaxDegTMCV ∘ subcubicVertexCover,
      computableInPolyTime_vcToMaxDegTMCV.comp' computableInPolyTime_subcubicVertexCover,
      fun x => by
        rw [Function.comp_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, vcToMaxDegTMCV_mem_iff,
          ← subcubicVertexCover_mem_iff]
        exact ⟨fun h =>
          ⟨h, vcToMaxDegTMCV_maxDegree_le_six (subcubicVertexCover_maxDegree_le_three x)⟩,
          fun h => h.1⟩⟩

/-- **Theorem 2 (`\label{thm:tmcv_para_deg}`, `main.tex:495-515`)**:
TMCV is `para-NP`-hard parameterized by the maximum degree `Δ(G)` of the input graph. -/
theorem tmcv_paraNPHard_maxDegree :
    ParaNPHard encTMCVDecisionInstance (fun x => x.inst.maxDegree) TMCV := by
  refine paraNPHard_of_bounded_polyTimeHard 6 fun α encA A hA => ?_
  obtain ⟨f, hfPoly, hfmem⟩ := VertexCover_npHard encA A hA
  refine ⟨vcToMaxDegTMCV ∘ subcubicVertexCover ∘ f,
    (computableInPolyTime_vcToMaxDegTMCV.comp' computableInPolyTime_subcubicVertexCover).comp'
      hfPoly,
    fun a => vcToMaxDegTMCV_maxDegree_le_six (subcubicVertexCover_maxDegree_le_three (f a)),
    fun a => (hfmem a).trans
      ((subcubicVertexCover_mem_iff (f a)).trans (vcToMaxDegTMCV_mem_iff _).symm)⟩

end Theorem2

end Papers.arxiv_2012_10036
