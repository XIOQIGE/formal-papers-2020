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

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.ParaNP
public import Papers.arxiv_2012_10036.SetCoverGadget

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Papers.arxiv_2012_10036.SetCoverW2Hard

/-!
# Parameterized Hardness and `FPT` Membership of TMCV (`arXiv:2012.10036`)

Formalizes Theorem 1, Corollary 1, and Observation 1 of Palash Dey, Suman Kalyan Maity, Sourav
Medya, and Arlei Silva, *Network Robustness via Global k-cores* (`arXiv:2012.10036`):

- **Theorem 1 (`\label{thm:TMCV_param_b}`, `main.tex:427-460`)**: TMCV is `W[2]`-hard
  parameterized by the deletion budget `b` for every fixed degeneracy `k ≥ 3`
  (`tmcv_w2Hard_of_degeneracy`, `tmcv_w2Hard`).
- **Corollary 1 (`\label{cor:tmcv_para_d}`, `main.tex:465-471`)**: TMCV is `NP`-hard at fixed
  degeneracy `D(G) = k` for every `k ≥ 3` (`tmcv_degeneracy_npHard`,
  `tmcv_degeneracy_three_npHard`) and therefore `para-NP`-hard parameterized by `D(G)`
  (`tmcv_paraNPHard_degeneracy`).
- **Observation 1 (`\label{obs:tmcv_param_gamma}`, `main.tex:520-523`)**: TMCV is decidable in
  time `O(2^{|Γ|} poly(n))` (`tmcv_decidableInExpTime_numCandidates`) and hence lies in `FPT`
  parameterized by `|Γ|` (`tmcv_mem_FPT_numCandidates`).
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section Theorem1AndCorollary1

/-! #### Polynomial-time computability of `setCoverToTMCV` -/

private lemma computableInPolyTime_setSystemGroundDistinct :
    ComputableInPolyTime setSystemGroundDistinct encSetSystem (encList encNat) := by
  have hg : ComputableInPolyTime (fun S : SetSystem => (⟨S.ground, []⟩ : Cslib.Complexity.Graph))
      encSetSystem encGraph :=
    encGraph_mk_polyTime computableInPolyTime_setSystemGround (ComputableInPolyTime.const [])
  exact (Graph.computableInPolyTime_distinctVertices.comp' hg).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scVertP :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertP p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.binary_pair.comp' (h1.prod h2))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scVertQ :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertQ p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 1)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scVertR :
    ComputableInPolyTime (fun p : ℕ × ℕ => scVertR p.1 p.2) (encPair encUnary encUnary) encNat := by
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 2)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_setCoverGadgetGraph (k : ℕ) :
    ComputableInPolyTime (setCoverGadgetGraph k) encSetSystem encGraph := by
  have hU := computableInPolyTime_setSystemGroundDistinct
  have hn : ComputableInPolyTime (fun S : SetSystem => (setSystemGroundDistinct S).length)
      encSetSystem encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hU
  have hm0 : ComputableInPolyTime (fun S : SetSystem => S.sets.length) encSetSystem encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp' computableInPolyTime_setSystemSets
  have hm : ComputableInPolyTime (fun S : SetSystem => S.sets.length + 3) encSetSystem encUnary :=
    ComputableInPolyTime.unary_add' hm0 (ComputableInPolyTime.const 3)
  have hvP : ComputableInPolyTime
      (fun S : SetSystem => (List.range S.sets.length).flatMap fun i =>
        (List.range (k + 1)).map fun t => scVertP i t)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    exact computableInPolyTime_scVertP.comp'
      (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hvQ : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i => scVertQ j i)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    exact computableInPolyTime_scVertQ.comp'
      (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hvR : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (k + 1)).map fun t => scVertR j t)
      encSetSystem (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    exact computableInPolyTime_scVertR.comp'
      (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have heP : ComputableInPolyTime
      (fun S : SetSystem => (List.range S.sets.length).flatMap fun i =>
        (List.range (k + 1)).flatMap fun s =>
          (List.range (k + 1)).flatMap fun t => if s < t then [(scVertP i s, scVertP i t)] else [])
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    have hi : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hs : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hp1 := computableInPolyTime_scVertP.comp' (hi.prod hs)
    have hp2 := computableInPolyTime_scVertP.comp' (hi.prod ht)
    exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hs ht)
      (ComputableInPolyTime.cons' (hp1.prod hp2) (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => by simp
  have heR : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (k + 1)).flatMap fun s =>
          (List.range (k + 1)).flatMap fun t => if s < t then [(scVertR j s, scVertR j t)] else [])
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k + 1))) ?_
    have hj : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hs : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hr1 := computableInPolyTime_scVertR.comp' (hj.prod hs)
    have hr2 := computableInPolyTime_scVertR.comp' (hj.prod ht)
    exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hs ht)
      (ComputableInPolyTime.cons' (hr1.prod hr2) (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => by simp
  have heQCyc : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i =>
          (scVertQ j i, scVertQ j (if i + 1 == S.sets.length + 3 then 0 else i + 1)))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    have hj : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hm' := hm.comp'
      ((ComputableInPolyTime.fst encSetSystem encUnary).comp'
        (ComputableInPolyTime.fst (encPair encSetSystem encUnary) encUnary))
    have hi1 := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
    have hnext := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi1 hm')
      (ComputableInPolyTime.const 0) hi1
    exact (computableInPolyTime_scVertQ.comp' (hj.prod hi)).prod
      (computableInPolyTime_scVertQ.comp' (hj.prod hnext))
  have heQExt : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).flatMap fun i =>
          (List.range (k - 3)).map fun t => (scVertQ j i, scVertR j (t + 1)))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.const (encOut := encList encUnary) (List.range (k - 3))) ?_
    have hj : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hi : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encSetSystem encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have ht1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.snd (encPair (encPair encSetSystem encUnary) encUnary) encUnary)
      (ComputableInPolyTime.const 1)
    exact (computableInPolyTime_scVertQ.comp' (hj.prod hi)).prod
      (computableInPolyTime_scVertR.comp' (hj.prod ht1))
  have heQLink : ComputableInPolyTime
      (fun S : SetSystem => (List.range (setSystemGroundDistinct S).length).flatMap fun j =>
        (List.range (S.sets.length + 3)).map fun i =>
          if decide (i < S.sets.length) &&
              decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) then
            (scVertQ j i, scVertP i 0)
          else (scVertQ j i, scVertR j 0))
      encSetSystem (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' (hm.comp' (ComputableInPolyTime.fst _ _))) ?_
    have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1)
        (encPair (encPair encSetSystem encUnary) encUnary) encSetSystem :=
      (ComputableInPolyTime.fst encSetSystem encUnary).comp'
        (ComputableInPolyTime.fst (encPair encSetSystem encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.2)
        (encPair (encPair encSetSystem encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have huj := ComputableInPolyTime.listGetDWithInput (hU.comp' hS) hj 0
    have hSi := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_setSystemSets.comp' hS) hi []
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hi (hm0.comp' hS))
      (ComputableInPolyTime.decide_mem hSi huj)
    have hq := computableInPolyTime_scVertQ.comp' (hj.prod hi)
    have hp := computableInPolyTime_scVertP.comp' (hi.prod (ComputableInPolyTime.const 0))
    have hr := computableInPolyTime_scVertR.comp' (hj.prod (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.ite' hcond (hq.prod hp) (hq.prod hr)
  exact (encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hvP hvQ) hvR)
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' heP heR) heQCyc) heQExt)
      heQLink)).of_enc_eq fun _ => rfl

/-- `setCoverToTMCV k` is computable in polynomial time for every fixed `k`. -/
theorem computableInPolyTime_setCoverToTMCV (k : ℕ) :
    ComputableInPolyTime (setCoverToTMCV k) encSetCover encTMCVDecisionInstance := by
  have hS : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun x : SetSystem × ℕ => x.2) encSetCover encNat :=
    ComputableInPolyTime.snd _ _
  have hU := computableInPolyTime_setSystemGroundDistinct.comp' hS
  have hnU : ComputableInPolyTime (fun x : SetSystem × ℕ => (setSystemGroundDistinct x.1).length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hU
  have hm0 : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1.sets.length)
      encSetCover encUnary :=
    ((ComputableInPolyTime.length_list (encList encNat)).comp'
      computableInPolyTime_setSystemSets).comp' hS
  have hm : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1.sets.length + 3)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_add' hm0 (ComputableInPolyTime.const 3)
  have hgad : ComputableInPolyTime (fun x : SetSystem × ℕ => setCoverGadget k x.1 x.2)
      encSetCover encTMCVDecisionInstance := by
    have hG := (computableInPolyTime_setCoverGadgetGraph k).comp' hS
    have hcands : ComputableInPolyTime
        (fun x : SetSystem × ℕ => (List.range x.1.sets.length).map fun i => scVertP i 0)
        encSetCover (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hm0) ?_
      exact computableInPolyTime_scVertP.comp'
        ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 0))
    have hinst := encTMCVInstance_mk_polyTime hG hcands hr
    have hthr := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const k) hr)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp' hm)
        (ComputableInPolyTime.unary_to_binary.comp' hnU))
    exact (encTMCVDecisionInstance_mk_polyTime hinst hthr).of_enc_eq fun _ => rfl
  have hUemp : ComputableInPolyTime (fun x : SetSystem × ℕ => (setSystemGroundDistinct x.1).isEmpty)
      encSetCover encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp' hU
  have hr0 : ComputableInPolyTime (fun x : SetSystem × ℕ => x.2 == 0) encSetCover encBool :=
    ComputableInPolyTime.beq hr (ComputableInPolyTime.const 0)
  have hlen : ComputableInPolyTime (fun x : SetSystem × ℕ => decide (x.1.sets.length ≤ x.2))
      encSetCover encBool :=
    ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp' hm0) hr
  have hcov : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1.coverableBool)
      encSetCover encBool :=
    SetSystem.computableInPolyTime_coverableBool.comp' hS
  have hres := ComputableInPolyTime.ite' hUemp (ComputableInPolyTime.const (fixedYesTMCV k))
    (ComputableInPolyTime.ite' hr0 (ComputableInPolyTime.const (fixedNoTMCV k))
      (ComputableInPolyTime.ite' hlen
        (ComputableInPolyTime.ite' hcov (ComputableInPolyTime.const (fixedYesTMCV k))
          (ComputableInPolyTime.const (fixedNoTMCV k)))
        hgad))
  exact hres.of_enc_eq fun x => by
    apply congrArg encTMCVDecisionInstance
    change (if (setSystemGroundDistinct x.1).isEmpty then fixedYesTMCV k
      else if x.2 == 0 then fixedNoTMCV k
      else if x.1.sets.length ≤ x.2 then
        if x.1.coverableBool then fixedYesTMCV k else fixedNoTMCV k
      else setCoverGadget k x.1 x.2) =
      (if (setSystemGroundDistinct x.1).isEmpty = true then fixedYesTMCV k
      else if (x.2 == 0) = true then fixedNoTMCV k
      else if decide (x.1.sets.length ≤ x.2) = true then
        if x.1.coverableBool = true then fixedYesTMCV k else fixedNoTMCV k
      else setCoverGadget k x.1 x.2)
    simp only [decide_eq_true_eq]

/-- **Theorem 1 (`\label{thm:TMCV_param_b}`, `main.tex:427-460`) — fixed degeneracy slice**:
for every fixed degeneracy `k ≥ 3`, TMCV restricted to graphs of degeneracy `k` is `W[2]`-hard
parameterized by the deletion budget `b`. -/
theorem tmcv_w2Hard_of_degeneracy (k : ℕ) (hk : 3 ≤ k) :
    WHard 2 encTMCVDecisionInstance (fun x => x.inst.budget)
      (TMCV ∩ {x | x.inst.degeneracy = k}) := by
  rw [wHard_iff]
  intro d
  have hsc : FPTReducible (encWCS 2 d) encSetCover WCSInstance.weight Prod.snd
      (WCS 2 d) SetCover := (wHard_iff.mp SetCover_w2Hard) d
  have hred : FPTReducible encSetCover encTMCVDecisionInstance Prod.snd (fun x => x.inst.budget)
      SetCover (TMCV ∩ {x | x.inst.degeneracy = k}) :=
    FPTReducible.of_computableInPolyTime (computableInPolyTime_setCoverToTMCV k)
      (h := id) (fun x => setCoverToTMCV_budget_le k x)
      (fun x => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, setCoverToTMCV_degeneracy hk x,
          and_true, setCoverToTMCV_mem_iff hk x])
  exact hsc.trans hred

/-- **Theorem 1 (`\label{thm:TMCV_param_b}`, `main.tex:427-460`) — full TMCV**:
unrestricted TMCV is `W[2]`-hard parameterized by the deletion budget `b`. -/
theorem tmcv_w2Hard :
    WHard 2 encTMCVDecisionInstance (fun x => x.inst.budget) TMCV := by
  rw [wHard_iff]
  intro d
  have hsc : FPTReducible (encWCS 2 d) encSetCover WCSInstance.weight Prod.snd
      (WCS 2 d) SetCover := (wHard_iff.mp SetCover_w2Hard) d
  have hred : FPTReducible encSetCover encTMCVDecisionInstance Prod.snd (fun x => x.inst.budget)
      SetCover TMCV :=
    FPTReducible.of_computableInPolyTime (computableInPolyTime_setCoverToTMCV 3)
      (h := id) (fun x => setCoverToTMCV_budget_le 3 x)
      (fun x => (setCoverToTMCV_mem_iff (by omega) x).symm)
  exact hsc.trans hred

/-- **NP-hardness at every fixed degeneracy `k ≥ 3`**: TMCV restricted to graphs of degeneracy
`k` is `NP`-hard. -/
theorem tmcv_degeneracy_npHard (k : ℕ) (hk : 3 ≤ k) :
    NPHard encTMCVDecisionInstance (TMCV ∩ {x | x.inst.degeneracy = k}) :=
  SetCover_npHard.trans ⟨setCoverToTMCV k, computableInPolyTime_setCoverToTMCV k, fun x => by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, setCoverToTMCV_degeneracy hk x,
      and_true, setCoverToTMCV_mem_iff hk x]⟩

/-- **Corollary 1 (`\label{cor:tmcv_para_d}`, `main.tex:465-471`) — degeneracy-3 slice**:
TMCV is `NP`-hard even when restricted to graphs of degeneracy `D(G) = 3`. -/
theorem tmcv_degeneracy_three_npHard :
    NPHard encTMCVDecisionInstance (TMCV ∩ {x | x.inst.degeneracy = 3}) :=
  tmcv_degeneracy_npHard 3 le_rfl

/-- **Corollary 1 (`\label{cor:tmcv_para_d}`, `main.tex:465-471`)**:
TMCV is `para-NP`-hard parameterized by the graph degeneracy `D(G)`. -/
theorem tmcv_paraNPHard_degeneracy :
    ParaNPHard encTMCVDecisionInstance (fun x => x.inst.degeneracy) TMCV := by
  refine paraNPHard_of_bounded_polyTimeHard 3 fun α encA A hA => ?_
  obtain ⟨f, hfPoly, hfmem⟩ := SetCover_npHard encA A hA
  refine ⟨setCoverToTMCV 3 ∘ f,
    (computableInPolyTime_setCoverToTMCV 3).comp' hfPoly,
    fun a => (setCoverToTMCV_degeneracy (by omega) (f a)).le,
    fun a => (hfmem a).trans (setCoverToTMCV_mem_iff (by omega) (f a)).symm⟩

end Theorem1AndCorollary1

/-! ### Observation 1: `O(2^{|Γ|} poly(n))` Algorithm and `FPT` Membership in `|Γ|` -/

section Observation1

/-- Select the sublist of `vs` whose indices have bit `1` in the binary mask `r`. -/
def selectByMask (vs : List ℕ) (r : ℕ) : List ℕ :=
  (List.range vs.length).flatMap fun i => if r.testBit i then [vs.getD i 0] else []

/-- Single-mask checker for exhaustive search over subsets of `x.inst.distinctCandidates`. -/
def tmcvMaskCheck (p : TMCVDecisionInstance × ℕ) : Bool :=
  let S := selectByMask p.1.inst.distinctCandidates p.2
  decide (S.length ≤ p.1.inst.budget) && decide (p.1.threshold ≤ tmcvObjList p.1.inst.graph S)

private lemma nodup_selectByMask {vs : List ℕ} (hnd : vs.Nodup) (r : ℕ) :
    (selectByMask vs r).Nodup := by
  have heq : selectByMask vs r =
      ((List.range vs.length).filter fun i => r.testBit i).map fun i => vs.getD i 0 := by
    unfold selectByMask
    induction (List.range vs.length) with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases r.testBit a <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
          List.map_cons, ih]
  rw [heq]
  refine (List.nodup_range.filter _).map_on fun i hi j hj hEq => ?_
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hEq
  exact (List.Nodup.getElem_inj_iff hnd).mp hEq

private lemma mem_selectByMask_iff {vs : List ℕ} (r : ℕ) (v : ℕ) :
    v ∈ selectByMask vs r ↔ ∃ i < vs.length, r.testBit i = true ∧ vs.getD i 0 = v := by
  simp only [selectByMask, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    split_ifs at h with hbit
    · simp only [List.mem_singleton] at h
      exact ⟨i, hi, hbit, h.symm⟩
    · simp at h
  · rintro ⟨i, hi, hbit, rfl⟩
    exact ⟨i, hi, by simp [hbit]⟩

private def maskOfPred (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => maskOfPred P m + if P m then 2 ^ m else 0

private lemma maskOfPred_lt (P : ℕ → Bool) : ∀ m, maskOfPred P m < 2 ^ m
  | 0 => by simp [maskOfPred]
  | m + 1 => by
    have ih := maskOfPred_lt P m
    simp only [maskOfPred, pow_succ]
    split_ifs <;> omega

private lemma maskOfPred_testBit (P : ℕ → Bool) :
    ∀ m i, (maskOfPred P m).testBit i = if i < m then P i else false
  | 0, i => by simp [maskOfPred]
  | m + 1, i => by
    have ih := maskOfPred_testBit P m
    have hlt := maskOfPred_lt P m
    simp only [maskOfPred]
    cases hPm : P m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hi : i < m
      · have hi' : i < m + 1 := by omega
        simp [hi, hi']
      · by_cases him : i = m
        · subst him; simp [hPm]
        · have hi' : ¬ i < m + 1 := by omega
          simp [hi, hi']
    · simp only [↓reduceIte]
      by_cases hi : i < m
      · have hi' : i < m + 1 := by omega
        simp only [hi', ↓reduceIte]
        have hpow : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - i - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq, ih]
        simp only [hi, ↓reduceIte]
      · by_cases him : i = m
        · subst him
          simp only [Nat.lt_add_one, ↓reduceIte, hPm]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (maskOfPred P i + 2 ^ i) / 2 ^ i = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
          simp [hdiv]
        · have hi' : ¬ i < m + 1 := by omega
          simp only [hi', ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hle : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have hsum_lt : maskOfPred P m + 2 ^ m < 2 ^ i := by
            have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
            omega
          rw [Nat.div_eq_of_lt hsum_lt]
          rfl

private lemma exists_mask_selectByMask {vs : List ℕ} (S : Finset ℕ) (hS : ∀ v ∈ S, v ∈ vs) :
    ∃ r < 2 ^ vs.length, (selectByMask vs r).toFinset = S := by
  let P : ℕ → Bool := fun i => decide (vs.getD i 0 ∈ S)
  refine ⟨maskOfPred P vs.length, maskOfPred_lt P vs.length, ?_⟩
  ext v
  rw [List.mem_toFinset, mem_selectByMask_iff]
  constructor
  · rintro ⟨i, hi, hbit, rfl⟩
    rw [maskOfPred_testBit] at hbit
    simp only [hi, ↓reduceIte] at hbit
    exact decide_eq_true_eq.mp hbit
  · intro hvS
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hS v hvS)
    refine ⟨i, hi, ?_, by rw [List.getD_eq_getElem _ _ hi]⟩
    rw [maskOfPred_testBit]
    simp only [P, hi, ↓reduceIte, decide_eq_true_eq, List.getD_eq_getElem _ _ hi]
    exact hvS

private lemma mem_TMCV_iff_exists_mask (x : TMCVDecisionInstance) :
    x ∈ TMCV ↔ ∃ r < 2 ^ x.inst.numCandidates, tmcvMaskCheck (x, r) = true := by
  rw [mem_TMCV_iff, ← x.inst.length_distinctCandidates]
  have hnd := x.inst.nodup_distinctCandidates
  constructor
  · rintro ⟨B, hBΓ, hBb, hthr⟩
    let S : Finset ℕ := B.image Subtype.val
    have hS_sub : ∀ v ∈ S, v ∈ x.inst.distinctCandidates := by
      intro v hv
      obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hv
      exact (x.inst.mem_distinctCandidates u.1).mpr
        ⟨u.2, (TMCVInstance.mem_candFinset _ _).mp (hBΓ huB)⟩
    obtain ⟨r, hr_lt, hreq⟩ := exists_mask_selectByMask S hS_sub
    refine ⟨r, hr_lt, ?_⟩
    simp only [tmcvMaskCheck, Bool.and_eq_true, decide_eq_true_eq]
    have hlen : (selectByMask x.inst.distinctCandidates r).length = S.card := by
      rw [← List.toFinset_card_of_nodup (nodup_selectByMask hnd r), hreq]
    have hfilt : (Finset.univ.filter fun v : {w : ℕ // w ∈ x.inst.graph.vertices} =>
        v.1 ∈ selectByMask x.inst.distinctCandidates r) = B := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← List.mem_toFinset, hreq]
      simp only [S, Finset.mem_image]
      exact ⟨fun ⟨w, hwB, hwu⟩ => Subtype.ext hwu ▸ hwB, fun huB => ⟨u, huB, rfl⟩⟩
    rw [hlen, tmcvObjList_eq_tmcvObj, hfilt]
    exact ⟨Finset.card_image_le.trans hBb, hthr⟩
  · rintro ⟨r, _, hchk⟩
    simp only [tmcvMaskCheck, Bool.and_eq_true, decide_eq_true_eq, tmcvObjList_eq_tmcvObj] at hchk
    let L := selectByMask x.inst.distinctCandidates r
    let B : Finset {w : ℕ // w ∈ x.inst.graph.vertices} := Finset.univ.filter fun v => v.1 ∈ L
    refine ⟨B, fun u hu => ?_, ?_, hchk.2⟩
    · have huL : u.1 ∈ L := (Finset.mem_filter.mp hu).2
      obtain ⟨i, hi, _, hEq⟩ := (mem_selectByMask_iff r u.1).mp huL
      have huM : u.1 ∈ x.inst.distinctCandidates := by
        rw [← hEq, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact (TMCVInstance.mem_candFinset _ _).mpr ((x.inst.mem_distinctCandidates u.1).mp huM).2
    · have hle : B.card ≤ L.toFinset.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun u hu => List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h => Subtype.ext h)
      rw [List.toFinset_card_of_nodup (nodup_selectByMask hnd r)] at hle
      exact hle.trans hchk.1

private lemma computableInPolyTime_natTestBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encNat encUnary) encBool := by
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.bits)
      (encPair encNat encUnary) encBits :=
    (ComputableInPolyTime.fst encNat encUnary).of_enc_eq fun _ => rfl
  have hget : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.bits[p.2]?)
      (encPair encNat encUnary) (encOption encBool) :=
    ComputableInPolyTime.bitsGetElem? hbits (ComputableInPolyTime.snd encNat encUnary)
  have hgetD := ComputableInPolyTime.optionGetDWithInput hget (ComputableInPolyTime.const false)
  exact hgetD.of_enc_eq fun ⟨n, i⟩ => by
    have h1 : n.testBit i = n.bits.getI i := Nat.testBit_eq_inth n i
    have h2 : n.bits.getI i = (n.bits[i]?).getD false := by
      simp [List.getI_eq_getElem?_getD]
    rw [h1, h2]

private lemma computableInPolyTime_selectByMask :
    ComputableInPolyTime (fun p : List ℕ × ℕ => selectByMask p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  unfold selectByMask
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp'
      ((ComputableInPolyTime.length_list encNat).comp' (ComputableInPolyTime.fst _ _))) ?_
  have hr : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2)
      (encPair (encPair (encList encNat) encNat) encUnary) encNat :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2)
      (encPair (encPair (encList encNat) encNat) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hbit := computableInPolyTime_natTestBit.comp' (hr.prod hi)
  have hvs : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1)
      (encPair (encPair (encList encNat) encNat) encUnary) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hvi := ComputableInPolyTime.listGetDWithInput hvs hi 0
  exact ComputableInPolyTime.ite' hbit
    (ComputableInPolyTime.cons' hvi (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])

private lemma computableInPolyTime_tmcvMaskCheck :
    ComputableInPolyTime tmcvMaskCheck (encPair encTMCVDecisionInstance encNat) encBool := by
  unfold tmcvMaskCheck
  have hx : ComputableInPolyTime (fun p : TMCVDecisionInstance × ℕ => p.1)
      (encPair encTMCVDecisionInstance encNat) encTMCVDecisionInstance :=
    ComputableInPolyTime.fst _ _
  have hr : ComputableInPolyTime (fun p : TMCVDecisionInstance × ℕ => p.2)
      (encPair encTMCVDecisionInstance encNat) encNat :=
    ComputableInPolyTime.snd _ _
  have hinst := encTMCVDecisionInstance_inst_polyTime hx
  have hG := encTMCVInstance_graph_polyTime hinst
  have hbud := encTMCVInstance_budget_polyTime hinst
  have hthr := encTMCVDecisionInstance_threshold_polyTime hx
  have hcands := TMCVInstance.computableInPolyTime_distinctCandidates.comp' hinst
  have hS := computableInPolyTime_selectByMask.comp' (hcands.prod hr)
  have hSlen := ComputableInPolyTime.unary_to_binary.comp'
    ((ComputableInPolyTime.length_list encNat).comp' hS)
  have hobj := ComputableInPolyTime.unary_to_binary.comp'
    (computableInPolyTime_tmcvObjList.comp' (hG.prod hS))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' hSlen hbud)
    (ComputableInPolyTime.binary_le' hthr hobj)

/-- **Observation 1 (`\label{obs:tmcv_param_gamma}`, `main.tex:520-523`) — exponential time**:
TMCV is decidable in time `O(2^{|Γ|} poly(n))`. -/
theorem tmcv_decidableInExpTime_numCandidates :
    DecidableInExpTime TMCV encTMCVDecisionInstance (fun x => x.inst.numCandidates) 1 := by
  have hB : DecidableInExpTime ({b : Bool | b = true}) encBool (fun _ => 0) 0 :=
    DecidableInExpTime.of_computableInPolyTime ComputableInPolyTime.id' fun _ => Iff.rfl
  have hν : ComputableInPolyTime (fun x : TMCVDecisionInstance => x.inst.numCandidates)
      encTMCVDecisionInstance encUnary :=
    TMCVInstance.computableInPolyTime_numCandidates.comp'
      (encTMCVDecisionInstance_inst_polyTime .id')
  have hexp := DecidableInExpTime.of_exhaustiveSearch (μA := fun x => x.inst.numCandidates)
    (μB := fun _ => 0) computableInPolyTime_tmcvMaskCheck hν mem_TMCV_iff_exists_mask
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0)
    (fun a => by simp) (le_refl (0 : ℝ)) hB
  simpa using hexp

/-- **Observation 1 (`\label{obs:tmcv_param_gamma}`, `main.tex:520-523`) — `FPT` membership**:
TMCV belongs to `FPT` parameterized by the candidate-set size `|Γ|`. -/
theorem tmcv_mem_FPT_numCandidates :
    TMCV ∈ FPT encTMCVDecisionInstance (fun x => x.inst.numCandidates) :=
  tmcv_decidableInExpTime_numCandidates.mem_FPT

end Observation1

end Papers.arxiv_2012_10036
