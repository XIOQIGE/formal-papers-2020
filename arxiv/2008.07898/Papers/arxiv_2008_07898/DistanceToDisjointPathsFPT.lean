module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_07898.DistanceToDisjointPathsComplete
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsModFPT

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Turing-Machine FPT Algorithm for Distance to Disjoint Paths (Section 3.4)

This module proves polynomial-time computability of the padded CSC verification kernel
`dpCheckTuple` (`computableInPolyTime_dpCheckTuple`) and concludes Theorem
`th:distance-to-disjoint-paths--complexity` (`MESP_disjointPaths_mem_FPT`): `MESP` is in
`Cslib.Complexity.FPT` parameterized by `distanceToDisjointPaths + target`, under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open Cslib.Complexity Turing.MultiTapeTM

attribute [local fun_prop] encMESPInstance_graph_polyTime encMESPInstance_target_polyTime

/-! ### 1. Polynomial-Time Computability of `remDistNat`, `remPath`, and `dpCandSegs` -/

private lemma list_getLastD_eq_reverse_headD (l : List ℕ) : l.getLastD 0 = l.reverse.headD 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hne : (y :: ys).reverse ≠ [] := by simp
      change (y :: ys).getLastD 0 = ((x :: y :: ys).reverse).headD 0
      rw [ih, List.reverse_cons (a := x)]
      cases hr : (y :: ys).reverse with
      | nil => exact (hne hr).elim
      | cons z zs => rfl

private lemma computableInPolyTime_remDistNat :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => remDistNat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encUnary := by
  simp only [remDistNat_eq]
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  let encR := encPair encQ encUnary
  have hF2 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hv := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hF3 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hs := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
  have hrem := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hF3
  have hF1 := ComputableInPolyTime.fst encQ encUnary
  have hr := ComputableInPolyTime.snd encQ encUnary
  have hbfs : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        (remBfsStep r.1.1.1.1 r.1.1.1.2)^[r.2] [r.1.1.2])
      encR (encList encNat) := by
    have hinit : ComputableInPolyTime
        (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ => [r.1.1.2])
        encR (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((hs.comp (hF2.comp hF1)).prod (ComputableInPolyTime.const []))
    have hB : PolyBounded (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
          (encR r).length)
        (fun r => (encList encNat r.1.1.1.2).length + (encList encNat [r.1.1.2]).length) :=
      ((hrem.comp (hF2.comp hF1)).polyBounded_length).add hinit.polyBounded_length
    refine ComputableInPolyTime.iterateWith (encPar := encPair encGraph (encList encNat))
      (encState := encList encNat) (step := fun par acc => remBfsStep par.1 par.2 acc)
      (hF3.comp (hF2.comp hF1)) hr hinit computableInPolyTime_remBfsStep hB ?_
    intro r t _
    cases t with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      omega
    | succ t =>
      rw [Function.iterate_succ_apply', remBfsStep_eq]
      exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_right _ _)
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp (hrem.comp hF2))) ?_
  exact (ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_mem hbfs (hv.comp hF1))).of_enc_eq fun x => by
    dsimp only [Function.comp_apply]
    by_cases h : x.1.2 ∈ (remBfsStep x.1.1.1.1 x.1.1.1.2)^[x.2] [x.1.1.2] <;> simp [h]

private lemma computableInPolyTime_remDistNat_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {frem : α → List ℕ} {fs fv : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hrem : ComputableInPolyTime frem encIn (encList encNat))
    (hs : ComputableInPolyTime fs encIn encNat) (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime (fun a => remDistNat (fG a) (frem a) (fs a) (fv a)) encIn encUnary :=
  (computableInPolyTime_remDistNat.comp (((hG.prod hrem).prod hs).prod hv)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_remPathStep :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ =>
          remPathStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat))
        (encList encNat) := by
  simp only [remPathStep_eq]
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat)
  have hF1 := ComputableInPolyTime.fst
    (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat)
  have hacc := ComputableInPolyTime.snd
    (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat)
  have hF2 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hs := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp hF1
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hF2.comp hF1)
  have hrem := (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hF2.comp hF1)
  have hcur : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ => p.2.headD 0) encQ encNat :=
    ComputableInPolyTime.listHeadDWithInput hacc (ComputableInPolyTime.const 0)
  have hcond : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ => decide (p.2.headD 0 = p.1.2))
      encQ encBool :=
    (ComputableInPolyTime.beq hcur hs).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hd := computableInPolyTime_remDistNat_comp hG hrem hs hcur
  have hfind : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ =>
        p.1.1.2.find? fun w =>
          decide (w ≠ p.2.headD 0) && p.1.1.1.adjBool w (p.2.headD 0) &&
            decide (remDistNat p.1.1.1 p.1.1.2 p.1.2 w + 1 =
              remDistNat p.1.1.1 p.1.1.2 p.1.2 (p.2.headD 0)))
      encQ (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hrem ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hw := ComputableInPolyTime.snd encQ encNat
    have hcur' := hcur.comp hf1
    have hneq : ComputableInPolyTime
        (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
          decide (r.2 ≠ r.1.2.headD 0)) (encPair encQ encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hw hcur')).of_enc_eq
        fun x => by
          dsimp only [Function.comp_apply]
          by_cases h : x.2 = x.1.2.headD 0 <;> simp [h, beq_eq_decide]
    have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hf1) hw hcur'
    have hdw := computableInPolyTime_remDistNat_comp (hG.comp hf1) (hrem.comp hf1) (hs.comp hf1) hw
    have hdw1 := ComputableInPolyTime.unary_add.comp (hdw.prod (ComputableInPolyTime.const 1))
    have heqd : ComputableInPolyTime
        (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ) × ℕ =>
          decide (remDistNat r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.2 + 1 =
            remDistNat r.1.1.1.1 r.1.1.1.2 r.1.1.2 (r.1.2.headD 0)))
        (encPair encQ encNat) encBool :=
      (ComputableInPolyTime.unary_beq hdw1 (hd.comp hf1)).of_enc_eq fun _ => by
        simp [beq_eq_decide]
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hneq hadj) heqd
  have hmatch : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × List ℕ =>
        match p.1.1.2.find? (fun w =>
            decide (w ≠ p.2.headD 0) && p.1.1.1.adjBool w (p.2.headD 0) &&
              decide (remDistNat p.1.1.1 p.1.1.2 p.1.2 w + 1 =
                remDistNat p.1.1.1 p.1.1.2 p.1.2 (p.2.headD 0))) with
        | some w => w :: p.2
        | none => p.2) encQ (encList encNat) := by
    have his := ComputableInPolyTime.optionIsSome hfind
    have hcons := (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)).prod hacc)
    refine (his.ite' hcons hacc).of_enc_eq fun p => ?_
    dsimp only [Function.comp_apply]
    cases p.1.1.2.find? _ <;> rfl
  exact hcond.ite' hacc hmatch

private lemma computableInPolyTime_remPath :
    ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => remPath p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat) := by
  simp only [remPath_eq]
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hpar := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have ht := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hrem := (ComputableInPolyTime.snd encGraph (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat).comp hpar)
  have hlen : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => p.1.1.2.length) encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hrem
  have hinit : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => [p.2]) encQ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (ht.prod (ComputableInPolyTime.const []))
  have hB : PolyBounded (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => (encQ p).length)
      (fun p => (encList encNat [p.2]).length + p.1.1.2.length *
        ((encList encNat p.1.1.2).length + 2)) :=
    hinit.polyBounded_length.add (hlen.polyBounded.mul (hrem.polyBounded_length.add (.const 2)))
  refine ComputableInPolyTime.iterateWith
    (encPar := encPair (encPair encGraph (encList encNat)) encNat) (encState := encList encNat)
    (step := fun par acc => remPathStep par.1.1 par.1.2 par.2 acc)
    hpar hlen hinit computableInPolyTime_remPathStep hB ?_
  intro p i hi
  have hstep_le : ∀ k, (encList encNat ((remPathStep p.1.1.1 p.1.1.2 p.1.2)^[k] [p.2])).length ≤
      (encList encNat [p.2]).length + k * ((encList encNat p.1.1.2).length + 2) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set acc := (remPathStep p.1.1.1 p.1.1.2 p.1.2)^[k] [p.2]
      simp only [remPathStep_eq]
      split_ifs
      · exact ih.trans (by nlinarith)
      · cases hf : p.1.1.2.find? _ with
        | none => exact ih.trans (by nlinarith)
        | some w =>
          have hw_rem : w ∈ p.1.1.2 := List.mem_of_find?_eq_some hf
          have hw_sub : ([w] : List ℕ).Sublist p.1.1.2 := List.singleton_sublist.mpr hw_rem
          have hsub_len := length_encList_sublist encNat hw_sub
          rw [encList_cons, encList_nil, List.append_nil] at hsub_len
          rw [encList_cons, List.length_append]
          have hmul : (k + 1) * ((encList encNat p.1.1.2).length + 2) =
              k * ((encList encNat p.1.1.2).length + 2) +
                ((encList encNat p.1.1.2).length + 2) := by
            ring
          omega
  exact (hstep_le i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

private lemma computableInPolyTime_remPath_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {frem : α → List ℕ} {fs ft : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hrem : ComputableInPolyTime frem encIn (encList encNat))
    (hs : ComputableInPolyTime fs encIn encNat) (ht : ComputableInPolyTime ft encIn encNat) :
    ComputableInPolyTime (fun a => remPath (fG a) (frem a) (fs a) (ft a)) encIn (encList encNat) :=
  (computableInPolyTime_remPath.comp (((hG.prod hrem).prod hs).prod ht)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_isCandSegBool :
    ComputableInPolyTime
      (fun p : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) =>
        isCandSegBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
        (encList encNat))
      encBool := by
  simp only [isCandSegBool_eq]
  let encQ := encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
    (encList encNat)
  have hF1 := ComputableInPolyTime.fst
    (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat)
  have hseg := ComputableInPolyTime.snd
    (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encNat)
  have hF2 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hb := (ComputableInPolyTime.snd
    (encPair (encPair encGraph (encList encNat)) encNat) encNat).comp hF1
  have hF3 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have ha := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
    (hF2.comp hF1)
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hF3.comp (hF2.comp hF1))
  have hrem := (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hF3.comp (hF2.comp hF1))
  have hd := computableInPolyTime_distNat_comp hG ha hb
  have h1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod hd)
  have h2 : ComputableInPolyTime
      (fun p : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) =>
        decide (p.2.length + 1 = distNat p.1.1.1.1 p.1.1.2 p.1.2)) encQ encBool :=
    (ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.length_list encNat).comp hseg).prod
          (ComputableInPolyTime.const 1))) hd).of_enc_eq fun _ => by simp [beq_eq_decide]
  have h3 : ComputableInPolyTime
      (fun p : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) =>
        p.2.all fun w => decide (w ∈ p.1.1.1.2)) encQ encBool :=
    ComputableInPolyTime.allWithInput hseg
      (ComputableInPolyTime.decide_mem (hrem.comp (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.snd encQ encNat))
  have h4 := Graph.computableInPolyTime_adjBool_comp hG ha
    (ComputableInPolyTime.listHeadDWithInput hseg (ComputableInPolyTime.const 0))
  have h5 := Graph.computableInPolyTime_adjBool_comp hG
    (ComputableInPolyTime.listHeadDWithInput ((ComputableInPolyTime.listReverse encNat).comp hseg)
      (ComputableInPolyTime.const 0)) hb
  have h5' : ComputableInPolyTime
      (fun p : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) =>
        p.1.1.1.1.adjBool (p.2.getLastD 0) p.1.2) encQ encBool :=
    h5.of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [list_getLastD_eq_reverse_headD p.2]
  have h6 : ComputableInPolyTime
      (fun p : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) =>
        (p.2.zip p.2.tail).all fun pq => decide (pq.1 ≠ pq.2) && p.1.1.1.1.adjBool pq.1 pq.2)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput
      ((ComputableInPolyTime.zip encNat encNat).comp
        (hseg.prod ((ComputableInPolyTime.listTail encNat).comp hseg))) ?_
    have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encQ (encPair encNat encNat)
    have hp1 := (ComputableInPolyTime.fst encNat encNat).comp hpq
    have hp2 := (ComputableInPolyTime.snd encNat encNat).comp hpq
    have hneq : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × List ℕ) × (ℕ × ℕ) =>
          decide (r.2.1 ≠ r.2.2)) (encPair encQ (encPair encNat encNat)) encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hp1 hp2)).of_enc_eq fun x => by
        by_cases h : x.2.1 = x.2.2 <;> simp [h]
    exact ComputableInPolyTime.bool_and' hneq
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hf1) hp1 hp2)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5') h6

private lemma computableInPolyTime_isCandSegBool_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {frem : α → List ℕ} {fa fb : α → ℕ} {fseg : α → List ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hrem : ComputableInPolyTime frem encIn (encList encNat))
    (ha : ComputableInPolyTime fa encIn encNat) (hb : ComputableInPolyTime fb encIn encNat)
    (hseg : ComputableInPolyTime fseg encIn (encList encNat)) :
    ComputableInPolyTime (fun a => isCandSegBool (fG a) (frem a) (fa a) (fb a) (fseg a))
      encIn encBool :=
  (computableInPolyTime_isCandSegBool.comp
    ((((hG.prod hrem).prod ha).prod hb).prod hseg)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpCandSegs :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) =>
          dpCandSegs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat)
        (encList (encList encNat)) := by
  simp only [dpCandSegs_eq]
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hF1 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hb := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hF2 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have ha := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp hF1
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hF2.comp hF1)
  have hcHatL := (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hF2.comp hF1)
  have hd := computableInPolyTime_distNat_comp hG ha hb
  have hcond := ComputableInPolyTime.unary_le.comp (hd.prod (ComputableInPolyTime.const 1))
  have hthen : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) =>
        if p.1.1.1.adjBool p.1.2 p.2 then [[]] else []) encQ (encList (encList encNat)) :=
    (Graph.computableInPolyTime_adjBool_comp hG ha hb).ite'
      (ComputableInPolyTime.const [[]]) (ComputableInPolyTime.const [])
  have hrem : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) =>
        p.1.1.1.distinctVertices.filter fun v => decide (v ∉ p.1.1.2)) encQ (encList encNat) :=
    ComputableInPolyTime.filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
      ((ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem (hcHatL.comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat))).of_enc_eq fun x => by
        dsimp only [Function.comp_apply]
        by_cases h : x.2 ∈ x.1.1.1.2 <;> simp [h])
  have hflat : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) =>
        let rem := p.1.1.1.distinctVertices.filter fun v => decide (v ∉ p.1.1.2)
        rem.flatMap fun w1 =>
          (rem.filter fun w2 => p.1.1.1.adjBool p.1.2 w1 && p.1.1.1.adjBool w2 p.2).map fun w2 =>
            remPath p.1.1.1 rem w1 w2) encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrem ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hw1 := ComputableInPolyTime.snd encQ encNat
    have hfilt : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) =>
          (r.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ r.1.1.1.2)).filter
            fun w2 => r.1.1.1.1.adjBool r.1.1.2 r.2 && r.1.1.1.1.adjBool w2 r.1.2)
        (encPair encQ encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hrem.comp hf1) ?_
      have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
      have hw2 := ComputableInPolyTime.snd (encPair encQ encNat) encNat
      exact ComputableInPolyTime.bool_and'
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2))
          (ha.comp (hf1.comp hf2)) (hw1.comp hf2))
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hf1.comp hf2))
          hw2 (hb.comp (hf1.comp hf2)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hf2 := ComputableInPolyTime.fst (encPair encQ encNat) encNat
    have hw2 := ComputableInPolyTime.snd (encPair encQ encNat) encNat
    exact computableInPolyTime_remPath_comp (hG.comp (hf1.comp hf2)) (hrem.comp (hf1.comp hf2))
      (hw1.comp hf2) hw2
  have helse : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) =>
        let rem := p.1.1.1.distinctVertices.filter fun v => decide (v ∉ p.1.1.2)
        (rem.flatMap fun w1 =>
          (rem.filter fun w2 => p.1.1.1.adjBool p.1.2 w1 && p.1.1.1.adjBool w2 p.2).map fun w2 =>
            remPath p.1.1.1 rem w1 w2).filter
          fun seg => isCandSegBool p.1.1.1 rem p.1.2 p.2 seg) encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.filterWithInput hflat ?_
    have hf1 := ComputableInPolyTime.fst encQ (encList encNat)
    have hseg := ComputableInPolyTime.snd encQ (encList encNat)
    exact computableInPolyTime_isCandSegBool_comp (hG.comp hf1) (hrem.comp hf1)
      (ha.comp hf1) (hb.comp hf1) hseg
  exact hcond.ite' hthen helse

private lemma computableInPolyTime_dpCandSegs_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fcHatL : α → List ℕ} {fa fb : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hcHatL : ComputableInPolyTime fcHatL encIn (encList encNat))
    (ha : ComputableInPolyTime fa encIn encNat) (hb : ComputableInPolyTime fb encIn encNat) :
    ComputableInPolyTime (fun a => dpCandSegs (fG a) (fcHatL a) (fa a) (fb a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_dpCandSegs.comp (((hG.prod hcHatL).prod ha).prod hb)).of_enc_eq fun _ => rfl

/-! ### 2. Polynomial-Time Computability of `kEff`, `dpDeltaVal`, `dpEstDist`, `dpFilteredSegs`,
  `dpCheckTuple` -/

private lemma computableInPolyTime_kEff :
    ComputableInPolyTime kEff encMESPInstance encUnary := by
  change ComputableInPolyTime (fun x => kEff x) encMESPInstance encUnary
  simp only [kEff_eq]
  have hG : ComputableInPolyTime (fun x : MESPInstance => x.graph) encMESPInstance encGraph := by
    fun_prop
  have hk : ComputableInPolyTime (fun x : MESPInstance => x.target) encMESPInstance encNat := by
    fun_prop
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG))) ?_
  exact ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encMESPInstance encUnary))
    (hk.comp (ComputableInPolyTime.fst encMESPInstance encUnary))

private lemma computableInPolyTime_dpDeltaVal :
    ComputableInPolyTime
      (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        dpDeltaVal p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair
        (encList encNat) encNat) encUnary) encNat) encNat) encNat)
      encUnary := by
  simp only [dpDeltaVal_eq]
  let encQ := encPair (encPair (encPair (encPair (encPair
    (encList encNat) encNat) encUnary) encNat) encNat) encNat
  have hF1 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair
    (encList encNat) encNat) encUnary) encNat) encNat) encNat
  have hz := ComputableInPolyTime.snd (encPair (encPair (encPair (encPair
    (encList encNat) encNat) encUnary) encNat) encNat) encNat
  have hF2 := ComputableInPolyTime.fst (encPair (encPair (encPair
    (encList encNat) encNat) encUnary) encNat) encNat
  have ht := (ComputableInPolyTime.snd (encPair (encPair (encPair
    (encList encNat) encNat) encUnary) encNat) encNat).comp hF1
  have hF3 := ComputableInPolyTime.fst (encPair (encPair (encList encNat) encNat) encUnary) encNat
  have hs := (ComputableInPolyTime.snd (encPair (encPair
    (encList encNat) encNat) encUnary) encNat).comp (hF2.comp hF1)
  have hF4 := ComputableInPolyTime.fst (encPair (encList encNat) encNat) encUnary
  have hkE := (ComputableInPolyTime.snd (encPair (encList encNat) encNat) encUnary).comp
    (hF3.comp (hF2.comp hF1))
  have hcHatL := (ComputableInPolyTime.fst (encList encNat) encNat).comp
    (hF4.comp (hF3.comp (hF2.comp hF1)))
  have hmask := (ComputableInPolyTime.snd (encList encNat) encNat).comp
    (hF4.comp (hF3.comp (hF2.comp hF1)))
  have hzs : ComputableInPolyTime
      (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => decide (p.2 = p.1.1.2)) encQ encBool :=
    (ComputableInPolyTime.beq hz hs).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hzt : ComputableInPolyTime
      (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) => decide (p.2 = p.1.2)) encQ encBool :=
    (ComputableInPolyTime.beq hz ht).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hcond := ComputableInPolyTime.bool_or' hzs hzt
  have hidx : ComputableInPolyTime
      (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        ((p.1.1.1.1.1.zipIdx.find? fun q => decide (q.1 = p.2)).map Prod.snd).getD 0)
      encQ encUnary := by
    have hfind : ComputableInPolyTime
        (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
          p.1.1.1.1.1.zipIdx.find? fun q => decide (q.1 = p.2))
        encQ (encOption (encPair encNat encUnary)) := by
      refine ComputableInPolyTime.findWithInput ((ComputableInPolyTime.zipIdx encNat).comp hcHatL)
        ?_
      have hf1 := ComputableInPolyTime.fst encQ (encPair encNat encUnary)
      have hq1 := (ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encQ (encPair encNat encUnary))
      exact (ComputableInPolyTime.beq hq1 (hz.comp hf1)).of_enc_eq fun _ => by
        simp [beq_eq_decide]
    have hget := ComputableInPolyTime.optionGetDWithInput hfind
      (ComputableInPolyTime.const ((0 : ℕ), (0 : ℕ)))
    refine ((ComputableInPolyTime.snd encNat encUnary).comp hget).of_enc_eq fun p => ?_
    dsimp only [Function.comp_apply]
    cases p.1.1.1.1.1.zipIdx.find? _ <;> rfl
  have hthen : ComputableInPolyTime
      (fun p : (((((List ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        let idx := ((p.1.1.1.1.1.zipIdx.find? fun q => decide (q.1 = p.2)).map Prod.snd).getD 0
        ((List.range p.1.1.1.2).filter fun j =>
          p.1.1.1.1.2.testBit (idx * p.1.1.1.2 + j)).length) encQ encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp ?_
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hkE) ?_
    have hf1 := ComputableInPolyTime.fst encQ encUnary
    have hj := ComputableInPolyTime.snd encQ encUnary
    have hpos := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hidx.comp hf1).prod (hkE.comp hf1))).prod hj)
    exact ComputableInPolyTime.binary_testBit (hmask.comp hf1) hpos
  exact hcond.ite' (ComputableInPolyTime.const 0) hthen

private lemma computableInPolyTime_dpDeltaVal_comp {α : Type} {encIn : α ↪ List Bool}
    {fcHatL : α → List ℕ} {fmask fkE fs ft fz : α → ℕ}
    (hcHatL : ComputableInPolyTime fcHatL encIn (encList encNat))
    (hmask : ComputableInPolyTime fmask encIn encNat)
    (hkE : ComputableInPolyTime fkE encIn encUnary)
    (hs : ComputableInPolyTime fs encIn encNat) (ht : ComputableInPolyTime ft encIn encNat)
    (hz : ComputableInPolyTime fz encIn encNat) :
    ComputableInPolyTime
      (fun a => dpDeltaVal (fcHatL a) (fmask a) (fkE a) (fs a) (ft a) (fz a)) encIn encUnary :=
  (computableInPolyTime_dpDeltaVal.comp
    (((((hcHatL.prod hmask).prod hkE).prod hs).prod ht).prod hz)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpEstDist :
    ComputableInPolyTime
      (fun p : ((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        dpEstDist p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encGraph
        (encList encNat)) encNat) encUnary) encNat) encNat) encNat)
      encUnary := by
  simp only [dpEstDist_eq]
  let encQ := encPair (encPair (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat) encNat
  have hF1 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat) encNat
  have hv := ComputableInPolyTime.snd (encPair (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat) encNat
  have hF2 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat
  have ht := (ComputableInPolyTime.snd (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat).comp hF1
  have hF3 := ComputableInPolyTime.fst (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat
  have hs := (ComputableInPolyTime.snd (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat).comp (hF2.comp hF1)
  have hF4 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encUnary
  have hkE := (ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat)
    encUnary).comp (hF3.comp (hF2.comp hF1))
  have hF5 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hmask := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
    (hF4.comp (hF3.comp (hF2.comp hF1)))
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp
    (hF5.comp (hF4.comp (hF3.comp (hF2.comp hF1))))
  have hcHatL := (ComputableInPolyTime.snd encGraph (encList encNat)).comp
    (hF5.comp (hF4.comp (hF3.comp (hF2.comp hF1))))
  have hbound : ComputableInPolyTime
      (fun p : ((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        p.1.1.1.1.1.1.distinctVertices.length + p.1.1.1.2 + 1) encQ encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.length_list encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG)).prod hkE)).prod
        (ComputableInPolyTime.const 1))
  have hstep : ComputableInPolyTime
      (fun r : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        min r.1.2 (distNat r.1.1.1.1.1.1.1.1 r.1.1.2 r.2 +
          dpDeltaVal r.1.1.1.1.1.1.1.2 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.2))
      (encPair (encPair encQ encUnary) encNat) encUnary := by
    have hf1 := ComputableInPolyTime.fst (encPair encQ encUnary) encNat
    have hz := ComputableInPolyTime.snd (encPair encQ encUnary) encNat
    have hf2 := (ComputableInPolyTime.fst encQ encUnary).comp hf1
    have hacc := (ComputableInPolyTime.snd encQ encUnary).comp hf1
    have hd := computableInPolyTime_distNat_comp (hG.comp hf2) (hv.comp hf2) hz
    have hdel := computableInPolyTime_dpDeltaVal_comp (hcHatL.comp hf2) (hmask.comp hf2)
      (hkE.comp hf2) (hs.comp hf2) (ht.comp hf2) hz
    exact ComputableInPolyTime.unary_min.comp
      (hacc.prod (ComputableInPolyTime.unary_add.comp (hd.prod hdel)))
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encUnary) (encP := encQ) (par := id) (list := fun p => p.1.1.1.1.1.2)
    (init := fun p => p.1.1.1.1.1.1.distinctVertices.length + p.1.1.1.2 + 1)
    (step := fun p acc z => min acc (distNat p.1.1.1.1.1.1 p.2 z +
      dpDeltaVal p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 z))
    ComputableInPolyTime.id' hcHatL hbound hstep
    (B := fun p => p.1.1.1.1.1.1.distinctVertices.length + p.1.1.1.2 + 1)
    hbound.polyBounded ?_
  intro p i _
  dsimp only [id_eq]
  have hle : ∀ (l : List ℕ) (f : ℕ → ℕ) (acc : ℕ), l.foldl (fun a z => min a (f z)) acc ≤ acc := by
    intro l f; induction l with
    | nil => intro acc; exact le_rfl
    | cons x xs ih => intro acc; exact (ih (min acc (f x))).trans (min_le_left _ _)
  simpa only [encUnary_apply, List.length_replicate] using hle _ _ _

private lemma computableInPolyTime_dpEstDist_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fcHatL : α → List ℕ} {fmask fkE fs ft fv : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hcHatL : ComputableInPolyTime fcHatL encIn (encList encNat))
    (hmask : ComputableInPolyTime fmask encIn encNat)
    (hkE : ComputableInPolyTime fkE encIn encUnary)
    (hs : ComputableInPolyTime fs encIn encNat) (ht : ComputableInPolyTime ft encIn encNat)
    (hv : ComputableInPolyTime fv encIn encNat) :
    ComputableInPolyTime
      (fun a => dpEstDist (fG a) (fcHatL a) (fmask a) (fkE a) (fs a) (ft a) (fv a))
      encIn encUnary :=
  (computableInPolyTime_dpEstDist.comp
    ((((((hG.prod hcHatL).prod hmask).prod hkE).prod hs).prod ht).prod hv)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_dpFilteredSegs :
    ComputableInPolyTime
      (fun p : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        dpFilteredSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
          p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair encGraph
        (encList encNat)) encNat) encUnary) encNat) encNat) encNat) encNat)
      (encList (encList encNat)) := by
  let encQ := encPair (encPair (encPair (encPair (encPair (encPair (encPair encGraph
    (encList encNat)) encNat) encUnary) encNat) encNat) encNat) encNat
  have hF1 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat) encNat) encNat
  have hb := ComputableInPolyTime.snd (encPair (encPair (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat) encNat) encNat
  have hF2 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat) encNat
  have ha := (ComputableInPolyTime.snd (encPair (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat) encNat).comp hF1
  have hF3 := ComputableInPolyTime.fst (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat
  have ht := (ComputableInPolyTime.snd (encPair (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat) encNat).comp (hF2.comp hF1)
  have hF4 := ComputableInPolyTime.fst (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat
  have hs := (ComputableInPolyTime.snd (encPair (encPair (encPair
    encGraph (encList encNat)) encNat) encUnary) encNat).comp (hF3.comp (hF2.comp hF1))
  have hF5 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encUnary
  have hkE := (ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat)
    encUnary).comp (hF4.comp (hF3.comp (hF2.comp hF1)))
  have hF6 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hmask := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
    (hF5.comp (hF4.comp (hF3.comp (hF2.comp hF1))))
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp
    (hF6.comp (hF5.comp (hF4.comp (hF3.comp (hF2.comp hF1)))))
  have hcHatL := (ComputableInPolyTime.snd encGraph (encList encNat)).comp
    (hF6.comp (hF5.comp (hF4.comp (hF3.comp (hF2.comp hF1)))))
  have heq : ∀ (G : Cslib.Complexity.Graph) (cHatL : List ℕ) (mask kE s t a b : ℕ),
      dpFilteredSegs G cHatL mask kE s t a b =
        let cands := dpCandSegs G cHatL a b
        let K := (cands.flatten).filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
        let surv := cands.filter fun seg => K.all fun u => seg.any fun w => decide (distNat G u w ≤
          kE)
        let nec := surv.filter fun seg =>
          decide (2 ≤ (seg.filter fun u => decide (dpEstDist G cHatL mask kE s t u =
            kE + 1)).length)
        if nec.isEmpty then surv
        else if nec.all fun s' => decide (s' = nec.headD []) then [nec.headD []]
        else [] := by
    intro G cHatL mask kE s t a b
    rw [dpFilteredSegs_eq]
    dsimp only
    set nec := ((dpCandSegs G cHatL a b).filter fun seg =>
      ((dpCandSegs G cHatL a b).flatten.filter fun u =>
        decide (dpEstDist G cHatL mask kE s t u = kE + 1)).all fun u =>
        seg.any fun w => decide (distNat G u w ≤ kE)).filter fun seg =>
      decide (2 ≤ (seg.filter fun u =>
        decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
    cases nec <;> rfl
  refine ComputableInPolyTime.of_enc_eq ?_ (fun p =>
      congrArg (encList (encList encNat)) (heq _ _ _ _ _ _ _ _))
  have hcands := computableInPolyTime_dpCandSegs_comp hG hcHatL ha hb
  have hK : ComputableInPolyTime
      (fun p : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        ((dpCandSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.2 p.2).flatten).filter fun u =>
          decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)) encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput ((ComputableInPolyTime.flatten encNat).comp
      hcands) ?_
    have hf1 := ComputableInPolyTime.fst encQ encNat
    have hu := ComputableInPolyTime.snd encQ encNat
    have hest := computableInPolyTime_dpEstDist_comp (hG.comp hf1) (hcHatL.comp hf1)
      (hmask.comp hf1) (hkE.comp hf1) (hs.comp hf1) (ht.comp hf1) hu
    have hk1 := ComputableInPolyTime.unary_add.comp
      ((hkE.comp hf1).prod (ComputableInPolyTime.const 1))
    exact (ComputableInPolyTime.unary_beq hest hk1).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hsurv : ComputableInPolyTime
      (fun p : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        (dpCandSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.2 p.2).filter fun seg =>
          (((dpCandSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.2 p.2).flatten).filter fun u =>
            decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
              p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)).all fun u =>
            seg.any fun w => decide (distNat p.1.1.1.1.1.1.1 u w ≤ p.1.1.1.1.2))
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.filterWithInput hcands ?_
    have hf1 := ComputableInPolyTime.fst encQ (encList encNat)
    have hseg := ComputableInPolyTime.snd encQ (encList encNat)
    refine ComputableInPolyTime.allWithInput (hK.comp hf1) ?_
    have hf2 := ComputableInPolyTime.fst (encPair encQ (encList encNat)) encNat
    have hu := ComputableInPolyTime.snd (encPair encQ (encList encNat)) encNat
    refine ComputableInPolyTime.anyWithInput (hseg.comp hf2) ?_
    have hf3 := ComputableInPolyTime.fst (encPair (encPair encQ (encList encNat)) encNat) encNat
    have hw := ComputableInPolyTime.snd (encPair (encPair encQ (encList encNat)) encNat) encNat
    exact ComputableInPolyTime.unary_le.comp
      ((computableInPolyTime_distNat_comp (hG.comp (hf1.comp (hf2.comp hf3))) (hu.comp hf3) hw).prod
        (hkE.comp (hf1.comp (hf2.comp hf3))))
  have hnec : ComputableInPolyTime
      (fun p : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        let cands := dpCandSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.2 p.2
        let K := (cands.flatten).filter fun u =>
          decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)
        let surv := cands.filter fun seg => K.all fun u => seg.any fun w =>
          decide (distNat p.1.1.1.1.1.1.1 u w ≤ p.1.1.1.1.2)
        surv.filter fun seg => decide (2 ≤ (seg.filter fun u =>
          decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)).length))
      encQ (encList (encList encNat)) := by
    refine ComputableInPolyTime.filterWithInput hsurv ?_
    have hf1 := ComputableInPolyTime.fst encQ (encList encNat)
    have hseg := ComputableInPolyTime.snd encQ (encList encNat)
    have hfl : ComputableInPolyTime
        (fun r : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List ℕ =>
          r.2.filter fun u =>
            decide (dpEstDist r.1.1.1.1.1.1.1.1 r.1.1.1.1.1.1.1.2 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2
              r.1.1.1.1.2 r.1.1.1.2 u = r.1.1.1.1.1.2 + 1))
        (encPair encQ (encList encNat)) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hseg ?_
      have hf2 := ComputableInPolyTime.fst (encPair encQ (encList encNat)) encNat
      have hu := ComputableInPolyTime.snd (encPair encQ (encList encNat)) encNat
      have hest := computableInPolyTime_dpEstDist_comp (hG.comp (hf1.comp hf2))
        (hcHatL.comp (hf1.comp hf2)) (hmask.comp (hf1.comp hf2)) (hkE.comp (hf1.comp hf2))
        (hs.comp (hf1.comp hf2)) (ht.comp (hf1.comp hf2)) hu
      have hk1 := ComputableInPolyTime.unary_add.comp
        ((hkE.comp (hf1.comp hf2)).prod (ComputableInPolyTime.const 1))
      exact (ComputableInPolyTime.unary_beq hest hk1).of_enc_eq fun _ => by simp [beq_eq_decide]
    exact ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const 2).prod ((ComputableInPolyTime.length_list encNat).comp hfl))
  have hhd := ComputableInPolyTime.listHeadDWithInput hnec (ComputableInPolyTime.const [])
  have hall : ComputableInPolyTime
      (fun p : (((((((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) =>
        let cands := dpCandSegs p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.2 p.2
        let K := (cands.flatten).filter fun u =>
          decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)
        let surv := cands.filter fun seg => K.all fun u => seg.any fun w =>
          decide (distNat p.1.1.1.1.1.1.1 u w ≤ p.1.1.1.1.2)
        let nec := surv.filter fun seg => decide (2 ≤ (seg.filter fun u =>
          decide (dpEstDist p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            p.1.1.1.2 p.1.1.2 u = p.1.1.1.1.2 + 1)).length)
        nec.all fun s' => decide (s' = nec.headD [])) encQ encBool :=
    ComputableInPolyTime.allWithInput hnec
      ((ComputableInPolyTime.beq (ComputableInPolyTime.snd encQ (encList encNat))
        (hhd.comp (ComputableInPolyTime.fst encQ (encList encNat)))).of_enc_eq
        fun _ => by simp [beq_eq_decide])
  exact ((ComputableInPolyTime.listIsEmpty' (encList encNat)).comp hnec).ite' hsurv
    (hall.ite' ((ComputableInPolyTime.cons (encList encNat)).comp
      (hhd.prod (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const []))

private lemma computableInPolyTime_dpFilteredSegs_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {fcHatL : α → List ℕ} {fmask fkE fs ft fa fb : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hcHatL : ComputableInPolyTime fcHatL encIn (encList encNat))
    (hmask : ComputableInPolyTime fmask encIn encNat)
    (hkE : ComputableInPolyTime fkE encIn encUnary)
    (hs : ComputableInPolyTime fs encIn encNat) (ht : ComputableInPolyTime ft encIn encNat)
    (ha : ComputableInPolyTime fa encIn encNat) (hb : ComputableInPolyTime fb encIn encNat) :
    ComputableInPolyTime
      (fun a => dpFilteredSegs (fG a) (fcHatL a) (fmask a) (fkE a) (fs a) (ft a) (fa a) (fb a))
      encIn (encList (encList encNat)) :=
  (computableInPolyTime_dpFilteredSegs.comp
    (((((((hG.prod hcHatL).prod hmask).prod hkE).prod hs).prod ht).prod ha).prod hb)).of_enc_eq
    fun _ => rfl

theorem computableInPolyTime_dpCheckTuple :
    ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => dpCheckTuple p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary) encBool := by
  simp only [dpCheckTuple_eq]
  let encP := encPair (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary
  have hF1 := ComputableInPolyTime.fst
    (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary
  have hpad := ComputableInPolyTime.snd
    (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary
  have hF2 := ComputableInPolyTime.fst (encPair encMESPInstance (encList encNat)) encNat
  have hmask := (ComputableInPolyTime.snd (encPair encMESPInstance (encList encNat)) encNat).comp
    hF1
  have hx := (ComputableInPolyTime.fst encMESPInstance (encList encNat)).comp (hF2.comp hF1)
  have hC := (ComputableInPolyTime.snd encMESPInstance (encList encNat)).comp (hF2.comp hF1)
  have hG : ComputableInPolyTime (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.graph)
      encP encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.target)
      encP encNat := by fun_prop
  have hConn := ComputableInPolyTime.bool_not.comp (computableInPolyTime_connectedBool.comp hG)
  have hvs : ComputableInPolyTime
      (fun p : ((MESPInstance × List ℕ) × ℕ) × ℕ => p.1.1.1.graph.distinctVertices)
      encP (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn1 := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hvs).prod (ComputableInPolyTime.const 1))
  have hnk := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp hvs))
    hk
  refine hConn.ite' (ComputableInPolyTime.const false)
    (hn1.ite' (ComputableInPolyTime.const true)
      (hnk.ite' (ComputableInPolyTime.const true) ?_))
  refine ComputableInPolyTime.anyWithInput hvs ?_
  have hf1 := ComputableInPolyTime.fst encP encNat
  have hs := ComputableInPolyTime.snd encP encNat
  refine ComputableInPolyTime.anyWithInput (hvs.comp hf1) ?_
  have hf2 := ComputableInPolyTime.fst (encPair encP encNat) encNat
  have ht := ComputableInPolyTime.snd (encPair encP encNat) encNat
  let encST := encPair (encPair encP encNat) encNat
  have hG2 := hG.comp (hf1.comp hf2)
  have hC2 := hC.comp (hf1.comp hf2)
  have hmask2 := hmask.comp (hf1.comp hf2)
  have hpad2 := hpad.comp (hf1.comp hf2)
  have hvs2 := hvs.comp (hf1.comp hf2)
  have hs2 := hs.comp hf2
  have hkE' : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => kEff r.1.1.1.1.1)
      encST encUnary :=
    computableInPolyTime_kEff.comp (hx.comp (hf1.comp hf2))
  have hcHatL : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2]))
      encST (encList encNat) := by
    have hsC := (ComputableInPolyTime.decide_mem hC2 hs2).ite'
      (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.cons encNat).comp (hs2.prod (ComputableInPolyTime.const [])))
    have hteq : ComputableInPolyTime
        (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        encST encBool :=
      (ComputableInPolyTime.beq ht hs2).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hts := (ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_mem hC2 ht) hteq).ite'
      (ComputableInPolyTime.const [])
      ((ComputableInPolyTime.cons encNat).comp (ht.prod (ComputableInPolyTime.const [])))
    exact (ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (hC2.prod hsC)).prod hts)
  have hL : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0))
      encST (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hcHatL ?_
    have hf3 := ComputableInPolyTime.fst encST encNat
    have hz := ComputableInPolyTime.snd encST encNat
    have hdel := computableInPolyTime_dpDeltaVal_comp (hcHatL.comp hf3) (hmask2.comp hf3)
      (hkE'.comp hf3) (hs2.comp hf3) (ht.comp hf3) hz
    exact (ComputableInPolyTime.unary_beq hdel (ComputableInPolyTime.const 0)).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have hπ : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d))
      encST (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hvs2)) ?_
    have hf3 := ComputableInPolyTime.fst encST encUnary
    have hd_var := ComputableInPolyTime.snd encST encUnary
    refine ComputableInPolyTime.filterWithInput (hL.comp hf3) ?_
    have hf4 := ComputableInPolyTime.fst (encPair encST encUnary) encNat
    have hz := ComputableInPolyTime.snd (encPair encST encUnary) encNat
    exact (ComputableInPolyTime.unary_beq
      (computableInPolyTime_distNat_comp (hG2.comp (hf3.comp hf4)) (hs2.comp (hf3.comp hf4)) hz)
      (hd_var.comp hf4)).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hpairs := (ComputableInPolyTime.zip encNat encNat).comp
    (hπ.prod ((ComputableInPolyTime.listTail encNat).comp hπ))
  let dsf : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ → List ℕ := fun r =>
    let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
      (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
    let L := cHatL.filter fun z =>
      decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
    let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
      L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
    (π.zip π.tail).map fun pq => distNat r.1.1.1.1.1.graph pq.1 pq.2
  have hds : ComputableInPolyTime dsf encST (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    have hf3 := ComputableInPolyTime.fst encST (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encST (encPair encNat encNat)
    exact computableInPolyTime_distNat_comp (hG2.comp hf3)
      ((ComputableInPolyTime.fst encNat encNat).comp hpq)
      ((ComputableInPolyTime.snd encNat encNat).comp hpq)
  have hsumD : ComputableInPolyTime (fun r => (dsf r).foldl (· + ·) 0) encST encUnary := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encUnary) (encP := encST)
      (par := id) (list := dsf) (init := fun _ => 0) (step := fun _ a b => a + b)
      ComputableInPolyTime.id' hds (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.snd encST encUnary).comp
          (ComputableInPolyTime.fst (encPair encST encUnary) encUnary)).prod
          (ComputableInPolyTime.snd (encPair encST encUnary) encUnary)))
      (B := fun r => (encList encUnary (dsf r)).length) hds.polyBounded_length ?_
    intro r i _
    have hle : ∀ (l : List ℕ) (init : ℕ), l.foldl (· + ·) init ≤
      init + (encList encUnary l).length := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x l ih =>
        intro init; simp only [List.foldl_cons, encList_cons, List.length_append, length_frame,
          encUnary_apply, List.length_replicate]
        have := ih (init + x); omega
    simpa only [encUnary_apply, List.length_replicate] using
      (hle _ 0).trans (by simpa using length_encList_take_le encUnary _ i)
  have hpiOk : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        let pairs := π.zip π.tail
        let sumD := (pairs.map fun pq => distNat r.1.1.1.1.1.graph pq.1 pq.2).foldl (· + ·) 0
        decide (π.length = L.length) && decide (π.headD 0 = r.1.2) &&
          decide (π.getLastD 0 = r.2) && decide (sumD = distNat r.1.1.1.1.1.graph r.1.2 r.2) &&
          pairs.all fun pq => decide (1 ≤ distNat r.1.1.1.1.1.graph pq.1 pq.2))
      encST encBool := by
    refine ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' ?_ ?_) ?_) ?_) ?_
    · exact (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hπ)
        ((ComputableInPolyTime.length_list encNat).comp hL)).of_enc_eq fun _ => by
          simp [beq_eq_decide]
    · exact (ComputableInPolyTime.beq
        (ComputableInPolyTime.listHeadDWithInput hπ (ComputableInPolyTime.const 0)) hs2).of_enc_eq
          fun _ => by simp [beq_eq_decide]
    · exact (ComputableInPolyTime.beq
        (ComputableInPolyTime.listHeadDWithInput ((ComputableInPolyTime.listReverse encNat).comp hπ)
          (ComputableInPolyTime.const 0)) ht).of_enc_eq fun r => by
        dsimp only [Function.comp_apply]
        rw [list_getLastD_eq_reverse_headD, beq_eq_decide]
    · exact (ComputableInPolyTime.unary_beq hsumD
        (computableInPolyTime_distNat_comp hG2 hs2 ht)).of_enc_eq fun _ => by
          simp [beq_eq_decide, dsf]
    · refine ComputableInPolyTime.allWithInput hpairs ?_
      have hf3 := ComputableInPolyTime.fst encST (encPair encNat encNat)
      have hpq := ComputableInPolyTime.snd encST (encPair encNat encNat)
      exact ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod
        (computableInPolyTime_distNat_comp (hG2.comp hf3)
          ((ComputableInPolyTime.fst encNat encNat).comp hpq)
          ((ComputableInPolyTime.snd encNat encNat).comp hpq)))
  have hraw : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        (π.zip π.tail).map fun pq => dpCandSegs r.1.1.1.1.1.graph cHatL pq.1 pq.2)
      encST (encList (encList (encList encNat))) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    have hf3 := ComputableInPolyTime.fst encST (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encST (encPair encNat encNat)
    exact computableInPolyTime_dpCandSegs_comp (hG2.comp hf3) (hcHatL.comp hf3)
      ((ComputableInPolyTime.fst encNat encNat).comp hpq)
      ((ComputableInPolyTime.snd encNat encNat).comp hpq)
  have hfilt : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        (π.zip π.tail).map fun pq =>
          dpFilteredSegs r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 pq.1 pq.2)
      encST (encList (encList (encList encNat))) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    have hf3 := ComputableInPolyTime.fst encST (encPair encNat encNat)
    have hpq := ComputableInPolyTime.snd encST (encPair encNat encNat)
    exact computableInPolyTime_dpFilteredSegs_comp (hG2.comp hf3) (hcHatL.comp hf3)
      (hmask2.comp hf3) (hkE'.comp hf3) (hs2.comp hf3) (ht.comp hf3)
      ((ComputableInPolyTime.fst encNat encNat).comp hpq)
      ((ComputableInPolyTime.snd encNat encNat).comp hpq)
  have hbigOk : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        let filtGroups := (π.zip π.tail).map fun pq =>
          dpFilteredSegs r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 pq.1 pq.2
        r.1.1.1.1.1.graph.distinctVertices.all fun v =>
          !decide (kEff r.1.1.1.1.1 + 1 <
            dpEstDist r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 v) ||
          filtGroups.any fun grp => decide (grp.length = 1) && grp.any fun seg => decide (v ∈ seg))
      encST encBool := by
    refine ComputableInPolyTime.allWithInput hvs2 ?_
    have hf3 := ComputableInPolyTime.fst encST encNat
    have hv := ComputableInPolyTime.snd encST encNat
    have hest := computableInPolyTime_dpEstDist_comp (hG2.comp hf3) (hcHatL.comp hf3)
      (hmask2.comp hf3) (hkE'.comp hf3) (hs2.comp hf3) (ht.comp hf3) hv
    have hk1 := ComputableInPolyTime.unary_add.comp
      ((hkE'.comp hf3).prod (ComputableInPolyTime.const 1))
    have hgt := (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_lt.comp (hk1.prod hest))).of_enc_eq fun _ => rfl
    have hhas : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          let L := cHatL.filter fun z =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
          let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
            L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
          let filtGroups := (π.zip π.tail).map fun pq =>
            dpFilteredSegs r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2
              pq.1 pq.2
          filtGroups.any fun grp =>
            decide (grp.length = 1) && grp.any fun seg => decide (u.2 ∈ seg))
        (encPair encST encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hfilt.comp hf3) ?_
      have hf4 := ComputableInPolyTime.fst (encPair encST encNat) (encList (encList encNat))
      have hgrp := ComputableInPolyTime.snd (encPair encST encNat) (encList (encList encNat))
      have hlen1 : ComputableInPolyTime
          (fun w : ((((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List (List ℕ) =>
            decide (w.2.length = 1))
          (encPair (encPair encST encNat) (encList (encList encNat))) encBool :=
        (ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.length_list (encList encNat)).comp hgrp)
          (ComputableInPolyTime.const 1)).of_enc_eq fun _ => by simp [beq_eq_decide]
      have hmem : ComputableInPolyTime
          (fun w : ((((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List (List ℕ) =>
            w.2.any fun seg => decide (w.1.2 ∈ seg))
          (encPair (encPair encST encNat) (encList (encList encNat))) encBool :=
        ComputableInPolyTime.anyWithInput hgrp
          (ComputableInPolyTime.decide_mem
            (ComputableInPolyTime.snd (encPair (encPair encST encNat) (encList (encList encNat)))
              (encList encNat))
            ((hv.comp hf4).comp (ComputableInPolyTime.fst
              (encPair (encPair encST encNat) (encList (encList encNat))) (encList encNat))))
      exact ComputableInPolyTime.bool_and' hlen1 hmem
    exact ComputableInPolyTime.bool_or' hgt hhas
  have hU : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        let rawGroups := (π.zip π.tail).map fun pq =>
          dpCandSegs r.1.1.1.1.1.graph cHatL pq.1 pq.2
        r.1.1.1.1.1.graph.distinctVertices.filter fun v =>
          decide (v ∉ cHatL) &&
          decide (dpEstDist r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 v =
            kEff r.1.1.1.1.1 + 1) &&
          !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg)))
      encST (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hvs2 ?_
    have hf3 := ComputableInPolyTime.fst encST encNat
    have hv := ComputableInPolyTime.snd encST encNat
    have hnotC : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          decide (u.2 ∉ cHatL)) (encPair encST encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem (hcHatL.comp hf3) hv)).of_enc_eq fun x => by
          dsimp only [Function.comp_apply]
          rw [decide_not]
    have hest := computableInPolyTime_dpEstDist_comp (hG2.comp hf3) (hcHatL.comp hf3)
      (hmask2.comp hf3) (hkE'.comp hf3) (hs2.comp hf3) (ht.comp hf3) hv
    have hk1 := ComputableInPolyTime.unary_add.comp
      ((hkE'.comp hf3).prod (ComputableInPolyTime.const 1))
    have heq1 : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          decide (dpEstDist r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 u.2 =
            kEff r.1.1.1.1.1 + 1)) (encPair encST encNat) encBool :=
      (ComputableInPolyTime.unary_beq hest hk1).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hnotRaw : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          let L := cHatL.filter fun z =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
          let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
            L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
          let rawGroups := (π.zip π.tail).map fun pq =>
            dpCandSegs r.1.1.1.1.1.graph cHatL pq.1 pq.2
          !(rawGroups.any fun grp => grp.any fun seg => decide (u.2 ∈ seg)))
        (encPair encST encNat) encBool := by
      refine (ComputableInPolyTime.bool_not.comp ?_).of_enc_eq fun _ => rfl
      refine ComputableInPolyTime.anyWithInput (hraw.comp hf3) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.snd (encPair encST encNat) (encList (encList encNat))) ?_
      exact ComputableInPolyTime.decide_mem
        (ComputableInPolyTime.snd (encPair (encPair encST encNat) (encList (encList encNat)))
          (encList encNat))
        ((hv.comp (ComputableInPolyTime.fst (encPair encST encNat)
          (encList (encList encNat)))).comp
          (ComputableInPolyTime.fst (encPair (encPair encST encNat) (encList (encList encNat)))
            (encList encNat)))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnotC heq1) hnotRaw
  have hR_cHat : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        cHatL.filter fun z =>
          decide (z ∉ L) && L.all fun l =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z <
              distNat r.1.1.1.1.1.graph z l))
      encST (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hcHatL ?_
    have hf3 := ComputableInPolyTime.fst encST encNat
    have hz := ComputableInPolyTime.snd encST encNat
    have hnotL : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          let L := cHatL.filter fun z =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
          decide (u.2 ∉ L)) (encPair encST encNat) encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem (hL.comp hf3) hz)).of_enc_eq fun x => by
          dsimp only [Function.comp_apply]
          rw [decide_not]
    have hallL : ComputableInPolyTime
        (fun u : (((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          let r := u.1
          let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
            (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
          let L := cHatL.filter fun z =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
          L.all fun l =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 u.2 <
              distNat r.1.1.1.1.1.graph u.2 l))
        (encPair encST encNat) encBool := by
      refine ComputableInPolyTime.allWithInput (hL.comp hf3) ?_
      have hf4 := ComputableInPolyTime.fst (encPair encST encNat) encNat
      have hl := ComputableInPolyTime.snd (encPair encST encNat) encNat
      have hdel := computableInPolyTime_dpDeltaVal_comp (hcHatL.comp (hf3.comp hf4))
        (hmask2.comp (hf3.comp hf4)) (hkE'.comp (hf3.comp hf4))
        (hs2.comp (hf3.comp hf4)) (ht.comp (hf3.comp hf4)) (hz.comp hf4)
      exact ComputableInPolyTime.unary_lt.comp
        (hdel.prod (computableInPolyTime_distNat_comp (hG2.comp (hf3.comp hf4)) (hz.comp hf4) hl))
    exact ComputableInPolyTime.bool_and' hnotL hallL
  have hR := (ComputableInPolyTime.listAppend encNat).comp (hR_cHat.prod hU)
  have hcscGroups : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        let rawGroups := (π.zip π.tail).map fun pq =>
          dpCandSegs r.1.1.1.1.1.graph cHatL pq.1 pq.2
        let filtGroups := (π.zip π.tail).map fun pq =>
          dpFilteredSegs r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 pq.1 pq.2
        let U := r.1.1.1.1.1.graph.distinctVertices.filter fun v =>
          decide (v ∉ cHatL) &&
          decide (dpEstDist r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 v =
            kEff r.1.1.1.1.1 + 1) &&
          !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
        let R_cHat := cHatL.filter fun z =>
          decide (z ∉ L) && L.all fun l =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z <
              distNat r.1.1.1.1.1.graph z l)
        filtGroups.map fun grp =>
          grp.map fun seg =>
            (R_cHat.filter fun z => seg.any fun w =>
              decide (distNat r.1.1.1.1.1.graph z w ≤
                dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z)) ++
            (U.filter fun v => seg.any fun w =>
              decide (distNat r.1.1.1.1.1.graph v w ≤ kEff r.1.1.1.1.1)))
      encST (encList (encList (encList encNat))) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hf3 := ComputableInPolyTime.fst encST (encList (encList encNat))
    have hgrp := ComputableInPolyTime.snd encST (encList (encList encNat))
    refine ComputableInPolyTime.mapWithInput hgrp ?_
    have hf4 := ComputableInPolyTime.fst (encPair encST (encList (encList encNat))) (encList encNat)
    have hseg := ComputableInPolyTime.snd (encPair encST (encList (encList encNat)))
      (encList encNat)
    refine (ComputableInPolyTime.listAppend encNat).comp ((?_ : ComputableInPolyTime _ _ _).prod ?_)
    · refine ComputableInPolyTime.filterWithInput (hR_cHat.comp (hf3.comp hf4)) ?_
      have hf5 := ComputableInPolyTime.fst
        (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat
      have hz := ComputableInPolyTime.snd
        (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat
      refine ComputableInPolyTime.anyWithInput (hseg.comp hf5) ?_
      have hf6 := ComputableInPolyTime.fst
        (encPair (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat)
        encNat
      have hw := ComputableInPolyTime.snd
        (encPair (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat)
        encNat
      have hdel := computableInPolyTime_dpDeltaVal_comp (hcHatL.comp (hf3.comp (hf4.comp (hf5.comp
        hf6)))) (hmask2.comp (hf3.comp (hf4.comp (hf5.comp hf6))))
        (hkE'.comp (hf3.comp (hf4.comp (hf5.comp hf6))))
        (hs2.comp (hf3.comp (hf4.comp (hf5.comp hf6))))
        (ht.comp (hf3.comp (hf4.comp (hf5.comp hf6)))) (hz.comp hf6)
      exact ComputableInPolyTime.unary_le.comp
        ((computableInPolyTime_distNat_comp (hG2.comp (hf3.comp (hf4.comp (hf5.comp hf6))))
          (hz.comp hf6) hw).prod hdel)
    · refine ComputableInPolyTime.filterWithInput (hU.comp (hf3.comp hf4)) ?_
      have hf5 := ComputableInPolyTime.fst
        (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat
      have hv := ComputableInPolyTime.snd
        (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat
      refine ComputableInPolyTime.anyWithInput (hseg.comp hf5) ?_
      have hf6 := ComputableInPolyTime.fst
        (encPair (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat)
        encNat
      have hw := ComputableInPolyTime.snd
        (encPair (encPair (encPair encST (encList (encList encNat))) (encList encNat)) encNat)
        encNat
      exact ComputableInPolyTime.unary_le.comp
        ((computableInPolyTime_distNat_comp (hG2.comp (hf3.comp (hf4.comp (hf5.comp hf6))))
          (hv.comp hf6) hw).prod (hkE'.comp (hf3.comp (hf4.comp (hf5.comp hf6)))))
  have hUlen := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hU).prod
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.unary_sub.comp
          (((ComputableInPolyTime.length_list encNat).comp hπ).prod
            (ComputableInPolyTime.const 1))))))
  have hRlen := ComputableInPolyTime.unary_le.comp
    (((ComputableInPolyTime.length_list encNat).comp hR).prod
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
          ((ComputableInPolyTime.length_list encNat).comp hC2))).prod
          (ComputableInPolyTime.const 2))))
  have hcsc : ComputableInPolyTime
      (fun r : ((((MESPInstance × List ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        let cHatL := r.1.1.1.1.2 ++ (if decide (r.1.2 ∈ r.1.1.1.1.2) then [] else [r.1.2]) ++
          (if decide (r.2 ∈ r.1.1.1.1.2) || decide (r.2 = r.1.2) then [] else [r.2])
        let L := cHatL.filter fun z =>
          decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z = 0)
        let π := (List.range r.1.1.1.1.1.graph.distinctVertices.length).flatMap fun d =>
          L.filter fun z => decide (distNat r.1.1.1.1.1.graph r.1.2 z = d)
        let rawGroups := (π.zip π.tail).map fun pq =>
          dpCandSegs r.1.1.1.1.1.graph cHatL pq.1 pq.2
        let filtGroups := (π.zip π.tail).map fun pq =>
          dpFilteredSegs r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 pq.1 pq.2
        let U := r.1.1.1.1.1.graph.distinctVertices.filter fun v =>
          decide (v ∉ cHatL) &&
          decide (dpEstDist r.1.1.1.1.1.graph cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 v =
            kEff r.1.1.1.1.1 + 1) &&
          !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
        let R_cHat := cHatL.filter fun z =>
          decide (z ∉ L) && L.all fun l =>
            decide (dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z <
              distNat r.1.1.1.1.1.graph z l)
        let R := R_cHat ++ U
        let cscGroups := filtGroups.map fun grp =>
          grp.map fun seg =>
            (R_cHat.filter fun z => seg.any fun w =>
              decide (distNat r.1.1.1.1.1.graph z w ≤
                dpDeltaVal cHatL r.1.1.1.2 (kEff r.1.1.1.1.1) r.1.2 r.2 z)) ++
            (U.filter fun v => seg.any fun w =>
              decide (distNat r.1.1.1.1.1.graph v w ≤ kEff r.1.1.1.1.1))
        cscBoolOfPad ⟨R, cscGroups⟩ r.1.1.2) encST encBool :=
    (computableInPolyTime_cscBoolOfPad.comp
      ((encCSCInstance_mk_polyTime hR hcscGroups).prod hpad2)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bool_not.comp hpiOk).ite' (ComputableInPolyTime.const false)
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hbigOk hUlen) hRlen) hcsc)

/-! ### 3. Theorem `th:distance-to-disjoint-paths--complexity` (`Cslib.Complexity.FPT`) -/

private lemma computableInFPTTime_prod_dp {α β₁ β₂ : Type} {encA : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {κ : α → ℕ}
    {f : α → β₁} {g : α → β₂}
    (hf : ComputableInFPTTime f encA enc₁ κ) (hg : ComputableInFPTTime g encA enc₂ κ) :
    ComputableInFPTTime (fun a => (f a, g a)) encA (encPair enc₁ enc₂) κ := by
  obtain ⟨F₁, c₁, hf⟩ := hf
  obtain ⟨F₂, c₂, hg⟩ := hg
  have hfO : ComputableInO f encA enc₁ (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁)
      (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁) :=
    .of_bounds hf 1 (fun _ => by omega) (fun _ => by omega)
      fun a => (hf.length_le a).trans (by omega)
  have hgO : ComputableInO g encA enc₂ (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂)
      (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂) :=
    .of_bounds hg 1 (fun _ => by omega) (fun _ => by omega)
      fun a => (hg.length_le a).trans (by omega)
  have hle (a : α) : F₁ (κ a) * ((encA a).length + 1) ^ c₁ +
      F₂ (κ a) * ((encA a).length + 1) ^ c₂ ≤
      (F₁ (κ a) + F₂ (κ a)) * ((encA a).length + 1) ^ (c₁ + c₂) := by
    have h1 := Nat.mul_le_mul_left (F₁ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_right c₁ c₂))
    have h2 := Nat.mul_le_mul_left (F₂ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_left c₂ c₁))
    simp only [Nat.succ_eq_add_one] at h1 h2
    rw [Nat.add_mul]; omega
  exact ComputableInO.computableInFPTTime (F := fun k => F₁ k + F₂ k) (c := c₁ + c₂)
    ((hfO.prod hgO).mono_le hle hle)

/-- **Theorem `th:distance-to-disjoint-paths--complexity` (`main.tex:952–1005`) — Multi-Tape TM
FPT**: `MESP` is fixed-parameter tractable parameterized by `distanceToDisjointPaths + target`
(`Cslib.Complexity.FPT`), under standard Lean axioms. -/
theorem MESP_disjointPaths_mem_FPT :
    MESP ∈ FPT encMESPInstance (fun x => distanceToDisjointPaths x.graph.induced + x.target) := by
  obtain ⟨findC, hfindC_fpt, hfindC_spec⟩ := exists_computableInFPTTime_disjointPathsModulator
  let κ_q (q : MESPInstance × List ℕ) : ℕ :=
    (q.2.length + 2) * kEff q.1 + 2 * q.2.length + 2
  let B : Set ((MESPInstance × List ℕ) × ℕ) :=
    {p | dpCheckTuple p.1 p.2 (2 ^ (2 * p.1.2.length + 2)) = true}
  have hpad_poly : ComputableInPolyTime
      (fun p : (MESPInstance × List ℕ) × ℕ => 2 * p.1.2.length + 2)
      (encPair (encPair encMESPInstance (encList encNat)) encNat) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.length_list encNat).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))).prod
        (ComputableInPolyTime.const 2))
  obtain ⟨δ, hB⟩ := DecidableInExpTime.of_computableInPolyTime_pad
    (A := B) (μ := fun p : (MESPInstance × List ℕ) × ℕ => κ_q p.1)
    computableInPolyTime_dpCheckTuple hpad_poly
    (fun p => by dsimp only [κ_q]; omega) (fun _ => Iff.rfl)
  let A : Set (MESPInstance × List ℕ) :=
    {q | ∃ m < 2 ^ ((q.2.length + 2) * kEff q.1), (q, m) ∈ B}
  have hbound_poly : ComputableInPolyTime
      (fun q : MESPInstance × List ℕ => (q.2.length + 2) * kEff q.1)
      (encPair encMESPInstance (encList encNat)) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.const 2))).prod
        (computableInPolyTime_kEff.comp (ComputableInPolyTime.fst _ _)))
  have hA_exp : DecidableInExpTime A (encPair encMESPInstance (encList encNat)) κ_q
      (1 / (1 : ℕ) + (1 : ℕ) * max δ 0) :=
    (hB.mono (le_max_left δ 0)).of_exhaustiveSearch ComputableInPolyTime.id' hbound_poly
      (fun _ => Iff.rfl) (c := 1) (fun q _ => by dsimp only [κ_q]; omega) (M := 1) (K := 0)
      (fun q => by dsimp only [κ_q]; omega) (le_max_right δ 0)
  have hA_q : A ∈ FPT (encPair encMESPInstance (encList encNat)) κ_q := hA_exp.mem_FPT
  have hA_lin : A ∈ FPT (encPair encMESPInstance (encList encNat))
      (fun q => q.2.length + q.1.target) :=
    FPT_subset_FPT_of_le_comp (h := fun m => (m + 2) * m + 2 * m + 2)
      (fun q => by
        dsimp only [κ_q]
        have hk : kEff q.1 ≤ q.1.target := by rw [kEff_eq_min_val]; exact min_le_left _ _
        have h1 : (q.2.length + 2) * kEff q.1 ≤
          (q.2.length + q.1.target + 2) * (q.2.length + q.1.target) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega) hA_q
  obtain ⟨decA, hdecA_fpt, hdecA_iff⟩ := mem_FPT_iff_computableInFPTTime.mp hA_lin
  have hpair : ComputableInFPTTime (fun x : MESPInstance => (x, findC x.graph))
      encMESPInstance (encPair encMESPInstance (encList encNat))
      (fun x => distanceToDisjointPaths x.graph.induced + x.target) := by
    have h1 : ComputableInFPTTime (fun x : MESPInstance => x) encMESPInstance encMESPInstance
        (fun x => distanceToDisjointPaths x.graph.induced + x.target) :=
      ComputableInPolyTime.id'.computableInFPTTime _
    have hG_poly : ComputableInPolyTime (fun x : MESPInstance => x.graph)
        encMESPInstance encGraph := by fun_prop
    have h2 : ComputableInFPTTime (fun x : MESPInstance => findC x.graph)
        encMESPInstance (encList encNat)
        (fun x => distanceToDisjointPaths x.graph.induced + x.target) :=
      hfindC_fpt.comp (hG_poly.computableInFPTTime _) (h := id) (fun x => Nat.le_add_right _ _)
    exact computableInFPTTime_prod_dp h1 h2
  have hcomp : ComputableInFPTTime (fun x : MESPInstance => decA (x, findC x.graph))
      encMESPInstance encBool (fun x => distanceToDisjointPaths x.graph.induced + x.target) :=
    hdecA_fpt.comp hpair (h := id)
      (fun x => Nat.add_le_add_right (hfindC_spec x.graph).2.2.2 x.target)
  exact mem_FPT_iff_computableInFPTTime.mpr ⟨fun x => decA (x, findC x.graph), hcomp, fun x => by
    have ⟨hnd, hV, hmod, _⟩ := hfindC_spec x.graph
    rw [← dpCheckTuple_correct hnd hV hmod le_rfl]
    exact hdecA_iff (x, findC x.graph)⟩

end Papers.arxiv_2008_07898
