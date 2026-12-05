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

public import Papers.arxiv_2008_07898.DistanceToDisjointPathsMod

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# FPT Modulator Search Complexity for Distance to Disjoint Paths (Section 3.4)

This module proves polynomial-time computability of the 4-way branching + cycle-component probe
(`computableInPolyTime_disjointPathsModProbe`) and concludes `ComputableInFPTTime` for computing
a minimum-size disjoint-paths modulator (`exists_computableInFPTTime_disjointPathsModulator`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open Cslib.Complexity Turing.MultiTapeTM

private lemma computableInPolyTime_reachableInRem :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        reachableInRem p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  simp only [reachableInRem_eq]
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  have hpar := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hu := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
  have hrem := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hpar
  have hlen : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
      encP encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hrem
  have hinit : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => [p.2])
      encP (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hu.prod (ComputableInPolyTime.const []))
  have hB : PolyBounded (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (encP p).length)
      (fun p => (encList encNat p.1.2).length + (encList encNat [p.2]).length) :=
    hrem.polyBounded_length.add hinit.polyBounded_length
  refine ComputableInPolyTime.iterateWith (encPar := encPair encGraph (encList encNat))
    (encState := encList encNat) (step := fun par acc => remBfsStep par.1 par.2 acc)
    hpar hlen hinit computableInPolyTime_remBfsStep hB ?_
  intro p t _
  cases t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ t =>
    rw [Function.iterate_succ_apply', remBfsStep_eq]
    exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_right _ _)

private lemma computableInPolyTime_reachableInRem_comp {α : Type} {encIn : α ↪ List Bool}
    {fG : α → Cslib.Complexity.Graph} {frem : α → List ℕ} {fu : α → ℕ}
    (hG : ComputableInPolyTime fG encIn encGraph)
    (hrem : ComputableInPolyTime frem encIn (encList encNat))
    (hu : ComputableInPolyTime fu encIn encNat) :
    ComputableInPolyTime (fun a => reachableInRem (fG a) (frem a) (fu a)) encIn (encList encNat) :=
  (computableInPolyTime_reachableInRem.comp ((hG.prod hrem).prod hu)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_firstDPPick :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
      firstDPPick p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encBool) encBool)
      (encOption encNat) := by
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encBool) encBool
  have hF1 := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encBool) encBool
  have hb1 := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encBool) encBool
  have hF2 := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encBool
  have hb0 := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encBool).comp hF1
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp (hF2.comp hF1)
  have hU := (ComputableInPolyTime.snd encGraph (encList encNat)).comp (hF2.comp hF1)
  have hrem : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
        q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2))
      encQ (encList encNat) :=
    ComputableInPolyTime.filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
      ((ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.decide_mem (hU.comp (ComputableInPolyTime.fst encQ encNat))
          (ComputableInPolyTime.snd encQ encNat))).of_enc_eq fun x => by
        dsimp only [Function.comp_apply]
        by_cases h : x.2 ∈ x.1.1.1.2 <;> simp [h])
  have hB : PolyBounded
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool => (encQ q).length)
      (fun q => (encList encNat q.1.1.1.distinctVertices).length + 2) :=
    ((Graph.computableInPolyTime_distinctVertices.comp hG).polyBounded_length).add (.const 2)
  have hdeg3 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        rem.foldl (fun acc u =>
          if acc.isSome then acc
          else
            let nbrs := rem.filter fun v => decide (v ≠ u) && q.1.1.1.adjBool u v
            if decide (3 ≤ nbrs.length) then
              some (pick4 q.1.2 q.2 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
            else none) none)
      encQ (encOption encNat) := by
    let encR := encPair (encPair encQ (encOption encNat)) encNat
    have hr1 := ComputableInPolyTime.fst (encPair encQ (encOption encNat)) encNat
    have hu := ComputableInPolyTime.snd (encPair encQ (encOption encNat)) encNat
    have hq := (ComputableInPolyTime.fst encQ (encOption encNat)).comp hr1
    have hacc := (ComputableInPolyTime.snd encQ (encOption encNat)).comp hr1
    have hnbrs : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          let rem := r.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ r.1.1.1.1.2)
          rem.filter fun v => decide (v ≠ r.2) && r.1.1.1.1.1.adjBool r.2 v)
        encR (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hrem.comp hq) ?_
      have hf2 := ComputableInPolyTime.fst encR encNat
      have hv := ComputableInPolyTime.snd encR encNat
      have hneq : ComputableInPolyTime
          (fun w : (((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ) × ℕ =>
            decide (w.2 ≠ w.1.2)) (encPair encR encNat) encBool :=
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq hv (hu.comp hf2))).of_enc_eq fun x => by
            by_cases h : x.2 = x.1.2 <;> simp [h]
      exact ComputableInPolyTime.bool_and' hneq
        (Graph.computableInPolyTime_adjBool_comp (hG.comp (hq.comp hf2)) (hu.comp hf2) hv)
    have hcond : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          decide (3 ≤ (let rem :=
            r.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ r.1.1.1.1.2)
            rem.filter fun v => decide (v ≠ r.2) && r.1.1.1.1.1.adjBool r.2 v).length))
        encR encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.const 3).prod ((ComputableInPolyTime.length_list encNat).comp hnbrs))
    have hpick : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          let nbrs := (r.1.1.1.1.1.distinctVertices.filter fun v =>
            decide (v ∉ r.1.1.1.1.2)).filter
            fun v => decide (v ≠ r.2) && r.1.1.1.1.1.adjBool r.2 v
          pick4 r.1.1.1.2 r.1.1.2 r.2 (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
        encR encNat := by
      simp only [pick4_eq]
      have hg0 := ComputableInPolyTime.listGetDWithInput hnbrs (ComputableInPolyTime.const 0) 0
      have hg1 := ComputableInPolyTime.listGetDWithInput hnbrs (ComputableInPolyTime.const 1) 0
      have hg2 := ComputableInPolyTime.listGetDWithInput hnbrs (ComputableInPolyTime.const 2) 0
      exact (hb0.comp hq).ite' ((hb1.comp hq).ite' hg2 hg0) ((hb1.comp hq).ite' hg1 hu)
    have hstep : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          let q := r.1.1; let acc := r.1.2; let u := r.2
          let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
          if acc.isSome then acc
          else
            let nbrs := rem.filter fun v => decide (v ≠ u) && q.1.1.1.adjBool u v
            if decide (3 ≤ nbrs.length) then
              some (pick4 q.1.2 q.2 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
            else none) encR (encOption encNat) :=
      ((ComputableInPolyTime.optionIsSome hacc).ite' hacc
        (hcond.ite' ((ComputableInPolyTime.optionSome encNat).comp hpick)
          (ComputableInPolyTime.const none))).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
      (encB := encOption encNat) (encP := encQ) (par := id)
      (list := fun q => q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2))
      (init := fun _ => none)
      (step := fun q acc u =>
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        if acc.isSome then acc
        else
          let nbrs := rem.filter fun v => decide (v ≠ u) && q.1.1.1.adjBool u v
          if decide (3 ≤ nbrs.length) then
            some (pick4 q.1.2 q.2 u (nbrs.getD 0 0) (nbrs.getD 1 0) (nbrs.getD 2 0))
          else none)
      ComputableInPolyTime.id' hrem (ComputableInPolyTime.const none) hstep hB ?_
    intro q i _
    dsimp only [id_eq]
    cases h : (((q.1.1.1.distinctVertices.filter fun v =>
        decide (v ∉ q.1.1.2)).take i).foldl _ none) with
    | none => simp
    | some v =>
      rw [foldl_firstSome_eq] at h
      obtain ⟨u, hu, hgu⟩ := findSome_eq_some h
      split_ifs at hgu with hl
      injection hgu with hv
      have huV := (List.mem_filter.mp (List.mem_of_mem_take hu)).1
      have hlen3 : 3 ≤ ((q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).filter
          fun v => decide (v ≠ u) && q.1.1.1.adjBool u v).length := decide_eq_true_eq.mp hl
      have hgetV : ∀ j < 3, ((q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).filter
          fun v => decide (v ≠ u) && q.1.1.1.adjBool u v).getD j 0 ∈ q.1.1.1.distinctVertices :=
            fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact (List.mem_filter.mp (List.mem_filter.mp (List.getElem_mem (by omega))).1).1
      simp only [encOption_some, List.length_cons]
      rw [← hv, pick4_eq]
      split_ifs
      · have := length_le_encList_of_mem encNat (hgetV 2 (by decide)); omega
      · have := length_le_encList_of_mem encNat (hgetV 0 (by decide)); omega
      · have := length_le_encList_of_mem encNat (hgetV 1 (by decide)); omega
      · have := length_le_encList_of_mem encNat huV; omega
  have hcyc : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool =>
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        rem.foldl (fun acc u =>
          if acc.isSome then acc
          else
            let comp := reachableInRem q.1.1.1 rem u
            if comp.all fun w => decide ((rem.filter fun z => decide (z ≠
              w) && q.1.1.1.adjBool w z).length = 2) then
              some u
            else none) none)
      encQ (encOption encNat) := by
    let encR := encPair (encPair encQ (encOption encNat)) encNat
    have hr1 := ComputableInPolyTime.fst (encPair encQ (encOption encNat)) encNat
    have hu := ComputableInPolyTime.snd (encPair encQ (encOption encNat)) encNat
    have hq := (ComputableInPolyTime.fst encQ (encOption encNat)).comp hr1
    have hacc := (ComputableInPolyTime.snd encQ (encOption encNat)).comp hr1
    have hcomp := computableInPolyTime_reachableInRem_comp (hG.comp hq) (hrem.comp hq) hu
    have hall2 : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          let rem := r.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ r.1.1.1.1.2)
          (reachableInRem r.1.1.1.1.1 rem r.2).all fun w =>
            decide ((rem.filter fun z => decide (z ≠ w) && r.1.1.1.1.1.adjBool w z).length = 2))
        encR encBool := by
      refine ComputableInPolyTime.allWithInput hcomp ?_
      have hf2 := ComputableInPolyTime.fst encR encNat
      have hw := ComputableInPolyTime.snd encR encNat
      have hnb : ComputableInPolyTime
          (fun u : (((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ) × ℕ =>
            (u.1.1.1.1.1.1.distinctVertices.filter fun v => decide (v ∉ u.1.1.1.1.1.2)).filter
              fun z => decide (z ≠ u.2) && u.1.1.1.1.1.1.adjBool u.2 z)
          (encPair encR encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hrem.comp (hq.comp hf2)) ?_
        have hf3 := ComputableInPolyTime.fst (encPair encR encNat) encNat
        have hz := ComputableInPolyTime.snd (encPair encR encNat) encNat
        have hneq : ComputableInPolyTime
            (fun y : ((((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ) ×
              ℕ) × ℕ => decide (y.2 ≠ y.1.2))
            (encPair (encPair encR encNat) encNat) encBool :=
          (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.beq hz (hw.comp hf3))).of_enc_eq fun x => by
              by_cases h : x.2 = x.1.2 <;> simp [h]
        exact ComputableInPolyTime.bool_and' hneq
          (Graph.computableInPolyTime_adjBool_comp (hG.comp (hq.comp (hf2.comp hf3)))
            (hw.comp hf3) hz)
      exact (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hnb)
        (ComputableInPolyTime.const 2)).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hstep : ComputableInPolyTime
        (fun r : ((((Cslib.Complexity.Graph × List ℕ) × Bool) × Bool) × Option ℕ) × ℕ =>
          let q := r.1.1; let acc := r.1.2; let u := r.2
          let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
          if acc.isSome then acc
          else
            let comp := reachableInRem q.1.1.1 rem u
            if comp.all fun w =>
                decide ((rem.filter fun z => decide (z ≠ w) && q.1.1.1.adjBool w z).length = 2)
              then some u
            else none) encR (encOption encNat) :=
      ((ComputableInPolyTime.optionIsSome hacc).ite' hacc
        (hall2.ite' ((ComputableInPolyTime.optionSome encNat).comp hu)
          (ComputableInPolyTime.const none))).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
      (encB := encOption encNat) (encP := encQ) (par := id)
      (list := fun q => q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2))
      (init := fun _ => none)
      (step := fun q acc u =>
        let rem := q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)
        if acc.isSome then acc
        else
          let comp := reachableInRem q.1.1.1 rem u
          if comp.all fun w =>
              decide ((rem.filter fun z => decide (z ≠ w) && q.1.1.1.adjBool w z).length = 2)
            then some u
          else none)
      ComputableInPolyTime.id' hrem (ComputableInPolyTime.const none) hstep hB ?_
    intro q i _
    dsimp only [id_eq]
    cases h : (((q.1.1.1.distinctVertices.filter fun v =>
        decide (v ∉ q.1.1.2)).take i).foldl _ none) with
    | none => simp
    | some v =>
      rw [foldl_firstSome_eq] at h
      obtain ⟨u, hu, hgu⟩ := findSome_eq_some h
      split_ifs at hgu
      injection hgu with hv
      have huV := (List.mem_filter.mp (List.mem_of_mem_take hu)).1
      simp only [encOption_some, List.length_cons]
      rw [← hv]; have := length_le_encList_of_mem encNat huV; omega
  have his := ComputableInPolyTime.optionIsSome hdeg3
  refine (his.ite' hdeg3 hcyc).of_enc_eq fun q => ?_
  rw [firstDPPick_eq]
  simp only [foldl_firstSome_eq]
  cases _ : (q.1.1.1.distinctVertices.filter fun v => decide (v ∉ q.1.1.2)).findSome? _ <;> simp

private lemma computableInPolyTime_disjointPathsModProbe :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => disjointPathsModProbe p.1 p.2)
      (encPair encGraph encNat) (encOption (encList encNat)) := by
  simp only [disjointPathsModProbe_eq]
  have hG := ComputableInPolyTime.fst encGraph encNat
  have hr := ComputableInPolyTime.snd encGraph encNat
  have hb : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2.size / 2)
      (encPair encGraph encNat) encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.binary_size.comp hr)
  have hstep : ComputableInPolyTime
      (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        match firstDPPick u.1.1.1 u.1.2 (u.1.1.2.testBit (2 * u.2))
            (u.1.1.2.testBit (2 * u.2 + 1)) with
        | none => u.1.2 | some v => v :: u.1.2)
      (encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary) (encList encNat) := by
    let encS := encPair (encPair (encPair encGraph encNat) (encList encNat)) encUnary
    have hf1 := ComputableInPolyTime.fst (encPair (encPair encGraph encNat) (encList encNat))
      encUnary
    have hi := ComputableInPolyTime.snd (encPair (encPair encGraph encNat) (encList encNat))
      encUnary
    have hp := (ComputableInPolyTime.fst (encPair encGraph encNat) (encList encNat)).comp hf1
    have hU := (ComputableInPolyTime.snd (encPair encGraph encNat) (encList encNat)).comp hf1
    have hb0 : ComputableInPolyTime
        (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.2.testBit (2 * u.2))
        encS encBool :=
      ComputableInPolyTime.binary_testBit (hr.comp hp)
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hi))
    have hb1 : ComputableInPolyTime
        (fun u : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => u.1.1.2.testBit (2 * u.2 + 1))
        encS encBool :=
      ComputableInPolyTime.binary_testBit (hr.comp hp)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hi)).prod
            (ComputableInPolyTime.const 1)))
    have hpick := computableInPolyTime_firstDPPick.comp
      ((((hG.comp hp).prod hU).prod hb0).prod hb1)
    have his := ComputableInPolyTime.optionIsSome hpick
    have hcons := (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.optionGetDWithInput hpick (ComputableInPolyTime.const 0)).prod hU)
    refine (his.ite' hcons hU).of_enc_eq fun u => ?_
    dsimp only [Function.comp_apply]
    have hopt : ∀ (x : Option ℕ) (xs : List ℕ),
        (match x with | none => xs | some v => v :: xs) =
        if x.isSome then x.getD 0 :: xs else xs := fun x xs => by cases x <;> rfl
    exact congrArg (encList encNat) (hopt _ _)
  have hB : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
      (fun p => (p.1.distinctVertices.length + 1) *
        (2 * (encList encNat p.1.distinctVertices).length + 2)) := by
    have h1 : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
        (fun p => p.1.distinctVertices.length + 1) :=
      (((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG)).polyBounded).add (.const 1)
    have h2 : PolyBounded (fun p : Cslib.Complexity.Graph × ℕ => (encPair encGraph encNat p).length)
        (fun p => 2 * (encList encNat p.1.distinctVertices).length + 2) :=
      ((PolyBounded.const 2).mul
        (Graph.computableInPolyTime_distinctVertices.comp hG).polyBounded_length).add (.const 2)
    exact h1.mul h2
  have hU : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range (p.2.size / 2)).foldl (fun U i =>
          match firstDPPick p.1 U (p.2.testBit (2 * i)) (p.2.testBit (2 * i + 1)) with
          | none => U | some v => v :: U) [])
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encList encNat) (encP := encPair encGraph encNat) (par := id)
      (list := fun p => List.range (p.2.size / 2)) (init := fun _ => [])
      (step := fun p U i =>
        match firstDPPick p.1 U (p.2.testBit (2 * i)) (p.2.testBit (2 * i + 1)) with
        | none => U | some v => v :: U)
      ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hb)
      (ComputableInPolyTime.const []) hstep hB ?_
    intro p i _
    dsimp only [id_eq]
    set U := ((List.range (p.2.size / 2)).take i).foldl (fun U j =>
      match firstDPPick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
      | none => U | some v => v :: U) []
    have hinv : U.Nodup ∧ ∀ v ∈ U, v ∈ p.1.distinctVertices := by
      suffices ∀ (l : List ℕ) (U₀ : List ℕ), U₀.Nodup → (∀ v ∈ U₀, v ∈ p.1.distinctVertices) →
          (l.foldl (fun U j =>
            match firstDPPick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
            | none => U | some v => v :: U) U₀).Nodup ∧
          ∀ v ∈ l.foldl (fun U j =>
            match firstDPPick p.1 U (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
            | none => U | some v => v :: U) U₀, v ∈ p.1.distinctVertices from
        this _ [] List.nodup_nil (by simp)
      intro l; induction l with
      | nil => intro U₀ h1 h2; exact ⟨h1, h2⟩
      | cons j l ih =>
        intro U₀ h1 h2; simp only [List.foldl_cons]
        cases hp : firstDPPick p.1 U₀ (p.2.testBit (2 * j)) (p.2.testBit (2 * j + 1)) with
        | none => exact ih U₀ h1 h2
        | some v =>
          obtain ⟨hvV, hvU⟩ := firstDPPick_some_mem p.1 U₀ _ _ hp
          exact ih _ (List.nodup_cons.mpr ⟨hvU, h1⟩)
            (fun w hw => (List.mem_cons.mp hw).elim (fun h =>
                h ▸ Graph.mem_distinctVertices.mpr hvV) (h2 w))
    have hlen_le : U.length ≤ p.1.distinctVertices.length := by
      rw [← List.toFinset_card_of_nodup hinv.1,
        ← List.toFinset_card_of_nodup p.1.nodup_distinctVertices]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hinv.2 v (List.mem_toFinset.mp hv))
    have henc := length_encList_le encNat U (b := (encList encNat p.1.distinctVertices).length)
      (fun v hv => length_le_encList_of_mem encNat (hinv.2 v hv))
    nlinarith
  have hchk := ComputableInPolyTime.optionIsSome
    (computableInPolyTime_firstDPPick.comp
      ((((hG.prod hU).prod (ComputableInPolyTime.const false)).prod
        (ComputableInPolyTime.const false))))
  exact hchk.ite' (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome (encList encNat)).comp hU)

/-- **FPT Disjoint-Paths Modulator Search (`main.tex:289–310`)**:
there exists a function `findU : Graph → List ℕ` in `ComputableInFPTTime` parameterized by
`distanceToDisjointPaths` returning a disjoint-paths modulator `U` of size
`|U| ≤ distanceToDisjointPaths G`. -/
theorem exists_computableInFPTTime_disjointPathsModulator :
    ∃ findU : Cslib.Complexity.Graph → List ℕ,
      ComputableInFPTTime findU encGraph (encList encNat)
        (fun G => distanceToDisjointPaths G.induced) ∧
      ∀ G : Cslib.Complexity.Graph,
        (findU G).Nodup ∧ (∀ v ∈ findU G, v ∈ G.vertices) ∧
        IsModulator IsDisjointPaths G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ findU G} ∧
        (findU G).length ≤ distanceToDisjointPaths G.induced := by
  classical
  obtain ⟨findU, hfpt, hspec⟩ := computableInFPTTime_firstWitness
    (κ := fun G : Cslib.Complexity.Graph => distanceToDisjointPaths G.induced)
    (R := fun p => 2 ^ (2 * p + 1) - 1)
    computableInPolyTime_disjointPathsModProbe disjointPathsModProbe_exists_witness
  refine ⟨findU, hfpt, fun G => ?_⟩
  obtain ⟨r, _, hsome, hmin⟩ := hspec G
  obtain ⟨hnd, hV, hmod, hlen⟩ := disjointPathsModProbe_some_spec hsome
  refine ⟨hnd, hV, hmod, ?_⟩
  obtain ⟨r1, hr1_le, hr1_some⟩ := disjointPathsModProbe_exists_witness G
  have hle_p : r.size / 2 ≤ distanceToDisjointPaths G.induced := by
    by_contra hgt; push Not at hgt
    have hr1_lt : r1 < r := by
      have hp1 : 1 ≤ 2 ^ (2 * distanceToDisjointPaths G.induced + 1) :=
        Nat.one_le_pow _ _ (by decide)
      have hs1 : r1.size ≤ 2 * distanceToDisjointPaths G.induced + 1 := Nat.size_le.mpr (by omega)
      by_contra hge; push Not at hge
      exact absurd (Nat.size_le_size hge) (by omega)
    have := hmin r1 hr1_lt; simp [this] at hr1_some
  dsimp only at hlen
  omega

end Papers.arxiv_2008_07898
