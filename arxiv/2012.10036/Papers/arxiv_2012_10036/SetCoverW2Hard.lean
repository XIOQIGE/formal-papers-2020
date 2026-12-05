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

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Kleene
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing
import Papers.arxiv_2012_10036.CircuitNorm
import Papers.arxiv_2012_10036.OrPi2SetCover

/-!
# `W[2]`-Hardness and `NP`-Hardness of Set Cover

Proves unconditionally under standard Lean axioms that unweighted `SetCover`
(`Cslib.Complexity.SetCover`) is:

- **`NP`-hard** (`SetCover_npHard`), via a direct polynomial-time reduction from
  `Cslib.Complexity.VertexCover_npHard`, and
- **`W[2]`-hard** (`SetCover_w2Hard`) parameterized by the cover-size bound `Prod.snd`, via the
  static-depth normalization (`CircuitNorm.lean`) and color-coded bracket reduction
  (`OrPi2SetCover.lean`).
-/

public section

namespace Papers.arxiv_2012_10036

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Turing.MultiTapeTM

/-! ### `NP`-Hardness of Unweighted Set Cover -/

/-- Direct reduction from `VertexCover` to unweighted `SetCover`: each unordered edge between
distinct declared vertices becomes a ground element `Nat.pair i j` (`i < j`), and each vertex
`u` yields the set of incident edges. -/
private def vertexCoverToSetCover (x : VertexCoverInstance) : SetSystem × ℕ :=
  let V := x.graph.distinctVertices
  let n := V.length
  if n < x.k then
    (⟨[0], []⟩, 0)
  else
    let ground := (List.range n).flatMap fun i =>
      ((List.range n).filter fun j =>
        decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)).map fun j => Nat.pair i j
    let sets := (List.range n).map fun u =>
      (List.range n).flatMap fun i =>
        ((List.range n).filter fun j =>
          decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0) &&
            (decide (u = i) || decide (u = j))).map fun j => Nat.pair i j
    (⟨ground, sets⟩, x.k)

private lemma computableInPolyTime_vertexCoverToSetCover :
    ComputableInPolyTime vertexCoverToSetCover encVertexCoverInstance encSetCover := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime .id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime .id'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp' hG
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hV
  have hnk : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.graph.distinctVertices.length < x.k))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp' hn) hk
  have hrng : ComputableInPolyTime
      (fun x : VertexCoverInstance => List.range x.graph.distinctVertices.length)
      encVertexCoverInstance (encList encUnary) :=
    ComputableInPolyTime.range.comp' hn
  have hground : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        (List.range n).flatMap fun i =>
          ((List.range n).filter fun j =>
            decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)).map fun j =>
              Nat.pair i j)
      encVertexCoverInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hfilt : ComputableInPolyTime
        (fun p : VertexCoverInstance × ℕ =>
          (List.range p.1.graph.distinctVertices.length).filter fun j =>
            decide (p.2 < j) &&
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                (p.1.graph.distinctVertices.getD j 0))
        (encPair encVertexCoverInstance encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrng.comp' (ComputableInPolyTime.fst encVertexCoverInstance encUnary)) ?_
      have hG2 := hG.comp'
        ((ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp'
          (ComputableInPolyTime.fst (encPair encVertexCoverInstance encUnary) encUnary))
      have hV2 := hV.comp'
        ((ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp'
          (ComputableInPolyTime.fst (encPair encVertexCoverInstance encUnary) encUnary))
      have hi2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.1.2)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd encVertexCoverInstance encUnary).comp'
          (ComputableInPolyTime.fst (encPair encVertexCoverInstance encUnary) encUnary)
      have hj2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.2)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd (encPair encVertexCoverInstance encUnary) encUnary
      have hVi := ComputableInPolyTime.listGetDWithInput hV2 hi2 0
      have hVj := ComputableInPolyTime.listGetDWithInput hV2 hj2 0
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt' hi2 hj2)
        (Graph.computableInPolyTime_adjBool.comp' ((hG2.prod hVi).prod hVj))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.binary_pair.comp'
      ((ComputableInPolyTime.unary_to_binary.comp'
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd _ _)))
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        (List.range n).map fun u =>
          (List.range n).flatMap fun i =>
            ((List.range n).filter fun j =>
              decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0) &&
                (decide (u = i) || decide (u = j))).map fun j => Nat.pair i j)
      encVertexCoverInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hrng ?_
    refine ComputableInPolyTime.flatMapWithInput (hrng.comp' (ComputableInPolyTime.fst _ _)) ?_
    have hfilt : ComputableInPolyTime
        (fun p : (VertexCoverInstance × ℕ) × ℕ =>
          (List.range p.1.1.graph.distinctVertices.length).filter fun j =>
            decide (p.2 < j) &&
              p.1.1.graph.adjBool (p.1.1.graph.distinctVertices.getD p.2 0)
                (p.1.1.graph.distinctVertices.getD j 0) &&
              (decide (p.1.2 = p.2) || decide (p.1.2 = j)))
        (encPair (encPair encVertexCoverInstance encUnary) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrng.comp' ((ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp'
          (ComputableInPolyTime.fst (encPair encVertexCoverInstance encUnary) encUnary))) ?_
      have hx : ComputableInPolyTime (fun q : ((VertexCoverInstance × ℕ) × ℕ) × ℕ => q.1.1.1)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encVertexCoverInstance :=
        (ComputableInPolyTime.fst encVertexCoverInstance encUnary).comp'
          ((ComputableInPolyTime.fst (encPair encVertexCoverInstance encUnary) encUnary).comp'
            (ComputableInPolyTime.fst (encPair (encPair encVertexCoverInstance encUnary) encUnary)
              encUnary))
      have hG3 := hG.comp' hx
      have hV3 := hV.comp' hx
      have hu3 : ComputableInPolyTime (fun q : ((VertexCoverInstance × ℕ) × ℕ) × ℕ => q.1.1.2)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp'
          ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
      have hi3 : ComputableInPolyTime (fun q : ((VertexCoverInstance × ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encUnary :=
        (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
      have hj3 : ComputableInPolyTime (fun q : ((VertexCoverInstance × ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encUnary :=
        ComputableInPolyTime.snd _ _
      have hVi := ComputableInPolyTime.listGetDWithInput hV3 hi3 0
      have hVj := ComputableInPolyTime.listGetDWithInput hV3 hj3 0
      have h1 := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_lt' hi3 hj3)
        (Graph.computableInPolyTime_adjBool.comp' ((hG3.prod hVi).prod hVj))
      have h2 : ComputableInPolyTime
          (fun q : ((VertexCoverInstance × ℕ) × ℕ) × ℕ =>
            decide (q.1.1.2 = q.1.2) || decide (q.1.1.2 = q.2))
          (encPair (encPair (encPair encVertexCoverInstance encUnary) encUnary) encUnary)
          encBool :=
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.unary_beq hu3 hi3)
          (ComputableInPolyTime.unary_beq hu3 hj3)).of_enc_eq fun _ =>
            congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact ComputableInPolyTime.bool_and' h1 h2
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.binary_pair.comp'
      ((ComputableInPolyTime.unary_to_binary.comp'
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd _ _)))
  have hsys : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        (SetSystem.mk
          ((List.range n).flatMap fun i =>
            ((List.range n).filter fun j =>
              decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)).map fun j =>
                Nat.pair i j)
          ((List.range n).map fun u =>
            (List.range n).flatMap fun i =>
              ((List.range n).filter fun j =>
                decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0) &&
                  (decide (u = i) || decide (u = j))).map fun j => Nat.pair i j),
          x.k))
      encVertexCoverInstance encSetCover :=
    (encSetSystem_mk_polyTime hground hsets).prod hk
  exact (ComputableInPolyTime.ite' hnk (ComputableInPolyTime.const (⟨[0], []⟩, 0)) hsys).of_enc_eq
    fun x => by simp only [vertexCoverToSetCover, decide_eq_true_eq]

private lemma vertexCoverToSetCover_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToSetCover x ∈ SetCover := by
  rw [mem_VertexCover_iff_exists_card_le, vertexCoverToSetCover]
  set V := x.graph.distinctVertices
  set n := V.length
  have hncard : x.graph.vertices.toFinset.card = n := x.graph.length_distinctVertices.symm
  rw [hncard]
  by_cases hnk : n < x.k
  · simp only [hnk, ↓reduceIte, mem_SetCover_iff, not_le.mpr hnk, false_and, false_iff]
    rintro ⟨C, hcov, -⟩
    obtain ⟨idx, -, _⟩ := hcov 0 List.mem_cons_self
    exact Nat.not_lt_zero idx.1 idx.2
  · simp only [hnk, ↓reduceIte, Nat.le_of_not_lt hnk, true_and, mem_SetCover_iff]
    set setsList : List (List ℕ) := (List.range n).map fun u =>
      (List.range n).flatMap fun i =>
        ((List.range n).filter fun j =>
          decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0) &&
            (decide (u = i) || decide (u = j))).map fun j => Nat.pair i j
    have hsets_len : setsList.length = n := by simp [setsList]
    constructor
    · rintro ⟨S, hSV, hcov, hScard⟩
      let C : Finset (Fin setsList.length) :=
        Finset.univ.filter fun u => V.getD u.1 0 ∈ S
      refine ⟨C, fun e he => ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at he
        obtain ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl⟩ := he
        have hVi : V.getD i 0 ∈ x.graph.vertices :=
          Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        have hVj : V.getD j 0 ∈ x.graph.vertices :=
          Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
        rcases hcov _ hVi _ hVj hadj with hiS | hjS
        · refine ⟨⟨i, hsets_len ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, ?_⟩
          change Nat.pair i j ∈ setsList[i]'(hsets_len ▸ hi)
          simp only [setsList, List.getElem_map, List.getElem_range, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            Graph.adjBool_eq_true_iff]
          exact ⟨i, hi, j, ⟨hj, ⟨hij, hadj⟩, Or.inl rfl⟩, rfl⟩
        · refine ⟨⟨j, hsets_len ▸ hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩, ?_⟩
          change Nat.pair i j ∈ setsList[j]'(hsets_len ▸ hj)
          simp only [setsList, List.getElem_map, List.getElem_range, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            Graph.adjBool_eq_true_iff]
          exact ⟨i, hi, j, ⟨hj, ⟨hij, hadj⟩, Or.inr rfl⟩, rfl⟩
      · refine (Finset.card_le_card_of_injOn (fun u : Fin setsList.length => V.getD u.1 0)
          (fun u hu => (Finset.mem_filter.mp hu).2) ?_).trans hScard
        intro a _ b _ hab
        dsimp only at hab
        have ha : a.1 < n := hsets_len ▸ a.2
        have hb : b.1 < n := hsets_len ▸ b.2
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp hab)
    · rintro ⟨C, hcov, hCcard⟩
      let S : Finset ℕ := C.image fun u => V.getD u.1 0
      refine ⟨S, fun v hv => ?_, fun u hu v hv hadj => ?_, Finset.card_image_le.trans hCcard⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
        have hw : w.1 < n := hsets_len ▸ w.2
        exact Graph.mem_distinctVertices.mp
          (by rw [List.getD_eq_getElem _ _ hw]; exact List.getElem_mem hw)
      · obtain ⟨i, hi, hVi⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
        obtain ⟨j, hj, hVj⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
        have hij_ne : i ≠ j := fun h => hadj.ne (by subst h; exact hVi.symm.trans hVj)
        have hcase : ∀ a b : ℕ, (ha : a < n) → (hb : b < n) → a < b →
            x.graph.toSimpleGraph.Adj (V.getD a 0) (V.getD b 0) →
            V.getD a 0 ∈ S ∨ V.getD b 0 ∈ S := by
          intro a b ha hb hab hadj'
          have hmem : Nat.pair a b ∈ (List.range n).flatMap fun i =>
              ((List.range n).filter fun j =>
                decide (i < j) && x.graph.adjBool (V.getD i 0) (V.getD j 0)).map fun j =>
                  Nat.pair i j := by
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
            exact ⟨a, ha, b, ⟨hb, hab, hadj'⟩, rfl⟩
          obtain ⟨w, hwC, hwin⟩ := hcov _ hmem
          change Nat.pair a b ∈ setsList[w.1]'w.2 at hwin
          simp only [setsList, List.getElem_map, List.getElem_range, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            at hwin
          obtain ⟨a', -, b', ⟨-, -, hw_eq⟩, hpair⟩ := hwin
          obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hpair
          rcases hw_eq with rfl | rfl
          · exact Or.inl (Finset.mem_image.mpr ⟨w, hwC, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨w, hwC, rfl⟩)
        have hVi' : V.getD i 0 = u := by rw [List.getD_eq_getElem _ _ hi, hVi]
        have hVj' : V.getD j 0 = v := by rw [List.getD_eq_getElem _ _ hj, hVj]
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · rw [← hVi', ← hVj'] at hadj ⊢; exact hcase i j hi hj hlt hadj
        · rw [← hVi', ← hVj'] at hadj ⊢; exact (hcase j i hj hi hgt hadj.symm).symm

/-- Unweighted `SetCover` is `NP`-hard (by polynomial-time reduction from `VertexCover`). -/
theorem SetCover_npHard : NPHard encSetCover SetCover :=
  VertexCover_npHard.trans
    ⟨vertexCoverToSetCover, computableInPolyTime_vertexCoverToSetCover,
      vertexCoverToSetCover_mem_iff⟩


section OrPi2ToSetCover

/-! #### Polynomial-time certificate for `orPi2ToSetCover` and `wcs2ToSetCover` -/

private lemma computableInPolyTime_evalOrPi2_false :
    ComputableInPolyTime (fun F : OrPi2 => evalOrPi2 (fun _ => false) F) encOrPi2 encBool := by
  have hlit : ComputableInPolyTime (fun l : Lit => evalLit (fun _ => false) l) encLit encBool :=
    (ComputableInPolyTime.beq (ComputableInPolyTime.const false)
      (ComputableInPolyTime.snd encNat encBool)).of_enc_eq fun _ => rfl
  have hterm : ComputableInPolyTime (fun t : Term => evalTerm (fun _ => false) t)
      encTerm encBool :=
    (ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
      (hlit.comp' (ComputableInPolyTime.snd encTerm encLit))).of_enc_eq fun _ => rfl
  have hcl : ComputableInPolyTime (fun cl : Clause => evalClause (fun _ => false) cl)
      encClause encBool :=
    (ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
      (hterm.comp' (ComputableInPolyTime.snd encClause encTerm))).of_enc_eq fun _ => rfl
  have hpi : ComputableInPolyTime (fun p : Pi2 => evalPi2 (fun _ => false) p) encPi2 encBool :=
    (ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
      (hcl.comp' (ComputableInPolyTime.snd encPi2 encClause))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
    (hpi.comp' (ComputableInPolyTime.snd encOrPi2 encPi2))).of_enc_eq fun _ => rfl

private abbrev LIn := (ℕ × (List ℕ × List ℕ)) × Lit
private abbrev encLIn : LIn ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encLit

private lemma computableInPolyTime_litWitnessed :
    ComputableInPolyTime (fun q : LIn => litWitnessed q.1.1 q.1.2.1 q.1.2.2 q.2)
      encLIn encBool := by
  have hAlen : ComputableInPolyTime (fun q : LIn => q.1.2.1.length) encLIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp'
      ((ComputableInPolyTime.fst _ _).comp'
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hrng := ComputableInPolyTime.range.comp' hAlen
  have hpol : ComputableInPolyTime (fun q : LIn => q.2.2) encLIn encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp' (ComputableInPolyTime.snd _ _)
  have hk1 : ComputableInPolyTime (fun r : LIn × ℕ => r.1.1.1) (encPair encLIn encUnary) encUnary :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
  have hA1 : ComputableInPolyTime (fun r : LIn × ℕ => r.1.1.2.1)
      (encPair encLIn encUnary) (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hV1 : ComputableInPolyTime (fun r : LIn × ℕ => r.1.1.2.2)
      (encPair encLIn encUnary) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp'
      ((ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
  have hl1 : ComputableInPolyTime (fun r : LIn × ℕ => r.1.2.1) (encPair encLIn encUnary) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp'
      ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _))
  have hp1 : ComputableInPolyTime (fun r : LIn × ℕ => r.2) (encPair encLIn encUnary) encUnary :=
    ComputableInPolyTime.snd encLIn encUnary
  have hAp := ComputableInPolyTime.listGetDWithInput hA1 hp1 0
  have hVp := ComputableInPolyTime.listGetDWithInput hV1 hp1 0
  have hVp_bin := ComputableInPolyTime.unary_to_binary.comp' hVp
  have hpos_inner : ComputableInPolyTime
      (fun r : LIn × ℕ => decide (r.1.1.2.2.getD r.2 0 = r.1.2.1))
      (encPair encLIn encUnary) encBool :=
    (ComputableInPolyTime.beq hVp_bin hl1).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hpos : ComputableInPolyTime
      (fun q : LIn => (List.range q.1.2.1.length).any fun p => decide (q.1.2.2.getD p 0 = q.2.1))
      encLIn encBool :=
    ComputableInPolyTime.anyWithInput hrng hpos_inner
  have hneg1 : ComputableInPolyTime
      (fun q : LIn => (List.range q.1.2.1.length).any fun p =>
        decide (q.1.2.1.getD p 0 = 0 ∧ q.2.1 < q.1.2.2.getD p 0))
      encLIn encBool :=
    ComputableInPolyTime.anyWithInput hrng
      ((ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hAp (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.binary_lt' hl1 hVp_bin)).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp)))
  have hneg2 : ComputableInPolyTime
      (fun q : LIn => (List.range q.1.2.1.length).any fun p =>
        decide (q.1.2.1.getD p 0 + 1 = q.1.1 ∧ q.1.2.2.getD p 0 < q.2.1))
      encLIn encBool :=
    ComputableInPolyTime.anyWithInput hrng
      ((ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_add' hAp (ComputableInPolyTime.const 1)) hk1)
        (ComputableInPolyTime.binary_lt' hVp_bin hl1)).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp)))
  have hneg3 : ComputableInPolyTime
      (fun q : LIn => (List.range q.1.2.1.length).any fun p =>
        (List.range q.1.2.1.length).any fun q' =>
          decide (q.1.2.1.getD p 0 + 1 = q.1.2.1.getD q' 0 ∧
            q.1.2.2.getD p 0 < q.2.1 ∧ q.2.1 < q.1.2.2.getD q' 0))
      encLIn encBool := by
    refine ComputableInPolyTime.anyWithInput hrng ?_
    refine ComputableInPolyTime.anyWithInput (hrng.comp' (ComputableInPolyTime.fst _ _)) ?_
    have hA2 := hA1.comp' (ComputableInPolyTime.fst (encPair encLIn encUnary) encUnary)
    have hV2 := hV1.comp' (ComputableInPolyTime.fst (encPair encLIn encUnary) encUnary)
    have hl2 := hl1.comp' (ComputableInPolyTime.fst (encPair encLIn encUnary) encUnary)
    have hp2 := hp1.comp' (ComputableInPolyTime.fst (encPair encLIn encUnary) encUnary)
    have hq2 := ComputableInPolyTime.snd (encPair encLIn encUnary) encUnary
    have hAp2 := ComputableInPolyTime.listGetDWithInput hA2 hp2 0
    have hAq2 := ComputableInPolyTime.listGetDWithInput hA2 hq2 0
    have hVp2_bin :=
      ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.listGetDWithInput hV2 hp2 0)
    have hVq2_bin :=
      ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.listGetDWithInput hV2 hq2 0)
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.unary_add' hAp2 (ComputableInPolyTime.const 1)) hAq2)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' hVp2_bin hl2)
        (ComputableInPolyTime.binary_lt' hl2 hVq2_bin))).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact (ComputableInPolyTime.ite' hpol hpos
    (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hneg1 hneg2) hneg3)).of_enc_eq
      fun _ => rfl

private lemma computableInPolyTime_clauseWitnessed :
    ComputableInPolyTime
      (fun q : ((ℕ × (List ℕ × List ℕ)) × Clause) => clauseWitnessed q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encClause)
      encBool := by
  have hterm : ComputableInPolyTime
      (fun q : (ℕ × (List ℕ × List ℕ)) × Term => termWitnessed q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encTerm)
      encBool :=
    (ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_litWitnessed.comp'
        (((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _)
    (hterm.comp' (((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_eColor :
    ComputableInPolyTime eColor encUnary encNat := by
  have heq : eColor = fun a => 6 * a + 1 := rfl
  rw [heq]; fun_prop

private lemma computableInPolyTime_eGe :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => eGe p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  have heq : (fun p : (ℕ × ℕ) × ℕ => eGe p.1.1 p.1.2 p.2) =
      fun p => 6 * Nat.pair p.1.1 (Nat.pair p.1.2 p.2) + 2 := rfl
  rw [heq]; fun_prop

private lemma computableInPolyTime_eLe :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => eLe p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  have heq : (fun p : (ℕ × ℕ) × ℕ => eLe p.1.1 p.1.2 p.2) =
      fun p => 6 * Nat.pair p.1.1 (Nat.pair p.1.2 p.2) + 3 := rfl
  rw [heq]; fun_prop

private lemma computableInPolyTime_eLt :
    ComputableInPolyTime (fun p : ℕ × ℕ => eLt p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  have heq : (fun p : ℕ × ℕ => eLt p.1 p.2) = fun p => 6 * Nat.pair p.1 p.2 + 4 := rfl
  rw [heq]; fun_prop

private lemma computableInPolyTime_eClause :
    ComputableInPolyTime (fun p : ℕ × ℕ => eClause p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  have heq : (fun p : ℕ × ℕ => eClause p.1 p.2) = fun p => 6 * Nat.pair p.1 p.2 + 5 := rfl
  rw [heq]; fun_prop

attribute [local fun_prop] computableInPolyTime_eColor computableInPolyTime_eGe
  computableInPolyTime_eLe computableInPolyTime_eLt computableInPolyTime_eClause
  computableInPolyTime_clauseWitnessed

private abbrev SCIn := (ℕ × ℕ) × OrPi2
private abbrev encSCIn : SCIn ↪ List Bool := encPair (encPair encUnary encUnary) encOrPi2

private abbrev BIn := (SCIn × ℕ) × List ℕ
private abbrev encBIn : BIn ↪ List Bool := encPair (encPair encSCIn encUnary) (encList encUnary)

private lemma computableInPolyTime_scGround (c : ℕ) :
    ComputableInPolyTime (fun q : SCIn => scGround c q.1.1 q.1.2 q.2)
      encSCIn (encList encNat) := by
  have hidx : ComputableInPolyTime (fun q : SCIn => (List.range q.1.2).listsUpTo (2 * c))
      encSCIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) (2 * c)
  have hidxLen : ComputableInPolyTime
      (fun q : SCIn => ((List.range q.1.2).listsUpTo (2 * c)).length) encSCIn encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp' hidx
  have h1 : ComputableInPolyTime
      (fun q : SCIn => (List.range ((List.range q.1.2).listsUpTo (2 * c)).length).map eColor)
      encSCIn (encList encNat) :=
    (ComputableInPolyTime.map computableInPolyTime_eColor).comp'
      (ComputableInPolyTime.range.comp' hidxLen)
  have h2 : ComputableInPolyTime
      (fun q : SCIn => (List.range ((List.range q.1.2).listsUpTo (2 * c)).length).flatMap
        fun aIdx =>
          (List.range (((List.range q.1.2).listsUpTo (2 * c)).getD aIdx []).length).flatMap
            fun p => (List.range q.1.1).flatMap fun t => [eGe aIdx p t, eLe aIdx p t])
      encSCIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hidxLen) ?_
    have hA : ComputableInPolyTime
        (fun r : SCIn × ℕ => ((List.range r.1.1.2).listsUpTo (2 * c)).getD r.2 [])
        (encPair encSCIn encUnary) (encList encUnary) :=
      ComputableInPolyTime.listGetDWithInput (hidx.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encUnary).comp' hA)) ?_
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have haIdx : ComputableInPolyTime (fun p : ((SCIn × ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair (encPair encSCIn encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
    have hp : ComputableInPolyTime (fun p : ((SCIn × ℕ) × ℕ) × ℕ => p.1.2)
        (encPair (encPair (encPair encSCIn encUnary) encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun p : ((SCIn × ℕ) × ℕ) × ℕ => p.2)
        (encPair (encPair (encPair encSCIn encUnary) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hge := computableInPolyTime_eGe.comp' ((haIdx.prod hp).prod ht)
    have hle := computableInPolyTime_eLe.comp' ((haIdx.prod hp).prod ht)
    exact ComputableInPolyTime.cons' hge
      (ComputableInPolyTime.cons' hle (ComputableInPolyTime.const []))
  have h3 : ComputableInPolyTime
      (fun q : SCIn => (List.range (q.1.2 - 1)).flatMap fun a =>
        (List.range q.1.1).map fun t => eLt a t) encSCIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime
      (fun q : SCIn => (List.range q.2.length).flatMap fun α =>
        (List.range (q.2.getD α []).length).map fun i => eClause α i)
      encSCIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hFα : ComputableInPolyTime (fun r : SCIn × ℕ => r.1.2.getD r.2 [])
        (encPair encSCIn encUnary) encPi2 :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encClause).comp' hFα))
      (by fun_prop)
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.const [eSel]) h1) h2) h3)
    h4).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_selectorSet :
    ComputableInPolyTime (fun r : OrPi2 × ℕ => selectorSet r.1 r.2)
      (encPair encOrPi2 encUnary) (encList encNat) := by
  have hbody : ComputableInPolyTime
      (fun r : OrPi2 × ℕ =>
        eSel :: (List.range r.1.length).flatMap fun α' =>
          if α' == r.2 then []
          else (List.range (r.1.getD α' []).length).map fun i => eClause α' i)
      (encPair encOrPi2 encUnary) (encList encNat) := by
    refine ComputableInPolyTime.cons' (ComputableInPolyTime.const eSel) ?_
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have heq : ComputableInPolyTime (fun s : (OrPi2 × ℕ) × ℕ => s.2 == s.1.2)
        (encPair (encPair encOrPi2 encUnary) encUnary) encBool :=
      ComputableInPolyTime.unary_beq (by fun_prop) (by fun_prop)
    have hFα' : ComputableInPolyTime (fun s : (OrPi2 × ℕ) × ℕ => s.1.1.getD s.2 [])
        (encPair (encPair encOrPi2 encUnary) encUnary) encPi2 :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    have hmap : ComputableInPolyTime
        (fun s : (OrPi2 × ℕ) × ℕ =>
          (List.range (s.1.1.getD s.2 []).length).map fun i => eClause s.2 i)
        (encPair (encPair encOrPi2 encUnary) encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encClause).comp' hFα'))
        (by fun_prop)
    exact ComputableInPolyTime.ite' heq (ComputableInPolyTime.const []) hmap
  exact hbody.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_bracketSet (c : ℕ) :
    ComputableInPolyTime
      (fun r : BIn => bracketSet c r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      encBIn (encList encNat) := by
  have hidx : ComputableInPolyTime (fun r : BIn => (List.range r.1.1.1.2).listsUpTo (2 * c))
      encBIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) (2 * c)
  have hA : ComputableInPolyTime
      (fun r : BIn => ((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 [])
      encBIn (encList encUnary) :=
    ComputableInPolyTime.listGetDWithInput hidx (by fun_prop) []
  have hpart1 : ComputableInPolyTime (fun r : BIn => [eColor r.1.2]) encBIn (encList encNat) := by
    fun_prop
  have hpart2 : ComputableInPolyTime
      (fun r : BIn =>
        (List.range (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []).length).flatMap
          fun p => (List.range r.1.1.1.1).flatMap fun t =>
            (if t ≤ r.2.getD p 0 then [eGe r.1.2 p t] else []) ++
            (if r.2.getD p 0 ≤ t then [eLe r.1.2 p t] else []))
      encBIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encUnary).comp' hA)) ?_
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hvp : ComputableInPolyTime (fun q : (BIn × ℕ) × ℕ => q.1.1.2.getD q.1.2 0)
        (encPair (encPair encBIn encUnary) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp'
          ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)) 0
    have haIdx : ComputableInPolyTime (fun q : (BIn × ℕ) × ℕ => q.1.1.1.2)
        (encPair (encPair encBIn encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp'
        ((ComputableInPolyTime.fst _ _).comp'
          ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
    have hp : ComputableInPolyTime (fun q : (BIn × ℕ) × ℕ => q.1.2)
        (encPair (encPair encBIn encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun q : (BIn × ℕ) × ℕ => q.2)
        (encPair (encPair encBIn encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have h1 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' ht hvp)
      (ComputableInPolyTime.cons' (computableInPolyTime_eGe.comp' ((haIdx.prod hp).prod ht))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    have h2 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' hvp ht)
      (ComputableInPolyTime.cons' (computableInPolyTime_eLe.comp' ((haIdx.prod hp).prod ht))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.listAppend' h1 h2).of_enc_eq fun _ => by simp
  have hpart3 : ComputableInPolyTime
      (fun r : BIn =>
        let idxLists := (List.range r.1.1.1.2).listsUpTo (2 * c)
        let A := idxLists.getD r.1.2 []
        if A.length == 1 then
          let a := A.getD 0 0
          let s := r.2.getD 0 0
          (List.range idxLists.length).flatMap (fun aIdx' =>
            (List.range (idxLists.getD aIdx' []).length).flatMap fun p =>
              if (idxLists.getD aIdx' []).getD p 0 == a then
                (List.range r.1.1.1.1).flatMap fun t =>
                  (if s < t then [eGe aIdx' p t] else []) ++
                  (if t < s then [eLe aIdx' p t] else [])
              else []) ++
          (List.range r.1.1.1.1).flatMap fun t =>
            (if a + 1 < r.1.1.1.2 ∧ s < t then [eLt a t] else []) ++
            (if 0 < a ∧ t < s then [eLt (a - 1) t] else [])
        else [])
      encBIn (encList encNat) := by
    have hlen1 : ComputableInPolyTime
        (fun r : BIn => (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []).length == 1)
        encBIn encBool :=
      ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encUnary).comp' hA)
        (ComputableInPolyTime.const 1)
    have ha : ComputableInPolyTime
        (fun r : BIn => (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []).getD 0 0)
        encBIn encUnary :=
      ComputableInPolyTime.listGetDWithInput hA (ComputableInPolyTime.const 0) 0
    have hs : ComputableInPolyTime (fun r : BIn => r.2.getD 0 0) encBIn encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) 0
    have h3a : ComputableInPolyTime
        (fun r : BIn =>
          (List.range ((List.range r.1.1.1.2).listsUpTo (2 * c)).length).flatMap fun aIdx' =>
            (List.range (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD aIdx' []).length).flatMap
              fun p =>
                if (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD aIdx' []).getD p 0 ==
                    (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []).getD 0 0 then
                  (List.range r.1.1.1.1).flatMap fun t =>
                    (if r.2.getD 0 0 < t then [eGe aIdx' p t] else []) ++
                    (if t < r.2.getD 0 0 then [eLe aIdx' p t] else [])
                else [])
        encBIn (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list _).comp' hidx)) ?_
      have hA' : ComputableInPolyTime
          (fun q : BIn × ℕ => ((List.range q.1.1.1.1.2).listsUpTo (2 * c)).getD q.2 [])
          (encPair encBIn encUnary) (encList encUnary) :=
        ComputableInPolyTime.listGetDWithInput (hidx.comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) []
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp'
          ((ComputableInPolyTime.length_list encUnary).comp' hA')) ?_
      have hcond : ComputableInPolyTime
          (fun q : (BIn × ℕ) × ℕ =>
            (((List.range q.1.1.1.1.1.2).listsUpTo (2 * c)).getD q.1.2 []).getD q.2 0 ==
              (((List.range q.1.1.1.1.1.2).listsUpTo (2 * c)).getD q.1.1.1.2 []).getD 0 0)
          (encPair (encPair encBIn encUnary) encUnary) encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.listGetDWithInput (hA'.comp' (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _) 0)
          (ha.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)))
      have hinner : ComputableInPolyTime
          (fun q : (BIn × ℕ) × ℕ =>
            (List.range q.1.1.1.1.1.1).flatMap fun t =>
              (if q.1.1.2.getD 0 0 < t then [eGe q.1.2 q.2 t] else []) ++
              (if t < q.1.1.2.getD 0 0 then [eLe q.1.2 q.2 t] else []))
          (encPair (encPair encBIn encUnary) encUnary) (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
        have hs' : ComputableInPolyTime
            (fun w : ((BIn × ℕ) × ℕ) × ℕ => w.1.1.1.2.getD 0 0)
            (encPair (encPair (encPair encBIn encUnary) encUnary) encUnary) encUnary :=
          hs.comp' ((ComputableInPolyTime.fst encBIn encUnary).comp'
            ((ComputableInPolyTime.fst (encPair encBIn encUnary) encUnary).comp'
              (ComputableInPolyTime.fst (encPair (encPair encBIn encUnary) encUnary) encUnary)))
        have ha' : ComputableInPolyTime (fun w : ((BIn × ℕ) × ℕ) × ℕ => w.1.1.2)
            (encPair (encPair (encPair encBIn encUnary) encUnary) encUnary) encUnary :=
          (ComputableInPolyTime.snd _ _).comp'
            ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))
        have hp' : ComputableInPolyTime (fun w : ((BIn × ℕ) × ℕ) × ℕ => w.1.2)
            (encPair (encPair (encPair encBIn encUnary) encUnary) encUnary) encUnary :=
          (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
        have ht' : ComputableInPolyTime (fun w : ((BIn × ℕ) × ℕ) × ℕ => w.2)
            (encPair (encPair (encPair encBIn encUnary) encUnary) encUnary) encUnary :=
          ComputableInPolyTime.snd _ _
        have h1 := ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_lt' hs' ht')
          (ComputableInPolyTime.cons' (computableInPolyTime_eGe.comp' ((ha'.prod hp').prod ht'))
            (ComputableInPolyTime.const []))
          (ComputableInPolyTime.const [])
        have h2 := ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_lt' ht' hs')
          (ComputableInPolyTime.cons' (computableInPolyTime_eLe.comp' ((ha'.prod hp').prod ht'))
            (ComputableInPolyTime.const []))
          (ComputableInPolyTime.const [])
        exact (ComputableInPolyTime.listAppend' h1 h2).of_enc_eq fun _ => by simp
      exact ComputableInPolyTime.ite' hcond hinner (ComputableInPolyTime.const [])
    have h3b : ComputableInPolyTime
        (fun r : BIn =>
          let a := (((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []).getD 0 0
          let s := r.2.getD 0 0
          (List.range r.1.1.1.1).flatMap fun t =>
            (if a + 1 < r.1.1.1.2 ∧ s < t then [eLt a t] else []) ++
            (if 0 < a ∧ t < s then [eLt (a - 1) t] else []))
        encBIn (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
      have ha' := ha.comp' (ComputableInPolyTime.fst encBIn encUnary)
      have hs' := hs.comp' (ComputableInPolyTime.fst encBIn encUnary)
      have hk' : ComputableInPolyTime (fun q : BIn × ℕ => q.1.1.1.1.2)
          (encPair encBIn encUnary) encUnary :=
        (ComputableInPolyTime.snd encUnary encUnary).comp'
          ((ComputableInPolyTime.fst _ _).comp'
            ((ComputableInPolyTime.fst _ _).comp'
              ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))))
      have ht' : ComputableInPolyTime (fun q : BIn × ℕ => q.2)
          (encPair encBIn encUnary) encUnary :=
        ComputableInPolyTime.snd encBIn encUnary
      have hc1 : ComputableInPolyTime
          (fun q : BIn × ℕ =>
            decide ((((List.range q.1.1.1.1.2).listsUpTo (2 * c)).getD q.1.1.2 []).getD 0 0 + 1 <
              q.1.1.1.1.2 ∧ q.1.2.getD 0 0 < q.2)) (encPair encBIn encUnary) encBool :=
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt'
            (ComputableInPolyTime.unary_add' ha' (ComputableInPolyTime.const 1)) hk')
          (ComputableInPolyTime.unary_lt' hs' ht')).of_enc_eq fun _ => by simp
      have hc2 : ComputableInPolyTime
          (fun q : BIn × ℕ =>
            decide (0 < (((List.range q.1.1.1.1.2).listsUpTo (2 * c)).getD q.1.1.2 []).getD 0 0 ∧
              q.2 < q.1.2.getD 0 0)) (encPair encBIn encUnary) encBool :=
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) ha')
          (ComputableInPolyTime.unary_lt' ht' hs')).of_enc_eq fun _ => by simp
      have h1 := ComputableInPolyTime.ite' hc1
        (ComputableInPolyTime.cons'
          (computableInPolyTime_eLt.comp' (ha'.prod (ComputableInPolyTime.snd _ _)))
          (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const [])
      have h2 := ComputableInPolyTime.ite' hc2
        (ComputableInPolyTime.cons'
          (computableInPolyTime_eLt.comp'
            ((ComputableInPolyTime.unary_sub.comp'
              (ha'.prod (ComputableInPolyTime.const 1))).prod (ComputableInPolyTime.snd _ _)))
          (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const [])
      exact (ComputableInPolyTime.listAppend' h1 h2).of_enc_eq fun _ => by simp
    exact ComputableInPolyTime.ite' hlen1 (ComputableInPolyTime.listAppend' h3a h3b)
      (ComputableInPolyTime.const [])
  have hpart4 : ComputableInPolyTime
      (fun r : BIn =>
        let A := ((List.range r.1.1.1.2).listsUpTo (2 * c)).getD r.1.2 []
        (List.range r.1.1.2.length).flatMap fun α =>
          (List.range (r.1.1.2.getD α []).length).flatMap fun i =>
            if clauseWitnessed r.1.1.1.2 A r.2 ((r.1.1.2.getD α []).getD i []) then
              [eClause α i]
            else [])
      encBIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hFα : ComputableInPolyTime (fun q : BIn × ℕ => q.1.1.1.2.getD q.2 [])
        (encPair encBIn encUnary) encPi2 :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encClause).comp' hFα)) ?_
    have hcl : ComputableInPolyTime
        (fun q : (BIn × ℕ) × ℕ => (q.1.1.1.1.2.getD q.1.2 []).getD q.2 [])
        (encPair (encPair encBIn encUnary) encUnary) encClause :=
      ComputableInPolyTime.listGetDWithInput (hFα.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    have hcw : ComputableInPolyTime
        (fun q : (BIn × ℕ) × ℕ =>
          clauseWitnessed q.1.1.1.1.1.2
            (((List.range q.1.1.1.1.1.2).listsUpTo (2 * c)).getD q.1.1.1.2 [])
            q.1.1.2 ((q.1.1.1.1.2.getD q.1.2 []).getD q.2 []))
        (encPair (encPair encBIn encUnary) encUnary) encBool :=
      computableInPolyTime_clauseWitnessed.comp'
        (((by fun_prop :
            ComputableInPolyTime (fun q : (BIn × ℕ) × ℕ => q.1.1.1.1.1.2) _ encUnary).prod
          ((hA.comp' ((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _))).prod
            (by fun_prop))).prod hcl)
    exact ComputableInPolyTime.ite' hcw (by fun_prop) (ComputableInPolyTime.const [])
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hpart1 hpart2) hpart3) hpart4).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_scSets (c : ℕ) :
    ComputableInPolyTime (fun q : SCIn => scSets c q.1.1 q.1.2 q.2)
      encSCIn (encList (encList encNat)) := by
  have hidx : ComputableInPolyTime (fun q : SCIn => (List.range q.1.2).listsUpTo (2 * c))
      encSCIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) (2 * c)
  have hallVals : ComputableInPolyTime (fun q : SCIn => (List.range q.1.1).listsUpTo (2 * c))
      encSCIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) (2 * c)
  have hsel : ComputableInPolyTime
      (fun q : SCIn => (List.range q.2.length).map (selectorSet q.2))
      encSCIn (encList (encList encNat)) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      (computableInPolyTime_selectorSet.comp'
        (((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))
  have hbr : ComputableInPolyTime
      (fun q : SCIn =>
        (List.range ((List.range q.1.2).listsUpTo (2 * c)).length).flatMap fun aIdx =>
          (((List.range q.1.1).listsUpTo (2 * c)).filter fun vals =>
            vals.length == (((List.range q.1.2).listsUpTo (2 * c)).getD aIdx []).length).map
              fun vals => bracketSet c q.1.1 q.1.2 q.2 aIdx vals)
      encSCIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list _).comp' hidx)) ?_
    have hA : ComputableInPolyTime
        (fun r : SCIn × ℕ => ((List.range r.1.1.2).listsUpTo (2 * c)).getD r.2 [])
        (encPair encSCIn encUnary) (encList encUnary) :=
      ComputableInPolyTime.listGetDWithInput (hidx.comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    have hfilt : ComputableInPolyTime
        (fun r : SCIn × ℕ =>
          ((List.range r.1.1.1).listsUpTo (2 * c)).filter fun vals =>
            vals.length == (((List.range r.1.1.2).listsUpTo (2 * c)).getD r.2 []).length)
        (encPair encSCIn encUnary) (encList (encList encUnary)) := by
      refine ComputableInPolyTime.filterWithInput (hallVals.comp' (ComputableInPolyTime.fst _ _)) ?_
      exact ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list encUnary).comp' (ComputableInPolyTime.snd _ _))
        (((ComputableInPolyTime.length_list encUnary).comp' hA).comp'
          (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.mapWithInput hfilt (computableInPolyTime_bracketSet c)
  exact (ComputableInPolyTime.listAppend' hsel hbr).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_wcs2ToSetCover (d : ℕ) :
    ComputableInPolyTime (wcs2ToSetCover d) (encWCS 2 d) encSetCover := by
  have hn : ComputableInPolyTime (fun x : WCSInstance 2 d => x.circuit.toCircuit.1)
      (encWCS 2 d) encUnary :=
    WeftCircuit.computableInPolyTime_numInputs (encWCS_circuit_polyTime .id')
  have hgates : ComputableInPolyTime (fun x : WCSInstance 2 d => x.circuit.toCircuit.2.code.1)
      (encWCS 2 d) (encList (Circuit.encGate encOp)) :=
    WeftCircuit.computableInPolyTime_gates (encWCS_circuit_polyTime .id')
  have houts : ComputableInPolyTime (fun x : WCSInstance 2 d => x.circuit.toCircuit.2.code.2)
      (encWCS 2 d) (encList encNat) :=
    WeftCircuit.computableInPolyTime_outputs (encWCS_circuit_polyTime .id')
  have ho : ComputableInPolyTime (fun x : WCSInstance 2 d => x.circuit.toCircuit.2.code.2.getD 0 0)
      (encWCS 2 d) encNat :=
    ComputableInPolyTime.listGetDWithInput houts (ComputableInPolyTime.const 0) 0
  have hk : ComputableInPolyTime (fun x : WCSInstance 2 d => x.weight) (encWCS 2 d) encNat :=
    encWCS_weight_polyTime .id'
  have hF : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true)
      (encWCS 2 d) encOrPi2 :=
    (computableInPolyTime_toOrPi2 d).comp'
      ((hn.prod hgates).prod (ho.prod (ComputableInPolyTime.const true)))
  have hnk : ComputableInPolyTime
      (fun x : WCSInstance 2 d => decide (x.circuit.toCircuit.1 < x.weight)) (encWCS 2 d) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp' hn) hk
  have hk0 : ComputableInPolyTime (fun x : WCSInstance 2 d => x.weight == 0) (encWCS 2 d) encBool :=
    ComputableInPolyTime.beq hk (ComputableInPolyTime.const 0)
  have hkUn : ComputableInPolyTime
      (fun x : WCSInstance 2 d => min x.circuit.toCircuit.1 x.weight) (encWCS 2 d) encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hk
  have hscIn : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        ((x.circuit.toCircuit.1, min x.circuit.toCircuit.1 x.weight),
          toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
            (x.circuit.toCircuit.2.code.2.getD 0 0) true))
      (encWCS 2 d) encSCIn :=
    (hn.prod hkUn).prod hF
  have hmain : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        let k' := min x.circuit.toCircuit.1 x.weight
        let F := toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true
        (SetSystem.mk (scGround (2 ^ d) x.circuit.toCircuit.1 k' F)
          (scSets (2 ^ d) x.circuit.toCircuit.1 k' F),
          1 + ((List.range k').listsUpTo (2 * 2 ^ d)).length))
      (encWCS 2 d) encSetCover := by
    have hsys := encSetSystem_mk_polyTime
      ((computableInPolyTime_scGround (2 ^ d)).comp' hscIn)
      ((computableInPolyTime_scSets (2 ^ d)).comp' hscIn)
    have hbud : ComputableInPolyTime
        (fun x : WCSInstance 2 d =>
          1 + ((List.range (min x.circuit.toCircuit.1 x.weight)).listsUpTo (2 * 2 ^ d)).length)
        (encWCS 2 d) encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
          ((ComputableInPolyTime.length_list _).comp'
            (ComputableInPolyTime.listsUpTo (ComputableInPolyTime.range.comp' hkUn) (2 * 2 ^ d))))
    exact hsys.prod hbud
  have hzeroBranch : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        if evalOrPi2 (fun _ => false)
            (toOrPi2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
              (x.circuit.toCircuit.2.code.2.getD 0 0) true) then
          ((⟨[], []⟩ : SetSystem), 0)
        else ((⟨[0], []⟩ : SetSystem), 0))
      (encWCS 2 d) encSetCover :=
    ComputableInPolyTime.ite' (computableInPolyTime_evalOrPi2_false.comp' hF)
      (ComputableInPolyTime.const ((⟨[], []⟩ : SetSystem), 0))
      (ComputableInPolyTime.const ((⟨[0], []⟩ : SetSystem), 0))
  have htotal := ComputableInPolyTime.ite' hnk
    (ComputableInPolyTime.const ((⟨[0], []⟩ : SetSystem), 0))
    (ComputableInPolyTime.ite' hk0 hzeroBranch hmain)
  exact htotal.of_enc_eq fun x => congrArg encSetCover (wcs2ToSetCover_eq_branches d x).symm

/-- **Main theorem (`SetCover` is `W[2]`-hard)**: unweighted `SetCover`, parameterized by the
cover-size bound `Prod.snd`, is `W[2]`-hard under fpt-reductions (`Cslib.Complexity.WHard 2`). -/
theorem SetCover_w2Hard : WHard 2 encSetCover Prod.snd SetCover := by
  rw [wHard_iff]
  intro d
  refine FPTReducible.of_computableInPolyTime (f := wcs2ToSetCover d)
    (computableInPolyTime_wcs2ToSetCover d)
    (h := fun k => 1 + ((List.range k).listsUpTo (2 * 2 ^ d)).length) ?_ ?_
  · exact wcs2ToSetCover_snd_le d
  · intro x
    rw [mem_WCS, wcs2ToSetCover_eq_orPi2]
    set n := x.circuit.toCircuit.1
    set c := x.circuit.toCircuit.2
    have ho : c.code.2.getD 0 0 = (c.outputs 0).toNat := by simp [Circuit.code]
    have hwidth : ∀ p ∈ toOrPi2 d n c.code.1 (c.code.2.getD 0 0) true,
        ∀ cl ∈ p, ∀ t ∈ cl, t.length ≤ 2 ^ d :=
      term_len_toOrPi2 d n c.code.1 (c.code.2.getD 0 0) true
    rw [orPi2ToSetCover_mem_iff (Nat.one_le_two_pow) hwidth]
    have hcode : Program.IsCodeFrom signature n 0 c.code.1 := c.isCodeFrom_code
    have hout_lt : (c.outputs 0).toNat < n + c.code.1.length := c.toNat_outputs_lt 0
    have hdep : (depthVec n c.code.1).getD (c.outputs 0).toNat 0 ≤ d := by
      rw [Circuit.getD_evalCode_depthInterpretation 1 c 0, Program.wireDepthsWith_one]
      exact (c.outputDepths_le_depth 0).trans x.circuit.depth_le
    have hweft : (weftVec n c.code.1).getD (c.outputs 0).toNat 0 ≤ 2 := by
      rw [Circuit.getD_evalCode_depthInterpretation (largeGateCost signature) c 0]
      exact (Circuit.weft_le_iff c).mp x.circuit.weft_le 0
    refine exists_congr fun v => and_congr_right fun _ => ?_
    have hv_len : (List.ofFn v).length = n := by simp [n]
    have hev := eval_toOrPi2 hcode hv_len d (c.outputs 0).toNat true hout_lt hdep hweft
    have hfn : (fun i => (List.ofFn v).getD i false) =
        (fun i => if h : i < n then v ⟨i, h⟩ else false) := by
      funext i
      by_cases hi : i < n
      · simp [n, hi]
      · simp [n, hi]
    rw [ho, ← hfn, hev, beq_true, ← Circuit.eval_eq_getD c interpretation false v 0]

end OrPi2ToSetCover

end Papers.arxiv_2012_10036
