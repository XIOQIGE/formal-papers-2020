module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12291.RecursiveGadgetCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Two-Path-Restricted Robust Network Design (Theorem 5.1 and Corollary 5.1)

This module formalizes Section 5 of Al-Najjar, Ben-Ameur, and Leguay (`arXiv:2009.12291`),
constructing the two-path-restricted gadget `G'` (`twoPathGadget`) from an exact-3-SAT formula `φ`
and proving:

* **Theorem 5.1** (`theorem_5_1`): unless `P = NP`, for any constant `k < 2 / (1 + ρ)`, dynamic
  minimum congestion cannot be approximated in polynomial time within ratio `k` even when every
  commodity is restricted to at most two given paths.
* **Corollary 5.1** (`corollary_5_1`): unless `P = NP`, for any constant `k < 2 / (1 + ρ)`,
  dynamic linear reservation cost cannot be approximated in polynomial time within ratio `k` even
  when every commodity is restricted to at most two given paths (proved via the polynomial-time
  Lagrange-dual ellipsoid reduction `polytime_twoPath_congestion_of_linearCost_oracle`).

Spoke edges `(s(e_{i,1}), s₁)` and `(t₁, t(e_{i,3}))` are assigned finite unit capacity `1`
(matching the routing upper bound `≤ 1` since each spoke carries at most `1` unit of commodity
`h_{i,0}`, while neither spoke crosses the cut `C` in the lower bound).

## Main definitions

* `Papers.«arxiv-2009.12291».twoPathGadget`: polynomial-time reduction `G'` mapping `CNF ℕ` to
  `EncodedTwoPathCongestionInstance`.

## Main results

* `Papers.«arxiv-2009.12291».twoPathGadget_wellFormed`: well-formedness of `G'(φ)`.
* `Papers.«arxiv-2009.12291».twoPathGadget_optCongestion_le_one`: routing upper bound (`val ≤ ρ`).
* `Papers.«arxiv-2009.12291».twoPathGadget_optCongestion_ge`: cut lower bound (`val = 1`).
* `Papers.«arxiv-2009.12291».theorem_5_1`: Theorem 5.1.
* `Papers.«arxiv-2009.12291».corollary_5_1`: Corollary 5.1.
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity

private theorem list_getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
open Turing.MultiTapeTM ComputableInPolyTime

private theorem listCons' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {hd : γ → α} {tl : γ → List α}
    (hhd : ComputableInPolyTime hd encIn encA)
    (htl : ComputableInPolyTime tl encIn (encList encA)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hhd.prod htl)

private theorem listAppend' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l1 l2 : γ → List α}
    (hl1 : ComputableInPolyTime l1 encIn (encList encA))
    (hl2 : ComputableInPolyTime l2 encIn (encList encA)) :
    ComputableInPolyTime (fun x => l1 x ++ l2 x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (hl1.prod hl2)

/-! ### 1. Construction of the two-path gadget `G'` -/

/-- Construct the two-path-restricted congestion instance `G'` from a `Compact3CNF`. -/
def twoPathGadgetOfCompact (F : Compact3CNF) : EncodedTwoPathCongestionInstance :=
  let m := F.clauses.length
  let r := F.numVars
  let nV := 2 + 4 * m
  let edges : List (ℕ × ℕ) :=
    (0, 1) :: (List.range m).flatMap fun i =>
      [(2 + 4 * i, 2 + 4 * i + 1),
       (2 + 4 * i + 1, 2 + 4 * i + 2),
       (2 + 4 * i + 2, 2 + 4 * i + 3),
       (2 + 4 * i, 0),
       (1, 2 + 4 * i + 3)]
  let c0 : ℚ := (m : ℚ) * (1 - pcpGapRat)
  let capacities : List ℚ :=
    c0 :: (List.range m).flatMap fun _ => [1, 1, 1, 1, 1]
  let commodities : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i =>
      [(2 + 4 * i, 2 + 4 * i + 3),
       (2 + 4 * i, 2 + 4 * i + 1),
       (2 + 4 * i + 1, 2 + 4 * i + 2),
       (2 + 4 * i + 2, 2 + 4 * i + 3)]
  let paths : List (List (List (ℕ × Bool))) :=
    (List.range m).flatMap fun i =>
      [ [[(1 + 5 * i, false), (1 + 5 * i + 1, false), (1 + 5 * i + 2, false)],
         [(1 + 5 * i + 3, false), (0, false), (1 + 5 * i + 4, false)]],
        [[(1 + 5 * i, false)]],
        [[(1 + 5 * i + 1, false)]],
        [[(1 + 5 * i + 2, false)]] ]
  let numDem := 4 * m
  let numAux := 2 * r
  let tot := numDem + numAux
  let h0Rows : List LinearInequality :=
    (List.range m).flatMap fun i =>
      [⟨sparseRow tot [(4 * i, 1)], 1⟩, ⟨sparseRow tot [(4 * i, -1)], -1⟩]
  let litNNRows : List LinearInequality :=
    (List.range (2 * r)).map fun k => ⟨sparseRow tot [(numDem + k, -1)], 0⟩
  let litSumRows : List LinearInequality :=
    (List.range r).flatMap fun k =>
      [⟨sparseRow tot [(numDem + k, 1), (numDem + r + k, 1)], 1⟩,
       ⟨sparseRow tot [(numDem + k, -1), (numDem + r + k, -1)], -1⟩]
  let demEqRows : List LinearInequality :=
    (List.range m).flatMap fun i =>
      let cl := F.clauses.getD i ((0, true), (0, true), (0, true))
      (List.range 3).flatMap fun j =>
        let l := clauseLit cl j
        let colLit := numDem + (if l.2 then l.1 else r + l.1)
        [⟨sparseRow tot [(4 * i + 1 + j, 1), (colLit, -1)], 0⟩,
         ⟨sparseRow tot [(4 * i + 1 + j, -1), (colLit, 1)], 0⟩]
  ⟨⟨nV, edges, commodities⟩, capacities, paths,
    ⟨numDem, numAux, h0Rows ++ litNNRows ++ litSumRows ++ demEqRows⟩⟩

@[simp]
theorem twoPathGadgetOfCompact_network_numVertices (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).network.numVertices = 2 + 4 * F.clauses.length := by rfl

theorem twoPathGadgetOfCompact_network_edges (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).network.edges =
      (0, 1) :: (List.range F.clauses.length).flatMap fun i =>
        [(2 + 4 * i, 2 + 4 * i + 1),
         (2 + 4 * i + 1, 2 + 4 * i + 2),
         (2 + 4 * i + 2, 2 + 4 * i + 3),
         (2 + 4 * i, 0),
         (1, 2 + 4 * i + 3)] := by rfl

theorem twoPathGadgetOfCompact_network_commodities (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).network.commodities =
      (List.range F.clauses.length).flatMap fun i =>
        [(2 + 4 * i, 2 + 4 * i + 3),
         (2 + 4 * i, 2 + 4 * i + 1),
         (2 + 4 * i + 1, 2 + 4 * i + 2),
         (2 + 4 * i + 2, 2 + 4 * i + 3)] := by rfl

theorem twoPathGadgetOfCompact_capacities (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).capacities =
      ((F.clauses.length : ℚ) * (1 - pcpGapRat)) ::
        (List.range F.clauses.length).flatMap fun _ => [1, 1, 1, 1, 1] := by rfl

theorem twoPathGadgetOfCompact_paths (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).paths =
      (List.range F.clauses.length).flatMap fun i =>
        [ [[(1 + 5 * i, false), (1 + 5 * i + 1, false), (1 + 5 * i + 2, false)],
           [(1 + 5 * i + 3, false), (0, false), (1 + 5 * i + 4, false)]],
          [[(1 + 5 * i, false)]],
          [[(1 + 5 * i + 1, false)]],
          [[(1 + 5 * i + 2, false)]] ] := by rfl

@[simp]
theorem twoPathGadgetOfCompact_polytope_numDemands (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).polytope.numDemands = 4 * F.clauses.length := by rfl

@[simp]
theorem twoPathGadgetOfCompact_polytope_numAux (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).polytope.numAux = 2 * F.numVars := by rfl

theorem twoPathGadgetOfCompact_polytope_constraints (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).polytope.constraints =
      let m := F.clauses.length
      let r := F.numVars
      let numDem := 4 * m
      let tot := numDem + 2 * r
      let h0Rows : List LinearInequality :=
        (List.range m).flatMap fun i =>
          [⟨sparseRow tot [(4 * i, 1)], 1⟩, ⟨sparseRow tot [(4 * i, -1)], -1⟩]
      let litNNRows : List LinearInequality :=
        (List.range (2 * r)).map fun k => ⟨sparseRow tot [(numDem + k, -1)], 0⟩
      let litSumRows : List LinearInequality :=
        (List.range r).flatMap fun k =>
          [⟨sparseRow tot [(numDem + k, 1), (numDem + r + k, 1)], 1⟩,
           ⟨sparseRow tot [(numDem + k, -1), (numDem + r + k, -1)], -1⟩]
      let demEqRows : List LinearInequality :=
        (List.range m).flatMap fun i =>
          let cl := F.clauses.getD i ((0, true), (0, true), (0, true))
          (List.range 3).flatMap fun j =>
            let l := clauseLit cl j
            let colLit := numDem + (if l.2 then l.1 else r + l.1)
            [⟨sparseRow tot [(4 * i + 1 + j, 1), (colLit, -1)], 0⟩,
             ⟨sparseRow tot [(4 * i + 1 + j, -1), (colLit, 1)], 0⟩]
      h0Rows ++ litNNRows ++ litSumRows ++ demEqRows := by rfl

/-- Complete two-path reduction `CNF ℕ → EncodedTwoPathCongestionInstance`. -/
def twoPathGadget (φ : CNF ℕ) : EncodedTwoPathCongestionInstance :=
  twoPathGadgetOfCompact (compact3CNFOfCNF φ)

theorem twoPathGadget_eq (φ : CNF ℕ) :
    twoPathGadget φ = twoPathGadgetOfCompact (compact3CNFOfCNF φ) := by rfl

/-! ### 2. Polynomial-time certificate for `twoPathGadget` -/

@[fun_prop]
theorem computableInPolyTime_twoPathGadget :
    ComputableInPolyTime twoPathGadget encCNF encEncodedTwoPathCongestionInstance := by
  suffices h : ComputableInPolyTime twoPathGadgetOfCompact
      encCompact3CNF encEncodedTwoPathCongestionInstance from
    h.comp computableInPolyTime_compact3CNFOfCNF
  have hm : ComputableInPolyTime (fun F : Compact3CNF => F.clauses.length)
      encCompact3CNF encUnary :=
    (length_list _).comp (encCompact3CNF_clauses_polyTime id')
  have hr : ComputableInPolyTime (fun F : Compact3CNF => F.numVars) encCompact3CNF encUnary :=
    encCompact3CNF_numVars_polyTime id'
  have hnumDem : ComputableInPolyTime (fun F : Compact3CNF => 4 * F.clauses.length)
      encCompact3CNF encUnary := by fun_prop
  have hnumAux : ComputableInPolyTime (fun F : Compact3CNF => 2 * F.numVars)
      encCompact3CNF encUnary := by fun_prop
  have htot : ComputableInPolyTime (fun F : Compact3CNF => 4 * F.clauses.length + 2 * F.numVars)
      encCompact3CNF encUnary := by fun_prop
  have hV : ComputableInPolyTime (fun F : Compact3CNF => 2 + 4 * F.clauses.length)
      encCompact3CNF encNat := by
    have := unary_to_binary.comp hm; fun_prop
  have hEdges : ComputableInPolyTime
      (fun F : Compact3CNF => (twoPathGadgetOfCompact F).network.edges)
      encCompact3CNF (encList (encPair encNat encNat)) := by
    simp only [twoPathGadgetOfCompact_network_edges]
    refine listCons' (const (0, 1)) (flatMapWithInput (encA := encUnary) (encB :=
      encPair encNat encNat)
      (range.comp hm) ?_)
    let encQ := encPair encCompact3CNF encUnary
    have hi : ComputableInPolyTime (fun q : Compact3CNF × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have h2 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2) encQ encNat := by
      fun_prop
    have h2p1 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 1) encQ encNat := by
      fun_prop
    have h2p2 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 2) encQ encNat := by
      fun_prop
    have h2p3 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 3) encQ encNat := by
      fun_prop
    exact listCons' (h2.prod h2p1) (listCons' (h2p1.prod h2p2) (listCons' (h2p2.prod h2p3)
      (listCons' (h2.prod (const 0)) (listCons' ((const 1).prod h2p3) (const [])))))
  have hComms : ComputableInPolyTime
      (fun F : Compact3CNF => (twoPathGadgetOfCompact F).network.commodities)
      encCompact3CNF (encList (encPair encNat encNat)) := by
    simp only [twoPathGadgetOfCompact_network_commodities]
    refine flatMapWithInput (encA := encUnary) (encB := encPair encNat encNat) (range.comp hm) ?_
    let encQ := encPair encCompact3CNF encUnary
    have hi : ComputableInPolyTime (fun q : Compact3CNF × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have h2 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2) encQ encNat := by
      fun_prop
    have h2p1 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 1) encQ encNat := by
      fun_prop
    have h2p2 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 2) encQ encNat := by
      fun_prop
    have h2p3 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 2 + 4 * q.2 + 3) encQ encNat := by
      fun_prop
    exact listCons' (h2.prod h2p3) (listCons' (h2.prod h2p1) (listCons' (h2p1.prod h2p2)
      (listCons' (h2p2.prod h2p3) (const []))))
  have hCaps : ComputableInPolyTime
      (fun F : Compact3CNF => (twoPathGadgetOfCompact F).capacities)
      encCompact3CNF (encList encRat) := by
    simp only [twoPathGadgetOfCompact_capacities]
    have hc0 : ComputableInPolyTime (fun F : Compact3CNF => (F.clauses.length : ℚ) * (1 -
      pcpGapRat))
        encCompact3CNF encRat :=
      rat_mul' (rat_natCast.comp (unary_to_binary.comp hm)) (const (1 - pcpGapRat))
    refine listCons' hc0 (flatMapWithInput (encA := encUnary) (encB := encRat) (range.comp hm) ?_)
    exact const [1, 1, 1, 1, 1]
  have hPaths : ComputableInPolyTime
      (fun F : Compact3CNF => (twoPathGadgetOfCompact F).paths)
      encCompact3CNF (encList (encList (encList (encPair encNat encBool)))) := by
    simp only [twoPathGadgetOfCompact_paths]
    refine flatMapWithInput (encA := encUnary)
      (encB := encList (encList (encPair encNat encBool))) (range.comp hm) ?_
    let encQ := encPair encCompact3CNF encUnary
    have hi : ComputableInPolyTime (fun q : Compact3CNF × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have h1 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 1 + 5 * q.2) encQ encNat := by
      fun_prop
    have h1p1 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 1 + 5 * q.2 + 1) encQ encNat := by
      fun_prop
    have h1p2 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 1 + 5 * q.2 + 2) encQ encNat := by
      fun_prop
    have h1p3 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 1 + 5 * q.2 + 3) encQ encNat := by
      fun_prop
    have h1p4 : ComputableInPolyTime (fun q : Compact3CNF × ℕ => 1 + 5 * q.2 + 4) encQ encNat := by
      fun_prop
    let hfalse : ComputableInPolyTime (fun _ : Compact3CNF × ℕ => false) encQ encBool :=
      const false
    have s0 := h1.prod hfalse
    have s1 := h1p1.prod hfalse
    have s2 := h1p2.prod hfalse
    have s3 := h1p3.prod hfalse
    have s4 := h1p4.prod hfalse
    have p0 := listCons' (listCons' s0 (listCons' s1 (listCons' s2 (const []))))
      (listCons' (listCons' s3 (listCons' (const (0, false)) (listCons' s4 (const [])))) (const []))
    have p1 := listCons' (listCons' s0 (const [])) (const [])
    have p2 := listCons' (listCons' s1 (const [])) (const [])
    have p3 := listCons' (listCons' s2 (const [])) (const [])
    exact listCons' p0 (listCons' p1 (listCons' p2 (listCons' p3 (const []))))
  -- Sparse row helpers for 1 and 2 entries:
  have hsp1 : ∀ {α : Type} {encA : α ↪ List Bool} {flen f0 : α → ℕ} {fv0 : α → ℤ},
      ComputableInPolyTime flen encA encUnary → ComputableInPolyTime f0 encA encUnary →
      ComputableInPolyTime fv0 encA encIntBin →
      ComputableInPolyTime (fun x => sparseRow (flen x) [(f0 x, fv0 x)])
        encA (encList encIntBin) := by
    intro α encA flen f0 fv0 hflen hf0 hfv0
    have heq : ComputableInPolyTime (fun q : α × ℕ => decide (f0 q.1 = q.2))
        (encPair encA encUnary) encBool :=
      (bool_and' (unary_le' (hf0.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hf0.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : α → ℕ → ℤ := fun x col => if f0 x = col then fv0 x else 0
    have hbody : ComputableInPolyTime (fun q : α × ℕ => bodyFn q.1 q.2)
        (encPair encA encUnary) encIntBin :=
      (heq.ite' (hfv0.comp (fst _ _)) (const 0)).of_enc_eq fun q => by
        dsimp only [bodyFn, Function.comp_def]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp hflen) hbody).of_enc_eq fun x => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  have hsp2 : ∀ {α : Type} {encA : α ↪ List Bool} {flen f0 f1 : α → ℕ} {fv0 fv1 : α → ℤ},
      ComputableInPolyTime flen encA encUnary →
      ComputableInPolyTime f0 encA encUnary → ComputableInPolyTime fv0 encA encIntBin →
      ComputableInPolyTime f1 encA encUnary → ComputableInPolyTime fv1 encA encIntBin →
      ComputableInPolyTime (fun x => sparseRow (flen x) [(f0 x, fv0 x), (f1 x, fv1 x)])
        encA (encList encIntBin) := by
    intro α encA flen f0 f1 fv0 fv1 hflen hf0 hfv0 hf1 hfv1
    have mkEq : ∀ {g : α → ℕ}, ComputableInPolyTime g encA encUnary →
        ComputableInPolyTime (fun q : α × ℕ => decide (g q.1 = q.2))
          (encPair encA encUnary) encBool := fun hg =>
      (bool_and' (unary_le' (hg.comp (fst _ _)) (snd _ _))
        (unary_le' (snd _ _) (hg.comp (fst _ _)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    let bodyFn : α → ℕ → ℤ := fun x col =>
      let a := if f0 x = col then fv0 x else 0
      if f1 x = col then a + fv1 x else a
    have hs0 := (mkEq hf0).ite' (hfv0.comp (fst _ _)) (const 0)
    have hbody : ComputableInPolyTime (fun q : α × ℕ => bodyFn q.1 q.2)
        (encPair encA encUnary) encIntBin :=
      ((mkEq hf1).ite' (intBin_add' hs0 (hfv1.comp (fst _ _))) hs0).of_enc_eq fun q => by
        dsimp only [bodyFn, Function.comp_def]; simp only [decide_eq_true_eq]
    exact (mapWithInput (encA := encUnary) (encB := encIntBin) (f := bodyFn)
      (range.comp hflen) hbody).of_enc_eq fun x => congrArg (encList encIntBin) (by
        rw [sparseRow_eq]
        exact List.map_congr_left fun col _ => by
          simp only [List.foldl_cons, List.foldl_nil, zero_add, bodyFn])
  have hh0 : ComputableInPolyTime
      (fun F : Compact3CNF => (List.range F.clauses.length).flatMap fun i =>
        [⟨sparseRow (4 * F.clauses.length + 2 * F.numVars) [(4 * i, 1)], 1⟩,
         ⟨sparseRow (4 * F.clauses.length + 2 * F.numVars) [(4 * i, -1)], -1⟩])
      encCompact3CNF (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hm) ?_
    exact listCons'
      (encLinearInequality_mk_polyTime (hsp1 (htot.comp (fst _ _)) (by fun_prop) (const 1))
        (const 1))
      (listCons'
        (encLinearInequality_mk_polyTime (hsp1 (htot.comp (fst _ _)) (by fun_prop) (const (-1)))
          (const (-1)))
        (const []))
  have hlnn : ComputableInPolyTime
      (fun F : Compact3CNF => (List.range (2 * F.numVars)).map fun k =>
        ⟨sparseRow (4 * F.clauses.length + 2 * F.numVars) [(4 * F.clauses.length + k, -1)], 0⟩)
      encCompact3CNF (encList encLinearInequality) := by
    refine mapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hnumAux) ?_
    exact encLinearInequality_mk_polyTime (hsp1 (htot.comp (fst _ _)) (by fun_prop) (const (-1)))
      (const 0)
  have hlsum : ComputableInPolyTime
      (fun F : Compact3CNF => (List.range F.numVars).flatMap fun k =>
        [⟨sparseRow (4 * F.clauses.length + 2 * F.numVars)
            [(4 * F.clauses.length + k, 1), (4 * F.clauses.length + F.numVars + k, 1)], 1⟩,
         ⟨sparseRow (4 * F.clauses.length + 2 * F.numVars)
            [(4 * F.clauses.length + k, -1), (4 * F.clauses.length + F.numVars + k, -1)], -1⟩])
      encCompact3CNF (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hr) ?_
    exact listCons'
      (encLinearInequality_mk_polyTime
        (hsp2 (htot.comp (fst _ _)) (by fun_prop) (const 1) (by fun_prop) (const 1)) (const 1))
      (listCons'
        (encLinearInequality_mk_polyTime
          (hsp2 (htot.comp (fst _ _)) (by fun_prop) (const (-1)) (by fun_prop) (const (-1)))
          (const (-1)))
        (const []))
  have hdeq : ComputableInPolyTime
      (fun F : Compact3CNF => (List.range F.clauses.length).flatMap fun i =>
        let cl := F.clauses.getD i ((0, true), (0, true), (0, true))
        (List.range 3).flatMap fun j =>
          let l := clauseLit cl j
          let colLit := 4 * F.clauses.length + (if l.2 then l.1 else F.numVars + l.1)
          [⟨sparseRow (4 * F.clauses.length + 2 * F.numVars) [(4 * i + 1 + j, 1), (colLit, -1)], 0⟩,
           ⟨sparseRow (4 * F.clauses.length + 2 * F.numVars) [(4 * i + 1 +
             j, -1), (colLit, 1)], 0⟩])
      encCompact3CNF (encList encLinearInequality) := by
    refine flatMapWithInput (encA := encUnary) (encB := encLinearInequality) (range.comp hm) ?_
    refine flatMapWithInput (encA := encUnary) (encB :=
      encLinearInequality) (const (List.range 3)) ?_
    let encQ := encPair (encPair encCompact3CNF encUnary) encUnary
    have hF' : ComputableInPolyTime (fun r : (Compact3CNF × ℕ) × ℕ => r.1.1) encQ encCompact3CNF :=
      (fst _ _).fst'
    have hI' : ComputableInPolyTime (fun r : (Compact3CNF × ℕ) × ℕ => r.1.2) encQ encUnary :=
      (fst _ _).snd'
    have hJ' : ComputableInPolyTime (fun r : (Compact3CNF × ℕ) × ℕ => r.2) encQ encUnary := snd _ _
    have hcl := listGetDWithInput (encCompact3CNF_clauses_polyTime hF') hI'
      ((0, true), (0, true), (0, true))
    have hlit : ComputableInPolyTime
        (fun r : (Compact3CNF × ℕ) × ℕ =>
          clauseLit (r.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2)
        encQ (encPair encUnary encBool) := by
      have hj0 : ComputableInPolyTime (fun r : (Compact3CNF × ℕ) × ℕ => decide (r.2 =
        0)) encQ encBool :=
        (unary_le' hJ' (const 0)).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      have hj1 : ComputableInPolyTime (fun r : (Compact3CNF × ℕ) × ℕ => decide (r.2 =
        1)) encQ encBool :=
        (bool_and' (unary_le' hJ' (const 1)) (unary_le' (const 1) hJ')).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
      exact (hj0.ite' hcl.fst' (hj1.ite' (hcl.snd').fst' (hcl.snd').snd')).of_enc_eq fun r => by
        rw [clauseLit_eq]; cases r.2 with
        | zero => simp
        | succ n => cases n <;> simp
    have hcolLit : ComputableInPolyTime
        (fun r : (Compact3CNF × ℕ) × ℕ =>
          4 * r.1.1.clauses.length +
            (if (clauseLit (r.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2).2 then
              (clauseLit (r.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2).1
            else r.1.1.numVars +
              (clauseLit (r.1.1.clauses.getD r.1.2 ((0, true), (0, true), (0, true))) r.2).1))
        encQ encUnary := by
      have hsub := hlit.snd'.ite' hlit.fst' (unary_add.comp ((hr.comp hF').prod hlit.fst'))
      have := hm.comp hF'; fun_prop
    exact listCons'
      (encLinearInequality_mk_polyTime
        (hsp2 (htot.comp hF') (by fun_prop) (const 1) hcolLit (const (-1))) (const 0))
      (listCons'
        (encLinearInequality_mk_polyTime
          (hsp2 (htot.comp hF') (by fun_prop) (const (-1)) hcolLit (const 1)) (const 0))
        (const []))
  have hP := encEncodedPolytope_mk_polyTime (unary_to_binary.comp hnumDem)
    (unary_to_binary.comp hnumAux)
    (listAppend' (listAppend' (listAppend' hh0 hlnn) hlsum) hdeq)
  exact encEncodedTwoPathCongestionInstance_mk_polyTime
    (encEncodedNetwork_mk_polyTime hV hEdges hComms) hCaps hPaths hP

/-! ### 3. Well-formedness, routing upper bound, cut lower bound, and Section 5 theorems -/

private theorem sum_sparseRow_twoPath {H A : ℕ} (d : Fin H → ℝ) (ψ : Fin A → ℝ)
    (ents : List (ℕ × ℤ)) (hvalid : ∀ p ∈ ents, p.1 < H + A) :
    (∑ h : Fin H, ((sparseRow (H + A) ents).getD h.1 0 : ℝ) * d h) +
    (∑ a : Fin A, ((sparseRow (H + A) ents).getD (H + a.1) 0 : ℝ) * ψ a) =
    (ents.map fun p => (p.2 : ℝ) *
      (if h : p.1 < H then d ⟨p.1, h⟩ else
        if h2 : p.1 < H + A then ψ ⟨p.1 - H, by omega⟩ else 0)).sum := by
  -- Identical evaluation helper for `sparseRow`.
  let x : Fin (H + A) → ℝ := fun idx =>
    if h : idx.1 < H then d ⟨idx.1, h⟩ else ψ ⟨idx.1 - H, by omega⟩
  have hlhs :
      (∑ h : Fin H, ((sparseRow (H + A) ents).getD h.1 0 : ℝ) * d h) +
      (∑ a : Fin A, ((sparseRow (H + A) ents).getD (H + a.1) 0 : ℝ) * ψ a) =
      ∑ idx : Fin (H + A), ((sparseRow (H + A) ents).getD idx.1 0 : ℝ) * x idx := by
    rw [Fin.sum_univ_add]; congr 1
    · refine Finset.sum_congr rfl fun h _ => ?_
      simp [x, h.2]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hnot : ¬(H + a.1 < H) := by omega
      simp [x, hnot]
  rw [hlhs]
  have hget : ∀ idx : Fin (H + A),
      ((sparseRow (H + A) ents).getD idx.1 0 : ℝ) =
      (ents.map fun p => if p.1 = idx.1 then (p.2 : ℝ) else 0).sum := by
    intro idx
    rw [sparseRow_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range idx.2, Option.map_some, Option.getD_some]
    have hfold : ∀ (es : List (ℕ × ℤ)) (acc : ℤ),
        ((es.foldl (fun a p => if p.1 = idx.1 then a + p.2 else a) acc : ℤ) : ℝ) =
        (acc : ℝ) + (es.map fun p => if p.1 = idx.1 then (p.2 : ℝ) else 0).sum := by
      intro es; induction es with
      | nil => intro acc; simp
      | cons p ps ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]; split_ifs <;> push_cast <;> ring
    simpa using hfold ents 0
  simp_rw [hget]
  clear hlhs hget
  induction ents with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      have hp : p.1 < H + A := hvalid p List.mem_cons_self
      have hsingle : (∑ idx : Fin (H + A), (if p.1 = idx.1 then (p.2 : ℝ) else 0) * x idx) =
          (p.2 : ℝ) * x ⟨p.1, hp⟩ := by
        rw [Finset.sum_eq_single ⟨p.1, hp⟩]
        · simp
        · intro idx _ hne; have : p.1 ≠ idx.1 := fun h => hne (Fin.ext h.symm); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle, ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))]
      simp only [x, hp, ↓reduceDIte]

theorem twoPath_demandSet_iff {F : Compact3CNF}
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars)
    (d : Fin (twoPathGadgetOfCompact F).network.commodities.length → ℝ) :
    let m := F.clauses.length
    let r := F.numVars
    have hH : (twoPathGadgetOfCompact F).network.commodities.length = 4 * m := by
      simp [twoPathGadgetOfCompact, List.length_flatMap, List.sum_replicate]; ring
    d ∈ (twoPathGadgetOfCompact F).demandSet ↔
      ∃ ξ : Fin (2 * r) → ℝ,
        (∀ k, 0 ≤ ξ k) ∧
        (∀ k : Fin r, ξ ⟨k.1, by omega⟩ + ξ ⟨r + k.1, by omega⟩ = 1) ∧
        (∀ i : Fin m, d ⟨4 * i.1, by rw [hH]; omega⟩ = 1) ∧
        (∀ i : Fin m, ∀ j : Fin 3,
          let l := clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1
          d ⟨4 * i.1 + 1 + j.1, by rw [hH]; omega⟩ =
            ξ ⟨if l.2 then l.1 else r + l.1, by
              have := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2) j.1 j.2
              dsimp only [l]; split_ifs <;> omega⟩) := by
  intro m r hH
  have hA : (twoPathGadgetOfCompact F).polytope.numAux = 2 * r :=
    twoPathGadgetOfCompact_polytope_numAux F
  rw [EncodedTwoPathCongestionInstance.demandSet_eq, EncodedPolytope.mem_demandSetAt_iff]
  let dC : Fin (4 * m) → ℝ := d ∘ Fin.cast hH.symm
  constructor
  · rintro ⟨hd0, ψ, hψ⟩
    let ψC : Fin (2 * r) → ℝ := ψ ∘ Fin.cast hA.symm
    have hsat : ∀ c ∈ (twoPathGadgetOfCompact F).polytope.constraints,
        (∑ h : Fin (4 * m), (c.coeffs.getD h.1 0 : ℝ) * dC h) +
        (∑ a : Fin (2 * r), (c.coeffs.getD (4 * m + a.1) 0 : ℝ) * ψC a) ≤ (c.bound : ℝ) := by
      intro c hc
      have := hψ c hc
      refine le_trans (le_of_eq ?_) this
      congr 1
      · exact (Fintype.sum_equiv (finCongr hH) _ _ fun _ => rfl).symm
      · rw [hH]; exact (Fintype.sum_equiv (finCongr hA) _ _ fun _ => rfl).symm
    refine ⟨ψC, ?_, ?_, ?_, ?_⟩
    · intro k
      have h1 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.2, rfl⟩))))
      dsimp only at h1
      rw [show F.clauses.length = m from rfl, show F.numVars = r from rfl] at h1
      rw [sum_sparseRow_twoPath dC ψC _ (by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)] at h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        show ¬(4 * m + k.1 < 4 * m) by omega, show 4 * m + k.1 < 4 * m + 2 * r by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left, Int.cast_neg, Int.cast_one, neg_one_mul,
        Int.cast_zero] at h1
      linarith
    · intro k
      have h1 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr k.2, List.mem_cons_self⟩)))
      have h2 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr k.2,
            List.mem_cons_of_mem _ List.mem_cons_self⟩)))
      dsimp only at h1 h2
      rw [show F.clauses.length = m from rfl, show F.numVars = r from rfl] at h1 h2
      rw [sum_sparseRow_twoPath dC ψC _ (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> omega)] at h1 h2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        show ¬(4 * m + k.1 < 4 * m) by omega, show ¬(4 * m + r + k.1 < 4 * m) by omega,
        show 4 * m + k.1 < 4 * m + 2 * r by omega, show 4 * m + r + k.1 < 4 * m + 2 * r by omega,
        ↓reduceDIte, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
        show 4 * m + k.1 - 4 * m = k.1 by omega,
        show 4 * m + r + k.1 - 4 * m = r + k.1 by omega] at h1 h2
      linarith
    · intro i
      have h1 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2, List.mem_cons_self⟩))))
      have h2 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
            List.mem_cons_of_mem _ List.mem_cons_self⟩))))
      dsimp only at h1 h2
      rw [show F.clauses.length = m from rfl, show F.numVars = r from rfl] at h1 h2
      rw [sum_sparseRow_twoPath dC ψC _ (by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)] at h1 h2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        show 4 * i.1 < 4 * m by omega, ↓reduceDIte, Int.cast_one, one_mul, Int.cast_neg,
        neg_one_mul] at h1 h2
      dsimp [dC] at h1 h2; linarith
    · intro i j
      set l := clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1
      have hv : l.1 < r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2) j.1 j.2
      have h1 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
          List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, List.mem_cons_self⟩⟩))
      have h2 := hsat _ (by
        rw [twoPathGadgetOfCompact_polytope_constraints]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr i.2,
          List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
            List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))
      dsimp only at h1 h2
      rw [show F.clauses.length = m from rfl, show F.numVars = r from rfl] at h1 h2
      have hl : clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1 = l := rfl
      simp only [hl] at h1 h2
      rw [sum_sparseRow_twoPath dC ψC _ (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · omega
        · split_ifs <;> omega)] at h1 h2
      have hlt1 : 4 * i.1 + 1 + j.1 < 4 * m := by omega
      have hnot2 : ¬(4 * m + (if l.2 then l.1 else r + l.1) < 4 * m) := by omega
      have hlt2 : 4 * m + (if l.2 then l.1 else r + l.1) < 4 * m + 2 * r := by split_ifs <;> omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hlt1, hnot2, hlt2, ↓reduceDIte, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
        Int.cast_zero, Nat.add_sub_cancel_left] at h1 h2
      dsimp [dC] at h1 h2; linarith
  · rintro ⟨ξ, hξ0, hξ1, hd0, hdl⟩
    refine ⟨fun h => ?_, ξ ∘ Fin.cast hA, fun c hc => ?_⟩
    · have h4 : h.1 < 4 * m := lt_of_lt_of_eq h.2 hH
      have hi : h.1 / 4 < m := by omega
      have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have heq : h = ⟨4 * (h.1 / 4), lt_of_lt_of_eq (by omega) hH.symm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, hd0 ⟨h.1 / 4, hi⟩]; exact zero_le_one
      · have heq : h = ⟨4 * (h.1 / 4) + 1 + 0, lt_of_lt_of_eq (by omega) hH.symm⟩ :=
          Fin.ext (by dsimp; omega)
        have hval := hdl ⟨h.1 / 4, hi⟩ ⟨0, by omega⟩
        dsimp only at hval; rw [heq, hval]; exact hξ0 _
      · have heq : h = ⟨4 * (h.1 / 4) + 1 + 1, lt_of_lt_of_eq (by omega) hH.symm⟩ :=
          Fin.ext (by dsimp; omega)
        have hval := hdl ⟨h.1 / 4, hi⟩ ⟨1, by omega⟩
        dsimp only at hval; rw [heq, hval]; exact hξ0 _
      · have heq : h = ⟨4 * (h.1 / 4) + 1 + 2, lt_of_lt_of_eq (by omega) hH.symm⟩ :=
          Fin.ext (by dsimp; omega)
        have hval := hdl ⟨h.1 / 4, hi⟩ ⟨2, by omega⟩
        dsimp only at hval; rw [heq, hval]; exact hξ0 _
    · have hsum_eq :
          (∑ h : Fin (twoPathGadgetOfCompact F).network.commodities.length,
            (c.coeffs.getD h.1 0 : ℝ) * d h) +
          (∑ a : Fin (twoPathGadgetOfCompact F).polytope.numAux,
            (c.coeffs.getD ((twoPathGadgetOfCompact F).network.commodities.length +
              a.1) 0 : ℝ) * (ξ ∘ Fin.cast hA) a) =
          (∑ h : Fin (4 * m), (c.coeffs.getD h.1 0 : ℝ) * dC h) +
          (∑ a : Fin (2 * r), (c.coeffs.getD (4 * m + a.1) 0 : ℝ) * ξ a) := by
        congr 1
        · exact Fintype.sum_equiv (finCongr hH) _ _ fun _ => rfl
        · rw [hH]; exact Fintype.sum_equiv (finCongr hA) _ _ fun _ => rfl
      rw [hsum_eq]
      rw [twoPathGadgetOfCompact_polytope_constraints] at hc
      dsimp only at hc
      rw [show F.clauses.length = m from rfl, show F.numVars = r from rfl] at hc
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ((⟨i, hi, rfl | rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl | rfl⟩) |
          ⟨i, hi, j, hj, rfl | rfl⟩
      · rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)]
        simp [dC, show 4 * i < 4 * m by omega, hd0 ⟨i, hi⟩]
      · rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)]
        simp [dC, show 4 * i < 4 * m by omega, hd0 ⟨i, hi⟩]
      · rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show ¬(4 * m + k < 4 * m) by omega, show 4 * m + k < 4 * m + 2 * r by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, Int.cast_neg, Int.cast_one, neg_one_mul,
          Int.cast_zero]
        linarith [hξ0 ⟨k, hk⟩]
      · rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show ¬(4 * m + k < 4 * m) by omega, show ¬(4 * m + r + k < 4 * m) by omega,
          show 4 * m + k < 4 * m + 2 * r by omega, show 4 * m + r + k < 4 * m + 2 * r by omega,
          ↓reduceDIte, Int.cast_one, one_mul, show 4 * m + k - 4 * m = k by omega,
          show 4 * m + r + k - 4 * m = r + k by omega]
        linarith [hξ1 ⟨k, hk⟩]
      · rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show ¬(4 * m + k < 4 * m) by omega, show ¬(4 * m + r + k < 4 * m) by omega,
          show 4 * m + k < 4 * m + 2 * r by omega, show 4 * m + r + k < 4 * m + 2 * r by omega,
          ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul,
          show 4 * m + k - 4 * m = k by omega, show 4 * m + r + k - 4 * m = r + k by omega]
        linarith [hξ1 ⟨k, hk⟩]
      · have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
        set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · omega
          · split_ifs <;> omega)]
        have hlt2 : 4 * m + (if l.2 then l.1 else r + l.1) < 4 * m + 2 * r := by
          split_ifs <;> omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show 4 * i + 1 + j < 4 * m by omega,
          show ¬(4 * m + (if l.2 then l.1 else r + l.1) < 4 * m) by omega, hlt2, ↓reduceDIte,
          Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Int.cast_zero, Nat.add_sub_cancel_left]
        dsimp [dC]; linarith [hdl ⟨i, hi⟩ ⟨j, hj⟩]
      · have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
        set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        rw [sum_sparseRow_twoPath dC ξ _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · omega
          · split_ifs <;> omega)]
        have hlt2 : 4 * m + (if l.2 then l.1 else r + l.1) < 4 * m + 2 * r := by
          split_ifs <;> omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show 4 * i + 1 + j < 4 * m by omega,
          show ¬(4 * m + (if l.2 then l.1 else r + l.1) < 4 * m) by omega, hlt2, ↓reduceDIte,
          Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Int.cast_zero, Nat.add_sub_cancel_left]
        dsimp [dC]; linarith [hdl ⟨i, hi⟩ ⟨j, hj⟩]


end Papers.arxiv_2009_12291
