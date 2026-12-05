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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Recursive Gadget Soundness Routing

Proves the inductive soundness routing upper bound `cone_routable_of_unsat` for the recursive
gadget `G_γ` via a product Bernoulli convex combination (`val ≤ ρ → cong ≤ 1`).
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem list_getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [list_getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem card_filter_getD_eq_countP {α : Type*} (d : α) (ls : List α) (pred : α → Bool) :
    (Finset.univ.filter fun i : Fin ls.length => pred (ls.getD i.1 d) = true).card =
      ls.countP pred := by
  rw [List.countP_eq_length_filter]
  induction ls with
  | nil => simp
  | cons a as ih =>
      rw [List.filter_cons]; dsimp only [List.length_cons]; rw [Fin.card_filter_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [ih]; split_ifs <;> simp

/-- Send the unit-load `s → t` flow on `G_γ` across copies `(i, 0)`, `(i, 1)`, `(i, 2)` of `G_{γ+1}`
in series, routing `m ^ γ` units of commodity `0` with edge load `≤ 1` on copies of clause `i` and
`0` elsewhere. -/
private theorem exists_clause_st_flow (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ)
    (i : Fin F.clauses.length) :
    ∃ f : RoutingFlow (iterateGadget F (γ + 1)).toEncodedNetwork.toNatNetwork
        (fun h => if h.1 = 0 then ((F.clauses.length ^ γ : ℕ) : ℝ) else 0),
      ∀ e, f.edgeLoad e ≤
        if e.1 / (iterateGadget F γ).edges.length / 3 = i.1 then 1 else 0 := by
  revert i
  set m := F.clauses.length
  set G := iterateGadget F γ
  set G' := iterateGadget F (γ + 1)
  intro i
  have hGinv := iterateGadget_invariants F γ
  have hG'inv := iterateGadget_invariants F (γ + 1)
  have hstep : G' = stepGadget F G := iterateGadget_succ F γ
  have hV2 : 2 ≤ G.numVertices := hGinv.1
  have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
  have hH'pos : 0 < G'.commodities.length := iterateGadget_commodities_length_pos F (γ + 1)
  have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
  have hE' : G'.edges.length = 3 * m * G.edges.length := by
    rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
  have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
    rw [hstep, stepGadget_commodities_length]
  have hE_lt : ∀ (idx : Fin (3 * m)) (e0 : Fin G.edges.length),
      idx.1 * G.edges.length + e0.1 < G'.edges.length := fun idx e0 => by
    have h1 := Nat.mul_le_mul_right G.edges.length (show idx.1 + 1 ≤ 3 * m by omega)
    rw [add_mul, one_mul] at h1; omega
  obtain ⟨fST, hfST⟩ := exists_unitSTFlow F hm γ
  have h0_eq : (G.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hHpos⟩,
      G.toEncodedNetwork.toNatNetwork.commDst ⟨0, hHpos⟩) = (0, 1) := by
    have h : G.commodities.getD 0 (0, 0) = (0, 1) := hGinv.2.2.2.2.2.1
    rw [list_getD_eq_getElem _ _ hHpos] at h
    simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
    exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let f : RoutingFlow G'.toEncodedNetwork.toNatNetwork
      (fun h => if h.1 = 0 then ((m ^ γ : ℕ) : ℝ) else 0) :=
    { fwd := fun h e =>
        if h.1 = 0 ∧ e.1 / G.edges.length / 3 = i.1 then
          fST.fwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ else 0
      bwd := fun h e =>
        if h.1 = 0 ∧ e.1 / G.edges.length / 3 = i.1 then
          fST.bwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ else 0
      fwd_nonneg := fun _ _ => by
        split_ifs
        · exact fST.fwd_nonneg _ _
        · exact le_rfl
      bwd_nonneg := fun _ _ => by
        split_ifs
        · exact fST.bwd_nonneg _ _
        · exact le_rfl
      conserve := fun h v => by
        by_cases hh0 : h.1 = 0
        · have hsrc0 : G'.toEncodedNetwork.toNatNetwork.commSrc h = 0 := by
            have hc : G'.commodities.getD 0 (0, 0) = (0, 1) := hG'inv.2.2.2.2.2.1
            rw [list_getD_eq_getElem _ _ hH'pos] at hc
            simp only [EncodedNetwork.toNatNetwork_commSrc]
            rw [show h = ⟨0, hH'pos⟩ from Fin.ext hh0]; exact congrArg Prod.fst hc
          have hdst0 : G'.toEncodedNetwork.toNatNetwork.commDst h = 1 := by
            have hc : G'.commodities.getD 0 (0, 0) = (0, 1) := hG'inv.2.2.2.2.2.1
            rw [list_getD_eq_getElem _ _ hH'pos] at hc
            simp only [EncodedNetwork.toNatNetwork_commDst]
            rw [show h = ⟨0, hH'pos⟩ from Fin.ext hh0]; exact congrArg Prod.snd hc
          rw [hsrc0, hdst0, sum_step_edges hm]
          simp only [hh0, true_and, ↓reduceIte]
          have hterm : ∀ idx : Fin (3 * m),
              (∑ e0 : Fin G.edges.length,
                ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc
                      ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ = v then (1 : ℝ) else 0) -
                 (if G'.toEncodedNetwork.toNatNetwork.edgeDst
                      ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ = v then 1 else 0)) *
                  ((if (idx.1 * G.edges.length + e0.1) / G.edges.length / 3 = i.1 then
                      fST.fwd ⟨0, hHpos⟩
                        ⟨(idx.1 * G.edges.length + e0.1) % G.edges.length, Nat.mod_lt _ hEpos⟩
                    else 0) -
                   (if (idx.1 * G.edges.length + e0.1) / G.edges.length / 3 = i.1 then
                      fST.bwd ⟨0, hHpos⟩
                        ⟨(idx.1 * G.edges.length + e0.1) % G.edges.length, Nat.mod_lt _ hEpos⟩
                    else 0))) =
              if idx.1 / 3 = i.1 then
                (if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 0 = v then
                  ((m ^ γ : ℕ) : ℝ) else 0) -
                (if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 1 = v then
                  ((m ^ γ : ℕ) : ℝ) else 0)
              else 0 := by
            intro idx
            have hdiv : ∀ e0 : Fin G.edges.length,
                (idx.1 * G.edges.length + e0.1) / G.edges.length = idx.1 := fun e0 => by
              rw [mul_comm idx.1 G.edges.length, Nat.mul_add_div hEpos,
                Nat.div_eq_of_lt e0.2, add_zero]
            have hmod : ∀ e0 : Fin G.edges.length,
                (idx.1 * G.edges.length + e0.1) % G.edges.length = e0.1 := fun e0 => by
              rw [mul_comm idx.1 G.edges.length, Nat.mul_add_mod, Nat.mod_eq_of_lt e0.2]
            simp_rw [hdiv, hmod]
            by_cases hdi : idx.1 / 3 = i.1
            · simp only [hdi, ↓reduceIte]
              by_cases himg : ∃ u < G.numVertices,
                mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u = v
              · obtain ⟨u, hu, rfl⟩ := himg
                have hinj := fun u' (hu' : u' < G.numVertices) =>
                  mapGadgetVert_eq_iff (show idx.1 / 3 < m by omega)
                    (Nat.mod_lt idx.1 (by omega)) hV2 hu' hu
                have hsum_eq :
                    (∑ e0 : Fin G.edges.length,
                      ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc
                            ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                            mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u then
                          (1 : ℝ) else 0) -
                       (if G'.toEncodedNetwork.toNatNetwork.edgeDst
                            ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                            mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u then
                          1 else 0)) *
                        (fST.fwd ⟨0, hHpos⟩ e0 - fST.bwd ⟨0, hHpos⟩ e0)) =
                    ∑ e0 : Fin G.edges.length,
                      ((if G.toEncodedNetwork.toNatNetwork.edgeSrc e0 = u then (1 : ℝ) else 0) -
                       (if G.toEncodedNetwork.toNatNetwork.edgeDst e0 = u then 1 else 0)) *
                        (fST.fwd ⟨0, hHpos⟩ e0 - fST.bwd ⟨0, hHpos⟩ e0) := by
                  refine Finset.sum_congr rfl fun e0 _ => ?_
                  obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx e0
                  have hs' : G'.toEncodedNetwork.toNatNetwork.edgeSrc
                      ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                      mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3)
                        (G.toEncodedNetwork.toNatNetwork.edgeSrc e0) := hs
                  have hd' : G'.toEncodedNetwork.toNatNetwork.edgeDst
                      ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                      mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3)
                        (G.toEncodedNetwork.toNatNetwork.edgeDst e0) := hd
                  obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
                  have he1' : G.toEncodedNetwork.toNatNetwork.edgeSrc e0 < G.numVertices := by
                    rw [EncodedNetwork.toNatNetwork_edgeSrc]; exact he1
                  have he2' : G.toEncodedNetwork.toNatNetwork.edgeDst e0 < G.numVertices := by
                    rw [EncodedNetwork.toNatNetwork_edgeDst]; exact he2
                  simp only [hs', hd', hinj _ he1', hinj _ he2']
                have hcon : (∑ e0 : Fin G.edges.length,
                    ((if G.toEncodedNetwork.toNatNetwork.edgeSrc e0 = u then (1 : ℝ) else 0) -
                     (if G.toEncodedNetwork.toNatNetwork.edgeDst e0 = u then 1 else 0)) *
                    (fST.fwd ⟨0, hHpos⟩ e0 - fST.bwd ⟨0, hHpos⟩ e0)) =
                    (if G.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hHpos⟩ = u then
                      ((m ^ γ : ℕ) : ℝ) else 0) -
                    (if G.toEncodedNetwork.toNatNetwork.commDst ⟨0, hHpos⟩ = u then
                      ((m ^ γ : ℕ) : ℝ) else 0) := by
                  simpa using fST.conserve ⟨0, hHpos⟩ u
                have h0s : G.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hHpos⟩ = 0 :=
                  congrArg Prod.fst h0_eq
                have h0d : G.toEncodedNetwork.toNatNetwork.commDst ⟨0, hHpos⟩ = 1 :=
                  congrArg Prod.snd h0_eq
                rw [h0s, h0d] at hcon
                rw [hsum_eq, hcon]
                simp only [← hdi, hinj 0 (by omega), hinj 1 (by omega)]
              · push Not at himg
                simp only [← hdi, eq_false (himg 0 (by omega)), eq_false (himg 1 (by omega)),
                  ↓reduceIte, sub_zero]
                refine Finset.sum_eq_zero fun e0 _ => ?_
                obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx e0
                have hs' : G'.toEncodedNetwork.toNatNetwork.edgeSrc
                    ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                    mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3)
                      (G.toEncodedNetwork.toNatNetwork.edgeSrc e0) := hs
                have hd' : G'.toEncodedNetwork.toNatNetwork.edgeDst
                    ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ =
                    mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3)
                      (G.toEncodedNetwork.toNatNetwork.edgeDst e0) := hd
                obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
                have he1' : G.toEncodedNetwork.toNatNetwork.edgeSrc e0 < G.numVertices := by
                  rw [EncodedNetwork.toNatNetwork_edgeSrc]; exact he1
                have he2' : G.toEncodedNetwork.toNatNetwork.edgeDst e0 < G.numVertices := by
                  rw [EncodedNetwork.toNatNetwork_edgeDst]; exact he2
                simp only [hs', hd', eq_false (himg _ he1'), eq_false (himg _ he2'),
                  ↓reduceIte, sub_self, zero_mul]
            · simp only [hdi, ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero]
          refine (Finset.sum_congr rfl fun idx _ => hterm idx).trans ?_
          refine (Finset.sum_nbij'
            (fun p : Fin m × Fin 3 => (⟨3 * p.1.1 + p.2.1, by omega⟩ : Fin (3 * m)))
            (fun idx : Fin (3 * m) => (⟨idx.1 / 3, by omega⟩, ⟨idx.1 % 3,
              Nat.mod_lt _ (by omega)⟩))
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun p _ => by ext <;> dsimp <;> omega)
            (fun idx _ => by ext; dsimp; omega) (fun _ _ => rfl)).symm.trans ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Fin.sum_univ_three]
            simp [mapGadgetVert_eq, show (3 * i.1 + 1) / 3 = i.1 by omega,
              show (3 * i.1 + 2) / 3 = i.1 by omega, show (3 * i.1 + 1) % 3 = 1 by omega,
              show (3 * i.1 + 2) % 3 = 2 by omega]
          · intro i' _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            have : (3 * i'.1 + j.1) / 3 ≠ i.1 := by intro h; apply hne; ext; omega
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hh0] }
  refine ⟨f, fun e => ?_⟩
  rw [RoutingFlow.edgeLoad_eq_sum]
  dsimp only [f]
  split_ifs with hdi
  · rw [Finset.sum_eq_single ⟨0, hH'pos⟩]
    · simp only [↓reduceIte, hdi, and_self]
      let e0 : Fin G.edges.length := ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
      have hsingle := Finset.single_le_sum
        (fun h _ => add_nonneg (fST.fwd_nonneg h e0) (fST.bwd_nonneg h e0))
        (Finset.mem_univ ⟨0, hHpos⟩)
      rw [← RoutingFlow.edgeLoad_eq_sum] at hsingle
      exact hsingle.trans (hfST e0)
    · intro h _ hne; have : h.1 ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · exact (Finset.sum_eq_zero fun h _ => by simp [hdi]).le

/-- Construct a per-assignment routing flow of capacity `ξ` on `G_{γ+1}` from lifted copy flows
and clause `s → t` flows (for the Bernoulli convex combination in `cone_routable_of_unsat`). -/
private theorem exists_assign_flow (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars)
    (hunsat : ∀ σ : ℕ → Bool, F.clauses.length ≤ pcpGapDen * F.countUnsat σ) (γ : ℕ)
    (dC : Fin (1 + 3 * F.clauses.length * (iterateGadget F γ).commodities.length) → ℝ)
    (ψC : Fin (1 + 2 * F.numVars + 3 * F.clauses.length * (iterateGadget F γ).numAux) → ℝ)
    (hd0_nn : ∀ k, 0 ≤ dC k)
    (hd0_le : (pcpGapDen : ℝ) * dC ⟨0, by omega⟩ ≤
      ((F.clauses.length ^ (γ + 1) : ℕ) : ℝ) * ψC ⟨0, by omega⟩)
    (hξ_pos : 0 < ψC ⟨0, by omega⟩)
    (fL : ∀ idx : Fin (3 * F.clauses.length),
      RoutingFlow (iterateGadget F (γ + 1)).toEncodedNetwork.toNatNetwork (fun h =>
        if 1 + idx.1 * (iterateGadget F γ).commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx.1 + 1) * (iterateGadget F γ).commodities.length then
          dC ⟨h.1, lt_of_lt_of_eq h.2
            (by rw [iterateGadget_succ, stepGadget_commodities_length])⟩ else 0))
    (hfL : ∀ (idx : Fin (3 * F.clauses.length)) e,
      (fL idx).edgeLoad e ≤
        if e.1 / (iterateGadget F γ).edges.length = idx.1 then
          ψC ⟨litAuxIdx F.numVars (clauseLit (F.clauses.getD (idx.1 / 3)
            ((0, true), (0, true), (0, true))) (idx.1 % 3)),
            Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
              ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < F.clauses.length))
              (idx.1 % 3) (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩
        else 0)
    (fCl : Fin F.clauses.length →
      RoutingFlow (iterateGadget F (γ + 1)).toEncodedNetwork.toNatNetwork
        (fun h => if h.1 = 0 then ((F.clauses.length ^ γ : ℕ) : ℝ) else 0))
    (hfCl : ∀ (i : Fin F.clauses.length) e,
      (fCl i).edgeLoad e ≤
        if e.1 / (iterateGadget F γ).edges.length / 3 = i.1 then 1 else 0)
    (σ : Fin F.numVars → Bool) :
    let m := F.clauses.length
    let r := F.numVars
    let G := iterateGadget F γ
    let G' := iterateGadget F (γ + 1)
    let hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
      dsimp only [G', G, m]; rw [iterateGadget_succ, stepGadget_commodities_length]
    let ξ := ψC ⟨0, by omega⟩
    let extAssign : ℕ → Bool := fun k => if h : k < r then σ ⟨k, h⟩ else false
    ∃ f : RoutingFlow G'.toEncodedNetwork.toNatNetwork (fun h =>
        if hh0 : h.1 = 0 then dC ⟨0, by omega⟩
        else
          let idx := (h.1 - 1) / G.commodities.length
          let i := idx / 3; let j := idx % 3
          let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          let hi : i < m := by
            have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
            have hlt : h.1 < 1 + 3 * m * G.commodities.length := lt_of_lt_of_eq h.2 hH'
            have : idx < 3 * m := (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)
            omega
          let ξ_l := ψC ⟨litAuxIdx r l,
            Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
              ((0, true), (0, true), (0, true)) hi) j (Nat.mod_lt idx (by omega))))
              (Nat.le_add_right _ _)⟩
          if evalLit extAssign l ∧ 0 < ξ_l then (ξ / ξ_l) * dC ⟨h.1, hH' ▸ h.2⟩ else 0),
      ∀ e, f.edgeLoad e ≤ ξ := by
  intro m r G G' hH' ξ extAssign
  have hGinv := iterateGadget_invariants F γ
  have hG'inv := iterateGadget_invariants F (γ + 1)
  have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
  have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
  have hE' : G'.edges.length = 3 * m * G.edges.length := by
    rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
  change ∀ (idx : Fin (3 * m)) e,
      (fL idx).edgeLoad e ≤
        if e.1 / G.edges.length = idx.1 then
          ψC ⟨litAuxIdx r (clauseLit (F.clauses.getD (idx.1 / 3)
            ((0, true), (0, true), (0, true))) (idx.1 % 3)),
            Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
              ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < m))
              (idx.1 % 3) (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩
        else 0 at hfL
  change ∀ (i : Fin m) e,
      (fCl i).edgeLoad e ≤ if e.1 / G.edges.length / 3 = i.1 then 1 else 0 at hfCl
  let ξ_of (idx : Fin (3 * m)) : ℝ :=
    ψC ⟨litAuxIdx r (clauseLit (F.clauses.getD (idx.1 / 3)
      ((0, true), (0, true), (0, true))) (idx.1 % 3)),
      Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
        ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < m)) (idx.1 % 3)
        (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩
  let sc (idx : Fin (3 * m)) : ℝ :=
    if evalLit extAssign (clauseLit (F.clauses.getD (idx.1 / 3)
      ((0, true), (0, true), (0, true))) (idx.1 % 3)) ∧ 0 < ξ_of idx then
      ξ / ξ_of idx else 0
  let flCopies := flowFinsetSum (d := fun idx : Fin (3 * m) =>
      sc idx • (fun h : Fin G'.commodities.length =>
        if hlt : 1 + idx.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx.1 + 1) * G.commodities.length then
          dC ⟨h.1, hH' ▸ h.2⟩ else 0)) Finset.univ fun idx =>
    (fL idx).smul (by
      dsimp only [sc]; split_ifs with hcond
      · exact div_nonneg hξ_pos.le hcond.2.le
      · exact le_rfl)
  let unsatCl : Finset (Fin m) := Finset.univ.filter fun i =>
    !evalClause3 extAssign (F.clauses.getD i.1 ((0, true), (0, true), (0, true)))
  have hcard_unsat : (unsatCl.card : ℝ) = (F.countUnsat extAssign : ℝ) := by
    rw [Compact3CNF.countUnsat_eq]
    exact_mod_cast card_filter_getD_eq_countP ((0, true), (0, true), (0, true)) F.clauses
      (fun cl => !evalClause3 extAssign cl)
  have hcu : 0 < F.countUnsat extAssign := by
    have h0 := hunsat extAssign; by_contra hc; push Not at hc
    have hz : F.countUnsat extAssign = 0 := by omega
    rw [hz, mul_zero] at h0; omega
  have hunsat_pos : (0 : ℝ) < (unsatCl.card : ℝ) * ((m ^ γ : ℕ) : ℝ) := by
    rw [hcard_unsat]; positivity
  let scST : ℝ := dC ⟨0, by omega⟩ / ((unsatCl.card : ℝ) * ((m ^ γ : ℕ) : ℝ))
  let flTop := (flowFinsetSum unsatCl fCl).smul (a := scST)
    (div_nonneg (hd0_nn _) hunsat_pos.le)
  have hscST_le : scST ≤ ξ := by
    dsimp only [scST]; rw [hcard_unsat, div_le_iff₀ (by positivity)]
    have h1 : (m : ℝ) ≤ (pcpGapDen : ℝ) * (F.countUnsat extAssign : ℝ) := by
      exact_mod_cast hunsat extAssign
    have h2 : ((m ^ (γ + 1) : ℕ) : ℝ) ≤
        (pcpGapDen : ℝ) * ((F.countUnsat extAssign : ℝ) * ((m ^ γ : ℕ) : ℝ)) := by
      rw [pow_succ, mul_comm, Nat.cast_mul]
      have hmg : (0 : ℝ) ≤ ((m ^ γ : ℕ) : ℝ) := by positivity
      nlinarith
    have hdp : (0 : ℝ) < (pcpGapDen : ℝ) := pcpGapDen_pos_real
    nlinarith
  refine ⟨flowCongr (flCopies.add flTop) fun h => ?_, fun e => ?_⟩
  · by_cases hh0 : h.1 = 0
    · simp only [hh0, ↓reduceIte, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply]
      have h1 : (∑ idx : Fin (3 * m), sc idx *
          (if hlt : 1 + idx.1 * G.commodities.length ≤ 0 ∧
            0 < 1 + (idx.1 + 1) * G.commodities.length then
            dC ⟨0, by omega⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun idx _ => by simp
      have h2 : scST * (∑ _i ∈ unsatCl, ((m ^ γ : ℕ) : ℝ)) = dC ⟨0, by omega⟩ := by
        simp only [Finset.sum_const, nsmul_eq_mul, scST]
        exact div_mul_cancel₀ _ hunsat_pos.ne'
      rw [h1, h2, zero_add]
    · set idx₀ : Fin (3 * m) := ⟨(h.1 - 1) / G.commodities.length, by
        have := lt_of_lt_of_eq h.2 hH'
        exact (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)⟩
      simp only [hh0, ↓reduceIte, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, Finset.sum_const_zero, mul_zero, add_zero]
      rw [Finset.sum_eq_single idx₀]
      · have hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length := by
          have hdm := Nat.div_add_mod (h.1 - 1) G.commodities.length
          rw [mul_comm] at hdm
          have hml := Nat.mod_lt (h.1 - 1) hHpos
          have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
          dsimp [idx₀] at hm1 ⊢; constructor <;> omega
        simp only [hlt, and_self, ↓reduceDIte, sc, ξ_of, idx₀]
        split_ifs <;> ring
      · intro idx _ hne
        have hnot : ¬(1 + idx.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx.1 + 1) * G.commodities.length) := by
          rintro ⟨ha, hb⟩; apply hne; ext; dsimp [idx₀]
          have := Nat.div_eq_of_lt_le (show idx.1 * G.commodities.length ≤ h.1 - 1 by omega)
            (show h.1 - 1 < (idx.1 + 1) * G.commodities.length by omega)
          omega
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
  · set idx := e.1 / G.edges.length
    have hidx : idx < 3 * m := by
      have := lt_of_lt_of_eq e.2 hE'
      exact (Nat.div_lt_iff_lt_mul hEpos).mpr this
    set i := idx / 3; set j := idx % 3
    have hi : i < m := by omega
    have hj : j < 3 := Nat.mod_lt _ (by omega)
    set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
    rw [edgeLoad_flowCongr]
    refine (edgeLoad_add_le _ _ _).trans ?_
    rw [edgeLoad_smul]
    have hcop_le : flCopies.edgeLoad e ≤ if evalLit extAssign l then ξ else 0 := by
      refine (edgeLoad_flowFinsetSum_le _ _ _).trans ?_
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · rw [edgeLoad_smul]
        have hle := hfL ⟨idx, hidx⟩ e
        dsimp only [idx] at hle; simp only [↓reduceIte] at hle
        dsimp only [sc, ξ_of]
        split_ifs with h1 h2
        · have hdiv : ξ / ψC ⟨litAuxIdx r l, _⟩ * (fL ⟨idx, hidx⟩).edgeLoad e ≤
              ξ / ψC ⟨litAuxIdx r l, _⟩ * ψC ⟨litAuxIdx r l, _⟩ :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hξ_pos.le h1.2.le)
          rwa [div_mul_cancel₀ _ h1.2.ne'] at hdiv
        · exact absurd h1.1 h2
        · simp only [zero_mul]; exact hξ_pos.le
        · simp
      · intro idx' _ hne
        rw [edgeLoad_smul]
        have h0 : (fL idx').edgeLoad e ≤ 0 := by
          have := hfL idx' e
          have hne' : idx ≠ idx'.1 := fun h => hne (Fin.ext h.symm)
          simpa [idx, hne'] using this
        rw [le_antisymm h0 ((fL idx').edgeLoad_nonneg _), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have htop_le : (flowFinsetSum unsatCl fCl).edgeLoad e ≤
        if evalLit extAssign l then 0 else 1 := by
      refine (edgeLoad_flowFinsetSum_le _ _ _).trans ?_
      by_cases hsat_i : evalLit extAssign l = true
      · simp only [hsat_i, ↓reduceIte]
        refine Finset.sum_nonpos fun i' hi' => ?_
        have hnot_mem : i' ≠ ⟨i, hi⟩ := by
          intro heq; subst heq
          have hf := (Finset.mem_filter.mp hi').2
          simp only [Bool.not_eq_true'] at hf
          have : evalClause3 extAssign (F.clauses.getD i ((0, true), (0, true), (0, true))) =
              true := by
            rw [evalClause3_eq]
            have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases this with hj0 | hj1 | hj2
            · simp only [l, hj0, clauseLit_zero] at hsat_i; rw [hsat_i]; simp
            · simp only [l, hj1, clauseLit_one] at hsat_i; rw [hsat_i]; simp
            · simp only [l, hj2, clauseLit_two] at hsat_i; rw [hsat_i]; simp
          rw [this] at hf; exact Bool.noConfusion hf
        have hne' : i ≠ i'.1 := fun h => hnot_mem (Fin.ext h.symm)
        simpa [i, idx, hne'] using hfCl i' e
      · simp only [hsat_i, Bool.false_eq_true, ↓reduceIte]
        by_cases himem : ⟨i, hi⟩ ∈ unsatCl
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simpa [i, idx] using hfCl ⟨i, hi⟩ e
          · intro i' _ hne
            have hne' : i ≠ i'.1 := fun h => hne (Fin.ext h.symm)
            have h0 := hfCl i' e
            simp only [i, idx, hne', ↓reduceIte] at h0
            exact le_antisymm h0 ((fCl i').edgeLoad_nonneg _)
          · intro h; exact (h himem).elim
        · refine (Finset.sum_nonpos fun i' hi' => ?_).trans zero_le_one
          have hne' : i ≠ i'.1 := fun h => himem (by convert hi' using 1; ext; exact h)
          simpa [i, idx, hne'] using hfCl i' e
    have hsc_nn : 0 ≤ scST := div_nonneg (hd0_nn _) hunsat_pos.le
    by_cases hsat_i : evalLit extAssign l = true
    · simp only [hsat_i, ↓reduceIte] at hcop_le htop_le
      have htop0 : (flowFinsetSum unsatCl fCl).edgeLoad e = 0 :=
        le_antisymm htop_le ((flowFinsetSum unsatCl fCl).edgeLoad_nonneg _)
      rw [htop0, mul_zero, add_zero]; exact hcop_le
    · simp only [hsat_i, Bool.false_eq_true, ↓reduceIte] at hcop_le htop_le
      have hcop0 : flCopies.edgeLoad e = 0 :=
        le_antisymm hcop_le (flCopies.edgeLoad_nonneg _)
      rw [hcop0, zero_add]
      exact (mul_le_mul_of_nonneg_left htop_le hsc_nn).trans (by rwa [mul_one])

/-- Positive-scale (`ψ_0 > 0`) Bernoulli convex combination step for `cone_routable_of_unsat`. -/
private theorem cone_routable_step_pos (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars)
    (hunsat : ∀ σ : ℕ → Bool, F.clauses.length ≤ pcpGapDen * F.countUnsat σ) (γ : ℕ)
    (dC : Fin (1 + 3 * F.clauses.length * (iterateGadget F γ).commodities.length) → ℝ)
    (ψC : Fin (1 + 2 * F.numVars + 3 * F.clauses.length * (iterateGadget F γ).numAux) → ℝ)
    (hd_nn : ∀ k, 0 ≤ dC k)
    (hd0_le : (pcpGapDen : ℝ) * dC ⟨0, by omega⟩ ≤
      ((F.clauses.length ^ (γ + 1) : ℕ) : ℝ) * ψC ⟨0, by omega⟩)
    (hlit_nn : ∀ (t : ℕ) (_ : t < 2 * F.numVars), 0 ≤ ψC ⟨1 + t, by omega⟩)
    (hlit_sum : ∀ (k : ℕ) (_ : k < F.numVars),
      ψC ⟨1 + k, by omega⟩ + ψC ⟨1 + F.numVars + k, by omega⟩ = ψC ⟨0, by omega⟩)
    (hξ_pos : 0 < ψC ⟨0, by omega⟩)
    (fCopy : ∀ idx : Fin (3 * F.clauses.length),
      RoutingFlow (iterateGadget F γ).toEncodedNetwork.toNatNetwork
        (fun k => dC ⟨1 + idx.1 * (iterateGadget F γ).commodities.length + k.1, by
          have hk2 : k.1 < (iterateGadget F γ).commodities.length := k.2
          have h1 := Nat.mul_le_mul_right (iterateGadget F γ).commodities.length
            (show idx.1 + 1 ≤ 3 * F.clauses.length by omega)
          rw [add_mul, one_mul] at h1; omega⟩))
    (hfCopy : ∀ (idx : Fin (3 * F.clauses.length)) e,
      (fCopy idx).edgeLoad e ≤
        ψC ⟨litAuxIdx F.numVars (clauseLit (F.clauses.getD (idx.1 / 3)
          ((0, true), (0, true), (0, true))) (idx.1 % 3)),
          Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
            ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < F.clauses.length))
            (idx.1 % 3) (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩) :
    let hH' : (iterateGadget F (γ + 1)).commodities.length =
        1 + 3 * F.clauses.length * (iterateGadget F γ).commodities.length := by
      rw [iterateGadget_succ, stepGadget_commodities_length]
    IsDynRoutable (iterateGadget F (γ + 1)).toEncodedNetwork.toNatNetwork
      (fun _ => ψC ⟨0, by omega⟩) (dC ∘ Fin.cast hH') := by
  intro hH'
  let m := F.clauses.length
  let r := F.numVars
  let G := iterateGadget F γ
  let G' := iterateGadget F (γ + 1)
  have hGinv := iterateGadget_invariants F γ
  have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
  have hH_lt : ∀ (idx : Fin (3 * m)) (k : Fin G.commodities.length),
      1 + idx.1 * G.commodities.length + k.1 < 1 + 3 * m * G.commodities.length := fun idx k => by
    have h1 := Nat.mul_le_mul_right G.commodities.length (show idx.1 + 1 ≤ 3 * m by omega)
    rw [add_mul, one_mul] at h1; omega
  let ξ := ψC ⟨0, by omega⟩
  let p : Fin r → ℝ := fun k => ψC ⟨1 + k.1, by omega⟩ / ξ
  have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg (hlit_nn k.1 (by omega)) hξ_pos.le
  have hp1 : ∀ k, p k ≤ 1 := fun k =>
    (div_le_one hξ_pos).mpr (by
      have h2 : 0 ≤ ψC ⟨1 + r + k.1, by omega⟩ := by
        rw [show (⟨1 + r + k.1, by omega⟩ : Fin (1 + 2 * r + 3 * m * G.numAux)) =
            ⟨1 + (r + k.1), by omega⟩ from Fin.ext (by dsimp; omega)]
        exact hlit_nn (r + k.1) (by omega)
      linarith [hlit_sum k.1 k.2])
  have hlit_prob : ∀ k : Fin r, ∀ b : Bool,
      (if b then p k else 1 - p k) =
      ψC ⟨litAuxIdx r (k.1, b), by have := litAuxIdx_lt (l := (k.1, b)) k.2; omega⟩ / ξ := by
    intro k b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, litAuxIdx_eq, p]
      rw [show 1 - ψC ⟨1 + k.1, by omega⟩ / ξ =
          (ξ - ψC ⟨1 + k.1, by omega⟩) / ξ by rw [sub_div, div_self hξ_pos.ne']]
      congr 1; linarith [hlit_sum k.1 k.2]
    · simp [litAuxIdx_eq, p]
  have hlift_all : ∀ idx : Fin (3 * m),
      ∃ f : RoutingFlow G'.toEncodedNetwork.toNatNetwork (fun h =>
          if hlt : 1 + idx.1 * G.commodities.length ≤ h.1 ∧
              h.1 < 1 + (idx.1 + 1) * G.commodities.length then
            dC ⟨h.1, hH' ▸ h.2⟩ else 0),
        ∀ e, f.edgeLoad e ≤
          if e.1 / G.edges.length = idx.1 then
            ψC ⟨litAuxIdx r (clauseLit (F.clauses.getD (idx.1 / 3) ((0, true), (0, true), (0,
              true))) (idx.1 % 3)),
              Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
                ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < m)) (idx.1 % 3)
                (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩
          else 0 := by
    intro idx
    obtain ⟨fL, hfL⟩ := exists_liftCopyFlow F hm γ idx (fCopy idx)
    refine ⟨flowCongr fL (fun h => by
      dsimp; split_ifs with hlt
      · congr 1; ext; dsimp only [G, Fin.val_cast]; omega
      · rfl), fun e => ?_⟩
    rw [edgeLoad_flowCongr, hfL e]
    split_ifs
    · exact hfCopy idx _
    · exact le_rfl
  choose fL hfL using hlift_all
  choose fCl hfCl using fun i : Fin m => exists_clause_st_flow F hm γ i
  have hidx_h : ∀ h : Fin G'.commodities.length, h.1 ≠ 0 →
      (h.1 - 1) / G.commodities.length / 3 < m := fun h hh0 => by
    have hlt : h.1 < 1 + 3 * m * G.commodities.length := lt_of_lt_of_eq h.2 hH'
    have : (h.1 - 1) / G.commodities.length < 3 * m :=
      (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)
    omega
  choose fAssign hfAssign_load using fun σ : Fin r → Bool =>
    exists_assign_flow F hm hvalid hunsat γ dC ψC hd_nn hd0_le hξ_pos fL hfL fCl hfCl σ
  let fFinal := flowFinsetSum Finset.univ fun σ : Fin r → Bool =>
    (fAssign σ).smul (a := bernWeight r p σ) (bernWeight_nonneg hp0 hp1 σ)
  rw [isDynRoutable_iff]
  refine ⟨flowCongr fFinal fun h => ?_, fun e => ?_⟩
  · rw [Finset.sum_apply]
    by_cases hh0 : h.1 = 0
    · simp only [hh0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_mul, sum_bernWeight, one_mul]
      dsimp [Function.comp_apply]; congr 1; ext; exact hh0.symm
    · let idx := (h.1 - 1) / G.commodities.length
      let i := idx / 3; let j := idx % 3
      have hi : i < m := hidx_h h hh0
      have hj : j < 3 := Nat.mod_lt _ (by omega)
      let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
      have hv : l.1 < r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
      let ξ_l := ψC ⟨litAuxIdx r l, by have := litAuxIdx_lt hv; omega⟩
      simp only [hh0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      by_cases hξl_pos : 0 < ξ_l
      · have hξl_pos' : 0 < ψC ⟨litAuxIdx F.numVars (clauseLit (F.clauses.getD
            ((h.1 - 1) / (iterateGadget F γ).commodities.length / 3)
            ((0, true), (0, true), (0, true)))
            ((h.1 - 1) / (iterateGadget F γ).commodities.length % 3)),
            by have := litAuxIdx_lt hv; dsimp only [r, l, i, j, idx, G] at this; omega⟩ := hξl_pos
        simp only [hξl_pos', and_true]
        have hev : ∀ σ : Fin r → Bool,
            evalLit (fun k => if h : k < F.numVars then σ ⟨k, h⟩ else false)
              (clauseLit (F.clauses.getD ((h.1 - 1) / (iterateGadget F γ).commodities.length / 3)
                ((0, true), (0, true), (0, true)))
                ((h.1 - 1) / (iterateGadget F γ).commodities.length % 3)) =
            (σ ⟨l.1, hv⟩ == l.2) := fun σ => by
          have hv' : (clauseLit (F.clauses.getD
              ((h.1 - 1) / (iterateGadget F γ).commodities.length / 3)
              ((0, true), (0, true), (0, true)))
              ((h.1 - 1) / (iterateGadget F γ).commodities.length % 3)).1 < F.numVars := hv
          rw [evalLit_eq]; simp only [hv', ↓reduceDIte]; rfl
        simp_rw [hev, mul_ite, mul_zero]
        rw [show (∑ σ : Fin r → Bool,
            if (σ ⟨l.1, hv⟩ == l.2) = true then
              bernWeight r p σ * (ξ / ξ_l * dC ⟨h.1, hH' ▸ h.2⟩)
            else 0) =
            (∑ σ : Fin r → Bool, if (σ ⟨l.1, hv⟩ == l.2) = true then bernWeight r p σ else 0) *
              (ξ / ξ_l) * dC ⟨h.1, hH' ▸ h.2⟩ by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring]
        rw [sum_bernWeight_lit p ⟨l.1, hv⟩ l.2, hlit_prob ⟨l.1, hv⟩ l.2,
          div_mul_div_cancel₀ hξ_pos.ne', div_self hξl_pos.ne', one_mul]
        dsimp [Function.comp_apply]; rfl
      · have hξl0 : ξ_l = 0 := by
          have hnn : 0 ≤ ξ_l := by
            dsimp [ξ_l]; simp only [litAuxIdx_eq]; split_ifs
            · exact hlit_nn l.1 (by omega)
            · rw [show (⟨1 + r + l.1, by omega⟩ : Fin (1 + 2 * r + 3 * m * G.numAux)) =
                  ⟨1 + (r + l.1), by omega⟩ from Fin.ext (by dsimp; omega)]
              exact hlit_nn (r + l.1) (by omega)
          linarith
        have hdh0 : (dC ∘ Fin.cast hH') h = 0 := by
          have hlt_h : h.1 < 1 + 3 * m * G.commodities.length := lt_of_lt_of_eq h.2 hH'
          have hidx : idx < 3 * m := (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)
          let h0 : Fin G.commodities.length :=
            ⟨(h.1 - 1) % G.commodities.length, Nat.mod_lt _ hHpos⟩
          have hrout0 := hfCopy ⟨idx, hidx⟩
          have hne_ep : G.toEncodedNetwork.toNatNetwork.commSrc h0 ≠
              G.toEncodedNetwork.toNatNetwork.commDst h0 := by
            rw [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
            exact (hGinv.2.2.2.2.1 _ (List.getElem_mem h0.2)).2.2
          have hcut := cut_lower_bound_ne (isDynRoutable_iff.mpr ⟨fCopy ⟨idx, hidx⟩, hrout0⟩)
            (fun _ => hd_nn _) {G.toEncodedNetwork.toNatNetwork.commSrc h0}
          have hzero_cap : (∑ _e ∈ Finset.univ.filter fun e =>
              (G.toEncodedNetwork.toNatNetwork.edgeSrc e ∈
                ({G.toEncodedNetwork.toNatNetwork.commSrc h0} : Finset ℕ)) ≠
              (G.toEncodedNetwork.toNatNetwork.edgeDst e ∈
                ({G.toEncodedNetwork.toNatNetwork.commSrc h0} : Finset ℕ)),
              ξ_l) = 0 := by simp [hξl0]
          have hmem_cut : h0 ∈ Finset.univ.filter (fun k : Fin G.commodities.length =>
              (G.toEncodedNetwork.toNatNetwork.commSrc k ∈
                ({G.toEncodedNetwork.toNatNetwork.commSrc h0} : Finset ℕ)) ≠
              (G.toEncodedNetwork.toNatNetwork.commDst k ∈
                ({G.toEncodedNetwork.toNatNetwork.commSrc h0} : Finset ℕ))) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ h0, by
              simp only [Finset.mem_singleton]
              exact fun heq => hne_ep (heq.mp trivial).symm⟩
          have hd_le_zero : dC ⟨1 + idx * G.commodities.length + h0.1,
              hH_lt ⟨idx, hidx⟩ h0⟩ ≤ 0 := by
            have hterm := Finset.single_le_sum (f := fun k : Fin G.commodities.length =>
                dC ⟨1 + idx * G.commodities.length + k.1, hH_lt ⟨idx, hidx⟩ k⟩)
              (fun k _ => hd_nn _) hmem_cut
            linarith [hcut, hzero_cap]
          have hdh_eq : (dC ∘ Fin.cast hH') h =
              dC ⟨1 + idx * G.commodities.length + h0.1, hH_lt ⟨idx, hidx⟩ h0⟩ := by
            dsimp only [Function.comp_apply, Fin.val_cast, idx, h0]; congr 1; ext
            have := Nat.div_add_mod (h.1 - 1) G.commodities.length
            rw [mul_comm] at this; dsimp only [Fin.val_cast]; omega
          have hnn' : 0 ≤ (dC ∘ Fin.cast hH') h := hd_nn (Fin.cast hH' h)
          linarith
        rw [hdh0]
        have hξl_pos' : ¬(0 < ψC ⟨litAuxIdx F.numVars (clauseLit (F.clauses.getD
            ((h.1 - 1) / (iterateGadget F γ).commodities.length / 3)
            ((0, true), (0, true), (0, true)))
            ((h.1 - 1) / (iterateGadget F γ).commodities.length % 3)),
            by have := litAuxIdx_lt hv; dsimp only [r, l, i, j, idx, G] at this; omega⟩) := hξl_pos
        exact Finset.sum_eq_zero fun σ _ => by
          simp only [hξl_pos', and_false, ↓reduceIte, mul_zero]
  · rw [edgeLoad_flowCongr]
    refine (edgeLoad_flowFinsetSum_le _ _ _).trans ?_
    calc ∑ σ : Fin r → Bool,
          ((fAssign σ).smul (a := bernWeight r p σ) (bernWeight_nonneg hp0 hp1 σ)).edgeLoad e
        ≤ ∑ σ : Fin r → Bool, bernWeight r p σ * ξ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [edgeLoad_smul]
          exact mul_le_mul_of_nonneg_left (hfAssign_load σ e) (bernWeight_nonneg hp0 hp1 σ)
      _ = (∑ σ : Fin r → Bool, bernWeight r p σ) * ξ := (Finset.sum_mul _ _ _).symm
      _ = ξ := by rw [sum_bernWeight, one_mul]

/-- **Routing upper bound (Lemma 2.1, soundness direction)**: if every truth assignment falsifies
at least `m / pcpGapDen` clauses of `F`, then every cone point `(d, ψ)` with `ψ 0 ≥ 0` is
dynamically routable in `G_γ` with edge capacity `ψ 0`. -/
theorem cone_routable_of_unsat (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars)
    (hunsat : ∀ σ : ℕ → Bool, F.clauses.length ≤ pcpGapDen * F.countUnsat σ) :
    ∀ (γ : ℕ) (d : Fin (iterateGadget F γ).commodities.length → ℝ)
      (ψ : Fin (iterateGadget F γ).numAux → ℝ),
      ConeSat (iterateGadget F γ) d ψ →
      0 ≤ ψ ⟨0, iterateGadget_numAux_pos F γ⟩ →
      IsDynRoutable (iterateGadget F γ).toEncodedNetwork.toNatNetwork
        (fun _ => ψ ⟨0, iterateGadget_numAux_pos F γ⟩) d := by
  set m := F.clauses.length
  set r := F.numVars
  intro γ
  induction γ with
  | zero =>
      intro d ψ hcs _
      have hH0 : (iterateGadget F 0).commodities.length = 1 := by simp
      have hA0 : (iterateGadget F 0).numAux = 1 := by simp
      have hE0 : (iterateGadget F 0).edges.length = 1 := by simp
      have h0 := hcs.2 ⟨[1, -1], 0⟩ (by simp)
      have hs1 : (∑ k : Fin (iterateGadget F 0).commodities.length,
          (([1, -1] : List ℤ).getD k.1 0 : ℝ) * d k) = d ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro k _ hne; exfalso; exact hne (Fin.ext (by have := k.2; omega))
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : (∑ a : Fin (iterateGadget F 0).numAux,
          (([1, -1] : List ℤ).getD ((iterateGadget F 0).commodities.length + a.1) 0 : ℝ) * ψ a) =
          -ψ ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro a _ hne; exfalso; exact hne (Fin.ext (by have := a.2; omega))
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2] at h0; simp only [Int.cast_zero] at h0
      rw [isDynRoutable_iff]
      refine ⟨{
        fwd := fun h e => if h.1 = 0 ∧ e.1 = 0 then d ⟨0, by simp⟩ else 0
        bwd := fun _ _ => 0
        fwd_nonneg := fun _ _ => by
          split_ifs
          · exact hcs.1 _
          · exact le_rfl
        bwd_nonneg := fun _ _ => le_rfl
        conserve := fun h v => by
          have hh : h = ⟨0, by simp⟩ := Fin.ext (by
            have hh' : h.1 < 1 := by simpa using h.2
            dsimp; omega)
          subst hh
          have hse : ∀ f : Fin (iterateGadget F 0).edges.length → ℝ,
              (∑ e : Fin (iterateGadget F 0).edges.length, f e) = f ⟨0, by simp⟩ := fun f =>
            Finset.sum_eq_single ⟨0, by simp⟩
              (fun e _ hne => (hne (Fin.ext (by
                have he' : e.1 < 1 := by simpa using e.2
                dsimp; omega))).elim)
              (fun h => (h (Finset.mem_univ _)).elim)
          rw [hse]
          simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
            EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
            iterateGadget_zero, baseGadget_edges, baseGadget_commodities,
            List.getElem_cons_zero, ↓reduceIte, and_self, sub_zero]
          split_ifs <;> simp_all
      }, fun e => by
        have he : e = ⟨0, by simp⟩ := Fin.ext (by
          have he' : e.1 < 1 := by simpa using e.2
          dsimp; omega)
        subst he
        rw [RoutingFlow.edgeLoad_eq_sum, Finset.sum_eq_single ⟨0, by simp⟩]
        · simp; linarith
        · intro k _ hne; exfalso; exact hne (Fin.ext (by
            have hk' : k.1 < 1 := by simpa using k.2
            dsimp; omega))
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
  | succ γ ih =>
      set G := iterateGadget F γ
      set G' := iterateGadget F (γ + 1)
      intro d ψ hcs hψ0
      have hGinv := iterateGadget_invariants F γ
      have hG'inv := iterateGadget_invariants F (γ + 1)
      have hstep : G' = stepGadget F G := iterateGadget_succ F γ
      have hV2 : 2 ≤ G.numVertices := hGinv.1
      have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
      have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
      have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
      have hE' : G'.edges.length = 3 * m * G.edges.length := by
        rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
      have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
        rw [hstep, stepGadget_commodities_length]
      have hA' : G'.numAux = 1 + 2 * r + 3 * m * G.numAux := by
        rw [hstep, stepGadget_numAux]
      -- Extract top-level demand bound, literal equations, and sub-copy cone satisfaction.
      let dC : Fin (1 + 3 * m * G.commodities.length) → ℝ := d ∘ Fin.cast hH'.symm
      let ψC : Fin (1 + 2 * r + 3 * m * G.numAux) → ℝ := ψ ∘ Fin.cast hA'.symm
      have hrow_sat : ∀ c ∈ (stepGadget F G).constraints,
          (∑ k : Fin (1 + 3 * m * G.commodities.length), (c.coeffs.getD k.1 0 : ℝ) * dC k) +
          (∑ a : Fin (1 + 2 * r + 3 * m * G.numAux),
            (c.coeffs.getD ((1 + 3 * m * G.commodities.length) + a.1) 0 : ℝ) * ψC a) ≤
          (c.bound : ℝ) := by
        intro c hc
        have := hcs.2 c (by change c ∈ G'.constraints; rw [hstep]; exact hc)
        refine le_trans (le_of_eq ?_) this
        congr 1
        · exact (Fintype.sum_equiv (finCongr hH') _ _ fun _ => rfl).symm
        · rw [hH']; exact (Fintype.sum_equiv (finCongr hA') _ _ fun _ => rfl).symm
      have hd0_le : (pcpGapDen : ℝ) * dC ⟨0, by omega⟩ ≤
        ((m ^ (γ + 1) : ℕ) : ℝ) * ψC ⟨0, by omega⟩ := by
        have htop := hrow_sat _ (by
          rw [stepGadget_constraints, show F.clauses.length = m from rfl,
            show F.numVars = r from rfl]
          exact List.mem_cons_self)
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)] at htop
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show (0 : ℕ) < 1 + 3 * m * G.commodities.length by omega,
          show ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) by omega,
          show 1 + 3 * m * G.commodities.length <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          ↓reduceDIte, Nat.sub_self, Int.cast_neg, Int.cast_natCast, Int.cast_zero,
          neg_mul] at htop
        rw [hGinv.2.2.1, show (m * m ^ γ : ℕ) = m ^ (γ + 1) by rw [pow_succ, mul_comm]] at htop
        linarith
      have hlit_nn : ∀ k : ℕ, (hk : k < 2 * r) → 0 ≤ ψC ⟨1 + k, by omega⟩ := by
        intro k hk
        have hsat := hrow_sat _ (by
          rw [stepGadget_constraints, show F.clauses.length = m from rfl,
            show F.numVars = r from rfl]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))))
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl; omega)] at hsat
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 + 3 * m * G.commodities.length) by
            omega,
          show 1 + 3 * m * G.commodities.length + 1 + k <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero,
          show 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
            1 + k by omega] at hsat
        linarith
      have hlit_sum : ∀ k : ℕ, (hk : k < r) →
          ψC ⟨1 + k, by omega⟩ + ψC ⟨1 + r + k, by omega⟩ = ψC ⟨0, by omega⟩ := by
        intro k hk
        have h1 := hrow_sat _ (by
          rw [stepGadget_constraints, show F.clauses.length = m from rfl,
            show F.numVars = r from rfl]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
              List.mem_cons_self⟩)))))
        have h2 := hrow_sat _ (by
          rw [stepGadget_constraints, show F.clauses.length = m from rfl,
            show F.numVars = r from rfl]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
              List.mem_cons_of_mem _ List.mem_cons_self⟩)))))
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)] at h1 h2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 + 3 * m * G.commodities.length) by
            omega,
          show ¬(1 + 3 * m * G.commodities.length + 1 + r + k < 1 + 3 * m * G.commodities.length) by
            omega,
          show ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) by omega,
          show 1 + 3 * m * G.commodities.length + 1 + k <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          show 1 + 3 * m * G.commodities.length + 1 + r + k <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          show 1 + 3 * m * G.commodities.length <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_zero,
          Nat.sub_self,
          show 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
            1 + k by omega,
          show 1 + 3 * m * G.commodities.length + 1 + r + k - (1 + 3 * m * G.commodities.length) =
            1 + r + k by omega] at h1 h2
        linarith
      -- For each copy `idx < 3*m`, obtain an IH routing flow `fCopy idx` of capacity `ξ_{l_{i,j}}`.
      have hH_lt : ∀ (idx : Fin (3 * m)) (k : Fin G.commodities.length),
          1 + idx.1 * G.commodities.length + k.1 < 1 + 3 * m * G.commodities.length :=
        fun idx k => by
          have h1 := Nat.mul_le_mul_right G.commodities.length (show idx.1 + 1 ≤ 3 * m by omega)
          rw [add_mul, one_mul] at h1; omega
      have hA_lt : ∀ (idx : Fin (3 * m)) (a : Fin G.numAux),
          1 + 2 * r + idx.1 * G.numAux + a.1 < 1 + 2 * r + 3 * m * G.numAux := fun idx a => by
        have h1 := Nat.mul_le_mul_right G.numAux (show idx.1 + 1 ≤ 3 * m by omega)
        rw [add_mul, one_mul] at h1; omega
      have hcopy_flow : ∀ idx : Fin (3 * m),
          let i := idx.1 / 3; let j := idx.1 % 3
          let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          let d_idx : Fin G.commodities.length → ℝ := fun k =>
            dC ⟨1 + idx.1 * G.commodities.length + k.1, hH_lt idx k⟩
          let ξ_l : ℝ := ψC ⟨litAuxIdx r l,
            Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _
              (list_getD_mem ((0, true), (0, true), (0, true)) (by omega : i < m)) j
              (Nat.mod_lt _ (by omega)))) (Nat.le_add_right _ _)⟩
          IsDynRoutable G.toEncodedNetwork.toNatNetwork (fun _ => ξ_l) d_idx := by
        intro idx
        set i := idx.1 / 3; set j := idx.1 % 3
        have hi : i < m := by omega
        have hj : j < 3 := Nat.mod_lt _ (by omega)
        set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        have hv : l.1 < r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
        have hbind : ψC ⟨1 + 2 * r + idx.1 * G.numAux, hA_lt idx ⟨0, hApos⟩⟩ =
            ψC ⟨litAuxIdx r l, by have := litAuxIdx_lt hv; omega⟩ := by
          have hidx_eq : 3 * i + j = idx.1 := by dsimp [i, j]; omega
          have h1 := hrow_sat ⟨sparseRow ((1 + 3 * m * G.commodities.length) +
              (1 + 2 * r + 3 * m * G.numAux))
              [(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx.1 * G.numAux, 1),
               (1 + 3 * m * G.commodities.length + litAuxIdx r l, -1)], 0⟩ (by
            rw [stepGadget_constraints, show F.clauses.length = m from rfl,
              show F.numVars = r from rfl]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_self)
          have h2 := hrow_sat ⟨sparseRow ((1 + 3 * m * G.commodities.length) +
              (1 + 2 * r + 3 * m * G.numAux))
              [(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx.1 * G.numAux, -1),
               (1 + 3 * m * G.commodities.length + litAuxIdx r l, 1)], 0⟩ (by
            rw [stepGadget_constraints, show F.clauses.length = m from rfl,
              show F.numVars = r from rfl]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hA_b := hA_lt idx ⟨0, hApos⟩
          rw [sum_sparseRow dC ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · dsimp at hA_b; omega
            · have := litAuxIdx_lt hv; omega)] at h1 h2
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            show ¬(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx.1 * G.numAux <
              1 + 3 * m * G.commodities.length) by omega,
            show ¬(1 + 3 * m * G.commodities.length + litAuxIdx r l <
              1 + 3 * m * G.commodities.length) by omega,
            show 1 + 3 * m * G.commodities.length + 1 + 2 * r + idx.1 * G.numAux <
              (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by
              dsimp at hA_b; omega,
            show 1 + 3 * m * G.commodities.length + litAuxIdx r l <
              (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by
              have := litAuxIdx_lt hv; omega,
            ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_zero,
            show 1 + 3 * m * G.commodities.length + 1 + 2 * r + idx.1 * G.numAux -
              (1 + 3 * m * G.commodities.length) = 1 + 2 * r + idx.1 * G.numAux by omega,
            show 1 + 3 * m * G.commodities.length + litAuxIdx r l -
              (1 + 3 * m * G.commodities.length) = litAuxIdx r l by omega] at h1 h2
          linarith
        let d_idx : Fin G.commodities.length → ℝ := fun k =>
          dC ⟨1 + idx.1 * G.commodities.length + k.1, hH_lt idx k⟩
        let ψ_idx : Fin G.numAux → ℝ := fun a =>
          ψC ⟨1 + 2 * r + idx.1 * G.numAux + a.1, hA_lt idx a⟩
        have hcs_idx : ConeSat G d_idx ψ_idx := by
          refine ⟨fun k => hcs.1 _, fun c hc => ?_⟩
          have hmem : liftConstraint m r G.commodities.length G.numAux idx.1 c ∈
              (stepGadget F G).constraints := by
            rw [stepGadget_constraints, show F.clauses.length = m from rfl,
              show F.numVars = r from rfl]
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨idx.1, List.mem_range.mpr idx.2, List.mem_map.mpr ⟨c, hc,
                rfl⟩⟩))
          have hsat := hrow_sat _ hmem
          rw [eval_liftConstraint idx.2 (hGinv.2.2.2.2.2.2 c hc).1 dC ψC,
            liftConstraint_eq] at hsat
          rw [(hGinv.2.2.2.2.2.2 c hc).2]
          exact hsat
        have hψ_idx0_nn : 0 ≤ ψ_idx ⟨0, hApos⟩ := by
          dsimp [ψ_idx]; rw [hbind]
          simp only [litAuxIdx_eq]; split_ifs
          · exact hlit_nn l.1 (by omega)
          · rw [show (⟨1 + r + l.1, by omega⟩ : Fin (1 + 2 * r + 3 * m * G.numAux)) =
                ⟨1 + (r + l.1), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hlit_nn (r + l.1) (by omega)
        have hih := ih d_idx ψ_idx hcs_idx hψ_idx0_nn
        have heq_ξ : ψ_idx ⟨0, hApos⟩ =
          ψC ⟨litAuxIdx r l, by have := litAuxIdx_lt hv; omega⟩ := by
          dsimp [ψ_idx]; exact hbind
        rwa [heq_ξ] at hih
      -- Choose flow `fCopy idx` and lift to `G'`!
      choose fCopy hfCopy using fun idx => isDynRoutable_iff.mp (hcopy_flow idx)
      -- Also handle `ψ 0 = 0` separately (zero-capacity routing, zero division!).
      by_cases hξ0 : ψC ⟨0, by omega⟩ = 0
      · have hd0_zero : dC ⟨0, by omega⟩ = 0 := by
          have hd0_nn : 0 ≤ dC ⟨0, by omega⟩ := hcs.1 _
          have hp : (0 : ℝ) < (pcpGapDen : ℝ) := pcpGapDen_pos_real
          rw [hξ0, mul_zero] at hd0_le
          nlinarith
        -- Every copy has `ξ_l = 0`, so lifted copy flows sum directly to route `d` with load `0`!
        have hlift : ∀ idx : Fin (3 * m),
            ∃ f : RoutingFlow G'.toEncodedNetwork.toNatNetwork (fun h =>
                if hlt : 1 + idx.1 * G.commodities.length ≤ h.1 ∧
                    h.1 < 1 + (idx.1 + 1) * G.commodities.length then
                  dC ⟨h.1, hH' ▸ h.2⟩ else 0),
              ∀ e, f.edgeLoad e = 0 := by
          intro idx
          obtain ⟨fL, hfL⟩ := exists_liftCopyFlow F hm γ idx (fCopy idx)
          refine ⟨flowCongr fL (fun h => by
            dsimp; split_ifs with hlt
            · dsimp [dC, Function.comp_apply]; congr 1; ext; dsimp only [G, Fin.val_cast]; omega
            · rfl), fun e => ?_⟩
          rw [edgeLoad_flowCongr, hfL e]
          split_ifs
          · have hξl0 : ψC ⟨litAuxIdx r (clauseLit (F.clauses.getD (idx.1 / 3) ((0, true), (0,
              true), (0, true))) (idx.1 % 3)),
              Nat.lt_of_lt_of_le (litAuxIdx_lt (hvalid _ (list_getD_mem
                ((0, true), (0, true), (0, true)) (by omega : idx.1 / 3 < m)) (idx.1 % 3)
                (Nat.mod_lt idx.1 (by omega)))) (Nat.le_add_right _ _)⟩ = 0 := by
              let l := clauseLit (F.clauses.getD (idx.1 / 3) ((0, true), (0, true), (0,
                true))) (idx.1 % 3)
              have hv : l.1 < r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true))
                (by omega : idx.1 / 3 < m)) (idx.1 % 3) (Nat.mod_lt idx.1 (by omega))
              have hs := hlit_sum l.1 hv
              have h1 := hlit_nn l.1 (by omega)
              have h2 : 0 ≤ ψC ⟨1 + r + l.1, by omega⟩ := by
                rw [show (⟨1 + r + l.1, by omega⟩ : Fin (1 + 2 * r + 3 * m * G.numAux)) =
                    ⟨1 + (r + l.1), by omega⟩ from Fin.ext (by dsimp; omega)]
                exact hlit_nn (r + l.1) (by omega)
              simp only [litAuxIdx_eq]; split_ifs <;> linarith
            exact le_antisymm ((hfCopy idx _).trans (le_of_eq hξl0)) ((fCopy idx).edgeLoad_nonneg _)
          · rfl
        choose fL hfL using hlift
        rw [isDynRoutable_iff]
        refine ⟨flowCongr (flowFinsetSum Finset.univ fL) (fun h => ?_), fun e => ?_⟩
        · rw [Finset.sum_apply]
          by_cases hh0 : h.1 = 0
          · have : d h = 0 := by
              have : d h = dC ⟨0, by omega⟩ := by dsimp [dC]; congr 1; ext; exact hh0
              rw [this, hd0_zero]
            rw [this]
            exact Finset.sum_eq_zero fun idx _ => by simp [hh0]
          · let idx₀ : Fin (3 * m) := ⟨(h.1 - 1) / G.commodities.length, by
              have := lt_of_lt_of_eq h.2 hH'
              exact (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)⟩
            rw [Finset.sum_eq_single idx₀]
            · have hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
                  h.1 < 1 + (idx₀.1 + 1) * G.commodities.length := by
                have hdm := Nat.div_add_mod (h.1 - 1) G.commodities.length
                rw [mul_comm] at hdm
                have hml := Nat.mod_lt (h.1 - 1) hHpos
                have hm1 : (idx₀.1 + 1) * G.commodities.length =
                    idx₀.1 * G.commodities.length + G.commodities.length := by ring
                dsimp [idx₀] at hm1 ⊢; constructor <;> omega
              simp only [hlt, and_self, ↓reduceDIte, dC, Function.comp_apply]; rfl
            · intro idx _ hne
              have hnot : ¬(1 + idx.1 * G.commodities.length ≤ h.1 ∧
                  h.1 < 1 + (idx.1 + 1) * G.commodities.length) := by
                rintro ⟨h1, h2⟩
                apply hne; ext; dsimp [idx₀]
                have := Nat.div_eq_of_lt_le (show idx.1 * G.commodities.length ≤ h.1 - 1 by omega)
                  (show h.1 - 1 < (idx.1 + 1) * G.commodities.length by omega)
                omega
              simp [hnot]
            · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [edgeLoad_flowCongr]
          refine (edgeLoad_flowFinsetSum_le _ _ _).trans ?_
          have hξ0' : ψ ⟨0, iterateGadget_numAux_pos F (γ + 1)⟩ = 0 := hξ0
          simp only [hfL, hξ0', Finset.sum_const_zero, le_refl]
      · -- Main case `ψ_0 > 0`: delegate to `cone_routable_step_pos`!
        have hξ_pos : 0 < ψC ⟨0, by omega⟩ := lt_of_le_of_ne hψ0 (Ne.symm hξ0)
        have hpos := cone_routable_step_pos F hm hvalid hunsat γ dC ψC (fun _ => hcs.1 _)
          hd0_le hlit_nn hlit_sum hξ_pos fCopy hfCopy
        have hd_eq : dC ∘ Fin.cast hH' = d := funext fun k => by
          dsimp [dC, Function.comp_apply]
        have hψ0_eq : ψC ⟨0, by omega⟩ = ψ ⟨0, iterateGadget_numAux_pos F (γ + 1)⟩ := by
          dsimp [ψC, Function.comp_apply]; rfl
        simpa only [hd_eq, hψ0_eq] using hpos


end Papers.arxiv_2009_12291
