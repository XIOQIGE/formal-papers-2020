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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Recursive Gadget Cut Lower Bound

Proves the inductive completeness cut lower bound `exists_cut_and_demand_of_sat` for the recursive
gadget `G_γ`: a recursive cut of size `m ^ γ` with crossing demand `≥ m ^ γ * (1 + γ * (1 - ρ))`
(`val = 1 → cong ≥ 1 + γ * (1 - ρ)`).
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

/-- Endpoints of a lifted sub-copy commodity `(i, j, h0)` in `G_{γ+1}` equal `mapGadgetVert` of
the endpoints of `h0` in `G_γ`. -/
private theorem step_comm_endpoints (F : Compact3CNF) (γ : ℕ)
    (i : Fin F.clauses.length) (j : Fin 3) (h0 : Fin (iterateGadget F γ).commodities.length)
    (h_lt : 1 + (3 * i.1 + j.1) * (iterateGadget F γ).commodities.length + h0.1 <
      (iterateGadget F (γ + 1)).commodities.length) :
    let m := F.clauses.length
    let G := iterateGadget F γ
    let G' := iterateGadget F (γ + 1)
    let h : Fin G'.commodities.length := ⟨1 + (3 * i.1 + j.1) * G.commodities.length + h0.1, h_lt⟩
    G'.toEncodedNetwork.toNatNetwork.commSrc h =
      mapGadgetVert m G.numVertices i.1 j.1 (G.toEncodedNetwork.toNatNetwork.commSrc h0) ∧
    G'.toEncodedNetwork.toNatNetwork.commDst h =
      mapGadgetVert m G.numVertices i.1 j.1 (G.toEncodedNetwork.toNatNetwork.commDst h0) := by
  intro m G G' h
  have hstep : G' = stepGadget F G := iterateGadget_succ F γ
  have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
  have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
    rw [hstep, stepGadget_commodities_length]
  let idx := 3 * i.1 + j.1
  have hk_lt : h.1 - 1 <
      (((List.range m).flatMap fun t => [(t, 0), (t, 1), (t, 2)]).flatMap fun ij =>
        G.commodities.map fun c =>
          (mapGadgetVert m G.numVertices ij.1 ij.2 c.1,
           mapGadgetVert m G.numVertices ij.1 ij.2 c.2)).length := by
    have hlen_tail : ((stepGadget F G).commodities.tail).length =
        3 * m * G.commodities.length := by
      have := stepGadget_commodities_length F G
      rw [show F.clauses.length = m from rfl] at this
      rw [List.length_tail, this]; omega
    rw [stepGadget_commodities, show F.clauses.length = m from rfl, List.tail_cons] at hlen_tail
    rw [hlen_tail]
    have := lt_of_lt_of_eq h.2 hH'; dsimp only [h] at this ⊢; omega
  obtain ⟨hi', hj', heq⟩ := getElem_flatMap_const_len
    ((List.range m).flatMap fun t => [(t, 0), (t, 1), (t, 2)])
    (fun ij => G.commodities.map fun c =>
      (mapGadgetVert m G.numVertices ij.1 ij.2 c.1,
       mapGadgetVert m G.numVertices ij.1 ij.2 c.2))
    G.commodities.length hHpos (fun _ _ => List.length_map _) hk_lt
  obtain ⟨hc, hceq⟩ := getElem_copyIndices m idx (by omega)
  have hd : (h.1 - 1) / G.commodities.length = idx := by
    dsimp [h, idx]; rw [add_assoc 1, Nat.add_sub_cancel_left, mul_comm _ G.commodities.length,
      Nat.mul_add_div hHpos, Nat.div_eq_of_lt h0.2, add_zero]
  have hm' : (h.1 - 1) % G.commodities.length = h0.1 := by
    dsimp [h, idx]; rw [add_assoc 1, Nat.add_sub_cancel_left, mul_comm _ G.commodities.length,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h0.2]
  simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
    hstep, stepGadget_commodities, show F.clauses.length = m from rfl]
  have hcons : ∀ (l : List (ℕ × ℕ)) (k : ℕ) (hk : k < ((0, 1) :: l).length)
      (h1 : 0 < k), ((0, 1) :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
    intro l k hk h1; cases k with | zero => omega | succ n => rfl
  rw [hcons _ h.1 _ (by dsimp [h]; omega), heq]
  simp only [hd, hm', hceq, List.getElem_map, show idx / 3 = i.1 by dsimp [idx]; omega,
    show idx % 3 = j.1 by dsimp [idx]; omega]
  exact ⟨trivial, trivial⟩

/-! ### 3. Recursive cut lower bound (`val = 1 → cong ≥ 1 + γ (1 - ρ)`) -/

/-- **Recursive cut lower bound**: if `σ` satisfies `F`, then `G_γ` admits a cut `C` with `m ^ γ`
crossing edges and a cone point `(d, ψ)` with `ψ 0 = 1` whose crossing demand is at least
`m ^ γ * (1 + γ * (1 - ρ))`. -/
theorem exists_cut_and_demand_of_sat (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars)
    {σ : ℕ → Bool} (hσ : ∀ cl ∈ F.clauses, evalClause3 σ cl = true) (γ : ℕ) :
    let G := iterateGadget F γ
    ∃ (C : Finset ℕ) (d : Fin G.commodities.length → ℝ) (ψ : Fin G.numAux → ℝ),
      0 ∈ C ∧ 1 ∉ C ∧
      ConeSat G d ψ ∧
      ψ ⟨0, iterateGadget_numAux_pos F γ⟩ = 1 ∧
      (Finset.univ.filter fun e : Fin G.edges.length =>
        (G.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C) ≠
        (G.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C)).card = F.clauses.length ^ γ ∧
      ((F.clauses.length ^ γ : ℕ) : ℝ) * (1 + (γ : ℝ) * (pcpGapRat : ℝ)) ≤
        ∑ h ∈ Finset.univ.filter (fun h : Fin G.commodities.length =>
          (G.toEncodedNetwork.toNatNetwork.commSrc h ∈ C) ≠
          (G.toEncodedNetwork.toNatNetwork.commDst h ∈ C)), d h := by
  set m := F.clauses.length
  set r := F.numVars
  induction γ with
  | zero =>
      have hH0 : (iterateGadget F 0).commodities.length = 1 := by simp
      have hA0 : (iterateGadget F 0).numAux = 1 := by simp
      have hE0 : (iterateGadget F 0).edges.length = 1 := by simp
      refine ⟨{0}, fun _ => 1, fun _ => 1, Finset.mem_singleton_self 0,
        by simp, ⟨fun _ => zero_le_one, fun c hc => ?_⟩, rfl, ?_, ?_⟩
      · simp only [iterateGadget_zero, baseGadget_constraints, List.mem_singleton] at hc
        subst hc
        have hs1 : (∑ k : Fin (iterateGadget F 0).commodities.length,
            (([1, -1] : List ℤ).getD k.1 0 : ℝ) * (1 : ℝ)) = 1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k _ hne; exfalso; exact hne (Fin.ext (by have := k.2; omega))
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hs2 : (∑ a : Fin (iterateGadget F 0).numAux,
            (([1, -1] : List ℤ).getD ((iterateGadget F 0).commodities.length + a.1) 0 : ℝ) *
              (1 : ℝ)) = -1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro a _ hne; exfalso; exact hne (Fin.ext (by have := a.2; omega))
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hs1, hs2]; norm_num
      · have hfilt : (Finset.univ.filter fun e : Fin (iterateGadget F 0).edges.length =>
            ((iterateGadget F 0).toEncodedNetwork.toNatNetwork.edgeSrc e ∈ ({0} : Finset ℕ)) ≠
            ((iterateGadget F 0).toEncodedNetwork.toNatNetwork.edgeDst e ∈ ({0} : Finset ℕ))) =
            Finset.univ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have he : e = ⟨0, by omega⟩ := Fin.ext (by have := e.2; omega)
          subst he
          simp [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
        rw [hfilt, Finset.card_univ, Fintype.card_fin, hE0, pow_zero]
      · have hfilt : (Finset.univ.filter fun h : Fin (iterateGadget F 0).commodities.length =>
            ((iterateGadget F 0).toEncodedNetwork.toNatNetwork.commSrc h ∈ ({0} : Finset ℕ)) ≠
            ((iterateGadget F 0).toEncodedNetwork.toNatNetwork.commDst h ∈ ({0} : Finset ℕ))) =
            Finset.univ := by
          ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hh : h = ⟨0, by omega⟩ := Fin.ext (by have := h.2; omega)
          subst hh
          simp [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
        rw [hfilt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hH0]
        simp
  | succ γ ih =>
      set G := iterateGadget F γ
      set G' := iterateGadget F (γ + 1)
      obtain ⟨C, dPrev, ψPrev, h0C, h1C, hcsPrev, hψPrev0, hcardC, hdemC⟩ := ih
      have hGinv := iterateGadget_invariants F γ
      have hG'inv := iterateGadget_invariants F (γ + 1)
      have hstep : G' = stepGadget F G := iterateGadget_succ F γ
      have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
      have hH'pos : 0 < G'.commodities.length := iterateGadget_commodities_length_pos F (γ + 1)
      have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
      have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
      have hV'pos : 0 < G'.numVertices := lt_of_lt_of_le (by omega) hG'inv.1
      have hE' : G'.edges.length = 3 * m * G.edges.length := by
        rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
      have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
        rw [hstep, stepGadget_commodities_length]
      have hA' : G'.numAux = 1 + 2 * r + 3 * m * G.numAux := by
        rw [hstep, stepGadget_numAux]
      -- Pick a true literal index `jSel i < 3` for each clause `i < m`.
      have hex_j : ∀ i : Fin m, ∃ j : Fin 3,
          evalLit σ (clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1) =
            true := by
        intro i
        have hcl := hσ _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2)
        rw [evalClause3_eq] at hcl
        cases h0 : evalLit σ (F.clauses.getD i.1 ((0, true), (0, true), (0, true))).1
        · cases h1 : evalLit σ (F.clauses.getD i.1 ((0, true), (0, true), (0, true))).2.1
          · rw [h0, h1] at hcl; simp only [Bool.false_or] at hcl
            exact ⟨2, by rw [clauseLit_eq]; exact hcl⟩
          · exact ⟨1, by rw [clauseLit_eq]; exact h1⟩
        · exact ⟨0, by rw [clauseLit_eq]; exact h0⟩
      choose jSel hjSel using hex_j
      -- Define the recursive cut `C'` on `Fin G'.numVertices` (as a `Finset ℕ`).
      -- Put `0 ∈ C'`, `1 ∉ C'`, middle vertices before `jSel i` in `C'`, and for copy `(i, j)`:
      --   if `j < jSel i`: ALL vertices of copy `(i, j)` in `C'`;
      --   if `j = jSel i`: vertices of `C` mapped into copy `(i, j)` in `C'`;
      --   if `j > jSel i`: NO vertices of copy `(i, j)` in `C'`.
      let inC' : ℕ → Bool := fun v =>
        if v = 0 then true
        else if v = 1 then false
        else if v < 2 + 2 * m then
          let i := (v - 2) / 2
          if hi : i < m then
            if v = 2 + 2 * i then decide (0 < (jSel ⟨i, hi⟩).1)
            else decide (1 < (jSel ⟨i, hi⟩).1)
          else false
        else if v < G'.numVertices then
          let off := v - (2 + 2 * m)
          let idx := off / (G.numVertices - 2)
          let u := off % (G.numVertices - 2) + 2
          let i := idx / 3; let j := idx % 3
          if hi : i < m then
            if j < (jSel ⟨i, hi⟩).1 then true
            else if j = (jSel ⟨i, hi⟩).1 then decide (u ∈ C)
            else false
          else false
        else false
      let C' : Finset ℕ := (Finset.range G'.numVertices).filter fun v => inC' v = true
      have hmap_inC' : ∀ (i : Fin m) (j : Fin 3) (u : ℕ), u < G.numVertices →
          ((mapGadgetVert m G.numVertices i.1 j.1 u ∈ C') ↔
            (if j.1 < (jSel i).1 then True else if j.1 = (jSel i).1 then u ∈ C else False)) := by
        intro i j u hu
        have hlt_V : mapGadgetVert m G.numVertices i.1 j.1 u < G'.numVertices := by
          rw [hstep, stepGadget_numVertices, show F.clauses.length = m from rfl, mapGadgetVert_eq]
          split_ifs <;> try omega
          have h1 : (3 * i.1 + j.1 + 1) * (G.numVertices - 2) ≤ 3 * m * (G.numVertices - 2) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [add_mul (3 * i.1 + j.1) 1, one_mul] at h1; omega
        simp only [C', Finset.mem_filter, Finset.mem_range, hlt_V, true_and]
        rw [mapGadgetVert_eq]
        have hjs : (jSel i).1 = 0 ∨ (jSel i).1 = 1 ∨ (jSel i).1 = 2 := by omega
        by_cases hu0 : u = 0
        · subst hu0; simp only [↓reduceIte]
          match hjv : j.1 with
          | 0 => rcases hjs with h | h | h <;> simp [inC', h0C, h]
          | 1 =>
              let v := 2 + 2 * i.1
              have hv0 : v ≠ 0 := by omega
              have hv1 : v ≠ 1 := by omega
              have hlt : v < 2 + 2 * m := by omega
              have hdiv : (v - 2) / 2 = i.1 := by omega
              change (inC' v = true) ↔ _
              simp only [inC', hv0, hv1, hlt, hdiv, i.2, ↓reduceIte, ↓reduceDIte]
              simp only [show v = 2 + 2 * i.1 from rfl, ↓reduceIte]
              rcases hjs with h | h | h <;> simp [h0C, h]
          | 2 =>
              let v := 2 + 2 * i.1 + 1
              have hv0 : v ≠ 0 := by omega
              have hv1 : v ≠ 1 := by omega
              have hlt : v < 2 + 2 * m := by omega
              have hdiv : (v - 2) / 2 = i.1 := by omega
              have hne : v ≠ 2 + 2 * i.1 := by omega
              change (inC' v = true) ↔ _
              simp only [inC', hv0, hv1, hlt, hdiv, hne, i.2, ↓reduceIte, ↓reduceDIte]
              rcases hjs with h | h | h <;> simp [h0C, h]
          | n + 3 => omega
        · by_cases hu1 : u = 1
          · subst hu1; simp only [hu0, ↓reduceIte]
            match hjv : j.1 with
            | 0 =>
                let v := 2 + 2 * i.1
                have hv0 : v ≠ 0 := by omega
                have hv1 : v ≠ 1 := by omega
                have hlt : v < 2 + 2 * m := by omega
                have hdiv : (v - 2) / 2 = i.1 := by omega
                change (inC' v = true) ↔ _
                simp only [inC', hv0, hv1, hlt, hdiv, i.2, ↓reduceIte, ↓reduceDIte]
                simp only [show v = 2 + 2 * i.1 from rfl, ↓reduceIte]
                rcases hjs with h | h | h <;> simp [h1C, h]
            | 1 =>
                let v := 2 + 2 * i.1 + 1
                have hv0 : v ≠ 0 := by omega
                have hv1 : v ≠ 1 := by omega
                have hlt : v < 2 + 2 * m := by omega
                have hdiv : (v - 2) / 2 = i.1 := by omega
                have hne : v ≠ 2 + 2 * i.1 := by omega
                change (inC' v = true) ↔ _
                simp only [inC', hv0, hv1, hlt, hdiv, hne, i.2, ↓reduceIte, ↓reduceDIte]
                rcases hjs with h | h | h <;> simp [h1C, h]
            | 2 => rcases hjs with h | h | h <;> simp [inC', h1C, h]
            | n + 3 => omega
          · have hgt : 0 < G.numVertices - 2 := by omega
            set v := 2 + 2 * m + (3 * i.1 + j.1) * (G.numVertices - 2) + (u - 2)
            have hv0 : v ≠ 0 := by omega
            have hv1 : v ≠ 1 := by omega
            have hvn : ¬(v < 2 + 2 * m) := by omega
            have hlt : v < G'.numVertices := by simpa [mapGadgetVert_eq, hu0, hu1] using hlt_V
            have hdiv : (v - (2 + 2 * m)) / (G.numVertices - 2) = 3 * i.1 + j.1 := by
              have : v - (2 + 2 * m) = (3 * i.1 + j.1) * (G.numVertices - 2) + (u - 2) := by omega
              rw [this, mul_comm (3 * i.1 + j.1) (G.numVertices - 2), Nat.mul_add_div hgt,
                Nat.div_eq_of_lt (by omega : u - 2 < G.numVertices - 2), add_zero]
            have hmod : (v - (2 + 2 * m)) % (G.numVertices - 2) + 2 = u := by
              have : v - (2 + 2 * m) = (3 * i.1 + j.1) * (G.numVertices - 2) + (u - 2) := by omega
              rw [this, mul_comm (3 * i.1 + j.1) (G.numVertices - 2), Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega : u - 2 < G.numVertices - 2)]; omega
            simp only [hu0, hu1, ↓reduceIte, inC', hv0, hv1, hvn, hlt, hdiv, hmod,
              show (3 * i.1 + j.1) / 3 = i.1 by omega, show (3 * i.1 + j.1) % 3 = j.1 by omega, i.2]
            split_ifs <;> simp
      -- Build the feasible cone point `(d', ψ')` with `ψ' 0 = 1`.
      obtain ⟨ψZero, hcsZero, hψZero0⟩ := exists_coneSat_zero F hm hvalid γ 0 le_rfl
      let dC : Fin (1 + 3 * m * G.commodities.length) → ℝ := fun h =>
        if h.1 = 0 then ((m ^ (γ + 1) : ℕ) : ℝ) * (pcpGapRat : ℝ)
        else
          let idx := (h.1 - 1) / G.commodities.length
          let h0 : Fin G.commodities.length :=
            ⟨(h.1 - 1) % G.commodities.length, Nat.mod_lt _ hHpos⟩
          let i := idx / 3; let j := idx % 3
          if hi : i < m then
            if evalLit σ (clauseLit (F.clauses.getD i ((0, true), (0, true), (0,
              true))) j) then dPrev h0 else 0
          else 0
      let ψC : Fin (1 + 2 * r + 3 * m * G.numAux) → ℝ := fun a =>
        if a.1 = 0 then 1
        else if a.1 < 1 + r then if σ (a.1 - 1) then 1 else 0
        else if a.1 < 1 + 2 * r then if σ (a.1 - (1 + r)) then 0 else 1
        else
          let off := a.1 - (1 + 2 * r)
          let idx := off / G.numAux
          let a0 : Fin G.numAux := ⟨off % G.numAux, Nat.mod_lt _ hApos⟩
          let i := idx / 3; let j := idx % 3
          if hi : i < m then
            if evalLit σ (clauseLit (F.clauses.getD i ((0, true), (0, true), (0,
              true))) j) then ψPrev a0
            else ψZero a0
          else 0
      have hcs' : ConeSat G' (dC ∘ Fin.cast hH') (ψC ∘ Fin.cast hA') := by
        refine ⟨fun h => ?_, fun c hc => ?_⟩
        · dsimp [dC, Function.comp_apply]; split_ifs
          · have : (0 : ℝ) < (pcpGapRat : ℝ) := by exact_mod_cast pcpGapRat_pos
            positivity
          · exact hcsPrev.1 _
          · exact le_rfl
          · exact le_rfl
        · have hsum_eq :
              (∑ h : Fin G'.commodities.length, (c.coeffs.getD h.1 0 : ℝ) * (dC ∘ Fin.cast hH') h) +
              (∑ a : Fin G'.numAux, (c.coeffs.getD (G'.commodities.length +
                a.1) 0 : ℝ) * (ψC ∘ Fin.cast hA') a) =
              (∑ h : Fin (1 + 3 * m * G.commodities.length), (c.coeffs.getD h.1 0 : ℝ) * dC h) +
              (∑ a : Fin (1 + 2 * r + 3 * m * G.numAux),
                (c.coeffs.getD ((1 + 3 * m * G.commodities.length) + a.1) 0 : ℝ) * ψC a) := by
            congr 1
            · exact Fintype.sum_equiv (finCongr hH') _ _ fun _ => rfl
            · rw [hH']; exact Fintype.sum_equiv (finCongr hA') _ _ fun _ => rfl
          rw [hsum_eq]
          rw [hstep, stepGadget_constraints, show F.clauses.length = m from rfl,
            show F.numVars = r from rfl] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.mem_map,
            List.mem_flatMap, List.mem_range] at hc
          rcases hc with rfl | (((⟨k, hk, rfl⟩ | ⟨k, hk, hck⟩) | ⟨i, hi, j, hj, hcij⟩) |
              ⟨idx, hidx, c0, hc0, rfl⟩)
          · rw [sum_sparseRow dC ψC _ (by
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl <;> omega)]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              show (0 : ℕ) < 1 + 3 * m * G.commodities.length by omega,
              show ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) by omega,
              show 1 + 3 * m * G.commodities.length <
                (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
              ↓reduceDIte, Nat.sub_self, Int.cast_neg, Int.cast_natCast, Int.cast_zero, dC, ψC,
              ↓reduceIte]
            rw [hGinv.2.2.1, show (m * m ^ γ : ℕ) = m ^ (γ + 1) by rw [pow_succ, mul_comm]]
            have hgp : (pcpGapDen : ℝ) * (pcpGapRat : ℝ) = 1 := pcpGapDen_mul_pcpGapRat_cast
            have : (pcpGapDen : ℝ) * (((m ^ (γ + 1) : ℕ) : ℝ) * (pcpGapRat : ℝ)) =
                ((m ^ (γ + 1) : ℕ) : ℝ) := by
              rw [← mul_assoc, mul_comm (pcpGapDen : ℝ), mul_assoc, hgp, mul_one]
            linarith
          · rw [sum_sparseRow dC ψC _ (by
              intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl; omega)]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              show ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 + 3 * m * G.commodities.length) by
                omega,
              show 1 + 3 * m * G.commodities.length + 1 + k <
                (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
              ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero,
              show 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
                1 + k by omega,
              ψC, show 1 + k ≠ 0 by omega, show 1 + k < 1 + 2 * r by omega, ↓reduceIte]
            split_ifs <;> norm_num
          · rcases hck with rfl | rfl <;>
            · rw [sum_sparseRow dC ψC _ (by
                intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> omega)]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                show ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 +
                  3 * m * G.commodities.length) by omega,
                show ¬(1 + 3 * m * G.commodities.length + 1 + r + k < 1 +
                  3 * m * G.commodities.length) by omega,
                show ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) by
                  omega,
                show 1 + 3 * m * G.commodities.length + 1 + k <
                  (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
                show 1 + 3 * m * G.commodities.length + 1 + r + k <
                  (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
                show 1 + 3 * m * G.commodities.length <
                  (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
                ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_zero,
                Nat.sub_self,
                show 1 + 3 * m * G.commodities.length + 1 + k - (1 +
                  3 * m * G.commodities.length) = 1 + k by omega,
                show 1 + 3 * m * G.commodities.length + 1 + r + k - (1 +
                  3 * m * G.commodities.length) = 1 + r + k by omega,
                ψC, show 1 + k ≠ 0 by omega, show 1 + k < 1 + r by omega,
                show 1 + r + k ≠ 0 by omega, show ¬(1 + r + k < 1 + r) by omega,
                show 1 + r + k < 1 + 2 * r by omega, ↓reduceIte, Nat.add_sub_cancel_left]
              cases σ k <;> norm_num
          · set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
            have hv : l.1 < r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
            have hlt_ij : 1 + 2 * r + (3 * i + j) * G.numAux < 1 + 2 * r + 3 * m * G.numAux := by
              have h1 := Nat.mul_le_mul_right G.numAux (show 3 * i + j + 1 ≤ 3 * m by omega)
              rw [add_mul, one_mul] at h1; omega
            have hψ_at : ψC ⟨1 + 2 * r + (3 * i + j) * G.numAux, hlt_ij⟩ =
                if evalLit σ l then 1 else 0 := by
              simp only [ψC, show 1 + 2 * r + (3 * i + j) * G.numAux ≠ 0 by omega,
                show ¬(1 + 2 * r + (3 * i + j) * G.numAux < 1 + r) by omega,
                show ¬(1 + 2 * r + (3 * i + j) * G.numAux < 1 + 2 * r) by omega,
                ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hApos, Nat.mul_mod_left,
                show (3 * i + j) / 3 = i by omega, show (3 * i + j) % 3 = j by omega, hi,
                ↓reduceDIte]
              split_ifs <;> simp [hψPrev0, hψZero0]
            have hψ_lit : ψC ⟨litAuxIdx r l, by have := litAuxIdx_lt hv; omega⟩ =
                if evalLit σ l then 1 else 0 := by
              by_cases hl2 : l.2
              · simp only [litAuxIdx_eq, hl2, ↓reduceIte, ψC, show 1 + l.1 ≠ 0 by omega,
                  show 1 + l.1 < 1 + r by omega, Nat.add_sub_cancel_left, evalLit_eq]
                cases σ l.1 <;> simp
              · simp only [litAuxIdx_eq, hl2, Bool.false_eq_true, ↓reduceIte, ψC,
                  show 1 + r + l.1 ≠ 0 by omega, show ¬(1 + r + l.1 < 1 + r) by omega,
                  show 1 + r + l.1 < 1 + 2 * r by omega, Nat.add_sub_cancel_left, evalLit_eq]
                cases σ l.1 <;> simp
            rcases hcij with rfl | rfl <;>
            · rw [sum_sparseRow dC ψC _ (by
                intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl
                · omega
                · have := litAuxIdx_lt hv; omega)]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                show ¬(1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux <
                  1 + 3 * m * G.commodities.length) by omega,
                show ¬(1 + 3 * m * G.commodities.length + litAuxIdx r l <
                  1 + 3 * m * G.commodities.length) by omega,
                show 1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux <
                  (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
                show 1 + 3 * m * G.commodities.length + litAuxIdx r l <
                  (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by
                  have := litAuxIdx_lt hv; omega,
                ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_zero,
                show 1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux -
                  (1 + 3 * m * G.commodities.length) = 1 + 2 * r + (3 * i + j) * G.numAux by omega,
                show 1 + 3 * m * G.commodities.length + litAuxIdx r l -
                  (1 + 3 * m * G.commodities.length) = litAuxIdx r l by omega,
                hψ_at, hψ_lit]
              split_ifs <;> norm_num
          · rw [eval_liftConstraint hidx (hGinv.2.2.2.2.2.2 c0 hc0).1 dC ψC, liftConstraint_eq]
            dsimp only
            have hi : idx / 3 < m := by omega
            have hH_lt : ∀ k : Fin G.commodities.length,
                1 + idx * G.commodities.length + k.1 < 1 + 3 * m * G.commodities.length := by
              intro k
              have h1 := Nat.mul_le_mul_right G.commodities.length (show idx + 1 ≤ 3 * m by omega)
              rw [add_mul, one_mul] at h1; omega
            have hA_lt : ∀ a : Fin G.numAux,
                1 + 2 * r + idx * G.numAux + a.1 < 1 + 2 * r + 3 * m * G.numAux := by
              intro a
              have h1 := Nat.mul_le_mul_right G.numAux (show idx + 1 ≤ 3 * m by omega)
              rw [add_mul, one_mul] at h1; omega
            have hd_sl : ∀ k : Fin G.commodities.length,
                dC ⟨1 + idx * G.commodities.length + k.1, hH_lt k⟩ =
                (if evalLit σ (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
                  true))) (idx % 3)) then dPrev else 0) k := by
              intro k
              simp only [dC, show 1 + idx * G.commodities.length + k.1 ≠ 0 by omega, ↓reduceIte]
              simp only [add_assoc 1, Nat.add_sub_cancel_left,
                mul_comm idx G.commodities.length, Nat.mul_add_div hHpos, Nat.div_eq_of_lt k.2,
                add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2, hi, ↓reduceDIte, Fin.eta]
              split_ifs <;> rfl
            have hψ_sl : ∀ a : Fin G.numAux,
                ψC ⟨1 + 2 * r + idx * G.numAux + a.1, hA_lt a⟩ =
                (if evalLit σ (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
                  true))) (idx % 3)) then ψPrev else ψZero) a := by
              intro a
              simp only [ψC, show 1 + 2 * r + idx * G.numAux + a.1 ≠ 0 by omega,
                show ¬(1 + 2 * r + idx * G.numAux + a.1 < 1 + r) by omega,
                show ¬(1 + 2 * r + idx * G.numAux + a.1 < 1 + 2 * r) by omega, ↓reduceIte]
              simp only [add_assoc (1 + 2 * r), Nat.add_sub_cancel_left, mul_comm idx G.numAux,
                Nat.mul_add_div hApos, Nat.div_eq_of_lt a.2, add_zero, Nat.mul_add_mod,
                Nat.mod_eq_of_lt a.2, hi, ↓reduceDIte, Fin.eta]
              split_ifs <;> rfl
            have hsum_d :
                (∑ k : Fin G.commodities.length, (c0.coeffs.getD k.1 0 : ℝ) *
                  dC ⟨1 + idx * G.commodities.length + k.1, hH_lt k⟩) =
                ∑ k : Fin G.commodities.length, (c0.coeffs.getD k.1 0 : ℝ) *
                  (if evalLit σ (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
                    true))) (idx % 3)) then dPrev else 0) k :=
              Finset.sum_congr rfl fun k _ => by rw [hd_sl k]
            have hsum_ψ :
                (∑ a : Fin G.numAux, (c0.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) *
                  ψC ⟨1 + 2 * r + idx * G.numAux + a.1, hA_lt a⟩) =
                ∑ a : Fin G.numAux, (c0.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) *
                  (if evalLit σ (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
                    true))) (idx % 3)) then ψPrev else ψZero) a :=
              Finset.sum_congr rfl fun a _ => by rw [hψ_sl a]
            dsimp only [G] at hsum_d hsum_ψ ⊢
            rw [hsum_d, hsum_ψ]
            split_ifs
            · simpa [(hGinv.2.2.2.2.2.2 c0 hc0).2] using hcsPrev.2 c0 hc0
            · simpa [(hGinv.2.2.2.2.2.2 c0 hc0).2] using hcsZero.2 c0 hc0
      -- Verify cut size `|δ(C')| = m ^ (γ + 1)` and crossing demand `≥ m^(γ+1) * (1 +
      -- (γ+1)*(1-ρ))`.
      have hcardC' :
          (Finset.univ.filter fun e : Fin G'.edges.length =>
            (G'.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C') ≠
            (G'.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C')).card = m ^ (γ + 1) := by
        have hsum_card :
            ((Finset.univ.filter fun e : Fin G'.edges.length =>
              (G'.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C') ≠
              (G'.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C')).card : ℝ) =
            ∑ e : Fin G'.edges.length,
              if (G'.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C') ≠
                 (G'.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C') then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        suffices hR : ((Finset.univ.filter fun e : Fin G'.edges.length =>
            (G'.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C') ≠
            (G'.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C')).card : ℝ) =
              ((m ^ (γ + 1) : ℕ) : ℝ) by
          exact_mod_cast hR
        rw [hsum_card, sum_step_edges hm]
        have hE_lt : ∀ (idx : Fin (3 * m)) (e0 : Fin G.edges.length),
            idx.1 * G.edges.length + e0.1 < G'.edges.length := fun idx e0 => by
          have h1 := Nat.mul_le_mul_right G.edges.length (show idx.1 + 1 ≤ 3 * m by omega)
          rw [add_mul, one_mul] at h1; omega
        have hcopy_card : ∀ idx : Fin (3 * m),
            (∑ e0 : Fin G.edges.length,
              if (G'.toEncodedNetwork.toNatNetwork.edgeSrc
                  ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ ∈ C') ≠
                 (G'.toEncodedNetwork.toNatNetwork.edgeDst
                  ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ ∈ C') then
                (1 : ℝ) else 0) =
            if idx.1 % 3 = (jSel ⟨idx.1 / 3, by omega⟩).1 then ((m ^ γ : ℕ) : ℝ) else 0 := by
          intro idx
          have hi : idx.1 / 3 < m := by omega
          have hj : idx.1 % 3 < 3 := Nat.mod_lt _ (by omega)
          have hterm : ∀ e0 : Fin G.edges.length,
              (if (G'.toEncodedNetwork.toNatNetwork.edgeSrc
                    ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ ∈ C') ≠
                  (G'.toEncodedNetwork.toNatNetwork.edgeDst
                    ⟨idx.1 * G.edges.length + e0.1, hE_lt idx e0⟩ ∈ C') then
                (1 : ℝ) else 0) =
              if idx.1 % 3 = (jSel ⟨idx.1 / 3, hi⟩).1 then
                (if (G.toEncodedNetwork.toNatNetwork.edgeSrc e0 ∈ C) ≠
                    (G.toEncodedNetwork.toNatNetwork.edgeDst e0 ∈ C) then (1 : ℝ) else 0)
              else 0 := by
            intro e0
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
            simp only [hs', hd', hmap_inC' ⟨idx.1 / 3, hi⟩ ⟨idx.1 % 3, hj⟩ _ he1',
              hmap_inC' ⟨idx.1 / 3, hi⟩ ⟨idx.1 % 3, hj⟩ _ he2']
            rcases lt_trichotomy (idx.1 % 3) (jSel ⟨idx.1 / 3, hi⟩).1 with hlt | heq | hgt
            · simp only [hlt, ↓reduceIte, ne_of_lt hlt]; simp
            · simp only [heq, lt_self_iff_false, ↓reduceIte]
            · simp only [not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte]; simp
          simp_rw [hterm]
          split_ifs
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hcardC
          · exact Finset.sum_const_zero
        refine (Finset.sum_congr rfl fun idx _ => hcopy_card idx).trans ?_
        refine ((Finset.sum_nbij'
          (fun p : Fin m × Fin 3 => (⟨3 * p.1.1 + p.2.1, by omega⟩ : Fin (3 * m)))
          (fun idx : Fin (3 * m) => (⟨idx.1 / 3, by omega⟩, ⟨idx.1 % 3, Nat.mod_lt _ (by omega)⟩))
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun p _ => by ext <;> dsimp <;> omega) (fun idx _ => by ext; dsimp; omega)
          (fun _ _ => rfl)).symm.trans ?_)
        rw [Fintype.sum_prod_type]
        have hrow : ∀ i : Fin m,
            (∑ j : Fin 3, if (3 * i.1 + j.1) % 3 = (jSel ⟨(3 * i.1 + j.1) / 3, by omega⟩).1 then
              ((m ^ γ : ℕ) : ℝ) else 0) = ((m ^ γ : ℕ) : ℝ) := by
          intro i
          rw [Finset.sum_eq_single (jSel i)]
          · simp [show (3 * i.1 + (jSel i).1) / 3 = i.1 by omega,
              show (3 * i.1 + (jSel i).1) % 3 = (jSel i).1 by omega]
          · intro j _ hne
            have : (3 * i.1 + j.1) % 3 ≠ (jSel ⟨(3 * i.1 + j.1) / 3, by omega⟩).1 := by
              simp only [show (3 * i.1 + j.1) / 3 = i.1 by omega,
                show (3 * i.1 + j.1) % 3 = j.1 by omega]
              exact fun h => hne (Fin.ext h)
            exact ite_eq_right_iff.mpr fun h => (this h).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [pow_succ, mul_comm, Nat.cast_mul]
      have hdemC' :
          ((m ^ (γ + 1) : ℕ) : ℝ) * (1 + ((γ + 1 : ℕ) : ℝ) * (pcpGapRat : ℝ)) ≤
          ∑ h ∈ Finset.univ.filter (fun h : Fin G'.commodities.length =>
            (G'.toEncodedNetwork.toNatNetwork.commSrc h ∈ C') ≠
            (G'.toEncodedNetwork.toNatNetwork.commDst h ∈ C')), (dC ∘ Fin.cast hH') h := by
        rw [Finset.sum_filter]
        -- Lower-bound by commodity 0 plus the `m` chosen copies `(i, jSel i)`.
        have hterm_nn : ∀ h : Fin G'.commodities.length,
            0 ≤ if (G'.toEncodedNetwork.toNatNetwork.commSrc h ∈ C') ≠
                   (G'.toEncodedNetwork.toNatNetwork.commDst h ∈ C') then
                (dC ∘ Fin.cast hH') h else 0 := by
          intro h; split_ifs
          · exact hcs'.1 h
          · exact le_rfl
        have hidx_lt : ∀ (i : Fin m) (h0 : Fin G.commodities.length),
            1 + (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1 < G'.commodities.length := by
          intro i h0
          have h1 : 3 * i.1 + (jSel i).1 + 1 ≤ 3 * m := by omega
          have h2 : (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1 <
              (3 * i.1 + (jSel i).1 + 1) * G.commodities.length := by
            rw [add_mul (3 * i.1 + (jSel i).1) 1, one_mul]; omega
          have h3 := Nat.mul_le_mul_right G.commodities.length h1
          omega
        let S : Finset (Fin G'.commodities.length) :=
          insert ⟨0, hH'pos⟩ (Finset.univ.biUnion fun i : Fin m =>
            Finset.univ.image fun h0 : Fin G.commodities.length =>
              ⟨1 + (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1, hidx_lt i h0⟩)
        refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg hterm_nn (s := S))
        have h0_not_mem : (⟨0, hH'pos⟩ : Fin G'.commodities.length) ∉
            Finset.univ.biUnion fun i : Fin m =>
              Finset.univ.image fun h0 : Fin G.commodities.length =>
                (⟨1 + (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1, hidx_lt i h0⟩ :
                  Fin G'.commodities.length) := by
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i h0 heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [Finset.sum_insert h0_not_mem]
        have h0_cross : (G'.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hH'pos⟩ ∈ C') ≠
            (G'.toEncodedNetwork.toNatNetwork.commDst ⟨0, hH'pos⟩ ∈ C') := by
          have hc0 : G'.commodities.getD 0 (0, 0) = (0, 1) := hG'inv.2.2.2.2.2.1
          rw [list_getD_eq_getElem _ _ hH'pos] at hc0
          simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
          rw [congrArg Prod.fst hc0, congrArg Prod.snd hc0]
          have h0in : 0 ∈ C' := by simp [C', inC', hV'pos]
          have h1out : 1 ∉ C' := by simp [C', inC']
          exact fun h => h1out (h.mp h0in)
        have h0_val : (if (G'.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hH'pos⟩ ∈ C') ≠
            (G'.toEncodedNetwork.toNatNetwork.commDst ⟨0, hH'pos⟩ ∈ C') then
              (dC ∘ Fin.cast hH') ⟨0, hH'pos⟩ else 0) =
            ((m ^ (γ + 1) : ℕ) : ℝ) * (pcpGapRat : ℝ) := by
          rw [ite_eq_left_iff.mpr fun h => (h h0_cross).elim]
          rfl
        rw [h0_val, Finset.sum_biUnion (by
          intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro h hm1 hm2
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm1 hm2
          obtain ⟨h1, rfl⟩ := hm1; obtain ⟨h2, heq⟩ := hm2
          have hv := congrArg Fin.val heq; dsimp at hv
          have hdiv : (3 * i₁.1 + (jSel i₁).1) = (3 * i₂.1 + (jSel i₂).1) := by
            have := congrArg (fun t => (t - 1) / G.commodities.length) hv
            simp only [add_assoc 1, Nat.add_sub_cancel_left] at this
            rw [mul_comm (3 * i₁.1 + (jSel i₁).1) G.commodities.length,
              mul_comm (3 * i₂.1 + (jSel i₂).1) G.commodities.length,
              Nat.mul_add_div hHpos, Nat.mul_add_div hHpos,
              Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2] at this
            omega
          exact hne (Fin.ext (by omega)))]
        have hcopy_dem : ∀ i : Fin m,
            ((m ^ γ : ℕ) : ℝ) * (1 + (γ : ℝ) * (pcpGapRat : ℝ)) ≤
            ∑ h ∈ Finset.univ.image (fun h0 : Fin G.commodities.length =>
              (⟨1 + (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1, hidx_lt i h0⟩ :
                Fin G'.commodities.length)),
              if (G'.toEncodedNetwork.toNatNetwork.commSrc h ∈ C') ≠
                 (G'.toEncodedNetwork.toNatNetwork.commDst h ∈ C') then
                (dC ∘ Fin.cast hH') h else 0 := by
          intro i
          rw [Finset.sum_image (by
            intro a _ b _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega)]
          refine hdemC.trans_eq ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h0 _ => ?_
          let idx := 3 * i.1 + (jSel i).1
          let h : Fin G'.commodities.length := ⟨1 + idx * G.commodities.length + h0.1, hidx_lt i h0⟩
          have hcomm_ep := step_comm_endpoints F γ i (jSel i) h0 (hidx_lt i h0)
          have hcs_ep : G'.toEncodedNetwork.toNatNetwork.commSrc h =
              mapGadgetVert m G.numVertices i.1 (jSel i).1
                (G.toEncodedNetwork.toNatNetwork.commSrc h0) := hcomm_ep.1
          have hcd_ep : G'.toEncodedNetwork.toNatNetwork.commDst h =
              mapGadgetVert m G.numVertices i.1 (jSel i).1
                (G.toEncodedNetwork.toNatNetwork.commDst h0) := hcomm_ep.2
          obtain ⟨hc1, hc2, _⟩ := hGinv.2.2.2.2.1 _ (List.getElem_mem h0.2)
          have hc1' : G.toEncodedNetwork.toNatNetwork.commSrc h0 < G.numVertices := by
            rw [EncodedNetwork.toNatNetwork_commSrc]; exact hc1
          have hc2' : G.toEncodedNetwork.toNatNetwork.commDst h0 < G.numVertices := by
            rw [EncodedNetwork.toNatNetwork_commDst]; exact hc2
          have hdval : (dC ∘ Fin.cast hH') h = dPrev h0 := by
            dsimp only [dC, Function.comp_apply, Fin.val_cast, h]
            simp only [show 1 + idx * G.commodities.length + h0.1 ≠ 0 by omega, ↓reduceIte]
            have hdiv_h : (1 + idx * G.commodities.length + h0.1 - 1) / G.commodities.length =
                idx := by
              rw [add_assoc 1, Nat.add_sub_cancel_left, mul_comm idx G.commodities.length,
                Nat.mul_add_div hHpos,
                Nat.div_eq_of_lt (show h0.1 < G.commodities.length from h0.2), add_zero]
            have hmod_h : (1 + idx * G.commodities.length + h0.1 - 1) % G.commodities.length =
                h0.1 := by
              rw [add_assoc 1, Nat.add_sub_cancel_left, mul_comm idx G.commodities.length,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (show h0.1 < G.commodities.length from h0.2)]
            simp only [hdiv_h, hmod_h, show idx / 3 = i.1 by dsimp [idx]; omega,
              show idx % 3 = (jSel i).1 by dsimp [idx]; omega, i.2, ↓reduceDIte, hjSel i,
              ↓reduceIte, Fin.eta]
          change (if (G.toEncodedNetwork.toNatNetwork.commSrc h0 ∈ C) ≠
                    (G.toEncodedNetwork.toNatNetwork.commDst h0 ∈ C) then dPrev h0 else 0) =
                 if (G'.toEncodedNetwork.toNatNetwork.commSrc h ∈ C') ≠
                    (G'.toEncodedNetwork.toNatNetwork.commDst h ∈ C') then
                   (dC ∘ Fin.cast hH') h else 0
          rw [hdval, hcs_ep, hcd_ep]
          simp only [hmap_inC' i (jSel i) _ hc1', hmap_inC' i (jSel i) _ hc2',
            lt_self_iff_false, ↓reduceIte]
        have hsum_i :
            ((m : ℝ) * (((m ^ γ : ℕ) : ℝ) * (1 + (γ : ℝ) * (pcpGapRat : ℝ)))) ≤
            ∑ i : Fin m, ∑ h ∈ Finset.univ.image (fun h0 : Fin G.commodities.length =>
              (⟨1 + (3 * i.1 + (jSel i).1) * G.commodities.length + h0.1, hidx_lt i h0⟩ :
                Fin G'.commodities.length)),
              if (G'.toEncodedNetwork.toNatNetwork.commSrc h ∈ C') ≠
                 (G'.toEncodedNetwork.toNatNetwork.commDst h ∈ C') then
                (dC ∘ Fin.cast hH') h else 0 := by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcopy_dem i
          simpa [Finset.sum_const, nsmul_eq_mul] using this
        have halg : ((m ^ (γ + 1) : ℕ) : ℝ) * (1 + ((γ + 1 : ℕ) : ℝ) * (pcpGapRat : ℝ)) =
            ((m ^ (γ + 1) : ℕ) : ℝ) * (pcpGapRat : ℝ) +
            (m : ℝ) * (((m ^ γ : ℕ) : ℝ) * (1 + (γ : ℝ) * (pcpGapRat : ℝ))) := by
          rw [pow_succ, mul_comm, Nat.cast_mul]; push_cast; ring
        linarith
      exact ⟨C', dC ∘ Fin.cast hH', ψC ∘ Fin.cast hA',
        by simp [C', inC', hV'pos], by simp [C', inC'], hcs', by simp [ψC], hcardC', hdemC'⟩


end Papers.arxiv_2009_12291
