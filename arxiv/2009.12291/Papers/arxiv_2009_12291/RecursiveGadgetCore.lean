module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jérémie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291v2,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12291.RecursiveGadgetPolyTime

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Lemma 2.1, Theorem 2.1, and Corollary 2.1 (`arXiv:2009.12291`)

This module proves the soundness, completeness, and well-formedness of the recursive gadget
reduction `gadgetReduction γ` defined in `RecursiveGadgetDefs.lean`, establishing the three main
results of Section 2 of Al-Najjar, Ben-Ameur, and Leguay (`arXiv:2009.12291`):

* **Lemma 2.1** (`lemma_2_1`): for every `γ : ℕ`, `gadgetReduction γ` is polynomial-time
  computable with `|V(G_γ)| = O(m^γ)`, `|E(G_γ)| = O(m^γ)`, and polytope size `O(m^(c γ))`
  (indeed `O(|V(G_γ)|^7)` for `γ ≥ 1`), mapping satisfiable exact-3-SAT formulas to instances with
  `optCongestion ≥ 1 + γ (1 - ρ)` and formulas with `val ≤ ρ` (`1 - ρ ≤ unsatVal`) to instances
  with `optCongestion ≤ 1`.
* **Theorem 2.1** (`theorem_2_1`, `theorem_2_1_polySize`): unless `P = NP`, dynamic minimum
  congestion cannot be approximated in polynomial time within any constant factor, even restricted
  to instances whose extended formulation has encoding size polynomially bounded in `|V(G)|`.
* **Corollary 2.1** (`corollary_2_1`, `corollary_2_1_polySize`): unless `P = NP`, for any constant
  `k < (1 - ρ) / log 3`, dynamic minimum congestion cannot be approximated in polynomial time
  within ratio `k * log (|V(G)| / Δ(G))`.

The routing upper bound (`val ≤ ρ → optCongestion ≤ 1`) is proved constructively via a product
Bernoulli convex combination over truth assignments (`bernWeight`), avoiding extreme-point
enumeration. The cut lower bound (`val = 1 → optCongestion ≥ 1 + γ (1 - ρ)`) constructs an
explicit recursive cut of size `m ^ γ` crossed by demand `m ^ γ (1 + γ (1 - ρ))`.

## Main results

* `Papers.«arxiv-2009.12291».gadgetReduction_wellFormed`: well-formedness of `G_γ(φ)`.
* `Papers.«arxiv-2009.12291».gadgetReduction_optCongestion_le_one`: routing upper bound.
* `Papers.«arxiv-2009.12291».gadgetReduction_optCongestion_ge`: recursive cut lower bound.
* `Papers.«arxiv-2009.12291».lemma_2_1`: Lemma 2.1.
* `Papers.«arxiv-2009.12291».theorem_2_1`, `Papers.«arxiv-2009.12291».theorem_2_1_polySize`:
  Theorem 2.1.
* `Papers.«arxiv-2009.12291».corollary_2_1`,
  `Papers.«arxiv-2009.12291».corollary_2_1_polySize`: Corollary 2.1.
* `flowCongr`, `edgeLoad_flowCongr`, `edgeLoad_add_le`, `edgeLoad_smul`, `flowFinsetSum`,
  `edgeLoad_flowFinsetSum_le`, `cut_lower_bound_ne`: `RoutingFlow` combinators and cut-bound
  wrappers shared across the recursive gadget routing and cut proofs.
-/

public section

set_option linter.style.longFile 1700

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

/-! ### 1. Homogeneous cone predicate and `sparseRow` / `liftConstraint` evaluation -/

/-- Satisfaction of the homogeneous cone inequalities of `G` by `(d, ψ)` with `d ≥ 0`. -/
@[expose] def ConeSat (G : GadgetState) (d : Fin G.commodities.length → ℝ) (ψ : Fin G.numAux → ℝ) :
    Prop :=
  (∀ h, 0 ≤ d h) ∧
  ∀ c ∈ G.constraints,
    (∑ h : Fin G.commodities.length, (c.coeffs.getD h.1 0 : ℝ) * d h) +
    (∑ a : Fin G.numAux, (c.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) * ψ a) ≤
      (c.bound : ℝ)

/-- Network underlying a `GadgetState`. -/
abbrev GadgetState.toEncodedNetwork (G : GadgetState) : EncodedNetwork :=
  ⟨G.numVertices, G.edges, G.commodities⟩

theorem GadgetState.toEncodedNetwork_numVertices (G : GadgetState) :
    G.toEncodedNetwork.numVertices = G.numVertices := rfl

theorem GadgetState.toEncodedNetwork_edges (G : GadgetState) :
    G.toEncodedNetwork.edges = G.edges := rfl

theorem GadgetState.toEncodedNetwork_commodities (G : GadgetState) :
    G.toEncodedNetwork.commodities = G.commodities := rfl

theorem getElem_flatMap_const_len {α β : Type*} (xs : List α) (g : α → List β) (L : ℕ)
    (hL : 0 < L) (hlen : ∀ x ∈ xs, (g x).length = L) {k : ℕ}
    (hk : k < (xs.flatMap g).length) :
    ∃ (hi : k / L < xs.length) (hj : k % L < (g (xs[k / L]'hi)).length),
      (xs.flatMap g)[k]'hk = (g (xs[k / L]'hi))[k % L]'hj := by
  have hlen_fm : (xs.flatMap g).length = xs.length * L := by
    rw [List.length_flatMap, List.map_congr_left hlen, List.map_const', List.sum_replicate,
      smul_eq_mul]
  have hi : k / L < xs.length := (Nat.div_lt_iff_lt_mul hL).mpr (hlen_fm ▸ hk)
  have hj : k % L < (g (xs[k / L]'hi)).length := by
    rw [hlen _ (List.getElem_mem hi)]; exact Nat.mod_lt k hL
  clear hlen_fm
  refine ⟨hi, hj, ?_⟩
  induction xs generalizing k with
  | nil => simp at hi
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      have hxlen : (g x).length = L := hlen x List.mem_cons_self
      by_cases hlt : k < L
      · rw [List.getElem_append_left (by omega : k < (g x).length)]
        have hd : k / L = 0 := Nat.div_eq_of_lt hlt
        have hm : k % L = k := Nat.mod_eq_of_lt hlt
        simp [hd, hm]
      · rw [List.getElem_append_right (by omega : (g x).length ≤ k)]
        simp only [hxlen]
        have hk' : k - L < (xs.flatMap g).length := by
          simp only [List.flatMap_cons, List.length_append, hxlen] at hk; omega
        have hd : k / L = (k - L) / L + 1 := by
          have := Nat.div_eq_sub_div hL (show L ≤ k by omega); omega
        have hm : k % L = (k - L) % L := Nat.mod_eq_sub_mod (show L ≤ k by omega)
        have hi' : (k - L) / L < xs.length := by simp only [List.length_cons] at hi; omega
        have hj' : (k - L) % L < (g (xs[(k - L) / L]'hi')).length := by
          rw [hlen _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))]; exact Nat.mod_lt _ hL
        rw [ih (fun y hy => hlen y (List.mem_cons_of_mem _ hy)) hk' hi' hj']
        simp [hd, hm]

theorem getElem_copyIndices (m idx : ℕ) (hidx : idx < 3 * m) :
    let copyIndices := (List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]
    ∃ hlen : idx < copyIndices.length,
      copyIndices[idx]'hlen = (idx / 3, idx % 3) := by
  have hlen_c : ((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).length = 3 * m := by
    simp [List.length_flatMap, List.sum_replicate]; ring
  have hlen : idx < ((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).length :=
    hlen_c ▸ hidx
  refine ⟨hlen, ?_⟩
  obtain ⟨hi, hj, heq⟩ := getElem_flatMap_const_len (List.range m)
    (fun i => [(i, 0), (i, 1), (i, 2)]) 3 (by omega) (fun _ _ => rfl) hlen
  rw [heq]
  simp only [List.getElem_range]
  have hmod : idx % 3 < 3 := Nat.mod_lt idx (by omega)
  have : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

theorem sum_sparseRow {H A : ℕ} (d : Fin H → ℝ) (ψ : Fin A → ℝ) (ents : List (ℕ × ℤ))
    (hvalid : ∀ p ∈ ents, p.1 < H + A) :
    (∑ h : Fin H, ((sparseRow (H + A) ents).getD h.1 0 : ℝ) * d h) +
    (∑ a : Fin A, ((sparseRow (H + A) ents).getD (H + a.1) 0 : ℝ) * ψ a) =
    (ents.map fun p => (p.2 : ℝ) *
      (if h : p.1 < H then d ⟨p.1, h⟩ else
        if h2 : p.1 < H + A then ψ ⟨p.1 - H, by omega⟩ else 0)).sum := by
  let x : Fin (H + A) → ℝ := fun idx =>
    if h : idx.1 < H then d ⟨idx.1, h⟩ else ψ ⟨idx.1 - H, by omega⟩
  have hlhs :
      (∑ h : Fin H, ((sparseRow (H + A) ents).getD h.1 0 : ℝ) * d h) +
      (∑ a : Fin A, ((sparseRow (H + A) ents).getD (H + a.1) 0 : ℝ) * ψ a) =
      ∑ idx : Fin (H + A), ((sparseRow (H + A) ents).getD idx.1 0 : ℝ) * x idx := by
    rw [Fin.sum_univ_add]
    congr 1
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
      intro es
      induction es with
      | nil => intro acc; simp
      | cons p ps ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]
          split_ifs <;> push_cast <;> ring
    simpa using hfold ents 0
  simp_rw [hget]
  clear hlhs hget
  induction ents with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      have hp : p.1 < H + A := hvalid p List.mem_cons_self
      have hsingle :
          (∑ idx : Fin (H + A), (if p.1 = idx.1 then (p.2 : ℝ) else 0) * x idx) =
          (p.2 : ℝ) * x ⟨p.1, hp⟩ := by
        rw [Finset.sum_eq_single ⟨p.1, hp⟩]
        · simp
        · intro idx _ hne
          have : p.1 ≠ idx.1 := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle, ih (fun q hq => hvalid q (List.mem_cons_of_mem _ hq))]
      simp only [x, hp, ↓reduceDIte]

theorem eval_liftConstraint {m r hPrev aPrev idx : ℕ} (hidx : idx < 3 * m)
    {c : LinearInequality} (hcl : c.coeffs.length = hPrev + aPrev)
    (d' : Fin (1 + 3 * m * hPrev) → ℝ) (ψ' : Fin (1 + 2 * r + 3 * m * aPrev) → ℝ) :
    (∑ h : Fin (1 + 3 * m * hPrev),
      ((liftConstraint m r hPrev aPrev idx c).coeffs.getD h.1 0 : ℝ) * d' h) +
    (∑ a : Fin (1 + 2 * r + 3 * m * aPrev),
      ((liftConstraint m r hPrev aPrev idx c).coeffs.getD
        ((1 + 3 * m * hPrev) + a.1) 0 : ℝ) * ψ' a) =
    (∑ h : Fin hPrev, (c.coeffs.getD h.1 0 : ℝ) *
      d' ⟨1 + idx * hPrev + h.1, by nlinarith [h.2]⟩) +
    (∑ a : Fin aPrev, (c.coeffs.getD (hPrev + a.1) 0 : ℝ) *
      ψ' ⟨1 + 2 * r + idx * aPrev + a.1, by nlinarith [a.2]⟩) := by
  have hd_pad : c.coeffs.take hPrev ++ List.replicate (hPrev - (c.coeffs.take hPrev).length) 0 =
      c.coeffs.take hPrev := by
    rw [List.length_take, Nat.min_eq_left (by omega), Nat.sub_self, List.replicate_zero,
      List.append_nil]
  have ha_pad : (c.coeffs.drop hPrev).take aPrev ++
      List.replicate (aPrev - ((c.coeffs.drop hPrev).take aPrev).length) 0 =
      (c.coeffs.drop hPrev).take aPrev := by
    rw [List.length_take, List.length_drop, hcl, Nat.add_sub_cancel_left, Nat.min_self,
      Nat.sub_self, List.replicate_zero, List.append_nil]
  have hcoeff_d : ∀ h : Fin (1 + 3 * m * hPrev),
      ((liftConstraint m r hPrev aPrev idx c).coeffs.getD h.1 0 : ℝ) =
      if hlt : 1 + idx * hPrev ≤ h.1 ∧ h.1 < 1 + (idx + 1) * hPrev then
        (c.coeffs.getD (h.1 - (1 + idx * hPrev)) 0 : ℝ)
      else 0 := by
    intro h
    simp only [liftConstraint_eq, hd_pad, ha_pad]
    have hlen1 : ([0] ++ List.replicate (idx * hPrev) (0 : ℤ)).length = 1 + idx * hPrev := by
      simp [add_comm]
    have hlen2 : (c.coeffs.take hPrev).length = hPrev := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    have hpre_eq : [0] ++ List.replicate (idx * hPrev) (0 : ℤ) ++ c.coeffs.take hPrev ++
        List.replicate ((3 * m - 1 - idx) * hPrev) 0 ++
        List.replicate (1 + 2 * r + idx * aPrev) 0 ++ (c.coeffs.drop hPrev).take aPrev ++
        List.replicate ((3 * m - 1 - idx) * aPrev) 0 =
        ([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++
        (c.coeffs.take hPrev) ++
        (List.replicate ((3 * m - 1 - idx) * hPrev) 0 ++
          List.replicate (1 + 2 * r + idx * aPrev) 0 ++ (c.coeffs.drop hPrev).take aPrev ++
          List.replicate ((3 * m - 1 - idx) * aPrev) 0) := by simp only [List.append_assoc]
    rw [hpre_eq]
    split_ifs with hlt
    · have h1 :
          h.1 < (([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++ c.coeffs.take hPrev).length := by
        simp [hlen2]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
        List.getElem?_append_right (by rw [hlen1]; exact hlt.1), hlen1]
      have hk : h.1 - (1 + idx * hPrev) < hPrev := by
        have hm1 : (idx + 1) * hPrev = idx * hPrev + hPrev := by ring
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    · by_cases hlo : h.1 < 1 + idx * hPrev
      · have h1 :
            h.1 < (([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++
              c.coeffs.take hPrev).length := by
          simp [hlen2]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
          List.getElem?_append_left
            (by rw [hlen1]; exact hlo)]
        rcases Nat.eq_zero_or_pos h.1 with hz | hpos
        · simp [hz]
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [show h.1 - 1 < idx * hPrev by omega]
      · have hhi : 1 + (idx + 1) * hPrev ≤ h.1 := by omega
        have hlen12 :
            (([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++ c.coeffs.take hPrev).length =
            1 + (idx + 1) * hPrev := by simp [hlen2]; ring
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen12]; exact hhi),
          hlen12]
        have hlt_rep : h.1 - (1 + (idx + 1) * hPrev) < (3 * m - 1 - idx) * hPrev := by
          have : (3 * m - 1 - idx) * hPrev + (idx + 1) * hPrev = 3 * m * hPrev := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega)]
        simp [hlt_rep]
  have hcoeff_a : ∀ a : Fin (1 + 2 * r + 3 * m * aPrev),
      ((liftConstraint m r hPrev aPrev idx c).coeffs.getD ((1 + 3 * m * hPrev) + a.1) 0 : ℝ) =
      if hlt : 1 + 2 * r + idx * aPrev ≤ a.1 ∧ a.1 < 1 + 2 * r + (idx + 1) * aPrev then
        (c.coeffs.getD (hPrev + (a.1 - (1 + 2 * r + idx * aPrev))) 0 : ℝ)
      else 0 := by
    intro a
    simp only [liftConstraint_eq, hd_pad, ha_pad]
    have hlen_d :
        (([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++ c.coeffs.take hPrev ++
          List.replicate ((3 * m - 1 - idx) * hPrev) 0).length = 1 + 3 * m * hPrev := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
        List.length_take, Nat.min_eq_left (by omega : hPrev ≤ c.coeffs.length)]
      have : idx * hPrev + hPrev + (3 * m - 1 - idx) * hPrev = 3 * m * hPrev := by
        calc idx * hPrev + hPrev + (3 * m - 1 - idx) * hPrev
            = (idx + 1 + (3 * m - 1 - idx)) * hPrev := by ring
          _ = 3 * m * hPrev := by congr 1; omega
      omega
    have hlen_pre : (List.replicate (1 + 2 * r + idx * aPrev) (0 : ℤ)).length =
        1 + 2 * r + idx * aPrev := List.length_replicate
    have hlen_ap : ((c.coeffs.drop hPrev).take aPrev).length = aPrev := by
      rw [List.length_take, List.length_drop, hcl, Nat.add_sub_cancel_left, Nat.min_self]
    have hassoc :
        [0] ++ List.replicate (idx * hPrev) (0 : ℤ) ++ c.coeffs.take hPrev ++
          List.replicate ((3 * m - 1 - idx) * hPrev) 0 ++
          List.replicate (1 + 2 * r + idx * aPrev) 0 ++ (c.coeffs.drop hPrev).take aPrev ++
          List.replicate ((3 * m - 1 - idx) * aPrev) 0 =
        (([0] ++ List.replicate (idx * hPrev) (0 : ℤ)) ++ c.coeffs.take hPrev ++
          List.replicate ((3 * m - 1 - idx) * hPrev) 0) ++
        (List.replicate (1 + 2 * r + idx * aPrev) 0 ++
          ((c.coeffs.drop hPrev).take aPrev ++
            List.replicate ((3 * m - 1 - idx) * aPrev) 0)) := by simp only [List.append_assoc]
    rw [hassoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hlen_d]; omega), hlen_d,
      Nat.add_sub_cancel_left]
    have hm1 : (idx + 1) * aPrev = idx * aPrev + aPrev := by ring
    split_ifs with hlt
    · rw [List.getElem?_append_right (by rw [hlen_pre]; exact hlt.1), hlen_pre]
      have hk : a.1 - (1 + 2 * r + idx * aPrev) < aPrev := by omega
      rw [List.getElem?_append_left (by rw [hlen_ap]; exact hk)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
    · by_cases hlo : a.1 < 1 + 2 * r + idx * aPrev
      · rw [List.getElem?_append_left (by rw [hlen_pre]; exact hlo)]
        simp [hlo]
      · have hhi : 1 + 2 * r + (idx + 1) * aPrev ≤ a.1 := by omega
        rw [List.getElem?_append_right (by rw [hlen_pre]; omega), hlen_pre,
          List.getElem?_append_right (by rw [hlen_ap]; omega), hlen_ap]
        have hlt_rep : a.1 - (1 + 2 * r + idx * aPrev) - aPrev < (3 * m - 1 - idx) * aPrev := by
          have : (3 * m - 1 - idx) * aPrev + (idx + 1) * aPrev = 3 * m * aPrev := by
            rw [← Nat.add_mul]; congr 1; omega
          have := a.2; omega
        simp [hlt_rep]
  congr 1
  · simp_rw [hcoeff_d]
    have hpull : ∀ x : Fin (1 + 3 * m * hPrev),
        (if hlt : 1 + idx * hPrev ≤ x.1 ∧ x.1 < 1 + (idx + 1) * hPrev then
          (c.coeffs.getD (x.1 - (1 + idx * hPrev)) 0 : ℝ) else 0) * d' x =
        if 1 + idx * hPrev ≤ x.1 ∧ x.1 < 1 + (idx + 1) * hPrev then
          (c.coeffs.getD (x.1 - (1 + idx * hPrev)) 0 : ℝ) * d' x else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hpull]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun h hh => ⟨h.1 - (1 + idx * hPrev), by
        have hm1 : (idx + 1) * hPrev = idx * hPrev + hPrev := by ring
        have := (Finset.mem_filter.mp hh).2; omega⟩)
      (fun k _ => ⟨1 + idx * hPrev + k.1, by nlinarith [k.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega,
        by nlinarith [k.2]⟩)
      (fun h hh => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hh; ext; dsimp; omega)
      (fun k _ => by ext; dsimp; omega)
      (fun h hh => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        congr 2; ext; dsimp; omega)
  · simp_rw [hcoeff_a]
    have hpull : ∀ x : Fin (1 + 2 * r + 3 * m * aPrev),
        (if hlt : 1 + 2 * r + idx * aPrev ≤ x.1 ∧ x.1 < 1 + 2 * r + (idx + 1) * aPrev then
          (c.coeffs.getD (hPrev + (x.1 - (1 + 2 * r + idx * aPrev))) 0 : ℝ) else 0) * ψ' x =
        if 1 + 2 * r + idx * aPrev ≤ x.1 ∧ x.1 < 1 + 2 * r + (idx + 1) * aPrev then
          (c.coeffs.getD (hPrev + (x.1 - (1 + 2 * r + idx * aPrev))) 0 : ℝ) * ψ' x else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [hpull]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun a ha => ⟨a.1 - (1 + 2 * r + idx * aPrev), by
        have hm1 : (idx + 1) * aPrev = idx * aPrev + aPrev := by ring
        have := (Finset.mem_filter.mp ha).2; omega⟩)
      (fun k _ => ⟨1 + 2 * r + idx * aPrev + k.1, by nlinarith [k.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega,
        by nlinarith [k.2]⟩)
      (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at ha; ext; dsimp; omega)
      (fun k _ => by ext; dsimp; omega)
      (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        congr 2; ext; dsimp; omega)

/-! ### 2. Product Bernoulli distribution, unit `s → t` flow, and copy-flow lifting -/

/-- Product Bernoulli weight `∏_k P(σ k)` on `Fin r → Bool`. -/
def bernWeight (r : ℕ) (p : Fin r → ℝ) (σ : Fin r → Bool) : ℝ :=
  ∏ k : Fin r, if σ k then p k else 1 - p k

theorem bernWeight_nonneg {r : ℕ} {p : Fin r → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) (σ : Fin r → Bool) : 0 ≤ bernWeight r p σ :=
  Finset.prod_nonneg fun k _ => by split_ifs <;> linarith [hp0 k, hp1 k]

theorem sum_bernWeight (r : ℕ) (p : Fin r → ℝ) :
    ∑ σ : Fin r → Bool, bernWeight r p σ = 1 := by
  have h := Fintype.prod_sum (fun (k : Fin r) (b : Bool) => if b then p k else 1 - p k)
  simpa [bernWeight, Fintype.sum_bool] using h.symm

theorem sum_bernWeight_lit {r : ℕ} (p : Fin r → ℝ) (k₀ : Fin r) (b₀ : Bool) :
    (∑ σ : Fin r → Bool, if σ k₀ == b₀ then bernWeight r p σ else 0) =
    if b₀ then p k₀ else 1 - p k₀ := by
  let g : Fin r → Bool → ℝ := fun k b =>
    if k = k₀ then (if b == b₀ then (if b then p k else 1 - p k) else 0)
    else (if b then p k else 1 - p k)
  have hprod : ∀ σ : Fin r → Bool,
      (if σ k₀ == b₀ then bernWeight r p σ else 0) = ∏ k : Fin r, g k (σ k) := by
    intro σ
    by_cases h : (σ k₀ == b₀) = true
    · simp only [h, ↓reduceIte, bernWeight]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk; simp only [g, ↓reduceIte, h]
      · simp only [g, hk, ↓reduceIte]
    · simp only [h]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp only [beq_iff_eq] at h
      simp [g, h]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single k₀]
  · simp [g]
  · intro k _ hne; simp [g, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Key step-helper: sum of an edge-indexed function over `G_{γ+1}` decomposed by copy `idx < 3*m`
and inner edge `e0 < E_γ`. -/
theorem sum_step_edges {F : Compact3CNF} {γ : ℕ}
    (hm : 2 ≤ F.clauses.length) (g : Fin (iterateGadget F (γ + 1)).edges.length → ℝ) :
    ∑ e : Fin (iterateGadget F (γ + 1)).edges.length, g e =
    ∑ idx : Fin (3 * F.clauses.length),
      ∑ e0 : Fin (iterateGadget F γ).edges.length,
        g ⟨idx.1 * (iterateGadget F γ).edges.length + e0.1, by
          have h1 := (iterateGadget_invariants F γ).2.1
          have h2 := (iterateGadget_invariants F (γ + 1)).2.1
          rw [h2, pow_succ, mul_comm, ← h1]; nlinarith [idx.2, e0.2]⟩ := by
  set E := (iterateGadget F γ).edges.length
  have hEpos : 0 < E := by dsimp only [E]; rw [(iterateGadget_invariants F γ).2.1]; positivity
  have hE1 : (iterateGadget F (γ + 1)).edges.length = 3 * F.clauses.length * E := by
    dsimp only [E]
    rw [(iterateGadget_invariants F γ).2.1, (iterateGadget_invariants F (γ + 1)).2.1,
      pow_succ, mul_comm]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun e => (⟨e.1 / E, (Nat.div_lt_iff_lt_mul hEpos).mpr (hE1 ▸ e.2)⟩,
      ⟨e.1 % E, Nat.mod_lt e.1 hEpos⟩))
    (fun p => ⟨p.1.1 * E + p.2.1, by rw [hE1]; nlinarith [p.1.2, p.2.2]⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun e _ => by ext; dsimp; have := Nat.div_add_mod e.1 E; rw [mul_comm] at this; omega)
    (fun p _ => by
      ext
      · dsimp; rw [mul_comm p.1.1 E, Nat.mul_add_div hEpos, Nat.div_eq_of_lt p.2.2, add_zero]
      · dsimp; rw [mul_comm p.1.1 E, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2])
    (fun e _ => by
      congr 1; ext; dsimp
      have := Nat.div_add_mod e.1 E; dsimp only [E] at this ⊢; rw [mul_comm] at this; omega)

/-- Endpoint identity for edge `idx * E_γ + e0` in `G_{γ+1}`. -/
theorem step_edge_endpoints {F : Compact3CNF} {γ : ℕ} (hm : 2 ≤ F.clauses.length)
    (idx : Fin (3 * F.clauses.length)) (e0 : Fin (iterateGadget F γ).edges.length) :
    let G := iterateGadget F γ
    let G' := iterateGadget F (γ + 1)
    let e : Fin G'.edges.length := ⟨idx.1 * G.edges.length + e0.1, by
      have h1 := (iterateGadget_invariants F γ).2.1
      have h2 := (iterateGadget_invariants F (γ + 1)).2.1
      rw [show G'.edges.length = (3 * F.clauses.length) ^ (γ + 1) from h2, pow_succ, mul_comm,
        ← h1]
      nlinarith [idx.2, e0.2]⟩
    G'.toEncodedNetwork.toNatNetwork.edgeSrc e =
      mapGadgetVert F.clauses.length G.numVertices (idx.1 / 3) (idx.1 % 3)
        (G.toEncodedNetwork.toNatNetwork.edgeSrc e0) ∧
    G'.toEncodedNetwork.toNatNetwork.edgeDst e =
      mapGadgetVert F.clauses.length G.numVertices (idx.1 / 3) (idx.1 % 3)
        (G.toEncodedNetwork.toNatNetwork.edgeDst e0) := by
  intro G G' e
  have hstep : G' = stepGadget F G := iterateGadget_succ F γ
  have hEpos : 0 < G.edges.length := by rw [(iterateGadget_invariants F γ).2.1]; positivity
  set k := idx.1 * G.edges.length + e0.1
  have hk_div : k / G.edges.length = idx.1 := by
    dsimp [k]; rw [mul_comm idx.1 G.edges.length, Nat.mul_add_div hEpos,
      Nat.div_eq_of_lt e0.2, add_zero]
  have hk_mod : k % G.edges.length = e0.1 := by
    dsimp [k]; rw [mul_comm idx.1 G.edges.length, Nat.mul_add_mod, Nat.mod_eq_of_lt e0.2]
  have hk_lt : k < (stepGadget F G).edges.length := by
    dsimp only [k, G, G']
    rw [← hstep, (iterateGadget_invariants F (γ + 1)).2.1, pow_succ, mul_comm,
      ← (iterateGadget_invariants F γ).2.1]; nlinarith [idx.2, e0.2]
  obtain ⟨hi, hj, heq⟩ := getElem_flatMap_const_len
    ((List.range F.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)])
    (fun ij => G.edges.map fun e =>
      (mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 e.1,
       mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 e.2))
    G.edges.length hEpos (fun _ _ => List.length_map _) (by rw [← stepGadget_edges]; exact hk_lt)
  obtain ⟨hc, hceq⟩ := getElem_copyIndices F.clauses.length idx.1 idx.2
  simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
  have heq' : (stepGadget F G).edges[k]'hk_lt =
      (mapGadgetVert F.clauses.length G.numVertices (idx.1 / 3) (idx.1 % 3) G.edges[e0.1].1,
       mapGadgetVert F.clauses.length G.numVertices (idx.1 / 3) (idx.1 % 3) G.edges[e0.1].2) := by
    simp only [stepGadget_edges]
    rw [heq]
    simp only [hk_div, hk_mod, hceq, List.getElem_map]
  simp only [hstep, e]
  change (stepGadget F G).edges[k].1 = _ ∧ (stepGadget F G).edges[k].2 = _
  rw [heq']
  exact ⟨rfl, rfl⟩

/-- Map `mapGadgetVert` injects copy `(i, j)`'s vertices into `G_{γ+1}` and satisfies
`(mapGadgetVert ... u = v) ↔ (u = u₀)` when `v` matches. -/
theorem mapGadgetVert_eq_iff {m vPrev i j : ℕ} (hi : i < m) (hj : j < 3)
    (_hv2 : 2 ≤ vPrev) {u₁ u₂ : ℕ} (_hu₁ : u₁ < vPrev) (hu₂ : u₂ < vPrev) :
    mapGadgetVert m vPrev i j u₁ = mapGadgetVert m vPrev i j u₂ ↔ u₁ = u₂ := by
  constructor
  · intro h
    by_contra hne
    rw [mapGadgetVert_eq, mapGadgetVert_eq] at h
    split_ifs at h <;> omega
  · rintro rfl; rfl

/-- Constructive unit-load flow on `G_γ` routing `m ^ γ` on commodity `0` (and `0` on all others),
simultaneously proving `edgeLoad ≤ 1`. -/
theorem exists_unitSTFlow (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ) :
    ∃ f : RoutingFlow (iterateGadget F γ).toEncodedNetwork.toNatNetwork
        (fun h => if h.1 = 0 then ((F.clauses.length ^ γ : ℕ) : ℝ) else 0),
      ∀ e, f.edgeLoad e ≤ 1 := by
  set m := F.clauses.length
  induction γ with
  | zero =>
      refine ⟨{
        fwd := fun h e => if h.1 = 0 ∧ e.1 = 0 then 1 else 0
        bwd := fun _ _ => 0
        fwd_nonneg := fun _ _ => by split_ifs <;> norm_num
        bwd_nonneg := fun _ _ => le_rfl
        conserve := fun h v => by
          have hh : h = ⟨0, by simp⟩ := Fin.ext (by
            have := h.2; simp at this; omega)
          subst hh
          rw [Finset.sum_eq_single ⟨0, by simp⟩]
          · simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
              EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
              iterateGadget_zero, baseGadget_edges, baseGadget_commodities,
              ↓reduceIte, and_self, sub_zero, pow_zero, Nat.cast_one, List.getElem_cons_zero]
            split_ifs <;> norm_num
          · intro e _ hne
            exfalso; apply hne; ext; have := e.2; simp at this; omega
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
      }, fun e => by
        have he : e = ⟨0, by simp⟩ := Fin.ext (by have := e.2; simp at this; omega)
        subst he
        rw [RoutingFlow.edgeLoad_eq_sum, Finset.sum_eq_single ⟨0, by simp⟩]
        · simp
        · intro h _ hne; exfalso; apply hne; ext; have := h.2; simp at this; omega
        · intro h0; exact (h0 (Finset.mem_univ _)).elim⟩
  | succ γ ih =>
      set G := iterateGadget F γ
      set G' := iterateGadget F (γ + 1)
      obtain ⟨fPrev, hfPrev⟩ := ih
      have hGinv := iterateGadget_invariants F γ
      have hG'inv := iterateGadget_invariants F (γ + 1)
      have hv2 : 2 ≤ G.numVertices := hGinv.1
      have hE1 : G'.edges.length = 3 * m * G.edges.length := by
        dsimp only [G, G', m]; rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
      have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
      have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
      have hH'pos : 0 < G'.commodities.length := iterateGadget_commodities_length_pos F (γ + 1)
      have h0_eq : (G.toEncodedNetwork.toNatNetwork.commSrc ⟨0, hHpos⟩,
          G.toEncodedNetwork.toNatNetwork.commDst ⟨0, hHpos⟩) = (0, 1) := by
        have h : G.commodities.getD 0 (0, 0) = (0, 1) := hGinv.2.2.2.2.2.1
        rw [list_getD_eq_getElem _ _ hHpos] at h
        rw [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
        exact h
      let f : RoutingFlow G'.toEncodedNetwork.toNatNetwork
          (fun h => if h.1 = 0 then ((m ^ (γ + 1) : ℕ) : ℝ) else 0) :=
        { fwd := fun h e => if h.1 =
          0 then fPrev.fwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ else 0
          bwd := fun h e => if h.1 =
            0 then fPrev.bwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ else 0
          fwd_nonneg := fun h e => by
            split_ifs
            · exact fPrev.fwd_nonneg _ _
            · exact le_rfl
          bwd_nonneg := fun h e => by
            split_ifs
            · exact fPrev.bwd_nonneg _ _
            · exact le_rfl
          conserve := fun h v => by
            by_cases hh0 : h.1 = 0
            · -- Commodity 0 `(0, 1)`: sum over `idx < 3*m` of copy flows at `v`.
              have hsrc0 : G'.toEncodedNetwork.toNatNetwork.commSrc h = 0 := by
                have hc : G'.commodities.getD 0 (0, 0) = (0, 1) := hG'inv.2.2.2.2.2.1
                rw [list_getD_eq_getElem _ _ hH'pos] at hc
                have heq : h = ⟨0, hH'pos⟩ := Fin.ext hh0
                rw [heq, EncodedNetwork.toNatNetwork_commSrc]
                exact congrArg Prod.fst hc
              have hdst0 : G'.toEncodedNetwork.toNatNetwork.commDst h = 1 := by
                have hc : G'.commodities.getD 0 (0, 0) = (0, 1) := hG'inv.2.2.2.2.2.1
                rw [list_getD_eq_getElem _ _ hH'pos] at hc
                have heq : h = ⟨0, hH'pos⟩ := Fin.ext hh0
                rw [heq, EncodedNetwork.toNatNetwork_commDst]
                exact congrArg Prod.snd hc
              rw [hsrc0, hdst0, sum_step_edges hm]
              simp only [hh0, ↓reduceIte]
              have hcopy_term : ∀ idx : Fin (3 * m),
                  (∑ e0 : Fin G.edges.length,
                    let e : Fin G'.edges.length := ⟨idx.1 * G.edges.length + e0.1, by
                      rw [hE1]; nlinarith [idx.2, e0.2]⟩
                    ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc e = v then (1 : ℝ) else 0) -
                     (if G'.toEncodedNetwork.toNatNetwork.edgeDst e = v then 1 else 0)) *
                      (fPrev.fwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ -
                       fPrev.bwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩)) =
                  (if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 0 =
                    v then ((m ^ γ : ℕ) : ℝ) else 0) -
                  (if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 1 =
                    v then ((m ^ γ : ℕ) : ℝ) else 0) := by
                intro idx
                have hmod : ∀ e0 : Fin G.edges.length, (idx.1 * G.edges.length +
                  e0.1) % G.edges.length = e0.1 :=
                  fun e0 => by
                    rw [mul_comm idx.1 G.edges.length, Nat.mul_add_mod, Nat.mod_eq_of_lt e0.2]
                have hcon (u : ℕ) :
                    (∑ e0 : Fin G.edges.length,
                      ((if G.toEncodedNetwork.toNatNetwork.edgeSrc e0 = u then (1 : ℝ) else 0) -
                       (if G.toEncodedNetwork.toNatNetwork.edgeDst e0 = u then 1 else 0)) *
                        (fPrev.fwd ⟨0, hHpos⟩ e0 - fPrev.bwd ⟨0, hHpos⟩ e0)) =
                    (if (0 : ℕ) = u then ((m ^ γ : ℕ) : ℝ) else 0) -
                    (if (1 : ℕ) = u then ((m ^ γ : ℕ) : ℝ) else 0) := by
                  have h := fPrev.conserve ⟨0, hHpos⟩ u
                  simp only [Prod.mk.injEq] at h0_eq
                  rw [h0_eq.1, h0_eq.2] at h
                  simpa using h
                -- Either `v` is in the image of `mapGadgetVert (idx/3) (idx%3)` or not.
                by_cases himg : ∃ u < G.numVertices,
                  mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u = v
                · obtain ⟨u, hu, rfl⟩ := himg
                  have hinj := fun u' (hu' : u' < G.numVertices) =>
                    mapGadgetVert_eq_iff (show idx.1 / 3 < m by omega)
                      (Nat.mod_lt idx.1 (by omega)) hv2 hu' hu
                  have hsum_eq :
                      (∑ e0 : Fin G.edges.length,
                        let e : Fin G'.edges.length := ⟨idx.1 * G.edges.length + e0.1, by
                          rw [hE1]; nlinarith [idx.2, e0.2]⟩
                        ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc e =
                              mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u then
                            (1 : ℝ) else 0) -
                         (if G'.toEncodedNetwork.toNatNetwork.edgeDst e =
                              mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) u then
                            1 else 0)) *
                          (fPrev.fwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ -
                           fPrev.bwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩)) =
                      ∑ e0 : Fin G.edges.length,
                        ((if G.toEncodedNetwork.toNatNetwork.edgeSrc e0 = u then (1 : ℝ) else 0) -
                         (if G.toEncodedNetwork.toNatNetwork.edgeDst e0 = u then 1 else 0)) *
                          (fPrev.fwd ⟨0, hHpos⟩ e0 - fPrev.bwd ⟨0, hHpos⟩ e0) := by
                    refine Finset.sum_congr rfl fun e0 _ => ?_
                    obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx e0
                    obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
                    dsimp only [G, G', m] at hs hd he1 he2 hinj hmod ⊢
                    simp only [hs, hd, hmod e0, Fin.eta, EncodedNetwork.toNatNetwork_edgeSrc,
                      EncodedNetwork.toNatNetwork_edgeDst, hinj _ he1, hinj _ he2]
                  rw [hsum_eq, hcon u]
                  simp only [hinj 0 (by omega), hinj 1 (by omega)]
                · push Not at himg
                  have hsum0 :
                      (∑ e0 : Fin G.edges.length,
                        let e : Fin G'.edges.length := ⟨idx.1 * G.edges.length + e0.1, by
                          rw [hE1]; nlinarith [idx.2, e0.2]⟩
                        ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc e = v then (1 : ℝ) else 0) -
                         (if G'.toEncodedNetwork.toNatNetwork.edgeDst e = v then 1 else 0)) *
                          (fPrev.fwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ -
                           fPrev.bwd ⟨0, hHpos⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩)) =
                      0 := by
                    refine Finset.sum_eq_zero fun e0 _ => ?_
                    obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx e0
                    obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
                    dsimp only [G, G', m] at hs hd he1 he2 himg ⊢
                    simp only [hs, hd, EncodedNetwork.toNatNetwork_edgeSrc,
                      EncodedNetwork.toNatNetwork_edgeDst, himg _ he1, himg _ he2, ↓reduceIte,
                      sub_self, zero_mul]
                  simp only [hsum0, himg 0 (by omega), himg 1 (by omega), ↓reduceIte, sub_self]
              rw [Finset.sum_congr rfl fun idx _ => hcopy_term idx]
              -- Sum over `idx : Fin (3 * m)` telescopes cleanly on every clause `i < m`!
              have hsplit_3m :
                  (∑ idx : Fin (3 * m),
                    ((if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 0 =
                      v then ((m ^ γ : ℕ) : ℝ) else 0) -
                     (if mapGadgetVert m G.numVertices (idx.1 / 3) (idx.1 % 3) 1 =
                       v then ((m ^ γ : ℕ) : ℝ) else 0))) =
                  ∑ i : Fin m,
                    (((if (0 : ℕ) = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if 2 + 2 * i.1 =
                      v then ((m ^ γ : ℕ) : ℝ) else 0)) +
                     ((if 2 + 2 * i.1 = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if 2 + 2 * i.1 + 1 =
                       v then ((m ^ γ : ℕ) : ℝ) else 0)) +
                     ((if 2 + 2 * i.1 + 1 = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if (1 : ℕ) =
                       v then ((m ^ γ : ℕ) : ℝ) else 0))) := by
                refine (Finset.sum_nbij'
                  (fun p : Fin m × Fin 3 => (⟨3 * p.1.1 + p.2.1, by omega⟩ : Fin (3 * m)))
                  (fun idx : Fin (3 * m) => (⟨idx.1 / 3, by omega⟩, ⟨idx.1 % 3,
                    Nat.mod_lt _ (by omega)⟩))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ => Finset.mem_univ _)
                  (fun p _ => by ext <;> dsimp <;> omega)
                  (fun idx _ => by ext; dsimp; omega)
                  (fun p _ => rfl)).symm.trans ?_
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Fin.sum_univ_three]
                simp [mapGadgetVert_eq, show (3 * i.1 + 1) / 3 = i.1 by omega,
                  show (3 * i.1 + 2) / 3 = i.1 by omega, show (3 * i.1 + 1) % 3 = 1 by omega,
                  show (3 * i.1 + 2) % 3 = 2 by omega]
              rw [hsplit_3m]
              have hteles : ∀ i : Fin m,
                  ((if (0 : ℕ) = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if 2 + 2 * i.1 =
                    v then ((m ^ γ : ℕ) : ℝ) else 0)) +
                  ((if 2 + 2 * i.1 = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if 2 + 2 * i.1 + 1 =
                    v then ((m ^ γ : ℕ) : ℝ) else 0)) +
                  ((if 2 + 2 * i.1 + 1 = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if (1 : ℕ) =
                    v then ((m ^ γ : ℕ) : ℝ) else 0)) =
                  (if (0 : ℕ) = v then ((m ^ γ : ℕ) : ℝ) else 0) - (if (1 : ℕ) =
                    v then ((m ^ γ : ℕ) : ℝ) else 0) :=
                fun _ => by ring
              simp_rw [hteles, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [pow_succ, mul_comm, Nat.cast_mul]; split_ifs <;> ring
            · simp [hh0] }
      refine ⟨f, fun e => ?_⟩
      rw [RoutingFlow.edgeLoad_eq_sum]
      simp only [f]
      rw [Finset.sum_eq_single ⟨0, hH'pos⟩]
      · simp only [↓reduceIte]
        have hsingle := Finset.single_le_sum
          (f := fun h : Fin G.commodities.length =>
            fPrev.fwd h ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ +
            fPrev.bwd h ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩)
          (fun h _ => add_nonneg (fPrev.fwd_nonneg h _) (fPrev.bwd_nonneg h _))
          (Finset.mem_univ ⟨0, hHpos⟩)
        rw [← RoutingFlow.edgeLoad_eq_sum] at hsingle
        exact hsingle.trans (hfPrev _)
      · intro h _ hne; have : h.1 ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lift a routing flow from `G_γ` into copy `idx₀ < 3 * m` of `G_{γ+1}`, supported only on
copy `idx₀`'s edges and commodities. -/
theorem exists_liftCopyFlow (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ)
    (idx₀ : Fin (3 * F.clauses.length))
    {d : Fin (iterateGadget F γ).commodities.length → ℝ}
    (fPrev : RoutingFlow (iterateGadget F γ).toEncodedNetwork.toNatNetwork d) :
    let G := iterateGadget F γ
    let G' := iterateGadget F (γ + 1)
    let d' : Fin G'.commodities.length → ℝ := fun h =>
      if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
          h.1 < 1 + (idx₀.1 + 1) * G.commodities.length then
        d ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
          have hm1 : (idx₀.1 + 1) * G.commodities.length =
            idx₀.1 * G.commodities.length + G.commodities.length := by ring
          dsimp only [G] at hm1 hlt ⊢; omega⟩
      else 0
    ∃ f : RoutingFlow G'.toEncodedNetwork.toNatNetwork d',
      ∀ e : Fin G'.edges.length,
        f.edgeLoad e =
          if e.1 / G.edges.length = idx₀.1 then
            fPrev.edgeLoad ⟨e.1 % G.edges.length, by
              have hEpos : 0 < G.edges.length := by
                rw [(iterateGadget_invariants F γ).2.1]; positivity
              exact Nat.mod_lt _ hEpos⟩
          else 0 := by
  intro G G' d'
  let m := F.clauses.length
  have hGinv := iterateGadget_invariants F γ
  have hG'inv := iterateGadget_invariants F (γ + 1)
  have hE1 : G'.edges.length = 3 * m * G.edges.length := by
    dsimp only [G, G', m]; rw [hG'inv.2.1, hGinv.2.1, pow_succ, mul_comm]
  have hEpos : 0 < G.edges.length := by rw [hGinv.2.1]; positivity
  have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
  have hstep : G' = stepGadget F G := iterateGadget_succ F γ
  have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
    rw [hstep, stepGadget_commodities_length]
  let f : RoutingFlow G'.toEncodedNetwork.toNatNetwork d' :=
    { fwd := fun h e =>
        if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧
            e.1 / G.edges.length = idx₀.1 then
          fPrev.fwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
            have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
            dsimp only [G] at hm1 hlt ⊢; omega⟩
            ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
        else 0
      bwd := fun h e =>
        if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧
            e.1 / G.edges.length = idx₀.1 then
          fPrev.bwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
            have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
            dsimp only [G] at hm1 hlt ⊢; omega⟩
            ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
        else 0
      fwd_nonneg := fun h e => by split_ifs; · exact fPrev.fwd_nonneg _ _
                                  · exact le_rfl
      bwd_nonneg := fun h e => by split_ifs; · exact fPrev.bwd_nonneg _ _
                                  · exact le_rfl
      conserve := fun h v => by
        by_cases hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length
        · set h0 : Fin G.commodities.length :=
          ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
            have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
            omega⟩
          -- Check endpoints of commodity `h` in `G'` equal `mapGadgetVert` of `h0`.
          have hcomm_ep :
              G'.toEncodedNetwork.toNatNetwork.commSrc h =
                mapGadgetVert m G.numVertices (idx₀.1 / 3) (idx₀.1 % 3)
                  (G.toEncodedNetwork.toNatNetwork.commSrc h0) ∧
              G'.toEncodedNetwork.toNatNetwork.commDst h =
                mapGadgetVert m G.numVertices (idx₀.1 / 3) (idx₀.1 % 3)
                  (G.toEncodedNetwork.toNatNetwork.commDst h0) := by
            have hk_lt : h.1 - 1 <
                (((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).flatMap fun ij =>
                  G.commodities.map fun c =>
                    (mapGadgetVert m G.numVertices ij.1 ij.2 c.1,
                     mapGadgetVert m G.numVertices ij.1 ij.2 c.2)).length := by
              have hlen_tail : ((stepGadget F G).commodities.tail).length =
                  3 * m * G.commodities.length := by
                have := stepGadget_commodities_length F G
                dsimp only [m]
                rw [List.length_tail, this]; omega
              rw [stepGadget_commodities, List.tail_cons] at hlen_tail
              dsimp only [m] at hlen_tail ⊢
              rw [hlen_tail]
              have := lt_of_lt_of_eq h.2 hH'; dsimp only [m] at this; omega
            obtain ⟨hi, hj, heq⟩ := getElem_flatMap_const_len
              ((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)])
              (fun ij => G.commodities.map fun c =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 c.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 c.2))
              G.commodities.length hHpos (fun _ _ => List.length_map _) hk_lt
            obtain ⟨hc, hceq⟩ := getElem_copyIndices m idx₀.1 idx₀.2
            have hd : (h.1 - 1) / G.commodities.length = idx₀.1 := by
              have h1 : h.1 - 1 = idx₀.1 * G.commodities.length + h0.1 := by dsimp [h0]; omega
              rw [h1, mul_comm idx₀.1 G.commodities.length, Nat.mul_add_div hHpos,
                Nat.div_eq_of_lt h0.2, add_zero]
            have hm' : (h.1 - 1) % G.commodities.length = h0.1 := by
              have h1 : h.1 - 1 = idx₀.1 * G.commodities.length + h0.1 := by dsimp [h0]; omega
              rw [h1, mul_comm idx₀.1 G.commodities.length, Nat.mul_add_mod, Nat.mod_eq_of_lt h0.2]
            simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
              hstep, stepGadget_commodities]
            have hcons : ∀ (l : List (ℕ × ℕ)) (k : ℕ) (hk : k < ((0, 1) :: l).length)
                (h1 : 0 < k), ((0, 1) :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
              intro l k hk h1; cases k with | zero => omega | succ n => rfl
            rw [hcons _ h.1 _ (by omega), heq]
            simp only [hd, hm', hceq, List.getElem_map, and_self]
          rw [sum_step_edges hm]
          rw [Finset.sum_eq_single idx₀]
          · simp only [hlt, true_and, d', ↓reduceDIte]
            have hdiv : ∀ e0 : Fin (iterateGadget F γ).edges.length,
                (idx₀.1 * (iterateGadget F γ).edges.length + e0.1) /
                  (iterateGadget F γ).edges.length = idx₀.1 := fun e0 => by
              rw [mul_comm idx₀.1 (iterateGadget F γ).edges.length, Nat.mul_add_div hEpos,
                Nat.div_eq_of_lt e0.2, add_zero]
            have hmod : ∀ e0 : Fin (iterateGadget F γ).edges.length,
                (idx₀.1 * (iterateGadget F γ).edges.length + e0.1) %
                  (iterateGadget F γ).edges.length = e0.1 := fun e0 => by
              rw [mul_comm idx₀.1 (iterateGadget F γ).edges.length, Nat.mul_add_mod,
                Nat.mod_eq_of_lt e0.2]
            dsimp only [G]
            simp only [hdiv, hmod, ↓reduceDIte, Fin.eta]
            rw [hcomm_ep.1, hcomm_ep.2]
            by_cases himg : ∃ u < G.numVertices,
              mapGadgetVert m G.numVertices (idx₀.1 / 3) (idx₀.1 % 3) u = v
            · obtain ⟨u, hu, rfl⟩ := himg
              have hinj := fun u' (hu' : u' < G.numVertices) =>
                mapGadgetVert_eq_iff (show idx₀.1 / 3 < m by omega) (Nat.mod_lt idx₀.1 (by omega))
                  hGinv.1 hu' hu
              obtain ⟨hc1, hc2, _⟩ := hGinv.2.2.2.2.1 _ (List.getElem_mem h0.2)
              have hsum_eq :
                  (∑ e0 : Fin G.edges.length,
                    let e : Fin G'.edges.length := ⟨idx₀.1 * G.edges.length + e0.1, by
                      rw [hE1]; nlinarith [idx₀.2, e0.2]⟩
                    ((if G'.toEncodedNetwork.toNatNetwork.edgeSrc e =
                          mapGadgetVert m G.numVertices (idx₀.1 / 3) (idx₀.1 % 3) u then
                        (1 : ℝ) else 0) -
                     (if G'.toEncodedNetwork.toNatNetwork.edgeDst e =
                          mapGadgetVert m G.numVertices (idx₀.1 / 3) (idx₀.1 % 3) u then
                        1 else 0)) *
                      (fPrev.fwd h0 e0 - fPrev.bwd h0 e0)) =
                  ∑ e0 : Fin G.edges.length,
                    ((if G.toEncodedNetwork.toNatNetwork.edgeSrc e0 = u then (1 : ℝ) else 0) -
                     (if G.toEncodedNetwork.toNatNetwork.edgeDst e0 = u then 1 else 0)) *
                      (fPrev.fwd h0 e0 - fPrev.bwd h0 e0) := by
                refine Finset.sum_congr rfl fun e0 _ => ?_
                obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx₀ e0
                obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
                dsimp only [G, G', m] at hs hd he1 he2 hinj ⊢
                simp only [hs, hd, EncodedNetwork.toNatNetwork_edgeSrc,
                  EncodedNetwork.toNatNetwork_edgeDst, hinj _ he1, hinj _ he2]
              rw [hsum_eq, fPrev.conserve h0 u]
              dsimp only [G, G', m] at hc1 hc2 hinj ⊢
              simp only [EncodedNetwork.toNatNetwork_commSrc,
                EncodedNetwork.toNatNetwork_commDst, hinj _ hc1, hinj _ hc2]
              rfl
            · push Not at himg
              obtain ⟨hc1, hc2, _⟩ := hGinv.2.2.2.2.1 _ (List.getElem_mem h0.2)
              simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
                himg _ hc1, himg _ hc2, ↓reduceIte, sub_zero]
              refine Finset.sum_eq_zero fun e0 _ => ?_
              obtain ⟨hs, hd⟩ := step_edge_endpoints hm idx₀ e0
              obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 _ (List.getElem_mem e0.2)
              dsimp only [G, G', m] at hs hd he1 he2 himg ⊢
              simp only [hs, hd, EncodedNetwork.toNatNetwork_edgeSrc,
                EncodedNetwork.toNatNetwork_edgeDst, himg _ he1, himg _ he2, ↓reduceIte,
                sub_self, zero_mul]
          · intro idx _ hne
            refine Finset.sum_eq_zero fun e0 _ => ?_
            have hdiv : (idx.1 * (iterateGadget F γ).edges.length + e0.1) /
                (iterateGadget F γ).edges.length = idx.1 := by
              rw [mul_comm idx.1 (iterateGadget F γ).edges.length, Nat.mul_add_div hEpos,
                Nat.div_eq_of_lt e0.2, add_zero]
            have hne' : idx.1 ≠ idx₀.1 := fun h => hne (Fin.ext h)
            dsimp only [G]
            simp [hdiv, hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hlt' : ∀ e : Fin G'.edges.length,
              ¬(1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
                h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧
                e.1 / G.edges.length = idx₀.1) := fun _ hc => hlt ⟨hc.1, hc.2.1⟩
          simp only [d', hlt, ↓reduceDIte, hlt', ite_self, sub_self, mul_zero,
            Finset.sum_const_zero] }
  refine ⟨f, fun e => ?_⟩
  rw [RoutingFlow.edgeLoad_eq_sum]
  simp only [f]
  split_ifs with hdiv
  · -- Sum over `h` in copy `idx₀`'s slice matches `fPrev.edgeLoad`!
    have hcomb : ∀ h : Fin G'.commodities.length,
        (if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧ e.1 / G.edges.length = idx₀.1 then
          fPrev.fwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
            have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
            dsimp only [G] at hm1 hlt ⊢; omega⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
        else 0) +
        (if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧ e.1 / G.edges.length = idx₀.1 then
          fPrev.bwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
            have hm1 : (idx₀.1 + 1) * G.commodities.length =
              idx₀.1 * G.commodities.length + G.commodities.length := by ring
            dsimp only [G] at hm1 hlt ⊢; omega⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
        else 0) =
        if 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
            h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧ e.1 / G.edges.length = idx₀.1 then
          (if hlt : 1 + idx₀.1 * G.commodities.length ≤ h.1 ∧
              h.1 < 1 + (idx₀.1 + 1) * G.commodities.length ∧ e.1 / G.edges.length = idx₀.1 then
            fPrev.fwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
              have hm1 : (idx₀.1 + 1) * G.commodities.length =
                idx₀.1 * G.commodities.length + G.commodities.length := by ring
              dsimp only [G] at hm1 hlt ⊢; omega⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩ +
            fPrev.bwd ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
              have hm1 : (idx₀.1 + 1) * G.commodities.length =
                idx₀.1 * G.commodities.length + G.commodities.length := by ring
              dsimp only [G] at hm1 hlt ⊢; omega⟩ ⟨e.1 % G.edges.length, Nat.mod_lt _ hEpos⟩
          else 0)
        else 0 := fun _ => by split_ifs <;> simp
    simp_rw [hcomb]
    rw [RoutingFlow.edgeLoad_eq_sum, ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun h hh => ⟨h.1 - (1 + idx₀.1 * G.commodities.length), by
        have hm1 : (idx₀.1 + 1) * G.commodities.length =
          idx₀.1 * G.commodities.length + G.commodities.length := by ring
        have := (Finset.mem_filter.mp hh).2; dsimp only [G] at hm1 this ⊢; omega⟩)
      (fun h0 _ => ⟨1 + idx₀.1 * G.commodities.length + h0.1, by
        rw [hH']; dsimp only [G, m]; nlinarith [idx₀.2, h0.2]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun h0 _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by nlinarith [h0.2], hdiv⟩)
      (fun h hh => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hh; ext; dsimp; omega)
      (fun h0 _ => by ext; dsimp; omega)
      (fun h hh => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        simp only [hh, and_self, ↓reduceDIte])
  · refine Finset.sum_eq_zero fun h _ => ?_
    simp [hdiv]

/-- `ConeSat` implies `d = 0` when `ψ 0 = 0`? More generally, `d h ≤ M * ψ 0` (bounding the
demand set!). -/
theorem coneSat_bounded (F : Compact3CNF) (_hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars) :
    ∀ γ : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ d ψ, ConeSat (iterateGadget F γ) d ψ →
      0 ≤ ψ ⟨0, iterateGadget_numAux_pos F γ⟩ →
      ∀ h, d h ≤ M * ψ ⟨0, iterateGadget_numAux_pos F γ⟩ := by
  set m := F.clauses.length
  set r := F.numVars
  intro γ
  induction γ with
  | zero =>
      refine ⟨1, zero_le_one, fun d ψ hcs _ h => ?_⟩
      have h0 := hcs.2 ⟨[1, -1], 0⟩ (by simp)
      have hh : h = ⟨0, by simp⟩ := Fin.ext (by have := h.2; simp at this; omega)
      subst hh
      rw [Finset.sum_eq_single ⟨0, by simp⟩, Finset.sum_eq_single ⟨0, by simp⟩] at h0
      · simp only [iterateGadget_zero, baseGadget_commodities, List.length_cons, List.length_nil,
          zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, Int.cast_one, one_mul, add_zero, List.getElem?_cons_succ,
          Int.cast_neg, neg_one_mul, Int.cast_zero] at h0
        linarith
      · intro a _ hne; exfalso; apply hne; ext; have := a.2; simp at this; omega
      · intro ha; exact (ha (Finset.mem_univ _)).elim
      · intro k _ hne; exfalso; apply hne; ext; have := k.2; simp at this; omega
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  | succ γ ih =>
      obtain ⟨M, hM, hMb⟩ := ih
      set G := iterateGadget F γ
      set G' := iterateGadget F (γ + 1)
      have hGinv := iterateGadget_invariants F γ
      have hstep : G' = stepGadget F G := iterateGadget_succ F γ
      have hHpos : 0 < G.commodities.length := iterateGadget_commodities_length_pos F γ
      have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
      have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
        rw [hstep, stepGadget_commodities_length]
      have hA' : G'.numAux = 1 + 2 * r + 3 * m * G.numAux := by
        rw [hstep, stepGadget_numAux]
      refine ⟨max M ((m ^ (γ + 1) : ℕ) : ℝ), le_max_of_le_left hM, fun d ψ hcs hψ0 h => ?_⟩
      -- Cast `d` and `ψ` to explicit `Fin (1 + 3*m*H)` and `Fin (1 + 2*r + 3*m*A)`.
      let dC : Fin (1 + 3 * m * G.commodities.length) → ℝ := d ∘ Fin.cast hH'.symm
      let ψC : Fin (1 + 2 * r + 3 * m * G.numAux) → ℝ := ψ ∘ Fin.cast hA'.symm
      have hψ0C : 0 ≤ ψC ⟨0, by omega⟩ := hψ0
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
        · rw [hH']
          exact (Fintype.sum_equiv (finCongr hA') _ _ fun _ => rfl).symm
      -- Check top-level row: `d_0 ≤ m^(γ+1) * ψ_0`.
      have hd0_le : dC ⟨0, by omega⟩ ≤ ((m ^ (γ + 1) : ℕ) : ℝ) * ψC ⟨0, by omega⟩ := by
        have htop := hrow_sat _ (by rw [stepGadget_constraints]; exact List.mem_cons_self)
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          dsimp only [m] at *; rcases hp with rfl | rfl <;> omega)] at htop
        dsimp only [m] at htop
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show (0 : ℕ) < 1 + 3 * F.clauses.length * G.commodities.length by omega,
          show ¬(1 + 3 * F.clauses.length * G.commodities.length <
            1 + 3 * F.clauses.length * G.commodities.length) by omega,
          show 1 + 3 * F.clauses.length * G.commodities.length <
            (1 + 3 * F.clauses.length * G.commodities.length) +
              (1 + 2 * r + 3 * F.clauses.length * G.numAux) by omega,
          ↓reduceDIte, Nat.sub_self, Int.cast_neg, Int.cast_natCast, Int.cast_zero, neg_mul] at htop
        have hmp : G.mPow = m ^ γ := hGinv.2.2.1
        have hmp' : ((F.clauses.length * G.mPow : ℕ) : ℝ) = ((m ^ (γ + 1) : ℕ) : ℝ) := by
          dsimp only [m]; rw [hmp, pow_succ, mul_comm]
        have hden : (1 : ℝ) ≤ (pcpGapDen : ℝ) := one_le_pcpGapDen_real
        rw [hmp'] at htop
        have hd0_nn : 0 ≤ dC ⟨0, by omega⟩ := hcs.1 _
        nlinarith
      -- Check literal bounds `0 ≤ ξ_l ≤ ψ_0`.
      have hlit_nn : ∀ k : ℕ, (hk : k < 2 * r) → 0 ≤ ψC ⟨1 + k, by omega⟩ := by
        intro k hk
        have hmem : (⟨sparseRow ((1 + 3 * m * G.commodities.length) +
            (1 + 2 * r + 3 * m * G.numAux))
            [(1 + 3 * m * G.commodities.length + 1 + k, -1)], 0⟩ : LinearInequality) ∈
            (stepGadget F G).constraints := by
          rw [stepGadget_constraints]
          refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
        have hsat := hrow_sat _ hmem
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl; omega)] at hsat
        have hnot : ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 +
          3 * m * G.commodities.length) := by omega
        have hlt_tot : 1 + 3 * m * G.commodities.length + 1 + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hnot,
          hlt_tot, ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero] at hsat
        have hidx : 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
          1 + k := by omega
        simp only [hidx] at hsat; linarith
      have hlit_le : ∀ k : ℕ, (hk : k < r) →
          ψC ⟨1 + k, by omega⟩ + ψC ⟨1 + r + k, by omega⟩ = ψC ⟨0, by omega⟩ := by
        intro k hk
        have hmem1 : (⟨sparseRow ((1 + 3 * m * G.commodities.length) +
            (1 + 2 * r + 3 * m * G.numAux))
            [(1 + 3 * m * G.commodities.length + 1 + k, 1),
             (1 + 3 * m * G.commodities.length + 1 + r + k, 1),
             (1 + 3 * m * G.commodities.length, -1)], 0⟩ : LinearInequality) ∈
            (stepGadget F G).constraints := by
          rw [stepGadget_constraints]
          refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
              List.mem_cons_self⟩))))
        have hmem2 : (⟨sparseRow ((1 + 3 * m * G.commodities.length) +
            (1 + 2 * r + 3 * m * G.numAux))
            [(1 + 3 * m * G.commodities.length + 1 + k, -1),
             (1 + 3 * m * G.commodities.length + 1 + r + k, -1),
             (1 + 3 * m * G.commodities.length, 1)], 0⟩ : LinearInequality) ∈
            (stepGadget F G).constraints := by
          rw [stepGadget_constraints]
          refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
              List.mem_cons_of_mem _ List.mem_cons_self⟩))))
        have h1 := hrow_sat _ hmem1; have h2 := hrow_sat _ hmem2
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)] at h1
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)] at h2
        have hn1 : ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 +
          3 * m * G.commodities.length) := by omega
        have hn2 : ¬(1 + 3 * m * G.commodities.length + 1 + r + k < 1 +
          3 * m * G.commodities.length) := by omega
        have hn3 : ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) := by
          omega
        have ht1 : 1 + 3 * m * G.commodities.length + 1 + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        have ht2 : 1 + 3 * m * G.commodities.length + 1 + r + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        have ht3 : 1 + 3 * m * G.commodities.length <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hn1, hn2, hn3, ht1, ht2, ht3, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul,
          neg_one_mul, Int.cast_zero, Nat.sub_self] at h1 h2
        have hi1 : 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
          1 + k := by omega
        have hi2 : 1 + 3 * m * G.commodities.length + 1 + r + k - (1 +
          3 * m * G.commodities.length) = 1 + r + k := by omega
        simp only [hi1, hi2] at h1 h2; linarith
      -- Check binding equations `ψ_{copy_idx, 0} = ξ_{l_{i,j}}` and apply IH on copy `idx`.
      by_cases hh0 : h.1 = 0
      · have heq : d h = dC ⟨0, by omega⟩ := by
          dsimp [dC, Function.comp_apply]; congr 1; ext; exact hh0
        rw [heq]; exact hd0_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hψ0C)
      · set idx := (h.1 - 1) / G.commodities.length
        set h0 : Fin G.commodities.length := ⟨(h.1 - 1) % G.commodities.length, Nat.mod_lt _ hHpos⟩
        have hidx : idx < 3 * m := by
          have hlt : h.1 < 1 + 3 * m * G.commodities.length := hH' ▸ h.2
          exact (Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)
        set i := idx / 3; set j := idx % 3
        have hi : i < m := by omega
        have hj : j < 3 := Nat.mod_lt _ (by omega)
        have hbind : ψC ⟨1 + 2 * r + idx * G.numAux, by nlinarith [hApos]⟩ =
            ψC ⟨litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j),
              Nat.lt_of_lt_of_le (litAuxIdx_lt
                (hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj))
                (Nat.le_add_right _ _)⟩ := by
          have hcl_eq : F.clauses.getD i ((0, true), (0, true), (0, true)) = F.clauses[i]'hi :=
            list_getD_eq_getElem _ _ hi
          have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
          have hlit_lt : litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0,
            true))) j) < 1 + 2 * r := litAuxIdx_lt hv
          have hidx_eq : 3 * i + j = idx := by dsimp [i, j]; omega
          have hmem1 : (⟨sparseRow ((1 + 3 * m * G.commodities.length) +
              (1 + 2 * r + 3 * m * G.numAux))
              [(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx * G.numAux, 1),
               (1 + 3 * m * G.commodities.length +
                 litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j),
                   -1)], 0⟩ :
              LinearInequality) ∈ (stepGadget F G).constraints := by
            rw [stepGadget_constraints]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_self
          have hmem2 : (⟨sparseRow ((1 + 3 * m * G.commodities.length) +
              (1 + 2 * r + 3 * m * G.numAux))
              [(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx * G.numAux, -1),
               (1 + 3 * m * G.commodities.length +
                 litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j),
                   1)], 0⟩ :
              LinearInequality) ∈ (stepGadget F G).constraints := by
            rw [stepGadget_constraints]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have h1 := hrow_sat _ hmem1; have h2 := hrow_sat _ hmem2
          rw [sum_sparseRow dC ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> nlinarith [hApos])] at h1
          rw [sum_sparseRow dC ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> nlinarith [hApos])] at h2
          have hn1 : ¬(1 + 3 * m * G.commodities.length + 1 + 2 * r + idx * G.numAux <
              1 + 3 * m * G.commodities.length) := by omega
          have hn2 : ¬(1 + 3 * m * G.commodities.length +
              litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j) <
              1 + 3 * m * G.commodities.length) := by omega
          have ht1 : 1 + 3 * m * G.commodities.length + 1 + 2 * r + idx * G.numAux <
              (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by
            nlinarith [hApos]
          have ht2 : 1 + 3 * m * G.commodities.length +
              litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j) <
              (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hn1, hn2, ht1, ht2, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
            Int.cast_zero] at h1 h2
          have hi1 : 1 + 3 * m * G.commodities.length + 1 + 2 * r + idx * G.numAux -
              (1 + 3 * m * G.commodities.length) = 1 + 2 * r + idx * G.numAux := by omega
          have hi2 : 1 + 3 * m * G.commodities.length +
              litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j) -
              (1 + 3 * m * G.commodities.length) =
              litAuxIdx r (clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j) := by
                omega
          simp only [hi1, hi2] at h1 h2; linarith
        -- Extract `ConeSat G d_idx ψ_idx` and apply `hMb`!
        let d_idx : Fin G.commodities.length → ℝ := fun k =>
          dC ⟨1 + idx * G.commodities.length + k.1, by nlinarith [k.2]⟩
        let ψ_idx : Fin G.numAux → ℝ := fun a =>
          ψC ⟨1 + 2 * r + idx * G.numAux + a.1, by nlinarith [a.2]⟩
        have hcs_idx : ConeSat G d_idx ψ_idx := by
          refine ⟨fun k => hcs.1 _, fun c hc => ?_⟩
          have hmem : liftConstraint m r G.commodities.length G.numAux idx c ∈
              (stepGadget F G).constraints := by
            rw [stepGadget_constraints]
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))
          have hsat := hrow_sat _ hmem
          rw [eval_liftConstraint hidx (hGinv.2.2.2.2.2.2 c hc).1 dC ψC,
            liftConstraint_eq] at hsat
          rw [(hGinv.2.2.2.2.2.2 c hc).2]
          exact hsat
        have hψ_idx0_nn : 0 ≤ ψ_idx ⟨0, hApos⟩ := by
          dsimp [ψ_idx]
          rw [hbind]
          have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
          set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          simp only [litAuxIdx_eq]; split_ifs
          · exact hlit_nn l.1 (by omega)
          · convert hlit_nn (r + l.1) (by omega) using 2; ext; dsimp [l]; omega
        have hψ_idx0_le : ψ_idx ⟨0, hApos⟩ ≤ ψC ⟨0, by omega⟩ := by
          dsimp [ψ_idx]
          rw [hbind]
          have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
          set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          have hsum := hlit_le l.1 hv
          have hnn1 := hlit_nn l.1 (by omega)
          have hnn2 : 0 ≤ ψC ⟨1 + r + l.1, by omega⟩ := by
            convert hlit_nn (r + l.1) (by omega) using 2; ext; dsimp; omega
          change ψC ⟨litAuxIdx r l, _⟩ ≤ ψC ⟨0, by omega⟩
          simp only [litAuxIdx_eq]; split_ifs <;> linarith
        have hdh : d h = d_idx h0 := by
          dsimp [d_idx, dC, Function.comp_apply]; congr 1; ext; dsimp [idx, h0]
          have := Nat.div_add_mod (h.1 - 1) G.commodities.length
          rw [mul_comm] at this; omega
        rw [hdh]
        exact (hMb d_idx ψ_idx hcs_idx hψ_idx0_nn h0).trans
          (mul_le_mul (le_max_left _ _) hψ_idx0_le hψ_idx0_nn (le_max_of_le_left hM))

/-- Constructive zero-demand feasible witness `(0, ψ_zero)` with `ψ_zero 0 = ξ`. -/
theorem exists_coneSat_zero (F : Compact3CNF) (_hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars) :
    ∀ (γ : ℕ) (ξ : ℝ), 0 ≤ ξ →
      ∃ ψ : Fin (iterateGadget F γ).numAux → ℝ,
        ConeSat (iterateGadget F γ) 0 ψ ∧
        ψ ⟨0, iterateGadget_numAux_pos F γ⟩ = ξ := by
  set m := F.clauses.length
  set r := F.numVars
  intro γ
  induction γ with
  | zero =>
      intro ξ hξ
      refine ⟨fun _ => ξ, ⟨fun _ => le_rfl, fun c hc => ?_⟩, rfl⟩
      simp only [iterateGadget_zero, baseGadget_constraints, List.mem_singleton] at hc
      subst hc
      rw [Finset.sum_eq_single ⟨0, by simp⟩, Finset.sum_eq_single ⟨0, by simp⟩]
      · simp only [iterateGadget_zero, baseGadget_commodities, List.length_cons, List.length_nil,
          zero_add, Pi.zero_apply, mul_zero, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Int.cast_neg,
          Int.cast_one, neg_one_mul, Int.cast_zero]
        linarith
      · intro a _ hne; exfalso; apply hne; ext; have := a.2; simp at this; omega
      · intro ha; exact (ha (Finset.mem_univ _)).elim
      · intro k _ hne; exfalso; apply hne; ext; have := k.2; simp at this; omega
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  | succ γ ih =>
      intro ξ hξ
      set G := iterateGadget F γ
      set G' := iterateGadget F (γ + 1)
      have hGinv := iterateGadget_invariants F γ
      have hstep : G' = stepGadget F G := iterateGadget_succ F γ
      have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
      have hH' : G'.commodities.length = 1 + 3 * m * G.commodities.length := by
        rw [hstep, stepGadget_commodities_length]
      have hA' : G'.numAux = 1 + 2 * r + 3 * m * G.numAux := by
        rw [hstep, stepGadget_numAux]
      obtain ⟨ψ1, hcs1, hψ1⟩ := ih ξ hξ
      obtain ⟨ψ0, hcs0, hψ0⟩ := ih 0 le_rfl
      -- Set `ξ_x = ξ`, `ξ_{\bar x} = 0`, and sub-copy `(i, j)` to `ψ1` if `l.2 = true` else `ψ0`.
      let ψC : Fin (1 + 2 * r + 3 * m * G.numAux) → ℝ := fun a =>
        if a.1 = 0 then ξ
        else if a.1 < 1 + r then ξ
        else if a.1 < 1 + 2 * r then 0
        else
          let off := a.1 - (1 + 2 * r)
          let idx := off / G.numAux
          let a0 : Fin G.numAux := ⟨off % G.numAux, Nat.mod_lt _ hApos⟩
          let i := idx / 3; let j := idx % 3
          let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          if l.2 then ψ1 a0 else ψ0 a0
      refine ⟨ψC ∘ Fin.cast hA', ⟨fun _ => le_rfl, fun c hc => ?_⟩, by simp [ψC]⟩
      have hsum_eq :
          (∑ h : Fin G'.commodities.length,
            (c.coeffs.getD h.1 0 : ℝ) * (0 : Fin G'.commodities.length → ℝ) h) +
          (∑ a : Fin G'.numAux, (c.coeffs.getD (G'.commodities.length +
            a.1) 0 : ℝ) * (ψC ∘ Fin.cast hA') a) =
          (∑ h : Fin (1 + 3 * m * G.commodities.length), (c.coeffs.getD h.1 0 : ℝ) * (0 : ℝ)) +
          (∑ a : Fin (1 + 2 * r + 3 * m * G.numAux),
            (c.coeffs.getD ((1 + 3 * m * G.commodities.length) + a.1) 0 : ℝ) * ψC a) := by
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        rw [hH']
        exact Fintype.sum_equiv (finCongr hA') _ _ fun _ => rfl
      rw [hsum_eq]
      change c ∈ G'.constraints at hc
      rw [hstep, stepGadget_constraints, show F.clauses.length = m from rfl,
        show F.numVars = r from rfl] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.mem_map,
        List.mem_flatMap, List.mem_range] at hc
      rcases hc with rfl | (((⟨k, hk, rfl⟩ | ⟨k, hk, hck⟩) | ⟨i, hi, j, hj, hcij⟩) |
          ⟨idx, hidx, c0, hc0, rfl⟩)
      · rw [sum_sparseRow (fun _ => 0) ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show (0 : ℕ) < 1 + 3 * m * G.commodities.length by omega,
          show ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) by omega,
          show 1 + 3 * m * G.commodities.length <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) by omega,
          ↓reduceDIte, Nat.sub_self, ψC, ↓reduceIte, mul_zero, zero_add, Int.cast_neg,
          Int.cast_natCast, Int.cast_zero, neg_mul]
        have : (0 : ℝ) ≤ ((m * G.mPow : ℕ) : ℝ) * ξ := by positivity
        linarith
      · rw [sum_sparseRow (fun _ => 0) ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl; omega)]
        have hn : ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 +
          3 * m * G.commodities.length) := by omega
        have ht : 1 + 3 * m * G.commodities.length + 1 + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn, ht,
          ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero]
        have hi' : 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
          1 + k := by omega
        simp only [hi', ψC]; split_ifs <;> linarith
      · have hn1 : ¬(1 + 3 * m * G.commodities.length + 1 + k < 1 +
          3 * m * G.commodities.length) := by omega
        have hn2 : ¬(1 + 3 * m * G.commodities.length + 1 + r + k < 1 +
          3 * m * G.commodities.length) := by omega
        have hn3 : ¬(1 + 3 * m * G.commodities.length < 1 + 3 * m * G.commodities.length) := by
          omega
        have ht1 : 1 + 3 * m * G.commodities.length + 1 + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        have ht2 : 1 + 3 * m * G.commodities.length + 1 + r + k <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        have ht3 : 1 + 3 * m * G.commodities.length <
          (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by omega
        have hi1 : 1 + 3 * m * G.commodities.length + 1 + k - (1 + 3 * m * G.commodities.length) =
          1 + k := by omega
        have hi2 : 1 + 3 * m * G.commodities.length + 1 + r + k - (1 +
          3 * m * G.commodities.length) = 1 + r + k := by omega
        rcases hck with rfl | rfl <;>
        · rw [sum_sparseRow (fun _ => 0) ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hn1, hn2, hn3, ht1, ht2, ht3, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul,
            neg_one_mul, Int.cast_zero, Nat.sub_self, hi1, hi2, ψC,
            show 1 + k ≠ 0 by omega, show 1 + k < 1 + r by omega,
            show 1 + r + k ≠ 0 by omega, show ¬(1 + r + k < 1 + r) by omega,
            show 1 + r + k < 1 + 2 * r by omega, ↓reduceIte]
          linarith
      · have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
        set l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        have hn1 : ¬(1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux <
            1 + 3 * m * G.commodities.length) := by omega
        have hn2 : ¬(1 + 3 * m * G.commodities.length + litAuxIdx r l <
            1 + 3 * m * G.commodities.length) := by omega
        have ht1 : 1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by
          nlinarith [hApos]
        have ht2 : 1 + 3 * m * G.commodities.length + litAuxIdx r l <
            (1 + 3 * m * G.commodities.length) + (1 + 2 * r + 3 * m * G.numAux) := by
          have := litAuxIdx_lt hv; omega
        have hi1 : 1 + 3 * m * G.commodities.length + 1 + 2 * r + (3 * i + j) * G.numAux -
            (1 + 3 * m * G.commodities.length) = 1 + 2 * r + (3 * i + j) * G.numAux := by omega
        have hi2 : 1 + 3 * m * G.commodities.length + litAuxIdx r l -
            (1 + 3 * m * G.commodities.length) = litAuxIdx r l := by omega
        rcases hcij with rfl | rfl <;>
        · rw [sum_sparseRow (fun _ => 0) ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · nlinarith [hApos]
            · have := litAuxIdx_lt hv; omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hn1, hn2, ht1, ht2, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
            Int.cast_zero, hi1, hi2, ψC,
            show 1 + 2 * r + (3 * i + j) * G.numAux ≠ 0 by omega,
            show ¬(1 + 2 * r + (3 * i + j) * G.numAux < 1 + r) by omega,
            show ¬(1 + 2 * r + (3 * i + j) * G.numAux < 1 + 2 * r) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hApos,
            Nat.mul_mod_left, show (3 * i + j) / 3 = i by omega, show (3 * i + j) % 3 = j by omega]
          cases hl2 : l.2
          · simp [litAuxIdx_eq, hl2, hψ0, show ¬(1 + r + l.1 < 1 + r) by omega,
              show 1 + r + l.1 < 1 + 2 * r by omega]
          · simp [litAuxIdx_eq, hl2, hψ1, show 1 + l.1 < 1 + r by omega]
      · rw [eval_liftConstraint hidx (hGinv.2.2.2.2.2.2 c0 hc0).1 (fun _ => 0) ψC]
        have hψ_slice : ∀ a : Fin G.numAux,
            ψC ⟨1 + 2 * r + idx * G.numAux + a.1, by nlinarith [a.2]⟩ =
            (if (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
              true))) (idx % 3)).2 then ψ1 else ψ0) a := by
          intro a
          simp only [ψC, show 1 + 2 * r + idx * G.numAux + a.1 ≠ 0 by omega,
            show ¬(1 + 2 * r + idx * G.numAux + a.1 < 1 + r) by omega,
            show ¬(1 + 2 * r + idx * G.numAux + a.1 < 1 + 2 * r) by omega, ↓reduceIte]
          simp only [add_assoc (1 + 2 * r), Nat.add_sub_cancel_left, mul_comm idx G.numAux,
            Nat.mul_add_div hApos, Nat.div_eq_of_lt a.2, add_zero, Nat.mul_add_mod,
            Nat.mod_eq_of_lt a.2, Fin.eta]
          split_ifs <;> rfl
        have hsum_sl :
            (∑ a : Fin G.numAux, (c0.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) *
              ψC ⟨1 + 2 * r + idx * G.numAux + a.1, by nlinarith [a.2]⟩) =
            ∑ a : Fin G.numAux, (c0.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) *
              (if (clauseLit (F.clauses.getD (idx / 3) ((0, true), (0, true), (0,
                true))) (idx % 3)).2 then ψ1 else ψ0) a :=
          Finset.sum_congr rfl fun a _ => by rw [hψ_slice a]
        dsimp only [G] at hsum_sl ⊢
        rw [hsum_sl, liftConstraint_eq]; dsimp only
        split_ifs
        · simpa [(hGinv.2.2.2.2.2.2 c0 hc0).2] using hcs1.2 c0 hc0
        · simpa [(hGinv.2.2.2.2.2.2 c0 hc0).2] using hcs0.2 c0 hc0


/-! ### 3. Convenience `RoutingFlow` combinators and cut-bound wrapper -/

/-- Reindex a `RoutingFlow` along a pointwise demand equality. -/
def flowCongr {V E H : Type*} [Fintype E] [DecidableEq V] {N : Network V E H}
    {d d' : H → ℝ} (f : RoutingFlow N d) (hd : ∀ h, d h = d' h) : RoutingFlow N d' where
  fwd := f.fwd
  bwd := f.bwd
  fwd_nonneg := f.fwd_nonneg
  bwd_nonneg := f.bwd_nonneg
  conserve h v := by rw [f.conserve h v, hd h]

theorem edgeLoad_flowCongr {V E H : Type*} [Fintype E] [Fintype H] [DecidableEq V]
    {N : Network V E H} {d d' : H → ℝ} (f : RoutingFlow N d) (hd : ∀ h, d h = d' h) (e : E) :
    (flowCongr f hd).edgeLoad e = f.edgeLoad e := by
  simp only [RoutingFlow.edgeLoad_eq_sum, flowCongr]

theorem edgeLoad_add_le {V E H : Type*} [Fintype E] [Fintype H] [DecidableEq V]
    {N : Network V E H} {d₁ d₂ : H → ℝ} (f₁ : RoutingFlow N d₁) (f₂ : RoutingFlow N d₂) (e : E) :
    (f₁.add f₂).edgeLoad e ≤ f₁.edgeLoad e + f₂.edgeLoad e :=
  (RoutingFlow.edgeLoad_add f₁ f₂ e).le

theorem edgeLoad_smul {V E H : Type*} [Fintype E] [Fintype H] [DecidableEq V]
    {N : Network V E H} {d : H → ℝ} {a : ℝ} (ha : 0 ≤ a) (f : RoutingFlow N d) (e : E) :
    (f.smul ha).edgeLoad e = a * f.edgeLoad e :=
  RoutingFlow.edgeLoad_smul ha f e

/-- Unweighted finite sum of routing flows. -/
def flowFinsetSum {ι V E H : Type*} [Fintype E] [DecidableEq V] (s : Finset ι)
    {N : Network V E H} {d : ι → H → ℝ} (f : ∀ i, RoutingFlow N (d i)) :
    RoutingFlow N (∑ i ∈ s, d i) :=
  flowCongr (RoutingFlow.finsetSum s (w := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) f)
    (fun h => by simp [Finset.sum_apply])

theorem edgeLoad_flowFinsetSum_le {ι V E H : Type*} [Fintype E] [Fintype H] [DecidableEq V]
    (s : Finset ι) {N : Network V E H} {d : ι → H → ℝ} (f : ∀ i, RoutingFlow N (d i)) (e : E) :
    (flowFinsetSum s f).edgeLoad e ≤ ∑ i ∈ s, (f i).edgeLoad e := by
  rw [flowFinsetSum, edgeLoad_flowCongr, RoutingFlow.edgeLoad_finsetSum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => one_mul _)

/-- Cut lower bound phrased with `(commSrc ∈ C) ≠ (commDst ∈ C)` and nonnegative demands. -/
theorem cut_lower_bound_ne {V E H : Type*} [Fintype E] [Fintype H] [DecidableEq V]
    {N : Network V E H} {u : E → ℝ} {d : H → ℝ} (h : IsDynRoutable N u d)
    (hd : ∀ k, 0 ≤ d k) (C : Finset V) :
    (∑ k ∈ Finset.univ.filter fun k : H => (N.commSrc k ∈ C) ≠ (N.commDst k ∈ C), d k) ≤
      ∑ e ∈ Finset.univ.filter fun e : E => (N.edgeSrc e ∈ C) ≠ (N.edgeDst e ∈ C), u e := by
  have hiff : ∀ a b : Prop, (a ≠ b) ↔ (a ↔ ¬b) := fun a b => by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  have h1 : (∑ k ∈ Finset.univ.filter fun k : H => (N.commSrc k ∈ C) ≠ (N.commDst k ∈ C), d k) =
      ∑ k : H with (N.commSrc k ∈ C ↔ N.commDst k ∉ C), |d k| := by
    refine Finset.sum_congr (by ext k; simp [hiff]) fun k _ => (abs_of_nonneg (hd k)).symm
  have h2 : (∑ e ∈ Finset.univ.filter fun e : E => (N.edgeSrc e ∈ C) ≠ (N.edgeDst e ∈ C), u e) =
      ∑ e : E with (N.edgeSrc e ∈ C ↔ N.edgeDst e ∉ C), u e := by
    refine Finset.sum_congr (by ext e; simp [hiff]) fun _ _ => rfl
  rw [h1, h2]
  exact h.cut_lower_bound C

end Papers.arxiv_2009_12291
