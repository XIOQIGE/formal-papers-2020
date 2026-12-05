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

public import Papers.arxiv_2009_12291.TwoPathGadgetDefs
public import Papers.arxiv_2009_12291.RecursiveGadget

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Two-Path-Restricted Well-Formedness, Theorem 5.1, and Corollary 5.1

Proves well-formedness, soundness (`val ≤ ρ → optCongestion ≤ 1`), completeness
(`val = 1 → optCongestion ≥ 2 / (1 + ρ)`), **Theorem 5.1**, and **Corollary 5.1** for the
two-path-restricted gadget `twoPathGadget`.
-/

public section

namespace Papers.arxiv_2009_12291

open Finset PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem list_getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [list_getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem twoPathGadgetOfCompact_edges_length (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).network.edges.length = 1 + 5 * F.clauses.length := by
  simp [twoPathGadgetOfCompact_network_edges, List.length_flatMap]
  ring

private theorem twoPathGadgetOfCompact_commodities_length (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).network.commodities.length = 4 * F.clauses.length := by
  simp [twoPathGadgetOfCompact_network_commodities, List.length_flatMap]
  ring

private theorem twoPathGadgetOfCompact_paths_length (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).paths.length = 4 * F.clauses.length := by
  simp [twoPathGadgetOfCompact_paths, List.length_flatMap]
  ring

private theorem twoPathGadgetOfCompact_capacities_length (F : Compact3CNF) :
    (twoPathGadgetOfCompact F).capacities.length = 1 + 5 * F.clauses.length := by
  simp [twoPathGadgetOfCompact_capacities, List.length_flatMap]
  ring

private theorem twoPathGadget_capSet_nonempty (F : Compact3CNF)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars) :
    (twoPathGadgetOfCompact F).capSet.Nonempty := by
  set m := F.clauses.length
  set r := F.numVars
  set inst := twoPathGadgetOfCompact F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hP : inst.paths.length = 4 * m := twoPathGadgetOfCompact_paths_length F
  rw [EncodedTwoPathCongestionInstance.capSet_eq]
  -- Constant reservation `u e = 12 * m + 1` routes every `d ∈ demandSet` on path 0!
  refine ⟨fun _ => (12 * m : ℝ) + 1, mem_pathCapSet_iff.mpr ⟨fun _ => by positivity,
    fun d hd => ?_⟩⟩
  have hd_nn : ∀ h, 0 ≤ d h :=
    ((EncodedPolytope.mem_demandSetAt_iff _ _ _).mp
      (EncodedTwoPathCongestionInstance.demandSet_eq inst ▸ hd)).1
  have hd_le1 : ∀ h, d h ≤ 1 := by
    obtain ⟨ξ, hξ0, hξ1, hd0, hdl⟩ := (twoPath_demandSet_iff hvalid d).mp hd
    intro h
    have h4 : h.1 < 4 * m := hH ▸ h.2
    have hi : h.1 / 4 < m := by omega
    have hle1 : ∀ k : Fin (2 * r), ξ k ≤ 1 := fun k => by
      by_cases hkr : k.1 < r
      · linarith [hξ1 ⟨k.1, hkr⟩, hξ0 ⟨r + k.1, by omega⟩]
      · have hk_eq : (⟨F.numVars + (k.1 - r), by dsimp only [r]; omega⟩ : Fin (2 * F.numVars)) =
            k := Fin.ext (by dsimp only [r]; omega)
        have h1 := hξ1 ⟨k.1 - r, by dsimp only [r]; omega⟩
        have h2 := hξ0 ⟨k.1 - r, by dsimp only [r]; omega⟩
        rw [hk_eq] at h1
        linarith
    have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
    rcases hmod with hm0 | hm1 | hm2 | hm3
    · have heq : h = ⟨4 * (h.1 / 4), by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hd0 ⟨h.1 / 4, hi⟩]
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 0, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 0; simp only [Fin.val_zero] at h'
      rw [heq, h']; exact hle1 _
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 1, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 1; simp only [Fin.val_one] at h'
      rw [heq, h']; exact hle1 _
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 2, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 2; simp only [Fin.val_two] at h'
      rw [heq, h']; exact hle1 _
  have hplen_pos : ∀ h : Fin inst.network.commodities.length,
      0 < (decodePathSystem inst.network inst.paths h).length := by
    intro h
    have h4 : h.1 < 4 * m := hH ▸ h.2
    have hPh : h.1 < inst.paths.length := by rw [hP, ← hH]; exact h.2
    have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun i => [ [[(1 + 5 * i, false), (1 + 5 * i + 1, false), (1 + 5 * i + 2, false)],
                   [(1 + 5 * i + 3, false), (0, false), (1 + 5 * i + 4, false)]],
                  [[(1 + 5 * i, false)]], [[(1 + 5 * i + 1, false)]],
                  [[(1 + 5 * i + 2, false)]] ]) 4 (by omega) (fun _ _ => rfl)
      (show h.1 < _ by
        rw [show ((List.range m).flatMap _) = inst.paths from
          (twoPathGadgetOfCompact_paths F).symm]; exact hPh)
    dsimp only [m] at heq
    rw [decodePathSystem_eq_map, list_getD_eq_getElem _ _ hPh, List.length_map]
    simp only [inst, twoPathGadgetOfCompact_paths, heq, List.getElem_range]
    rcases hmod with hm | hm | hm | hm <;> simp [hm]
  have hplen_le3 : ∀ (h : Fin inst.network.commodities.length)
      (p : Fin (decodePathSystem inst.network inst.paths h).length),
      ((decodePathSystem inst.network inst.paths h)[p]).length ≤ 3 := by
    intro h p
    have h4 : h.1 < 4 * m := hH ▸ h.2
    have hPh : h.1 < inst.paths.length := by rw [hP, ← hH]; exact h.2
    have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun i => [ [[(1 + 5 * i, false), (1 + 5 * i + 1, false), (1 + 5 * i + 2, false)],
                   [(1 + 5 * i + 3, false), (0, false), (1 + 5 * i + 4, false)]],
                  [[(1 + 5 * i, false)]], [[(1 + 5 * i + 1, false)]],
                  [[(1 + 5 * i + 2, false)]] ]) 4 (by omega) (fun _ _ => rfl)
      (show h.1 < _ by
        rw [show ((List.range m).flatMap _) = inst.paths from
          (twoPathGadgetOfCompact_paths F).symm]; exact hPh)
    dsimp only [m] at heq
    have hmem : (decodePathSystem inst.network inst.paths h)[p] ∈
        (inst.paths[h.1]'hPh).map (decodeOrientedPath inst.network.edges.length) := by
      rw [← list_getD_eq_getElem _ _ hPh, ← decodePathSystem_eq_map]
      exact List.getElem_mem p.2
    rw [List.mem_map] at hmem
    obtain ⟨rawP, hrawP, hdec⟩ := hmem
    rw [← hdec]
    refine (decodeOrientedPath_length_le _ _).trans ?_
    simp only [inst, twoPathGadgetOfCompact_paths, heq, List.getElem_range] at hrawP
    rcases hmod with hm0 | hm1 | hm2 | hm3
    · simp only [hm0, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hrawP
      rcases hrawP with rfl | rfl <;> simp
    · simp only [hm1, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hrawP
      subst hrawP; simp
    · simp only [hm2, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hrawP
      subst hrawP; simp
    · simp only [hm3, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hrawP
      subst hrawP; simp
  rw [isPathRoutable_iff]
  refine ⟨fun h p => if p.1 = 0 then d h else 0,
    fun h p => by
      dsimp only
      split_ifs
      · exact hd_nn h
      · exact le_rfl,
    fun h => by
      rw [Finset.sum_eq_single ⟨0, hplen_pos h⟩]
      · simp
      · intro p _ hne; have : p.1 ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this]
      · intro hm'; exact (hm' (Finset.mem_univ _)).elim,
    fun e => ?_⟩
  calc ∑ h : Fin inst.network.commodities.length,
        ∑ p : Fin (decodePathSystem inst.network inst.paths h).length,
          (if p.1 = 0 then d h else 0) *
            (pathEdgeCount ((decodePathSystem inst.network inst.paths h)[p]) e : ℝ)
      ≤ ∑ h : Fin inst.network.commodities.length, (3 : ℝ) := by
        refine Finset.sum_le_sum fun h _ => ?_
        let hp0 : Fin (decodePathSystem inst.network inst.paths h).length := ⟨0, hplen_pos h⟩
        rw [Finset.sum_eq_single hp0]
        · simp only [hp0, ↓reduceIte]
          have hcnt : (pathEdgeCount ((decodePathSystem inst.network inst.paths h)[hp0]) e : ℝ) ≤
              3 := by
            exact_mod_cast (pathEdgeCount_le_length _ _).trans (hplen_le3 h hp0)
          calc d h * (pathEdgeCount _ e : ℝ) ≤ 1 * 3 :=
                mul_le_mul (hd_le1 h) hcnt (Nat.cast_nonneg _) zero_le_one
            _ = 3 := one_mul 3
        · intro p _ hne; have : p.1 ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    _ = (4 * m : ℝ) * 3 := by simp [hH]
    _ ≤ (12 * m : ℝ) + 1 := by linarith

/-- Well-formedness of `twoPathGadget φ` for every exact-3-CNF `φ`. -/
theorem twoPathGadget_wellFormed {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (twoPathGadget φ).WellFormed := by
  rw [twoPathGadget_eq]
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hvalid := hFp.2.2.1
  set m := F.clauses.length
  set r := F.numVars
  set inst := twoPathGadgetOfCompact F
  have hE : inst.network.edges.length = 1 + 5 * m := twoPathGadgetOfCompact_edges_length F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hP : inst.paths.length = 4 * m := twoPathGadgetOfCompact_paths_length F
  have hC : inst.capacities.length = 1 + 5 * m := twoPathGadgetOfCompact_capacities_length F
  -- Helper: `inst.network.edges[1 + 5*i + k]` equals the `k`-th edge of clause `i`.
  have hcap_pos : ∀ q ∈ inst.capacities, 0 < q := by
    intro q hq
    simp only [inst, twoPathGadgetOfCompact_capacities, List.mem_cons, List.mem_flatMap,
      List.mem_range] at hq
    rcases hq with rfl | ⟨_, _, hq⟩
    · have h1 : (0 : ℚ) < 1 - pcpGapRat := one_sub_pcpGapRat_pos
      have h2 : (0 : ℚ) < (m : ℚ) := by positivity
      exact mul_pos h2 h1
    · simp only [List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hvalid_ep : inst.network.ValidEndpoints := by
    rw [EncodedNetwork.validEndpoints_iff]
    constructor
    · intro e he
      simp only [inst, twoPathGadgetOfCompact_network_edges, List.mem_cons, List.mem_flatMap,
        List.mem_range] at he
      rcases he with rfl | ⟨i, hi, he⟩
      · simp only [inst, twoPathGadgetOfCompact_network_numVertices]; omega
      · simp only [List.not_mem_nil, or_false] at he
        simp only [inst, twoPathGadgetOfCompact_network_numVertices]
        rcases he with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro h hh
      simp only [inst, twoPathGadgetOfCompact_network_commodities, List.mem_flatMap,
        List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hh
      simp only [inst, twoPathGadgetOfCompact_network_numVertices]
      obtain ⟨i, hi, rfl | rfl | rfl | rfl⟩ := hh <;> omega
  have hvalid_paths : ValidEncodedPaths inst.network inst.paths 2 := by
    rw [validEncodedPaths_iff, validPathSystem_iff]
    refine ⟨by rw [hP, hH], ?_, ?_, ?_⟩
    · intro ps hps
      simp only [inst, twoPathGadgetOfCompact_paths, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hps
      obtain ⟨i, _, rfl | rfl | rfl | rfl⟩ := hps <;> simp
    · intro ps hps P hP' eb heb
      rw [hE]
      simp only [inst, twoPathGadgetOfCompact_paths, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hps
      obtain ⟨i, hi, rfl | rfl | rfl | rfl⟩ := hps
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
        rcases hP' with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
          rcases heb with rfl | rfl | rfl <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
          rcases heb with rfl | rfl | rfl <;> omega
      · simp only [List.mem_singleton] at hP'
        subst hP'; simp only [List.mem_singleton] at heb; subst heb; omega
      · simp only [List.mem_singleton] at hP'
        subst hP'; simp only [List.mem_singleton] at heb; subst heb; omega
      · simp only [List.mem_singleton] at hP'
        subst hP'; simp only [List.mem_singleton] at heb; subst heb; omega
    · intro h P hP'
      -- Verify each decoded path connects `commSrc h` to `commDst h`!
      have h4 : h.1 < 4 * m := hH ▸ h.2
      set i := h.1 / 4
      have hi : i < m := by omega
      have hedge_get : ∀ (i₀ : ℕ) (hi₀ : i₀ < m) (k : ℕ) (hk : k < 5),
          inst.network.edges[1 + 5 * i₀ + k]'(by rw [hE]; omega) =
          ([(2 + 4 * i₀, 2 + 4 * i₀ + 1), (2 + 4 * i₀ + 1, 2 + 4 * i₀ + 2),
            (2 + 4 * i₀ + 2, 2 + 4 * i₀ + 3), (2 + 4 * i₀, 0), (1, 2 + 4 * i₀ +
              3)] : List (ℕ × ℕ))[k]'hk := by
        intro i₀ hi₀ k hk
        have hlt : 5 * i₀ + k < ((List.range m).flatMap fun i =>
            [(2 + 4 * i, 2 + 4 * i + 1), (2 + 4 * i + 1, 2 + 4 * i + 2),
             (2 + 4 * i + 2, 2 + 4 * i + 3), (2 + 4 * i, 0), (1, 2 + 4 * i + 3)]).length := by
          simp [List.length_flatMap]; omega
        obtain ⟨hi', hj', heq⟩ := getElem_flatMap_const_len (List.range m)
          (fun i => [(2 + 4 * i, 2 + 4 * i + 1), (2 + 4 * i + 1, 2 + 4 * i + 2),
             (2 + 4 * i + 2, 2 + 4 * i + 3), (2 + 4 * i, 0), (1, 2 + 4 * i + 3)]) 5 (by omega)
          (fun _ _ => rfl) hlt
        dsimp only [m] at heq
        simp only [inst, twoPathGadgetOfCompact_network_edges,
          show 1 + 5 * i₀ + k = (5 * i₀ + k) + 1 by omega, List.getElem_cons_succ, heq,
          List.getElem_range, show (5 * i₀ + k) / 5 = i₀ by omega,
          show (5 * i₀ + k) % 5 = k by omega]
      have hedge_get0 : ∀ (i₀ : ℕ) (hi₀ : i₀ < m),
          inst.network.edges[1 + 5 * i₀]'(by rw [hE]; omega) = (2 + 4 * i₀, 2 + 4 * i₀ + 1) :=
        fun i₀ hi₀ => hedge_get i₀ hi₀ 0 (by omega)
      have hcomm_get : ∀ (i₀ : ℕ) (hi₀ : i₀ < m) (k : ℕ) (hk : k < 4),
          inst.network.commodities[4 * i₀ + k]'(by rw [hH]; omega) =
          ([(2 + 4 * i₀, 2 + 4 * i₀ + 3), (2 + 4 * i₀, 2 + 4 * i₀ + 1),
            (2 + 4 * i₀ + 1, 2 + 4 * i₀ + 2), (2 + 4 * i₀ + 2, 2 + 4 * i₀ +
              3)] : List (ℕ × ℕ))[k]'hk := by
        intro i₀ hi₀ k hk
        have hlt : 4 * i₀ + k < ((List.range m).flatMap fun i =>
            [(2 + 4 * i, 2 + 4 * i + 3), (2 + 4 * i, 2 + 4 * i + 1),
             (2 + 4 * i + 1, 2 + 4 * i + 2), (2 + 4 * i + 2, 2 + 4 * i + 3)]).length := by
          simp [List.length_flatMap]; omega
        obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
          (fun i => [(2 + 4 * i, 2 + 4 * i + 3), (2 + 4 * i, 2 + 4 * i + 1),
            (2 + 4 * i + 1, 2 + 4 * i + 2), (2 + 4 * i + 2, 2 + 4 * i + 3)]) 4 (by omega)
          (fun _ _ => rfl) hlt
        dsimp only [m] at heq
        simp only [inst, twoPathGadgetOfCompact_network_commodities, heq, List.getElem_range,
          show (4 * i₀ + k) / 4 = i₀ by omega, show (4 * i₀ + k) % 4 = k by omega]
      have hpath_get : ∀ (i₀ : ℕ) (hi₀ : i₀ < m) (k : ℕ) (hk : k < 4),
          inst.paths[4 * i₀ + k]'(by rw [hP]; omega) =
          ([ [[(1 + 5 * i₀, false), (1 + 5 * i₀ + 1, false), (1 + 5 * i₀ + 2, false)],
              [(1 + 5 * i₀ + 3, false), (0, false), (1 + 5 * i₀ + 4, false)]],
             [[(1 + 5 * i₀, false)]], [[(1 + 5 * i₀ + 1, false)]], [[(1 + 5 * i₀ + 2, false)]] ] :
            List (List (List (ℕ × Bool))))[k]'hk := by
        intro i₀ hi₀ k hk
        have hlt : 4 * i₀ + k < ((List.range m).flatMap fun i =>
            [ [[(1 + 5 * i, false), (1 + 5 * i + 1, false), (1 + 5 * i + 2, false)],
               [(1 + 5 * i + 3, false), (0, false), (1 + 5 * i + 4, false)]],
              [[(1 + 5 * i, false)]], [[(1 + 5 * i + 1, false)]],
              [[(1 + 5 * i + 2, false)]] ]).length := by
          simp [List.length_flatMap]; omega
        obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m) _ 4 (by omega)
          (fun _ _ => rfl) hlt
        dsimp only [m] at heq
        simp only [inst, twoPathGadgetOfCompact_paths, heq, List.getElem_range,
          show (4 * i₀ + k) / 4 = i₀ by omega, show (4 * i₀ + k) % 4 = k by omega]
      have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
      have hPh : h.1 < inst.paths.length := by rw [hP, ← hH]; exact h.2
      simp only [decodePathSystem_eq_map, list_getD_eq_getElem _ _ hPh, List.mem_map] at hP'
      obtain ⟨rawP, hrawP, rfl⟩ := hP'
      simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst]
      rcases hmod with hm0 | hm1 | hm2 | hm3
      · have hpe : inst.paths[h.1]'hPh = inst.paths[4 * i + 0]'(by rw [hP]; omega) := by
          congr 1; omega
        have hce : inst.network.commodities[h.1]'h.2 =
            inst.network.commodities[4 * i + 0]'(by rw [hH]; omega) := by
          congr 1; omega
        rw [hpe, hpath_get i hi 0 (by omega)] at hrawP
        rw [hce, hcomm_get i hi 0 (by omega)]
        simp only [List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hrawP ⊢
        rcases hrawP with rfl | rfl
        · simp only [decodeOrientedPath_cons, decodeOrientedPath_nil,
            show 1 + 5 * i < inst.network.edges.length by rw [hE]; omega,
            show 1 + 5 * i + 1 < inst.network.edges.length by rw [hE]; omega,
            show 1 + 5 * i + 2 < inst.network.edges.length by rw [hE]; omega, ↓reduceDIte,
            orientedPathConnects_cons, orientedPathConnects_nil,
            EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
            Bool.false_eq_true, ↓reduceIte, hedge_get0 i hi,
            hedge_get i hi 1 (by omega), hedge_get i hi 2 (by omega)]
          simp
        · simp only [decodeOrientedPath_cons, decodeOrientedPath_nil,
            show 1 + 5 * i + 3 < inst.network.edges.length by rw [hE]; omega,
            show 0 < inst.network.edges.length by rw [hE]; omega,
            show 1 + 5 * i + 4 < inst.network.edges.length by rw [hE]; omega, ↓reduceDIte,
            orientedPathConnects_cons, orientedPathConnects_nil,
            EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
            Bool.false_eq_true, ↓reduceIte, hedge_get i hi 3 (by omega),
            hedge_get i hi 4 (by omega)]
          simp [inst, twoPathGadgetOfCompact_network_edges]
      · have hpe : inst.paths[h.1]'hPh = inst.paths[4 * i + 1]'(by rw [hP]; omega) := by
          congr 1; omega
        have hce : inst.network.commodities[h.1]'h.2 =
            inst.network.commodities[4 * i + 1]'(by rw [hH]; omega) := by
          congr 1; omega
        rw [hpe, hpath_get i hi 1 (by omega)] at hrawP
        rw [hce, hcomm_get i hi 1 (by omega)]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hrawP; subst hrawP
        simp [decodeOrientedPath_cons, decodeOrientedPath_nil,
          show 1 + 5 * i < inst.network.edges.length by rw [hE]; omega,
          orientedPathConnects_cons, orientedPathConnects_nil,
          EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
          hedge_get0 i hi]
      · have hpe : inst.paths[h.1]'hPh = inst.paths[4 * i + 2]'(by rw [hP]; omega) := by
          congr 1; omega
        have hce : inst.network.commodities[h.1]'h.2 =
            inst.network.commodities[4 * i + 2]'(by rw [hH]; omega) := by
          congr 1; omega
        rw [hpe, hpath_get i hi 2 (by omega)] at hrawP
        rw [hce, hcomm_get i hi 2 (by omega)]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hrawP; subst hrawP
        simp [decodeOrientedPath_cons, decodeOrientedPath_nil,
          show 1 + 5 * i + 1 < inst.network.edges.length by rw [hE]; omega,
          orientedPathConnects_cons, orientedPathConnects_nil,
          EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
          hedge_get i hi 1 (by omega)]
      · have hpe : inst.paths[h.1]'hPh = inst.paths[4 * i + 3]'(by rw [hP]; omega) := by
          congr 1; omega
        have hce : inst.network.commodities[h.1]'h.2 =
            inst.network.commodities[4 * i + 3]'(by rw [hH]; omega) := by
          congr 1; omega
        rw [hpe, hpath_get i hi 3 (by omega)] at hrawP
        rw [hce, hcomm_get i hi 3 (by omega)]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hrawP; subst hrawP
        simp [decodeOrientedPath_cons, decodeOrientedPath_nil,
          show 1 + 5 * i + 2 < inst.network.edges.length by rw [hE]; omega,
          orientedPathConnects_cons, orientedPathConnects_nil,
          EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
          hedge_get i hi 2 (by omega)]
  have hd_ne : inst.demandSet.Nonempty := by
    let d0 : Fin inst.network.commodities.length → ℝ := fun h =>
      if h.1 % 4 = 0 then 1 else if (h.1 % 4) = 1 then
        if (F.clauses.getD (h.1 / 4) ((0, true), (0, true), (0, true))).1.2 then 1 else 0
      else if (h.1 % 4) = 2 then
        if (F.clauses.getD (h.1 / 4) ((0, true), (0, true), (0, true))).2.1.2 then 1 else 0
      else
        if (F.clauses.getD (h.1 / 4) ((0, true), (0, true), (0, true))).2.2.2 then 1 else 0
    refine ⟨d0, (twoPath_demandSet_iff hvalid d0).mpr ?_⟩
    refine ⟨fun k => if k.1 < r then 1 else 0, fun _ => by dsimp only; split_ifs <;> norm_num,
      fun k => by
        dsimp only [r, F]
        simp only [k.2, ↓reduceIte,
          show ¬((compact3CNFOfCNF φ).numVars + k.1 < (compact3CNFOfCNF φ).numVars) by omega,
          add_zero],
      fun i => by simp [d0], fun i j => ?_⟩
    have hv := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2) j.1 j.2
    have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
    rcases hj with hj0 | hj1 | hj2
    · simp only [hj0, clauseLit_zero] at hv
      dsimp only [r, F] at hv ⊢
      simp only [d0, hj0, clauseLit_zero, show (4 * i.1 + 1 + 0) / 4 = i.1 by omega,
        show (4 * i.1 + 1 + 0) % 4 = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      cases ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).1.2
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show ¬((compact3CNFOfCNF φ).numVars +
            ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).1.1 <
            (compact3CNFOfCNF φ).numVars) by omega]
      · simp only [↓reduceIte, hv]
    · simp only [hj1, clauseLit_one] at hv
      dsimp only [r, F] at hv ⊢
      simp only [d0, hj1, clauseLit_one, show (4 * i.1 + 1 + 1) / 4 = i.1 by omega,
        show (4 * i.1 + 1 + 1) % 4 = 2 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      cases ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).2.1.2
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show ¬((compact3CNFOfCNF φ).numVars +
            ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).2.1.1 <
            (compact3CNFOfCNF φ).numVars) by omega]
      · simp only [↓reduceIte, hv]
    · simp only [hj2, clauseLit_two] at hv
      dsimp only [r, F] at hv ⊢
      simp only [d0, hj2, clauseLit_two, show (4 * i.1 + 1 + 2) / 4 = i.1 by omega,
        show (4 * i.1 + 1 + 2) % 4 = 3 by omega, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      cases ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).2.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show ¬((compact3CNFOfCNF φ).numVars +
            ((compact3CNFOfCNF φ).clauses.getD i.1 ((0, true), (0, true), (0, true))).2.2.1 <
            (compact3CNFOfCNF φ).numVars) by omega]
      · simp only [↓reduceIte, hv]
  have hd_bdd : Bornology.IsBounded inst.demandSet := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin inst.network.commodities.length → ℝ)]
    refine ⟨1, fun d hd => ?_⟩
    obtain ⟨ξ, hξ0, hξ1, hd0, hdl⟩ := (twoPath_demandSet_iff hvalid d).mp hd
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro h
    have h4 : h.1 < 4 * m := hH ▸ h.2
    have hi : h.1 / 4 < m := by omega
    have hle1 : ∀ k : Fin (2 * r), ξ k ≤ 1 := fun k => by
      dsimp only [r, F] at k ⊢
      by_cases hkr : k.1 < (compact3CNFOfCNF φ).numVars
      · linarith [hξ1 ⟨k.1, hkr⟩, hξ0 ⟨(compact3CNFOfCNF φ).numVars + k.1, by omega⟩]
      · have hk_eq : (⟨(compact3CNFOfCNF φ).numVars + (k.1 - (compact3CNFOfCNF φ).numVars),
            by omega⟩ : Fin (2 * (compact3CNFOfCNF φ).numVars)) = k := Fin.ext (by dsimp; omega)
        have h1 := hξ1 ⟨k.1 - (compact3CNFOfCNF φ).numVars, by omega⟩
        have h2 := hξ0 ⟨k.1 - (compact3CNFOfCNF φ).numVars, by omega⟩
        rw [hk_eq] at h1
        linarith
    have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
    rcases hmod with hm0 | hm1 | hm2 | hm3
    · have heq : h = ⟨4 * (h.1 / 4), by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hd0 ⟨h.1 / 4, hi⟩]; simp
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 0, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 0; simp only [Fin.val_zero] at h'
      rw [heq, h', Real.norm_eq_abs, abs_of_nonneg (hξ0 _)]; exact hle1 _
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 1, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 1; simp only [Fin.val_one] at h'
      rw [heq, h', Real.norm_eq_abs, abs_of_nonneg (hξ0 _)]; exact hle1 _
    · have heq : h = ⟨4 * (h.1 / 4) + 1 + 2, by have := hH; omega⟩ := Fin.ext (by dsimp; omega)
      have h' := hdl ⟨h.1 / 4, hi⟩ 2; simp only [Fin.val_two] at h'
      rw [heq, h', Real.norm_eq_abs, abs_of_nonneg (hξ0 _)]; exact hle1 _
  have hcap_ne : inst.capSet.Nonempty := twoPathGadget_capSet_nonempty F hvalid
  exact (EncodedTwoPathCongestionInstance.wellFormed_iff inst).mpr
    ⟨hvalid_ep, by rw [hE]; omega, hC.trans hE.symm, hcap_pos, hvalid_paths,
      by rw [twoPathGadgetOfCompact_polytope_numDemands, hH], hd_ne, hd_bdd, hcap_ne⟩

/-! ### 4. Soundness (`val ≤ ρ → optCongestion ≤ 1`) and completeness (`val = 1 →
  optCongestion ≥ 2/(1+ρ)`) -/

private theorem twoPathGadgetOfCompact_capacityVec (F : Compact3CNF) :
    let m := F.clauses.length
    let inst := twoPathGadgetOfCompact F
    have hE : inst.network.edges.length = 1 + 5 * m := twoPathGadgetOfCompact_edges_length F
    inst.capacityVec ⟨0, by rw [hE]; omega⟩ = (m : ℝ) * pcpSoundness ∧
      ∀ e : Fin inst.network.edges.length, e.1 ≠ 0 → inst.capacityVec e = 1 := by
  intro m inst hE
  have hC : inst.capacities.length = 1 + 5 * m := twoPathGadgetOfCompact_capacities_length F
  constructor
  · rw [EncodedTwoPathCongestionInstance.capacityVec_eq_getD,
      list_getD_eq_getElem _ _ (by rw [hC]; omega)]
    simp only [inst, twoPathGadgetOfCompact_capacities, List.getElem_cons_zero,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one, pcpGapRat_cast]
    ring
  · intro e he0
    have he2 : e.1 < 1 + 5 * m := lt_of_lt_of_eq e.2 hE
    have hlt : e.1 - 1 < ((List.range m).flatMap fun _ => ([1, 1, 1, 1, 1] : List ℚ)).length := by
      simp [List.length_flatMap]; omega
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun _ => ([1, 1, 1, 1, 1] : List ℚ)) 5 (by omega) (fun _ _ => rfl) hlt
    have hCe : e.1 < inst.capacities.length := by rw [hC, ← hE]; exact e.2
    rw [EncodedTwoPathCongestionInstance.capacityVec_eq_getD, list_getD_eq_getElem _ _ hCe]
    have hstep : ∀ (n : ℕ) (hn : n + 1 < inst.capacities.length)
        (hn' : n < ((List.range m).flatMap fun _ => ([1, 1, 1, 1, 1] : List ℚ)).length),
        inst.capacities[n + 1]'hn =
          ((List.range m).flatMap fun _ => ([1, 1, 1, 1, 1] : List ℚ))[n]'hn' := fun n hn hn' => by
      dsimp only [m]
      simp only [inst, twoPathGadgetOfCompact_capacities, List.getElem_cons_succ]
    have hcons : inst.capacities[e.1]'hCe =
        ((List.range m).flatMap fun _ => ([1, 1, 1, 1, 1] : List ℚ))[e.1 - 1]'hlt := by
      calc inst.capacities[e.1]'hCe
          = inst.capacities[(e.1 - 1) + 1]'(by omega) := by congr 1; omega
        _ = ((List.range m).flatMap fun _ => ([1, 1, 1, 1, 1] : List ℚ))[e.1 - 1]'hlt :=
            hstep (e.1 - 1) (by omega) hlt
    rw [hcons, heq]
    have hmod : (e.1 - 1) % 5 = 0 ∨ (e.1 - 1) % 5 = 1 ∨ (e.1 - 1) % 5 = 2 ∨
        (e.1 - 1) % 5 = 3 ∨ (e.1 - 1) % 5 = 4 := by omega
    rcases hmod with hm | hm | hm | hm | hm <;> simp [hm]

private theorem fin_sum_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ q : Fin n, f q) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr hn) f (fun q : Fin 2 => f ⟨q.1, by omega⟩) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl

private theorem fin_sum_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∑ q : Fin n, f q) = f ⟨0, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr hn) f (fun q : Fin 1 => f ⟨q.1, by omega⟩) (fun _ => rfl),
    Fin.sum_univ_one]
  rfl

private theorem sum_fin_four_mul {m H : ℕ} (hH : H = 4 * m) (f : Fin H → ℝ) :
    (∑ h : Fin H, f h) = ∑ i : Fin m, ∑ k : Fin 4, f ⟨4 * i.1 + k.1, by omega⟩ := by
  rw [← Fintype.sum_prod_type (fun ik : Fin m × Fin 4 => f ⟨4 * ik.1.1 + ik.2.1, by omega⟩)]
  exact Finset.sum_nbij'
    (fun h : Fin H => (⟨h.1 / 4, by omega⟩, ⟨h.1 % 4, Nat.mod_lt _ (by omega)⟩))
    (fun ik : Fin m × Fin 4 => ⟨4 * ik.1.1 + ik.2.1, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun h _ => by ext; dsimp; omega)
    (fun ik _ => by ext <;> dsimp <;> omega)
    (fun h _ => by
      have h_eq : (⟨4 * (h.1 / 4) + h.1 % 4, by omega⟩ : Fin H) = h := Fin.ext (by dsimp; omega)
      rw [h_eq])

private theorem twoPathGadget_pathEdgeCount (F : Compact3CNF)
    (e : Fin (twoPathGadgetOfCompact F).network.edges.length)
    (i : Fin F.clauses.length) (k : Fin 4)
    (q : Fin (decodePathSystem (twoPathGadgetOfCompact F).network
      (twoPathGadgetOfCompact F).paths
      ⟨4 * i.1 + k.1, by rw [twoPathGadgetOfCompact_commodities_length F]; omega⟩).length) :
    pathEdgeCount ((decodePathSystem (twoPathGadgetOfCompact F).network
      (twoPathGadgetOfCompact F).paths
      ⟨4 * i.1 + k.1, by rw [twoPathGadgetOfCompact_commodities_length F]; omega⟩)[q]) e =
    if k.1 = 0 then
      if q.1 = 0 then
        if e.1 = 1 + 5 * i.1 ∨ e.1 = 1 + 5 * i.1 + 1 ∨ e.1 = 1 + 5 * i.1 + 2 then 1 else 0
      else
        if e.1 = 1 + 5 * i.1 + 3 ∨ e.1 = 0 ∨ e.1 = 1 + 5 * i.1 + 4 then 1 else 0
    else if e.1 = 1 + 5 * i.1 + (k.1 - 1) then 1 else 0 := by
  let m := F.clauses.length
  let inst := twoPathGadgetOfCompact F
  have hE : inst.network.edges.length = 1 + 5 * m := twoPathGadgetOfCompact_edges_length F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hP : inst.paths.length = 4 * m := twoPathGadgetOfCompact_paths_length F
  have hPh : 4 * i.1 + k.1 < inst.paths.length := by rw [hP]; omega
  obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
    (fun t => [ [[(1 + 5 * t, false), (1 + 5 * t + 1, false), (1 + 5 * t + 2, false)],
                 [(1 + 5 * t + 3, false), (0, false), (1 + 5 * t + 4, false)]],
                [[(1 + 5 * t, false)]], [[(1 + 5 * t + 1, false)]],
                [[(1 + 5 * t + 2, false)]] ]) 4 (by omega) (fun _ _ => rfl)
    (show 4 * i.1 + k.1 < _ by rw [← twoPathGadgetOfCompact_paths]; exact hPh)
  have hqk : q.1 < (inst.paths[4 * i.1 + k.1]'hPh).length := by
    have h1 : q.1 < ((inst.paths.getD (4 * i.1 + k.1) []).map
        (decodeOrientedPath inst.network.edges.length)).length := by
      simpa only [decodePathSystem_eq_map] using q.2
    rwa [List.length_map, list_getD_eq_getElem _ _ hPh] at h1
  have hget : (decodePathSystem inst.network inst.paths
      ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q] =
      decodeOrientedPath inst.network.edges.length
        ((inst.paths[4 * i.1 + k.1]'hPh)[q.1]'hqk) := by
    simp only [Fin.getElem_fin, decodePathSystem_eq_map, list_getD_eq_getElem _ _ hPh,
      List.getElem_map]
  rw [hget]
  have hraw : inst.paths[4 * i.1 + k.1]'hPh =
      ([ [[(1 + 5 * i.1, false), (1 + 5 * i.1 + 1, false), (1 + 5 * i.1 + 2, false)],
          [(1 + 5 * i.1 + 3, false), (0, false), (1 + 5 * i.1 + 4, false)]],
         [[(1 + 5 * i.1, false)]], [[(1 + 5 * i.1 + 1, false)]],
         [[(1 + 5 * i.1 + 2, false)]] ] : List (List (List (ℕ × Bool))))[k.1]'k.2 := by
    simp only [inst, m, twoPathGadgetOfCompact_paths, heq, List.getElem_range,
      show (4 * i.1 + k.1) / 4 = i.1 by omega, show (4 * i.1 + k.1) % 4 = k.1 by omega]
  have hqk' : q.1 < (([ [[(1 + 5 * i.1, false), (1 + 5 * i.1 + 1, false), (1 + 5 * i.1 + 2, false)],
        [(1 + 5 * i.1 + 3, false), (0, false), (1 + 5 * i.1 + 4, false)]],
       [[(1 + 5 * i.1, false)]], [[(1 + 5 * i.1 + 1, false)]],
       [[(1 + 5 * i.1 + 2, false)]] ] : List (List (List (ℕ × Bool))))[k.1]'k.2).length :=
    hraw ▸ hqk
  have hraw_q : (inst.paths[4 * i.1 + k.1]'hPh)[q.1]'hqk =
      (([ [[(1 + 5 * i.1, false), (1 + 5 * i.1 + 1, false), (1 + 5 * i.1 + 2, false)],
          [(1 + 5 * i.1 + 3, false), (0, false), (1 + 5 * i.1 + 4, false)]],
         [[(1 + 5 * i.1, false)]], [[(1 + 5 * i.1 + 1, false)]],
         [[(1 + 5 * i.1 + 2, false)]] ] : List (List (List (ℕ × Bool))))[k.1]'k.2)[q.1]'hqk' := by
    congr 1
  rw [hraw_q]
  have hb0 : 1 + 5 * i.1 < inst.network.edges.length := by rw [hE]; omega
  have hb1 : 1 + 5 * i.1 + 1 < inst.network.edges.length := by rw [hE]; omega
  have hb2 : 1 + 5 * i.1 + 2 < inst.network.edges.length := by rw [hE]; omega
  have hb3 : 1 + 5 * i.1 + 3 < inst.network.edges.length := by rw [hE]; omega
  have hb4 : 1 + 5 * i.1 + 4 < inst.network.edges.length := by rw [hE]; omega
  have hbz : 0 < inst.network.edges.length := by rw [hE]; omega
  fin_cases k
  · simp only [Fin.zero_eta, Fin.val_zero, List.getElem_cons_zero, ↓reduceIte] at hqk' ⊢
    have hq01 : q.1 = 0 ∨ q.1 = 1 := by
      simp only [List.length_cons, List.length_nil] at hqk'; omega
    rcases hq01 with hq0 | hq1
    · simp only [hq0, List.getElem_cons_zero, decodeOrientedPath_cons, decodeOrientedPath_nil,
        hb0, hb1, hb2, ↓reduceDIte, pathEdgeCount_cons, pathEdgeCount_nil, Fin.ext_iff, ↓reduceIte]
      by_cases h1 : e.1 = 1 + 5 * i.1
      · simp only [h1, true_or, ↓reduceIte, show 1 + 5 * i.1 + 1 ≠ 1 + 5 * i.1 by omega,
          show 1 + 5 * i.1 + 2 ≠ 1 + 5 * i.1 by omega, add_zero]
      · by_cases h2 : e.1 = 1 + 5 * i.1 + 1
        · simp only [h2, true_or, or_true, ↓reduceIte, show 1 + 5 * i.1 ≠ 1 + 5 * i.1 + 1 by omega,
            show 1 + 5 * i.1 + 2 ≠ 1 + 5 * i.1 + 1 by omega, zero_add, add_zero]
        · by_cases h3' : e.1 = 1 + 5 * i.1 + 2
          · simp only [h3', or_true, ↓reduceIte, show 1 + 5 * i.1 ≠ 1 + 5 * i.1 + 2 by omega,
              show 1 + 5 * i.1 + 1 ≠ 1 + 5 * i.1 + 2 by omega, zero_add, add_zero]
          · simp only [h1, h2, h3', or_self, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3',
              add_zero]
    · simp only [hq1, List.getElem_cons_succ, List.getElem_cons_zero, decodeOrientedPath_cons,
        decodeOrientedPath_nil, hb3, hbz, hb4, ↓reduceDIte, pathEdgeCount_cons, pathEdgeCount_nil,
        Fin.ext_iff, show ¬(1 = 0) by omega, ↓reduceIte]
      by_cases h1 : e.1 = 1 + 5 * i.1 + 3
      · simp only [h1, true_or, ↓reduceIte, show (0 : ℕ) ≠ 1 + 5 * i.1 + 3 by omega,
          show 1 + 5 * i.1 + 4 ≠ 1 + 5 * i.1 + 3 by omega, add_zero]
      · by_cases h2 : e.1 = 0
        · simp only [h2, true_or, or_true, ↓reduceIte, show 1 + 5 * i.1 + 3 ≠ 0 by omega,
            show 1 + 5 * i.1 + 4 ≠ 0 by omega, zero_add, add_zero]
        · by_cases h3' : e.1 = 1 + 5 * i.1 + 4
          · simp only [h3', or_true, ↓reduceIte, show 1 + 5 * i.1 + 3 ≠ 1 + 5 * i.1 + 4 by omega,
              show (0 : ℕ) ≠ 1 + 5 * i.1 + 4 by omega, zero_add, add_zero]
          · simp only [h1, h2, h3', or_self, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3',
              add_zero]
  · simp only [Fin.mk_one, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
      show ¬((1 : ℕ) = 0) by omega, ↓reduceIte, Nat.sub_self, add_zero] at hqk' ⊢
    have hq0 : q.1 = 0 := by simp only [List.length_cons, List.length_nil] at hqk'; omega
    simp only [hq0, List.getElem_cons_zero, decodeOrientedPath_cons, decodeOrientedPath_nil,
      hb0, ↓reduceDIte, pathEdgeCount_cons, pathEdgeCount_nil, Fin.ext_iff]
    by_cases h1 : e.1 = 1 + 5 * i.1 <;> simp [h1, eq_comm]
  · simp only [Fin.reduceFinMk, Fin.val_two, List.getElem_cons_succ, List.getElem_cons_zero,
      show ¬((2 : ℕ) = 0) by omega, ↓reduceIte] at hqk' ⊢
    have hq0 : q.1 = 0 := by simp only [List.length_cons, List.length_nil] at hqk'; omega
    simp only [hq0, List.getElem_cons_zero, decodeOrientedPath_cons, decodeOrientedPath_nil,
      hb1, ↓reduceDIte, pathEdgeCount_cons, pathEdgeCount_nil, Fin.ext_iff]
    by_cases h1 : e.1 = 1 + 5 * i.1 + 1 <;> simp [h1, eq_comm]
  · simp only [Fin.reduceFinMk, List.getElem_cons_succ, List.getElem_cons_zero,
      show ¬((3 : ℕ) = 0) by omega, ↓reduceIte] at hqk' ⊢
    have hq0 : q.1 = 0 := by simp only [List.length_cons, List.length_nil] at hqk'; omega
    simp only [hq0, List.getElem_cons_zero, decodeOrientedPath_cons, decodeOrientedPath_nil,
      hb2, ↓reduceDIte, pathEdgeCount_cons, pathEdgeCount_nil, Fin.ext_iff]
    by_cases h1 : e.1 = 1 + 5 * i.1 + 2 <;> simp [h1, eq_comm]

private theorem twoPath_assign_routable (F : Compact3CNF)
    (hF_unsat : ∀ σ : ℕ → Bool, F.clauses.length ≤ pcpGapDen * F.countUnsat σ)
    (σ : Fin F.numVars → Bool) :
    IsPathRoutable (twoPathGadgetOfCompact F).network.toNatNetwork
      (decodePathSystem (twoPathGadgetOfCompact F).network (twoPathGadgetOfCompact F).paths)
      (twoPathGadgetOfCompact F).capacityVec
      (fun h =>
        if h.1 % 4 = 0 then 1
        else
          let i := h.1 / 4; let j := h.1 % 4 - 1
          let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
          if evalLit (fun k => if hk : k < F.numVars then σ ⟨k, hk⟩ else false) l then 1
          else 0) := by
  set m := F.clauses.length
  set inst := twoPathGadgetOfCompact F
  have hE : inst.network.edges.length = 1 + 5 * m := twoPathGadgetOfCompact_edges_length F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hP : inst.paths.length = 4 * m := twoPathGadgetOfCompact_paths_length F
  have hcap_get := twoPathGadgetOfCompact_capacityVec F
  let extAssign : ℕ → Bool := fun k => if hk : k < F.numVars then σ ⟨k, hk⟩ else false
  let dAssign : Fin inst.network.commodities.length → ℝ := fun h =>
    if h.1 % 4 = 0 then 1
    else
      let i := h.1 / 4; let j := h.1 % 4 - 1
      let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
      if evalLit extAssign l then 1 else 0
  let w : (h : Fin inst.network.commodities.length) →
      Fin (decodePathSystem inst.network inst.paths h).length → ℝ := fun h q =>
    if h.1 % 4 = 0 then
      let cl := F.clauses.getD (h.1 / 4) ((0, true), (0, true), (0, true))
      if evalClause3 extAssign cl then (if q.1 = 1 then 1 else 0)
      else (if q.1 = 0 then 1 else 0)
    else dAssign h
  have hplen : ∀ h : Fin inst.network.commodities.length,
      (decodePathSystem inst.network inst.paths h).length = if h.1 % 4 = 0 then 2 else 1 := by
    intro h
    have h4 : h.1 < 4 * m := hH ▸ h.2
    have hPh : h.1 < inst.paths.length := by rw [hP, ← hH]; exact h.2
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun t => [ [[(1 + 5 * t, false), (1 + 5 * t + 1, false), (1 + 5 * t + 2, false)],
                   [(1 + 5 * t + 3, false), (0, false), (1 + 5 * t + 4, false)]],
                  [[(1 + 5 * t, false)]], [[(1 + 5 * t + 1, false)]],
                  [[(1 + 5 * t + 2, false)]] ]) 4 (by omega) (fun _ _ => rfl)
      (show h.1 < _ by
        rw [show ((List.range m).flatMap _) = inst.paths from
          (twoPathGadgetOfCompact_paths F).symm]; exact hPh)
    dsimp only [m] at heq
    rw [decodePathSystem_eq_map, list_getD_eq_getElem _ _ hPh, List.length_map]
    simp only [inst, twoPathGadgetOfCompact_paths, heq, List.getElem_range]
    have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm <;> simp [hm]
  change IsPathRoutable inst.network.toNatNetwork (decodePathSystem inst.network inst.paths)
    inst.capacityVec dAssign
  rw [isPathRoutable_iff]
  refine ⟨w, fun h q => by dsimp [w, dAssign]; split_ifs <;> norm_num, fun h => ?_, fun e => ?_⟩
  · have hl := hplen h
    by_cases hm0 : h.1 % 4 = 0
    · simp only [hm0, ↓reduceIte] at hl
      rw [fin_sum_two hl]
      dsimp [w, dAssign]; simp only [hm0, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hm0, ↓reduceIte] at hl
      rw [fin_sum_one hl]
      dsimp [w]; simp [hm0]
  · have hpath_exact : ∀ (i : Fin m) (k : Fin 4)
        (q : Fin (decodePathSystem inst.network inst.paths
          ⟨4 * i.1 + k.1, by rw [hH]; omega⟩).length),
        pathEdgeCount ((decodePathSystem inst.network inst.paths
          ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q]) e =
        if k.1 = 0 then
          if q.1 = 0 then
            if e.1 = 1 + 5 * i.1 ∨ e.1 = 1 + 5 * i.1 + 1 ∨ e.1 = 1 + 5 * i.1 + 2 then 1 else 0
          else
            if e.1 = 1 + 5 * i.1 + 3 ∨ e.1 = 0 ∨ e.1 = 1 + 5 * i.1 + 4 then 1 else 0
        else if e.1 = 1 + 5 * i.1 + (k.1 - 1) then 1 else 0 :=
      twoPathGadget_pathEdgeCount F e
    have hdecomp :
        (∑ h : Fin inst.network.commodities.length,
          ∑ q : Fin (decodePathSystem inst.network inst.paths h).length,
            w h q * (pathEdgeCount ((decodePathSystem inst.network inst.paths h)[q]) e : ℝ)) =
        ∑ i : Fin m, ∑ k : Fin 4,
          ∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i.1 + k.1, by rw [hH]; omega⟩).length,
            w ⟨4 * i.1 + k.1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q]) e : ℝ) :=
      sum_fin_four_mul hH _
    rw [hdecomp]
    by_cases he0 : e.1 = 0
    · have hcap0 : inst.capacityVec e = (m : ℝ) * pcpSoundness := by
        have : e = ⟨0, by rw [hE]; omega⟩ := Fin.ext he0
        rw [this, hcap_get.1]
      rw [hcap0]
      have hsat_cnt :
          (∑ i : Fin m, ∑ k : Fin 4,
            ∑ q : Fin (decodePathSystem inst.network inst.paths
              ⟨4 * i.1 + k.1, by rw [hH]; omega⟩).length,
              w ⟨4 * i.1 + k.1, by rw [hH]; omega⟩ q *
                (pathEdgeCount ((decodePathSystem inst.network inst.paths
                  ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
          ∑ i : Fin m, if evalClause3 extAssign
              (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_four]
        have hk0 : (∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i.1 + (0 : Fin 4).1, by rw [hH]; omega⟩).length,
            w ⟨4 * i.1 + (0 : Fin 4).1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i.1 + (0 : Fin 4).1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if evalClause3 extAssign (F.clauses.getD i.1 ((0, true), (0, true), (0, true)))
            then 1 else 0 := by
          have hl := hplen ⟨4 * i.1 + (0 : Fin 4).1, by rw [hH]; omega⟩
          simp only [show (4 * i.1 + (0 : Fin 4).1) % 4 = 0 by dsimp; omega, ↓reduceIte] at hl
          rw [fin_sum_two hl, hpath_exact i 0, hpath_exact i 0]
          simp only [Fin.val_zero, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, he0,
            show ¬((0 : ℕ) = 1 + 5 * i.1) by omega, show ¬((0 : ℕ) = 1 + 5 * i.1 + 1) by omega,
            show ¬((0 : ℕ) = 1 + 5 * i.1 + 2) by omega, or_self, or_true, true_or,
            Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, w,
            show (4 * i.1 + 0) / 4 = i.1 by omega, show (4 * i.1 + 0) % 4 = 0 by omega]
        have hkn (k : Fin 4) (hk : k.1 ≠ 0) :
            (∑ q : Fin (decodePathSystem inst.network inst.paths
              ⟨4 * i.1 + k.1, by rw [hH]; omega⟩).length,
              w ⟨4 * i.1 + k.1, by rw [hH]; omega⟩ q *
                (pathEdgeCount ((decodePathSystem inst.network inst.paths
                  ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q]) e : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          have hne_e0 : ¬(e.1 = 1 + 5 * i.1 + (k.1 - 1)) := by omega
          simp only [hpath_exact i k q, hk, hne_e0, ↓reduceIte, Nat.cast_zero, mul_zero]
        rw [hk0, hkn 1 (by decide), hkn 2 (by decide), hkn 3 (by decide)]; ring
      rw [hsat_cnt]
      have hcount_sat :
          (∑ i : Fin m, if evalClause3 extAssign
              (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) then (1 : ℝ) else 0) +
          (F.countUnsat extAssign : ℝ) = (m : ℝ) := by
        have hls : ∀ (ls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
            (pred : ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) → Bool),
            (∑ i : Fin ls.length, if pred (ls.getD i.1 ((0, true), (0, true), (0, true)))
              then (1 : ℝ) else 0) = (ls.countP pred : ℝ) := by
          intro ls pred; induction ls with
          | nil => simp
          | cons a as ihs =>
              rw [List.countP_cons, Nat.cast_add]
              simp only [List.length_cons]
              rw [Fin.sum_univ_succ, ← ihs]
              have h0 : (a :: as).getD (0 : Fin (as.length + 1)).1
                  ((0, true), (0, true), (0, true)) = a := rfl
              have hs : ∀ i : Fin as.length,
                  (a :: as).getD i.succ.1 ((0, true), (0, true), (0, true)) =
                    as.getD i.1 ((0, true), (0, true), (0, true)) := fun i => by
                simp only [List.getD_eq_getElem?_getD, Fin.val_succ, List.getElem?_cons_succ]
              simp_rw [h0, hs]
              cases pred a <;> simp [add_comm]
        have hcu : (∑ i : Fin m, if !evalClause3 extAssign
            (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) then (1 : ℝ) else 0) =
            (F.countUnsat extAssign : ℝ) := by
          rw [Compact3CNF.countUnsat_eq]
          exact hls F.clauses (fun cl => !evalClause3 extAssign cl)
        rw [← hcu, ← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin m,
            (if evalClause3 extAssign (F.clauses.getD i.1 ((0, true), (0, true), (0, true)))
              then (1 : ℝ) else 0) +
            (if (!evalClause3 extAssign (F.clauses.getD i.1 ((0, true), (0, true), (0, true)))) =
              true then (1 : ℝ) else 0) = 1 := fun i => by
          cases evalClause3 extAssign (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) <;>
            simp
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcu_ge : (m : ℝ) * (1 - pcpSoundness) ≤ (F.countUnsat extAssign : ℝ) := by
        have hnat : (m : ℝ) ≤ (pcpGapDen : ℝ) * (F.countUnsat extAssign : ℝ) := by
          exact_mod_cast hF_unsat extAssign
        rw [one_sub_pcpSoundness_eq_inv_den, mul_one_div, div_le_iff₀ pcpGapDen_pos_real]
        linarith
      linarith
    · rw [hcap_get.2 e he0]
      set i₀ : Fin m := ⟨(e.1 - 1) / 5, by have := e.2; omega⟩
      rw [Finset.sum_eq_single i₀]
      · rw [Fin.sum_univ_four]
        have hsub : e.1 = 1 + 5 * i₀.1 + (e.1 - 1) % 5 := by dsimp [i₀]; omega
        have hk0 : (∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i₀.1 + (0 : Fin 4).1, by rw [hH]; omega⟩).length,
            w ⟨4 * i₀.1 + (0 : Fin 4).1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i₀.1 + (0 : Fin 4).1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if (e.1 - 1) % 5 < 3 then
              (if evalClause3 extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true)))
                then 0 else 1)
            else
              (if evalClause3 extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true)))
                then 1 else 0) := by
          have hl := hplen ⟨4 * i₀.1 + (0 : Fin 4).1, by rw [hH]; omega⟩
          simp only [show (4 * i₀.1 + (0 : Fin 4).1) % 4 = 0 by dsimp; omega, ↓reduceIte] at hl
          rw [fin_sum_two hl, hpath_exact i₀ 0, hpath_exact i₀ 0]
          simp only [Fin.val_zero, ↓reduceIte, show ¬((1 : ℕ) = 0) by omega, w,
            show (4 * i₀.1 + 0) / 4 = i₀.1 by omega, show (4 * i₀.1 + 0) % 4 = 0 by omega]
          by_cases hlt3 : (e.1 - 1) % 5 < 3
          · simp only [hlt3, ↓reduceIte, show ¬((0 : ℕ) = 1) by omega,
              show e.1 = 1 + 5 * i₀.1 ∨ e.1 = 1 + 5 * i₀.1 + 1 ∨ e.1 = 1 + 5 * i₀.1 + 2 by omega,
              show ¬(e.1 = 1 + 5 * i₀.1 + 3 ∨ e.1 = 0 ∨ e.1 = 1 + 5 * i₀.1 + 4) by omega,
              Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero]
          · simp only [hlt3, ↓reduceIte,
              show ¬(e.1 = 1 + 5 * i₀.1 ∨ e.1 = 1 + 5 * i₀.1 + 1 ∨ e.1 = 1 + 5 * i₀.1 + 2) by omega,
              show e.1 = 1 + 5 * i₀.1 + 3 ∨ e.1 = 0 ∨ e.1 = 1 + 5 * i₀.1 + 4 by omega,
              Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
        have hkj (j : Fin 3) :
            (∑ q : Fin (decodePathSystem inst.network inst.paths
              ⟨4 * i₀.1 + (j.1 + 1), by rw [hH]; omega⟩).length,
              w ⟨4 * i₀.1 + (j.1 + 1), by rw [hH]; omega⟩ q *
                (pathEdgeCount ((decodePathSystem inst.network inst.paths
                  ⟨4 * i₀.1 + (j.1 + 1), by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if (e.1 - 1) % 5 = j.1 then
              (if evalLit extAssign (clauseLit (F.clauses.getD i₀.1
                  ((0, true), (0, true), (0, true))) j.1) then 1 else 0)
            else 0 := by
          have hl := hplen ⟨4 * i₀.1 + (j.1 + 1), by rw [hH]; omega⟩
          simp only [show ¬((4 * i₀.1 + (j.1 + 1)) % 4 = 0) by omega, ↓reduceIte] at hl
          rw [fin_sum_one hl]
          have hpe := hpath_exact i₀ ⟨j.1 + 1, by omega⟩ ⟨0, hl ▸ zero_lt_one⟩
          rw [hpe]
          simp only [show ¬(j.1 + 1 = 0) by omega, ↓reduceIte, Nat.add_sub_cancel, w, dAssign,
            show ¬((4 * i₀.1 + (j.1 + 1)) % 4 = 0) by omega,
            show (4 * i₀.1 + (j.1 + 1)) / 4 = i₀.1 by omega,
            show (4 * i₀.1 + (j.1 + 1)) % 4 - 1 = j.1 by omega]
          by_cases hm : (e.1 - 1) % 5 = j.1
          · rw [hm]
            simp only [↓reduceIte, show e.1 = 1 + 5 * i₀.1 + j.1 by omega,
              Nat.cast_one, mul_one]
          · simp only [hm, ↓reduceIte, show ¬(e.1 = 1 + 5 * i₀.1 + j.1) by omega,
              Nat.cast_zero, mul_zero]
        have h1' : (∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i₀.1 + (1 : Fin 4).1, by rw [hH]; omega⟩).length,
            w ⟨4 * i₀.1 + (1 : Fin 4).1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i₀.1 + (1 : Fin 4).1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if (e.1 - 1) % 5 = 0 then
              (if evalLit extAssign (clauseLit (F.clauses.getD i₀.1
                  ((0, true), (0, true), (0, true))) 0) then 1 else 0)
            else 0 := hkj 0
        have h2' : (∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i₀.1 + (2 : Fin 4).1, by rw [hH]; omega⟩).length,
            w ⟨4 * i₀.1 + (2 : Fin 4).1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i₀.1 + (2 : Fin 4).1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if (e.1 - 1) % 5 = 1 then
              (if evalLit extAssign (clauseLit (F.clauses.getD i₀.1
                  ((0, true), (0, true), (0, true))) 1) then 1 else 0)
            else 0 := hkj 1
        have h3'' : (∑ q : Fin (decodePathSystem inst.network inst.paths
            ⟨4 * i₀.1 + (3 : Fin 4).1, by rw [hH]; omega⟩).length,
            w ⟨4 * i₀.1 + (3 : Fin 4).1, by rw [hH]; omega⟩ q *
              (pathEdgeCount ((decodePathSystem inst.network inst.paths
                ⟨4 * i₀.1 + (3 : Fin 4).1, by rw [hH]; omega⟩)[q]) e : ℝ)) =
            if (e.1 - 1) % 5 = 2 then
              (if evalLit extAssign (clauseLit (F.clauses.getD i₀.1
                  ((0, true), (0, true), (0, true))) 2) then 1 else 0)
            else 0 := hkj 2
        rw [hk0, h1', h2', h3'']
        have hmod5 : (e.1 - 1) % 5 = 0 ∨ (e.1 - 1) % 5 = 1 ∨ (e.1 - 1) % 5 = 2 ∨
            (e.1 - 1) % 5 = 3 ∨ (e.1 - 1) % 5 = 4 := by omega
        rcases hmod5 with hm0 | hm1 | hm2 | hm3 | hm4
        · simp only [hm0, show (0 : ℕ) < 3 by omega, ↓reduceIte, show ¬((0 : ℕ) = 1) by omega,
            show ¬((0 : ℕ) = 2) by omega, add_zero, evalClause3_eq, clauseLit_zero]
          cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.2 <;>
            norm_num
        · simp only [hm1, show (1 : ℕ) < 3 by omega, ↓reduceIte, show ¬((1 : ℕ) = 0) by omega,
            show ¬((1 : ℕ) = 2) by omega, add_zero, evalClause3_eq, clauseLit_one]
          cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.2 <;>
            norm_num
        · simp only [hm2, show (2 : ℕ) < 3 by omega, ↓reduceIte, show ¬((2 : ℕ) = 0) by omega,
            show ¬((2 : ℕ) = 1) by omega, evalClause3_eq, clauseLit_two]
          cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.1 <;>
            cases evalLit extAssign (F.clauses.getD i₀.1 ((0, true), (0, true), (0, true))).2.2 <;>
            norm_num
        · simp only [hm3, show ¬((3 : ℕ) < 3) by omega, ↓reduceIte, show ¬((3 : ℕ) = 0) by omega,
            show ¬((3 : ℕ) = 1) by omega, show ¬((3 : ℕ) = 2) by omega, add_zero]
          split_ifs <;> norm_num
        · simp only [hm4, show ¬((4 : ℕ) < 3) by omega, ↓reduceIte, show ¬((4 : ℕ) = 0) by omega,
            show ¬((4 : ℕ) = 1) by omega, show ¬((4 : ℕ) = 2) by omega, add_zero]
          split_ifs <;> norm_num
      · intro i _ hne
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q _ => ?_
        have hne_i : i.1 ≠ (e.1 - 1) / 5 := fun h => hne (Fin.ext h)
        have hpe : pathEdgeCount ((decodePathSystem inst.network inst.paths
            ⟨4 * i.1 + k.1, by rw [hH]; omega⟩)[q]) e = 0 := by
          rw [hpath_exact i k q]
          have hn0 : ¬(e.1 = 1 + 5 * i.1 ∨ e.1 = 1 + 5 * i.1 + 1 ∨ e.1 = 1 + 5 * i.1 + 2) := by
            omega
          have hn1 : ¬(e.1 = 1 + 5 * i.1 + 3 ∨ e.1 = 0 ∨ e.1 = 1 + 5 * i.1 + 4) := by omega
          have hn2 : ¬(e.1 = 1 + 5 * i.1 + (k.1 - 1)) := by omega
          simp only [hn0, hn1, hn2, ↓reduceIte, ite_self]
        rw [hpe, Nat.cast_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Theorem 5.1, soundness direction**: if `1 - ρ ≤ φ.unsatVal` for an exact-3-CNF `φ`, then
`optCongestion (twoPathGadget φ) ≤ 1`. -/
theorem twoPathGadget_optCongestion_le_one {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    (hunsat : 1 - pcpSoundness ≤ φ.unsatVal) :
    (twoPathGadget φ).optCongestion ≤ 1 := by
  rw [twoPathGadget_eq, EncodedTwoPathCongestionInstance.optCongestion_eq]
  have hne : φ ≠ [] := by
    intro hnil; subst hnil
    have h0 : CNF.unsatVal ([] : CNF ℕ) = 0 :=
      le_antisymm ((CNF.unsatVal_le ([] : CNF ℕ) (fun _ => false)).trans (by simp))
        (CNF.unsatVal_nonneg ([] : CNF ℕ))
    have hpos : 0 < 1 - pcpSoundness := by linarith [pcpSoundness_lt_one]
    linarith
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hvalid := hFp.2.2.1
  set m := F.clauses.length
  set r := F.numVars
  set inst := twoPathGadgetOfCompact F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hF_unsat : ∀ σ : ℕ → Bool, m ≤ pcpGapDen * F.countUnsat σ := by
    intro σ
    obtain ⟨τ, hτ⟩ := hFp.2.2.2.2 σ
    have h1 : 1 - pcpSoundness ≤ (normCNF φ).unsatVal := by
      rw [normCNF_unsatVal_eq hne]; exact hunsat
    have h2 : (normCNF φ).unsatVal ≤ ((normCNF φ).countUnsat τ : ℝ) / ((normCNF φ).length : ℝ) :=
      (normCNF φ).unsatVal_le τ
    have hlen : (normCNF φ).length = m := by
      simp [m, F, compact3CNFOfCNF_clauses, CNF.compact, CNF.relabel]
    have h3' : 1 - pcpSoundness ≤ (F.countUnsat σ : ℝ) / (m : ℝ) := by
      dsimp only [F]; rw [hτ, ← hlen]; exact h1.trans h2
    have hlen_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [one_sub_pcpSoundness_eq_inv_den, le_div_iff₀ hlen_pos, one_div_mul_eq_div,
      div_le_iff₀ pcpGapDen_pos_real] at h3'
    exact_mod_cast (by linarith : (m : ℝ) ≤ (pcpGapDen : ℝ) * (F.countUnsat σ : ℝ))
  -- Prove `inst.capacityVec ∈ inst.capSet` via Bernoulli convex combination!
  have hu_mem : inst.capacityVec ∈ inst.capSet := by
    have hwf := twoPathGadget_wellFormed h3
    rw [twoPathGadget_eq] at hwf
    rw [EncodedTwoPathCongestionInstance.capSet_eq, mem_pathCapSet_iff]
    refine ⟨fun e => (EncodedTwoPathCongestionInstance.capacityVec_pos hwf e).le, fun d hd => ?_⟩
    obtain ⟨ξ, hξ0, hξ1, hd0, hdl⟩ := (twoPath_demandSet_iff hvalid d).mp hd
    let p : Fin r → ℝ := fun k => ξ ⟨k.1, by dsimp only [r, F]; omega⟩
    have hp0 : ∀ k, 0 ≤ p k := fun k => hξ0 _
    have hp1 : ∀ k, p k ≤ 1 := fun k => by
      linarith [hξ1 k, hξ0 ⟨r + k.1, by dsimp only [r, F]; omega⟩]
    let extAssign (σ : Fin r → Bool) : ℕ → Bool := fun k => if h : k < r then σ ⟨k, h⟩ else false
    let dAssign (σ : Fin r → Bool) : Fin inst.network.commodities.length → ℝ := fun h =>
      if h.1 % 4 = 0 then 1
      else
        let i := h.1 / 4; let j := h.1 % 4 - 1
        let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        if evalLit (extAssign σ) l then 1 else 0
    have hd_eq : d = ∑ σ : Fin r → Bool, bernWeight r p σ • dAssign σ := by
      ext h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h4 : h.1 < 4 * m := hH ▸ h.2
      have hi : h.1 / 4 < m := by omega
      have hmod : h.1 % 4 = 0 ∨ h.1 % 4 = 1 ∨ h.1 % 4 = 2 ∨ h.1 % 4 = 3 := by omega
      have hsub : ∀ j : Fin 3, h.1 % 4 = 1 + j.1 →
          d h = ∑ σ : Fin r → Bool, bernWeight r p σ * dAssign σ h := fun j hj => by
        let i_idx : Fin m := ⟨h.1 / 4, hi⟩
        have heq : h = ⟨4 * i_idx.1 + 1 + j.1, by rw [hH]; omega⟩ :=
          Fin.ext (by dsimp [i_idx]; omega)
        have hlit_v : (clauseLit (F.clauses.getD i_idx.1 ((0, true), (0, true), (0, true))) j.1).1 <
            r := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) i_idx.2) j.1 j.2
        let l := clauseLit (F.clauses.getD i_idx.1 ((0, true), (0, true), (0, true))) j.1
        rw [show d h = d ⟨4 * i_idx.1 + 1 + j.1, by rw [hH]; omega⟩ from congrArg d heq,
          hdl i_idx j]
        have hterm : ∀ σ : Fin r → Bool,
            bernWeight r p σ * dAssign σ h =
            if σ ⟨l.1, hlit_v⟩ == l.2 then bernWeight r p σ else 0 := fun σ => by
          rw [show dAssign σ h = dAssign σ ⟨4 * i_idx.1 + 1 + j.1, by rw [hH]; omega⟩ from
            congrArg (dAssign σ) heq]
          dsimp [dAssign, l, extAssign]
          simp only [evalLit_eq, show (4 * i_idx.1 + 1 + j.1) % 4 ≠ 0 by omega, ↓reduceIte,
            show (4 * i_idx.1 + 1 + j.1) / 4 = i_idx.1 by omega,
            show (4 * i_idx.1 + 1 + j.1) % 4 - 1 = j.1 by omega, hlit_v, ↓reduceDIte]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [sum_bernWeight_lit p ⟨l.1, hlit_v⟩ l.2]
        dsimp only [l, F]
        rcases Bool.eq_false_or_eq_true (clauseLit ((compact3CNFOfCNF φ).clauses.getD i_idx.1
            ((0, true), (0, true), (0, true))) j.1).2 with hl2 | hl2
        · simp only [hl2, ↓reduceIte, p]
        · simp only [hl2, Bool.false_eq_true, ↓reduceIte, p]
          have h1 := hξ1 ⟨l.1, hlit_v⟩
          dsimp only [l, r, F] at h1 ⊢
          linarith
      rcases hmod with hm0 | hm1 | hm2 | hm3
      · let i_idx : Fin m := ⟨h.1 / 4, hi⟩
        have heq : h = ⟨4 * i_idx.1, by rw [hH]; omega⟩ := Fin.ext (by dsimp [i_idx]; omega)
        rw [show d h = d ⟨4 * i_idx.1, by rw [hH]; omega⟩ from congrArg d heq, hd0 i_idx]
        have hd1 : ∀ σ, dAssign σ h = 1 := fun σ => by simp [dAssign, hm0]
        simp_rw [hd1, mul_one]
        exact (sum_bernWeight r p).symm
      · exact hsub 0 (by omega)
      · exact hsub 1 (by omega)
      · exact hsub 2 (by omega)
    rw [hd_eq]
    refine (convex_isPathRoutable inst.network.toNatNetwork
      (decodePathSystem inst.network inst.paths) inst.capacityVec).sum_mem
      (fun σ _ => bernWeight_nonneg hp0 hp1 σ) (sum_bernWeight r p) fun σ _ => ?_
    exact twoPath_assign_routable F hF_unsat σ
  refine minCongestion_le zero_le_one hu_mem fun e => by simp

/-- **Theorem 5.1, completeness direction**: if `φ` is a satisfiable exact-3-CNF, then
`2 / (1 + ρ) ≤ optCongestion (twoPathGadget φ)`. -/
theorem twoPathGadget_optCongestion_ge {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3)
    (hsat : φ.Satisfiable) :
    2 / (1 + pcpSoundness) ≤ (twoPathGadget φ).optCongestion := by
  rw [twoPathGadget_eq, EncodedTwoPathCongestionInstance.optCongestion_eq, minCongestion_eq_sInf]
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hvalid := hFp.2.2.1
  obtain ⟨σ, hσ⟩ := hFp.2.2.2.1.mpr hsat
  set m := F.clauses.length
  set r := F.numVars
  set inst := twoPathGadgetOfCompact F
  have hwf := twoPathGadget_wellFormed h3
  rw [twoPathGadget_eq] at hwf
  have hE : inst.network.edges.length = 1 + 5 * m := twoPathGadgetOfCompact_edges_length F
  have hH : inst.network.commodities.length = 4 * m := twoPathGadgetOfCompact_commodities_length F
  have hC : inst.capacities.length = 1 + 5 * m := twoPathGadgetOfCompact_capacities_length F
  -- Pick a true literal index `jSel i < 3` in each clause `i < m`.
  have hex_j : ∀ i : Fin m, ∃ j : Fin 3,
      evalLit σ (clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1) = true := by
    intro i
    have hcl := hσ _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2)
    rw [evalClause3_eq] at hcl
    dsimp only [F]
    cases h0 : evalLit σ ((compact3CNFOfCNF φ).clauses.getD i.1
        ((0, true), (0, true), (0, true))).1
    · cases h1 : evalLit σ ((compact3CNFOfCNF φ).clauses.getD i.1
          ((0, true), (0, true), (0, true))).2.1
      · simp only [h0, h1, Bool.false_or] at hcl
        exact ⟨2, by rw [show (2 : Fin 3).1 = 2 from rfl, clauseLit_two]; exact hcl⟩
      · exact ⟨1, by rw [show (1 : Fin 3).1 = 1 from rfl, clauseLit_one]; exact h1⟩
    · exact ⟨0, by rw [show (0 : Fin 3).1 = 0 from rfl, clauseLit_zero]; exact h0⟩
  choose jSel hjSel using hex_j
  -- Define demand `d ∈ inst.demandSet` corresponding to truth assignment `σ`.
  let ξ : Fin (2 * F.numVars) → ℝ := fun k =>
    if k.1 < F.numVars then (if σ k.1 then 1 else 0) else (if σ (k.1 - F.numVars) then 0 else 1)
  let d : Fin inst.network.commodities.length → ℝ := fun h =>
    if h.1 % 4 = 0 then 1
    else
      let i := h.1 / 4; let j := h.1 % 4 - 1
      let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
      if evalLit σ l then 1 else 0
  have hd_mem : d ∈ inst.demandSet := by
    refine (twoPath_demandSet_iff hvalid d).mpr ⟨ξ, fun k => by dsimp [ξ]; split_ifs <;> norm_num,
      fun k => by
        dsimp only [ξ, F]
        simp only [k.2, ↓reduceIte,
          show ¬((compact3CNFOfCNF φ).numVars + k.1 < (compact3CNFOfCNF φ).numVars) by omega,
          Nat.add_sub_cancel_left]
        cases σ k.1 <;> norm_num,
      fun i => by simp [d],
      fun i j => ?_⟩
    have hv : (clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1).1 <
        F.numVars := hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) i.2) j.1 j.2
    let l := clauseLit (F.clauses.getD i.1 ((0, true), (0, true), (0, true))) j.1
    dsimp [d, ξ]
    simp only [evalLit_eq, show ¬((4 * i.1 + 1 + j.1) % 4 = 0) by omega, ↓reduceIte,
      show (4 * i.1 + 1 + j.1) / 4 = i.1 by omega, show (4 * i.1 + 1 + j.1) % 4 - 1 = j.1 by omega]
    dsimp only [l, F] at hv ⊢
    rcases Bool.eq_false_or_eq_true (clauseLit ((compact3CNFOfCNF φ).clauses.getD i.1
        ((0, true), (0, true), (0, true))) j.1).2 with hl2 | hl2
    · simp only [hl2, ↓reduceIte, hv]
      cases σ (clauseLit ((compact3CNFOfCNF φ).clauses.getD i.1
          ((0, true), (0, true), (0, true))) j.1).1 <;> norm_num
    · simp only [hl2, Bool.false_eq_true, ↓reduceIte,
        show ¬((compact3CNFOfCNF φ).numVars +
          (clauseLit ((compact3CNFOfCNF φ).clauses.getD i.1
            ((0, true), (0, true), (0, true))) j.1).1 < (compact3CNFOfCNF φ).numVars) by omega,
        Nat.add_sub_cancel_left]
      cases σ (clauseLit ((compact3CNFOfCNF φ).clauses.getD i.1
          ((0, true), (0, true), (0, true))) j.1).1 <;> norm_num
  -- Define cut `S` separating `0` from `1` and cutting `e_{i, jSel i}` in each clause `i`.
  let inS (v : ℕ) : Bool :=
    if v = 0 then true
    else if v = 1 then false
    else
      let i := (v - 2) / 4; let k := (v - 2) % 4
      if hi : i < m then decide (k ≤ (jSel ⟨i, hi⟩).1) else false
  let S : Finset ℕ := (Finset.range (2 + 4 * m)).filter fun v => inS v = true
  have h0S : 0 ∈ S := by simp [S, inS]
  have h1S : 1 ∉ S := by simp [S, inS]
  have hvS : ∀ (i : Fin m) (k : ℕ), k < 4 →
      ((2 + 4 * i.1 + k ∈ S) ↔ k ≤ (jSel i).1) := by
    intro i k hk
    simp only [S, Finset.mem_filter, Finset.mem_range, show 2 + 4 * i.1 + k < 2 + 4 * m by omega,
      true_and, inS, show 2 + 4 * i.1 + k ≠ 0 by omega, show 2 + 4 * i.1 + k ≠ 1 by omega,
      ↓reduceIte, show (2 + 4 * i.1 + k - 2) / 4 = i.1 by omega,
      show (2 + 4 * i.1 + k - 2) % 4 = k by omega, i.2, ↓reduceDIte, decide_eq_true_eq]
  have hedge_get : ∀ (i₀ : Fin m) (k : ℕ) (hk : k < 5),
      inst.network.edges[1 + 5 * i₀.1 + k]'(by rw [hE]; omega) =
      ([(2 + 4 * i₀.1, 2 + 4 * i₀.1 + 1), (2 + 4 * i₀.1 + 1, 2 + 4 * i₀.1 + 2),
        (2 + 4 * i₀.1 + 2, 2 + 4 * i₀.1 + 3), (2 + 4 * i₀.1, 0),
        (1, 2 + 4 * i₀.1 + 3)] : List (ℕ × ℕ))[k]'hk := by
    intro i₀ k hk
    have hlt : 5 * i₀.1 + k < ((List.range m).flatMap fun i =>
        [(2 + 4 * i, 2 + 4 * i + 1), (2 + 4 * i + 1, 2 + 4 * i + 2),
         (2 + 4 * i + 2, 2 + 4 * i + 3), (2 + 4 * i, 0), (1, 2 + 4 * i + 3)]).length := by
      simp [List.length_flatMap]; omega
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun i => [(2 + 4 * i, 2 + 4 * i + 1), (2 + 4 * i + 1, 2 + 4 * i + 2),
         (2 + 4 * i + 2, 2 + 4 * i + 3), (2 + 4 * i, 0), (1, 2 + 4 * i + 3)]) 5 (by omega)
      (fun _ _ => rfl) hlt
    dsimp only [m] at heq
    simp only [inst, twoPathGadgetOfCompact_network_edges,
      show 1 + 5 * i₀.1 + k = (5 * i₀.1 + k) + 1 by omega, List.getElem_cons_succ, heq,
      List.getElem_range, show (5 * i₀.1 + k) / 5 = i₀.1 by omega,
      show (5 * i₀.1 + k) % 5 = k by omega]
  have hcomm_get : ∀ (i₀ : Fin m) (k : ℕ) (hk : k < 4),
      inst.network.commodities[4 * i₀.1 + k]'(by rw [hH]; omega) =
      ([(2 + 4 * i₀.1, 2 + 4 * i₀.1 + 3), (2 + 4 * i₀.1, 2 + 4 * i₀.1 + 1),
        (2 + 4 * i₀.1 + 1, 2 + 4 * i₀.1 + 2), (2 + 4 * i₀.1 + 2, 2 + 4 * i₀.1 + 3)] :
        List (ℕ × ℕ))[k]'hk := by
    intro i₀ k hk
    have hlt : 4 * i₀.1 + k < ((List.range m).flatMap fun i =>
        [(2 + 4 * i, 2 + 4 * i + 3), (2 + 4 * i, 2 + 4 * i + 1),
         (2 + 4 * i + 1, 2 + 4 * i + 2), (2 + 4 * i + 2, 2 + 4 * i + 3)]).length := by
      simp [List.length_flatMap]; omega
    obtain ⟨_, _, heq⟩ := getElem_flatMap_const_len (List.range m)
      (fun i => [(2 + 4 * i, 2 + 4 * i + 3), (2 + 4 * i, 2 + 4 * i + 1),
        (2 + 4 * i + 1, 2 + 4 * i + 2), (2 + 4 * i + 2, 2 + 4 * i + 3)]) 4 (by omega)
      (fun _ _ => rfl) hlt
    dsimp only [m] at heq
    simp only [inst, twoPathGadgetOfCompact_network_commodities, heq, List.getElem_range,
      show (4 * i₀.1 + k) / 4 = i₀.1 by omega, show (4 * i₀.1 + k) % 4 = k by omega]
  obtain ⟨hcap_get0, hcap_getn⟩ := twoPathGadgetOfCompact_capacityVec F
  -- Apply `le_csInf` on `optCongestion` using `IsPathRoutable.isDynRoutable` + `cut_lower_bound`.
  have hwf_d := (EncodedTwoPathCongestionInstance.wellFormed_iff inst).mp hwf
  refine le_csInf (primalCongestionSet_nonempty
    (EncodedTwoPathCongestionInstance.capacityVec_pos hwf) hwf_d.2.2.2.2.2.2.2.2) ?_
  rintro β ⟨_, u, hu, hle⟩
  rw [EncodedTwoPathCongestionInstance.capSet_eq] at hu
  have hvp := (validEncodedPaths_iff _ _ _).mp hwf_d.2.2.2.2.1
  have hdyn := ((mem_pathCapSet_iff.mp hu).2 d hd_mem).isDynRoutable hvp.2.2.2
  have hcut := hdyn.cut_lower_bound S
  -- Lower bound the crossing demand by `2 * m`.
  have hdem_lb : (2 * (m : ℝ)) ≤
      ∑ h : Fin inst.network.commodities.length with
        (inst.network.toNatNetwork.commSrc h ∈ S ↔ inst.network.toNatNetwork.commDst h ∉ S),
        |d h| := by
    let T : Finset (Fin inst.network.commodities.length) :=
      (Finset.univ.image fun i : Fin m => (⟨4 * i.1, by rw [hH]; omega⟩ : Fin _)) ∪
      (Finset.univ.image fun i : Fin m =>
        (⟨4 * i.1 + 1 + (jSel i).1, by rw [hH]; omega⟩ : Fin _))
    have hdisj : Disjoint
        (Finset.univ.image fun i : Fin m =>
          (⟨4 * i.1, by rw [hH]; omega⟩ : Fin inst.network.commodities.length))
        (Finset.univ.image fun i : Fin m =>
          (⟨4 * i.1 + 1 +
            (jSel i).1, by rw [hH]; omega⟩ : Fin inst.network.commodities.length)) := by
      rw [Finset.disjoint_left]
      intro h hm1 hm2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm1 hm2
      obtain ⟨i₁, rfl⟩ := hm1; obtain ⟨i₂, heq⟩ := hm2
      have := congrArg Fin.val heq; dsimp at this; omega
    have hsub : T ⊆ Finset.univ.filter fun h : Fin inst.network.commodities.length =>
        inst.network.toNatNetwork.commSrc h ∈ S ↔ inst.network.toNatNetwork.commDst h ∉ S := by
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
      have hcomm_get0 : ∀ i₀ : Fin m,
          inst.network.commodities[4 * i₀.1]'(by rw [hH]; omega) =
            (2 + 4 * i₀.1, 2 + 4 * i₀.1 + 3) := fun i₀ => hcomm_get i₀ 0 (by omega)
      rcases hh with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
          hcomm_get0 i]
        have h1 := (hvS i 0 (by omega)).mpr (Nat.zero_le _)
        rw [add_zero] at h1
        have h2 : 2 + 4 * i.1 + 3 ∉ S := by
          rw [hvS i 3 (by omega)]; have := (jSel i).2; omega
        exact iff_of_true h1 h2
      · have hc := hcomm_get i (1 + (jSel i).1) (by omega)
        simp only [EncodedNetwork.toNatNetwork_commSrc, EncodedNetwork.toNatNetwork_commDst,
          show 4 * i.1 + 1 + (jSel i).1 = 4 * i.1 + (1 + (jSel i).1) by omega, hc]
        have hj : (jSel i).1 = 0 ∨ (jSel i).1 = 1 ∨ (jSel i).1 = 2 := by omega
        rcases hj with hj0 | hj1 | hj2
        · simp only [hj0, List.getElem_cons_succ, List.getElem_cons_zero, add_zero]
          have h1 := (hvS i 0 (by omega)).mpr (by omega)
          rw [add_zero] at h1
          have h2 : 2 + 4 * i.1 + 1 ∉ S := by rw [hvS i 1 (by omega)]; omega
          exact iff_of_true h1 h2
        · simp only [hj1, List.getElem_cons_succ, List.getElem_cons_zero]
          have h1 := (hvS i 1 (by omega)).mpr (by omega)
          have h2 : 2 + 4 * i.1 + 2 ∉ S := by rw [hvS i 2 (by omega)]; omega
          exact iff_of_true h1 h2
        · simp only [hj2, List.getElem_cons_succ, List.getElem_cons_zero]
          have h1 := (hvS i 2 (by omega)).mpr (by omega)
          have h2 : 2 + 4 * i.1 + 3 ∉ S := by rw [hvS i 3 (by omega)]; omega
          exact iff_of_true h1 h2
    have hTsum : (∑ h ∈ T, |d h|) = 2 * (m : ℝ) := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => by
          ext; have hv := congrArg Fin.val h; dsimp at hv; omega),
        Finset.sum_image (fun a _ b _ h => by
          ext; have hv := congrArg Fin.val h; dsimp at hv; omega)]
      have h1 : ∀ i : Fin m, |d ⟨4 * i.1, by rw [hH]; omega⟩| = 1 := fun i => by simp [d]
      have h2 : ∀ i : Fin m, |d ⟨4 * i.1 + 1 + (jSel i).1, by rw [hH]; omega⟩| = 1 := fun i => by
        dsimp [d]
        simp only [show ¬((4 * i.1 + 1 + (jSel i).1) % 4 = 0) by omega, ↓reduceIte,
          show (4 * i.1 + 1 + (jSel i).1) / 4 = i.1 by omega,
          show (4 * i.1 + 1 + (jSel i).1) % 4 - 1 = (jSel i).1 by omega, hjSel i, abs_one]
      simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [← hTsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  -- Upper bound the cut capacity by `β * m * (1 + pcpSoundness)`.
  have hcap_ub :
      (∑ e : Fin inst.network.edges.length with
        (inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S),
        u e) ≤ β * ((m : ℝ) * (1 + pcpSoundness)) := by
    calc (∑ e : Fin inst.network.edges.length with
            (inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S),
            u e)
        ≤ ∑ e : Fin inst.network.edges.length with
            (inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S),
            β * inst.capacityVec e := Finset.sum_le_sum fun e _ => by rw [mul_comm]; exact hle e
      _ = β * ∑ e : Fin inst.network.edges.length with
            (inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S),
            inst.capacityVec e := (Finset.mul_sum _ _ _).symm
      _ = β * ((m : ℝ) * (1 + pcpSoundness)) := by
          congr 1
          let Ecut : Finset (Fin inst.network.edges.length) :=
            insert ⟨0, by rw [hE]; omega⟩ (Finset.univ.image fun i : Fin m =>
              (⟨1 + 5 * i.1 + (jSel i).1, by rw [hE]; omega⟩ : Fin _))
          have hEeq : (Finset.univ.filter fun e : Fin inst.network.edges.length =>
              inst.network.toNatNetwork.edgeSrc e ∈ S ↔ inst.network.toNatNetwork.edgeDst e ∉ S) =
              Ecut := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ecut, Finset.mem_insert,
              Finset.mem_image, Fin.ext_iff]
            by_cases he0 : e.1 = 0
            · simp only [he0, true_or, iff_true]
              rw [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst]
              have h0e : inst.network.edges[e.1]'e.2 = (0, 1) := by
                calc inst.network.edges[e.1]'e.2
                    = inst.network.edges[0]'(by rw [hE]; omega) := by congr 1
                  _ = (0, 1) := by simp [inst, twoPathGadgetOfCompact_network_edges]
              rw [h0e]
              exact iff_of_true h0S h1S
            · set i := (e.1 - 1) / 5; set k := (e.1 - 1) % 5
              have hi : i < m := by have := e.2; omega
              have hk : k < 5 := Nat.mod_lt _ (by omega)
              have he_eq : e.1 = 1 + 5 * i + k := by omega
              have hsrc_dst := hedge_get ⟨i, hi⟩ k hk
              simp only [EncodedNetwork.toNatNetwork_edgeSrc, EncodedNetwork.toNatNetwork_edgeDst,
                he_eq, hsrc_dst, show 1 + 5 * i + k ≠ 0 by omega, false_or]
              have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
              rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4
              · simp only [hk0, List.getElem_cons_zero]
                have hv0 := hvS ⟨i, hi⟩ 0 (by omega); simp only [add_zero] at hv0
                rw [hv0, hvS ⟨i, hi⟩ 1 (by omega)]
                constructor
                · intro h; refine ⟨⟨i, hi⟩, ?_⟩
                  have : (jSel ⟨i, hi⟩).1 = 0 := by omega
                  dsimp only; omega
                · rintro ⟨i', hi'⟩
                  have : i' = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
                  subst this; simp only [show (jSel ⟨i, hi⟩).1 = 0 by dsimp only at hi'; omega]
                  omega
              · simp only [hk1, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hvS ⟨i, hi⟩ 1 (by omega), hvS ⟨i, hi⟩ 2 (by omega)]
                constructor
                · intro h; refine ⟨⟨i, hi⟩, ?_⟩
                  have : (jSel ⟨i, hi⟩).1 = 1 := by omega
                  dsimp only; omega
                · rintro ⟨i', hi'⟩
                  have : i' = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
                  subst this; simp only [show (jSel ⟨i, hi⟩).1 = 1 by dsimp only at hi'; omega]
                  omega
              · simp only [hk2, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hvS ⟨i, hi⟩ 2 (by omega), hvS ⟨i, hi⟩ 3 (by omega)]
                constructor
                · intro h; refine ⟨⟨i, hi⟩, ?_⟩
                  have : (jSel ⟨i, hi⟩).1 = 2 := by omega
                  dsimp only; omega
                · rintro ⟨i', hi'⟩
                  have : i' = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
                  subst this; simp only [show (jSel ⟨i, hi⟩).1 = 2 by dsimp only at hi'; omega]
                  omega
              · simp only [hk3, List.getElem_cons_succ, List.getElem_cons_zero, h0S,
                  not_true_eq_false]
                have h1 := (hvS ⟨i, hi⟩ 0 (by omega)).mpr (Nat.zero_le _)
                rw [add_zero] at h1
                simp only [h1, true_iff, false_iff]
                rintro ⟨i', hi'⟩; omega
              · simp only [hk4, List.getElem_cons_succ, List.getElem_cons_zero, h1S, false_iff,
                  not_not]
                have h2 : 2 + 4 * i + 3 ∉ S := by
                  rw [hvS ⟨i, hi⟩ 3 (by omega)]; have := (jSel ⟨i, hi⟩).2; omega
                simp only [h2, false_iff]
                rintro ⟨i', hi'⟩; omega
          have h0_notin : (⟨0, by rw [hE]; omega⟩ : Fin inst.network.edges.length) ∉
              Finset.univ.image (fun i : Fin m =>
                (⟨1 + 5 * i.1 + (jSel i).1, by rw [hE]; omega⟩ :
                  Fin inst.network.edges.length)) := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]
            rintro ⟨i, hi'⟩; omega
          rw [hEeq, Finset.sum_insert h0_notin,
            Finset.sum_image (fun a _ b _ h => by
              ext; have hv := congrArg Fin.val h; dsimp at hv; omega),
            hcap_get0]
          have h1 : ∀ i : Fin m, inst.capacityVec ⟨1 + 5 * i.1 + (jSel i).1, by rw [hE]; omega⟩ =
            1 :=
            fun i => hcap_getn _ (by dsimp; omega)
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
  have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos_den : (0 : ℝ) < 1 + pcpSoundness := one_add_pcpSoundness_pos
  rw [div_le_iff₀ hpos_den]
  nlinarith

/-! ### 5. Theorem 5.1 and Corollary 5.1 -/

/-- **Theorem 5.1** (`arXiv:2009.12291`, Section 5): unless `P = NP`, for any constant
`k < 2 / (1 + ρ)`, dynamic minimum congestion cannot be approximated in polynomial time within
ratio `k` even when every commodity is restricted to at most two given paths. -/
theorem theorem_5_1 {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    {k : ℝ} (hk : k < 2 / (1 + pcpSoundness))
    (alg : EncodedTwoPathCongestionInstance → ℚ)
    (halg_poly : ComputableInPolyTime alg encEncodedTwoPathCongestionInstance encRat) :
    ¬IsTwoPathCongestionApprox alg (fun _ => k) := by
  intro happrox
  apply gapExactThreeSAT_pcpSoundness_notMem_PromiseP hPNP
  have hden_pos : (0 : ℝ) < 1 + pcpSoundness := one_add_pcpSoundness_pos
  have h2_gt1 : (1 : ℝ) < 2 / (1 + pcpSoundness) := by
    rw [one_lt_div hden_pos]; linarith [pcpSoundness_lt_one]
  let thresh : ℚ := 2 / (1 + (1 - pcpGapRat))
  have hthresh : (thresh : ℝ) = 2 / (1 + pcpSoundness) := by
    dsimp [thresh]; push_cast; rw [pcpGapRat_cast]; ring
  let dec : CNF ℕ → Bool := fun φ => decide (thresh ≤ alg (twoPathGadget φ))
  have hdec_poly : ComputableInPolyTime dec encCNF encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const thresh)
      (halg_poly.comp computableInPolyTime_twoPathGadget)
  refine mem_PromiseP_iff.mpr ⟨dec, hdec_poly, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [yes_GapExactThreeSAT] at hφ
    have hwf := twoPathGadget_wellFormed hφ.1
    have hge := twoPathGadget_optCongestion_ge hφ.1 hφ.2
    have hle := (isTwoPathCongestionApprox_iff.mp happrox _ hwf).1
    simp only [dec, decide_eq_true_eq]
    exact_mod_cast (show (thresh : ℝ) ≤ (alg (twoPathGadget φ) : ℝ) by linarith)
  · rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one] at hφ
    have hwf := twoPathGadget_wellFormed hφ.1
    have hle1 := twoPathGadget_optCongestion_le_one hφ.1 hφ.2
    have hub := (isTwoPathCongestionApprox_iff.mp happrox _ hwf).2
    have hopt_nn : 0 ≤ (twoPathGadget φ).optCongestion := by
      rw [EncodedTwoPathCongestionInstance.optCongestion_eq]
      exact minCongestion_nonneg _ _
    have halt : (alg (twoPathGadget φ) : ℝ) < (thresh : ℝ) := by
      have h1 : k * (twoPathGadget φ).optCongestion ≤ max 0 k * 1 :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hopt_nn).trans
          (mul_le_mul_of_nonneg_left hle1 (le_max_left _ _))
      have h2 : max 0 k < 2 / (1 + pcpSoundness) := max_lt (by positivity) hk
      linarith
    simp only [dec, decide_eq_false_iff_not, not_le]
    exact_mod_cast halt

/-- **Corollary 5.1** (`arXiv:2009.12291`, Section 5): unless `P = NP`, for any constant
`k < 2 / (1 + ρ)`, dynamic linear reservation cost cannot be approximated in polynomial time
within ratio `k` even when every commodity is restricted to at most two given paths. -/
theorem corollary_5_1 {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    {k : ℝ} (hk : k < 2 / (1 + pcpSoundness))
    (alg : EncodedTwoPathLinearCostInstance → List ℚ)
    (halg_poly : ComputableInPolyTime alg encEncodedTwoPathLinearCostInstance (encList encRat)) :
    ¬IsTwoPathLinearCostVectorApprox alg (fun _ => k) := by
  intro happrox
  have hden_pos : (0 : ℝ) < 1 + pcpSoundness := one_add_pcpSoundness_pos
  have h2_gt1 : (1 : ℝ) < 2 / (1 + pcpSoundness) := by
    rw [one_lt_div hden_pos]; linarith [pcpSoundness_lt_one]
  set k' : ℝ := max 1 k
  have hk'_pos : 0 < k' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk'_lt : k' < 2 / (1 + pcpSoundness) := max_lt h2_gt1 hk
  -- Pick rational `0 < eps ≤ 1` with `(1 + eps) * k' < 2 / (1 + ρ)`.
  obtain ⟨eps, heps_pos, heps_lt⟩ := exists_rat_btwn
    (show (0 : ℝ) < min 1 ((2 / (1 + pcpSoundness) - k') / (2 * k')) by
      exact lt_min zero_lt_one (div_pos (sub_pos.mpr hk'_lt) (by positivity)))
  have heps_le : eps ≤ 1 := by
    have : (eps : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le heps_lt (min_le_left _ _))
    exact_mod_cast this
  have hprod_lt : (1 + (eps : ℝ)) * k' < 2 / (1 + pcpSoundness) := by
    have h1 : (eps : ℝ) < (2 / (1 + pcpSoundness) - k') / (2 * k') :=
      lt_of_lt_of_le heps_lt (min_le_right _ _)
    have h2 : (eps : ℝ) * (2 * k') < 2 / (1 + pcpSoundness) - k' :=
      (lt_div_iff₀ (by positivity)).mp h1
    nlinarith
  have ⟨hcong_poly, hcong_approx⟩ := polytime_twoPath_congestion_of_linearCost_oracle
    (αLin := fun _ => k) (αCong := fun _ => k')
    halg_poly happrox (fun _ _ _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)
    (by exact_mod_cast heps_pos) heps_le
  exact theorem_5_1 hPNP hprod_lt _ hcong_poly hcong_approx

end Papers.arxiv_2009_12291
