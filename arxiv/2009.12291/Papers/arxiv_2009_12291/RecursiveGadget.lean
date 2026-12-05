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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2009_12291.RecursiveGadgetCut
public import Papers.arxiv_2009_12291.RecursiveGadgetRouting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Lemma 2.1, Theorem 2.1, and Corollary 2.1 (`arXiv:2009.12291`)

Proves well-formedness, soundness, completeness, **Lemma 2.1**, **Theorem 2.1**, and
**Corollary 2.1** for the recursive gadget reduction `gadgetReduction`.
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

/-! ### 4. Well-formedness, soundness, completeness, and Section 2 main theorems -/

private theorem toEncodedInstance_network_eq (G : GadgetState) :
    (toEncodedInstance G).network = G.toEncodedNetwork := by
  ext <;> simp

private theorem toEncodedInstance_edges_length (G : GadgetState) :
    (toEncodedInstance G).network.edges.length = G.edges.length := by
  simp

private theorem toEncodedInstance_commodities_length (G : GadgetState) :
    (toEncodedInstance G).network.commodities.length = G.commodities.length := by
  simp

private theorem isDynRoutable_congr {N₁ N₂ : EncodedNetwork} (hN : N₁ = N₂)
    {u : Fin N₁.edges.length → ℝ} {d : Fin N₁.commodities.length → ℝ} :
    IsDynRoutable N₁.toNatNetwork u d ↔
      IsDynRoutable N₂.toNatNetwork
        (u ∘ Fin.cast (by rw [hN])) (d ∘ Fin.cast (by rw [hN])) := by
  subst hN; simp

private theorem mem_toEncodedInstance_demandSet_iff (G : GadgetState) (hApos : 0 < G.numAux)
    (d : Fin (toEncodedInstance G).network.commodities.length → ℝ) :
    d ∈ (toEncodedInstance G).demandSet ↔
      ∃ ψ : Fin G.numAux → ℝ,
        ConeSat G (d ∘ Fin.cast (toEncodedInstance_commodities_length G).symm) ψ ∧
        ψ ⟨0, hApos⟩ = 1 := by
  have hH := toEncodedInstance_commodities_length G
  let d' : Fin G.commodities.length → ℝ := d ∘ Fin.cast hH.symm
  rw [EncodedCongestionInstance.demandSet_eq, EncodedPolytope.mem_demandSetAt_iff]
  have hsum : ∀ (c : LinearInequality) (ψ : Fin G.numAux → ℝ),
      (∑ h : Fin (toEncodedInstance G).network.commodities.length,
        (c.coeffs.getD h.1 0 : ℝ) * d h) +
      (∑ a : Fin (toEncodedInstance G).polytope.numAux,
        (c.coeffs.getD ((toEncodedInstance G).network.commodities.length + a.1) 0 : ℝ) *
          (ψ ∘ Fin.cast (toEncodedInstance_polytope_numAux G)) a) =
      (∑ h : Fin G.commodities.length, (c.coeffs.getD h.1 0 : ℝ) * d' h) +
      (∑ a : Fin G.numAux, (c.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) * ψ a) := by
    intro c ψ
    refine congrArg₂ (· + ·) (Fintype.sum_equiv (finCongr hH) _ _ fun _ => rfl) ?_
    rw [hH]
    exact Fintype.sum_equiv (finCongr (toEncodedInstance_polytope_numAux G)) _ _ fun _ => rfl
  constructor
  · rintro ⟨hd0, ψ₀, hψ₀⟩
    let ψ : Fin G.numAux → ℝ := ψ₀ ∘ Fin.cast (toEncodedInstance_polytope_numAux G).symm
    have hψ' : ∀ c ∈ (toEncodedInstance G).polytope.constraints,
        (∑ h : Fin G.commodities.length, (c.coeffs.getD h.1 0 : ℝ) * d' h) +
        (∑ a : Fin G.numAux, (c.coeffs.getD (G.commodities.length + a.1) 0 : ℝ) * ψ a) ≤
        (c.bound : ℝ) := by
      intro c hc
      have := hψ₀ c hc
      rwa [show ψ₀ = ψ ∘ Fin.cast (toEncodedInstance_polytope_numAux G) from by
        ext a; simp [ψ], hsum c ψ] at this
    have hhi := hψ' _ (by
      rw [toEncodedInstance_polytope_constraints]
      exact List.mem_append_right _ List.mem_cons_self)
    have hlo := hψ' _ (by
      rw [toEncodedInstance_polytope_constraints]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [sum_sparseRow d' ψ _ (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)] at hhi hlo
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      lt_self_iff_false, show G.commodities.length < G.commodities.length + G.numAux by omega,
      ↓reduceDIte, Nat.sub_self, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at hhi hlo
    exact ⟨ψ, ⟨fun h => hd0 _, fun c hc => hψ' c (by
      rw [toEncodedInstance_polytope_constraints]; exact List.mem_append_left _ hc)⟩, by linarith⟩
  · rintro ⟨ψ, hcs, hψ0⟩
    refine ⟨fun h => hcs.1 _, ψ ∘ Fin.cast (toEncodedInstance_polytope_numAux G), fun c hc => ?_⟩
    rw [hsum c ψ]
    rw [toEncodedInstance_polytope_constraints] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcs.2 c hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        (rw [sum_sparseRow d' ψ _ (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)]
         simp [hψ0, hApos])

/-- Every cone point `(d, ψ)` of `iterateGadget F k` with `ψ 0 ≥ 0` is dynamically routable with
some uniform constant multiple `C * ψ 0` of edge capacity. -/
private theorem cone_routable_bounded_cap (F : Compact3CNF) (hm : 2 ≤ F.clauses.length)
    (hvalid : ∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (d : Fin (iterateGadget F k).commodities.length → ℝ)
        (ψ : Fin (iterateGadget F k).numAux → ℝ),
        ConeSat (iterateGadget F k) d ψ → 0 ≤ ψ ⟨0, iterateGadget_numAux_pos F k⟩ →
        IsDynRoutable (iterateGadget F k).toEncodedNetwork.toNatNetwork
          (fun _ => C * ψ ⟨0, iterateGadget_numAux_pos F k⟩) d := by
  induction k with
  | zero =>
      refine ⟨1, zero_le_one, fun d ψ hcs _ => ?_⟩
      have h0 := hcs.2 ⟨[1, -1], 0⟩ (by simp [iterateGadget_zero, baseGadget_constraints])
      have h0' : (1 : ℝ) * d ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩ +
          (-1 : ℝ) * ψ ⟨0, by simp [iterateGadget_zero, baseGadget_numAux]⟩ ≤ 0 := by
        have hlenC : (iterateGadget F 0).commodities.length = 1 := by
          simp [iterateGadget_zero, baseGadget_commodities]
        have hlenA : (iterateGadget F 0).numAux = 1 := by
          simp [iterateGadget_zero, baseGadget_numAux]
        have heq1 : (∑ h : Fin (iterateGadget F 0).commodities.length,
            (([1, -1] : List ℤ).getD h.1 0 : ℝ) * d h) =
            (1 : ℝ) * d ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩ := by
          rw [Finset.sum_eq_single ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩]
          · simp
          · intro h _ hne; exact (hne (Fin.ext (by omega))).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have heq2 : (∑ a : Fin (iterateGadget F 0).numAux,
            (([1, -1] : List ℤ).getD ((iterateGadget F 0).commodities.length + a.1) 0 : ℝ) * ψ a) =
            (-1 : ℝ) * ψ ⟨0, by simp [iterateGadget_zero, baseGadget_numAux]⟩ := by
          rw [Finset.sum_eq_single ⟨0, by simp [iterateGadget_zero, baseGadget_numAux]⟩]
          · rw [hlenC]; simp
          · intro a _ hne; exact (hne (Fin.ext (by omega))).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [heq1, heq2] at h0; simpa using h0
      rw [isDynRoutable_iff]
      refine ⟨{
        fwd := fun h e => if h.1 = 0 ∧ e.1 = 0 then
          d ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩ else 0
        bwd := fun _ _ => 0
        fwd_nonneg := fun _ _ => by
          split_ifs
          · exact hcs.1 _
          · exact le_rfl
        bwd_nonneg := fun _ _ => le_rfl
        conserve := fun h v => by
          have hh : h = ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩ :=
            Fin.ext (by
              have := h.2; simp [iterateGadget_zero, baseGadget_commodities] at this; omega)
          have hse : ∀ (g : Fin (iterateGadget F 0).toEncodedNetwork.edges.length → ℝ),
              (∑ e, g e) = g ⟨0, by simp [iterateGadget_zero, baseGadget_edges]⟩ := by
            intro g
            rw [Finset.sum_eq_single ⟨0, by simp [iterateGadget_zero, baseGadget_edges]⟩]
            · intro e _ hne
              exact (hne (Fin.ext (by
                have := e.2; simp [iterateGadget_zero, baseGadget_edges] at this; omega))).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hse]
          have hes : (iterateGadget F 0).toEncodedNetwork.toNatNetwork.edgeSrc
              ⟨0, by simp [iterateGadget_zero, baseGadget_edges]⟩ = 0 := by
            simp [EncodedNetwork.toNatNetwork_edgeSrc, iterateGadget_zero, baseGadget_edges]
          have hed : (iterateGadget F 0).toEncodedNetwork.toNatNetwork.edgeDst
              ⟨0, by simp [iterateGadget_zero, baseGadget_edges]⟩ = 1 := by
            simp [EncodedNetwork.toNatNetwork_edgeDst, iterateGadget_zero, baseGadget_edges]
          have hcs0 : (iterateGadget F 0).toEncodedNetwork.toNatNetwork.commSrc h = 0 := by
            rw [hh]; simp [EncodedNetwork.toNatNetwork_commSrc, iterateGadget_zero,
              baseGadget_commodities]
          have hcd0 : (iterateGadget F 0).toEncodedNetwork.toNatNetwork.commDst h = 1 := by
            rw [hh]; simp [EncodedNetwork.toNatNetwork_commDst, iterateGadget_zero,
              baseGadget_commodities]
          rw [hes, hed, hcs0, hcd0, hh]
          simp only [↓reduceIte, and_self, sub_zero]
          split_ifs <;> ring
      }, fun e => by
        have he : e = ⟨0, by simp [iterateGadget_zero, baseGadget_edges]⟩ :=
          Fin.ext (by have := e.2; simp [iterateGadget_zero, baseGadget_edges] at this; omega)
        rw [RoutingFlow.edgeLoad_eq_sum,
          Finset.sum_eq_single ⟨0, by simp [iterateGadget_zero, baseGadget_commodities]⟩]
        · simp only [he, ↓reduceIte, and_self, add_zero]; linarith
        · intro h _ hne
          exact (hne (Fin.ext (by
            have := h.2; simp [iterateGadget_zero, baseGadget_commodities] at this; omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim⟩
  | succ k ihk =>
      obtain ⟨Ck, hCk, hroutk⟩ := ihk
      let Gk := iterateGadget F k
      let Gk' := iterateGadget F (k + 1)
      have hGkinv := iterateGadget_invariants F k
      have hstepk : Gk' = stepGadget F Gk := iterateGadget_succ F k
      have hHkpos : 0 < Gk.commodities.length := iterateGadget_commodities_length_pos F k
      have hAkpos : 0 < Gk.numAux := iterateGadget_numAux_pos F k
      have hHk' : Gk'.commodities.length =
          1 + 3 * F.clauses.length * Gk.commodities.length := by
        rw [hstepk, stepGadget_commodities_length]
      have hAk' : Gk'.numAux = 1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux := by
        rw [hstepk, stepGadget_numAux]
      have hH_lt : ∀ (idx : Fin (3 * F.clauses.length)) (t : Fin Gk.commodities.length),
          1 + idx.1 * Gk.commodities.length + t.1 <
            1 + 3 * F.clauses.length * Gk.commodities.length := fun idx t => by
        have h1 := Nat.mul_le_mul_right Gk.commodities.length
          (show idx.1 + 1 ≤ 3 * F.clauses.length by omega)
        rw [add_mul, one_mul] at h1; omega
      have hA_lt : ∀ (idx : Fin (3 * F.clauses.length)) (a : Fin Gk.numAux),
          1 + 2 * F.numVars + idx.1 * Gk.numAux + a.1 <
            1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux := fun idx a => by
        have h1 := Nat.mul_le_mul_right Gk.numAux
          (show idx.1 + 1 ≤ 3 * F.clauses.length by omega)
        rw [add_mul, one_mul] at h1; omega
      refine ⟨Ck + 1, by linarith, fun d ψ hcs _ => ?_⟩
      let dC : Fin (1 + 3 * F.clauses.length * Gk.commodities.length) → ℝ :=
        d ∘ Fin.cast hHk'.symm
      let ψC : Fin (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) → ℝ :=
        ψ ∘ Fin.cast hAk'.symm
      have hrow_sat : ∀ c ∈ (stepGadget F Gk).constraints,
          (∑ t : Fin (1 + 3 * F.clauses.length * Gk.commodities.length),
            (c.coeffs.getD t.1 0 : ℝ) * dC t) +
          (∑ a : Fin (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux),
            (c.coeffs.getD ((1 + 3 * F.clauses.length * Gk.commodities.length) +
              a.1) 0 : ℝ) * ψC a) ≤
          (c.bound : ℝ) := by
        intro c hc
        have := hcs.2 c (by
          rw [show iterateGadget F (k + 1) = stepGadget F Gk from hstepk]; exact hc)
        refine le_trans (le_of_eq ?_) this
        refine congrArg₂ (· + ·)
          (Fintype.sum_equiv (finCongr hHk') _ _ fun _ => rfl).symm ?_
        rw [hHk']; exact (Fintype.sum_equiv (finCongr hAk') _ _ fun _ => rfl).symm
      have hd0_le : dC ⟨0, by omega⟩ ≤
        ((F.clauses.length ^ (k + 1) : ℕ) : ℝ) * ψC ⟨0, by omega⟩ := by
        have htop := hrow_sat _ (by rw [stepGadget_constraints]; exact List.mem_cons_self)
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)] at htop
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show (0 : ℕ) < 1 + 3 * F.clauses.length * Gk.commodities.length by omega,
          show ¬(1 + 3 * F.clauses.length * Gk.commodities.length <
            1 + 3 * F.clauses.length * Gk.commodities.length) by omega,
          show 1 + 3 * F.clauses.length * Gk.commodities.length <
            (1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) by omega,
          ↓reduceDIte, Nat.sub_self, Int.cast_neg, Int.cast_natCast, Int.cast_zero,
          neg_mul] at htop
        rw [hGkinv.2.2.1, show (F.clauses.length * F.clauses.length ^ k : ℕ) =
          F.clauses.length ^ (k + 1) by rw [pow_succ, mul_comm]] at htop
        have hden : (1 : ℝ) ≤ (pcpGapDen : ℝ) := one_le_pcpGapDen_real
        have hd0_nn : 0 ≤ dC ⟨0, by omega⟩ := hcs.1 _
        nlinarith
      have hlit_nn : ∀ (t : ℕ) (_ : t < 2 * F.numVars), 0 ≤ ψC ⟨1 + t, by omega⟩ := by
        intro t ht
        have hmem : (⟨sparseRow ((1 + 3 * F.clauses.length * Gk.commodities.length) +
            (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux))
            [(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t, -1)], 0⟩ :
            LinearInequality) ∈ (stepGadget F Gk).constraints := by
          rw [stepGadget_constraints]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))))
        have hsat := hrow_sat _ hmem
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega)] at hsat
        have hn : ¬(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t <
            1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
        have ht' : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t <
            (1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hn,
          ht', ↓reduceDIte, Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero] at hsat
        have hi' : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t -
            (1 + 3 * F.clauses.length * Gk.commodities.length) = 1 + t := by omega
        simp only [hi'] at hsat; linarith
      have hlit_le : ∀ (t : ℕ) (_ : t < F.numVars),
          ψC ⟨1 + t, by omega⟩ + ψC ⟨1 + F.numVars + t, by omega⟩ = ψC ⟨0, by omega⟩ := by
        intro t ht
        have hmem1 : (⟨sparseRow ((1 + 3 * F.clauses.length * Gk.commodities.length) +
            (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux))
            [(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t, 1),
             (1 + 3 * F.clauses.length * Gk.commodities.length + 1 + F.numVars + t, 1),
             (1 + 3 * F.clauses.length * Gk.commodities.length, -1)], 0⟩ : LinearInequality) ∈
            (stepGadget F Gk).constraints := by
          rw [stepGadget_constraints]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
              List.mem_cons_self⟩))))
        have hmem2 : (⟨sparseRow ((1 + 3 * F.clauses.length * Gk.commodities.length) +
            (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux))
            [(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t, -1),
             (1 + 3 * F.clauses.length * Gk.commodities.length + 1 + F.numVars + t, -1),
             (1 + 3 * F.clauses.length * Gk.commodities.length, 1)], 0⟩ : LinearInequality) ∈
            (stepGadget F Gk).constraints := by
          rw [stepGadget_constraints]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
              List.mem_cons_of_mem _ List.mem_cons_self⟩))))
        have h1 := hrow_sat _ hmem1; have h2 := hrow_sat _ hmem2
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)] at h1
        rw [sum_sparseRow dC ψC _ (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)] at h2
        have hn1 : ¬(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t <
            1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
        have hn2 : ¬(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + F.numVars + t <
            1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
        have hn3 : ¬(1 + 3 * F.clauses.length * Gk.commodities.length <
            1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
        have ht1 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t <
            (1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by omega
        have ht2 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + F.numVars + t <
            (1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by omega
        have ht3 : 1 + 3 * F.clauses.length * Gk.commodities.length <
            (1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hn1, hn2, hn3, ht1, ht2, ht3, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul,
          neg_one_mul, Int.cast_zero, Nat.sub_self] at h1 h2
        have hi1 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + t -
            (1 + 3 * F.clauses.length * Gk.commodities.length) = 1 + t := by omega
        have hi2 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + F.numVars + t -
            (1 + 3 * F.clauses.length * Gk.commodities.length) = 1 + F.numVars + t := by omega
        simp only [hi1, hi2] at h1 h2; linarith
      obtain ⟨fST, hfST⟩ := exists_unitSTFlow F hm (k + 1)
      have hm_pos : (0 : ℝ) < ((F.clauses.length ^ (k + 1) : ℕ) : ℝ) := by positivity
      let fTop := fST.smul (a := dC ⟨0, by omega⟩ / ((F.clauses.length ^ (k + 1) : ℕ) : ℝ))
        (div_nonneg (hcs.1 _) hm_pos.le)
      have hcop : ∀ idx : Fin (3 * F.clauses.length),
          ∃ f : RoutingFlow Gk'.toEncodedNetwork.toNatNetwork (fun h =>
              if 1 + idx.1 * Gk.commodities.length ≤ h.1 ∧
                  h.1 < 1 + (idx.1 + 1) * Gk.commodities.length then
                dC ⟨h.1, hHk' ▸ h.2⟩ else 0),
            ∀ e, f.edgeLoad e ≤ if e.1 / Gk.edges.length =
              idx.1 then Ck * ψC ⟨0, by omega⟩ else 0 := by
        intro idx
        let i := idx.1 / 3; let j := idx.1 % 3
        have hi : i < F.clauses.length := by omega
        have hj : j < 3 := Nat.mod_lt _ (by omega)
        let l := clauseLit (F.clauses.getD i ((0, true), (0, true), (0, true))) j
        have hv : l.1 < F.numVars :=
          hvalid _ (list_getD_mem ((0, true), (0, true), (0, true)) hi) j hj
        let d_idx : Fin Gk.commodities.length → ℝ := fun t =>
          dC ⟨1 + idx.1 * Gk.commodities.length + t.1, hH_lt idx t⟩
        let ψ_idx : Fin Gk.numAux → ℝ := fun a =>
          ψC ⟨1 + 2 * F.numVars + idx.1 * Gk.numAux + a.1, hA_lt idx a⟩
        have hcs_idx : ConeSat Gk d_idx ψ_idx := by
          refine ⟨fun _ => hcs.1 _, fun c hc => ?_⟩
          have hmem :
              liftConstraint F.clauses.length F.numVars Gk.commodities.length Gk.numAux idx.1
                c ∈ (stepGadget F Gk).constraints := by
            rw [stepGadget_constraints]
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨idx.1, List.mem_range.mpr idx.2, List.mem_map.mpr ⟨c, hc,
                rfl⟩⟩))
          have hsat := hrow_sat _ hmem
          rw [eval_liftConstraint idx.2 (hGkinv.2.2.2.2.2.2 c hc).1 dC ψC,
            liftConstraint_eq] at hsat
          rw [(hGkinv.2.2.2.2.2.2 c hc).2]
          exact hsat
        have hbind : ψ_idx ⟨0, hAkpos⟩ =
          ψC ⟨litAuxIdx F.numVars l, by have := litAuxIdx_lt hv; omega⟩ := by
          have hidx_eq : 3 * i + j = idx.1 := by dsimp [i, j]; omega
          have hmem1 : (⟨sparseRow ((1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux))
              [(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + 2 * F.numVars +
                idx.1 * Gk.numAux, 1),
               (1 + 3 * F.clauses.length * Gk.commodities.length +
                 litAuxIdx F.numVars l, -1)], 0⟩ :
              LinearInequality) ∈ (stepGadget F Gk).constraints := by
            rw [stepGadget_constraints]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_self
          have hmem2 : (⟨sparseRow ((1 + 3 * F.clauses.length * Gk.commodities.length) +
              (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux))
              [(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + 2 * F.numVars +
                idx.1 * Gk.numAux, -1),
               (1 + 3 * F.clauses.length * Gk.commodities.length +
                 litAuxIdx F.numVars l, 1)], 0⟩ :
              LinearInequality) ∈ (stepGadget F Gk).constraints := by
            rw [stepGadget_constraints]
            refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
                ⟨j, List.mem_range.mpr hj, ?_⟩⟩)))
            rw [hidx_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have hA_b := hA_lt idx ⟨0, hAkpos⟩
          have h1 := hrow_sat _ hmem1; have h2 := hrow_sat _ hmem2
          rw [sum_sparseRow dC ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · dsimp at hA_b; omega
            · have := litAuxIdx_lt hv; omega)] at h1
          rw [sum_sparseRow dC ψC _ (by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · dsimp at hA_b; omega
            · have := litAuxIdx_lt hv; omega)] at h2
          have hn1 : ¬(1 + 3 * F.clauses.length * Gk.commodities.length + 1 + 2 * F.numVars +
              idx.1 * Gk.numAux < 1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
          have hn2 : ¬(1 + 3 * F.clauses.length * Gk.commodities.length +
            litAuxIdx F.numVars l <
              1 + 3 * F.clauses.length * Gk.commodities.length) := by omega
          have ht1 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + 2 * F.numVars +
              idx.1 * Gk.numAux < (1 + 3 * F.clauses.length * Gk.commodities.length) +
                (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by
            dsimp at hA_b; omega
          have ht2 : 1 + 3 * F.clauses.length * Gk.commodities.length +
              litAuxIdx F.numVars l < (1 + 3 * F.clauses.length * Gk.commodities.length) +
                (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux) := by
            have := litAuxIdx_lt hv; omega
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hn1, hn2, ht1, ht2, ↓reduceDIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
            Int.cast_zero] at h1 h2
          have hi1 : 1 + 3 * F.clauses.length * Gk.commodities.length + 1 + 2 * F.numVars +
              idx.1 * Gk.numAux - (1 + 3 * F.clauses.length * Gk.commodities.length) =
              1 + 2 * F.numVars + idx.1 * Gk.numAux := by omega
          have hi2 : 1 + 3 * F.clauses.length * Gk.commodities.length + litAuxIdx F.numVars l -
              (1 + 3 * F.clauses.length * Gk.commodities.length) = litAuxIdx F.numVars l := by
            omega
          simp only [hi1, hi2] at h1 h2
          have hψ0_eq : ψ_idx ⟨0, hAkpos⟩ =
              ψC ⟨1 + 2 * F.numVars + idx.1 * Gk.numAux, hA_lt idx ⟨0, hAkpos⟩⟩ := rfl
          rw [hψ0_eq]; linarith
        have hψi_nn : 0 ≤ ψ_idx ⟨0, hAkpos⟩ := by
          rw [hbind]; simp only [litAuxIdx_eq]; split_ifs
          · exact hlit_nn l.1 (by omega)
          · rw [show (⟨1 + F.numVars + l.1, by omega⟩ :
                Fin (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux)) =
                ⟨1 + (F.numVars + l.1), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hlit_nn (F.numVars + l.1) (by omega)
        have hψi_le : ψ_idx ⟨0, hAkpos⟩ ≤ ψC ⟨0, by omega⟩ := by
          rw [hbind]
          have hs := hlit_le l.1 hv
          have h1 := hlit_nn l.1 (by omega)
          have h2 : 0 ≤ ψC ⟨1 + F.numVars + l.1, by omega⟩ := by
            rw [show (⟨1 + F.numVars + l.1, by omega⟩ :
                Fin (1 + 2 * F.numVars + 3 * F.clauses.length * Gk.numAux)) =
                ⟨1 + (F.numVars + l.1), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hlit_nn (F.numVars + l.1) (by omega)
          simp only [litAuxIdx_eq]; split_ifs <;> linarith
        obtain ⟨f_idx, hf_idx⟩ := isDynRoutable_iff.mp (hroutk d_idx ψ_idx hcs_idx hψi_nn)
        obtain ⟨fL, hfL⟩ := exists_liftCopyFlow F hm k idx f_idx
        refine ⟨flowCongr fL (fun h => by
          dsimp; split_ifs with hlt
          · dsimp only [d_idx, dC, Function.comp_apply]; congr 1; ext
            dsimp only [Gk, Fin.val_cast]; omega
          · rfl), fun e => ?_⟩
        rw [edgeLoad_flowCongr, hfL e]
        split_ifs
        · exact (hf_idx _).trans (mul_le_mul_of_nonneg_left hψi_le hCk)
        · exact le_rfl
      choose fL hfL using hcop
      rw [isDynRoutable_iff]
      refine ⟨flowCongr (fTop.add (flowFinsetSum Finset.univ fL)) fun h => ?_, fun e => ?_⟩
      · by_cases hh0 : h.1 = 0
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hh0, ↓reduceIte]
          have h2 : (∑ idx : Fin (3 * F.clauses.length),
              if 1 + idx.1 * Gk.commodities.length ≤ 0 ∧
                0 < 1 + (idx.1 + 1) * Gk.commodities.length then
                dC ⟨0, by omega⟩ else 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp
          rw [h2, add_zero, div_mul_cancel₀ _ hm_pos.ne']
          dsimp [dC, Function.comp_apply]; congr 1; ext; exact hh0.symm
        · set idx₀ : Fin (3 * F.clauses.length) := ⟨(h.1 - 1) / Gk.commodities.length, by
            have hlt_h : h.1 < 1 + 3 * F.clauses.length * Gk.commodities.length :=
              lt_of_lt_of_eq h.2 hHk'
            exact (Nat.div_lt_iff_lt_mul hHkpos).mpr (by omega)⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hh0, ↓reduceIte,
            mul_zero, zero_add]
          rw [Finset.sum_eq_single idx₀]
          · have hlt : 1 + idx₀.1 * Gk.commodities.length ≤ h.1 ∧
                h.1 < 1 + (idx₀.1 + 1) * Gk.commodities.length := by
              have hdm := Nat.div_add_mod (h.1 - 1) Gk.commodities.length
              rw [mul_comm] at hdm
              have hml := Nat.mod_lt (h.1 - 1) hHkpos
              have hm1 : (idx₀.1 + 1) * Gk.commodities.length =
                  idx₀.1 * Gk.commodities.length + Gk.commodities.length := by ring
              dsimp [idx₀] at hm1 ⊢; constructor <;> omega
            simp only [hlt, and_self, ↓reduceIte, dC, Function.comp_apply]; rfl
          · intro idx _ hne
            have hnot : ¬(1 + idx.1 * Gk.commodities.length ≤ h.1 ∧
                h.1 < 1 + (idx.1 + 1) * Gk.commodities.length) := by
              rintro ⟨ha, hb⟩; apply hne; ext; dsimp [idx₀]
              have := Nat.div_eq_of_lt_le (show idx.1 * Gk.commodities.length ≤ h.1 - 1 by omega)
                (show h.1 - 1 < (idx.1 + 1) * Gk.commodities.length by omega)
              omega
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [edgeLoad_flowCongr]
        refine (edgeLoad_add_le _ _ _).trans ?_
        have htop_load : fTop.edgeLoad e ≤ ψC ⟨0, by omega⟩ := by
          rw [edgeLoad_smul]
          calc (dC ⟨0, by omega⟩ / ((F.clauses.length ^ (k + 1) : ℕ) : ℝ)) * fST.edgeLoad e
              ≤ (dC ⟨0, by omega⟩ / ((F.clauses.length ^ (k + 1) : ℕ) : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (hfST e) (div_nonneg (hcs.1 _) hm_pos.le)
            _ ≤ ψC ⟨0, by omega⟩ := by rw [mul_one, div_le_iff₀ hm_pos]; linarith
        have hcop_load : (flowFinsetSum Finset.univ fL).edgeLoad e ≤ Ck * ψC ⟨0, by omega⟩ := by
          refine (edgeLoad_flowFinsetSum_le _ _ _).trans ?_
          have hEposk : 0 < Gk.edges.length := by rw [hGkinv.2.1]; positivity
          have hEk' : Gk'.edges.length = 3 * F.clauses.length * Gk.edges.length := by
            rw [(iterateGadget_invariants F (k + 1)).2.1, hGkinv.2.1, pow_succ, mul_comm]
          have hidx : e.1 / Gk.edges.length < 3 * F.clauses.length :=
            (Nat.div_lt_iff_lt_mul hEposk).mpr (lt_of_lt_of_eq e.2 hEk')
          rw [Finset.sum_eq_single ⟨e.1 / Gk.edges.length, hidx⟩]
          · simpa using hfL ⟨e.1 / Gk.edges.length, hidx⟩ e
          · intro idx _ hne
            have hne' : e.1 / Gk.edges.length ≠ idx.1 := fun h => hne (Fin.ext h.symm)
            have h0 := hfL idx e; simp only [hne', ↓reduceIte] at h0
            exact le_antisymm h0 ((fL idx).edgeLoad_nonneg e)
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hψ0_eq : ψC ⟨0, by omega⟩ = ψ ⟨0, iterateGadget_numAux_pos F (k + 1)⟩ := rfl
        rw [hψ0_eq] at htop_load hcop_load
        linarith

/-- `gadgetReduction γ φ` is well-formed for every exact-3-CNF `φ` and every `γ : ℕ`. -/
theorem gadgetReduction_wellFormed (γ : ℕ) {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    (gadgetReduction γ φ).WellFormed := by
  rw [gadgetReduction_eq, EncodedCongestionInstance.wellFormed_iff,
    EncodedNetwork.validEndpoints_iff]
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hvalid := hFp.2.2.1
  set G := iterateGadget F γ
  have hinv := iterateGadget_invariants F γ
  have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
  have hpin_iff := mem_toEncodedInstance_demandSet_iff G hApos
  have hH := toEncodedInstance_commodities_length G
  have hE := toEncodedInstance_edges_length G
  have hnet := toEncodedInstance_network_eq G
  obtain ⟨M, hM, hMb⟩ := coneSat_bounded F hm hvalid γ
  obtain ⟨ψ0, hcs0, hψ0⟩ := exists_coneSat_zero F hm hvalid γ 1 zero_le_one
  refine ⟨⟨fun e he => by
      simp only [toEncodedInstance_network] at he ⊢
      exact ⟨(hinv.2.2.2.1 e he).1, (hinv.2.2.2.1 e he).2.1⟩,
      fun h hh => by
      simp only [toEncodedInstance_network] at hh ⊢
      exact ⟨(hinv.2.2.2.2.1 h hh).1, (hinv.2.2.2.2.1 h hh).2.1⟩⟩,
    by rw [hE, hinv.2.1]; positivity,
    by simp [List.length_replicate],
    fun q hq => by
      rw [toEncodedInstance_capacities, List.mem_replicate] at hq
      rw [hq.2]; norm_num,
    by simp,
    ⟨0, (hpin_iff 0).mpr ⟨ψ0, by simpa using hcs0, hψ0⟩⟩,
    ?_,
    ?_⟩
  · -- Boundedness of `demandSet`: every `d ∈ demandSet` has `0 ≤ d h ≤ M`.
    rw [Metric.isBounded_iff_subset_closedBall
      (0 : Fin (toEncodedInstance G).network.commodities.length → ℝ)]
    refine ⟨M, fun d hd => ?_⟩
    obtain ⟨ψ, hcs, hψ1⟩ := (hpin_iff d).mp hd
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hM]
    intro h
    have hnn : 0 ≤ d h := by simpa using hcs.1 (Fin.cast hH h)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have := hMb _ ψ hcs (by linarith) (Fin.cast hH h)
    simpa [hψ1] using this
  · -- Nonemptiness of `capSet`: follows immediately from `cone_routable_bounded_cap`.
    rw [EncodedCongestionInstance.capSet_eq]
    obtain ⟨Ccap, hCcap, hrout⟩ := cone_routable_bounded_cap F hm hvalid γ
    refine ⟨fun _ => Ccap, mem_dynCapSet_iff.mpr ⟨fun _ => hCcap, fun d hd => ?_⟩⟩
    obtain ⟨ψ, hcs, hψ1⟩ := (hpin_iff d).mp hd
    have hrout' := hrout _ ψ hcs (by linarith)
    rw [isDynRoutable_congr hnet]
    have hc_eq : ((fun _ : Fin (toEncodedInstance G).network.edges.length => Ccap) ∘
        Fin.cast (by rw [hnet])) = (fun _ => Ccap * ψ ⟨0, hApos⟩) := by
      funext _; simp [hψ1]
    rw [hc_eq]; exact hrout'

/-- **Lemma 2.1, soundness direction**: if `1 - ρ ≤ φ.unsatVal` (and `∀ c ∈ φ, c.length = 3`),
then `optCongestion (gadgetReduction γ φ) ≤ 1`. -/
theorem gadgetReduction_optCongestion_le_one (γ : ℕ) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length = 3) (hunsat : 1 - pcpSoundness ≤ φ.unsatVal) :
    (gadgetReduction γ φ).optCongestion ≤ 1 := by
  rw [gadgetReduction_eq, EncodedCongestionInstance.optCongestion_eq]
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
  have hF_unsat : ∀ σ : ℕ → Bool, F.clauses.length ≤ pcpGapDen * F.countUnsat σ := by
    intro σ
    obtain ⟨τ, hτ⟩ := hFp.2.2.2.2 σ
    have h1 : 1 - pcpSoundness ≤ (normCNF φ).unsatVal := by
      rw [normCNF_unsatVal_eq hne]; exact hunsat
    have h2 : (normCNF φ).unsatVal ≤ ((normCNF φ).countUnsat τ : ℝ) / ((normCNF φ).length : ℝ) :=
      (normCNF φ).unsatVal_le τ
    have h3' : 1 - pcpSoundness ≤ (F.countUnsat σ : ℝ) / (F.clauses.length : ℝ) := by
      have hlen : (normCNF φ).length = F.clauses.length := by
        simp [F, compact3CNFOfCNF_clauses, CNF.compact, CNF.relabel]
      dsimp only [F]
      rw [hτ, ← hlen]; exact h1.trans h2
    have hlen_pos : (0 : ℝ) < (F.clauses.length : ℝ) := by positivity
    rw [one_sub_pcpSoundness_eq_inv_den, le_div_iff₀ hlen_pos, one_div_mul_eq_div,
      div_le_iff₀ pcpGapDen_pos_real] at h3'
    exact_mod_cast (by linarith : (F.clauses.length : ℝ) ≤ (pcpGapDen : ℝ) * (F.countUnsat σ : ℝ))
  set G := iterateGadget F γ
  have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
  have hnet := toEncodedInstance_network_eq G
  have hu_mem : (fun _ : Fin (toEncodedInstance G).network.edges.length => (1 : ℝ)) ∈
      (toEncodedInstance G).capSet := by
    rw [EncodedCongestionInstance.capSet_eq, mem_dynCapSet_iff]
    refine ⟨fun _ => zero_le_one, fun d hd => ?_⟩
    obtain ⟨ψ, hcs, hψ0⟩ := (mem_toEncodedInstance_demandSet_iff G hApos d).mp hd
    have hrout := cone_routable_of_unsat F hm hvalid hF_unsat γ _ ψ hcs (by linarith)
    rw [isDynRoutable_congr hnet]
    have hψ0' : ψ ⟨0, hApos⟩ = 1 := hψ0
    rw [hψ0'] at hrout
    exact hrout
  refine minCongestion_le zero_le_one hu_mem fun e => ?_
  rw [EncodedCongestionInstance.capacityVec_eq_getD, toEncodedInstance_capacities,
    list_getD_eq_getElem _ _ (by
      rw [List.length_replicate, ← toEncodedInstance_edges_length G]; exact e.2),
    List.getElem_replicate]
  norm_num

/-- **Lemma 2.1, completeness direction**: if `φ` is a satisfiable exact-3-CNF, then
`1 + γ * (1 - ρ) ≤ optCongestion (gadgetReduction γ φ)`. -/
theorem gadgetReduction_optCongestion_ge (γ : ℕ) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length = 3) (hsat : φ.Satisfiable) :
    1 + (γ : ℝ) * (1 - pcpSoundness) ≤ (gadgetReduction γ φ).optCongestion := by
  have hwf := gadgetReduction_wellFormed γ h3
  rw [gadgetReduction_eq] at hwf ⊢
  rw [EncodedCongestionInstance.optCongestion_eq, minCongestion_eq_sInf]
  set F := compact3CNFOfCNF φ
  have hFp := compact3CNFOfCNF_props h3
  have hm : 2 ≤ F.clauses.length := hFp.1
  have hvalid := hFp.2.2.1
  obtain ⟨σ, hσ⟩ := hFp.2.2.2.1.mpr hsat
  let G := iterateGadget F γ
  obtain ⟨C, d, ψ, _, _, hcs, hψ0, hcardC, hdemC⟩ :=
    exists_cut_and_demand_of_sat F hm hvalid hσ γ
  have hApos : 0 < G.numAux := iterateGadget_numAux_pos F γ
  have hH := toEncodedInstance_commodities_length G
  have hnet := toEncodedInstance_network_eq G
  have hd_mem : (d ∘ Fin.cast hH) ∈ (toEncodedInstance G).demandSet := by
    refine (mem_toEncodedInstance_demandSet_iff G hApos _).mpr ⟨ψ, ?_, hψ0⟩
    have hd_eq : (d ∘ Fin.cast hH) ∘ Fin.cast hH.symm = d := funext fun _ => rfl
    rw [hd_eq]; exact hcs
  rw [← pcpGapRat_cast]
  refine le_csInf (primalCongestionSet_nonempty (EncodedCongestionInstance.capacityVec_pos hwf)
    ((EncodedCongestionInstance.wellFormed_iff _).mp hwf).2.2.2.2.2.2.2) ?_
  rintro β ⟨_, u, hu, hle⟩
  rw [EncodedCongestionInstance.capSet_eq] at hu
  have hrout := (isDynRoutable_congr hnet).mp ((mem_dynCapSet_iff.mp hu).2 _ hd_mem)
  have hcut := cut_lower_bound_ne hrout (by simpa [Function.comp_assoc] using hcs.1) C
  have hdem_eq :
      (∑ k ∈ Finset.univ.filter fun k : Fin G.commodities.length =>
        (G.toEncodedNetwork.toNatNetwork.commSrc k ∈ C) ≠
        (G.toEncodedNetwork.toNatNetwork.commDst k ∈ C),
        ((d ∘ Fin.cast hH) ∘ Fin.cast (by rw [hnet])) k) =
      ∑ k ∈ Finset.univ.filter fun k : Fin G.commodities.length =>
        (G.toEncodedNetwork.toNatNetwork.commSrc k ∈ C) ≠
        (G.toEncodedNetwork.toNatNetwork.commDst k ∈ C), d k :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hdem_eq] at hcut
  have hcap_bound :
      (∑ e ∈ Finset.univ.filter fun e : Fin G.edges.length =>
        (G.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C) ≠
        (G.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C),
        (u ∘ Fin.cast (by rw [hnet])) e) ≤
      ((F.clauses.length ^ γ : ℕ) : ℝ) * β := by
    calc (∑ e ∈ Finset.univ.filter fun e : Fin G.edges.length =>
          (G.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C) ≠
          (G.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C),
          (u ∘ Fin.cast (by rw [hnet])) e)
        ≤ ∑ _e ∈ Finset.univ.filter fun e : Fin G.edges.length =>
            (G.toEncodedNetwork.toNatNetwork.edgeSrc e ∈ C) ≠
            (G.toEncodedNetwork.toNatNetwork.edgeDst e ∈ C), β := by
          refine Finset.sum_le_sum fun e _ => ?_
          have he := hle (Fin.cast (by rw [hnet]) e)
          have hce : (toEncodedInstance G).capacityVec (Fin.cast (by rw [hnet]) e) = 1 := by
            rw [EncodedCongestionInstance.capacityVec_eq_getD, toEncodedInstance_capacities,
              list_getD_eq_getElem _ _ (by rw [List.length_replicate, Fin.val_cast]; exact e.2),
              List.getElem_replicate]
            norm_num
          rw [hce, one_mul] at he; exact he
      _ = ((F.clauses.length ^ γ : ℕ) : ℝ) * β := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          dsimp only [G]; rw [hcardC]
  have hpos : (0 : ℝ) < ((F.clauses.length ^ γ : ℕ) : ℝ) := by positivity
  nlinarith

/-- **Lemma 2.1** (`arXiv:2009.12291`, Section 2): for every `γ : ℕ`, `gadgetReduction γ` is
polynomial-time computable from 3-SAT formulas to well-formed dynamic minimum-congestion instances
with `|V(G_γ)| = O(m^γ)`, `|E(G_γ)| = O(m^γ)`, polytope size `O(m^(c γ))` (indeed `O(|V(G_γ)|^7)`
for `γ ≥ 1`), and congestion gap `1` vs `1 + γ (1 - ρ)`. -/
theorem lemma_2_1 (γ : ℕ) :
    ComputableInPolyTime (gadgetReduction γ) encCNF encEncodedCongestionInstance ∧
    (∃ C : ℕ, ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length = 3) →
      (gadgetReduction γ φ).WellFormed ∧
      (gadgetReduction γ φ).network.numVertices ≤ C * (φ.length + 1) ^ γ ∧
      (gadgetReduction γ φ).network.edges.length ≤ C * (φ.length + 1) ^ γ ∧
      polytopeEncodingSize (gadgetReduction γ φ).polytope ≤ C * (φ.length + 1) ^ (3 * γ + 4)) ∧
    (∀ φ : CNF ℕ, φ ∈ (GapExactThreeSAT pcpSoundness).yes →
      1 + (γ : ℝ) * (1 - pcpSoundness) ≤ (gadgetReduction γ φ).optCongestion) ∧
    (∀ φ : CNF ℕ, φ ∈ (GapExactThreeSAT pcpSoundness).no →
      (gadgetReduction γ φ).optCongestion ≤ 1) := by
  refine ⟨computableInPolyTime_gadgetReduction γ, ?_, ?_, ?_⟩
  · refine ⟨9000000 * 10 ^ (3 * γ + 4), fun φ h3 => ?_⟩
    set F := compact3CNFOfCNF φ
    have hFp := compact3CNFOfCNF_props h3
    have hm : 2 ≤ F.clauses.length := hFp.1
    have hr : F.numVars ≤ 3 * F.clauses.length := hFp.2.1.le
    have hFm_le : F.clauses.length ≤ 2 * (φ.length + 1) := by
      have : F.clauses.length = (normCNF φ).length := by
        simp [F, compact3CNFOfCNF_clauses, CNF.compact, CNF.relabel]
      rw [this, normCNF_eq_ite]; split_ifs <;> simp <;> omega
    have h3m_le : 3 * F.clauses.length + 1 ≤ 10 * (φ.length + 1) := by omega
    refine ⟨gadgetReduction_wellFormed γ h3, ?_, ?_, ?_⟩
    · by_cases hγ0 : γ = 0
      · subst hγ0
        rw [gadgetReduction_eq, toEncodedInstance_network]; simp
      · have hv := ((numVertices_iterateGadget_le F hm γ).2.1 (by omega)).2
        have h1 : (3 * F.clauses.length) ^ γ ≤ (10 * (φ.length + 1)) ^ γ :=
          Nat.pow_le_pow_left (by omega) γ
        have h2 : 10 ^ γ ≤ 9000000 * 10 ^ (3 * γ + 4) :=
          (Nat.pow_le_pow_right (by omega) (by omega : γ ≤ 3 * γ + 4)).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        calc (gadgetReduction γ φ).network.numVertices
            = (iterateGadget F γ).numVertices := by
              rw [gadgetReduction_eq, toEncodedInstance_network]
          _ ≤ (3 * F.clauses.length) ^ γ := hv
          _ ≤ 10 ^ γ * (φ.length + 1) ^ γ := by rw [← mul_pow]; exact h1
          _ ≤ 9000000 * 10 ^ (3 * γ + 4) * (φ.length + 1) ^ γ := Nat.mul_le_mul_right _ h2
    · have he := (iterateGadget_invariants F γ).2.1
      have h1 : (3 * F.clauses.length) ^ γ ≤ (10 * (φ.length + 1)) ^ γ :=
        Nat.pow_le_pow_left (by omega) γ
      have h2 : 10 ^ γ ≤ 9000000 * 10 ^ (3 * γ + 4) :=
        (Nat.pow_le_pow_right (by omega) (by omega : γ ≤ 3 * γ + 4)).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      calc (gadgetReduction γ φ).network.edges.length
          = (iterateGadget F γ).edges.length := by
            rw [gadgetReduction_eq, toEncodedInstance_network]
        _ = (3 * F.clauses.length) ^ γ := he
        _ ≤ 10 ^ γ * (φ.length + 1) ^ γ := by rw [← mul_pow]; exact h1
        _ ≤ 9000000 * 10 ^ (3 * γ + 4) * (φ.length + 1) ^ γ := Nat.mul_le_mul_right _ h2
    · -- Bound `polytopeEncodingSize` by `9000000 * (3 * m + 1) ^ (3 * γ + 4)`.
      set G := iterateGadget F γ
      set B := 3 * F.clauses.length + 1
      have hB_pos : 1 ≤ B := by omega
      have hG_enc := length_encGadgetState_iterate_le F hm hr γ γ le_rfl
      have hH_le : G.commodities.length ≤ (encGadgetState G).length := by
        have h1 := SizedListEncoding.length_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) G.commodities
        have h2 := encGadgetState_commodities_length_le G; omega
      have hA_le : G.numAux ≤ (encGadgetState G).length := by
        have h2 := encGadgetState_numAux_length_le G
        simp only [encUnary_apply, List.length_replicate] at h2; exact h2
      have hC_le : (encList encLinearInequality G.constraints).length ≤ (encGadgetState G).length :=
        encGadgetState_constraints_length_le G
      set tot := G.commodities.length + G.numAux
      have hpin_le (v b : ℤ) (hv : v.natAbs ≤ 1) (hb : b.natAbs ≤ 1) :
          (encLinearInequality ⟨sparseRow tot [(G.commodities.length, v)], b⟩).length ≤
            10 * tot + 20 := by
        have hrow : (encList encIntBin (sparseRow tot [(G.commodities.length, v)])).length ≤
          5 * tot := by
          refine (length_encList_le encIntBin _ (b := 2) fun z hz => ?_).trans ?_
          · rw [sparseRow_eq] at hz
            simp only [List.mem_map] at hz; obtain ⟨col, _, rfl⟩ := hz
            simp only [List.foldl_cons, List.foldl_nil, zero_add]
            split_ifs
            · rw [length_encIntBin v]
              have : v.natAbs.size ≤ 1 := Nat.size_le.mpr (by omega)
              omega
            · rw [length_encIntBin 0]; simp
          · rw [sparseRow_length]; omega
        have hb_len : (encIntBin b).length ≤ 2 := by
          rw [length_encIntBin b]
          have : b.natAbs.size ≤ 1 := Nat.size_le.mpr (by omega)
          omega
        simp only [encLinearInequality_apply, encLinearInequalityFields, length_encPair]; omega
      have henc_app : ∀ (l1 l2 : List LinearInequality),
          (encList encLinearInequality (l1 ++ l2)).length =
            (encList encLinearInequality l1).length + (encList encLinearInequality l2).length := by
        intro l1 l2
        induction l1 with
        | nil => simp [encList_nil]
        | cons x xs ih =>
            simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
      have hcons_app :
          (encList encLinearInequality (G.constraints ++
            [⟨sparseRow tot [(G.commodities.length, 1)], 1⟩,
             ⟨sparseRow tot [(G.commodities.length, -1)], -1⟩])).length ≤
          (encList encLinearInequality G.constraints).length + 40 * tot + 84 := by
        rw [henc_app]
        have h1 := hpin_le 1 1 (by decide) (by decide)
        have h2 := hpin_le (-1) (-1) (by decide) (by decide)
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        omega
      have hnat_h : (encNat G.commodities.length).length ≤ G.commodities.length + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; have :=
          Nat.size_le_self G.commodities.length; omega
      have hnat_a : (encNat G.numAux).length ≤ G.numAux + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; have := Nat.size_le_self G.numAux; omega
      have hpoly_le : polytopeEncodingSize (gadgetReduction γ φ).polytope ≤
          85 * (encGadgetState G).length + 110 := by
        rw [polytopeEncodingSize_eq, gadgetReduction_eq, encEncodedPolytope_apply,
          encEncodedPolytopeFields, length_encPair, length_encPair,
          toEncodedInstance_polytope_numDemands, toEncodedInstance_polytope_numAux,
          toEncodedInstance_polytope_constraints]
        change 2 * (encNat G.commodities.length).length + 1 + (2 * (encNat G.numAux).length + 1 +
          (encList encLinearInequality (G.constraints ++
            [⟨sparseRow tot [(G.commodities.length, 1)], 1⟩,
             ⟨sparseRow tot [(G.commodities.length, -1)], -1⟩])).length) ≤ _
        dsimp only [tot] at hcons_app ⊢; omega
      have hG_enc' : (encGadgetState G).length ≤ 100000 * B ^ (3 * γ + 4) := hG_enc
      have hB_ge : 1 ≤ B ^ (3 * γ + 4) := Nat.one_le_pow _ _ hB_pos
      have hB_pow : B ^ (3 * γ + 4) ≤ 10 ^ (3 * γ + 4) * (φ.length + 1) ^ (3 * γ + 4) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h3m_le _
      calc polytopeEncodingSize (gadgetReduction γ φ).polytope
          ≤ 85 * (encGadgetState G).length + 110 := hpoly_le
        _ ≤ 85 * (100000 * B ^ (3 * γ + 4)) + 110 * B ^ (3 * γ + 4) := by
            have := Nat.mul_le_mul_left 85 hG_enc'
            have := Nat.mul_le_mul_left 110 hB_ge
            omega
        _ = 8500110 * B ^ (3 * γ + 4) := by ring
        _ ≤ 9000000 * (10 ^ (3 * γ + 4) * (φ.length + 1) ^ (3 * γ + 4)) :=
            Nat.mul_le_mul (by omega) hB_pow
        _ = 9000000 * 10 ^ (3 * γ + 4) * (φ.length + 1) ^ (3 * γ + 4) := by ring
  · intro φ hφ
    rw [yes_GapExactThreeSAT] at hφ
    exact gadgetReduction_optCongestion_ge γ hφ.1 hφ.2
  · intro φ hφ
    rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one] at hφ
    exact gadgetReduction_optCongestion_le_one γ hφ.1 hφ.2

/-- **Theorem 2.1 (strong polynomial-size polytope form)** (`arXiv:2009.12291`): unless `P = NP`,
for every constant `α`, there exists a constant `C` such that no polynomial-time algorithm
approximates dynamic minimum congestion within factor `α` even on well-formed instances whose
extended-formulation encoding size is at most `C * |V(G)| ^ 7`. -/
theorem theorem_2_1_polySize {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    (α : ℝ) :
    ∃ C : ℕ, ∀ alg : EncodedCongestionInstance → ℚ,
      ComputableInPolyTime alg encEncodedCongestionInstance encRat →
      ¬(∀ inst : EncodedCongestionInstance, inst.WellFormed →
        polytopeEncodingSize inst.polytope ≤ C * inst.network.numVertices ^ 7 →
        inst.optCongestion ≤ (alg inst : ℝ) ∧ (alg inst : ℝ) ≤ α * inst.optCongestion) := by
  -- Pick `γ ≥ 1` such that `max 1 α < 1 + γ * (1 - ρ)`.
  obtain ⟨γ0, hγ0⟩ := exists_nat_gt (max 0 α / (1 - pcpSoundness))
  set γ : ℕ := γ0 + 1
  have hgap : max 0 α < (γ : ℝ) * (1 - pcpSoundness) := by
    have hpos : 0 < 1 - pcpSoundness := by linarith [pcpSoundness_lt_one]
    have hlt : max 0 α / (1 - pcpSoundness) < (γ : ℝ) := by
      have : (γ0 : ℝ) < (γ : ℝ) := by dsimp [γ]; push_cast; linarith
      linarith
    exact (div_lt_iff₀ hpos).mp hlt
  obtain ⟨C, hC⟩ := polytopeEncodingSize_gadgetReduction_le γ (by omega)
  refine ⟨C, fun alg halg_poly halg_approx => ?_⟩
  apply gapExactThreeSAT_pcpSoundness_notMem_PromiseP hPNP
  -- Threshold `thresh = 1 + γ * pcpGapRat` in `ℚ`:
  let thresh : ℚ := 1 + (γ : ℚ) * pcpGapRat
  let dec : CNF ℕ → Bool := fun φ => decide (thresh ≤ alg (gadgetReduction γ φ))
  have hdec_poly : ComputableInPolyTime dec encCNF encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const thresh)
      (halg_poly.comp (computableInPolyTime_gadgetReduction γ))
  refine mem_PromiseP_iff.mpr ⟨dec, hdec_poly, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [yes_GapExactThreeSAT] at hφ
    have hwf := gadgetReduction_wellFormed γ hφ.1
    have hge := gadgetReduction_optCongestion_ge γ hφ.1 hφ.2
    have hle := (halg_approx _ hwf (hC φ hφ.1)).1
    have hthr : (thresh : ℝ) ≤ (alg (gadgetReduction γ φ) : ℝ) := by
      have : (thresh : ℝ) = 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        dsimp [thresh]; push_cast; rw [pcpGapRat_cast]
      linarith
    simp only [dec, decide_eq_true_eq]
    exact_mod_cast hthr
  · rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one] at hφ
    have hwf := gadgetReduction_wellFormed γ hφ.1
    have hle1 := gadgetReduction_optCongestion_le_one γ hφ.1 hφ.2
    have hub := (halg_approx _ hwf (hC φ hφ.1)).2
    have hopt_nn : 0 ≤ (gadgetReduction γ φ).optCongestion := by
      rw [EncodedCongestionInstance.optCongestion_eq]
      exact minCongestion_nonneg _ _
    have halt : (alg (gadgetReduction γ φ) : ℝ) < (thresh : ℝ) := by
      have h1 : α * (gadgetReduction γ φ).optCongestion ≤ max 0 α * 1 := by
        calc α * (gadgetReduction γ φ).optCongestion
            ≤ max 0 α * (gadgetReduction γ φ).optCongestion :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hopt_nn
          _ ≤ max 0 α * 1 := mul_le_mul_of_nonneg_left hle1 (le_max_left _ _)
      have hthr : (thresh : ℝ) = 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        dsimp [thresh]; push_cast; rw [pcpGapRat_cast]
      linarith
    simp only [dec, decide_eq_false_iff_not, not_le]
    exact_mod_cast halt

/-- **Theorem 2.1** (`arXiv:2009.12291`): unless `P = NP`, dynamic minimum congestion cannot be
approximated in polynomial time within any constant factor `α`. -/
theorem theorem_2_1 {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    (α : ℝ) (alg : EncodedCongestionInstance → ℚ)
    (halg_poly : ComputableInPolyTime alg encEncodedCongestionInstance encRat) :
    ¬IsCongestionApprox alg (fun _ => α) := by
  obtain ⟨C, hC⟩ := theorem_2_1_polySize hPNP α
  intro happrox
  exact hC alg halg_poly fun inst hwf _ => isCongestionApprox_iff.mp happrox inst hwf

/-- **Corollary 2.1 (strong polynomial-size polytope form)** (`arXiv:2009.12291`): unless
`P = NP`, for any constant `k < (1 - ρ) / log 3`, there exists a constant `C` such that no
polynomial-time algorithm approximates dynamic minimum congestion within ratio
`max 1 (k * log (|V(G)| / Δ(G)))` even on well-formed instances whose polytope size is at most
`C * |V(G)| ^ 7`. -/
theorem corollary_2_1_polySize {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    {k : ℝ} (hk : k < (1 - pcpSoundness) / Real.log 3) :
    ∃ C : ℕ, ∀ alg : EncodedCongestionInstance → ℚ,
      ComputableInPolyTime alg encEncodedCongestionInstance encRat →
      ¬(∀ inst : EncodedCongestionInstance, inst.WellFormed →
        polytopeEncodingSize inst.polytope ≤ C * inst.network.numVertices ^ 7 →
        inst.optCongestion ≤ (alg inst : ℝ) ∧
        (alg inst : ℝ) ≤
          max 1 (k * Real.log ((inst.network.numVertices : ℝ) / (maxDegree inst.network : ℝ))) *
            inst.optCongestion) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set k' : ℝ := max 0 k
  have hk'_lt : k' * Real.log 3 < 1 - pcpSoundness := by
    have hk' : k * Real.log 3 < 1 - pcpSoundness := (lt_div_iff₀ hlog3_pos).mp hk
    rcases le_total 0 k with h | h
    · simpa [k', max_eq_right h] using hk'
    · rw [show k' = 0 from max_eq_left h, zero_mul]
      linarith [pcpSoundness_lt_one]
  set gap : ℝ := (1 - pcpSoundness) - k' * Real.log 3
  have hgap : 0 < gap := sub_pos.mpr hk'_lt
  obtain ⟨γ0, hγ0⟩ := exists_nat_gt (1 / gap)
  set γ : ℕ := γ0 + 1
  have hγ_ge : 1 ≤ γ := by omega
  have hγ_gap : (1 : ℝ) < (γ : ℝ) * gap := by
    have h1 : 1 / gap < (γ : ℝ) := lt_trans hγ0 (by dsimp [γ]; push_cast; linarith)
    exact (div_lt_iff₀ hgap).mp h1
  obtain ⟨C, hC⟩ := polytopeEncodingSize_gadgetReduction_le γ hγ_ge
  refine ⟨C, fun alg halg_poly halg_approx => ?_⟩
  apply gapExactThreeSAT_pcpSoundness_notMem_PromiseP hPNP
  let thresh : ℚ := 1 + (γ : ℚ) * pcpGapRat
  let dec : CNF ℕ → Bool := fun φ => decide (thresh ≤ alg (gadgetReduction γ φ))
  have hdec_poly : ComputableInPolyTime dec encCNF encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const thresh)
      (halg_poly.comp (computableInPolyTime_gadgetReduction γ))
  refine mem_PromiseP_iff.mpr ⟨dec, hdec_poly, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [yes_GapExactThreeSAT] at hφ
    have hwf := gadgetReduction_wellFormed γ hφ.1
    have hge := gadgetReduction_optCongestion_ge γ hφ.1 hφ.2
    have hle := (halg_approx _ hwf (hC φ hφ.1)).1
    have hthr : (thresh : ℝ) ≤ (alg (gadgetReduction γ φ) : ℝ) := by
      have : (thresh : ℝ) = 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        dsimp [thresh]; push_cast; rw [pcpGapRat_cast]
      linarith
    simp only [dec, decide_eq_true_eq]
    exact_mod_cast hthr
  · rw [mem_no_GapExactThreeSAT pcpSoundness_lt_one] at hφ
    set F := compact3CNFOfCNF φ
    have hFp := compact3CNFOfCNF_props hφ.1
    have hm : 2 ≤ F.clauses.length := hFp.1
    have hwf := gadgetReduction_wellFormed γ hφ.1
    have hle1 := gadgetReduction_optCongestion_le_one γ hφ.1 hφ.2
    have hub := (halg_approx _ hwf (hC φ hφ.1)).2
    have hopt_nn : 0 ≤ (gadgetReduction γ φ).optCongestion := by
      rw [EncodedCongestionInstance.optCongestion_eq]
      exact minCongestion_nonneg _ _
    have hΔ : maxDegree (gadgetReduction γ φ).network = F.clauses.length ^ γ := by
      rw [gadgetReduction_eq, toEncodedInstance_network]
      exact maxDegree_iterateGadget_eq F hm γ
    have hV_le : (gadgetReduction γ φ).network.numVertices ≤ (3 * F.clauses.length) ^ γ := by
      rw [gadgetReduction_eq, toEncodedInstance_network]
      exact ((numVertices_iterateGadget_le F hm γ).2.1 hγ_ge).2
    have hV_ge : F.clauses.length ^ γ ≤ (gadgetReduction γ φ).network.numVertices := by
      rw [gadgetReduction_eq, toEncodedInstance_network]
      exact ((numVertices_iterateGadget_le F hm γ).2.1 hγ_ge).1
    have hΔ_pos : (0 : ℝ) < ((F.clauses.length ^ γ : ℕ) : ℝ) := by positivity
    have hratio_ge1 : (1 : ℝ) ≤
      ((gadgetReduction γ φ).network.numVertices : ℝ) / ((F.clauses.length ^ γ : ℕ) : ℝ) := by
      rw [one_le_div hΔ_pos]; exact_mod_cast hV_ge
    have hratio_le :
        ((gadgetReduction γ φ).network.numVertices : ℝ) / ((F.clauses.length ^ γ : ℕ) : ℝ) ≤
          (3 : ℝ) ^ γ := by
      rw [div_le_iff₀ hΔ_pos]
      have : ((gadgetReduction γ φ).network.numVertices : ℝ) ≤
        ((3 * F.clauses.length) ^ γ : ℕ) := by
        exact_mod_cast hV_le
      simpa [mul_pow, Nat.cast_mul, Nat.cast_pow] using this
    have hlog_nn : 0 ≤
      Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) / ((F.clauses.length ^ γ : ℕ) : ℝ))
        :=
      Real.log_nonneg hratio_ge1
    have hlog_le :
        Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
          ((F.clauses.length ^ γ : ℕ) : ℝ)) ≤ (γ : ℝ) * Real.log 3 := by
      calc Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
            ((F.clauses.length ^ γ : ℕ) : ℝ))
          ≤ Real.log ((3 : ℝ) ^ γ) := Real.log_le_log (by positivity) hratio_le
        _ = (γ : ℝ) * Real.log 3 := Real.log_pow 3 γ
    have hmax_lt : max 1 (k * Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
        ((F.clauses.length ^ γ : ℕ) : ℝ))) < 1 + (γ : ℝ) * (1 - pcpSoundness) := by
      have hk_le : k * Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
          ((F.clauses.length ^ γ : ℕ) : ℝ)) ≤ (γ : ℝ) * (k' * Real.log 3) := by
        calc k * Real.log _ ≤ k' * Real.log _ :=
              mul_le_mul_of_nonneg_right (le_max_right 0 k) hlog_nn
          _ ≤ k' * ((γ : ℝ) * Real.log 3) :=
              mul_le_mul_of_nonneg_left hlog_le (le_max_left 0 k)
          _ = (γ : ℝ) * (k' * Real.log 3) := by ring
      have h1_lt : (1 : ℝ) < 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        have : (0 : ℝ) < (γ : ℝ) * (1 - pcpSoundness) := by
          have := pcpSoundness_lt_one; positivity
        linarith
      have h2_lt : (γ : ℝ) * (k' * Real.log 3) < 1 + (γ : ℝ) * (1 - pcpSoundness) := by
        dsimp [gap] at hγ_gap; linarith
      exact max_lt h1_lt (lt_of_le_of_lt hk_le h2_lt)
    rw [hΔ] at hub
    have hmax_nn : 0 ≤ max 1 (k * Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
        ((F.clauses.length ^ γ : ℕ) : ℝ))) := le_trans zero_le_one (le_max_left _ _)
    have hthr : (thresh : ℝ) = 1 + (γ : ℝ) * (1 - pcpSoundness) := by
      dsimp [thresh]; push_cast; rw [pcpGapRat_cast]
    have halt : (alg (gadgetReduction γ φ) : ℝ) < (thresh : ℝ) := by
      have h1 : max 1 (k * Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
          ((F.clauses.length ^ γ : ℕ) : ℝ))) * (gadgetReduction γ φ).optCongestion ≤
          max 1 (k * Real.log (((gadgetReduction γ φ).network.numVertices : ℝ) /
          ((F.clauses.length ^ γ : ℕ) : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hle1 hmax_nn
      rw [mul_one] at h1
      exact (hub.trans h1).trans_lt (hthr ▸ hmax_lt)
    simp only [dec, decide_eq_false_iff_not, not_le]
    exact_mod_cast halt

/-- **Corollary 2.1** (`arXiv:2009.12291`): unless `P = NP`, for any constant
`k < (1 - ρ) / log 3`, dynamic minimum congestion cannot be approximated in polynomial time within
ratio `max 1 (k * log (|V(G)| / Δ(G)))`. -/
theorem corollary_2_1 {β : Type} {enc : β ↪ List Bool} (hPNP : P enc ≠ NP enc)
    {k : ℝ} (hk : k < (1 - pcpSoundness) / Real.log 3)
    (alg : EncodedCongestionInstance → ℚ)
    (halg_poly : ComputableInPolyTime alg encEncodedCongestionInstance encRat) :
    ¬IsCongestionApprox alg (fun inst =>
      max 1 (k * Real.log ((inst.network.numVertices : ℝ) / (maxDegree inst.network : ℝ)))) := by
  obtain ⟨C, hC⟩ := corollary_2_1_polySize hPNP hk
  intro happrox
  exact hC alg halg_poly fun inst hwf _ => isCongestionApprox_iff.mp happrox inst hwf

end Papers.arxiv_2009_12291
