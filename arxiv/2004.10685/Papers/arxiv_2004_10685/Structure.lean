module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10685.PentagonalTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.BrouwerStability
public import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Decomposition and Weeding Partition (Section 4.1)

This module formalizes the first part of Section 4.1 of Korándi, Roberts, and Scott
(`arXiv:2004.10685`):

## Main declarations

- `exists_weeding_subset`: removes a small vertex set `S` so `G - S` has high minimum degree.
- `exists_weeding_partition`: `r`-colors `G - S` into almost balanced independent parts `U_i`
  missing at most `n² / r⁹` crossing edges.
- `exists_maxCut_extension`: extends `U` to an `r`-partition `VPart` maximizing crossing edges.
- `internalDeg`, `maxInternalDeg`, `claim_Ddef`: dichotomizes into a dominating `CPR_r` graph
  or structural bounds `1 ≤ |S|`, `6 |S| ≤ Δ`, `Δ² r⁹ ≤ 2 n²`, and `e_int ≤ |S| Δ`.

## Source correspondence

-  (Proposition 4.2) and `\eqref{usizebound}`: `exists_weeding_subset`,
  `exists_weeding_partition`.
- `\eqref{eq:maxcut}`: `exists_maxCut_extension`.
-  (Claim 4.3): `internalDeg`, `maxInternalDeg`, `claim_Ddef`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

/-! ### 1. Weeding Proposition (Proposition 4.2) and `r`-Coloring of `G - S` -/

private lemma card_edgeFinset_induce_compl_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {v : V} (hv : v ∈ Bᶜ) :
    (G.induce (((insert v B)ᶜ : Finset V) : Set V)).edgeFinset.card + G.degreeIn Bᶜ v =
      (G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset.card := by
  classical
  let v₀ : ((Bᶜ : Finset V) : Set V) := ⟨v, Finset.mem_coe.mpr hv⟩
  have hsub :
      (G.induce ((Bᶜ : Finset V) : Set V)).induce ({v₀}ᶜ : Set ((Bᶜ : Finset V) : Set V)) ≃g
        G.induce (((insert v B)ᶜ : Finset V) : Set V) :=
    { toFun := fun x ↦
        ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hx ↦ by
          rcases Finset.mem_insert.mp hx with hxv | hxB
          · exact x.2 (Subtype.ext hxv)
          · exact Finset.mem_compl.mp (Finset.mem_coe.mp x.1.2) hxB)⟩
      invFun := fun x ↦
        have hx_not : x.1 ∉ insert v B := Finset.mem_compl.mp (Finset.mem_coe.mp x.2)
        ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_compl.mpr fun hxB ↦
            hx_not (Finset.mem_insert_of_mem hxB))⟩,
          fun h ↦ hx_not (by
            have hval : x.1 = v := congrArg Subtype.val h
            rw [hval]
            exact Finset.mem_insert_self v B)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 := hsub.card_edgeFinset_eq
  let H := G.induce ((Bᶜ : Finset V) : Set V)
  let incV := H.incidenceFinset v₀
  let emb : Sym2 ({v₀}ᶜ : Set ((Bᶜ : Finset V) : Set V)) ↪ Sym2 ((Bᶜ : Finset V) : Set V) :=
    ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [Subtype.ext h1', Subtype.ext h2']
      · rw [Subtype.ext h1', Subtype.ext h2', Sym2.eq_swap]⟩
  let indE := (H.induce ({v₀}ᶜ : Set ((Bᶜ : Finset V) : Set V))).edgeFinset.map emb
  have hdisj : Disjoint indE incV := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he1
    induction e' using Sym2.ind with | _ a b =>
    have hmem : v₀ ∈ Sym2.map Subtype.val s(a, b) := (H.mem_incidenceFinset.mp he2).2
    rw [Sym2.map_mk, Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact a.2 h.symm
    · exact b.2 h.symm
  have hunion : indE ∪ incV = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_union, Finset.mem_map, H.mem_edgeFinset, H.mem_incidenceFinset,
      incV, indE, emb]
    constructor
    · rintro (⟨e', he', heq⟩ | ⟨hab, _⟩)
      · induction e' using Sym2.ind with | _ u w =>
        rw [(H.induce ({v₀}ᶜ : Set ((Bᶜ : Finset V) : Set V))).mem_edgeFinset] at he'
        change Sym2.map Subtype.val s(u, w) = s(a, b) at heq
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'
        · exact he'.symm
      · exact hab
    · intro hab
      by_cases ha : a = v₀
      · exact Or.inr ⟨hab, ha ▸ Sym2.mem_mk_left a b⟩
      · by_cases hb : b = v₀
        · exact Or.inr ⟨hab, hb ▸ Sym2.mem_mk_right a b⟩
        · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩),
            (H.induce ({v₀}ᶜ : Set ((Bᶜ : Finset V) : Set V))).mem_edgeFinset.mpr hab, rfl⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_map, H.card_incidenceFinset_eq_degree,
    ← G.degreeIn_eq_degree_induce hv, h1] at hcard
  exact hcard.symm

private lemma weeding_step_or_prefix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℝ) :
    ∀ k : ℕ,
      (∃ S : Finset V, S.card ≤ k ∧ ∀ v ∈ Sᶜ, thresh ≤ (G.degreeIn Sᶜ v : ℝ)) ∨
      (∃ B : Finset V, B.card = k + 1 ∧
        (G.edgeFinset.card : ℝ) - thresh * (B.card : ℝ) ≤
          ((G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset.card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    by_cases h : ∀ v ∈ (∅ : Finset V)ᶜ, thresh ≤ (G.degreeIn (∅ : Finset V)ᶜ v : ℝ)
    · exact Or.inl ⟨∅, le_rfl, h⟩
    · push Not at h
      obtain ⟨v, _, hv⟩ := h
      refine Or.inr ⟨{v}, Finset.card_singleton v, ?_⟩
      have hv_empty : v ∈ (∅ : Finset V)ᶜ := Finset.mem_compl.mpr (Finset.notMem_empty v)
      have hstep := card_edgeFinset_induce_compl_insert G ∅ hv_empty
      change (G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card +
          G.degreeIn (∅ : Finset V)ᶜ v =
        (G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card at hstep
      have hcompl : ((G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) =
          (G.edgeFinset.card : ℝ) := by
        have hiso : G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V) ≃g G :=
          { toFun := Subtype.val
            invFun := fun x ↦
              ⟨x, Finset.mem_coe.mpr (Finset.mem_compl.mpr (Finset.notMem_empty x))⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact_mod_cast hiso.card_edgeFinset_eq
      have hstepR :
          ((G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) +
            (G.degreeIn (∅ : Finset V)ᶜ v : ℝ) = (G.edgeFinset.card : ℝ) := by
        have hstepR' :
            ((G.induce ((({v} : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) +
              (G.degreeIn (∅ : Finset V)ᶜ v : ℝ) =
            ((G.induce (((∅ : Finset V)ᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) := by
          exact_mod_cast hstep
        linarith
      rw [Finset.card_singleton, Nat.cast_one, mul_one]
      linarith
  | succ k ih =>
    rcases ih with ⟨S, hS_le, hS_deg⟩ | ⟨B, hB_card, hB_edge⟩
    · exact Or.inl ⟨S, Nat.le_succ_of_le hS_le, hS_deg⟩
    · by_cases h : ∀ v ∈ Bᶜ, thresh ≤ (G.degreeIn Bᶜ v : ℝ)
      · exact Or.inl ⟨B, hB_card.le, h⟩
      · push Not at h
        obtain ⟨v, hvB, hv_deg⟩ := h
        have hv_not : v ∉ B := Finset.mem_compl.mp hvB
        refine Or.inr ⟨insert v B, by rw [Finset.card_insert_of_notMem hv_not, hB_card], ?_⟩
        have hstep := card_edgeFinset_induce_compl_insert G B hvB
        have hstepR : ((G.induce (((insert v B)ᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) +
            (G.degreeIn Bᶜ v : ℝ) =
            ((G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) := by
          exact_mod_cast hstep
        have hcardR : ((insert v B).card : ℝ) = (B.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, Nat.cast_add, Nat.cast_one]
        rw [hcardR]
        linarith

private lemma cliqueFree_induce {V : Type*} (G : SimpleGraph V) (s : Set V) {k : ℕ}
    (hcf : G.CliqueFree k) : (G.induce s).CliqueFree k := by
  intro C hC
  refine hcf (C.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hC.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h))
  · rw [Finset.card_map, hC.2]

/-- For `r ≥ 2`, `0 < δ < r⁻⁶⁰`, `n ≥ 1 / (δ r)`, and a `K_{r+1}`-free graph `G` on `n` vertices
with `e(G) ≥ t_r(n) - δ n²`, there exists `S ⊆ V` with `|S| ≤ 2 δ r¹⁰ n` such that every vertex
in `G - S` has degree at least `n ((r - 1)/r - r⁻¹⁰)`. -/
theorem exists_weeding_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ))
    (hn_ge : 1 / (δ * (r : ℝ)) ≤ (Fintype.card V : ℝ))
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) - δ * (Fintype.card V : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V,
      (S.card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (Fintype.card V : ℝ) ∧
      ∀ v ∈ Sᶜ,
        (Fintype.card V : ℝ) * (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10) ≤
          (G.degreeIn Sᶜ v : ℝ) := by
  classical
  set n := Fintype.card V
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : 0 < r := by omega
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hδr_pos : 0 < δ * (r : ℝ) := mul_pos hδ_pos hr_posR
  have hδrn_ge1 : 1 ≤ δ * (r : ℝ) * (n : ℝ) := by
    have h := (div_le_iff₀ hδr_pos).mp hn_ge
    linarith
  have hthresh_ge : 1 ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) := by
    have hr9 : (512 : ℝ) ≤ (r : ℝ) ^ 9 := by
      calc (512 : ℝ) = 2 ^ 9 := by norm_num
        _ ≤ (r : ℝ) ^ 9 := by gcongr
    have hmul : 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) =
        2 * (δ * (r : ℝ) * (n : ℝ)) * (r : ℝ) ^ 9 := by ring
    nlinarith
  set thresh : ℝ := (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10)
  set k : ℕ := Nat.floor (2 * δ * (r : ℝ) ^ 10 * (n : ℝ))
  rcases weeding_step_or_prefix G thresh k with ⟨S, hSk, hSdeg⟩ | ⟨B, hBcard, hBedge⟩
  · refine ⟨S, ?_, hSdeg⟩
    have h1 : (S.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hSk
    have h2 : (k : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) :=
      Nat.floor_le (by positivity)
    exact h1.trans h2
  · exfalso
    set b := B.card
    have hb_eq : b = k + 1 := hBcard
    have hb_gt : 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) < (b : ℝ) := by
      rw [hb_eq, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hb_le : (b : ℝ) ≤ 4 * δ * (r : ℝ) ^ 10 * (n : ℝ) := by
      have hk_le : (k : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) := Nat.floor_le (by positivity)
      rw [hb_eq, Nat.cast_add, Nat.cast_one]
      linarith
    have hb_le_n : b ≤ n := Finset.card_le_univ B
    have hcard_compl : Fintype.card ((Bᶜ : Finset V) : Set V) = n - b := by
      have hsub : (Finset.univ : Finset ((Bᶜ : Finset V) : Set V)).card = Bᶜ.card :=
        Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_coe.mp x.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, Finset.mem_coe.mpr hx⟩, Finset.mem_univ _, rfl⟩)
      rw [Finset.card_univ] at hsub
      rw [hsub, Finset.card_compl]
    set J := G.induce ((Bᶜ : Finset V) : Set V)
    have hJ_cf : J.CliqueFree (r + 1) := cliqueFree_induce G ((Bᶜ : Finset V) : Set V) hcf
    have hJ_le : (J.edgeFinset.card : ℝ) ≤ (turanNumber (n - b) r : ℝ) := by
      have hnat : J.edgeFinset.card ≤ turanNumber (n - b) r := by
        simpa only [hcard_compl] using hJ_cf.card_edgeFinset_le
      exact_mod_cast hnat
    have hT_mono :
        (turanNumber (n - b) r : ℝ) +
          ((r : ℝ) - 1) / (r : ℝ) * ((n - b : ℕ) : ℝ) * ((n : ℝ) - ((n - b : ℕ) : ℝ)) ≤
          (turanNumber n r : ℝ) :=
      SimpleGraph.turanNumber_mono_add_real hr_pos (Nat.sub_le n b)
    have hnbR : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub hb_le_n]
    rw [hnbR] at hT_mono
    have hT_simp :
        (turanNumber (n - b) r : ℝ) ≤
          (turanNumber n r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) * (b : ℝ) +
            ((r : ℝ) - 1) / (r : ℝ) * (b : ℝ) ^ 2 := by
      linarith [show ((r : ℝ) - 1) / (r : ℝ) * ((n : ℝ) - (b : ℝ)) *
          ((n : ℝ) - ((n : ℝ) - (b : ℝ))) =
        ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) * (b : ℝ) - ((r : ℝ) - 1) / (r : ℝ) * (b : ℝ) ^ 2
        by ring]
    have hrr_le1 : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := by
      rw [div_le_one hr_posR]; linarith
    have hrr_b2 : ((r : ℝ) - 1) / (r : ℝ) * (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by
      calc ((r : ℝ) - 1) / (r : ℝ) * (b : ℝ) ^ 2 ≤ 1 * (b : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hrr_le1 (sq_nonneg _)
        _ = (b : ℝ) ^ 2 := one_mul _
    have hcomb :
        (n : ℝ) / (r : ℝ) ^ 10 * (b : ℝ) ≤ δ * (n : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      have hexp : thresh * (b : ℝ) =
          ((r : ℝ) - 1) / (r : ℝ) * (n : ℝ) * (b : ℝ) - (n : ℝ) / (r : ℝ) ^ 10 * (b : ℝ) := by
        dsimp [thresh]; ring
      linarith
    have h1 : 2 * δ * (n : ℝ) ^ 2 < (n : ℝ) / (r : ℝ) ^ 10 * (b : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hr10_pos : 0 < (r : ℝ) ^ 10 := by positivity
      have hmul := mul_lt_mul_of_pos_left hb_gt (div_pos hn_pos hr10_pos)
      have hcancel : (n : ℝ) / (r : ℝ) ^ 10 * (2 * δ * (r : ℝ) ^ 10 * (n : ℝ)) =
          2 * δ * (n : ℝ) ^ 2 := by
        field_simp [hr_posR.ne']
      linarith
    have hδ_pow : δ * (r : ℝ) ^ 60 < 1 := by
      have hlt' : δ < 1 / (r : ℝ) ^ 60 := by
        simpa [zpow_neg, one_div] using hδ_lt
      exact (lt_div_iff₀ (by positivity)).mp hlt'
    have h16δ : 16 * δ * (r : ℝ) ^ 20 < 1 := by
      have hr40 : (16 : ℝ) ≤ (r : ℝ) ^ 40 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ 40 := by norm_num
          _ ≤ (r : ℝ) ^ 40 := by gcongr
      have hr20_pos : 0 < (r : ℝ) ^ 20 := by positivity
      have hmul : 16 * δ * (r : ℝ) ^ 20 ≤ δ * (r : ℝ) ^ 60 := by
        calc 16 * δ * (r : ℝ) ^ 20 = δ * (r : ℝ) ^ 20 * 16 := by ring
          _ ≤ δ * (r : ℝ) ^ 20 * (r : ℝ) ^ 40 := by gcongr
          _ = δ * (r : ℝ) ^ 60 := by ring
      linarith
    have hb2_lt : (b : ℝ) ^ 2 < δ * (n : ℝ) ^ 2 := by
      have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hsq : (b : ℝ) ^ 2 ≤ 16 * δ ^ 2 * (r : ℝ) ^ 20 * (n : ℝ) ^ 2 := by
        nlinarith
      have hfact : 16 * δ ^ 2 * (r : ℝ) ^ 20 * (n : ℝ) ^ 2 =
          (16 * δ * (r : ℝ) ^ 20) * (δ * (n : ℝ) ^ 2) := by ring
      have hδn2_pos : 0 < δ * (n : ℝ) ^ 2 := by
        have hn_pos : 0 < (n : ℝ) := by linarith
        positivity
      nlinarith
    linarith

/-- For `r ≥ 2`, `0 < δ < r⁻⁶⁰`, `n ≥ 1 / (δ r)`, and a `K_{r+1}`-free graph `G` on `n` vertices
with `e(G) ≥ t_r(n) - δ n²`, there exist a vertex subset `S` with `|S| ≤ 2 δ r¹⁰ n` and pairwise
disjoint independent sets `U : Fin r → Finset V` covering `Sᶜ` such that each part has size
`|U i| ≥ n (1 / r - (r - 1) / r¹⁰)` and `G` misses at most `n² / r⁹` crossing edges of
`completeMultipartiteOn U`. -/
theorem exists_weeding_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ))
    (hn_ge : 1 / (δ * (r : ℝ)) ≤ (Fintype.card V : ℝ))
    (hedge :
      (turanNumber (Fintype.card V) r : ℝ) - δ * (Fintype.card V : ℝ) ^ 2 ≤
        (G.edgeFinset.card : ℝ)) :
    ∃ (S : Finset V) (U : Fin r → Finset V),
      (S.card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (Fintype.card V : ℝ) ∧
      (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
      (Finset.univ : Finset (Fin r)).biUnion U = Sᶜ ∧
      (∀ i : Fin r, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v) ∧
      (∀ i : Fin r,
        (Fintype.card V : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) ≤
          ((U i).card : ℝ)) ∧
      (((SimpleGraph.completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 / (r : ℝ) ^ 9 := by
  classical
  set n := Fintype.card V
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : 0 < r := by omega
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hn_posR : (0 : ℝ) < n := by
    have hinv_pos : 0 < 1 / (δ * (r : ℝ)) := by positivity
    linarith
  obtain ⟨S, hS_card, hS_deg⟩ := exists_weeding_subset G hr hcf hδ_pos hδ_lt hn_ge hedge
  have hcfS : (G.induce ((Sᶜ : Finset V) : Set V)).CliqueFree (r + 1) :=
    cliqueFree_induce G ((Sᶜ : Finset V) : Set V) hcf
  have hdeg_gt :
      ∀ v ∈ Sᶜ, ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (n : ℝ) < (G.degreeIn Sᶜ v : ℝ) := by
    intro v hv
    have hd_pos : 0 < 3 * (r : ℝ) - 1 := by linarith
    have hdiff :
        ((r : ℝ) - 1) / (r : ℝ) - (3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1) =
          1 / ((r : ℝ) * (3 * (r : ℝ) - 1)) := by
      have hr_ne : (r : ℝ) ≠ 0 := hr_posR.ne'
      have hd_ne : 3 * (r : ℝ) - 1 ≠ 0 := hd_pos.ne'
      apply mul_right_cancel₀ (mul_ne_zero hr_ne hd_ne)
      rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hr_ne hd_ne)]
      have hA : (((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) * (3 * (r : ℝ) - 1)) =
          ((r : ℝ) - 1) * (3 * (r : ℝ) - 1) := by
        calc (((r : ℝ) - 1) / (r : ℝ)) * ((r : ℝ) * (3 * (r : ℝ) - 1))
            = ((((r : ℝ) - 1) / (r : ℝ)) * (r : ℝ)) * (3 * (r : ℝ) - 1) := by ring
          _ = ((r : ℝ) - 1) * (3 * (r : ℝ) - 1) := by rw [div_mul_cancel₀ _ hr_ne]
      have hB : ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * ((r : ℝ) * (3 * (r : ℝ) - 1)) =
          (3 * (r : ℝ) - 4) * (r : ℝ) := by
        calc ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * ((r : ℝ) * (3 * (r : ℝ) - 1))
            = (((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (3 * (r : ℝ) - 1)) * (r : ℝ) := by ring
          _ = (3 * (r : ℝ) - 4) * (r : ℝ) := by rw [div_mul_cancel₀ _ hd_ne]
      rw [hA, hB]
      ring
    have hrd_lt : (r : ℝ) * (3 * (r : ℝ) - 1) < (r : ℝ) ^ 10 := by
      have hr8 : (256 : ℝ) ≤ (r : ℝ) ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ (r : ℝ) ^ 8 := by gcongr
      have hr10 : 256 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 10 := by
        calc 256 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 8 * (r : ℝ) ^ 2 := by gcongr
          _ = (r : ℝ) ^ 10 := by ring
      nlinarith
    have hinv_lt : 1 / (r : ℝ) ^ 10 < 1 / ((r : ℝ) * (3 * (r : ℝ) - 1)) :=
      one_div_lt_one_div_of_lt (mul_pos hr_posR hd_pos) hrd_lt
    have hcoef :
        (3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1) <
          ((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10 := by
      linarith
    calc ((3 * (r : ℝ) - 4) / (3 * (r : ℝ) - 1)) * (n : ℝ)
        < (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10) * (n : ℝ) :=
            mul_lt_mul_of_pos_right hcoef hn_posR
      _ = (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10) := mul_comm _ _
      _ ≤ (G.degreeIn Sᶜ v : ℝ) := hS_deg v hv
  obtain ⟨C⟩ := SimpleGraph.colorable_induce_of_cliqueFree_degreeIn_gt_real G hr Sᶜ
    (Finset.card_le_univ Sᶜ) hcfS hdeg_gt
  let U : Fin r → Finset V :=
    fun i ↦ Sᶜ.filter fun v ↦ ∃ hv : v ∈ ((Sᶜ : Finset V) : Set V), C ⟨v, hv⟩ = i
  have hU_sub : ∀ i : Fin r, U i ⊆ Sᶜ := fun i ↦ Finset.filter_subset _ _
  have hU_disj : Pairwise fun i j : Fin r ↦ Disjoint (U i) (U j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvi
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hvj
    exact hij (h1.symm.trans h2)
  have hU_cov : (Finset.univ : Finset (Fin r)).biUnion U = Sᶜ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U, Finset.mem_filter]
    refine ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ?_⟩
    exact ⟨C ⟨v, Finset.mem_coe.mpr hv⟩, hv, Finset.mem_coe.mpr hv, rfl⟩
  have hU_indep : ∀ i : Fin r, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v := by
    intro i u hu v hv hadj
    obtain ⟨_, huS, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hvS, hcv⟩ := Finset.mem_filter.mp hv
    exact C.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (hcu.trans hcv.symm)
  have hU_upper :
      ∀ i : Fin r,
        ((U i).card : ℝ) ≤ (n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) - (S.card : ℝ) := by
    intro i
    by_cases hne : (U i).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hxS : x ∈ Sᶜ := hU_sub i hx
      have hnb_sub : G.neighborFinsetIn Sᶜ x ⊆ Sᶜ \ U i := by
        intro y hy
        rw [G.mem_neighborFinsetIn] at hy
        exact Finset.mem_sdiff.mpr ⟨hy.1, fun hyU ↦ hU_indep i x hx y hyU hy.2⟩
      have hdeg_le : G.degreeIn Sᶜ x ≤ Sᶜ.card - (U i).card := by
        rw [G.degreeIn_def, ← Finset.card_sdiff_of_subset (hU_sub i)]
        exact Finset.card_le_card hnb_sub
      have hS_le : S.card ≤ n := Finset.card_le_univ S
      have hU_le_Sc : (U i).card ≤ Sᶜ.card := Finset.card_le_card (hU_sub i)
      have hSc_card : Sᶜ.card = n - S.card := by
        rw [Finset.card_compl]
      have hle_n : G.degreeIn Sᶜ x + (U i).card + S.card ≤ n := by omega
      have hle_nR : (G.degreeIn Sᶜ x : ℝ) + ((U i).card : ℝ) + (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle_n
      have hdegx := hS_deg x hxS
      have hid :
          (n : ℝ) - (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10) =
            (n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) := by
        field_simp [hr_posR.ne']
        ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have hδ_bound : 2 * δ * (r : ℝ) ^ 10 ≤ 1 / (r : ℝ) + 1 / (r : ℝ) ^ 10 := by
        have hlt' : δ < 1 / (r : ℝ) ^ 60 := by simpa [zpow_neg, one_div] using hδ_lt
        have hr49 : (2 : ℝ) ≤ (r : ℝ) ^ 49 := by
          calc (2 : ℝ) ≤ 2 ^ 49 := by norm_num
            _ ≤ (r : ℝ) ^ 49 := by gcongr
        have hr60_pos : (0 : ℝ) < (r : ℝ) ^ 60 := by positivity
        have hδr60 : δ * (r : ℝ) ^ 60 < 1 := (lt_div_iff₀ hr60_pos).mp hlt'
        have h2r : 2 * (δ * (r : ℝ) ^ 10) ≤ 1 / (r : ℝ) := by
          rw [le_div_iff₀ hr_posR]
          calc 2 * (δ * (r : ℝ) ^ 10) * (r : ℝ) = δ * (r : ℝ) ^ 11 * 2 := by ring
            _ ≤ δ * (r : ℝ) ^ 11 * (r : ℝ) ^ 49 := by gcongr
            _ = δ * (r : ℝ) ^ 60 := by ring
            _ ≤ 1 := hδr60.le
        have hr10_nn : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 10 := by positivity
        linarith
      have hSn_le : (S.card : ℝ) ≤ (n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) := by
        calc (S.card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (n : ℝ) := hS_card
          _ ≤ (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hδ_bound hn_posR.le
          _ = (n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) := mul_comm _ _
      linarith
  have hU_lower :
      ∀ i : Fin r,
        (n : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) ≤ ((U i).card : ℝ) := by
    intro i
    have hsum_nat : (∑ j : Fin r, (U j).card) + S.card = n := by
      have hbi : (Finset.univ.biUnion U).card = ∑ j : Fin r, (U j).card :=
        Finset.card_biUnion (fun a _ b _ hab ↦ hU_disj hab)
      rw [hU_cov, Finset.card_compl] at hbi
      have hS_le : S.card ≤ n := Finset.card_le_univ S
      change n - S.card = ∑ j : Fin r, (U j).card at hbi
      omega
    have hsum_split :
        ((U i).card : ℝ) + (∑ j ∈ Finset.univ.erase i, ((U j).card : ℝ)) + (S.card : ℝ) =
          (n : ℝ) := by
      have hsplitN :
          (U i).card + (∑ j ∈ Finset.univ.erase i, (U j).card) + S.card = n := by
        rw [Finset.add_sum_erase Finset.univ (fun j ↦ (U j).card) (Finset.mem_univ i)]
        exact hsum_nat
      exact_mod_cast hsplitN
    have herase_le :
        (∑ j ∈ Finset.univ.erase i, ((U j).card : ℝ)) ≤
          ((r : ℝ) - 1) * ((n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) - (S.card : ℝ)) := by
      have hle_sum :
          (∑ j ∈ Finset.univ.erase i, ((U j).card : ℝ)) ≤
            ∑ _j ∈ Finset.univ.erase i,
              ((n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) - (S.card : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hU_upper j
      have hcard_erase : ((Finset.univ.erase i : Finset (Fin r)).card : ℝ) = (r : ℝ) - 1 := by
        have hnat : (Finset.univ.erase i : Finset (Fin r)).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [hnat, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hle_sum
      exact hle_sum
    have hid :
        (n : ℝ) - (S.card : ℝ) -
            ((r : ℝ) - 1) * ((n : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ) ^ 10) - (S.card : ℝ)) =
          (n : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) +
            ((r : ℝ) - 2) * (S.card : ℝ) := by
      field_simp [hr_posR.ne']
      ring
    have hnonneg : 0 ≤ ((r : ℝ) - 2) * (S.card : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨S, U, hS_card, hU_disj, hU_cov, hU_indep, hU_lower, ?_⟩
  let K := SimpleGraph.completeMultipartiteOn U
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ K.Adj x y ∧ ¬ G.Adj x y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩⟩
      loopless := ⟨fun x h ↦ K.loopless.irrefl x h.1⟩ }
  have hcard_miss : (K.edgeFinset \ G.edgeFinset).card = H.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ x y =>
      rw [Finset.mem_sdiff, K.mem_edgeFinset, G.mem_edgeFinset] at he
      exact H.mem_edgeFinset.mpr he
    · induction e using Sym2.ind with | _ x y =>
      rw [H.mem_edgeFinset] at he
      exact ⟨s(x, y), Finset.mem_sdiff.mpr ⟨K.mem_edgeFinset.mpr he.1,
        fun hmem ↦ he.2 (G.mem_edgeFinset.mp hmem)⟩, rfl⟩
  have hdeg_miss : ∀ x : V, (H.degree x : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 9 := by
    intro x
    by_cases hx : x ∈ Sᶜ
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ hx)
      have hsub : H.neighborFinset x ⊆ (Sᶜ \ U i) \ G.neighborFinsetIn Sᶜ x := by
        intro y hy
        rw [H.mem_neighborFinset] at hy
        change K.Adj x y ∧ ¬ G.Adj x y at hy
        rw [SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint hU_disj] at hy
        obtain ⟨⟨i', j', hij', hxi', hyj'⟩, hnadj⟩ := hy
        have hii' : i = i' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hU_disj hne) hxi hxi'
        subst hii'
        have hyS : y ∈ Sᶜ := hU_cov ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hyj'⟩
        have hyUi : y ∉ U i := Finset.disjoint_left.mp (hU_disj hij'.symm) hyj'
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hyUi⟩, fun hyN ↦ ?_⟩
        exact hnadj (G.mem_neighborFinsetIn.mp hyN).2
      have hnb_sub : G.neighborFinsetIn Sᶜ x ⊆ Sᶜ \ U i := by
        intro y hy
        rw [G.mem_neighborFinsetIn] at hy
        exact Finset.mem_sdiff.mpr ⟨hy.1, fun hyU ↦ hU_indep i x hxi y hyU hy.2⟩
      have hdeg_le : H.degree x ≤ Sᶜ.card - (U i).card - G.degreeIn Sᶜ x := by
        rw [← H.card_neighborFinset_eq_degree, G.degreeIn_def]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset hnb_sub, Finset.card_sdiff_of_subset (hU_sub i)] at h1
        exact h1
      have hSc_le : Sᶜ.card ≤ n := Finset.card_le_univ Sᶜ
      have hUi_le : (U i).card ≤ Sᶜ.card := Finset.card_le_card (hU_sub i)
      have hdeg_le_Sc : G.degreeIn Sᶜ x ≤ Sᶜ.card - (U i).card := by
        rw [G.degreeIn_def, ← Finset.card_sdiff_of_subset (hU_sub i)]
        exact Finset.card_le_card hnb_sub
      have hle_sum : H.degree x + (U i).card + G.degreeIn Sᶜ x ≤ n := by omega
      have hle_sumR : (H.degree x : ℝ) + ((U i).card : ℝ) + (G.degreeIn Sᶜ x : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle_sum
      have hlow := hU_lower i
      have hdegx := hS_deg x hx
      have hid :
          (n : ℝ) - (n : ℝ) * (1 / (r : ℝ) - ((r : ℝ) - 1) / (r : ℝ) ^ 10) -
            (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ) - 1 / (r : ℝ) ^ 10) = (n : ℝ) / (r : ℝ) ^ 9 := by
        field_simp [hr_posR.ne']
        ring
      linarith
    · have hempty : H.neighborFinset x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [H.mem_neighborFinset] at hy
        change K.Adj x y ∧ ¬ G.Adj x y at hy
        rw [SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint hU_disj] at hy
        obtain ⟨⟨i, _, _, hxi, _⟩, _⟩ := hy
        exact hx (hU_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩)
      rw [← H.card_neighborFinset_eq_degree, hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h2sum : 2 * ((K.edgeFinset \ G.edgeFinset).card : ℝ) ≤ (n : ℝ) ^ 2 / (r : ℝ) ^ 9 := by
    have h2nat : 2 * (K.edgeFinset \ G.edgeFinset).card = ∑ x : V, H.degree x := by
      rw [hcard_miss, ← H.sum_degrees_eq_twice_card_edges]
    have h2R : 2 * ((K.edgeFinset \ G.edgeFinset).card : ℝ) = ∑ x : V, (H.degree x : ℝ) := by
      exact_mod_cast h2nat
    rw [h2R]
    calc ∑ x : V, (H.degree x : ℝ)
        ≤ ∑ _x : V, (n : ℝ) / (r : ℝ) ^ 9 := Finset.sum_le_sum fun x _ ↦ hdeg_miss x
      _ = (n : ℝ) * ((n : ℝ) / (r : ℝ) ^ 9) := by simp [n]
      _ = (n : ℝ) ^ 2 / (r : ℝ) ^ 9 := by ring
  have hnn : (0 : ℝ) ≤ ((K.edgeFinset \ G.edgeFinset).card : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### 2. Max-Cut Extension (`\eqref{eq:maxcut}`) -/

/-- Given `r > 0`, a vertex subset `S : Finset V`, and pairwise disjoint sets
`U : Fin r → Finset V` covering `Sᶜ`, there exists an `r`-partition `VPart : Fin r → Finset V` of
`V` extending `U` (`U i ⊆ VPart i`) such that every `s ∈ S` in `VPart i` has at least as many
neighbors in every `VPart j` as in `VPart i`. -/
theorem exists_maxCut_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r)
    (S : Finset V) (U : Fin r → Finset V)
    (hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hU_cov : (Finset.univ : Finset (Fin r)).biUnion U = Sᶜ) :
    ∃ VPart : Fin r → Finset V,
      (Pairwise fun i j ↦ Disjoint (VPart i) (VPart j)) ∧
      (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ ∧
      (∀ i : Fin r, U i ⊆ VPart i) ∧
      (∀ s ∈ S, ∀ i j : Fin r, s ∈ VPart i →
        (G.neighborFinset s ∩ VPart i).card ≤ (G.neighborFinset s ∩ VPart j).card) := by
  classical
  let baseCol : ∀ v : V, v ∈ Sᶜ → Fin r := fun v hv ↦
    Classical.choose (Finset.mem_biUnion.mp (hU_cov.symm ▸ hv))
  have hbase_mem : ∀ v (hv : v ∈ Sᶜ), v ∈ U (baseCol v hv) := fun v hv ↦
    (Classical.choose_spec (Finset.mem_biUnion.mp (hU_cov.symm ▸ hv))).2
  let extCol : (↥S → Fin r) → (V → Fin r) := fun f v ↦
    if hv : v ∈ S then f ⟨v, hv⟩ else baseCol v (Finset.mem_compl.mpr hv)
  have hext_U : ∀ (f : ↥S → Fin r) (i : Fin r) (v : V), v ∈ U i → extCol f v = i := by
    intro f i v hvU
    have hvSc : v ∈ Sᶜ := hU_cov ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvU⟩
    have hv_not : v ∉ S := Finset.mem_compl.mp hvSc
    simp only [extCol, hv_not, ↓reduceDIte]
    by_contra hne
    exact Finset.disjoint_left.mp (hU_disj hne)
      (hbase_mem v (Finset.mem_compl.mpr hv_not)) hvU
  have hne : (Finset.univ : Finset (↥S → Fin r)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.univ.exists_min_image
    (fun f : ↥S → Fin r ↦ (G.monoEdges (extCol f)).card) hne
  let c : V → Fin r := extCol f₀
  let VPart : Fin r → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = i
  have hV_disj : Pairwise fun i j : Fin r ↦ Disjoint (VPart i) (VPart j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hV_cov : (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, VPart, Finset.mem_filter, iff_true]
    exact ⟨c v, rfl⟩
  have hUV : ∀ i : Fin r, U i ⊆ VPart i := fun i v hvU ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_U f₀ i v hvU⟩
  refine ⟨VPart, hV_disj, hV_cov, hUV, ?_⟩
  intro s hs i j hsi
  have hcs : c s = i := (Finset.mem_filter.mp hsi).2
  let f₁ : ↥S → Fin r := fun x ↦ if x.1 = s then j else f₀ x
  let c₁ : V → Fin r := extCol f₁
  have hc₁s : c₁ s = j := by simp [c₁, extCol, hs, f₁]
  have hc₁_ne : ∀ w : V, w ≠ s → c₁ w = c w := by
    intro w hws
    by_cases hwS : w ∈ S
    · simp [c₁, c, extCol, hwS, f₁, hws]
    · simp [c₁, c, extCol, hwS]
  have hmin : (G.monoEdges c).card ≤ (G.monoEdges c₁).card := hf₀_min f₁ (Finset.mem_univ _)
  let rest₀ := (G.monoEdges c).filter fun e ↦ s ∉ e
  let inc₀ := (G.monoEdges c).filter fun e ↦ s ∈ e
  let rest₁ := (G.monoEdges c₁).filter fun e ↦ s ∉ e
  let inc₁ := (G.monoEdges c₁).filter fun e ↦ s ∈ e
  have hrest_eq : rest₀ = rest₁ := by
    ext e
    induction e using Sym2.ind with | _ u w =>
    simp only [rest₀, rest₁, Finset.mem_filter, G.mem_monoEdges, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨hadj, hcol⟩, hnot⟩
      have hus : u ≠ s := fun h ↦ hnot (Or.inl h.symm)
      have hws : w ≠ s := fun h ↦ hnot (Or.inr h.symm)
      refine ⟨⟨hadj, ?_⟩, hnot⟩
      rw [hc₁_ne u hus, hc₁_ne w hws]
      exact hcol
    · rintro ⟨⟨hadj, hcol⟩, hnot⟩
      have hus : u ≠ s := fun h ↦ hnot (Or.inl h.symm)
      have hws : w ≠ s := fun h ↦ hnot (Or.inr h.symm)
      refine ⟨⟨hadj, ?_⟩, hnot⟩
      rw [← hc₁_ne u hus, ← hc₁_ne w hws]
      exact hcol
  have hinj_mk : Function.Injective (fun w : V ↦ s(s, w)) := by
    intro w₁ w₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hinc₀_eq : inc₀ = (G.neighborFinset s ∩ VPart i).image (fun w ↦ s(s, w)) := by
    ext e
    induction e using Sym2.ind with | _ u w =>
    simp only [inc₀, Finset.mem_filter, G.mem_monoEdges, Sym2.mem_iff, Finset.mem_image,
      Finset.mem_inter, G.mem_neighborFinset, VPart, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hadj, hcol⟩, rfl | rfl⟩
      · exact ⟨w, ⟨hadj, hcol.symm.trans hcs⟩, rfl⟩
      · exact ⟨u, ⟨hadj.symm, hcol.trans hcs⟩, Sym2.eq_swap⟩
    · rintro ⟨v, ⟨hadj, hcv⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hadj, hcs.trans hcv.symm⟩, Or.inl rfl⟩
      · exact ⟨⟨hadj.symm, hcv.trans hcs.symm⟩, Or.inr rfl⟩
  have hinc₁_eq : inc₁ = (G.neighborFinset s ∩ VPart j).image (fun w ↦ s(s, w)) := by
    ext e
    induction e using Sym2.ind with | _ u w =>
    simp only [inc₁, Finset.mem_filter, G.mem_monoEdges, Sym2.mem_iff, Finset.mem_image,
      Finset.mem_inter, G.mem_neighborFinset, VPart, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hadj, hcol⟩, rfl | rfl⟩
      · have hws : w ≠ s := (G.ne_of_adj hadj).symm
        exact ⟨w, ⟨hadj, (hc₁_ne w hws).symm.trans (hcol.symm.trans hc₁s)⟩, rfl⟩
      · have hus : u ≠ s := G.ne_of_adj hadj
        exact ⟨u, ⟨hadj.symm, (hc₁_ne u hus).symm.trans (hcol.trans hc₁s)⟩, Sym2.eq_swap⟩
    · rintro ⟨v, ⟨hadj, hcv⟩, heq⟩
      have hvs : v ≠ s := (G.ne_of_adj hadj).symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hadj, hc₁s.trans ((hc₁_ne v hvs).trans hcv).symm⟩, Or.inl rfl⟩
      · exact ⟨⟨hadj.symm, ((hc₁_ne v hvs).trans hcv).trans hc₁s.symm⟩, Or.inr rfl⟩
  have hsplit₀ : (G.monoEdges c).card = rest₀.card + inc₀.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := G.monoEdges c) (p := fun e ↦ s ∉ e)]
    simp [rest₀, inc₀]
  have hsplit₁ : (G.monoEdges c₁).card = rest₁.card + inc₁.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := G.monoEdges c₁) (p := fun e ↦ s ∉ e)]
    simp [rest₁, inc₁]
  rw [hinc₀_eq, Finset.card_image_of_injective _ hinj_mk] at hsplit₀
  rw [hinc₁_eq, Finset.card_image_of_injective _ hinj_mk, ← hrest_eq] at hsplit₁
  omega

/-! ### 3. Internal Degree and Claim 4.3 -/

/-- Internal degree of `v` with respect to an `r`-partition `VPart`:
`∑ i : Fin r, if v ∈ VPart i then |(G.neighborFinset v) ∩ VPart i| else 0`. -/
@[expose]
def internalDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V) (v : V) : ℕ :=
  ∑ i : Fin r, if v ∈ VPart i then (G.neighborFinset v ∩ VPart i).card else 0

theorem internalDeg_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V) (v : V) :
    internalDeg G VPart v =
      ∑ i : Fin r, if v ∈ VPart i then (G.neighborFinset v ∩ VPart i).card else 0 :=
  rfl

/-- On a pairwise disjoint partition `VPart`, `internalDeg G VPart v` equals the number of
neighbors of `v` in its own part `VPart i`. -/
theorem internalDeg_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} {VPart : Fin r → Finset V}
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j)) {i : Fin r} {v : V}
    (hv : v ∈ VPart i) :
    internalDeg G VPart v = (G.neighborFinset v ∩ VPart i).card := by
  rw [internalDeg_def, Finset.sum_eq_single i]
  · simp [hv]
  · intro j _ hji
    have hnot : v ∉ VPart j := Finset.disjoint_left.mp (hV_disj hji.symm) hv
    simp [hnot]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Maximum internal degree `Δ` of `G` with respect to `VPart`. -/
@[expose]
def maxInternalDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V) : ℕ :=
  Finset.univ.sup (internalDeg G VPart)

theorem maxInternalDeg_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V) :
    maxInternalDeg G VPart = Finset.univ.sup (internalDeg G VPart) :=
  rfl

/-- Every vertex's internal degree is bounded by `maxInternalDeg G VPart`. -/
theorem internalDeg_le_maxInternalDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V) (v : V) :
    internalDeg G VPart v ≤ maxInternalDeg G VPart :=
  Finset.le_sup (f := internalDeg G VPart) (Finset.mem_univ v)

private lemma sum_card_edgeFinset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (S : Finset V) (U VPart : Fin r → Finset V)
    (hU_cov : (Finset.univ : Finset (Fin r)).biUnion U = Sᶜ)
    (hU_indep : ∀ i : Fin r, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v)
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (hV_cov : (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ)
    (hUV : ∀ i : Fin r, U i ⊆ VPart i) :
    ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card ≤
      S.card * maxInternalDeg G VPart := by
  classical
  set Δ := maxInternalDeg G VPart
  have hpart_le :
      ∀ i : Fin r,
        (G.induce (VPart i : Set V)).edgeFinset.card ≤ (S ∩ VPart i).card * Δ := by
    intro i
    let emb : Sym2 (VPart i : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Subtype.ext h1, Subtype.ext h2]
        · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]⟩
    let Ti : Finset (Sym2 V) :=
      (S ∩ VPart i).biUnion fun s ↦ (G.neighborFinset s ∩ VPart i).image (fun w ↦ s(s, w))
    have hsub : (G.induce (VPart i : Set V)).edgeFinset.map emb ⊆ Ti := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      induction e' using Sym2.ind with | _ a b =>
      rw [(G.induce (VPart i : Set V)).mem_edgeFinset] at he'
      change G.Adj a.1 b.1 at he'
      have haV : a.1 ∈ VPart i := a.2
      have hbV : b.1 ∈ VPart i := b.2
      have hS_or : a.1 ∈ S ∨ b.1 ∈ S := by
        by_contra hnot
        push Not at hnot
        have haSc : a.1 ∈ Sᶜ := Finset.mem_compl.mpr hnot.1
        have hbSc : b.1 ∈ Sᶜ := Finset.mem_compl.mpr hnot.2
        obtain ⟨ja, _, hja⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ haSc)
        obtain ⟨jb, _, hjb⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ hbSc)
        have hja_eq : ja = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hV_disj hne) (hUV ja hja) haV
        have hjb_eq : jb = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hV_disj hne) (hUV jb hjb) hbV
        exact hU_indep i a.1 (hja_eq ▸ hja) b.1 (hjb_eq ▸ hjb) he'
      rcases hS_or with haS | hbS
      · refine Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_inter.mpr ⟨haS, haV⟩,
          Finset.mem_image.mpr ⟨b.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he',
            hbV⟩, rfl⟩⟩
      · refine Finset.mem_biUnion.mpr ⟨b.1, Finset.mem_inter.mpr ⟨hbS, hbV⟩,
          Finset.mem_image.mpr ⟨a.1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            he'.symm, haV⟩, Sym2.eq_swap⟩⟩
    calc (G.induce (VPart i : Set V)).edgeFinset.card
        = ((G.induce (VPart i : Set V)).edgeFinset.map emb).card := (Finset.card_map _).symm
      _ ≤ Ti.card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ S ∩ VPart i, ((G.neighborFinset s ∩ VPart i).image (fun w ↦ s(s, w))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S ∩ VPart i, (G.neighborFinset s ∩ VPart i).card :=
          Finset.sum_le_sum fun s _ ↦ Finset.card_image_le
      _ = ∑ s ∈ S ∩ VPart i, internalDeg G VPart s :=
          Finset.sum_congr rfl fun s hs ↦
            (internalDeg_eq_card_inter G hV_disj (Finset.mem_inter.mp hs).2).symm
      _ ≤ ∑ _s ∈ S ∩ VPart i, Δ :=
          Finset.sum_le_sum fun s _ ↦ internalDeg_le_maxInternalDeg G VPart s
      _ = (S ∩ VPart i).card * Δ := by simp
  have hsum_S : ∑ i : Fin r, (S ∩ VPart i).card = S.card := by
    have hdisjS : Pairwise fun i j : Fin r ↦ Disjoint (S ∩ VPart i) (S ∩ VPart j) :=
      fun i j hij ↦ (hV_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hunionS : (Finset.univ : Finset (Fin r)).biUnion (fun i ↦ S ∩ VPart i) = S := by
      rw [← Finset.inter_biUnion, hV_cov, Finset.inter_univ]
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisjS hij), hunionS]
  calc ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card
      ≤ ∑ i : Fin r, (S ∩ VPart i).card * Δ := Finset.sum_le_sum fun i _ ↦ hpart_le i
    _ = (∑ i : Fin r, (S ∩ VPart i).card) * Δ := (Finset.sum_mul _ _ _).symm
    _ = S.card * Δ := by rw [hsum_S]

private lemma partiteDist_le_sum_card_edgeFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (VPart : Fin r → Finset V)
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (hV_cov : (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ) :
    G.partiteDist r ≤ ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card := by
  classical
  let c : V → Fin r := fun v ↦
    Classical.choose (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v))
  have hc_mem : ∀ v : V, v ∈ VPart (c v) := fun v ↦
    (Classical.choose_spec (Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ v))).2
  have hc_iff : ∀ i : Fin r, ∀ v : V, c v = i ↔ v ∈ VPart i := by
    intro i v
    refine ⟨fun h ↦ h ▸ hc_mem v, fun hv ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hV_disj hne) (hc_mem v) hv
  have hind_eq :
      ∀ i : Fin r,
        (G.induce ({v : V | c v = i} : Set V)).edgeFinset.card =
          (G.induce (VPart i : Set V)).edgeFinset.card := by
    intro i
    have hset : ({v : V | c v = i} : Set V) = (VPart i : Set V) := by
      ext v
      exact hc_iff i v
    refine SimpleGraph.Iso.card_edgeFinset_eq
      ⟨⟨fun x ↦ ⟨x.1, hset ▸ x.2⟩, fun x ↦ ⟨x.1, hset.symm ▸ x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hmono := G.card_monoEdges_eq_sum_induce c
  simp_rw [hind_eq] at hmono
  exact (G.partiteDist_le_card_monoEdges c).trans_eq hmono

/-- Given the weeding partition `(S, U)` and max-cut extension `VPart` of a `K_{r+1}`-free
graph `G` on `n` vertices with `e(G) = t_r(n) - δ n²` edges (`(n/r)(1 + 1/r³) < δ n²`,
`0 < δ < r⁻⁶⁰`), either there is a `CPR_r` graph `G*` on `n` vertices with `e(G*) ≥ e(G)` and
`D_r(G*) ≥ D_r(G)`, or `G` is non-`r`-colorable, `1 ≤ |S|`, `6 |S| ≤ Δ`, the maximum internal
degree `Δ = maxInternalDeg G VPart` is attained by some `u ∈ S`, `Δ² r⁹ ≤ 2 n²`, and the total
number of internal edges is at most `|S| Δ`. -/
theorem claim_Ddef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < (r : ℝ) ^ (-60 : ℤ))
    (hn_dense :
      (Fintype.card V : ℝ) / (r : ℝ) * (1 + 1 / (r : ℝ) ^ 3) <
        δ * (Fintype.card V : ℝ) ^ 2)
    (hedge :
      (G.edgeFinset.card : ℝ) =
        (turanNumber (Fintype.card V) r : ℝ) - δ * (Fintype.card V : ℝ) ^ 2)
    (S : Finset V) (U VPart : Fin r → Finset V)
    (hS_card : (S.card : ℝ) ≤ 2 * δ * (r : ℝ) ^ 10 * (Fintype.card V : ℝ))
    (hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hU_cov : (Finset.univ : Finset (Fin r)).biUnion U = Sᶜ)
    (hU_indep : ∀ i : Fin r, ∀ u ∈ U i, ∀ v ∈ U i, ¬ G.Adj u v)
    (hmiss :
      (((SimpleGraph.completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 / (r : ℝ) ^ 9)
    (hV_disj : Pairwise fun i j ↦ Disjoint (VPart i) (VPart j))
    (hV_cov : (Finset.univ : Finset (Fin r)).biUnion VPart = Finset.univ)
    (hUV : ∀ i : Fin r, U i ⊆ VPart i)
    (hmaxcut :
      ∀ s ∈ S, ∀ i j : Fin r, s ∈ VPart i →
        (G.neighborFinset s ∩ VPart i).card ≤ (G.neighborFinset s ∩ VPart j).card) :
    (∃ (GStar : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel GStar.Adj),
      IsCPRGraph r GStar ∧
      G.edgeFinset.card ≤ GStar.edgeFinset.card ∧
      G.partiteDist r ≤ GStar.partiteDist r) ∨
    (¬ G.Colorable r ∧
      1 ≤ S.card ∧
      6 * S.card ≤ maxInternalDeg G VPart ∧
      (∃ u ∈ S, ∃ i₀ : Fin r, u ∈ VPart i₀ ∧
        (G.neighborFinset u ∩ VPart i₀).card = maxInternalDeg G VPart) ∧
      maxInternalDeg G VPart ^ 2 * r ^ 9 ≤ 2 * Fintype.card V ^ 2 ∧
      ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card ≤
        S.card * maxInternalDeg G VPart) := by
  classical
  set n := Fintype.card V
  have hrR : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : 0 < r := by omega
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hn_posR : (0 : ℝ) < n := by
    by_contra hle
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)
    rw [hn0] at hn_dense
    simp at hn_dense
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_posR
  have hVne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  by_cases hcol : G.Colorable r
  · left
    have hdist0 : G.partiteDist r = 0 := (G.partiteDist_eq_zero_iff_colorable hr_pos).mpr hcol
    obtain ⟨x, y, m, hm_cpr, hcard_m, hedge_m, _⟩ :=
      exists_cprGraph_sample (r := r) (n := n) (s := 0) hr
        (by simp only [CharP.cast_eq_zero]; positivity)
    rw [card_cprVertex hr x y m] at hcard_m
    let GStar := cprGraphOnFin hr x y m hcard_m
    refine ⟨GStar, inferInstance, isCPRGraph_cprGraphOnFin hr hm_cpr hcard_m, ?_, ?_⟩
    · rw [card_edgeFinset_cprGraphOnFin hr x y m hcard_m]
      have hedge_nat : turanNumber n r ≤ (cprGraph r x y m).edgeFinset.card := by
        have : (turanNumber n r : ℝ) ≤ ((cprGraph r x y m).edgeFinset.card : ℝ) := by
          simpa using hedge_m
        exact_mod_cast this
      exact hcf.card_edgeFinset_le.trans hedge_nat
    · rw [hdist0]
      exact Nat.zero_le _
  · set Δ := maxInternalDeg G VPart
    have hsum_ind :
        ∑ i : Fin r, (G.induce (VPart i : Set V)).edgeFinset.card ≤ S.card * Δ :=
      sum_card_edgeFinset_induce_le G S U VPart hU_cov hU_indep hV_disj hV_cov hUV
    have hdist_le : G.partiteDist r ≤ S.card * Δ :=
      (partiteDist_le_sum_card_edgeFinset_induce G VPart hV_disj hV_cov).trans hsum_ind
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hS0 : S.card = 0 := by omega
      have hdist0 : G.partiteDist r = 0 := by rw [hS0, zero_mul] at hdist_le; omega
      exact hcol ((G.partiteDist_eq_zero_iff_colorable hr_pos).mp hdist0)
    by_cases hΔ_lt : Δ < 6 * S.card
    · left
      have hdist_nat : G.partiteDist r ≤ 6 * S.card ^ 2 := by
        have hle : S.card * Δ ≤ S.card * (6 * S.card) := Nat.mul_le_mul_left S.card hΔ_lt.le
        nlinarith [hdist_le, hle]
      have hdist_real : (G.partiteDist r : ℝ) ≤ 24 * δ ^ 2 * (r : ℝ) ^ 20 * (n : ℝ) ^ 2 := by
        have h1 : (G.partiteDist r : ℝ) ≤ 6 * (S.card : ℝ) ^ 2 := by exact_mod_cast hdist_nat
        have hS_nn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        have hsq : (S.card : ℝ) ^ 2 ≤ (2 * δ * (r : ℝ) ^ 10 * (n : ℝ)) ^ 2 := by nlinarith
        nlinarith
      let denom : ℝ := 1 + 1 / (r : ℝ) ^ 3
      have hdenom_pos : 0 < denom := by positivity
      have hdenom_ge1 : 1 ≤ denom := by
        have : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 3 := by positivity
        linarith
      have hdenom_le2 : denom ≤ 2 := by
        have hr3 : (8 : ℝ) ≤ (r : ℝ) ^ 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (r : ℝ) ^ 3 := by gcongr
        have hinv : 1 / (r : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hr3
        dsimp [denom]
        linarith
      let sReal : ℝ := δ * (r : ℝ) * (n : ℝ) / denom
      let s : ℕ := Nat.floor sReal
      have hsReal_gt1 : 1 < sReal := by
        have hmul : (n : ℝ) * denom < (n : ℝ) * (δ * (r : ℝ) * (n : ℝ)) := by
          have hmul_r := mul_lt_mul_of_pos_left hn_dense hr_posR
          have hL : (r : ℝ) * ((n : ℝ) / (r : ℝ) * denom) = (n : ℝ) * denom := by
            field_simp [hr_posR.ne']
          have hR : (r : ℝ) * (δ * (n : ℝ) ^ 2) = (n : ℝ) * (δ * (r : ℝ) * (n : ℝ)) := by ring
          linarith
        have hden_lt : denom < δ * (r : ℝ) * (n : ℝ) :=
          lt_of_mul_lt_mul_left hmul hn_posR.le
        exact (one_lt_div hdenom_pos).mpr hden_lt
      have hs_ge1 : 1 ≤ s := Nat.le_floor (by exact_mod_cast hsReal_gt1.le)
      have hs_ge_quarter : δ * (r : ℝ) * (n : ℝ) / 4 ≤ (s : ℝ) := by
        have hlt_floor : sReal < (s : ℝ) + 1 := Nat.lt_floor_add_one sReal
        have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs_ge1
        have hhalf : sReal / 2 < (s : ℝ) := by linarith
        have hq : δ * (r : ℝ) * (n : ℝ) / 4 ≤ sReal / 2 := by
          have hnum_nn : 0 ≤ δ * (r : ℝ) * (n : ℝ) := by positivity
          have hle_den : 2 * denom ≤ 4 := by linarith
          calc δ * (r : ℝ) * (n : ℝ) / 4
              ≤ δ * (r : ℝ) * (n : ℝ) / (2 * denom) :=
                div_le_div_of_nonneg_left hnum_nn (by positivity) hle_den
            _ = sReal / 2 := by dsimp only [sReal]; rw [div_div, mul_comm denom 2]
        linarith
      have hδr60 : δ * (r : ℝ) ^ 60 < 1 := by
        have hlt' : δ < 1 / (r : ℝ) ^ 60 := by simpa [zpow_neg, one_div] using hδ_lt
        exact (lt_div_iff₀ (by positivity)).mp hlt'
      have hs_le_bound : (s : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 4 := by
        have h1 : (s : ℝ) ≤ sReal := Nat.floor_le (by positivity)
        have h2 : sReal ≤ δ * (r : ℝ) * (n : ℝ) :=
          div_le_self (by positivity) hdenom_ge1
        have hδr5 : δ * (r : ℝ) ^ 5 ≤ 1 := by
          have hr55 : (1 : ℝ) ≤ (r : ℝ) ^ 55 := by
            calc (1 : ℝ) ≤ 2 ^ 55 := by norm_num
              _ ≤ (r : ℝ) ^ 55 := by gcongr
          calc δ * (r : ℝ) ^ 5 = (δ * (r : ℝ) ^ 5) * 1 := (mul_one _).symm
            _ ≤ (δ * (r : ℝ) ^ 5) * (r : ℝ) ^ 55 := by gcongr
            _ = δ * (r : ℝ) ^ 60 := by ring
            _ ≤ 1 := hδr60.le
        have h3 : δ * (r : ℝ) * (n : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 4 := by
          rw [le_div_iff₀ (by positivity)]
          calc δ * (r : ℝ) * (n : ℝ) * (r : ℝ) ^ 4 = (δ * (r : ℝ) ^ 5) * (n : ℝ) := by ring
            _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hδr5 hn_posR.le
            _ = (n : ℝ) := one_mul _
        linarith
      obtain ⟨x, y, m, hm_cpr, hcard_m, hedge_m, hdist_m⟩ :=
        exists_cprGraph_sample (r := r) (n := n) (s := s) hr hs_le_bound
      rw [card_cprVertex hr x y m] at hcard_m
      let GStar := cprGraphOnFin hr x y m hcard_m
      refine ⟨GStar, inferInstance, isCPRGraph_cprGraphOnFin hr hm_cpr hcard_m, ?_, ?_⟩
      · rw [card_edgeFinset_cprGraphOnFin hr x y m hcard_m]
        have hs_le_real : (s : ℝ) ≤ sReal := Nat.floor_le (by positivity)
        have hs_mul_le : ((s : ℝ) * (n : ℝ) / (r : ℝ)) * denom ≤ δ * (n : ℝ) ^ 2 := by
          have hcoeff_nn : 0 ≤ (n : ℝ) / (r : ℝ) * denom := by positivity
          calc ((s : ℝ) * (n : ℝ) / (r : ℝ)) * denom
              = (s : ℝ) * ((n : ℝ) / (r : ℝ) * denom) := by ring
            _ ≤ sReal * ((n : ℝ) / (r : ℝ) * denom) :=
                mul_le_mul_of_nonneg_right hs_le_real hcoeff_nn
            _ = δ * (n : ℝ) ^ 2 := by
                dsimp [sReal]
                field_simp [hr_posR.ne', hdenom_pos.ne']
        have hedgeR : (G.edgeFinset.card : ℝ) ≤ ((cprGraph r x y m).edgeFinset.card : ℝ) := by
          dsimp [denom] at hs_mul_le
          linarith
        exact_mod_cast hedgeR
      · rw [partiteDist_cprGraphOnFin hr hm_cpr hcard_m]
        have hsqrt_ge :
            24 * δ ^ 2 * (r : ℝ) ^ 20 * (n : ℝ) ^ 2 ≤
              Real.sqrt ((s : ℝ) ^ 3 * (n : ℝ)) / (r : ℝ) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          refine Real.le_sqrt_of_sq_le ?_
          have hr19 : (36864 : ℝ) ≤ (r : ℝ) ^ 19 := by
            calc (36864 : ℝ) ≤ 2 ^ 19 := by norm_num
              _ ≤ (r : ℝ) ^ 19 := by gcongr
          have hcoeff : 36864 * δ * (r : ℝ) ^ 41 ≤ 1 := by
            calc 36864 * δ * (r : ℝ) ^ 41 ≤ (r : ℝ) ^ 19 * δ * (r : ℝ) ^ 41 := by gcongr
              _ = δ * (r : ℝ) ^ 60 := by ring
              _ ≤ 1 := hδr60.le
          have hs3_ge : (δ * (r : ℝ) * (n : ℝ) / 4) ^ 3 * (n : ℝ) ≤ (s : ℝ) ^ 3 * (n : ℝ) := by
            have hcube : (δ * (r : ℝ) * (n : ℝ) / 4) ^ 3 ≤ (s : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hs_ge_quarter 3
            exact mul_le_mul_of_nonneg_right hcube hn_posR.le
          have hbase_nn : 0 ≤ δ ^ 3 * (r : ℝ) ^ 3 * (n : ℝ) ^ 4 / 64 := by positivity
          calc (24 * δ ^ 2 * (r : ℝ) ^ 20 * (n : ℝ) ^ 2 * (r : ℝ) ^ 2) ^ 2
              = (36864 * δ * (r : ℝ) ^ 41) * (δ ^ 3 * (r : ℝ) ^ 3 * (n : ℝ) ^ 4 / 64) := by ring
            _ ≤ 1 * (δ ^ 3 * (r : ℝ) ^ 3 * (n : ℝ) ^ 4 / 64) :=
                mul_le_mul_of_nonneg_right hcoeff hbase_nn
            _ = (δ * (r : ℝ) * (n : ℝ) / 4) ^ 3 * (n : ℝ) := by ring
            _ ≤ (s : ℝ) ^ 3 * (n : ℝ) := hs3_ge
        have hdistR : (G.partiteDist r : ℝ) ≤ ((cprGraph r x y m).partiteDist r : ℝ) := by
          have hm_le : Real.sqrt ((s : ℝ) ^ 3 * (n : ℝ)) / (r : ℝ) ^ 2 ≤
              ((cprGraph r x y m).partiteDist r : ℝ) := hdist_m
          linarith
        have hdist_eq : ((cprGraph r x y m).partiteDist r : ℝ) = ((x * y : ℕ) : ℝ) := by
          rw [partiteDist_cprGraph hr hm_cpr]
        rw [hdist_eq] at hdistR
        exact_mod_cast hdistR
    · right
      have hΔ_ge : 6 * S.card ≤ Δ := by omega
      obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V)
        (Finset.univ_nonempty_iff.mpr hVne) (internalDeg G VPart)
      obtain ⟨i₀, _, hui₀⟩ := Finset.mem_biUnion.mp (hV_cov.symm ▸ Finset.mem_univ u)
      have hu_deg : (G.neighborFinset u ∩ VPart i₀).card = Δ := by
        rw [← internalDeg_eq_card_inter G hV_disj hui₀]
        exact hu_eq.symm
      have huS : u ∈ S := by
        by_contra hu_not
        have huSc : u ∈ Sᶜ := Finset.mem_compl.mpr hu_not
        obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ huSc)
        have hji : j = i₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hV_disj hne) (hUV j huj) hui₀
        have huUi₀ : u ∈ U i₀ := hji ▸ huj
        have hsubS : G.neighborFinset u ∩ VPart i₀ ⊆ S := by
          intro w hw
          by_contra hw_not
          have hwSc : w ∈ Sᶜ := Finset.mem_compl.mpr hw_not
          obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ hwSc)
          have hki : k = i₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hV_disj hne) (hUV k hwk) (Finset.mem_inter.mp hw).2
          exact hU_indep i₀ u huUi₀ w (hki ▸ hwk)
            ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1)
        have hleS : Δ ≤ S.card := hu_deg ▸ Finset.card_le_card hsubS
        omega
      let T : Fin r → Finset V := fun i ↦ G.neighborFinset u ∩ U i
      have hV_sdiff : ∀ i : Fin r, VPart i \ U i ⊆ S := by
        intro i w hw
        rw [Finset.mem_sdiff] at hw
        by_contra hw_not
        have hwSc : w ∈ Sᶜ := Finset.mem_compl.mpr hw_not
        obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp (hU_cov.symm ▸ hwSc)
        have hki : k = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hV_disj hne) (hUV k hwk) hw.1
        exact hw.2 (hki ▸ hwk)
      have hT_ge : ∀ i : Fin r, 5 * Δ ≤ 6 * (T i).card := by
        intro i
        have hmc := hmaxcut u huS i₀ i hui₀
        rw [hu_deg] at hmc
        have hcov_i : G.neighborFinset u ∩ VPart i ⊆ T i ∪ S := by
          intro w hw
          rw [Finset.mem_inter] at hw
          by_cases hwU : w ∈ U i
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw.1, hwU⟩)
          · exact Finset.mem_union_right _ (hV_sdiff i (Finset.mem_sdiff.mpr ⟨hw.2, hwU⟩))
        have hle_union : Δ ≤ (T i).card + S.card :=
          hmc.trans ((Finset.card_le_card hcov_i).trans (Finset.card_union_le _ _))
        omega
      have hT_cf :
          (G.induce (((Finset.univ : Finset (Fin r)).biUnion T : Finset V) : Set V)).CliqueFree
            r := by
        intro C hC
        let C' : Finset V := insert u (C.image Subtype.val)
        have hu_not : u ∉ C.image Subtype.val := by
          rw [Finset.mem_image]
          rintro ⟨w, _, hwu⟩
          obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (hwu ▸ Finset.mem_coe.mp w.2)
          have hadj : G.Adj u u := (G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hwi).1
          exact G.loopless.irrefl u hadj
        have hC' : G.IsNClique (r + 1) C' := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [C', Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
              Set.mem_image] at hx hy
            rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
            · exact (hxy rfl).elim
            · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp y'.2)
              exact (G.mem_neighborFinset x y'.1).mp (Finset.mem_inter.mp hwi).1
            · obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp x'.2)
              exact ((G.mem_neighborFinset y x'.1).mp (Finset.mem_inter.mp hwi).1).symm
            · exact hC.1 hx' hy' (fun h ↦ hxy (congrArg Subtype.val h))
          · rw [Finset.card_insert_of_notMem hu_not,
              Finset.card_image_of_injective _ Subtype.val_injective, hC.2]
        exact hcf C' hC'
      have hmiss_ge :
          (Δ ^ 2 + 1) / 2 ≤
            ((SimpleGraph.completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card := by
        refine SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree G hr hU_disj
          (fun i ↦ Finset.inter_subset_right) hT_cf fun i j _ ↦ ?_
        have hTi := hT_ge i
        have hTj := hT_ge j
        have hΔ6 : 6 ≤ Δ := by omega
        have hΔ_sq : 36 ≤ Δ ^ 2 := by nlinarith
        have h25 : 25 * Δ ^ 2 ≤ 36 * ((T i).card * (T j).card) := by nlinarith
        have hdiv : (Δ ^ 2 + 1) / 2 ≤ (T i).card * (T j).card := by
          refine Nat.div_le_of_le_mul ?_
          omega
        exact hdiv
      have hΔ_miss :
          Δ ^ 2 ≤
            2 * ((SimpleGraph.completeMultipartiteOn U).edgeFinset \ G.edgeFinset).card := by
        omega
      have hΔ_boundR : (Δ : ℝ) ^ 2 * (r : ℝ) ^ 9 ≤ 2 * (n : ℝ) ^ 2 := by
        have h1 :
            (Δ : ℝ) ^ 2 ≤
              2 * (((SimpleGraph.completeMultipartiteOn U).edgeFinset \
                G.edgeFinset).card : ℝ) := by
          exact_mod_cast hΔ_miss
        have h2 :
            2 * (((SimpleGraph.completeMultipartiteOn U).edgeFinset \
              G.edgeFinset).card : ℝ) ≤ 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ 9) :=
          mul_le_mul_of_nonneg_left hmiss (by norm_num)
        have h3 : (Δ : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 / (r : ℝ) ^ 9) := h1.trans h2
        have hr9_pos : (0 : ℝ) < (r : ℝ) ^ 9 := by positivity
        have h4 :=
          (le_div_iff₀ hr9_pos).mp
            (by linarith [h3] : (Δ : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 / (r : ℝ) ^ 9)
        linarith
      have hΔ_bound : Δ ^ 2 * r ^ 9 ≤ 2 * n ^ 2 := by exact_mod_cast hΔ_boundR
      exact ⟨hcol, hS_pos, hΔ_ge, ⟨u, huS, i₀, hui₀, hu_deg⟩, hΔ_bound, hsum_ind⟩

end Papers.arxiv_2004_10685
