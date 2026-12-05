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

public import Papers.arxiv_2004_10685.CandidateGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Crossing-Edge Comparison Between `G` and the Candidate `CPR_r` Graph (Section 4.2)

This module formalizes the first half of Section 4.2 of Korándi, Roberts, and Scott
(`arXiv:2004.10685`) under standard Lean axioms:

## Main declarations

- `two_mul_candidateGraph_card_add_wanted_ge`, `candidateGraph_crossing_ge_real`: lower bounds on
  the crossing edges of `candidateGraph D hr`.
- `card_sdiff_completeMultipartiteOn_partQ_ge`, `sdiff_partQ_subset_sdiff_VPart_bothQ`: lower bound
  `Δ² + b₁ b₂` on crossing edges missed by `G` inside `Q`.

## Source correspondence

-  (Proposition 4.5): `two_mul_candidateGraph_card_add_wanted_ge`,
  `candidateGraph_crossing_ge_real`.
-  (Lemma 4.6): `card_sdiff_completeMultipartiteOn_partQ_ge`,
  `sdiff_partQ_subset_sdiff_VPart_bothQ`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

/-! ### 1. Proposition 4.5 (`yaycounting`): Crossing-Edge Lower Bound for `candidateGraph` -/

section CandidateCrossing

private lemma two_mul_sum_pair_lt {r : ℕ} (f : Fin r → ℕ) :
    2 * (∑ i : Fin r, ∑ j : Fin r, if i < j then f i * f j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then f i * f j else 0 := by
  have h1 :
      (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then f i * f j else 0) =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then f i * f j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then f i * f j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hji, hji.ne', hji.not_gt]
  have h2 :
      (∑ i : Fin r, ∑ j : Fin r, if j < i then f i * f j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then f i * f j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  omega

private lemma card_edgeFinset_completeMultipartiteOn_eq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {U : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j)) :
    (SimpleGraph.completeMultipartiteOn U).edgeFinset.card =
      ∑ i : Fin r, ∑ j : Fin r, if i < j then (U i).card * (U j).card else 0 := by
  have h2 := two_mul_card_edgeFinset_completeMultipartiteOn hdisj
  have hlt := two_mul_sum_pair_lt (fun i ↦ (U i).card)
  omega

private lemma sum_two_le_sum_abc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    aCount D i₀ + aCount D i₁ + bCount D i₀ + bCount D i₁ + cCount D i₀ ≤ kCard D := by
  intro i₀ i₁
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have ha : aCount D i₀ + aCount D i₁ ≤ ∑ i : Fin r, aCount D i :=
    Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) (Finset.mem_univ i₁) hne
  have hb : bCount D i₀ + bCount D i₁ ≤ ∑ i : Fin r, bCount D i :=
    Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) (Finset.mem_univ i₁) hne
  have hc : cCount D i₀ ≤ ∑ i : Fin r, cCount D i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hsum := sum_abc_eq_kCard D
  omega

/-- Natural-number cleared lower bound on the crossing edges of the candidate `CPR_r` graph:
`2 * e_cross(G*) ≥ 2 * ∑_{i < j} |V_i| |V_j| - (2Δ² + 2 b₁b₂ + 2 m₁ κ₂ + 2(k - m₁)κ₁ + (a₁+a₂)Δ)`.
-/
theorem two_mul_candidateGraph_card_add_wanted_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) [DecidableRel (candidateGraph D hr).Adj] :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let m₁ := aCount D i₀ + bCount D i₀ + cCount D i₀
    2 * (SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card + 2 * (kCard D * D.Δ) ≤
      2 * (candidateGraph D hr).edgeFinset.card +
        (2 * D.Δ ^ 2 + 2 * (bCount D i₀ * bCount D i₁) +
          2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀ +
          (aCount D i₀ + aCount D i₁) * D.Δ) := by
  intro i₀ i₁ m₁
  let Vcard : Fin r → ℕ := fun i ↦ (D.VPart i).card
  let T : Fin r → ℕ := fun i ↦
    if i.1 = 0 then D.Δ + candidateN D hr i
    else if i.1 = 1 then kCard D + D.Δ + candidateN D hr i
    else candidateN D hr i
  have hcomp :
      (SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then Vcard i * Vcard j else 0 :=
    card_edgeFinset_completeMultipartiteOn_eq D.hV_disj
  have hcand :
      (candidateGraph D hr).edgeFinset.card + D.Δ ^ 2 + kCard D * candidateN D hr i₀ =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) + kCard D * D.Δ := by
    rw [card_edgeFinset_candidateGraph_eq D hr]
    exact card_edgeFinset_cprGraph_eq_std hr (kCard D) D.Δ (candidateN D hr)
  have hsplitV := sum_pair_lt_split_two hr Vcard
  have hsplitT := sum_pair_lt_split_two hr T
  have htail_eq : ∀ i : Fin r, 2 ≤ i.1 → T i = Vcard i := fun i hi ↦ by
    have h0 : i.1 ≠ 0 := by omega
    have h1 : i.1 ≠ 1 := by omega
    simp only [T, h0, h1, ↓reduceIte, candidateN_ge_two D hr hi, Vcard, card_VPart_eq]
  have hS2 :
      (∑ j : Fin r, if 2 ≤ j.1 then T j else 0) =
        ∑ j : Fin r, if 2 ≤ j.1 then Vcard j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · exact htail_eq j hj
    · rfl
  have hP2 :
      (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then T i * T j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then Vcard i * Vcard j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · have hj : 2 ≤ j.1 := by have : i.1 < j.1 := hij.2; omega
      rw [htail_eq i hij.1, htail_eq j hj]
    · rfl
  have hc₀ : cCount D i₀ ≤ κ D i₀ := cCount_le_κ_zero D hr
  have hk₁ : kCard D ≤ κ D i₁ := kCard_le_κ_one D hr
  have hsum_le : aCount D i₀ + aCount D i₁ + bCount D i₀ + bCount D i₁ + cCount D i₀ ≤ kCard D :=
    sum_two_le_sum_abc hr D
  have hm₁_le : m₁ ≤ kCard D := by dsimp [m₁]; omega
  have hn₀ : candidateN D hr i₀ = κ D i₀ + aCount D i₀ - cCount D i₀ := candidateN_zero D hr
  have hn₁ :
      candidateN D hr i₁ =
        κ D i₁ + aCount D i₀ + bCount D i₀ + cCount D i₀ + 2 * aCount D i₁ + bCount D i₁ -
          kCard D :=
    candidateN_one D hr
  have hV₀ : Vcard i₀ = κ D i₀ + D.Δ + 2 * aCount D i₀ + bCount D i₀ := card_VPart_eq D i₀
  have hV₁ : Vcard i₁ = κ D i₁ + D.Δ + 2 * aCount D i₁ + bCount D i₁ := card_VPart_eq D i₁
  have hT₀ : T i₀ = D.Δ + candidateN D hr i₀ := by simp [T, i₀]
  have hT₁ : T i₁ = kCard D + D.Δ + candidateN D hr i₁ := by simp [T, i₁]
  have hT01_sum : T i₀ + T i₁ = Vcard i₀ + Vcard i₁ := by omega
  have hcross_eq :
      (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) + Vcard i₀ * Vcard i₁ =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then Vcard i * Vcard j else 0) + T i₀ * T i₁ := by
    rw [hsplitT, hsplitV, hS2, hP2, hT01_sum]
    ring
  zify
  have hcandZ :
      ((candidateGraph D hr).edgeFinset.card : ℤ) + (D.Δ : ℤ) ^ 2 +
          (kCard D : ℤ) * (candidateN D hr i₀ : ℤ) =
        ((∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0 : ℕ) : ℤ) +
          (kCard D : ℤ) * (D.Δ : ℤ) := by
    exact_mod_cast hcand
  have hcrossZ :
      ((∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0 : ℕ) : ℤ) +
          (Vcard i₀ : ℤ) * (Vcard i₁ : ℤ) =
        ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℤ) +
          (T i₀ : ℤ) * (T i₁ : ℤ) := by
    rw [hcomp]
    exact_mod_cast hcross_eq
  have hn₀Z :
      (candidateN D hr i₀ : ℤ) = (κ D i₀ : ℤ) + (aCount D i₀ : ℤ) - (cCount D i₀ : ℤ) := by
    rw [hn₀, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hT₀Z : (T i₀ : ℤ) = (κ D i₀ : ℤ) + (D.Δ : ℤ) + (aCount D i₀ : ℤ) - (cCount D i₀ : ℤ) := by
    rw [hT₀]
    push_cast
    rw [hn₀Z]
    ring
  have hT₁Z :
      (T i₁ : ℤ) =
        (κ D i₁ : ℤ) + (D.Δ : ℤ) + (aCount D i₀ : ℤ) + (bCount D i₀ : ℤ) + (cCount D i₀ : ℤ) +
          2 * (aCount D i₁ : ℤ) + (bCount D i₁ : ℤ) := by
    rw [hT₁, hn₁]
    have hsub :
        kCard D ≤
          κ D i₁ + aCount D i₀ + bCount D i₀ + cCount D i₀ + 2 * aCount D i₁ + bCount D i₁ := by
      omega
    push_cast
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  have hV₀Z :
      (Vcard i₀ : ℤ) = (κ D i₀ : ℤ) + (D.Δ : ℤ) + 2 * (aCount D i₀ : ℤ) + (bCount D i₀ : ℤ) := by
    exact_mod_cast hV₀
  have hV₁Z :
      (Vcard i₁ : ℤ) = (κ D i₁ : ℤ) + (D.Δ : ℤ) + 2 * (aCount D i₁ : ℤ) + (bCount D i₁ : ℤ) := by
    exact_mod_cast hV₁
  have hm₁_subZ :
      ((kCard D - m₁ : ℕ) : ℤ) =
        (kCard D : ℤ) - ((aCount D i₀ : ℤ) + (bCount D i₀ : ℤ) + (cCount D i₀ : ℤ)) := by
    rw [Nat.cast_sub hm₁_le]
    dsimp [m₁]
  set a₀ : ℤ := (aCount D i₀ : ℤ)
  set b₀ : ℤ := (bCount D i₀ : ℤ)
  set c₀ : ℤ := (cCount D i₀ : ℤ)
  set a₁ : ℤ := (aCount D i₁ : ℤ)
  set b₁ : ℤ := (bCount D i₁ : ℤ)
  set k : ℤ := (kCard D : ℤ)
  set Δ : ℤ := (D.Δ : ℤ)
  set Λ : ℤ :=
    a₀ * (k + 2 * a₁ + b₁ - a₀ - b₀) + a₁ * (2 * b₀ + 2 * c₀) - c₀ * (k - b₀ - b₁ - c₀)
  have hsumZ : a₀ + a₁ + b₀ + b₁ + c₀ ≤ k := by
    dsimp [a₀, a₁, b₀, b₁, c₀, k]
    exact_mod_cast hsum_le
  have hΔZ : 6 * k ≤ Δ := by
    dsimp [k, Δ]
    exact_mod_cast six_mul_kCard_le_Δ D
  have ha₀_nn : 0 ≤ a₀ := Nat.cast_nonneg _
  have ha₁_nn : 0 ≤ a₁ := Nat.cast_nonneg _
  have hb₀_nn : 0 ≤ b₀ := Nat.cast_nonneg _
  have hb₁_nn : 0 ≤ b₁ := Nat.cast_nonneg _
  have hc₀_nn : 0 ≤ c₀ := Nat.cast_nonneg _
  have hk_nn : 0 ≤ k := Nat.cast_nonneg _
  have hΛ_le : Λ ≤ (a₀ + a₁) * (3 * k) := by
    have h1 : a₀ * (k + 2 * a₁ + b₁ - a₀ - b₀) ≤ a₀ * (3 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₀_nn
    have h2 : a₁ * (2 * b₀ + 2 * c₀) ≤ a₁ * (3 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁_nn
    have h3 : 0 ≤ c₀ * (k - b₀ - b₁ - c₀) := mul_nonneg hc₀_nn (by linarith)
    dsimp [Λ]
    linarith
  have h2Λ_le : 2 * Λ ≤ (a₀ + a₁) * Δ := by
    calc 2 * Λ ≤ 2 * ((a₀ + a₁) * (3 * k)) := by linarith
      _ = (a₀ + a₁) * (6 * k) := by ring
      _ ≤ (a₀ + a₁) * Δ := mul_le_mul_of_nonneg_left hΔZ (add_nonneg ha₀_nn ha₁_nn)
  have hid :
      2 * ((candidateGraph D hr).edgeFinset.card : ℤ) +
          (2 * Δ ^ 2 + 2 * (b₀ * b₁) + 2 * (a₀ + b₀ + c₀) * (κ D i₁ : ℤ) +
            2 * ((kCard D - m₁ : ℕ) : ℤ) * (κ D i₀ : ℤ) + (a₀ + a₁) * Δ) -
        (2 * ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℤ) +
          2 * (k * Δ)) =
        (a₀ + a₁) * Δ - 2 * Λ := by
    have he :
        ((candidateGraph D hr).edgeFinset.card : ℤ) -
            ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℤ) =
          (T i₀ : ℤ) * (T i₁ : ℤ) - (Vcard i₀ : ℤ) * (Vcard i₁ : ℤ) + k * Δ - Δ ^ 2 -
            k * (candidateN D hr i₀ : ℤ) := by
      linarith
    calc 2 * ((candidateGraph D hr).edgeFinset.card : ℤ) +
          (2 * Δ ^ 2 + 2 * (b₀ * b₁) + 2 * (a₀ + b₀ + c₀) * (κ D i₁ : ℤ) +
            2 * ((kCard D - m₁ : ℕ) : ℤ) * (κ D i₀ : ℤ) + (a₀ + a₁) * Δ) -
        (2 * ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℤ) +
          2 * (k * Δ))
        = 2 * (((candidateGraph D hr).edgeFinset.card : ℤ) -
              ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℤ)) +
            (2 * Δ ^ 2 + 2 * (b₀ * b₁) + 2 * (a₀ + b₀ + c₀) * (κ D i₁ : ℤ) +
              2 * ((kCard D - m₁ : ℕ) : ℤ) * (κ D i₀ : ℤ) + (a₀ + a₁) * Δ - 2 * (k * Δ)) := by
          ring
      _ = 2 * ((T i₀ : ℤ) * (T i₁ : ℤ) - (Vcard i₀ : ℤ) * (Vcard i₁ : ℤ) + k * Δ - Δ ^ 2 -
              k * (candidateN D hr i₀ : ℤ)) +
            (2 * Δ ^ 2 + 2 * (b₀ * b₁) + 2 * (a₀ + b₀ + c₀) * (κ D i₁ : ℤ) +
              2 * ((kCard D - m₁ : ℕ) : ℤ) * (κ D i₀ : ℤ) + (a₀ + a₁) * Δ - 2 * (k * Δ)) := by
          rw [he]
      _ = (a₀ + a₁) * Δ - 2 * Λ := by
          rw [hT₀Z, hT₁Z, hV₀Z, hV₁Z, hn₀Z, hm₁_subZ]
          dsimp [Λ]
          ring
  dsimp [m₁]
  linarith

/-- Real-valued lower bound on the crossing edges of the candidate `CPR_r` graph:
`e(G*) - k Δ ≥ ∑_{i < j} |V_i| |V_j| - (Δ² + b₁b₂ + m₁ κ₂ + (k - m₁)κ₁ + (a₁ + a₂)Δ / 2)`. -/
theorem candidateGraph_crossing_ge_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) [DecidableRel (candidateGraph D hr).Adj] :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let m₁ := aCount D i₀ + bCount D i₀ + cCount D i₀
    ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℝ) -
      ((D.Δ : ℝ) ^ 2 + (bCount D i₀ : ℝ) * (bCount D i₁ : ℝ) +
        (m₁ : ℝ) * (κ D i₁ : ℝ) + ((kCard D : ℝ) - (m₁ : ℝ)) * (κ D i₀ : ℝ) +
        ((aCount D i₀ : ℝ) + (aCount D i₁ : ℝ)) * (D.Δ : ℝ) / 2) ≤
      ((candidateGraph D hr).edgeFinset.card : ℝ) - (kCard D : ℝ) * (D.Δ : ℝ) := by
  intro i₀ i₁ m₁
  have hnat := two_mul_candidateGraph_card_add_wanted_ge hr D
  have hm₁_le : aCount D i₀ + bCount D i₀ + cCount D i₀ ≤ kCard D := by
    have hsum := sum_two_le_sum_abc hr D
    dsimp [i₀]
    omega
  have hreal :
      (2 : ℝ) * ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset.card : ℝ) +
          2 * ((kCard D : ℝ) * (D.Δ : ℝ)) ≤
        2 * ((candidateGraph D hr).edgeFinset.card : ℝ) +
          (2 * (D.Δ : ℝ) ^ 2 + 2 * ((bCount D i₀ : ℝ) * (bCount D i₁ : ℝ)) +
            2 * (m₁ : ℝ) * (κ D i₁ : ℝ) +
            2 * ((kCard D - m₁ : ℕ) : ℝ) * (κ D i₀ : ℝ) +
            ((aCount D i₀ : ℝ) + (aCount D i₁ : ℝ)) * (D.Δ : ℝ)) := by
    exact_mod_cast hnat
  have hsub : ((kCard D - m₁ : ℕ) : ℝ) = (kCard D : ℝ) - (m₁ : ℝ) := by
    rw [Nat.cast_sub hm₁_le]
  rw [hsub] at hreal
  linarith

end CandidateCrossing

/-! ### 2. Lemma 4.6 (`doubleup`): Missing Crossing Edges Induced by `Q` -/

section DoubleUp

private abbrev TransP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (D : PartiteMatchingPartition G r) : Type _ :=
  ∀ i : Fin r, {v : V // v ∈ D.P i}

private def badTrans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) : Finset (TransP D) :=
  Finset.univ.filter fun t ↦
    (t ⟨0, by omega⟩).1 ∈ bLeftVerts D ⟨0, by omega⟩ ∧
      (t ⟨1, by omega⟩).1 ∈ bLeftVerts D ⟨1, by omega⟩

private lemma card_transP {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (D : PartiteMatchingPartition G r) :
    Fintype.card (TransP D) = D.Δ ^ r := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, D.hP_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_restProd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {a b : Fin r} (hab : a ≠ b) :
    Fintype.card (∀ k : {i : Fin r // i ≠ a ∧ i ≠ b}, {v : V // v ∈ D.P k.1}) =
      D.Δ ^ (r - 2) := by
  have hsub :
      (Finset.univ : Finset (Fin r)) =
        insert a (insert b ((Finset.univ : Finset (Fin r)).filter fun i ↦ i ≠ a ∧ i ≠ b)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  have ha_not :
      a ∉ insert b ((Finset.univ : Finset (Fin r)).filter fun i ↦ i ≠ a ∧ i ≠ b) := by
    simp [hab]
  have hb_not : b ∉ ((Finset.univ : Finset (Fin r)).filter fun i ↦ i ≠ a ∧ i ≠ b) := by
    simp
  have hcard_univ := congrArg Finset.card hsub
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem ha_not,
    Finset.card_insert_of_notMem hb_not] at hcard_univ
  have hcard_rest : Fintype.card {i : Fin r // i ≠ a ∧ i ≠ b} = r - 2 := by
    rw [Fintype.card_subtype]
    omega
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, D.hP_card, Finset.prod_const, Finset.card_univ, hcard_rest]

private lemma card_badTrans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    (badTrans D hr).card = bCount D i₀ * bCount D i₁ * D.Δ ^ (r - 2) := by
  intro i₀ i₁
  let rest := {k : Fin r // k ≠ i₀ ∧ k ≠ i₁}
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e :
      {t : TransP D // t ∈ badTrans D hr} ≃
        {v : V // v ∈ bLeftVerts D i₀} × {v : V // v ∈ bLeftVerts D i₁} ×
          (∀ k : rest, {v : V // v ∈ D.P k.1}) :=
    { toFun := fun ⟨t, ht⟩ ↦
        have hmem := (Finset.mem_filter.mp ht).2
        (⟨(t i₀).1, hmem.1⟩, ⟨(t i₁).1, hmem.2⟩, fun k ↦ t k.1)
      invFun := fun ⟨v₀, v₁, f⟩ ↦
        ⟨fun k ↦
          if h0 : k = i₀ then ⟨v₀.1, h0 ▸ bLeftVerts_subset_P D i₀ v₀.2⟩
          else if h1 : k = i₁ then ⟨v₁.1, h1 ▸ bLeftVerts_subset_P D i₁ v₁.2⟩
          else f ⟨k, h0, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [i₀, i₁]
            simp only [↓reduceDIte, show (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ by
              simp [Fin.ext_iff]]
            exact ⟨v₀.2, v₁.2⟩⟩⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        funext k
        apply Subtype.ext
        by_cases h0 : k = i₀
        · subst h0; simp
        · by_cases h1 : k = i₁
          · subst h1; simp [h0]
          · simp [h0, h1]
      right_inv := fun ⟨v₀, v₁, f⟩ ↦ by
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (funext fun k ↦ ?_))
        · simp
        · simp [hi₀₁.symm]
        · simp only [k.2.1, k.2.2, ↓reduceDIte]
          rfl }
  have hcard :
      (badTrans D hr).card =
        (bLeftVerts D i₀).card * ((bLeftVerts D i₁).card *
          Fintype.card (∀ k : rest, {v : V // v ∈ D.P k.1})) := by
    rw [← Fintype.card_coe (badTrans D hr), Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  rw [hcard, card_bLeftVerts, card_bLeftVerts, card_restProd hr D hi₀₁, mul_assoc]

private noncomputable def transSupp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (D : PartiteMatchingPartition G r) (hr : 2 ≤ r) (t : TransP D) : Finset V :=
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  if t ∈ badTrans D hr then
    (Finset.univ.image fun i ↦ (t i).1) ∪
      {bLeftToRight D i₀ (t i₀).1, bLeftToRight D i₁ (t i₁).1}
  else
    Finset.univ.image fun i ↦ (t i).1

private lemma mem_partQ_of_mem_transSupp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} {x : V}
    (hx : x ∈ transSupp D hr t) :
    ∃ i : Fin r, x ∈ partQ D i := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  by_cases ht : t ∈ badTrans D hr
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hx
    have hmem := (Finset.mem_filter.mp ht).2
    rcases hx with ⟨i, rfl⟩ | rfl | rfl
    · exact ⟨i, P_subset_partQ D i (t i).2⟩
    · exact ⟨i₀, bRightVerts_subset_partQ D i₀ (bLeftToRight_mem hmem.1)⟩
    · exact ⟨i₁, bRightVerts_subset_partQ D i₁ (bLeftToRight_mem hmem.2)⟩
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, P_subset_partQ D i (t i).2⟩

private lemma eq_of_mem_P_of_mem_transSupp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} {a : Fin r} {x : V}
    (hxP : x ∈ D.P a) (hxS : x ∈ transSupp D hr t) :
    (t a).1 = x := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hfrom_img : ∀ i : Fin r, (t i).1 = x → (t a).1 = x := by
    intro i hi
    have hia : i = a := by
      by_contra hne
      exact Finset.disjoint_left.mp (P_disjoint D hne) (t i).2 (hi ▸ hxP)
    exact hia ▸ hi
  by_cases ht : t ∈ badTrans D hr
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hxS
    have hmem := (Finset.mem_filter.mp ht).2
    rcases hxS with ⟨i, hi⟩ | h0 | h1
    · exact hfrom_img i hi
    · exfalso
      have hw : x ∈ bRightVerts D i₀ := h0 ▸ bLeftToRight_mem hmem.1
      by_cases ha0 : a = i₀
      · subst ha0
        exact Finset.disjoint_left.mp (disjoint_P_bRightVerts D i₀) hxP hw
      · exact Finset.disjoint_left.mp (partQ_disjoint D ha0)
          (P_subset_partQ D a hxP) (bRightVerts_subset_partQ D i₀ hw)
    · exfalso
      have hw : x ∈ bRightVerts D i₁ := h1 ▸ bLeftToRight_mem hmem.2
      by_cases ha1 : a = i₁
      · subst ha1
        exact Finset.disjoint_left.mp (disjoint_P_bRightVerts D i₁) hxP hw
      · exact Finset.disjoint_left.mp (partQ_disjoint D ha1)
          (P_subset_partQ D a hxP) (bRightVerts_subset_partQ D i₁ hw)
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    obtain ⟨i, hi⟩ := hxS
    exact hfrom_img i hi

private lemma bLeftToRight_eq_of_mem_bRight_of_mem_transSupp {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} {a : Fin r} {x : V}
    (hxR : x ∈ bRightVerts D a) (hxS : x ∈ transSupp D hr t) :
    t ∈ badTrans D hr ∧ (t a).1 ∈ bLeftVerts D a ∧ bLeftToRight D a (t a).1 = x := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hnot_img : ∀ i : Fin r, (t i).1 ≠ x := fun i heq ↦ by
    have hxt : x ∈ D.P i := heq ▸ (t i).2
    by_cases hia : i = a
    · subst hia
      exact Finset.disjoint_left.mp (disjoint_P_bRightVerts D i) hxt hxR
    · exact Finset.disjoint_left.mp (partQ_disjoint D hia)
        (P_subset_partQ D i hxt) (bRightVerts_subset_partQ D a hxR)
  by_cases ht : t ∈ badTrans D hr
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hxS
    have hmem := (Finset.mem_filter.mp ht).2
    rcases hxS with ⟨i, hi⟩ | h0 | h1
    · exact (hnot_img i hi).elim
    · have ha0 : a = i₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (partQ_disjoint D hne)
          (bRightVerts_subset_partQ D a hxR)
          (bRightVerts_subset_partQ D i₀ (h0 ▸ bLeftToRight_mem hmem.1))
      subst ha0
      exact ⟨ht, hmem.1, h0.symm⟩
    · have ha1 : a = i₁ := by
        by_contra hne
        exact Finset.disjoint_left.mp (partQ_disjoint D hne)
          (bRightVerts_subset_partQ D a hxR)
          (bRightVerts_subset_partQ D i₁ (h1 ▸ bLeftToRight_mem hmem.2))
      subst ha1
      exact ⟨ht, hmem.2, h1.symm⟩
  · simp only [transSupp, ht, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    obtain ⟨i, hi⟩ := hxS
    exact (hnot_img i hi).elim

private lemma eq_or_adj_of_mem_transSupp_same_partQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} {a : Fin r} {x y : V}
    (hxS : x ∈ transSupp D hr t) (hyS : y ∈ transSupp D hr t)
    (hxQ : x ∈ partQ D a) (hyQ : y ∈ partQ D a) (hxy : x ≠ y) :
    G.Adj x y := by
  rw [partQ_eq_P_union_bRight, Finset.mem_union] at hxQ hyQ
  rcases hxQ with hxP | hxR <;> rcases hyQ with hyP | hyR
  · have hx_eq := eq_of_mem_P_of_mem_transSupp hr D hxP hxS
    have hy_eq := eq_of_mem_P_of_mem_transSupp hr D hyP hyS
    exact (hxy (hx_eq.symm.trans hy_eq)).elim
  · have hx_eq := eq_of_mem_P_of_mem_transSupp hr D hxP hxS
    obtain ⟨_, hyL, hy_eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hyR hyS
    rw [← hx_eq, ← hy_eq]
    exact bLeftToRight_adj hyL
  · obtain ⟨_, hxL, hx_eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hxR hxS
    have hy_eq := eq_of_mem_P_of_mem_transSupp hr D hyP hyS
    rw [← hx_eq, ← hy_eq]
    exact (bLeftToRight_adj hxL).symm
  · obtain ⟨_, _, hx_eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hxR hxS
    obtain ⟨_, _, hy_eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hyR hyS
    exact (hxy (hx_eq.symm.trans hy_eq)).elim

private lemma eq_of_mem_partQ_of_mem_transSupp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {a : Fin r} {x : V} (hx : x ∈ partQ D a)
    {t₁ t₂ : TransP D} (h1 : x ∈ transSupp D hr t₁) (h2 : x ∈ transSupp D hr t₂) :
    t₁ a = t₂ a := by
  rw [partQ_eq_P_union_bRight, Finset.mem_union] at hx
  rcases hx with hxP | hxR
  · exact Subtype.ext ((eq_of_mem_P_of_mem_transSupp hr D hxP h1).trans
      (eq_of_mem_P_of_mem_transSupp hr D hxP h2).symm)
  · obtain ⟨_, h1L, h1eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hxR h1
    obtain ⟨_, h2L, h2eq⟩ := bLeftToRight_eq_of_mem_bRight_of_mem_transSupp hr D hxR h2
    exact Subtype.ext (bLeftToRight_injOn D a h1L h2L (h1eq.trans h2eq.symm))

private lemma card_transSupp_of_mem_badTrans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} (ht : t ∈ badTrans D hr) :
    (transSupp D hr t).card = r + 2 := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  let base : Finset V := Finset.univ.image fun i ↦ (t i).1
  let w₀ : V := bLeftToRight D i₀ (t i₀).1
  let w₁ : V := bLeftToRight D i₁ (t i₁).1
  have hmem := (Finset.mem_filter.mp ht).2
  have hw₀R : w₀ ∈ bRightVerts D i₀ := bLeftToRight_mem hmem.1
  have hw₁R : w₁ ∈ bRightVerts D i₁ := bLeftToRight_mem hmem.2
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hsupp_eq : transSupp D hr t = insert w₀ (insert w₁ base) := by
    simp [transSupp, ht, base, w₀, w₁, i₀, i₁, Finset.union_comm]
  have hbase_inj : Function.Injective fun i : Fin r ↦ (t i).1 := fun i j hij ↦ by
    by_contra hne
    have hij' : (t i).1 = (t j).1 := hij
    exact Finset.disjoint_left.mp (P_disjoint D hne) (t i).2 (hij' ▸ (t j).2)
  have hcard_base : base.card = r := by
    rw [Finset.card_image_of_injective _ hbase_inj, Finset.card_univ, Fintype.card_fin]
  have hw₁_not : w₁ ∉ base := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    by_cases hia : i = i₁
    · subst hia
      exact Finset.disjoint_left.mp (disjoint_P_bRightVerts D i₁) (hi ▸ (t i₁).2) hw₁R
    · exact Finset.disjoint_left.mp (partQ_disjoint D hia)
        (P_subset_partQ D i (t i).2) (hi ▸ bRightVerts_subset_partQ D i₁ hw₁R)
  have hw₀_not : w₀ ∉ insert w₁ base := by
    rw [Finset.mem_insert]
    rintro (hw01 | hw0b)
    · exact Finset.disjoint_left.mp (partQ_disjoint D hi₀₁)
        (bRightVerts_subset_partQ D i₀ hw₀R) (hw01 ▸ bRightVerts_subset_partQ D i₁ hw₁R)
    · rw [Finset.mem_image] at hw0b
      obtain ⟨i, _, hi⟩ := hw0b
      by_cases hia : i = i₀
      · subst hia
        exact Finset.disjoint_left.mp (disjoint_P_bRightVerts D i₀) (hi ▸ (t i₀).2) hw₀R
      · exact Finset.disjoint_left.mp (partQ_disjoint D hia)
          (P_subset_partQ D i (t i).2) (hi ▸ bRightVerts_subset_partQ D i₀ hw₀R)
  rw [hsupp_eq, Finset.card_insert_of_notMem hw₀_not, Finset.card_insert_of_notMem hw₁_not,
    hcard_base]

private lemma exists_nonAdj_in_finset_of_cliqueFree {V : Type*}
    {G : SimpleGraph V} {r : ℕ}
    (hcf : G.CliqueFree (r + 1)) {S : Finset V} (hcard : r + 1 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra hnone
  push Not at hnone
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT : G.IsNClique (r + 1) T :=
    ⟨fun x hx y hy hxy ↦ hnone x (hTS hx) y (hTS hy) hxy, hTcard⟩
  exact hcf T hT

private lemma sdiff_edge_mem_of_nonAdj_in_transSupp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {t : TransP D} {x y : V}
    (hxS : x ∈ transSupp D hr t) (hyS : y ∈ transSupp D hr t)
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    s(x, y) ∈ (SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset ∧
      ∀ z ∈ s(x, y), z ∈ transSupp D hr t := by
  obtain ⟨i, hxQ⟩ := mem_partQ_of_mem_transSupp hr D hxS
  obtain ⟨j, hyQ⟩ := mem_partQ_of_mem_transSupp hr D hyS
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact hnadj (eq_or_adj_of_mem_transSupp_same_partQ hr D hxS hyS hxQ hyQ hxy)
  refine ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · rw [SimpleGraph.mem_edgeFinset]
    exact (SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint (partQ_disjoint D)).mpr
      ⟨i, j, hij, hxQ, hyQ⟩
  · rw [G.mem_edgeFinset]
    exact hnadj
  · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

private lemma one_le_missing_of_not_mem_badTrans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r)
    {t : TransP D} (ht : t ∉ badTrans D hr) :
    1 ≤
      (((SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset).filter
        fun e ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card := by
  let Pset : Finset V := (Finset.univ : Finset (Fin r)).biUnion D.P
  have hPcf := P_cliqueFree_of_cliqueFree D hcf
  have hPmem : ∀ i : Fin r, (t i).1 ∈ Pset := fun i ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (t i).2⟩
  have hnot_all : ¬ ∀ i j : Fin r, i ≠ j → G.Adj (t i).1 (t j).1 := by
    intro hall
    let g : Fin r → (Pset : Set V) := fun i ↦ ⟨(t i).1, hPmem i⟩
    have hginj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (P_disjoint D hne) (t i).2
        (congrArg Subtype.val hij ▸ (t j).2)
    let C : Finset (Pset : Set V) := Finset.univ.image g
    have hC : (G.induce (Pset : Set V)).IsNClique r C := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_image] at hu hv
        obtain ⟨i, _, rfl⟩ := hu
        obtain ⟨j, _, rfl⟩ := hv
        exact hall i j fun hij ↦ huv (congrArg g hij)
      · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    exact hPcf C hC
  push Not at hnot_all
  obtain ⟨i, j, hij, hnadj⟩ := hnot_all
  have hne : (t i).1 ≠ (t j).1 := fun heq ↦
    Finset.disjoint_left.mp (P_disjoint D hij) (t i).2 (heq ▸ (t j).2)
  have hiS : (t i).1 ∈ transSupp D hr t := by
    simp only [transSupp, ht, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, rfl⟩
  have hjS : (t j).1 ∈ transSupp D hr t := by
    simp only [transSupp, ht, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j, rfl⟩
  obtain ⟨hm, hz⟩ := sdiff_edge_mem_of_nonAdj_in_transSupp hr D hiS hjS hne hnadj
  exact Finset.card_pos.mpr ⟨s((t i).1, (t j).1), Finset.mem_filter.mpr ⟨hm, hz⟩⟩

private lemma two_le_missing_of_mem_badTrans {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r)
    {t : TransP D} (ht : t ∈ badTrans D hr) :
    2 ≤
      (((SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset).filter
        fun e ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card := by
  have hcardS : (transSupp D hr t).card = r + 2 := card_transSupp_of_mem_badTrans hr D ht
  obtain ⟨x₁, hx₁, y₁, hy₁, hne₁, hnadj₁⟩ :=
    exists_nonAdj_in_finset_of_cliqueFree hcf (by omega : r + 1 ≤ (transSupp D hr t).card)
  have hcardS' : ((transSupp D hr t).erase x₁).card = r + 1 := by
    rw [Finset.card_erase_of_mem hx₁, hcardS]
    omega
  obtain ⟨x₂, hx₂, y₂, hy₂, hne₂, hnadj₂⟩ :=
    exists_nonAdj_in_finset_of_cliqueFree hcf
      (by omega : r + 1 ≤ ((transSupp D hr t).erase x₁).card)
  have hx₂S : x₂ ∈ transSupp D hr t := Finset.erase_subset _ _ hx₂
  have hy₂S : y₂ ∈ transSupp D hr t := Finset.erase_subset _ _ hy₂
  obtain ⟨hm₁, hz₁⟩ := sdiff_edge_mem_of_nonAdj_in_transSupp hr D hx₁ hy₁ hne₁ hnadj₁
  obtain ⟨hm₂, hz₂⟩ := sdiff_edge_mem_of_nonAdj_in_transSupp hr D hx₂S hy₂S hne₂ hnadj₂
  have he_ne : s(x₁, y₁) ≠ s(x₂, y₂) := by
    intro heq
    have hx_in : x₁ ∈ s(x₂, y₂) := heq ▸ Sym2.mem_mk_left x₁ y₁
    rcases Sym2.mem_iff.mp hx_in with rfl | rfl
    · exact (Finset.mem_erase.mp hx₂).1 rfl
    · exact (Finset.mem_erase.mp hy₂).1 rfl
  have hsub :
      ({s(x₁, y₁), s(x₂, y₂)} : Finset (Sym2 V)) ⊆
        ((SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset).filter
          fun e ↦ ∀ z ∈ e, z ∈ transSupp D hr t := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he2
    · exact Finset.mem_filter.mpr ⟨hm₁, hz₁⟩
    · rw [Finset.mem_singleton] at he2
      subst he2
      exact Finset.mem_filter.mpr ⟨hm₂, hz₂⟩
  calc 2 = ({s(x₁, y₁), s(x₂, y₂)} : Finset (Sym2 V)).card :=
        (Finset.card_pair he_ne).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma card_fiber_mem_missQ_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (D : PartiteMatchingPartition G r) {e : Sym2 V}
    (he : e ∈ (SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset) :
    (Finset.univ.filter fun t : TransP D ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card ≤
      D.Δ ^ (r - 2) := by
  induction e using Sym2.ind with | _ x y =>
  have heQ : (SimpleGraph.completeMultipartiteOn (partQ D)).Adj x y :=
    (SimpleGraph.completeMultipartiteOn (partQ D)).mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
  obtain ⟨a, b, hab, hxQ, hyQ⟩ :=
    (SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint (partQ_disjoint D)).mp heQ
  let rest := {k : Fin r // k ≠ a ∧ k ≠ b}
  let proj : TransP D → (∀ k : rest, {v : V // v ∈ D.P k.1}) := fun t k ↦ t k.1
  have hinj :
      Set.InjOn proj
        (Finset.univ.filter fun t : TransP D ↦ ∀ z ∈ s(x, y), z ∈ transSupp D hr t) := by
    intro t₁ ht₁ t₂ ht₂ hproj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    funext k
    by_cases hka : k = a
    · subst hka
      exact eq_of_mem_partQ_of_mem_transSupp hr D hxQ
        (ht₁ x (Sym2.mem_mk_left x y)) (ht₂ x (Sym2.mem_mk_left x y))
    · by_cases hkb : k = b
      · subst hkb
        exact eq_of_mem_partQ_of_mem_transSupp hr D hyQ
          (ht₁ y (Sym2.mem_mk_right x y)) (ht₂ y (Sym2.mem_mk_right x y))
      · exact congrFun hproj ⟨k, hka, hkb⟩
  calc (Finset.univ.filter fun t : TransP D ↦ ∀ z ∈ s(x, y), z ∈ transSupp D hr t).card
      ≤ Fintype.card (∀ k : rest, {v : V // v ∈ D.P k.1}) :=
        Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = D.Δ ^ (r - 2) := card_restProd hr D hab

/-- `G` misses at least `Δ^2 + b_1 b_2` crossing edges induced by `Q`. -/
theorem card_sdiff_completeMultipartiteOn_partQ_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    D.Δ ^ 2 + bCount D i₀ * bCount D i₁ ≤
      ((SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset).card := by
  classical
  intro i₀ i₁
  let missQ : Finset (Sym2 V) :=
    (SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset
  let f : TransP D → ℕ := fun t ↦ (missQ.filter fun e ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card
  have hsum_comm :
      (∑ t : TransP D, f t) =
        ∑ e ∈ missQ,
          (Finset.univ.filter fun t : TransP D ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card := by
    simp only [f, Finset.card_filter]
    rw [Finset.sum_comm]
  have hRHS : (∑ t : TransP D, f t) ≤ missQ.card * D.Δ ^ (r - 2) := by
    rw [hsum_comm]
    calc (∑ e ∈ missQ,
            (Finset.univ.filter fun t : TransP D ↦ ∀ z ∈ e, z ∈ transSupp D hr t).card)
        ≤ ∑ _e ∈ missQ, D.Δ ^ (r - 2) :=
          Finset.sum_le_sum fun e he ↦ card_fiber_mem_missQ_le hr D he
      _ = missQ.card * D.Δ ^ (r - 2) := by simp
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (TransP D))
      (fun t ↦ t ∈ badTrans D hr) f).symm
  have hbad_set : (Finset.univ.filter fun t : TransP D ↦ t ∈ badTrans D hr) = badTrans D hr := by
    ext t
    simp
  have hbad_ge :
      2 * (badTrans D hr).card ≤ ∑ t ∈ badTrans D hr, f t := by
    calc 2 * (badTrans D hr).card
        = ∑ _t ∈ badTrans D hr, 2 := by simp [mul_comm]
      _ ≤ ∑ t ∈ badTrans D hr, f t :=
          Finset.sum_le_sum fun t ht ↦ two_le_missing_of_mem_badTrans hr hcf D ht
  have hgood_ge :
      (Finset.univ.filter fun t : TransP D ↦ t ∉ badTrans D hr).card ≤
        ∑ t ∈ Finset.univ.filter (fun t : TransP D ↦ t ∉ badTrans D hr), f t := by
    calc (Finset.univ.filter fun t : TransP D ↦ t ∉ badTrans D hr).card
        = ∑ _t ∈ Finset.univ.filter (fun t : TransP D ↦ t ∉ badTrans D hr), 1 := by simp
      _ ≤ ∑ t ∈ Finset.univ.filter (fun t : TransP D ↦ t ∉ badTrans D hr), f t := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          exact one_le_missing_of_not_mem_badTrans hr hcf D (Finset.mem_filter.mp ht).2
  have hpart_card :
      (badTrans D hr).card + (Finset.univ.filter fun t : TransP D ↦ t ∉ badTrans D hr).card =
        Fintype.card (TransP D) := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (TransP D))
      (fun t ↦ t ∈ badTrans D hr) (fun _ ↦ (1 : ℕ))
    simpa [hbad_set] using hs
  have hpow : D.Δ ^ r = D.Δ ^ 2 * D.Δ ^ (r - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hLHS : (D.Δ ^ 2 + bCount D i₀ * bCount D i₁) * D.Δ ^ (r - 2) ≤ ∑ t : TransP D, f t := by
    have hbad_card := card_badTrans hr D
    have hT_card := card_transP D
    calc (D.Δ ^ 2 + bCount D i₀ * bCount D i₁) * D.Δ ^ (r - 2)
        = D.Δ ^ r + bCount D i₀ * bCount D i₁ * D.Δ ^ (r - 2) := by
          rw [add_mul, hpow]
      _ = Fintype.card (TransP D) + (badTrans D hr).card := by
          rw [hT_card, hbad_card]
      _ = (Finset.univ.filter fun t : TransP D ↦ t ∉ badTrans D hr).card +
            2 * (badTrans D hr).card := by
          omega
      _ ≤ (∑ t ∈ Finset.univ.filter (fun t : TransP D ↦ t ∉ badTrans D hr), f t) +
            ∑ t ∈ badTrans D hr, f t := add_le_add hgood_ge hbad_ge
      _ = ∑ t : TransP D, f t := by
          rw [hsplit, hbad_set]
          omega
  have hΔ_pos : 0 < D.Δ := by
    have h1 := D.hk_pos
    have h2 := D.hΔ_ge
    omega
  have hpow_pos : 0 < D.Δ ^ (r - 2) := pow_pos hΔ_pos (r - 2)
  exact Nat.le_of_mul_le_mul_right (hLHS.trans hRHS) hpow_pos

/-- Every missing crossing edge induced by `Q` is a missing crossing edge of
`completeMultipartiteOn D.VPart` with both endpoints in `allQ D`. -/
theorem sdiff_partQ_subset_sdiff_VPart_bothQ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (D : PartiteMatchingPartition G r) :
    (SimpleGraph.completeMultipartiteOn (partQ D)).edgeFinset \ G.edgeFinset ⊆
      ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        (fun e ↦ ∀ v ∈ e, v ∈ allQ D) := by
  intro e he
  induction e using Sym2.ind with | _ x y =>
  rw [Finset.mem_sdiff, (SimpleGraph.completeMultipartiteOn (partQ D)).mem_edgeFinset,
    G.mem_edgeFinset] at he
  obtain ⟨hQadj, hnadj⟩ := he
  obtain ⟨i, j, hij, hxQ, hyQ⟩ :=
    (SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint (partQ_disjoint D)).mp hQadj
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · rw [(SimpleGraph.completeMultipartiteOn D.VPart).mem_edgeFinset]
    exact (SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint D.hV_disj).mpr
      ⟨i, j, hij, partQ_subset_VPart D i hxQ, partQ_subset_VPart D j hyQ⟩
  · rwa [G.mem_edgeFinset]
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_allQ_iff.mpr ⟨i, hxQ⟩
    · exact mem_allQ_iff.mpr ⟨j, hyQ⟩

end DoubleUp

end Papers.arxiv_2004_10685
