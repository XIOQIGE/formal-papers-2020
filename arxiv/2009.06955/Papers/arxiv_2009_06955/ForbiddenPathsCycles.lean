module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "The achromatic number of
   $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd", arXiv:2009.06955,
   https://arxiv.org/abs/2009.06955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_06955.GraphComponents
public import Papers.arxiv_2009_06955.MatrixProperties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Forbidden Paths and Cycles in the Auxiliary Graph (Section 5, Claims 10–13)

This module formalizes the `2P_3`, single-path `P_p`, and `C_4 ⊔ 2K_1` cases of Claims 10–11
together with Claims 12–13 of Section 5 (`Main theorem`) of Mirko Horňák, *"The achromatic
number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"* (`arXiv:2009.06955`); full
component exclusions `not_hasPathGeThreeComponent_auxGraph` and `not_hasC4Component_auxGraph`
are completed in `Papers.arxiv_2009_06955.MainTheorem`. All results are proved under standard
Lean axioms.

## Main declarations

- **Claim 10 cases**: `not_isTwoP3_auxGraph`, `not_isSinglePath_auxGraph`.
- **Claim 11 case**: `not_isC4PlusTwoK1_auxGraph`.
- **Claim 12**: `not_isC5PlusK1_auxGraph`.
- **Claim 13**: `not_isC6_auxGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`), Section 5 (lines 409–558):
- Claim 10 (lines 409–470): `not_isTwoP3_auxGraph`, `not_isSinglePath_auxGraph`
  (extended to arbitrary components in `not_hasPathGeThreeComponent_auxGraph`).
- Claim 11 (lines 474–524): `not_isC4PlusTwoK1_auxGraph`
  (extended to arbitrary components in `not_hasC4Component_auxGraph`).
- Claim 12 (lines 525–543): `not_isC5PlusK1_auxGraph`.
- Claim 13 (lines 544–558): `not_isC6_auxGraph`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

section Helpers

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma pairRowCard_eq_zero_of_not_adj {i k : Fin 6} (hik : i ≠ k)
    (hnadj : ¬ (auxGraph M).Adj i k) :
    pairRowCard M i k = 0 := by
  rw [auxGraph_adj] at hnadj
  push Not at hnadj
  have h := hnadj hik
  omega

private lemma pairRowCard_le_four (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) {i k : Fin 6} (hik : i ≠ k) :
    pairRowCard M i k ≤ 4 := by
  have h := pairRowCard_le_eight_sub (s := 4) (by omega) (by omega) hcard hM hik
  omega

private lemma commonRowGeThreeCard_le_four_sub (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) {i k : Fin 6} (hik : i ≠ k)
    (hpos : 1 ≤ pairRowCard M i k) :
    pairRowCard M i k + commonRowGeThreeCard M i k ≤ 4 := by
  have h := pairRowCard_add_commonRowGeThreeCard_le (s := 4) (by omega) (by omega) hcard hM hik hpos
  omega

private lemma twelve_le_cardColorSetOfFrq_two (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    12 ≤ cardColorSetOfFrq M 2 := by
  have h := three_mul_le_cardColorSetOfFrq_two (s := 4) (by omega) (by omega) hcard hM
  omega

private lemma cardColorSetGeFrq_three_le_two_q_sub (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    cardColorSetGeFrq M 3 ≤ 2 * q - 8 := by
  have h := cardColorSetGeFrq_three_le (s := 4) (by omega) (by omega) hcard hM
  omega

private lemma cardColorSetOfFrq_three_add_two_geFour_le (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    cardColorSetOfFrq M 3 + 2 * cardColorSetGeFrq M 4 ≤ 2 * q - 8 := by
  have hsum := cardColorSetOfFrq_two_add_three_add_geFour (s := 4) (by omega) (by omega) hcard hM
  have hc4 := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
  have hc2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  omega

private lemma rowCardOfFrq_two_add_geThree_eq_q (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) (i : Fin 6) :
    rowCardOfFrq M 2 i + rowCardGeFrq M 3 i = q :=
  rowCardOfFrq_two_add_geThree_eq hM
    (cardColorSetOfFrq_one_eq_zero (s := 4) (by omega) (by omega) hcard hM) i

private lemma rowCardOfFrq_three_le_rowCardGeFrq (M : Matrix (Fin 6) (Fin q) C) (i : Fin 6) :
    rowCardOfFrq M 3 i ≤ rowCardGeFrq M 3 i := by
  rw [rowCardOfFrq_def, rowCardGeFrq_def]
  refine card_le_card fun γ hγ ↦ ?_
  rw [mem_rowColorsOfFrq_iff] at hγ
  rw [mem_rowColorsGeFrq_iff]
  exact ⟨by omega, hγ.2⟩

private lemma sum_list_commonRowCard_le_cardColorSetOfFrq (M : Matrix (Fin 6) (Fin q) C)
    (l : ℕ) (L : List (Finset (Fin 6))) (hnd : L.Nodup) (hlen : ∀ A ∈ L, A.card = l) :
    (L.map (commonRowCard M)).sum ≤ cardColorSetOfFrq M l := by
  rw [← List.sum_toFinset _ hnd, cardColorSetOfFrq_eq_sum_powersetCard]
  refine Finset.sum_le_sum_of_subset fun A hA ↦ ?_
  rw [List.mem_toFinset] at hA
  exact mem_powersetCard.mpr ⟨subset_univ A, hlen A hA⟩

private lemma sum_list_commonRowCard_le_rowCardOfFrq (M : Matrix (Fin 6) (Fin q) C)
    (l : ℕ) (i : Fin 6) (L : List (Finset (Fin 6))) (hnd : L.Nodup)
    (hlen : ∀ A ∈ L, A.card = l ∧ i ∈ A) :
    (L.map (commonRowCard M)).sum ≤ rowCardOfFrq M l i := by
  rw [← List.sum_toFinset _ hnd, rowCardOfFrq_eq_sum_powersetCard]
  refine Finset.sum_le_sum_of_subset fun A hA ↦ ?_
  rw [List.mem_toFinset] at hA
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A, (hlen A hA).1⟩, (hlen A hA).2⟩

private lemma cardColorSetOfFrq_two_eq_sum_list (M : Matrix (Fin 6) (Fin q) C)
    (L : List (Finset (Fin 6))) (hnd : L.Nodup) (hlen : ∀ A ∈ L, A.card = 2)
    (hzero : ∀ i k : Fin 6, i ≠ k → ({i, k} : Finset (Fin 6)) ∉ L → pairRowCard M i k = 0) :
    cardColorSetOfFrq M 2 = (L.map (commonRowCard M)).sum := by
  rw [← List.sum_toFinset _ hnd, cardColorSetOfFrq_eq_sum_powersetCard]
  refine (Finset.sum_subset (fun A hA ↦ ?_) (fun A hA hnot ↦ ?_)).symm
  · rw [List.mem_toFinset] at hA
    exact mem_powersetCard.mpr ⟨subset_univ A, hlen A hA⟩
  · obtain ⟨i, k, hik, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hA).2
    rw [List.mem_toFinset] at hnot
    rw [← pairRowCard_def]
    exact hzero i k hik hnot

private lemma rowCardOfFrq_two_eq_sum_list (M : Matrix (Fin 6) (Fin q) C) (i : Fin 6)
    (K : List (Fin 6)) (hnd : K.Nodup) (hne : ∀ k ∈ K, k ≠ i)
    (hzero : ∀ k : Fin 6, k ≠ i → k ∉ K → pairRowCard M i k = 0) :
    rowCardOfFrq M 2 i = (K.map (pairRowCard M i)).sum := by
  rw [← List.sum_toFinset _ hnd, rowCardOfFrq_two_eq_sum]
  refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
  · rw [List.mem_toFinset] at hk
    exact mem_erase.mpr ⟨hne k hk, mem_univ k⟩
  · rw [List.mem_toFinset] at hnot
    exact hzero k (mem_erase.mp hk).1 hnot

end Helpers

section HelpersNoFintype

variable {q : ℕ} {C : Type*} [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma coveredCols_inter_nonempty_of_disjoint_rowSet (hq : 1 ≤ q)
    (hM : IsProperCompleteMatrix M) {γ δ : C} {R₁ R₂ : Finset (Fin 6)}
    (hR₁ : rowSet M γ ⊆ R₁) (hR₂ : rowSet M δ ⊆ R₂) (hdisj : Disjoint R₁ R₂) :
    (coveredCols M {γ} ∩ coveredCols M {δ}).Nonempty := by
  have hne : γ ≠ δ := by
    intro heq
    subst heq
    have hfrq : 1 ≤ frq M γ := one_le_frq (by omega : 1 ≤ 6) hq hM γ
    rw [frq_def] at hfrq
    obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (rowSet M γ).card)
    exact Finset.disjoint_left.mp hdisj (hR₁ hr) (hR₂ hr)
  rcases hM.good_pair hne with ⟨r, c₁, c₂, h₁, h₂⟩ | ⟨c, r₁, r₂, h₁, h₂⟩
  · have hr₁ : r ∈ R₁ := hR₁ (mem_rowSet_iff.mpr ⟨c₁, h₁⟩)
    have hr₂ : r ∈ R₂ := hR₂ (mem_rowSet_iff.mpr ⟨c₂, h₂⟩)
    exact absurd hr₂ (Finset.disjoint_left.mp hdisj hr₁)
  · refine ⟨c, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_coveredCols_iff.mpr ⟨r₁, by simp [h₁]⟩
    · exact mem_coveredCols_iff.mpr ⟨r₂, by simp [h₂]⟩

private lemma subset_image_block_of_disjoint_rowSet (hq : 1 ≤ q)
    (hM : IsProperCompleteMatrix M) {γ : C} {R₁ R₂ : Finset (Fin 6)}
    (hR₁ : rowSet M γ ⊆ R₁) (hdisj : Disjoint R₁ R₂) (S : Finset C)
    (hS : ∀ δ ∈ S, rowSet M δ ⊆ R₂) :
    S ⊆ (R₂ ×ˢ coveredCols M {γ}).image (fun x ↦ M x.1 x.2) := by
  intro δ hδ
  obtain ⟨c, hc⟩ := coveredCols_inter_nonempty_of_disjoint_rowSet hq hM hR₁ (hS δ hδ) hdisj
  rw [mem_inter] at hc
  obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hc.2
  rw [mem_singleton] at hr
  have hr₂ : r ∈ R₂ := hS δ hδ (mem_rowSet_iff.mpr ⟨c, hr⟩)
  exact mem_image.mpr ⟨(r, c), mem_product.mpr ⟨hr₂, hc.1⟩, hr⟩

private lemma image_block_eq_of_card (hq : 1 ≤ q) (hM : IsProperCompleteMatrix M)
    {γ : C} {R₁ R₂ : Finset (Fin 6)} (hR₁ : rowSet M γ ⊆ R₁) (hdisj : Disjoint R₁ R₂)
    (S : Finset C) (hS : ∀ δ ∈ S, rowSet M δ ⊆ R₂)
    (hcard : (R₂ ×ˢ coveredCols M {γ}).card ≤ S.card) :
    ∀ r ∈ R₂, ∀ c ∈ coveredCols M {γ}, M r c ∈ S := by
  have hsub := subset_image_block_of_disjoint_rowSet hq hM hR₁ hdisj S hS
  have himg_eq : (R₂ ×ˢ coveredCols M {γ}).image (fun x ↦ M x.1 x.2) = S := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    exact card_image_le.trans hcard
  intro r hr c hc
  rw [← himg_eq]
  exact mem_image.mpr ⟨(r, c), mem_product.mpr ⟨hr, hc⟩, rfl⟩

private lemma two_le_inter_K_of_block (hq : 1 ≤ q) (hM : IsProperCompleteMatrix M)
    {γ : C} {R R_opp : Finset (Fin 6)} (hrow : rowSet M γ = R) (hR_opp : R_opp.card = 2)
    (hdisj : Disjoint R R_opp) {C_opp : Finset C} (hC_card : C_opp.card = 4)
    {K : Finset (Fin q)}
    (hC_prop : ∀ δ ∈ C_opp, rowSet M δ ⊆ R_opp ∧ coveredCols M {δ} ⊆ K) :
    2 ≤ (K ∩ coveredCols M {γ}).card := by
  have hsub : C_opp ⊆ (R_opp ×ˢ (K ∩ coveredCols M {γ})).image (fun x ↦ M x.1 x.2) := by
    intro δ hδ
    have hR₁ : rowSet M γ ⊆ R := hrow.subset
    obtain ⟨c, hc⟩ :=
      coveredCols_inter_nonempty_of_disjoint_rowSet hq hM hR₁ (hC_prop δ hδ).1 hdisj
    rw [mem_inter] at hc
    obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hc.2
    rw [mem_singleton] at hr
    have hr_opp : r ∈ R_opp := (hC_prop δ hδ).1 (mem_rowSet_iff.mpr ⟨c, hr⟩)
    have hc_K : c ∈ K := (hC_prop δ hδ).2 hc.2
    exact mem_image.mpr ⟨(r, c), mem_product.mpr ⟨hr_opp, mem_inter.mpr ⟨hc_K, hc.1⟩⟩, hr⟩
  have hcard_le : C_opp.card ≤ (R_opp ×ˢ (K ∩ coveredCols M {γ})).card :=
    (card_le_card hsub).trans card_image_le
  rw [card_product, hR_opp, hC_card] at hcard_le
  omega

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

end HelpersNoFintype

section SharedLemmas

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma triple_union_pair_le_six (hM : IsProperCompleteMatrix M)
    {a b c d e : Fin 6} (hac : a ≠ c) (hde : d ≠ e)
    (hd : d ∉ ({a, b, c} : Finset (Fin 6))) (he : e ∉ ({a, b, c} : Finset (Fin 6)))
    (hcard3 : ({a, b, c} : Finset (Fin 6)).card = 3) (hpos : 1 ≤ pairRowCard M d e) :
    (commonRowColors M {a, b} ∪ commonRowColors M {b, c}).card =
      pairRowCard M a b + pairRowCard M b c ∧
    pairRowCard M a b + pairRowCard M b c ≤ 6 := by
  have hdisj : Disjoint (commonRowColors M {a, b}) (commonRowColors M {b, c}) := by
    rw [Finset.disjoint_left]
    intro γ h₁ h₂
    rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
    have ha : a ∈ ({b, c} : Finset (Fin 6)) := h₂ ▸ h₁.symm ▸ by simp
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · have : ({a, a, c} : Finset (Fin 6)).card ≤ 2 := by
        have heq : ({a, a, c} : Finset (Fin 6)) = {a, c} := by ext x; simp
        rw [heq]; exact (card_insert_le _ _).trans (by simp)
      omega
    · exact hac rfl
  have hcard_eq : (commonRowColors M {a, b} ∪ commonRowColors M {b, c}).card =
      pairRowCard M a b + pairRowCard M b c := by
    rw [card_union_of_disjoint hdisj, ← commonRowCard_def, ← commonRowCard_def,
      ← pairRowCard_def, ← pairRowCard_def]
  have hsub : commonRowColors M {a, b} ∪ commonRowColors M {b, c} ⊆ starRowColors M {a, b, c} := by
    intro γ hγ
    rw [mem_starRowColors_iff]
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hγ
    rcases hγ with h | h
    · refine ⟨?_, ?_⟩
      · have hne : a ≠ b := by
          intro hab; subst hab
          have : ({a, a, c} : Finset (Fin 6)).card ≤ 2 := by
            have heq : ({a, a, c} : Finset (Fin 6)) = {a, c} := by ext x; simp
            rw [heq]; exact (card_insert_le _ _).trans (by simp)
          omega
        rw [frq_def, h, card_pair hne]
      · rw [h]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    · refine ⟨?_, ?_⟩
      · have hne : b ≠ c := by
          intro hbc; subst hbc
          have : ({a, b, b} : Finset (Fin 6)).card ≤ 2 := by
            have heq : ({a, b, b} : Finset (Fin 6)) = {a, b} := by ext x; simp
            rw [heq]; exact (card_insert_le _ _).trans (by simp)
          omega
        rw [frq_def, h, card_pair hne]
      · rw [h]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
  have hstar : starRowCard M {a, b, c} ≤ 2 * ({a, b, c} : Finset (Fin 6)).card :=
    starRowCard_le_two_mul_card hM hde hpos (by omega) (by omega) hd he
  have hle : (commonRowColors M {a, b} ∪ commonRowColors M {b, c}).card ≤
      starRowCard M {a, b, c} := by
    rw [starRowCard_def]; exact card_le_card hsub
  exact ⟨hcard_eq, by omega⟩

private lemma commonRowCard_le_nine_of_univ (hM : IsProperCompleteMatrix M)
    (i j k l m n : Fin 6) (huniv : ({i, j, k, l, m, n} : Finset (Fin 6)) = univ)
    (hpos : 1 ≤ commonRowCard M {i, j, k}) :
    commonRowCard M {l, m, n} ≤ 9 := by
  rw [← tripleRowCard_def] at hpos ⊢
  exact tripleRowCard_le_nine hM huniv hpos

end SharedLemmas

/-! ### 1. Claim 10 (`\label{noPn}`), Part 1: `2P_3` -/

section ClaimTenTwoP3

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma not_isTwoP3_canonical (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      ((i.val = 0 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 0) ∨
        (i.val = 1 ∧ k.val = 2) ∨ (i.val = 2 ∧ k.val = 1) ∨
        (i.val = 3 ∧ k.val = 4) ∨ (i.val = 4 ∧ k.val = 3) ∨
        (i.val = 4 ∧ k.val = 5) ∨ (i.val = 5 ∧ k.val = 4))) :
    False := by
  have hc2_ge : 12 ≤ cardColorSetOfFrq M 2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  let L : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {3, 4}, {4, 5}]
  have hc2_eq : cardColorSetOfFrq M 2 =
      pairRowCard M 0 1 + pairRowCard M 1 2 + pairRowCard M 3 4 + pairRowCard M 4 5 := by
    have hL := cardColorSetOfFrq_two_eq_sum_list M L (by decide) (by decide) fun i k hik hnot ↦ by
      refine pairRowCard_eq_zero_of_not_adj hik fun hadj ↦ ?_
      rw [hG i k] at hadj
      have hmem : ∀ a b : Fin 6, a ≠ b →
          ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
            (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨
            (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨
            (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4)) →
          ({a, b} : Finset (Fin 6)) ∈ L := by decide
      exact hnot (hmem i k hik hadj)
    simpa [L, pairRowCard_def, add_assoc] using hL
  have hadj01 : 1 ≤ pairRowCard M 0 1 := ((hG 0 1).mpr (by simp)).2
  have hadj34 : 1 ≤ pairRowCard M 3 4 := ((hG 3 4).mpr (by simp)).2
  obtain ⟨hA_eq, hsum_012⟩ := triple_union_pair_le_six hM (a := 0) (b := 1) (c := 2)
    (d := 3) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) hadj34
  obtain ⟨hB_eq, hsum_345⟩ := triple_union_pair_le_six hM (a := 3) (b := 4) (c := 5)
    (d := 0) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide) hadj01
  let A : Finset C := commonRowColors M {0, 1} ∪ commonRowColors M {1, 2}
  let B : Finset C := commonRowColors M {3, 4} ∪ commonRowColors M {4, 5}
  have hA_card : A.card = 6 := by dsimp only [A]; omega
  have hB_card : B.card = 6 := by dsimp only [B]; omega
  have hA_row : ∀ α ∈ A, rowSet M α ⊆ {0, 1, 2} := fun α hα ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hα
    rcases hα with h | h <;> rw [h] <;> decide
  have hB_row : ∀ δ ∈ B, rowSet M δ ⊆ {3, 4, 5} := fun δ hδ ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hδ
    rcases hδ with h | h <;> rw [h] <;> decide
  have hA_frq : ∀ α ∈ A, frq M α = 2 := fun α hα ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hα
    rcases hα with h | h <;> rw [frq_def, h] <;> decide
  have hB_frq : ∀ δ ∈ B, frq M δ = 2 := fun δ hδ ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hδ
    rcases hδ with h | h <;> rw [frq_def, h] <;> decide
  have hex_disj : ∃ α ∈ A, ∃ β ∈ A, Disjoint (coveredCols M {α}) (coveredCols M {β}) := by
    obtain ⟨α₀, hα₀⟩ := card_pos.mp (by omega : 0 < A.card)
    have hc_α₀ : (coveredCols M {α₀}).card = 2 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM α₀, hA_frq α₀ hα₀]
    obtain ⟨c₁, c₂, hcne, hcov_eq⟩ := Finset.card_eq_two.mp hc_α₀
    let T₁ : Finset C := ({0, 1, 2} : Finset (Fin 6)).image (fun i ↦ M i c₁)
    let T₂ : Finset C := ({0, 1, 2} : Finset (Fin 6)).image (fun i ↦ M i c₂)
    have hα₀_T₁ : α₀ ∈ T₁ := by
      obtain ⟨i, hi⟩ := mem_coveredCols_iff.mp (hcov_eq ▸ by simp : c₁ ∈ coveredCols M {α₀})
      rw [mem_singleton] at hi
      exact mem_image.mpr ⟨i, hA_row α₀ hα₀ (mem_rowSet_iff.mpr ⟨c₁, hi⟩), hi⟩
    have hα₀_T₂ : α₀ ∈ T₂ := by
      obtain ⟨i, hi⟩ := mem_coveredCols_iff.mp (hcov_eq ▸ by simp : c₂ ∈ coveredCols M {α₀})
      rw [mem_singleton] at hi
      exact mem_image.mpr ⟨i, hA_row α₀ hα₀ (mem_rowSet_iff.mpr ⟨c₂, hi⟩), hi⟩
    have hT_card : (T₁ ∪ T₂).card ≤ 5 := by
      have h1 : T₁.card ≤ 3 := card_image_le.trans (by decide)
      have h2 : T₂.card ≤ 3 := card_image_le.trans (by decide)
      have hinter : 1 ≤ (T₁ ∩ T₂).card := card_pos.mpr ⟨α₀, mem_inter.mpr ⟨hα₀_T₁, hα₀_T₂⟩⟩
      have hun := card_union_add_card_inter T₁ T₂
      omega
    by_contra hno
    push Not at hno
    have hA_sub : A ⊆ T₁ ∪ T₂ := by
      intro β hβ
      obtain ⟨c, hc_α₀, hc_β⟩ := Finset.not_disjoint_iff.mp (hno α₀ hα₀ β hβ)
      obtain ⟨i, hi⟩ := mem_coveredCols_iff.mp hc_β
      rw [mem_singleton] at hi
      have hi_mem : i ∈ ({0, 1, 2} : Finset (Fin 6)) := hA_row β hβ (mem_rowSet_iff.mpr ⟨c, hi⟩)
      rw [hcov_eq, mem_insert, mem_singleton] at hc_α₀
      rcases hc_α₀ with rfl | rfl
      · exact mem_union_left _ (mem_image.mpr ⟨i, hi_mem, hi⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i, hi_mem, hi⟩)
    have hle := card_le_card hA_sub
    omega
  obtain ⟨α, hα, β, hβ, hdisj_cov⟩ := hex_disj
  have hdisj_rows : Disjoint ({0, 1, 2} : Finset (Fin 6)) {3, 4, 5} := by decide
  have hB_cov_sub : ∀ δ ∈ B, coveredCols M {δ} ⊆ coveredCols M {α} ∪ coveredCols M {β} := by
    intro δ hδ
    obtain ⟨j₁, hj₁⟩ := coveredCols_inter_nonempty_of_disjoint_rowSet (by omega) hM
      (hA_row α hα) (hB_row δ hδ) hdisj_rows
    obtain ⟨j₂, hj₂⟩ := coveredCols_inter_nonempty_of_disjoint_rowSet (by omega) hM
      (hA_row β hβ) (hB_row δ hδ) hdisj_rows
    rw [mem_inter] at hj₁ hj₂
    have hj_ne : j₁ ≠ j₂ := fun heq ↦ Finset.disjoint_left.mp hdisj_cov (heq ▸ hj₁.1) hj₂.1
    have hcov_δ : (coveredCols M {δ}).card = 2 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM δ, hB_frq δ hδ]
    have heq_cov : coveredCols M {δ} = {j₁, j₂} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_pair hj_ne, hcov_δ])).symm
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hj₁.2; exact hj₂.2]
    rw [heq_cov]
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact mem_union_left _ hj₁.1; exact mem_union_right _ hj₂.1]
  have hB_in_row4 : B ⊆ (coveredCols M {α} ∪ coveredCols M {β}).image (fun j ↦ M 4 j) := by
    intro δ hδ
    have h4 : (4 : Fin 6) ∈ rowSet M δ := by
      rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hδ
      rcases hδ with h | h <;> rw [h] <;> decide
    obtain ⟨j, hj⟩ := mem_rowSet_iff.mp h4
    exact mem_image.mpr ⟨j, hB_cov_sub δ hδ (mem_coveredCols_iff.mpr ⟨4, by simp [hj]⟩), hj⟩
  have hcov_α : (coveredCols M {α}).card = 2 := by
    rw [← coveredColsCard_def, coveredColsCard_singleton hM α, hA_frq α hα]
  have hcov_β : (coveredCols M {β}).card = 2 := by
    rw [← coveredColsCard_def, coveredColsCard_singleton hM β, hA_frq β hβ]
  have hle : B.card ≤ (coveredCols M {α} ∪ coveredCols M {β}).card :=
    (card_le_card hB_in_row4).trans card_image_le
  have hun := card_union_le (coveredCols M {α}) (coveredCols M {β})
  omega

/-- Claim 10 (`\label{noPn}`), part 1: when `q ≥ 41` and `|C| = 2q + 4`, `auxGraph M` cannot be
isomorphic to `2P_3`. -/
theorem not_isTwoP3_auxGraph (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    ¬ IsTwoP3 (auxGraph M) := by
  rintro ⟨ρ, hρ⟩
  refine not_isTwoP3_canonical hq hcard (hM.reindex ρ 1) fun i k ↦ ?_
  rw [auxGraph_reindexMatrix, comap_adj]
  exact hρ i k

end ClaimTenTwoP3

/-! ### 2. Claim 10 (`\label{noPn}`), Part 2: Single Path `P_p` (`3 ≤ p ≤ 6`) -/

section ClaimTenSinglePath

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma commonRowCard_eq_zero_of_pair_subset {i k : Fin 6}
    (hzero : commonRowGeThreeCard M i k = 0) {A : Finset (Fin 6)}
    (hA3 : A.card = 3) (hi : i ∈ A) (hk : k ∈ A) :
    commonRowCard M A = 0 := by
  rw [commonRowCard_def, card_eq_zero]
  ext γ
  simp only [notMem_empty, iff_false]
  intro hγ
  rw [mem_commonRowColors_iff_rowSet_eq] at hγ
  have hmem : γ ∈ commonRowGeThree M i k := by
    rw [mem_commonRowGeThree_iff]
    refine ⟨by rw [frq_def, hγ, hA3], ?_, ?_⟩
    · exact mem_rowColors_iff.mpr (mem_rowSet_iff.mp (hγ ▸ hi))
    · exact mem_rowColors_iff.mpr (mem_rowSet_iff.mp (hγ ▸ hk))
  rw [commonRowGeThreeCard_def, card_eq_zero] at hzero
  rw [hzero] at hmem
  exact notMem_empty γ hmem

private lemma not_isSinglePath_p3 (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val < 3 ∧ k.val < 3 ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val))) :
    False := by
  have hc2_ge : 12 ≤ cardColorSetOfFrq M 2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  let L : List (Finset (Fin 6)) := [{0, 1}, {1, 2}]
  have hc2_eq : cardColorSetOfFrq M 2 = pairRowCard M 0 1 + pairRowCard M 1 2 := by
    have hL := cardColorSetOfFrq_two_eq_sum_list M L (by decide) (by decide) fun i k hik hnot ↦ by
      refine pairRowCard_eq_zero_of_not_adj hik fun hadj ↦ ?_
      rw [hG i k] at hadj
      have hmem : ∀ a b : Fin 6, a ≠ b →
          (a.val < 3 ∧ b.val < 3 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) →
          ({a, b} : Finset (Fin 6)) ∈ L := by decide
      exact hnot (hmem i k hik hadj)
    simpa [L, pairRowCard_def] using hL
  have h01 : pairRowCard M 0 1 ≤ 4 := pairRowCard_le_four hcard hM (by decide)
  have h12 : pairRowCard M 1 2 ≤ 4 := pairRowCard_le_four hcard hM (by decide)
  omega

private lemma not_isSinglePath_p4 (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val < 4 ∧ k.val < 4 ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val))) :
    False := by
  have hc2_ge : 12 ≤ cardColorSetOfFrq M 2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  let L2 : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {2, 3}]
  have hc2_eq : cardColorSetOfFrq M 2 =
      pairRowCard M 0 1 + pairRowCard M 1 2 + pairRowCard M 2 3 := by
    have hL := cardColorSetOfFrq_two_eq_sum_list M L2 (by decide) (by decide) fun i k hik hnot ↦ by
      refine pairRowCard_eq_zero_of_not_adj hik fun hadj ↦ ?_
      rw [hG i k] at hadj
      have hmem : ∀ a b : Fin 6, a ≠ b →
          (a.val < 4 ∧ b.val < 4 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) →
          ({a, b} : Finset (Fin 6)) ∈ L2 := by decide
      exact hnot (hmem i k hik hadj)
    simpa [L2, pairRowCard_def, add_assoc] using hL
  have h01_le : pairRowCard M 0 1 ≤ 4 := pairRowCard_le_four hcard hM (by decide)
  have h12_le : pairRowCard M 1 2 ≤ 4 := pairRowCard_le_four hcard hM (by decide)
  have h23_le : pairRowCard M 2 3 ≤ 4 := pairRowCard_le_four hcard hM (by decide)
  have h01_eq : pairRowCard M 0 1 = 4 := by omega
  have h12_eq : pairRowCard M 1 2 = 4 := by omega
  have h23_eq : pairRowCard M 2 3 = 4 := by omega
  have hc2_eq12 : cardColorSetOfFrq M 2 = 12 := by omega
  have hc4_zero : cardColorSetGeFrq M 4 = 0 := by
    have hc4 := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
    omega
  have hfrq_le3 : ∀ γ : C, frq M γ ≤ 3 := by
    intro γ
    by_contra hlt
    have hmem : γ ∈ colorSetGeFrq M 4 := mem_colorSetGeFrq_iff.mpr (by omega)
    rw [cardColorSetGeFrq_def, card_eq_zero] at hc4_zero
    rw [hc4_zero] at hmem
    exact notMem_empty γ hmem
  have hr3_ge33 : ∀ i : Fin 6, 33 ≤ rowCardOfFrq M 3 i := by
    intro i
    have hr2_le : rowCardOfFrq M 2 i ≤ 8 := by
      rw [rowCardOfFrq_two_eq_sum]
      let F : Finset (Fin 6) := (univ.erase i).filter
        (fun k ↦ i.val < 4 ∧ k.val < 4 ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val))
      have hsub : F ⊆ univ.erase i := filter_subset _ _
      have hsum : ∑ k ∈ univ.erase i, pairRowCard M i k = ∑ k ∈ F, pairRowCard M i k := by
        refine (sum_subset hsub fun k hk hnot ↦ ?_).symm
        have hnadj : ¬ (auxGraph M).Adj i k := by
          rw [hG i k]
          intro hadj
          exact hnot (mem_filter.mpr ⟨hk, hadj⟩)
        exact pairRowCard_eq_zero_of_not_adj (mem_erase.mp hk).1.symm hnadj
      have hcard_f : F.card ≤ 2 := by
        have hb : ∀ a : Fin 6, ((univ.erase a).filter
            (fun k ↦ a.val < 4 ∧ k.val < 4 ∧ (a.val + 1 = k.val ∨ k.val + 1 = a.val))).card ≤
            2 := by decide
        exact hb i
      rw [hsum]
      calc ∑ k ∈ F, pairRowCard M i k
          ≤ ∑ _k ∈ F, 4 := by
            refine sum_le_sum fun k hk ↦ ?_
            exact pairRowCard_le_four hcard hM (mem_erase.mp (mem_filter.mp hk).1).1.symm
        _ = F.card * 4 := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 * 4 := Nat.mul_le_mul_right 4 hcard_f
        _ = 8 := rfl
    have hq_eq := rowCardOfFrq_two_add_geThree_eq_q hq hcard hM i
    have hr3_eq : rowCardOfFrq M 3 i = rowCardGeFrq M 3 i := by
      have heq : rowColorsOfFrq M 3 i = rowColorsGeFrq M 3 i := by
        ext γ
        simp only [mem_rowColorsOfFrq_iff, mem_rowColorsGeFrq_iff]
        exact and_congr_left fun _ ↦ by have := hfrq_le3 γ; omega
      rw [rowCardOfFrq_def, rowCardGeFrq_def, heq]
    rw [hr3_eq]
    omega
  have hg3_01 : commonRowGeThreeCard M 0 1 = 0 := by
    have h := commonRowGeThreeCard_le_four_sub hcard hM (by decide : (0 : Fin 6) ≠ 1) (by omega)
    omega
  have hg3_12 : commonRowGeThreeCard M 1 2 = 0 := by
    have h := commonRowGeThreeCard_le_four_sub hcard hM (by decide : (1 : Fin 6) ≠ 2) (by omega)
    omega
  have hg3_23 : commonRowGeThreeCard M 2 3 = 0 := by
    have h := commonRowGeThreeCard_le_four_sub hcard hM (by decide : (2 : Fin 6) ≠ 3) (by omega)
    omega
  let C01 : Finset C := commonRowColors M {0, 1}
  let C12 : Finset C := commonRowColors M {1, 2}
  let C23 : Finset C := commonRowColors M {2, 3}
  have hC01_card : C01.card = 4 := by
    rw [← commonRowCard_def, ← pairRowCard_def]; exact h01_eq
  have hC12_card : C12.card = 4 := by
    rw [← commonRowCard_def, ← pairRowCard_def]; exact h12_eq
  have hC23_card : C23.card = 4 := by
    rw [← commonRowCard_def, ← pairRowCard_def]; exact h23_eq
  have hC01_row : ∀ α ∈ C01, rowSet M α ⊆ {0, 1} := fun α hα ↦ by
    rw [mem_commonRowColors_iff_rowSet_eq.mp hα]
  have hC12_row : ∀ ε ∈ C12, rowSet M ε ⊆ {1, 2} := fun ε hε ↦ by
    rw [mem_commonRowColors_iff_rowSet_eq.mp hε]
  have hC23_row : ∀ β ∈ C23, rowSet M β ⊆ {2, 3} := fun β hβ ↦ by
    rw [mem_commonRowColors_iff_rowSet_eq.mp hβ]
  have h01_block : ∀ α ∈ C01, ∀ r ∈ ({2, 3} : Finset (Fin 6)),
      ∀ c ∈ coveredCols M {α}, M r c ∈ C23 := by
    intro α hα
    have hcov : (coveredCols M {α}).card = 2 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM α, frq_def,
        mem_commonRowColors_iff_rowSet_eq.mp hα]
      decide
    refine image_block_eq_of_card (by omega) hM (hC01_row α hα) (by decide) C23 hC23_row ?_
    rw [card_product, hcov, hC23_card]
    decide
  have h23_block : ∀ β ∈ C23, ∀ r ∈ ({0, 1} : Finset (Fin 6)),
      ∀ c ∈ coveredCols M {β}, M r c ∈ C01 := by
    intro β hβ
    have hcov : (coveredCols M {β}).card = 2 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM β, frq_def,
        mem_commonRowColors_iff_rowSet_eq.mp hβ]
      decide
    refine image_block_eq_of_card (by omega) hM (hC23_row β hβ) (by decide) C01 hC01_row ?_
    rw [card_product, hcov, hC01_card]
    decide
  let K1 : Finset (Fin q) := coveredCols M C01
  have hK1_props : ∀ c ∈ K1, M 0 c ∈ C01 ∧ M 1 c ∈ C01 ∧ M 2 c ∈ C23 ∧ M 3 c ∈ C23 := by
    intro c hc
    obtain ⟨i, hi⟩ := mem_coveredCols_iff.mp hc
    have hc_α : c ∈ coveredCols M {M i c} := mem_coveredCols_iff.mpr ⟨i, by simp⟩
    have h2 : M 2 c ∈ C23 := h01_block (M i c) hi 2 (by simp) c hc_α
    have hc_β : c ∈ coveredCols M {M 2 c} := mem_coveredCols_iff.mpr ⟨2, by simp⟩
    have h0 : M 0 c ∈ C01 := h23_block (M 2 c) h2 0 (by simp) c hc_β
    have h1 : M 1 c ∈ C01 := h23_block (M 2 c) h2 1 (by simp) c hc_β
    have h3 : M 3 c ∈ C23 := h01_block (M i c) hi 3 (by simp) c hc_α
    exact ⟨h0, h1, h2, h3⟩
  have hC23_cov_K1 : ∀ β ∈ C23, coveredCols M {β} ⊆ K1 := by
    intro β hβ c hc
    exact mem_coveredCols_iff.mpr ⟨0, h23_block β hβ 0 (by simp) c hc⟩
  have hC01_cov_K1 : ∀ α ∈ C01, coveredCols M {α} ⊆ K1 := by
    intro α hα c hc
    obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hc
    rw [mem_singleton] at hr
    exact mem_coveredCols_iff.mpr ⟨r, hr ▸ hα⟩
  have hK1_card : K1.card = 4 := by
    have himg : K1.image (fun c ↦ M 0 c) = C01 := by
      ext α
      simp only [mem_image]
      refine ⟨fun ⟨c, hc, h⟩ ↦ h ▸ (hK1_props c hc).1, fun hα ↦ ?_⟩
      have h0_mem : (0 : Fin 6) ∈ rowSet M α := by
        rw [mem_commonRowColors_iff_rowSet_eq.mp hα]; decide
      obtain ⟨c, hc⟩ := mem_rowSet_iff.mp h0_mem
      exact ⟨c, mem_coveredCols_iff.mpr ⟨0, hc ▸ hα⟩, hc⟩
    rw [← hC01_card, ← himg, card_image_of_injective _ (hM.row_injective 0)]
  have hC12_disj_K1 : ∀ ε ∈ C12, Disjoint K1 (coveredCols M {ε}) := by
    intro ε hε
    rw [Finset.disjoint_left]
    intro c hcK hcε
    obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hcε
    rw [mem_singleton] at hr
    have hr12 : r ∈ ({1, 2} : Finset (Fin 6)) := hC12_row ε hε (mem_rowSet_iff.mpr ⟨c, hr⟩)
    rw [mem_insert, mem_singleton] at hr12
    rcases hr12 with rfl | rfl
    · have hrow_ε := mem_commonRowColors_iff_rowSet_eq.mp hε
      have hrow_M := mem_commonRowColors_iff_rowSet_eq.mp (hK1_props c hcK).2.1
      rw [hr] at hrow_M
      have h0 : (0 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) := hrow_ε ▸ hrow_M ▸ by decide
      revert h0; decide
    · have hrow_ε := mem_commonRowColors_iff_rowSet_eq.mp hε
      have hrow_M := mem_commonRowColors_iff_rowSet_eq.mp (hK1_props c hcK).2.2.1
      rw [hr] at hrow_M
      have h3 : (3 : Fin 6) ∈ ({1, 2} : Finset (Fin 6)) := hrow_ε ▸ hrow_M ▸ by decide
      revert h3; decide
  have hzero_triple_helper : ∀ {R R_opp : Finset (Fin 6)} (C_opp : Finset C),
      R.card = 3 → R_opp.card = 2 → C_opp.card = 4 →
      Disjoint R ({1, 2} : Finset (Fin 6)) → Disjoint R R_opp →
      (∀ δ ∈ C_opp, rowSet M δ ⊆ R_opp ∧ coveredCols M {δ} ⊆ K1) →
      commonRowCard M R = 0 := by
    intro R R_opp C_opp hR3 hR_opp hC_opp hdisj12 hdisj_opp hC_prop
    rw [commonRowCard_def, card_eq_zero]
    ext γ
    simp only [notMem_empty, iff_false]
    intro hγ
    have hrow_γ : rowSet M γ = R := mem_commonRowColors_iff_rowSet_eq.mp hγ
    have hcov_γ : (coveredCols M {γ}).card = 3 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM γ, frq_def, hrow_γ, hR3]
    have hK_ge2 : 2 ≤ (K1 ∩ coveredCols M {γ}).card :=
      two_le_inter_K_of_block (by omega) hM hrow_γ hR_opp hdisj_opp hC_opp hC_prop
    have hsdiff_le1 : (coveredCols M {γ} \ K1).card ≤ 1 := by
      have h := card_sdiff_add_card_inter (coveredCols M {γ}) K1
      rw [inter_comm] at h
      omega
    have hC12_sub : C12 ⊆
        (({1, 2} : Finset (Fin 6)) ×ˢ (coveredCols M {γ} \ K1)).image (fun x ↦ M x.1 x.2) := by
      intro ε hε
      obtain ⟨c, hc⟩ :=
        coveredCols_inter_nonempty_of_disjoint_rowSet (by omega) hM hrow_γ.subset (hC12_row ε hε)
          hdisj12
      rw [mem_inter] at hc
      have hc_not_K1 : c ∉ K1 := Finset.disjoint_right.mp (hC12_disj_K1 ε hε) hc.2
      obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hc.2
      rw [mem_singleton] at hr
      have hr12 : r ∈ ({1, 2} : Finset (Fin 6)) := hC12_row ε hε (mem_rowSet_iff.mpr ⟨c, hr⟩)
      exact mem_image.mpr ⟨(r, c), mem_product.mpr ⟨hr12, mem_sdiff.mpr ⟨hc.1, hc_not_K1⟩⟩, hr⟩
    have hle : C12.card ≤ (({1, 2} : Finset (Fin 6)) ×ˢ (coveredCols M {γ} \ K1)).card :=
      (card_le_card hC12_sub).trans card_image_le
    rw [card_product, (by decide : ({1, 2} : Finset (Fin 6)).card = 2), hC12_card] at hle
    omega
  have hz_045 : commonRowCard M {0, 4, 5} = 0 :=
    hzero_triple_helper C23 (by decide) (by decide) hC23_card (by decide) (by decide)
      fun δ hδ ↦ ⟨hC23_row δ hδ, hC23_cov_K1 δ hδ⟩
  have hz_345 : commonRowCard M {3, 4, 5} = 0 :=
    hzero_triple_helper C01 (by decide) (by decide) hC01_card (by decide) (by decide)
      fun δ hδ ↦ ⟨hC01_row δ hδ, hC01_cov_K1 δ hδ⟩
  have hsum_03 : commonRowCard M {0, 3, 4} + commonRowCard M {0, 3, 5} ≤ 8 := by
    have hadj12 : 1 ≤ pairRowCard M 1 2 := by omega
    have hstar := starRowCard_le_two_mul_card hM (by decide : (1 : Fin 6) ≠ 2) hadj12
      (by decide : 3 ≤ ({0, 3, 4, 5} : Finset (Fin 6)).card)
      (by decide : ({0, 3, 4, 5} : Finset (Fin 6)).card ≤ 4) (by decide) (by decide)
    have hdisj : Disjoint (commonRowColors M {0, 3, 4}) (commonRowColors M {0, 3, 5}) := by
      rw [Finset.disjoint_left]
      intro γ h₁ h₂
      rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
      have h4 : (4 : Fin 6) ∈ ({0, 3, 5} : Finset (Fin 6)) := h₂ ▸ h₁.symm ▸ by decide
      revert h4; decide
    have hsub : commonRowColors M {0, 3, 4} ∪ commonRowColors M {0, 3, 5} ⊆
        starRowColors M {0, 3, 4, 5} := by
      intro γ hγ
      rw [mem_starRowColors_iff]
      rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hγ
      rcases hγ with h | h
      · exact ⟨by rw [frq_def, h]; decide, by rw [h]; decide⟩
      · exact ⟨by rw [frq_def, h]; decide, by rw [h]; decide⟩
    have hle : (commonRowColors M {0, 3, 4} ∪ commonRowColors M {0, 3, 5}).card ≤
        starRowCard M {0, 3, 4, 5} := by
      rw [starRowCard_def]; exact card_le_card hsub
    rw [card_union_of_disjoint hdisj, ← commonRowCard_def, ← commonRowCard_def] at hle
    have hc4 : ({0, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
    omega
  have hsum_12_45 : commonRowCard M {1, 4, 5} + commonRowCard M {2, 4, 5} ≤ 4 := by
    let S : Finset C := commonRowColors M {1, 4, 5} ∪ commonRowColors M {2, 4, 5}
    have hS_disj : Disjoint (commonRowColors M {1, 4, 5}) (commonRowColors M {2, 4, 5}) := by
      rw [Finset.disjoint_left]
      intro γ h₁ h₂
      rw [mem_commonRowColors_iff_rowSet_eq] at h₁ h₂
      have h1 : (1 : Fin 6) ∈ ({2, 4, 5} : Finset (Fin 6)) := h₂ ▸ h₁.symm ▸ by decide
      revert h1; decide
    have hS_card : S.card = commonRowCard M {1, 4, 5} + commonRowCard M {2, 4, 5} := by
      rw [card_union_of_disjoint hS_disj, commonRowCard_def, commonRowCard_def]
    let B : Finset (Fin 6 × Fin q) := ({4, 5} : Finset (Fin 6)) ×ˢ K1
    have hB_card : B.card = 8 := by
      rw [card_product, (by decide : ({4, 5} : Finset (Fin 6)).card = 2), hK1_card]
    have hS_hit : ∀ γ ∈ S, 2 ≤ (B.filter (fun x ↦ M x.1 x.2 = γ)).card := by
      intro γ hγ
      rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hγ
      have hK_ge2 : 2 ≤ (K1 ∩ coveredCols M {γ}).card := by
        rcases hγ with h | h
        · exact two_le_inter_K_of_block (by omega) hM h (by decide) (by decide) hC23_card
            fun δ hδ ↦ ⟨hC23_row δ hδ, hC23_cov_K1 δ hδ⟩
        · exact two_le_inter_K_of_block (by omega) hM h (by decide) (by decide) hC01_card
            fun δ hδ ↦ ⟨hC01_row δ hδ, hC01_cov_K1 δ hδ⟩
      have hcol_45 : ∀ c ∈ K1 ∩ coveredCols M {γ}, ∃ r ∈ ({4, 5} : Finset (Fin 6)), M r c = γ := by
        intro c hc
        rw [mem_inter] at hc
        obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hc.2
        rw [mem_singleton] at hr
        rcases hγ with h | h
        · have hr_mem : r ∈ ({1, 4, 5} : Finset (Fin 6)) := h ▸ mem_rowSet_iff.mpr ⟨c, hr⟩
          rw [mem_insert, mem_insert, mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · have hfrq3 : frq M γ = 3 := by rw [frq_def, h]; decide
            have hfrq2 : frq M (M 1 c) = 2 := by
              rw [frq_def, mem_commonRowColors_iff_rowSet_eq.mp (hK1_props c hc.1).2.1]
              decide
            rw [hr] at hfrq2
            omega
          · exact ⟨4, by simp, hr⟩
          · exact ⟨5, by simp, hr⟩
        · have hr_mem : r ∈ ({2, 4, 5} : Finset (Fin 6)) := h ▸ mem_rowSet_iff.mpr ⟨c, hr⟩
          rw [mem_insert, mem_insert, mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · have hfrq3 : frq M γ = 3 := by rw [frq_def, h]; decide
            have hfrq2 : frq M (M 2 c) = 2 := by
              rw [frq_def, mem_commonRowColors_iff_rowSet_eq.mp (hK1_props c hc.1).2.2.1]
              decide
            rw [hr] at hfrq2
            omega
          · exact ⟨4, by simp, hr⟩
          · exact ⟨5, by simp, hr⟩
      have hinj : (K1 ∩ coveredCols M {γ}).card ≤ (B.filter (fun x ↦ M x.1 x.2 = γ)).card := by
        have hsub_snd :
            K1 ∩ coveredCols M {γ} ⊆ (B.filter (fun x ↦ M x.1 x.2 = γ)).image Prod.snd := by
          intro c hc
          obtain ⟨r, hr45, hr⟩ := hcol_45 c hc
          exact mem_image.mpr
            ⟨(r, c), mem_filter.mpr ⟨mem_product.mpr ⟨hr45, (mem_inter.mp hc).1⟩, hr⟩, rfl⟩
        exact (card_le_card hsub_snd).trans card_image_le
      omega
    have hbi_sub : S.biUnion (fun γ ↦ B.filter (fun x ↦ M x.1 x.2 = γ)) ⊆ B := by
      intro x hx
      rw [mem_biUnion] at hx
      rcases hx with ⟨_, _, hx⟩
      exact (mem_filter.mp hx).1
    have hbi_disj : (S : Set C).PairwiseDisjoint (fun γ ↦ B.filter (fun x ↦ M x.1 x.2 = γ)) := by
      intro γ₁ _ γ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
    have hsum_le : 2 * S.card ≤ B.card := by
      calc 2 * S.card = ∑ _γ ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ γ ∈ S, (B.filter (fun x ↦ M x.1 x.2 = γ)).card := sum_le_sum hS_hit
        _ = (S.biUnion (fun γ ↦ B.filter (fun x ↦ M x.1 x.2 = γ))).card :=
            (card_biUnion hbi_disj).symm
        _ ≤ B.card := card_le_card hbi_sub
    omega
  have hm_bound : ∀ (m : Fin 6) (T_rem : List (Finset (Fin 6))), T_rem.Nodup →
      (∀ A ∈ (univ.powersetCard 3).filter (fun A ↦ m ∈ A),
        ({0, 1} : Finset (Fin 6)) ⊆ A ∨ ({1, 2} : Finset (Fin 6)) ⊆ A ∨
          ({2, 3} : Finset (Fin 6)) ⊆ A ∨ A = {0, 4, 5} ∨ A = {3, 4, 5} ∨
          A ∈ ([{0, 3, 4}, {0, 3, 5}, {1, 4, 5}, {2, 4, 5}] : List (Finset (Fin 6))) ∨
          A ∈ T_rem) →
      21 ≤ (T_rem.map (commonRowCard M)).sum := by
    intro m T_rem hnd hcov
    let T12 : List (Finset (Fin 6)) := [{0, 3, 4}, {0, 3, 5}, {1, 4, 5}, {2, 4, 5}]
    have hnd12 : T12.Nodup := by decide
    have hr3 := hr3_ge33 m
    rw [rowCardOfFrq_eq_sum_powersetCard, ← Finset.sum_filter_ne_zero] at hr3
    have hsub : ((univ.powersetCard 3).filter (fun A ↦ m ∈ A)).filter
        (fun A ↦ commonRowCard M A ≠ 0) ⊆ T12.toFinset ∪ T_rem.toFinset := by
      intro A hA
      have hA1 := (mem_filter.mp hA).1
      have hnz := (mem_filter.mp hA).2
      have hA3 : A.card = 3 := (mem_powersetCard.mp (mem_filter.mp hA1).1).2
      rcases hcov A hA1 with h | h | h | rfl | rfl | h | h
      · exact absurd (commonRowCard_eq_zero_of_pair_subset hg3_01 hA3
          (h (by simp)) (h (by simp))) hnz
      · exact absurd (commonRowCard_eq_zero_of_pair_subset hg3_12 hA3
          (h (by simp)) (h (by simp))) hnz
      · exact absurd (commonRowCard_eq_zero_of_pair_subset hg3_23 hA3
          (h (by simp)) (h (by simp))) hnz
      · exact absurd hz_045 hnz
      · exact absurd hz_345 hnz
      · exact mem_union_left _ (List.mem_toFinset.mpr h)
      · exact mem_union_right _ (List.mem_toFinset.mpr h)
    have hsum1 := (Finset.sum_le_sum_of_subset (f := commonRowCard M) hsub).trans
      (sum_union_le_add _ _ (commonRowCard M))
    have hsum2 : ∑ A ∈ ((univ.powersetCard 3).filter (fun A ↦ m ∈ A)).filter
        (fun A ↦ commonRowCard M A ≠ 0), commonRowCard M A ≤
        (T12.map (commonRowCard M)).sum + (T_rem.map (commonRowCard M)).sum := by
      simpa [List.sum_toFinset _ hnd12, List.sum_toFinset _ hnd] using hsum1
    have hT12_le : (T12.map (commonRowCard M)).sum ≤ 12 := by
      dsimp only [T12]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    omega
  have hm0 : 21 ≤ commonRowCard M {0, 2, 4} + commonRowCard M {0, 2, 5} := by
    simpa using hm_bound 0 [{0, 2, 4}, {0, 2, 5}] (by decide) (by decide)
  have hm1 : 21 ≤ commonRowCard M {1, 3, 4} + commonRowCard M {1, 3, 5} := by
    simpa using hm_bound 1 [{1, 3, 4}, {1, 3, 5}] (by decide) (by decide)
  have hm4 : 21 ≤ commonRowCard M {0, 2, 4} + commonRowCard M {1, 3, 4} := by
    simpa using hm_bound 4 [{0, 2, 4}, {1, 3, 4}] (by decide) (by decide)
  have hm5 : 21 ≤ commonRowCard M {0, 2, 5} + commonRowCard M {1, 3, 5} := by
    simpa using hm_bound 5 [{0, 2, 5}, {1, 3, 5}] (by decide) (by decide)
  by_cases h024 : commonRowCard M {0, 2, 4} = 0
  · have hle := commonRowCard_le_nine_of_univ hM 1 3 4 0 2 5 (by decide) (by omega)
    omega
  · have h135 := commonRowCard_le_nine_of_univ hM 0 2 4 1 3 5 (by decide) (by omega)
    have hle := commonRowCard_le_nine_of_univ hM 1 3 4 0 2 5 (by decide) (by omega)
    omega

private lemma not_isSinglePath_p5 (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val < 5 ∧ k.val < 5 ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val))) :
    False := by
  have hc2_ge : 12 ≤ cardColorSetOfFrq M 2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  let L2 : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {2, 3}, {3, 4}]
  have hc2_eq : cardColorSetOfFrq M 2 =
      pairRowCard M 0 1 + pairRowCard M 1 2 + pairRowCard M 2 3 + pairRowCard M 3 4 := by
    have hL := cardColorSetOfFrq_two_eq_sum_list M L2 (by decide) (by decide) fun i k hik hnot ↦ by
      refine pairRowCard_eq_zero_of_not_adj hik fun hadj ↦ ?_
      rw [hG i k] at hadj
      have hmem : ∀ a b : Fin 6, a ≠ b →
          (a.val < 5 ∧ b.val < 5 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) →
          ({a, b} : Finset (Fin 6)) ∈ L2 := by decide
      exact hnot (hmem i k hik hadj)
    simpa [L2, pairRowCard_def, add_assoc] using hL
  have hadj01 : 1 ≤ pairRowCard M 0 1 := ((hG 0 1).mpr (by simp)).2
  have hadj34 : 1 ≤ pairRowCard M 3 4 := ((hG 3 4).mpr (by simp)).2
  obtain ⟨hA_eq_sum, hA_le⟩ := triple_union_pair_le_six hM (a := 0) (b := 1) (c := 2)
    (d := 3) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) hadj34
  obtain ⟨hB_eq_sum, hB_le⟩ := triple_union_pair_le_six hM (a := 2) (b := 3) (c := 4)
    (d := 0) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide) hadj01
  let A : Finset C := commonRowColors M {0, 1} ∪ commonRowColors M {1, 2}
  let B : Finset C := commonRowColors M {2, 3} ∪ commonRowColors M {3, 4}
  have hA_card : A.card = 6 := by dsimp only [A]; omega
  have hB_card : B.card = 6 := by dsimp only [B]; omega
  have hA_row : ∀ α ∈ A, rowSet M α ⊆ {0, 1, 2} := fun α hα ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hα
    rcases hα with h | h <;> rw [h] <;> decide
  have hB_row : ∀ β ∈ B, rowSet M β ⊆ {2, 3, 4} := fun β hβ ↦ by
    rw [mem_union, mem_commonRowColors_iff_rowSet_eq, mem_commonRowColors_iff_rowSet_eq] at hβ
    rcases hβ with h | h <;> rw [h] <;> decide
  have hne01 : (commonRowColors M {0, 1}).Nonempty := by
    rw [← card_pos, ← commonRowCard_def, ← pairRowCard_def]; exact hadj01
  obtain ⟨γ, hγ⟩ := hne01
  have hrow_γ : rowSet M γ = {0, 1} := mem_commonRowColors_iff_rowSet_eq.mp hγ
  have h0_mem : (0 : Fin 6) ∈ rowSet M γ := by rw [hrow_γ]; simp
  obtain ⟨j, hj⟩ := mem_rowSet_iff.mp h0_mem
  have hj_cov_γ : j ∈ coveredCols M {γ} := mem_coveredCols_iff.mpr ⟨0, by simp [hj]⟩
  have hcov_γ : (coveredCols M {γ}).card = 2 := by
    rw [← coveredColsCard_def, coveredColsCard_singleton hM γ, frq_def, hrow_γ]; decide
  have hB_img := image_block_eq_of_card (by omega) hM hrow_γ.subset
    (by decide : Disjoint ({0, 1} : Finset (Fin 6)) {2, 3, 4}) B hB_row
    (by rw [card_product, (by decide : ({2, 3, 4} : Finset (Fin 6)).card = 3), hcov_γ, hB_card])
  have hM2_B : M 2 j ∈ B := hB_img 2 (by simp) j hj_cov_γ
  have hM4_B : M 4 j ∈ B := hB_img 4 (by simp) j hj_cov_γ
  have hM4_34 : M 4 j ∈ commonRowColors M {3, 4} := by
    rw [mem_union] at hM4_B
    rcases hM4_B with h | h
    · exfalso
      have h4 : (4 : Fin 6) ∈ rowSet M (M 4 j) := mem_rowSet_iff.mpr ⟨j, rfl⟩
      rw [mem_commonRowColors_iff_rowSet_eq.mp h] at h4
      revert h4; decide
    · exact h
  have hM2_23 : M 2 j ∈ commonRowColors M {2, 3} := by
    rw [mem_union] at hM2_B
    rcases hM2_B with h | h
    · exact h
    · exfalso
      have h2 : (2 : Fin 6) ∈ rowSet M (M 2 j) := mem_rowSet_iff.mpr ⟨j, rfl⟩
      rw [mem_commonRowColors_iff_rowSet_eq.mp h] at h2
      revert h2; decide
  let δ := M 4 j
  have hrow_δ : rowSet M δ = {3, 4} := mem_commonRowColors_iff_rowSet_eq.mp hM4_34
  have hj_cov_δ : j ∈ coveredCols M {δ} := mem_coveredCols_iff.mpr ⟨4, by simp [δ]⟩
  have hcov_δ : (coveredCols M {δ}).card = 2 := by
    rw [← coveredColsCard_def, coveredColsCard_singleton hM δ, frq_def, hrow_δ]; decide
  have hA_img := image_block_eq_of_card (by omega) hM hrow_δ.subset
    (by decide : Disjoint ({3, 4} : Finset (Fin 6)) {0, 1, 2}) A hA_row
    (by rw [card_product, (by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3), hcov_δ, hA_card])
  have hM2_A : M 2 j ∈ A := hA_img 2 (by simp) j hj_cov_δ
  have h3_in : (3 : Fin 6) ∈ rowSet M (M 2 j) := by
    rw [mem_commonRowColors_iff_rowSet_eq.mp hM2_23]; decide
  have hsub012 := hA_row (M 2 j) hM2_A h3_in
  revert hsub012; decide

private lemma not_isSinglePath_p6 (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val + 1 = k.val ∨ k.val + 1 = i.val)) :
    False := by
  let B : Fin 5 → Finset (Fin 6) := fun l ↦ univ \ {l.castSucc, l.succ}
  have hB_star : ∑ l : Fin 5, starRowCard M (B l) ≤ 40 := by
    have hterm : ∀ l : Fin 5, starRowCard M (B l) ≤ 8 := fun l ↦ by
      have hadj : 1 ≤ pairRowCard M l.castSucc l.succ :=
        ((hG l.castSucc l.succ).mpr (Or.inl rfl)).2
      have hne : l.castSucc ≠ l.succ := Fin.ne_of_val_ne (by simp)
      have hB_card : (B l).card = 4 := by
        have hsub : ({l.castSucc, l.succ} : Finset (Fin 6)) ⊆ univ := subset_univ _
        rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin, card_pair hne]
      have h1 : l.castSucc ∉ B l := by simp [B]
      have h2 : l.succ ∉ B l := by simp [B]
      have hst := starRowCard_le_two_mul_card hM hne hadj (by omega) (by omega) h1 h2
      omega
    calc ∑ l : Fin 5, starRowCard M (B l) ≤ ∑ _l : Fin 5, 8 := sum_le_sum fun l _ ↦ hterm l
      _ = 40 := by simp
  have hstar_ge : ∀ l : Fin 5,
      (∑ A ∈ (B l).powersetCard 2, commonRowCard M A) +
        (∑ A ∈ (B l).powersetCard 3, commonRowCard M A) ≤ starRowCard M (B l) := by
    intro l
    rw [starRowCard_eq_sum]
    have hB_card : (B l).card = 4 := by
      have hne : l.castSucc ≠ l.succ := Fin.ne_of_val_ne (by simp)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hne]
    rw [hB_card]
    have hIcc : (Icc 2 4 : Finset ℕ) = {2, 3, 4} := by decide
    rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    omega
  have hswap : ∀ k : ℕ,
      ∑ l : Fin 5, ∑ A ∈ (B l).powersetCard k, commonRowCard M A =
        ∑ A ∈ univ.powersetCard k,
          (univ.filter (fun l : Fin 5 ↦ A ⊆ B l)).card * commonRowCard M A := by
    intro k
    have hpow : ∀ l : Fin 5,
        (B l).powersetCard k = (univ.powersetCard k).filter (fun A ↦ A ⊆ B l) := by
      intro l; ext A; simp [mem_powersetCard, and_comm]
    simp_rw [hpow, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_filter, sum_const, smul_eq_mul]
  let L2 : List (Finset (Fin 6)) := [{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}]
  have h2_bound : 2 * cardColorSetOfFrq M 2 ≤
      ∑ l : Fin 5, ∑ A ∈ (B l).powersetCard 2, commonRowCard M A := by
    rw [hswap 2, cardColorSetOfFrq_eq_sum_powersetCard, mul_sum]
    refine sum_le_sum fun A hA ↦ ?_
    by_cases hAL : A ∈ L2
    · have hw : ∀ X ∈ L2, 2 ≤ (univ.filter (fun l : Fin 5 ↦ X ⊆ B l)).card := by decide
      exact Nat.mul_le_mul_right _ (hw A hAL)
    · obtain ⟨i, k, hik, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hA).2
      have hz : commonRowCard M {i, k} = 0 := by
        rw [← pairRowCard_def]
        refine pairRowCard_eq_zero_of_not_adj hik fun hadj ↦ ?_
        rw [hG i k] at hadj
        have hmem : ∀ a b : Fin 6, a ≠ b → (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
            ({a, b} : Finset (Fin 6)) ∈ L2 := by decide
        exact hAL (hmem i k hik hadj)
      rw [hz, mul_zero, mul_zero]
  let Texcl : List (Finset (Fin 6)) := [{0, 2, 4}, {1, 2, 4}, {1, 3, 4}, {1, 3, 5}]
  have hnd_excl : Texcl.Nodup := by decide
  have h3_bound : cardColorSetOfFrq M 3 ≤
      (∑ l : Fin 5, ∑ A ∈ (B l).powersetCard 3, commonRowCard M A) +
        (Texcl.map (commonRowCard M)).sum := by
    rw [hswap 3, cardColorSetOfFrq_eq_sum_powersetCard, ← List.sum_toFinset _ hnd_excl]
    have hsplit : ∑ A ∈ univ.powersetCard 3, commonRowCard M A ≤
        ∑ A ∈ univ.powersetCard 3,
          ((univ.filter (fun l : Fin 5 ↦ A ⊆ B l)).card * commonRowCard M A +
            if A ∈ Texcl.toFinset then commonRowCard M A else 0) := by
      refine sum_le_sum fun A hA ↦ ?_
      by_cases hAT : A ∈ Texcl.toFinset
      · simp only [hAT, ↓reduceIte]; omega
      · have hnot : A ∉ Texcl := fun h ↦ hAT (List.mem_toFinset.mpr h)
        have hw : ∀ X ∈ univ.powersetCard 3, X ∉ Texcl →
            1 ≤ (univ.filter (fun l : Fin 5 ↦ X ⊆ B l)).card := by decide
        have h1 := hw A hA hnot
        have hmul : 1 * commonRowCard M A ≤
            (univ.filter (fun l : Fin 5 ↦ A ⊆ B l)).card * commonRowCard M A :=
          Nat.mul_le_mul_right _ h1
        simp only [hAT, ↓reduceIte, add_zero]
        omega
    rw [sum_add_distrib] at hsplit
    have hexcl_le : ∑ A ∈ univ.powersetCard 3,
        (if A ∈ Texcl.toFinset then commonRowCard M A else 0) ≤
        Texcl.toFinset.sum (commonRowCard M) := by
      rw [← sum_filter]
      exact Finset.sum_le_sum_of_subset fun A hA ↦ (mem_filter.mp hA).2
    exact hsplit.trans (Nat.add_le_add_left hexcl_le _)
  have hr2_1 : 2 ≤ rowCardOfFrq M 2 1 := by
    have hadj01 : 1 ≤ pairRowCard M 1 0 := ((hG 1 0).mpr (Or.inr rfl)).2
    have hadj12 : 1 ≤ pairRowCard M 1 2 := ((hG 1 2).mpr (Or.inl rfl)).2
    have h02 : ({0, 2} : Finset (Fin 6)) ⊆ univ.erase 1 := by decide
    have hle : ∑ k ∈ ({0, 2} : Finset (Fin 6)), pairRowCard M 1 k ≤ rowCardOfFrq M 2 1 := by
      rw [rowCardOfFrq_two_eq_sum]
      exact Finset.sum_le_sum_of_subset h02
    rw [sum_pair (by decide)] at hle
    omega
  have hr2_4 : 2 ≤ rowCardOfFrq M 2 4 := by
    have hadj34 : 1 ≤ pairRowCard M 4 3 := ((hG 4 3).mpr (Or.inr rfl)).2
    have hadj45 : 1 ≤ pairRowCard M 4 5 := ((hG 4 5).mpr (Or.inl rfl)).2
    have h35 : ({3, 5} : Finset (Fin 6)) ⊆ univ.erase 4 := by decide
    have hle : ∑ k ∈ ({3, 5} : Finset (Fin 6)), pairRowCard M 4 k ≤ rowCardOfFrq M 2 4 := by
      rw [rowCardOfFrq_two_eq_sum]
      exact Finset.sum_le_sum_of_subset h35
    rw [sum_pair (by decide)] at hle
    omega
  have hr3_1 : rowCardOfFrq M 3 1 ≤ q - 2 := by
    have h1 := rowCardOfFrq_two_add_geThree_eq_q hq hcard hM 1
    have h2 := rowCardOfFrq_three_le_rowCardGeFrq M 1
    omega
  have hr3_4 : rowCardOfFrq M 3 4 ≤ q - 2 := by
    have h1 := rowCardOfFrq_two_add_geThree_eq_q hq hcard hM 4
    have h2 := rowCardOfFrq_three_le_rowCardGeFrq M 4
    omega
  have h1_part : commonRowCard M {1, 2, 4} + commonRowCard M {1, 3, 4} + commonRowCard M {1, 3, 5} ≤
      q - 2 := by
    have h := sum_list_commonRowCard_le_rowCardOfFrq M 3 1 [{1, 2, 4}, {1, 3, 4}, {1, 3, 5}]
      (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    omega
  have h4_part : commonRowCard M {0, 2, 4} + commonRowCard M {1, 2, 4} + commonRowCard M {1, 3, 4} ≤
      q - 2 := by
    have h := sum_list_commonRowCard_le_rowCardOfFrq M 3 4 [{0, 2, 4}, {1, 2, 4}, {1, 3, 4}]
      (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    omega
  have hrho_le : (Texcl.map (commonRowCard M)).sum ≤ q + 7 := by
    dsimp only [Texcl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h024 : commonRowCard M {0, 2, 4} = 0
    · omega
    · have h135 : commonRowCard M {1, 3, 5} ≤ 9 := by
        rw [← tripleRowCard_def]
        exact tripleRowCard_le_nine hM (i := 0) (j := 2) (k := 4) (l := 1) (m := 3) (n := 5)
          (by decide) (by rw [tripleRowCard_def]; omega)
      omega
  have hsum_star : 2 * cardColorSetOfFrq M 2 + cardColorSetOfFrq M 3 ≤
      40 + (Texcl.map (commonRowCard M)).sum := by
    have hsum_l : ∑ l : Fin 5, ((∑ A ∈ (B l).powersetCard 2, commonRowCard M A) +
        (∑ A ∈ (B l).powersetCard 3, commonRowCard M A)) ≤ 40 :=
      (sum_le_sum fun l _ ↦ hstar_ge l).trans hB_star
    rw [sum_add_distrib] at hsum_l
    omega
  have hsum_c := cardColorSetOfFrq_two_add_three_add_geFour (s := 4) (by omega) (by omega) hcard hM
  have hc4 := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
  have hc2 := twelve_le_cardColorSetOfFrq_two hq hcard hM
  omega

/-- Claim 10 (`\label{noPn}`), part 2: when `q ≥ 41` and `|C| = 2q + 4`, `auxGraph M` cannot have
a unique nontrivial path component `P_p` (`3 ≤ p ≤ 6`). -/
theorem not_isSinglePath_auxGraph (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    ¬ IsSinglePath (auxGraph M) := by
  rintro ⟨ρ, p, hp3, hp6, hρ⟩
  let M' := reindexMatrix M ρ 1
  have hM' : IsProperCompleteMatrix M' := hM.reindex ρ 1
  have hG : ∀ i k : Fin 6, (auxGraph M').Adj i k ↔
      (i.val < p ∧ k.val < p ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val)) := by
    intro i k
    rw [auxGraph_reindexMatrix, comap_adj]
    exact hρ i k
  interval_cases hp_val : p
  · exact not_isSinglePath_p3 hq hcard hM' hG
  · exact not_isSinglePath_p4 hq hcard hM' hG
  · exact not_isSinglePath_p5 hq hcard hM' hG
  · refine not_isSinglePath_p6 hq hcard hM' fun i k ↦ ?_
    simpa [i.isLt, k.isLt] using hG i k

end ClaimTenSinglePath

/-! ### 3. Cycle Vertex Bound and Claim 11 (`\label{noC4}`) -/

section CycleHelpers

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma cardColorSetOfFrq_four_le_geFour (M : Matrix (Fin 6) (Fin q) C) :
    cardColorSetOfFrq M 4 ≤ cardColorSetGeFrq M 4 := by
  rw [cardColorSetOfFrq_def, cardColorSetGeFrq_def]
  refine card_le_card fun γ hγ ↦ ?_
  rw [mem_colorSetOfFrq_iff] at hγ
  rw [mem_colorSetGeFrq_iff]
  omega

private lemma rowCardOfFrq_two_eq_add_of_adj {P : Fin 6 → Fin 6 → Prop}
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔ P i k) {i iprev inext : Fin 6}
    (hne : iprev ≠ inext) (hp : iprev ≠ i) (hn : inext ≠ i)
    (hP : ∀ k : Fin 6, k ≠ i → k ≠ iprev → k ≠ inext → ¬ P i k) :
    rowCardOfFrq M 2 i = pairRowCard M iprev i + pairRowCard M i inext := by
  have h := rowCardOfFrq_two_eq_sum_list M i [iprev, inext] (by simp [hne])
    (by simp [hp, hn]) fun k hk1 hk2 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk2
      exact pairRowCard_eq_zero_of_not_adj hk1.symm fun hadj ↦
        hP k hk1 hk2.1 hk2.2 ((hG i k).mp hadj)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [pairRowCard_comm M iprev i]
  exact h

private lemma two_le_rowCardOfFrq_two_of_adj {P : Fin 6 → Fin 6 → Prop}
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔ P i k) {i iprev inext : Fin 6}
    (hne : iprev ≠ inext) (hp : iprev ≠ i) (hn : inext ≠ i)
    (hprev : P iprev i) (hnext : P i inext)
    (hP : ∀ k : Fin 6, k ≠ i → k ≠ iprev → k ≠ inext → ¬ P i k) :
    2 ≤ rowCardOfFrq M 2 i := by
  have hr2 := rowCardOfFrq_two_eq_add_of_adj hG hne hp hn hP
  have h1 : 1 ≤ pairRowCard M iprev i := ((auxGraph_adj M iprev i).mp ((hG iprev i).mpr hprev)).2
  have h2 : 1 ≤ pairRowCard M i inext := ((auxGraph_adj M i inext).mp ((hG i inext).mpr hnext)).2
  omega

private lemma sum_list_triples_le_q_sub (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) (i : Fin 6) {k : ℕ} (hk : k ≤ rowCardOfFrq M 2 i)
    (L : List (Finset (Fin 6))) (hnd : L.Nodup) (hlen : ∀ A ∈ L, A.card = 3 ∧ i ∈ A) :
    (L.map (commonRowCard M)).sum ≤ q - k := by
  have h := sum_list_commonRowCard_le_rowCardOfFrq M 3 i L hnd hlen
  have hq_eq := rowCardOfFrq_two_add_geThree_eq_q hq hcard hM i
  have h3 := rowCardOfFrq_three_le_rowCardGeFrq M i
  omega

private lemma ne_of_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
  · have : ({a, a, c} : Finset α).card ≤ 2 := by
      have he : ({a, a, c} : Finset α) = {a, c} := by ext x; simp
      rw [he]; exact (card_insert_le _ _).trans (by simp)
    omega
  · have : ({a, b, a} : Finset α).card ≤ 2 := by
      have he : ({a, b, a} : Finset α) = {a, b} := by ext x; simp [or_comm]
      rw [he]; exact (card_insert_le _ _).trans (by simp)
    omega
  · have : ({a, b, b} : Finset α).card ≤ 2 := by
      have he : ({a, b, b} : Finset α) = {a, b} := by ext x; simp
      rw [he]; exact (card_insert_le _ _).trans (by simp)
    omega

private lemma q_le_eight_add_cycle_terms (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) {P : Fin 6 → Fin 6 → Prop}
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔ P i k) {i iprev inext a b c : Fin 6}
    (huniv : ({i, iprev, inext, a, b, c} : Finset (Fin 6)) = univ)
    (hprev_adj : P iprev i) (hnext_adj : P i inext)
    (hP : ∀ k : Fin 6, k ≠ i → k ≠ iprev → k ≠ inext → ¬ P i k) :
    q ≤ 8 + commonRowCard M {i, a, b, c} + commonRowCard M {i, a, b} +
      commonRowCard M {i, a, c} + commonRowCard M {i, b, c} := by
  obtain ⟨hA3, hB3, hdisj, hunion⟩ := six_univ_partition_props huniv
  obtain ⟨hi_prev, hi_next, hprev_next⟩ := ne_of_card_three hA3
  have hprev : 1 ≤ pairRowCard M iprev i :=
    ((auxGraph_adj M iprev i).mp ((hG iprev i).mpr hprev_adj)).2
  have hnext : 1 ≤ pairRowCard M i inext :=
    ((auxGraph_adj M i inext).mp ((hG i inext).mpr hnext_adj)).2
  have hr2 := rowCardOfFrq_two_eq_add_of_adj hG hprev_next hi_prev.symm hi_next.symm hP
  have hcover : rowColorsGeFrq M 3 i ⊆
      commonRowGeThree M iprev i ∪ commonRowGeThree M i inext ∪
        commonRowColors M {i, a, b, c} ∪ commonRowColors M {i, a, b} ∪
        commonRowColors M {i, a, c} ∪ commonRowColors M {i, b, c} := by
    intro γ hγ
    rw [mem_rowColorsGeFrq_iff] at hγ
    obtain ⟨hfrq3, hi_row⟩ := hγ
    have hi_mem : i ∈ rowSet M γ := mem_rowSet_iff.mpr (mem_rowColors_iff.mp hi_row)
    simp only [mem_union]
    by_cases hp : iprev ∈ rowSet M γ
    · left; left; left; left; left
      exact mem_commonRowGeThree_iff.mpr
        ⟨hfrq3, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hp), hi_row⟩
    by_cases hn : inext ∈ rowSet M γ
    · left; left; left; left; right
      exact mem_commonRowGeThree_iff.mpr
        ⟨hfrq3, hi_row, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hn)⟩
    have herase_sub : (rowSet M γ).erase i ⊆ {a, b, c} := by
      intro u hu
      have hne_i : u ≠ i := (mem_erase.mp hu).1
      have hu_row : u ∈ rowSet M γ := (mem_erase.mp hu).2
      have hu_in : u ∈ ({i, iprev, inext} : Finset (Fin 6)) ∪ {a, b, c} := by
        rw [hunion]; exact mem_univ u
      simp only [mem_union, mem_insert, mem_singleton] at hu_in ⊢
      rcases hu_in with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact absurd rfl hne_i
      · exact absurd hu_row hp
      · exact absurd hu_row hn
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have herase_ge : 2 ≤ ((rowSet M γ).erase i).card := by
      rw [card_erase_of_mem hi_mem, ← frq_def]
      omega
    have herase_le : ((rowSet M γ).erase i).card ≤ 3 :=
      (card_le_card herase_sub).trans (by rw [hB3])
    rcases Nat.eq_or_lt_of_le herase_le with h3 | hlt
    · left; left; left; right
      have heq : (rowSet M γ).erase i = {a, b, c} :=
        Finset.eq_of_subset_of_card_le herase_sub (by rw [h3, hB3])
      exact mem_commonRowColors_iff_rowSet_eq.mpr (by rw [← insert_erase hi_mem, heq])
    · have h2 : ((rowSet M γ).erase i).card = 2 := by omega
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp h2
      have hx : x ∈ ({a, b, c} : Finset (Fin 6)) := herase_sub (by rw [heq]; simp)
      have hy : y ∈ ({a, b, c} : Finset (Fin 6)) := herase_sub (by rw [heq]; simp)
      have hrow_xy : rowSet M γ = {i, x, y} := by rw [← insert_erase hi_mem, heq]
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · left; left; right; exact mem_commonRowColors_iff_rowSet_eq.mpr hrow_xy
      · left; right; exact mem_commonRowColors_iff_rowSet_eq.mpr hrow_xy
      · left; left; right
        exact mem_commonRowColors_iff_rowSet_eq.mpr
          (hrow_xy.trans (by congr 1; exact Finset.pair_comm _ _))
      · exact absurd rfl hxy
      · right; exact mem_commonRowColors_iff_rowSet_eq.mpr hrow_xy
      · left; right
        exact mem_commonRowColors_iff_rowSet_eq.mpr
          (hrow_xy.trans (by congr 1; exact Finset.pair_comm _ _))
      · right
        exact mem_commonRowColors_iff_rowSet_eq.mpr
          (hrow_xy.trans (by congr 1; exact Finset.pair_comm _ _))
      · exact absurd rfl hxy
  have hle_sum : rowCardGeFrq M 3 i ≤
      commonRowGeThreeCard M iprev i + commonRowGeThreeCard M i inext +
        commonRowCard M {i, a, b, c} + commonRowCard M {i, a, b} +
        commonRowCard M {i, a, c} + commonRowCard M {i, b, c} := by
    have hc := card_le_card hcover
    have hu1 := card_union_le
      (commonRowGeThree M iprev i ∪ commonRowGeThree M i inext ∪
        commonRowColors M {i, a, b, c} ∪ commonRowColors M {i, a, b} ∪
        commonRowColors M {i, a, c}) (commonRowColors M {i, b, c})
    have hu2 := card_union_le
      (commonRowGeThree M iprev i ∪ commonRowGeThree M i inext ∪
        commonRowColors M {i, a, b, c} ∪ commonRowColors M {i, a, b})
      (commonRowColors M {i, a, c})
    have hu3 := card_union_le
      (commonRowGeThree M iprev i ∪ commonRowGeThree M i inext ∪
        commonRowColors M {i, a, b, c}) (commonRowColors M {i, a, b})
    have hu4 := card_union_le
      (commonRowGeThree M iprev i ∪ commonRowGeThree M i inext)
      (commonRowColors M {i, a, b, c})
    have hu5 := card_union_le (commonRowGeThree M iprev i) (commonRowGeThree M i inext)
    rw [← rowCardGeFrq_def] at hc
    simp only [← commonRowGeThreeCard_def, ← commonRowCard_def] at hu1 hu2 hu3 hu4 hu5
    omega
  have hb1 := commonRowGeThreeCard_le_four_sub hcard hM hi_prev.symm hprev
  have hb2 := commonRowGeThreeCard_le_four_sub hcard hM hi_next hnext
  have hq_eq := rowCardOfFrq_two_add_geThree_eq_q hq hcard hM i
  omega

end CycleHelpers

section ClaimEleven

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma not_isC4PlusTwoK1_canonical (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val < 4 ∧ k.val < 4 ∧ ((i.val + 1) % 4 = k.val ∨ (k.val + 1) % 4 = i.val))) :
    False := by
  have h0 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 0) (iprev := 3) (inext := 1)
    (a := 2) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h1 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 1) (iprev := 0) (inext := 2)
    (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h2 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 2) (iprev := 1) (inext := 3)
    (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h3 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 3) (iprev := 2) (inext := 0)
    (a := 1) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  rw [show ({2, 0, 4, 5} : Finset (Fin 6)) = {0, 2, 4, 5} by decide,
    show ({2, 0, 4} : Finset (Fin 6)) = {0, 2, 4} by decide,
    show ({2, 0, 5} : Finset (Fin 6)) = {0, 2, 5} by decide] at h2
  rw [show ({3, 1, 4, 5} : Finset (Fin 6)) = {1, 3, 4, 5} by decide,
    show ({3, 1, 4} : Finset (Fin 6)) = {1, 3, 4} by decide,
    show ({3, 1, 5} : Finset (Fin 6)) = {1, 3, 5} by decide] at h3
  have hc3_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 3
    [{0, 2, 4}, {0, 2, 5}, {1, 3, 4}, {1, 3, 5}, {0, 4, 5}, {1, 4, 5}, {2, 4, 5}, {3, 4, 5}]
    (by decide) (by decide)
  have hc4_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 4 [{0, 2, 4, 5}, {1, 3, 4, 5}]
    (by decide) (by decide)
  have hc4_le := cardColorSetOfFrq_four_le_geFour M
  have hr2_0 := two_le_rowCardOfFrq_two_of_adj hG (i := 0) (iprev := 3) (inext := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr2_1 := two_le_rowCardOfFrq_two_of_adj hG (i := 1) (iprev := 0) (inext := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0_tri := sum_list_triples_le_q_sub hq hcard hM 0 hr2_0 [{0, 2, 4}, {0, 2, 5}]
    (by decide) (by decide)
  have h1_tri := sum_list_triples_le_q_sub hq hcard hM 1 hr2_1 [{1, 3, 4}, {1, 3, 5}]
    (by decide) (by decide)
  have h4_tri := sum_list_triples_le_q_sub hq hcard hM 4 (Nat.zero_le _) [{0, 2, 4}, {1, 3, 4}]
    (by decide) (by decide)
  have h5_tri := sum_list_triples_le_q_sub hq hcard hM 5 (Nat.zero_le _) [{0, 2, 5}, {1, 3, 5}]
    (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hc3_sub hc4_sub h0_tri h1_tri h4_tri h5_tri
  have hrho3 : commonRowCard M {0, 2, 4} + commonRowCard M {0, 2, 5} +
      commonRowCard M {1, 3, 4} + commonRowCard M {1, 3, 5} ≤ q + 10 := by
    by_cases ha : commonRowCard M {0, 2, 4} = 0
    · by_cases hc : commonRowCard M {1, 3, 4} = 0
      · omega
      · have := commonRowCard_le_nine_of_univ hM 1 3 4 0 2 5 (by decide) (by omega); omega
    · have := commonRowCard_le_nine_of_univ hM 0 2 4 1 3 5 (by decide) (by omega)
      by_cases hb : commonRowCard M {0, 2, 5} = 0
      · omega
      · by_cases hc : commonRowCard M {1, 3, 4} = 0
        · omega
        · have := commonRowCard_le_nine_of_univ hM 0 2 5 1 3 4 (by decide) (by omega)
          have := commonRowCard_le_nine_of_univ hM 1 3 4 0 2 5 (by decide) (by omega)
          by_cases hd : commonRowCard M {1, 3, 5} = 0
          · omega
          · have := commonRowCard_le_nine_of_univ hM 1 3 5 0 2 4 (by decide) (by omega); omega
  have hc34' : cardColorSetOfFrq M 3 + 2 * cardColorSetGeFrq M 4 + 8 ≤ 2 * q := by
    have hc34 := cardColorSetOfFrq_three_add_two_geFour_le hq hcard hM
    omega
  linarith only [h0, h1, h2, h3, hc3_sub, hc4_sub, hc4_le, hrho3, hc34', hq]

/-- Claim 11 (`\label{noC4}`): when `q ≥ 41` and `|C| = 2q + 4`, `auxGraph M` cannot be
isomorphic to `C_4 ⊔ 2K_1`. -/
theorem not_isC4PlusTwoK1_auxGraph (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    ¬ IsC4PlusTwoK1 (auxGraph M) := by
  rintro ⟨ρ, hρ⟩
  refine not_isC4PlusTwoK1_canonical hq hcard (hM.reindex ρ 1) fun i k ↦ ?_
  rw [auxGraph_reindexMatrix, comap_adj]
  exact hρ i k

end ClaimEleven

/-! ### 4. Claim 12 (`\label{noC5}`) -/

section ClaimTwelve

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma not_isC5PlusK1_canonical (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      (i.val < 5 ∧ k.val < 5 ∧ ((i.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = i.val))) :
    False := by
  have h0 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 0) (iprev := 4) (inext := 1)
    (a := 2) (b := 3) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h1 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 1) (iprev := 0) (inext := 2)
    (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h2 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 2) (iprev := 1) (inext := 3)
    (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h3 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 3) (iprev := 2) (inext := 4)
    (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h4 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 4) (iprev := 3) (inext := 0)
    (a := 1) (b := 2) (c := 5) (by decide) (by decide) (by decide) (by decide)
  rw [show ({2, 0, 5} : Finset (Fin 6)) = {0, 2, 5} by decide] at h2
  rw [show ({3, 0, 5} : Finset (Fin 6)) = {0, 3, 5} by decide,
    show ({3, 1, 5} : Finset (Fin 6)) = {1, 3, 5} by decide] at h3
  rw [show ({4, 1, 5} : Finset (Fin 6)) = {1, 4, 5} by decide,
    show ({4, 2, 5} : Finset (Fin 6)) = {2, 4, 5} by decide] at h4
  have hc3_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 3
    [{0, 2, 3}, {1, 3, 4}, {2, 0, 4}, {3, 0, 1}, {4, 1, 2},
      {0, 2, 5}, {0, 3, 5}, {1, 3, 5}, {1, 4, 5}, {2, 4, 5}] (by decide) (by decide)
  have hc4_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 4
    [{0, 2, 3, 5}, {1, 3, 4, 5}, {2, 0, 4, 5}, {3, 0, 1, 5}, {4, 1, 2, 5}]
    (by decide) (by decide)
  have h5_tri := sum_list_triples_le_q_sub hq hcard hM 5 (Nat.zero_le _)
    [{0, 2, 5}, {0, 3, 5}, {1, 3, 5}, {1, 4, 5}, {2, 4, 5}] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.sub_zero] at hc3_sub hc4_sub h5_tri
  have hc4_le := cardColorSetOfFrq_four_le_geFour M
  have hc34' : cardColorSetOfFrq M 3 + 2 * cardColorSetGeFrq M 4 + 8 ≤ 2 * q := by
    have hc34 := cardColorSetOfFrq_three_add_two_geFour_le hq hcard hM
    omega
  linarith only [h0, h1, h2, h3, h4, hc3_sub, hc4_sub, h5_tri, hc4_le, hc34', hq]

/-- Claim 12 (`\label{noC5}`): when `q ≥ 41` and `|C| = 2q + 4`, `auxGraph M` cannot be
isomorphic to `C_5 ⊔ K_1`. -/
theorem not_isC5PlusK1_auxGraph (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    ¬ IsC5PlusK1 (auxGraph M) := by
  rintro ⟨ρ, hρ⟩
  refine not_isC5PlusK1_canonical hq hcard (hM.reindex ρ 1) fun i k ↦ ?_
  rw [auxGraph_reindexMatrix, comap_adj]
  exact hρ i k

end ClaimTwelve

/-! ### 5. Claim 13 (`\label{noC6}`) -/

section ClaimThirteen

variable {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma not_isC6_canonical (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M)
    (hG : ∀ i k : Fin 6, (auxGraph M).Adj i k ↔
      ((i.val + 1) % 6 = k.val ∨ (k.val + 1) % 6 = i.val)) :
    False := by
  have h0 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 0) (iprev := 5) (inext := 1)
    (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide) (by decide)
  have h1 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 1) (iprev := 0) (inext := 2)
    (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h2 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 2) (iprev := 1) (inext := 3)
    (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h3 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 3) (iprev := 2) (inext := 4)
    (a := 0) (b := 1) (c := 5) (by decide) (by decide) (by decide) (by decide)
  have h4 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 4) (iprev := 3) (inext := 5)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) (by decide)
  have h5 := q_le_eight_add_cycle_terms hq hcard hM hG (i := 5) (iprev := 4) (inext := 0)
    (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide) (by decide)
  rw [show ({2, 0, 4} : Finset (Fin 6)) = {0, 2, 4} by decide] at h2
  rw [show ({3, 1, 5} : Finset (Fin 6)) = {1, 3, 5} by decide] at h3
  rw [show ({4, 0, 2} : Finset (Fin 6)) = {0, 2, 4} by decide] at h4
  rw [show ({5, 1, 3} : Finset (Fin 6)) = {1, 3, 5} by decide] at h5
  have hc3_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 3
    [{0, 2, 3}, {0, 3, 4}, {1, 3, 4}, {1, 4, 5}, {2, 0, 5}, {2, 4, 5}, {3, 0, 1}, {3, 0, 5},
      {4, 0, 1}, {4, 1, 2}, {5, 1, 2}, {5, 2, 3}, {0, 2, 4}, {1, 3, 5}] (by decide) (by decide)
  have hc4_sub := sum_list_commonRowCard_le_cardColorSetOfFrq M 4
    [{0, 2, 3, 4}, {1, 3, 4, 5}, {2, 0, 4, 5}, {3, 0, 1, 5}, {4, 0, 1, 2}, {5, 1, 2, 3}]
    (by decide) (by decide)
  have hr2_0 := two_le_rowCardOfFrq_two_of_adj hG (i := 0) (iprev := 5) (inext := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr2_1 := two_le_rowCardOfFrq_two_of_adj hG (i := 1) (iprev := 0) (inext := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h024_le := sum_list_triples_le_q_sub hq hcard hM 0 hr2_0 [{0, 2, 4}] (by decide) (by decide)
  have h135_le := sum_list_triples_le_q_sub hq hcard hM 1 hr2_1 [{1, 3, 5}] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hc3_sub hc4_sub h024_le h135_le
  have hrho3 : 2 * commonRowCard M {0, 2, 4} + 2 * commonRowCard M {1, 3, 5} + 4 ≤ 2 * q := by
    by_cases h0_z : commonRowCard M {0, 2, 4} = 0
    · omega
    · by_cases h1_z : commonRowCard M {1, 3, 5} = 0
      · omega
      · have := commonRowCard_le_nine_of_univ hM 0 2 4 1 3 5 (by decide) (by omega)
        have := commonRowCard_le_nine_of_univ hM 1 3 5 0 2 4 (by decide) (by omega)
        omega
  have hc4_le := cardColorSetOfFrq_four_le_geFour M
  have hc34' : cardColorSetOfFrq M 3 + 2 * cardColorSetGeFrq M 4 + 8 ≤ 2 * q := by
    have hc34 := cardColorSetOfFrq_three_add_two_geFour_le hq hcard hM
    omega
  linarith only [h0, h1, h2, h3, h4, h5, hc3_sub, hc4_sub, hc4_le, hrho3, hc34', hq]

/-- Claim 13 (`\label{noC6}`): when `q ≥ 41` and `|C| = 2q + 4`, `auxGraph M` cannot be
isomorphic to `C_6`. -/
theorem not_isC6_auxGraph (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) :
    ¬ IsC6 (auxGraph M) := by
  rintro ⟨ρ, hρ⟩
  refine not_isC6_canonical hq hcard (hM.reindex ρ 1) fun i k ↦ ?_
  rw [auxGraph_reindexMatrix, comap_adj]
  exact hρ i k

end ClaimThirteen

end Papers.arxiv_2009_06955

