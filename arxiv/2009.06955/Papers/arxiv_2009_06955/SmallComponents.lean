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

import Mathlib.Tactic.FinCases

/-!
# Maximum Degree and Exclusion of $K_2$ and $K_3$ Components (Section 5, Claims 7–9)

This module formalizes the first part of Section 5 (`Main theorem`, Claims 7–9) of
Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*
(`arXiv:2009.06955`), proving under standard Lean axioms that for any `q ≥ 41` and any matrix
`M ∈ M(6, q, C)` with `|C| = 2q + 4`:

- **Claim 7 (`\label{Dle2}`)**: `max_degree_auxGraph_le_two` — the auxiliary graph `auxGraph M`
  has maximum degree `Δ(G) ≤ 2`.
- **Claim 8 (`\label{noK2}`)**: `not_hasK2Component_auxGraph` — when `Odd q`, `auxGraph M` has
  no `K_2` connected component.
- **Claim 9 (`\label{noK3}`)**: `not_hasK3Component_auxGraph` — `auxGraph M` has no `K_3`
  connected component.

## Main declarations

- `max_degree_auxGraph_le_two` (Claim 7, `\label{Dle2}`)
- `not_hasK2Component_auxGraph` (Claim 8, `\label{noK2}`)
- `not_hasK3Component_auxGraph` (Claim 9, `\label{noK3}`)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`), Section 5:
- Claim 7 (lines 304–311): `max_degree_auxGraph_le_two`.
- Claim 8 (lines 316–398): `not_hasK2Component_auxGraph`.
- Claim 9 (lines 400–407): `not_hasK3Component_auxGraph`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

section CommonHelpers

private lemma perm_of_six_tuple (x₀ x₁ x₂ x₃ x₄ x₅ : Fin 6)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄) (h05 : x₀ ≠ x₅)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) :
    ∃ ρ : Equiv.Perm (Fin 6),
      ρ 0 = x₀ ∧ ρ 1 = x₁ ∧ ρ 2 = x₂ ∧ ρ 3 = x₃ ∧ ρ 4 = x₄ ∧ ρ 5 = x₅ := by
  let f : Fin 6 → Fin 6 := ![x₀, x₁, x₂, x₃, x₄, x₅]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> dsimp only [f] at h
    all_goals first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  let ρ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  exact ⟨ρ, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma rowColorsOfFrq_subset_colorSetOfFrq {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C) (l : ℕ) (i : Fin 6) :
    rowColorsOfFrq M l i ⊆ colorSetOfFrq M l :=
  fun _ hγ ↦ mem_colorSetOfFrq_iff.mpr (mem_rowColorsOfFrq_iff.mp hγ).1

private lemma rowColorsOfFrq_three_subset_geThree {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C) (i : Fin 6) :
    rowColorsOfFrq M 3 i ⊆ rowColorsGeFrq M 3 i := by
  intro γ hγ
  exact mem_rowColorsGeFrq_iff.mpr ⟨by have := (mem_rowColorsOfFrq_iff.mp hγ).1; omega,
    (mem_rowColorsOfFrq_iff.mp hγ).2⟩

private lemma colorSetOfFrq_reindexMatrix {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C) (ρ : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin q)) (l : ℕ) :
    colorSetOfFrq (reindexMatrix M ρ σ) l = colorSetOfFrq M l := by
  ext γ; simp only [mem_colorSetOfFrq_iff, frq_reindexMatrix]

private lemma rowCardOfFrq_reindexMatrix {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C) (ρ : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin q))
    (l : ℕ) (i : Fin 6) :
    rowCardOfFrq (reindexMatrix M ρ σ) l i = rowCardOfFrq M l (ρ i) := by
  have heq : rowColorsOfFrq (reindexMatrix M ρ σ) l i = rowColorsOfFrq M l (ρ i) := by
    ext γ; simp only [mem_rowColorsOfFrq_iff, frq_reindexMatrix, rowColors_reindexMatrix]
  rw [rowCardOfFrq_def, rowCardOfFrq_def, heq]

private lemma eq_triple_of_mem {A : Finset (Fin 6)} (hA3 : A.card = 3)
    {x y z : Fin 6} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hc : ({x, y, z} : Finset (Fin 6)).card = 3) : A = {x, y, z} := by
  refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) (by rw [hA3, hc])).symm
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> first | exact hx | exact hy | exact hz

private lemma four_mem_card_three_false {A : Finset (Fin 6)} (hA3 : A.card = 3)
    {x y z w : Fin 6} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hc : ({x, y, z, w} : Finset (Fin 6)).card = 4) : False := by
  have hsub : ({x, y, z, w} : Finset (Fin 6)) ⊆ A := fun v hv ↦ by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact hx | exact hy | exact hz | exact hw
  have hle := card_le_card hsub
  omega

private lemma card_positions_eq_two_mul {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hM : IsProperCompleteMatrix M)
    {S : Finset C} (hS : S ⊆ colorSetOfFrq M 2) :
    (univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 ∈ S)).card = 2 * S.card := by
  let Q : Finset (Fin 6 × Fin q) := univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 ∈ S)
  have hpart : S.biUnion (fun γ ↦ univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 = γ)) = Q := by
    ext x
    simp only [Q, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨γ, hγ, hx⟩ ↦ hx ▸ hγ, fun hx ↦ ⟨M x.1 x.2, hx, rfl⟩⟩
  have hdisj : (S : Set C).PairwiseDisjoint
      (fun γ ↦ univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 = γ)) := by
    intro γ₁ _ γ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  change Q.card = 2 * S.card
  rw [← hpart, card_biUnion hdisj]
  calc
    ∑ γ ∈ S, (univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 = γ)).card
        = ∑ _γ ∈ S, 2 := by
          refine sum_congr rfl fun γ hγ ↦ ?_
          rw [← frq_eq_card_positions hM γ, mem_colorSetOfFrq_iff.mp (hS hγ)]
    _ = 2 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma rowCardOfFrq_three_eq_ge {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C) (hc4 : cardColorSetGeFrq M 4 = 0) (i : Fin 6) :
    rowCardOfFrq M 3 i = rowCardGeFrq M 3 i := by
  have heq : rowColorsOfFrq M 3 i = rowColorsGeFrq M 3 i := by
    ext γ; simp only [mem_rowColorsOfFrq_iff, mem_rowColorsGeFrq_iff]
    refine ⟨fun ⟨h3, h⟩ ↦ ⟨by omega, h⟩, fun ⟨h3, h⟩ ↦ ⟨?_, h⟩⟩
    by_contra hne3
    have hmem4 : γ ∈ colorSetGeFrq M 4 := mem_colorSetGeFrq_iff.mpr (by omega)
    have hpos := card_pos.mpr ⟨γ, hmem4⟩
    rw [← cardColorSetGeFrq_def] at hpos; omega
  rw [rowCardOfFrq_def, rowCardGeFrq_def, heq]

private lemma c2_confined_row_cards {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M)
    (hc2 : cardColorSetOfFrq M 2 = 12) (K : Finset (Fin q)) (hK : K.card = 4)
    (hK_filled : ∀ (i : Fin 6) (j : Fin q), j ∈ K → M i j ∈ colorSetOfFrq M 2) :
    cardColorSetGeFrq M 4 = 0 ∧
      (∀ (i : Fin 6) (j : Fin q), M i j ∈ colorSetOfFrq M 2 ↔ j ∈ K) ∧
      (∀ i : Fin 6, rowCardOfFrq M 2 i = 4 ∧ rowCardOfFrq M 3 i = q - 4) := by
  have hc4_le := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
  have hc4_eq0 : cardColorSetGeFrq M 4 = 0 := by omega
  let P : Finset (Fin 6 × Fin q) := univ ×ˢ K
  let Q : Finset (Fin 6 × Fin q) :=
    univ.filter (fun x : Fin 6 × Fin q ↦ M x.1 x.2 ∈ colorSetOfFrq M 2)
  have hP_card : P.card = 24 := by rw [card_product, card_univ, Fintype.card_fin, hK]
  have hQ_card : Q.card = 24 := by
    rw [card_positions_eq_two_mul hM Subset.rfl, ← cardColorSetOfFrq_def, hc2]
  have hPQ_sub : P ⊆ Q := by
    rintro ⟨i, j⟩ hx
    simp only [P, mem_product, mem_univ, true_and] at hx
    exact mem_filter.mpr ⟨mem_univ _, hK_filled i j hx⟩
  have hPQ_eq : P = Q := Finset.eq_of_subset_of_card_le hPQ_sub (by omega)
  have hK_iff : ∀ (i : Fin 6) (j : Fin q), M i j ∈ colorSetOfFrq M 2 ↔ j ∈ K := fun i j ↦ by
    have heq : (i, j) ∈ Q ↔ (i, j) ∈ P := by rw [hPQ_eq]
    simpa [P, Q] using heq
  have hrow_card : ∀ i : Fin 6, rowCardOfFrq M 2 i = 4 ∧ rowCardOfFrq M 3 i = q - 4 := by
    intro i
    have hr2_eq : rowColorsOfFrq M 2 i = K.image (fun j ↦ M i j) := by
      ext γ; rw [mem_rowColorsOfFrq_iff, mem_image, mem_rowColors_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hfrq, j, hj⟩
        exact ⟨j, (hK_iff i j).mp (hj ▸ mem_colorSetOfFrq_iff.mpr hfrq), hj⟩
      · rintro ⟨j, hjK, hj⟩
        exact ⟨mem_colorSetOfFrq_iff.mp (hj ▸ (hK_iff i j).mpr hjK), j, hj⟩
    have hr2_card : rowCardOfFrq M 2 i = 4 := by
      rw [rowCardOfFrq_def, hr2_eq, card_image_of_injOn (fun j₁ _ j₂ _ heq ↦
        hM.row_injective i heq), hK]
    have hq_eq := rowCardOfFrq_two_add_geThree_eq hM
      (cardColorSetOfFrq_one_eq_zero (s := 4) (by omega) (by omega) hcard hM) i
    have hr3_card : rowCardOfFrq M 3 i = q - 4 := by
      rw [rowCardOfFrq_three_eq_ge M hc4_eq0 i]; omega
    exact ⟨hr2_card, hr3_card⟩
  exact ⟨hc4_eq0, hK_iff, hrow_card⟩

end CommonHelpers

section ClaimSeven

private lemma starRowCard_lower_bound_deg3 {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix (Fin 6) (Fin q) C)
    (h345_pair : ∀ a ∈ ({3, 4, 5} : Finset (Fin 6)),
      ∀ b ∈ ({3, 4, 5} : Finset (Fin 6)), a ≠ b → pairRowCard M a b = 0)
    (h345_triple : tripleRowCard M 3 4 5 = 0) :
    2 * (cardColorSetOfFrq M 2 - rowCardOfFrq M 2 0) +
        (cardColorSetOfFrq M 3 - rowCardOfFrq M 3 0) ≤
      ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)),
        starRowCard M (({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u) := by
  let B : Fin 6 → Finset (Fin 6) := fun u ↦ ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u
  let S₂ : Finset C := colorSetOfFrq M 2 \ rowColorsOfFrq M 2 0
  let S₃ : Finset C := colorSetOfFrq M 3 \ rowColorsOfFrq M 3 0
  have hS₂_card : S₂.card = cardColorSetOfFrq M 2 - rowCardOfFrq M 2 0 := by
    rw [card_sdiff_of_subset (rowColorsOfFrq_subset_colorSetOfFrq M 2 0), cardColorSetOfFrq_def,
      rowCardOfFrq_def]
  have hS₃_card : S₃.card = cardColorSetOfFrq M 3 - rowCardOfFrq M 3 0 := by
    rw [card_sdiff_of_subset (rowColorsOfFrq_subset_colorSetOfFrq M 3 0), cardColorSetOfFrq_def,
      rowCardOfFrq_def]
  rw [← hS₂_card, ← hS₃_card]
  have hsub15_of_not0 : ∀ {γ : C} {l : ℕ}, γ ∈ colorSetOfFrq M l \ rowColorsOfFrq M l 0 →
      rowSet M γ ⊆ {1, 2, 3, 4, 5} := fun {γ l} hγ r hr ↦ by
    have hmem := mem_sdiff.mp hγ
    have h0_not : (0 : Fin 6) ∉ rowSet M γ := fun h0 ↦ hmem.2 (mem_rowColorsOfFrq_iff.mpr
      ⟨mem_colorSetOfFrq_iff.mp hmem.1, mem_rowColors_iff.mpr (mem_rowSet_iff.mp h0)⟩)
    have hr0 : r ≠ 0 := fun h ↦ h0_not (h ▸ hr)
    fin_cases r <;> simp_all
  have hfib : ∀ γ : C,
      (if γ ∈ S₂ then 2 else 0) + (if γ ∈ S₃ then 1 else 0) ≤
        ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)),
          if γ ∈ starRowColors M (B u) then 1 else 0 := by
    intro γ
    by_cases hγ2 : γ ∈ S₂
    · have hγ3 : γ ∉ S₃ := fun h3 ↦ by
        have := mem_colorSetOfFrq_iff.mp (mem_sdiff.mp hγ2).1
        have := mem_colorSetOfFrq_iff.mp (mem_sdiff.mp h3).1; omega
      simp only [hγ2, ↓reduceIte, hγ3, add_zero]
      have hfrq2 : frq M γ = 2 := mem_colorSetOfFrq_iff.mp (mem_sdiff.mp hγ2).1
      have hsub15 : rowSet M γ ⊆ {1, 2, 3, 4, 5} := hsub15_of_not0 hγ2
      have hinter_le1 : (rowSet M γ ∩ ({3, 4, 5} : Finset (Fin 6))).card ≤ 1 := by
        by_contra hinter_gt1
        have hsub345 : rowSet M γ ⊆ ({3, 4, 5} : Finset (Fin 6)) :=
          (Finset.eq_of_subset_of_card_le inter_subset_left
            (by rw [← frq_def, hfrq2]; omega)).symm.trans_subset inter_subset_right
        have hcard2 : (rowSet M γ).card = 2 := by rw [← frq_def, hfrq2]
        obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard2
        have hpos : 1 ≤ pairRowCard M a b := by
          rw [pairRowCard_def, commonRowCard_def]
          exact Nat.succ_le_of_lt (card_pos.mpr ⟨γ, mem_commonRowColors_iff_rowSet_eq.mpr heq⟩)
        have := h345_pair a (hsub345 (heq ▸ by simp)) b (hsub345 (heq ▸ by simp)) hab; omega
      have hU_card : 2 ≤ (({3, 4, 5} : Finset (Fin 6)) \ rowSet M γ).card := by
        have hs := card_sdiff_add_card_inter ({3, 4, 5} : Finset (Fin 6)) (rowSet M γ)
        rw [inter_comm, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3)] at hs; omega
      have hle_sum : (({3, 4, 5} : Finset (Fin 6)) \ rowSet M γ).card ≤
          ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)),
            if γ ∈ starRowColors M (B u) then 1 else 0 := by
        rw [← card_filter]
        exact card_le_card fun u hu ↦ mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
          mem_starRowColors_iff.mpr ⟨by omega, subset_erase.mpr ⟨hsub15, (mem_sdiff.mp hu).2⟩⟩⟩
      omega
    · by_cases hγ3 : γ ∈ S₃
      · simp only [hγ2, ↓reduceIte, hγ3, zero_add]
        have hfrq3 : frq M γ = 3 := mem_colorSetOfFrq_iff.mp (mem_sdiff.mp hγ3).1
        have hsub15 : rowSet M γ ⊆ {1, 2, 3, 4, 5} := hsub15_of_not0 hγ3
        have hnot_sub : ¬ ({3, 4, 5} : Finset (Fin 6)) ⊆ rowSet M γ := fun hsub ↦ by
          have heq : rowSet M γ = {3, 4, 5} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [← frq_def, hfrq3]; decide)).symm
          have hpos : 1 ≤ tripleRowCard M 3 4 5 := by
            rw [tripleRowCard_def, commonRowCard_def]
            exact Nat.succ_le_of_lt (card_pos.mpr ⟨γ, mem_commonRowColors_iff_rowSet_eq.mpr heq⟩)
          omega
        obtain ⟨u, hu, hu_not⟩ := Finset.not_subset.mp hnot_sub
        have hmemB : γ ∈ starRowColors M (B u) :=
          mem_starRowColors_iff.mpr ⟨by omega, subset_erase.mpr ⟨hsub15, hu_not⟩⟩
        have hle := Finset.single_le_sum
          (f := fun w ↦ if γ ∈ starRowColors M (B w) then 1 else 0) (fun _ _ ↦ Nat.zero_le _) hu
        simp only [hmemB, ↓reduceIte] at hle; exact hle
      · simp [hγ2, hγ3]
  calc
    2 * S₂.card + S₃.card
        = ∑ γ : C, ((if γ ∈ S₂ then 2 else 0) + (if γ ∈ S₃ then 1 else 0)) := by
          rw [sum_add_distrib]; simp [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ γ : C, ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)),
          if γ ∈ starRowColors M (B u) then 1 else 0 := sum_le_sum fun γ _ ↦ hfib γ
    _ = ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)), starRowCard M (B u) := by
          rw [sum_comm]; exact sum_congr rfl fun u _ ↦ by simp [starRowCard_def]

private lemma max_degree_auxGraph_le_two_canonical {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hcard : Fintype.card C = 2 * q + 4)
    (hM : IsProperCompleteMatrix M) [DecidableRel (auxGraph M).Adj]
    (hdeg_le3 : ∀ u : Fin 6, (auxGraph M).degree u ≤ 3)
    (h03 : 1 ≤ pairRowCard M 0 3) (h04 : 1 ≤ pairRowCard M 0 4)
    (h05 : 1 ≤ pairRowCard M 0 5) : False := by
  have h012_ge : 29 ≤ tripleRowCard M 0 1 2 := by
    have hD3 := le_tripleRowCard_add_twenty_four (s := 4) (by omega) (by omega) (by omega) hcard hM
      hdeg_le3 (i := 3) (j := 4) (k := 5) (l := 0) (m := 1) (n := 2) (by decide)
      (by rwa [pairRowCard_comm]) (by rwa [pairRowCard_comm]) (by rwa [pairRowCard_comm])
    omega
  have h345_pair_zero : ∀ a ∈ ({3, 4, 5} : Finset (Fin 6)),
      ∀ b ∈ ({3, 4, 5} : Finset (Fin 6)), a ≠ b → pairRowCard M a b = 0 := by
    intro a ha b hb hab; by_contra hne0
    have hpos : 1 ≤ pairRowCard M a b := Nat.pos_of_ne_zero hne0
    have ha_not : a ∉ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases a <;> simp at ha ⊢
    have hb_not : b ∉ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases b <;> simp at hb ⊢
    have hle1 : tripleRowCard M 0 1 2 ≤ starRowCard M {0, 1, 2} := by
      rw [tripleRowCard_def]; exact commonRowCard_le_starRowCard M (by decide) (by decide)
    have hle2 := starRowCard_le_two_mul_card hM hab hpos (B := {0, 1, 2})
      (by decide) (by decide) ha_not hb_not
    rw [(by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3)] at hle2; omega
  have h345_triple_zero : tripleRowCard M 3 4 5 = 0 := by
    by_contra hne0
    have := tripleRowCard_le_nine hM (i := 3) (j := 4) (k := 5) (l := 0) (m := 1) (n := 2)
      (by decide) (Nat.pos_of_ne_zero hne0)
    omega
  have hdeg_345_le2 : ∀ u ∈ ({3, 4, 5} : Finset (Fin 6)), (auxGraph M).degree u ≤ 2 := by
    intro u hu
    have hsub : (auxGraph M).neighborFinset u ⊆ ({0, 1, 2} : Finset (Fin 6)) := fun w hw ↦ by
      rw [mem_neighborFinset, auxGraph_adj] at hw; by_contra hw_not
      have hw345 : w ∈ ({3, 4, 5} : Finset (Fin 6)) := by fin_cases w <;> simp_all
      have hz := h345_pair_zero u hu w hw345 hw.1; omega
    by_contra hu_gt
    have hu_eq3 : (auxGraph M).degree u = 3 := by have := hdeg_le3 u; omega
    have hN_eq : (auxGraph M).neighborFinset u = {0, 1, 2} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hu_eq3]; decide)
    have hadj : ∀ x ∈ ({0, 1, 2} : Finset (Fin 6)), 1 ≤ pairRowCard M x u := fun x hx ↦ by
      have hm : x ∈ (auxGraph M).neighborFinset u := hN_eq ▸ hx
      rw [mem_neighborFinset, auxGraph_adj, pairRowCard_comm] at hm; exact hm.2
    have hu345 : u = 3 ∨ u = 4 ∨ u = 5 := by fin_cases u <;> simp at hu <;> tauto
    have hcontra : 29 ≤ tripleRowCard M 3 4 5 := by
      rcases hu345 with rfl | rfl | rfl
      · have hD3 := le_tripleRowCard_add_twenty_four (s := 4) (by omega) (by omega) (by omega)
          hcard hM hdeg_le3 (i := 0) (j := 1) (k := 2) (l := 3) (m := 4) (n := 5)
          (by decide) (hadj 0 (by simp)) (hadj 1 (by simp)) (hadj 2 (by simp)); omega
      · have hD3 := le_tripleRowCard_add_twenty_four (s := 4) (by omega) (by omega) (by omega)
          hcard hM hdeg_le3 (i := 0) (j := 1) (k := 2) (l := 4) (m := 3) (n := 5)
          (by decide) (hadj 0 (by simp)) (hadj 1 (by simp)) (hadj 2 (by simp))
        rw [tripleRowCard_comm_left] at hD3; omega
      · have hD3 := le_tripleRowCard_add_twenty_four (s := 4) (by omega) (by omega) (by omega)
          hcard hM hdeg_le3 (i := 0) (j := 1) (k := 2) (l := 5) (m := 3) (n := 4)
          (by decide) (hadj 0 (by simp)) (hadj 1 (by simp)) (hadj 2 (by simp))
        rw [tripleRowCard_comm_left, tripleRowCard_comm_right] at hD3; omega
    omega
  have hr2_le : ∀ u : Fin 6, rowCardOfFrq M 2 u ≤ if u.val < 3 then 12 else 8 := fun u ↦ by
    have hrow := rowCardOfFrq_two_le_mul_degree (s := 4) (by omega) (by omega) hcard hM u
    split_ifs with hu
    · have := hdeg_le3 u; omega
    · have hu_mem : u ∈ ({3, 4, 5} : Finset (Fin 6)) := by fin_cases u <;> simp at hu ⊢
      have := hdeg_345_le2 u hu_mem; omega
  have hc2_le30 : cardColorSetOfFrq M 2 ≤ 30 := by
    have hsum := two_mul_cardColorSetOfFrq_two_eq_sum M
    have hbound : ∑ u : Fin 6, rowCardOfFrq M 2 u ≤
        ∑ u : Fin 6, if u.val < 3 then 12 else 8 := sum_le_sum fun u _ ↦ hr2_le u
    have hval : (∑ u : Fin 6, if u.val < 3 then 12 else 8) = 60 := by decide
    omega
  have hstar_sum_le : ∑ u ∈ ({3, 4, 5} : Finset (Fin 6)),
      starRowCard M (({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u) ≤ 24 := by
    have hterm : ∀ u ∈ ({3, 4, 5} : Finset (Fin 6)),
        starRowCard M (({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u) ≤ 8 := fun u hu ↦ by
      have h0u : 1 ≤ pairRowCard M 0 u := by fin_cases u <;> simp at hu <;> assumption
      have hne0u : (0 : Fin 6) ≠ u := by fin_cases u <;> simp at hu ⊢
      have hcard4 : (({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u).card = 4 := by
        fin_cases u <;> simp at hu <;> decide
      have h0_not : (0 : Fin 6) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u := by
        fin_cases u <;> simp at hu <;> decide
      have hle := starRowCard_le_two_mul_card hM hne0u h0u
        (B := ({1, 2, 3, 4, 5} : Finset (Fin 6)).erase u)
        (by omega) (by omega) h0_not (notMem_erase u _)
      omega
    exact (sum_le_sum hterm).trans (by decide : (∑ _u ∈ ({3, 4, 5} : Finset (Fin 6)), 8) ≤ 24)
  have h24 : 2 * (cardColorSetOfFrq M 2 - rowCardOfFrq M 2 0) +
      (cardColorSetOfFrq M 3 - rowCardOfFrq M 3 0) ≤ 24 :=
    (starRowCard_lower_bound_deg3 M h345_pair_zero h345_triple_zero).trans hstar_sum_le
  have hr2_le_c2 : rowCardOfFrq M 2 0 ≤ cardColorSetOfFrq M 2 := by
    rw [rowCardOfFrq_def, cardColorSetOfFrq_def]
    exact card_le_card (rowColorsOfFrq_subset_colorSetOfFrq M 2 0)
  have hr3_le_c3 : rowCardOfFrq M 3 0 ≤ cardColorSetOfFrq M 3 := by
    rw [rowCardOfFrq_def, cardColorSetOfFrq_def]
    exact card_le_card (rowColorsOfFrq_subset_colorSetOfFrq M 3 0)
  have hr23_le_q : rowCardOfFrq M 2 0 + rowCardOfFrq M 3 0 ≤ q := by
    have hle : rowCardOfFrq M 3 0 ≤ rowCardGeFrq M 3 0 := by
      rw [rowCardOfFrq_def, rowCardGeFrq_def]
      exact card_le_card (rowColorsOfFrq_three_subset_geThree M 0)
    have hq_eq := rowCardOfFrq_two_add_geThree_eq hM
      (cardColorSetOfFrq_one_eq_zero (s := 4) (by omega) (by omega) hcard hM) 0
    omega
  have hsum_all := cardColorSetOfFrq_two_add_three_add_geFour (s := 4)
    (by omega) (by omega) hcard hM
  have hc4_le := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
  omega

/-- Claim 7 (`\label{Dle2}`): for `q ≥ 41`, `|C| = 2q + 4`, and `M ∈ M(6, q, C)`, the
auxiliary graph `auxGraph M` has maximum degree at most `2`. -/
theorem max_degree_auxGraph_le_two {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M)
    [DecidableRel (auxGraph M).Adj] (v : Fin 6) :
    (auxGraph M).degree v ≤ 2 := by
  have hdeg_le3 : ∀ u : Fin 6, (auxGraph M).degree u ≤ 3 := fun u ↦ by
    by_contra hu
    have hq_le := le_forty_sub_five_mul_of_four_le_degree (s := 4)
      (by omega) (by omega) (by omega) hcard hM ⟨u, by omega⟩
    omega
  by_contra hv_gt
  have hv3 : (auxGraph M).degree v = 3 := by have := hdeg_le3 v; omega
  let N : Finset (Fin 6) := (auxGraph M).neighborFinset v
  have hN_card : N.card = 3 := by rw [← card_neighborFinset_eq_degree] at hv3; exact hv3
  have hv_not_N : v ∉ N := (auxGraph M).notMem_neighborFinset_self v
  have hN_sub : N ⊆ univ.erase v := fun u hu ↦
    mem_erase.mpr ⟨fun heq ↦ hv_not_N (heq ▸ hu), mem_univ u⟩
  let R : Finset (Fin 6) := (univ.erase v) \ N
  have hR_card : R.card = 2 := by
    rw [card_sdiff_of_subset hN_sub, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin,
      hN_card]
  obtain ⟨x₁, x₂, h12, hR_eq⟩ := Finset.card_eq_two.mp hR_card
  obtain ⟨x₃, x₄, x₅, h34, h35, h45, hN_eq⟩ := Finset.card_eq_three.mp hN_card
  have hR_disj : ∀ a ∈ R, ∀ b ∈ N, a ≠ b := fun a ha b hb heq ↦
    (mem_sdiff.mp ha).2 (heq ▸ hb)
  have hv_not_R : v ∉ R := fun hvR ↦ (mem_erase.mp (mem_sdiff.mp hvR).1).1 rfl
  have hx1R : x₁ ∈ R := hR_eq ▸ by simp
  have hx2R : x₂ ∈ R := hR_eq ▸ by simp
  have hx3N : x₃ ∈ N := hN_eq ▸ by simp
  have hx4N : x₄ ∈ N := hN_eq ▸ by simp
  have hx5N : x₅ ∈ N := hN_eq ▸ by simp
  obtain ⟨ρ, hρ0, _, _, hρ3, hρ4, hρ5⟩ := perm_of_six_tuple v x₁ x₂ x₃ x₄ x₅
    (fun h ↦ hv_not_R (h ▸ hx1R)) (fun h ↦ hv_not_R (h ▸ hx2R))
    (fun h ↦ hv_not_N (h ▸ hx3N)) (fun h ↦ hv_not_N (h ▸ hx4N)) (fun h ↦ hv_not_N (h ▸ hx5N))
    h12 (hR_disj _ hx1R _ hx3N) (hR_disj _ hx1R _ hx4N) (hR_disj _ hx1R _ hx5N)
    (hR_disj _ hx2R _ hx3N) (hR_disj _ hx2R _ hx4N) (hR_disj _ hx2R _ hx5N)
    h34 h35 h45
  let M' : Matrix (Fin 6) (Fin q) C := reindexMatrix M ρ 1
  have hM' : IsProperCompleteMatrix M' := hM.reindex ρ 1
  classical
  have hdeg'_le3 : ∀ u : Fin 6, (auxGraph M').degree u ≤ 3 := fun u ↦ by
    rw [auxGraph_reindexMatrix, degree_comap_equiv]; exact hdeg_le3 (ρ u)
  have hadj_of : ∀ {k : Fin 6}, ρ k ∈ N → 1 ≤ pairRowCard M' 0 k := fun {k} hkN ↦ by
    have hadj : (auxGraph M).Adj (ρ 0) (ρ k) := by rw [hρ0, ← mem_neighborFinset]; exact hkN
    have hadj' : (auxGraph M').Adj 0 k := by rw [auxGraph_reindexMatrix, comap_adj]; exact hadj
    exact ((auxGraph_adj M' 0 k).mp hadj').2
  exact max_degree_auxGraph_le_two_canonical hq hcard hM' hdeg'_le3
    (hadj_of (hρ3.symm ▸ hx3N)) (hadj_of (hρ4.symm ▸ hx4N)) (hadj_of (hρ5.symm ▸ hx5N))

end ClaimSeven

section ClaimEight

private lemma no_3K2_t13_sets {q : ℕ} (hq : 41 ≤ q) (a b : Fin 4 → ℕ)
    (hpair : ∀ m : Fin 4, (1 ≤ a m → b m ≤ 9) ∧ (1 ≤ b m → a m ≤ 9))
    (h0 : a 0 + a 1 + a 2 + a 3 = q - 4) (h1 : b 0 + b 1 + b 2 + b 3 = q - 4)
    (h2 : a 0 + a 1 + b 2 + b 3 = q - 4) (h4 : a 0 + a 2 + b 1 + b 3 = q - 4)
    {T₁ T₂ : Finset (Fin 4)}
    (hT1 : ∀ m : Fin 4, m ∈ T₁ ↔ 1 ≤ a m) (hT2 : ∀ m : Fin 4, m ∈ T₂ ↔ 1 ≤ b m)
    (h13 : T₁.card = 3) (h22 : T₂.card = 2)
    {t : Fin 4} (ht : T₁ ∩ T₂ = {t}) : False := by
  have ht_mem : t ∈ T₁ ∩ T₂ := ht ▸ mem_singleton_self t
  have hat_pos : 1 ≤ a t := (hT1 t).mp (mem_inter.mp ht_mem).1
  have hbt_pos : 1 ≤ b t := (hT2 t).mp (mem_inter.mp ht_mem).2
  have hat9 : a t ≤ 9 := (hpair t).2 hbt_pos
  have hbt9 : b t ≤ 9 := (hpair t).1 hat_pos
  obtain ⟨p, hp⟩ := card_eq_one.mp (by
    rw [card_sdiff_of_subset (inter_subset_right : T₁ ∩ T₂ ⊆ T₂), ht, card_singleton, h22])
  have hp_in : p ∈ T₂ \ (T₁ ∩ T₂) := hp ▸ mem_singleton_self p
  have hpt : p ≠ t := fun h ↦ (mem_sdiff.mp hp_in).2 (h ▸ ht_mem)
  have hbp_pos : 1 ≤ b p := (hT2 p).mp (mem_sdiff.mp hp_in).1
  have hap0 : a p = 0 := by
    by_contra hne0
    exact (mem_sdiff.mp hp_in).2 (mem_inter.mpr ⟨(hT1 p).mpr (Nat.pos_of_ne_zero hne0),
      (mem_sdiff.mp hp_in).1⟩)
  have hT2_eq : T₂ = {t, p} := by
    change T₂ = {t} ∪ {p}
    rw [← ht, ← hp, union_sdiff_of_subset inter_subset_right]
  have hb_o : ∀ m : Fin 4, m ≠ t → m ≠ p → b m = 0 := fun m hmt hmp ↦ by
    by_contra hne0
    have hmT2 := (hT2 m).mpr (Nat.pos_of_ne_zero hne0)
    rw [hT2_eq, mem_insert, mem_singleton] at hmT2
    rcases hmT2 with rfl | rfl <;> contradiction
  have ha_o : ∀ m : Fin 4, m ≠ p → 1 ≤ a m := fun m hmp ↦ by
    have hp_not_T1 : p ∉ T₁ := fun hp1 ↦ by have := (hT1 p).mp hp1; omega
    have hT1_sub : T₁ ⊆ univ.erase p := fun x hx ↦
      mem_erase.mpr ⟨fun hxp ↦ hp_not_T1 (hxp ▸ hx), mem_univ x⟩
    have hT1_eq : T₁ = univ.erase p := Finset.eq_of_subset_of_card_le hT1_sub
      (by rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin, h13])
    exact (hT1 m).mp (hT1_eq ▸ mem_erase.mpr ⟨hmp, mem_univ m⟩)
  have hb' : ∀ m : Fin 4, m = t ∨ m = p ∨ b m = 0 := fun m ↦
    if hmt : m = t then Or.inl hmt else if hmp : m = p then Or.inr (Or.inl hmp)
    else Or.inr (Or.inr (hb_o m hmt hmp))
  have ha' : ∀ m : Fin 4, m = p ∨ 1 ≤ a m := fun m ↦
    if hmp : m = p then Or.inl hmp else Or.inr (ha_o m hmp)
  have h0b := hb' 0; have h1b := hb' 1; have h2b := hb' 2; have h3b := hb' 3
  have h0a := ha' 0; have h1a := ha' 1; have h2a := ha' 2; have h3a := ha' 3
  rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpt.symm
    | (simp only [Fin.reduceEq, eq_self, true_or, or_true, false_or] at h0b h1b h2b h3b
       simp only [Fin.reduceEq, eq_self, true_or, false_or] at h0a h1a h2a h3a
       omega)

private lemma no_3K2_solution {q : ℕ} (hq : 41 ≤ q) (hodd : Odd q)
    (a b : Fin 4 → ℕ)
    (hpair : ∀ m : Fin 4, (1 ≤ a m → b m ≤ 9) ∧ (1 ≤ b m → a m ≤ 9))
    (h0 : a 0 + a 1 + a 2 + a 3 = q - 4) (h1 : b 0 + b 1 + b 2 + b 3 = q - 4)
    (h2 : a 0 + a 1 + b 2 + b 3 = q - 4) (h3 : a 2 + a 3 + b 0 + b 1 = q - 4)
    (h4 : a 0 + a 2 + b 1 + b 3 = q - 4) (h5 : a 1 + a 3 + b 0 + b 2 = q - 4) : False := by
  have hsum4 : ∀ f : Fin 4 → ℕ, ∑ m : Fin 4, f m = f 0 + f 1 + f 2 + f 3 := fun f ↦ by
    have hu : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    omega
  have hcross : ∀ x y : Fin 4, x ≠ y → a x + b y ≤ q - 4 := fun x y hxy ↦ by
    rcases (by fin_cases x <;> simp : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases y <;> simp : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with
        rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | omega
  let T₁ : Finset (Fin 4) := univ.filter (fun m ↦ 1 ≤ a m)
  let T₂ : Finset (Fin 4) := univ.filter (fun m ↦ 1 ≤ b m)
  let T : Finset (Fin 4) := T₁ ∩ T₂
  have hT₁_ne4 : T₁.card ≠ 4 := fun h4_eq ↦ by
    have hU : T₁ = univ := Finset.eq_univ_of_card T₁ (by simpa using h4_eq)
    have hb : ∀ m : Fin 4, b m ≤ 9 := fun m ↦
      (hpair m).1 (mem_filter.mp (show m ∈ T₁ from hU ▸ mem_univ m)).2
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; omega
  have hT₂_ne4 : T₂.card ≠ 4 := fun h4_eq ↦ by
    have hU : T₂ = univ := Finset.eq_univ_of_card T₂ (by simpa using h4_eq)
    have ha : ∀ m : Fin 4, a m ≤ 9 := fun m ↦
      (hpair m).2 (mem_filter.mp (show m ∈ T₂ from hU ▸ mem_univ m)).2
    have := ha 0; have := ha 1; have := ha 2; have := ha 3; omega
  have hT₁_ne0 : T₁.card ≠ 0 := fun h0_eq ↦ by
    have ha0 : ∀ m : Fin 4, a m = 0 := fun m ↦ by
      by_contra hne
      exact notMem_empty m ((card_eq_zero.mp h0_eq) ▸ mem_filter.mpr
        ⟨mem_univ m, Nat.pos_of_ne_zero hne⟩)
    have := ha0 0; have := ha0 1; have := ha0 2; have := ha0 3; omega
  have hT₂_ne0 : T₂.card ≠ 0 := fun h0_eq ↦ by
    have hb0 : ∀ m : Fin 4, b m = 0 := fun m ↦ by
      by_contra hne
      exact notMem_empty m ((card_eq_zero.mp h0_eq) ▸ mem_filter.mpr
        ⟨mem_univ m, Nat.pos_of_ne_zero hne⟩)
    have := hb0 0; have := hb0 1; have := hb0 2; have := hb0 3; omega
  have hne1 : ∀ (f g : Fin 4 → ℕ), (∀ m : Fin 4, 1 ≤ f m → g m ≤ 9) →
      f 0 + f 1 + f 2 + f 3 = q - 4 → g 0 + g 1 + g 2 + g 3 = q - 4 →
      (∀ x y : Fin 4, x ≠ y → f x + g y ≤ q - 4) →
      (univ.filter (fun m ↦ 1 ≤ f m)).card ≠ 1 := by
    intro f g hp hfs hgs hfg h1_eq
    obtain ⟨m, hm⟩ := card_eq_one.mp h1_eq
    have hf_o : ∀ x : Fin 4, x ≠ m → f x = 0 := fun x hx ↦ by
      by_contra hne
      have hxT : x ∈ univ.filter (fun i ↦ 1 ≤ f i) :=
        mem_filter.mpr ⟨mem_univ x, Nat.pos_of_ne_zero hne⟩
      rw [hm, mem_singleton] at hxT; exact hx hxT
    have hfm : f m = q - 4 := by
      have hs : ∑ x : Fin 4, f x = f m :=
        Finset.sum_eq_single m (fun x _ hx ↦ hf_o x hx) (fun h ↦ absurd (mem_univ m) h)
      rw [hsum4] at hs; omega
    have hgm9 : g m ≤ 9 := hp m (by omega)
    have hg_o : ∀ y : Fin 4, y ≠ m → g y = 0 := fun y hy ↦ by have := hfg m y hy.symm; omega
    have hgm : g m = q - 4 := by
      have hs : ∑ y : Fin 4, g y = g m :=
        Finset.sum_eq_single m (fun y _ hy ↦ hg_o y hy) (fun h ↦ absurd (mem_univ m) h)
      rw [hsum4] at hs; omega
    omega
  have hT₁_ne1 : T₁.card ≠ 1 := hne1 a b (fun m ↦ (hpair m).1) h0 h1 hcross
  have hT₂_ne1 : T₂.card ≠ 1 := hne1 b a (fun m ↦ (hpair m).2) h1 h0
    (fun x y hxy ↦ by have := hcross y x hxy.symm; omega)
  have hT₁_le : T₁.card ≤ 4 := by simpa using card_le_univ T₁
  have hT₂_le : T₂.card ≤ 4 := by simpa using card_le_univ T₂
  have hT_le3 : T.card ≤ 3 := (card_le_card inter_subset_left).trans (by omega)
  have hT_ab : ∀ m ∈ T, a m + b m ≤ 18 := fun m hm ↦ by
    have := (hpair m).1 (mem_filter.mp (mem_inter.mp hm).1).2
    have := (hpair m).2 (mem_filter.mp (mem_inter.mp hm).2).2; omega
  have hT_ne3 : T.card ≠ 3 := fun h3_eq ↦ by
    have hT_eq1 : T = T₁ := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have hT_eq2 : T = T₂ := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    have hsumT : ∑ m ∈ T, (a m + b m) ≤ 54 :=
      (sum_le_sum fun m hm ↦ hT_ab m hm).trans (by rw [sum_const, smul_eq_mul, h3_eq])
    have hsum_all : ∑ m : Fin 4, (a m + b m) = ∑ m ∈ T, (a m + b m) := by
      refine (sum_subset (subset_univ T) fun m _ hmT ↦ ?_).symm
      have ha0 : a m = 0 := by
        by_contra hne; exact hmT (hT_eq1 ▸ mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hne⟩)
      have hb0 : b m = 0 := by
        by_contra hne; exact hmT (hT_eq2 ▸ mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hne⟩)
      omega
    rw [hsum4] at hsum_all; omega
  have hT_ne2 : T.card ≠ 2 := fun h2_eq ↦ by
    have hsumT : ∑ m ∈ T, (a m + b m) ≤ 36 :=
      (sum_le_sum fun m hm ↦ hT_ab m hm).trans (by rw [sum_const, smul_eq_mul, h2_eq])
    have hcomp_card : (univ \ T).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, h2_eq]
    obtain ⟨p₁, p₂, hp12, hcomp⟩ := Finset.card_eq_two.mp hcomp_card
    have hp1_not : p₁ ∉ T := (mem_sdiff.mp (hcomp ▸ mem_insert_self p₁ {p₂})).2
    have hp2_not : p₂ ∉ T := (mem_sdiff.mp (hcomp ▸ mem_insert_of_mem (mem_singleton_self p₂))).2
    have hnot_both : ∀ m : Fin 4, m ∉ T → a m = 0 ∨ b m = 0 := fun m hm ↦ by
      by_contra hboth; push Not at hboth
      exact hm (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hboth.1⟩,
        mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hboth.2⟩⟩)
    have hnot_all_zero : ∀ f : Fin 4 → ℕ, (∀ m ∈ T, f m ≤ 9) →
        f 0 + f 1 + f 2 + f 3 = q - 4 → ¬ (f p₁ = 0 ∧ f p₂ = 0) := by
      intro f hf_le hf_sum ⟨hp1, hp2⟩
      have hsum_f : ∑ m : Fin 4, f m = ∑ m ∈ T, f m := by
        refine (sum_subset (subset_univ T) fun m _ hmT ↦ ?_).symm
        rcases mem_insert.mp (hcomp ▸ mem_sdiff.mpr ⟨mem_univ m, hmT⟩) with rfl | hm2
        · exact hp1
        · exact (mem_singleton.mp hm2) ▸ hp2
      have hle_f : ∑ m ∈ T, f m ≤ 18 :=
        (sum_le_sum fun m hm ↦ hf_le m hm).trans (by rw [sum_const, smul_eq_mul, h2_eq])
      rw [hsum4] at hsum_f; omega
    have hsum_comp_le : a p₁ + b p₁ + (a p₂ + b p₂) ≤ q - 4 := by
      rcases hnot_both p₁ hp1_not with ha1 | hb1 <;> rcases hnot_both p₂ hp2_not with ha2 | hb2
      · exact False.elim (hnot_all_zero a
          (fun m hm ↦ (hpair m).2 (mem_filter.mp (mem_inter.mp hm).2).2) h0 ⟨ha1, ha2⟩)
      · have := hcross p₂ p₁ hp12.symm; omega
      · have := hcross p₁ p₂ hp12; omega
      · exact False.elim (hnot_all_zero b
          (fun m hm ↦ (hpair m).1 (mem_filter.mp (mem_inter.mp hm).1).2) h1 ⟨hb1, hb2⟩)
    have hsplit : ∑ m : Fin 4, (a m + b m) =
        ∑ m ∈ T, (a m + b m) + ∑ m ∈ univ \ T, (a m + b m) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ T)]
    rw [hcomp, sum_pair hp12, hsum4] at hsplit; omega
  have hT_ne1 : T.card ≠ 1 := fun h1_eq ↦ by
    obtain ⟨t, ht⟩ := card_eq_one.mp h1_eq
    have ht_mem : t ∈ T := ht ▸ mem_singleton_self t
    have hat9 : a t ≤ 9 := (hpair t).2 (mem_filter.mp (mem_inter.mp ht_mem).2).2
    have hbt9 : b t ≤ 9 := (hpair t).1 (mem_filter.mp (mem_inter.mp ht_mem).1).2
    have hunion_le : (T₁ ∪ T₂).card ≤ 4 := by simpa using card_le_univ (T₁ ∪ T₂)
    have hci := card_union_add_card_inter T₁ T₂
    change (T₁ ∪ T₂).card + T.card = T₁.card + T₂.card at hci
    by_cases h12 : T₁.card = 2 ∧ T₂.card = 2
    · obtain ⟨p₁, hp₁⟩ := card_eq_one.mp
        (by rw [card_sdiff_of_subset (inter_subset_left : T ⊆ T₁), h1_eq, h12.1])
      obtain ⟨p₂, hp₂⟩ := card_eq_one.mp
        (by rw [card_sdiff_of_subset (inter_subset_right : T ⊆ T₂), h1_eq, h12.2])
      have hp1_in : p₁ ∈ T₁ \ T := hp₁ ▸ mem_singleton_self p₁
      have hp2_in : p₂ ∈ T₂ \ T := hp₂ ▸ mem_singleton_self p₂
      have hp1_ne_t : p₁ ≠ t := fun h ↦ (mem_sdiff.mp hp1_in).2 (h ▸ ht_mem)
      have hp2_ne_t : p₂ ≠ t := fun h ↦ (mem_sdiff.mp hp2_in).2 (h ▸ ht_mem)
      have hp1_ne_p2 : p₁ ≠ p₂ := fun heq ↦ (mem_sdiff.mp hp1_in).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hp1_in).1, heq ▸ (mem_sdiff.mp hp2_in).1⟩)
      have hsum_set : ∀ (f : Fin 4 → ℕ) (S : Finset (Fin 4)) (y : Fin 4),
          (∀ m, 1 ≤ f m → m ∈ S) → S \ T = {y} → t ≠ y → T ⊆ S →
          f 0 + f 1 + f 2 + f 3 = f t + f y := fun f S y hf hdiff hty hsub ↦ by
        have hSe : S = {t, y} := by
          change S = {t} ∪ {y}; rw [← ht, ← hdiff, union_sdiff_of_subset hsub]
        have hs : ∑ m : Fin 4, f m = ∑ m ∈ S, f m :=
          (sum_subset (subset_univ S) fun m _ hm ↦ by
            by_contra h0; exact hm (hf m (Nat.pos_of_ne_zero h0))).symm
        rw [← hsum4, hs, hSe, sum_pair hty]
      have ha_only := hsum_set a T₁ p₁ (fun m hm ↦ mem_filter.mpr ⟨mem_univ m, hm⟩) hp₁
        hp1_ne_t.symm inter_subset_left
      have hb_only := hsum_set b T₂ p₂ (fun m hm ↦ mem_filter.mpr ⟨mem_univ m, hm⟩) hp₂
        hp2_ne_t.symm inter_subset_right
      have := hcross p₁ p₂ hp1_ne_p2; omega
    · have hcase3 : (T₁.card = 3 ∧ T₂.card = 2) ∨ (T₁.card = 2 ∧ T₂.card = 3) := by omega
      rcases hcase3 with ⟨h13, h22⟩ | ⟨h12', h23⟩
      · exact no_3K2_t13_sets hq a b hpair h0 h1 h2 h4
          (fun m ↦ by simp [T₁]) (fun m ↦ by simp [T₂]) h13 h22 ht
      · exact no_3K2_t13_sets hq b a (fun m ↦ ⟨(hpair m).2, (hpair m).1⟩) h1 h0
          (by omega) (by omega)
          (fun m ↦ by simp [T₂]) (fun m ↦ by simp [T₁]) h23 h12' (by rw [inter_comm]; exact ht)
  have hT_eq0 : T.card = 0 := by omega
  have hdisj : ∀ m : Fin 4, a m = 0 ∨ b m = 0 := fun m ↦ by
    by_contra hboth; push Not at hboth
    have hmT : m ∈ T := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hboth.1⟩,
        mem_filter.mpr ⟨mem_univ m, Nat.pos_of_ne_zero hboth.2⟩⟩
    rw [card_eq_zero.mp hT_eq0] at hmT; exact notMem_empty m hmT
  obtain ⟨k, rfl⟩ := hodd
  rcases hdisj 0 with h0a | h0b <;> rcases hdisj 1 with h1a | h1b <;>
    rcases hdisj 2 with h2a | h2b <;> rcases hdisj 3 with h3a | h3b <;> omega

private lemma triple_hits_of_c2_confined {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hM : IsProperCompleteMatrix M)
    (K : Finset (Fin q))
    (hK : ∀ i : Fin 6, ∀ j : Fin q, M i j ∈ colorSetOfFrq M 2 ↔ j ∈ K) :
    ∀ γ ∈ colorSetOfFrq M 3, ∀ a b : Fin 6, a ≠ b → 1 ≤ pairRowCard M a b →
      a ∈ rowSet M γ ∨ b ∈ rowSet M γ := by
  intro γ hγ a b hab_ne hab
  obtain ⟨β, hβ⟩ := (show (commonRowColors M {a, b}).Nonempty by
    rw [← card_pos, ← commonRowCard_def, ← pairRowCard_def]; exact hab)
  have hrow_β : rowSet M β = {a, b} := mem_commonRowColors_iff_rowSet_eq.mp hβ
  have hfrq_γ : frq M γ = 3 := mem_colorSetOfFrq_iff.mp hγ
  have hfrq_β : frq M β = 2 := by rw [frq_def, hrow_β, card_pair hab_ne]
  have hne : γ ≠ β := fun h ↦ by rw [h, hfrq_β] at hfrq_γ; omega
  have hβ_C2 : β ∈ colorSetOfFrq M 2 := mem_colorSetOfFrq_iff.mpr hfrq_β
  have hγ_not_C2 : γ ∉ colorSetOfFrq M 2 := fun h ↦ by have := mem_colorSetOfFrq_iff.mp h; omega
  rcases hM.good_pair hne with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
  · have hi_mem : i ∈ rowSet M β := mem_rowSet_iff.mpr ⟨j₂, h₂⟩
    rw [hrow_β, mem_insert, mem_singleton] at hi_mem
    have hi_γ : i ∈ rowSet M γ := mem_rowSet_iff.mpr ⟨j₁, h₁⟩
    rcases hi_mem with rfl | rfl <;> [exact Or.inl hi_γ; exact Or.inr hi_γ]
  · have hj_in : j ∈ K := (hK i₂ j).mp (h₂ ▸ hβ_C2)
    exact absurd (h₁ ▸ (hK i₁ j).mpr hj_in) hγ_not_C2

private lemma k2_canonical_structure {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M)
    (h01 : 1 ≤ pairRowCard M 0 1)
    (hcut : ∀ i k : Fin 6, i.val < 2 → 2 ≤ k.val → pairRowCard M i k = 0) :
    pairRowCard M 0 1 = 4 ∧ cardColorSetOfFrq M 2 = 12 ∧ cardColorSetGeFrq M 4 = 0 ∧
      cardColorSetOfFrq M 3 = 2 * q - 8 ∧
      ∃ K : Finset (Fin q), K.card = 4 ∧
        (∀ i : Fin 6, ∀ j : Fin q, M i j ∈ colorSetOfFrq M 2 ↔ j ∈ K) ∧
        (∀ i : Fin 6, rowCardOfFrq M 2 i = 4 ∧ rowCardOfFrq M 3 i = q - 4) := by
  let R01 : Finset C := commonRowColors M {0, 1}
  let C₂ : Finset C := colorSetOfFrq M 2
  let C₂rem : Finset C := C₂ \ R01
  have hR01_sub : R01 ⊆ C₂ := fun γ hγ ↦ by
    rw [mem_colorSetOfFrq_iff, frq_def, mem_commonRowColors_iff_rowSet_eq.mp hγ]; decide
  have hC₂rem_sub : C₂rem ⊆ starRowColors M {2, 3, 4, 5} := by
    intro γ hγ
    have hmem := mem_sdiff.mp hγ
    have hfrq : frq M γ = 2 := mem_colorSetOfFrq_iff.mp hmem.1
    refine mem_starRowColors_iff.mpr ⟨by omega, fun i hi ↦ ?_⟩
    by_contra hi2
    have hi_lt : i.val < 2 := by fin_cases i <;> simp_all
    obtain ⟨k, hk⟩ := card_eq_one.mp (by rw [card_erase_of_mem hi, ← frq_def, hfrq])
    have hki : k ≠ i := (mem_erase.mp (hk ▸ mem_singleton_self k)).1
    have hmem_ik : γ ∈ commonRowColors M {i, k} :=
      mem_commonRowColors_iff_rowSet_eq.mpr (by rw [← insert_erase hi, hk])
    by_cases hk2 : k.val < 2
    · have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi_lt ⊢
      have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp at hk2 ⊢
      have hpair_eq : ({i, k} : Finset (Fin 6)) = {0, 1} := by
        rcases hi01 with rfl | rfl <;> rcases hk01 with rfl | rfl <;>
          first | exact absurd rfl hki | decide
      rw [hpair_eq] at hmem_ik; exact hmem.2 hmem_ik
    · have hpos : 1 ≤ pairRowCard M i k := by
        rw [pairRowCard_def, commonRowCard_def]
        exact Nat.succ_le_of_lt (card_pos.mpr ⟨γ, hmem_ik⟩)
      have hz := hcut i k hi_lt (by omega); omega
  have hstar_le8 : starRowCard M {2, 3, 4, 5} ≤ 8 := by
    have h := starRowCard_le_two_mul_card hM (by decide : (0 : Fin 6) ≠ 1) h01
      (B := {2, 3, 4, 5}) (by decide) (by decide) (by decide) (by decide)
    rw [(by decide : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4)] at h; omega
  have hC₂rem_le8 : C₂rem.card ≤ 8 :=
    (card_le_card hC₂rem_sub).trans (by rw [← starRowCard_def]; exact hstar_le8)
  have hC₂rem_card : C₂rem.card = cardColorSetOfFrq M 2 - pairRowCard M 0 1 := by
    rw [card_sdiff_of_subset hR01_sub, cardColorSetOfFrq_def, pairRowCard_def, commonRowCard_def]
  have hc2_ge12 := three_mul_le_cardColorSetOfFrq_two (s := 4) (by omega) (by omega) hcard hM
  have hr01_le4 := pairRowCard_le_eight_sub (s := 4) (by omega) (by omega) hcard hM
    (by decide : (0 : Fin 6) ≠ 1)
  have hr01_eq4 : pairRowCard M 0 1 = 4 := by omega
  have hc2_eq12 : cardColorSetOfFrq M 2 = 12 := by omega
  have hC₂rem_eq8 : C₂rem.card = 8 := by omega
  have hc4_le := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM
  have hsum_all := cardColorSetOfFrq_two_add_three_add_geFour (s := 4)
    (by omega) (by omega) hcard hM
  have hc3_eq : cardColorSetOfFrq M 3 = 2 * q - 8 := by omega
  have hR01_card : R01.card = 4 := by rw [← commonRowCard_def, ← pairRowCard_def]; exact hr01_eq4
  let K : Finset (Fin q) := coveredCols M R01
  have hcol_inj_sub : ∀ (r : Fin 6), r ∈ ({0, 1} : Finset (Fin 6)) →
      ∃ f : C → Fin q,
        (∀ γ ∈ R01, M r (f γ) = γ) ∧ (∀ γ ∈ R01, f γ ∈ K) ∧ (R01 : Set C).InjOn f := by
    intro r hr
    have hr_mem : ∀ γ ∈ R01, ∃ j : Fin q, M r j = γ := fun γ hγ ↦
      mem_rowSet_iff.mp ((mem_commonRowColors_iff_rowSet_eq.mp hγ) ▸ hr)
    classical
    let f : C → Fin q := fun γ ↦ if h : γ ∈ R01 then (hr_mem γ h).choose else ⟨0, by omega⟩
    have hf_eq : ∀ γ ∈ R01, M r (f γ) = γ := fun γ hγ ↦ by
      simp only [f]; split_ifs; exact (hr_mem γ hγ).choose_spec
    refine ⟨f, hf_eq, fun γ hγ ↦ mem_coveredCols_iff.mpr ⟨r, (hf_eq γ hγ).symm ▸ hγ⟩,
      fun γ₁ h₁ γ₂ h₂ heq ↦ ?_⟩
    rw [← hf_eq γ₁ h₁, ← hf_eq γ₂ h₂, heq]
  obtain ⟨f₀, hf₀_eq, hf₀_K, hf₀_inj⟩ := hcol_inj_sub 0 (by simp)
  have hK_ge4 : 4 ≤ K.card := by
    rw [← hR01_card, ← card_image_of_injOn hf₀_inj]
    exact card_le_card fun j hj ↦ by obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hj; exact hf₀_K γ hγ
  have hcol_sub : ∀ j : Fin q,
      (colColors M j ∩ C₂rem) ⊆ ({2, 3, 4, 5} : Finset (Fin 6)).image (fun i ↦ M i j) := by
    intro j δ hδ
    obtain ⟨i, hi⟩ := mem_colColors_iff.mp (mem_inter.mp hδ).1
    have hi25 := (mem_starRowColors_iff.mp (hC₂rem_sub (mem_inter.mp hδ).2)).2
      (mem_rowSet_iff.mpr ⟨j, hi⟩)
    exact mem_image.mpr ⟨i, hi25, hi⟩
  have hcol_C₂rem_le4 : ∀ j : Fin q, (colColors M j ∩ C₂rem).card ≤ 4 := fun j ↦
    (card_le_card (hcol_sub j)).trans (card_image_le.trans (by decide))
  have hpair_cover : ∀ γ ∈ R01, ∃ j₀ j₁ : Fin q, j₀ ≠ j₁ ∧ coveredCols M {γ} = {j₀, j₁} ∧
      C₂rem ⊆ (colColors M j₀ ∩ C₂rem) ∪ (colColors M j₁ ∩ C₂rem) := by
    intro γ hγ
    have hfrq_γ : frq M γ = 2 := mem_colorSetOfFrq_iff.mp (hR01_sub hγ)
    have hcov2 : (coveredCols M {γ}).card = 2 := by
      rw [← coveredColsCard_def, coveredColsCard_singleton hM γ, hfrq_γ]
    obtain ⟨j₀, j₁, hj01, hj_eq⟩ := Finset.card_eq_two.mp hcov2
    refine ⟨j₀, j₁, hj01, hj_eq, fun δ hδ ↦ ?_⟩
    have hne : γ ≠ δ := fun heq ↦ (mem_sdiff.mp hδ).2 (heq ▸ hγ)
    have hrow_γ : rowSet M γ = {0, 1} := mem_commonRowColors_iff_rowSet_eq.mp hγ
    have hrow_δ : rowSet M δ ⊆ {2, 3, 4, 5} := (mem_starRowColors_iff.mp (hC₂rem_sub hδ)).2
    rcases hM.good_pair hne with ⟨i, c₁, c₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
    · have hiγ : i ∈ ({0, 1} : Finset (Fin 6)) := hrow_γ ▸ mem_rowSet_iff.mpr ⟨c₁, h₁⟩
      have hiδ : i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := hrow_δ (mem_rowSet_iff.mpr ⟨c₂, h₂⟩)
      exfalso; fin_cases i <;> simp at hiγ hiδ
    · have hj_cov : j ∈ coveredCols M {γ} := mem_coveredCols_iff.mpr ⟨i₁, by simp [h₁]⟩
      rw [hj_eq, mem_insert, mem_singleton] at hj_cov
      have hδ_col : δ ∈ colColors M j := mem_colColors_iff.mpr ⟨i₂, h₂⟩
      rcases hj_cov with rfl | rfl <;>
        [exact mem_union_left _ (mem_inter.mpr ⟨hδ_col, hδ⟩);
         exact mem_union_right _ (mem_inter.mpr ⟨hδ_col, hδ⟩)]
  have hK_le4 : K.card ≤ 4 := by
    by_contra hK_gt4
    have hsum_le16 : ∑ j ∈ K, (colColors M j ∩ C₂rem).card ≤ 16 := by
      have hswap : ∑ j ∈ K, (colColors M j ∩ C₂rem).card =
          ∑ δ ∈ C₂rem, (K.filter (fun j ↦ δ ∈ colColors M j)).card := by
        simp_rw [inter_comm _ C₂rem, ← filter_mem_eq_inter, card_filter]; exact sum_comm
      have hterm : ∀ δ ∈ C₂rem, (K.filter (fun j ↦ δ ∈ colColors M j)).card ≤ 2 := fun δ hδ ↦ by
        have hfrq_δ : frq M δ = 2 := mem_colorSetOfFrq_iff.mp (mem_sdiff.mp hδ).1
        have hsub : K.filter (fun j ↦ δ ∈ colColors M j) ⊆ coveredCols M {δ} := fun j hj ↦ by
          obtain ⟨i, hi⟩ := mem_colColors_iff.mp (mem_filter.mp hj).2
          exact mem_coveredCols_iff.mpr ⟨i, by simp [hi]⟩
        exact (card_le_card hsub).trans
          (by rw [← coveredColsCard_def, coveredColsCard_singleton hM δ, hfrq_δ])
      rw [hswap]
      exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul, hC₂rem_eq8])
    have hex_le3 : ∃ j₀ ∈ K, (colColors M j₀ ∩ C₂rem).card ≤ 3 := by
      by_contra hno; push Not at hno
      have h4K : 4 * K.card = ∑ _j ∈ K, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      have hge := h4K.le.trans (sum_le_sum fun j hj ↦ hno j hj)
      omega
    obtain ⟨j₀, hj₀K, hj₀_le3⟩ := hex_le3
    obtain ⟨i, hi⟩ := mem_coveredCols_iff.mp hj₀K
    obtain ⟨a, b, _, hab_eq, hcov_ab⟩ := hpair_cover (M i j₀) hi
    have hj₀_γ : j₀ ∈ coveredCols M {M i j₀} := mem_coveredCols_iff.mpr ⟨i, by simp⟩
    have hsub_le := (card_le_card hcov_ab).trans (card_union_le _ _)
    have ha4 := hcol_C₂rem_le4 a; have hb4 := hcol_C₂rem_le4 b
    rw [hab_eq, mem_insert, mem_singleton] at hj₀_γ
    rcases hj₀_γ with rfl | rfl <;> omega
  have hK_eq4 : K.card = 4 := by omega
  have hK_img_of : ∀ f : C → Fin q, (∀ γ ∈ R01, f γ ∈ K) → (R01 : Set C).InjOn f →
      R01.image f = K := fun f hfK hfinj ↦ Finset.eq_of_subset_of_card_le
    (fun _ hj ↦ by obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hj; exact hfK γ hγ)
    (by rw [card_image_of_injOn hfinj, hR01_card, hK_eq4])
  have hK_img0 : R01.image f₀ = K := hK_img_of f₀ hf₀_K hf₀_inj
  obtain ⟨f₁, hf₁_eq, hf₁_K, hf₁_inj⟩ := hcol_inj_sub 1 (by simp)
  have hK_img1 : R01.image f₁ = K := hK_img_of f₁ hf₁_K hf₁_inj
  have hK_filled : ∀ (i : Fin 6) (j : Fin q), j ∈ K → M i j ∈ C₂ := by
    intro i j hjK
    have hi_cases : i = 0 ∨ i = 1 ∨ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl | hi2345
    · rw [← hK_img0, mem_image] at hjK; obtain ⟨γ, hγ, rfl⟩ := hjK
      rw [hf₀_eq γ hγ]; exact hR01_sub hγ
    · rw [← hK_img1, mem_image] at hjK; obtain ⟨γ, hγ, rfl⟩ := hjK
      rw [hf₁_eq γ hγ]; exact hR01_sub hγ
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp (hK_img0.symm ▸ hjK)
      obtain ⟨a, b, _, hab_eq, hcov_ab⟩ := hpair_cover γ hγ
      have hf₀_cov : f₀ γ ∈ coveredCols M {γ} :=
        mem_coveredCols_iff.mpr ⟨0, by rw [hf₀_eq γ hγ]; simp⟩
      have ha4 := hcol_C₂rem_le4 a; have hb4 := hcol_C₂rem_le4 b
      have hsub_le := (card_le_card hcov_ab).trans (card_union_le _ _)
      have hca4 : (colColors M (f₀ γ) ∩ C₂rem).card = 4 := by
        rw [hab_eq, mem_insert, mem_singleton] at hf₀_cov
        rcases hf₀_cov with rfl | rfl <;> omega
      have hcol_eq : (colColors M (f₀ γ) ∩ C₂rem) =
          ({2, 3, 4, 5} : Finset (Fin 6)).image (fun r ↦ M r (f₀ γ)) := by
        refine Finset.eq_of_subset_of_card_le (hcol_sub (f₀ γ)) ?_
        have himg_le : (({2, 3, 4, 5} : Finset (Fin 6)).image (fun r ↦ M r (f₀ γ))).card ≤ 4 :=
          card_image_le.trans (by decide)
        omega
      have hM_in : M i (f₀ γ) ∈ colColors M (f₀ γ) ∩ C₂rem :=
        hcol_eq ▸ mem_image.mpr ⟨i, hi2345, rfl⟩
      exact (mem_sdiff.mp (mem_inter.mp hM_in).2).1
  obtain ⟨hc4_eq0, hK_iff, hrow_card⟩ :=
    c2_confined_row_cards hq hcard hM hc2_eq12 K hK_eq4 hK_filled
  exact ⟨hr01_eq4, hc2_eq12, hc4_eq0, hc3_eq, K, hK_eq4, hK_iff, hrow_card⟩

private lemma k2_d1_contradiction {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hodd : Odd q)
    (hM : IsProperCompleteMatrix M)
    (hr3 : ∀ i : Fin 6, rowCardOfFrq M 3 i = q - 4)
    (hhit : ∀ γ ∈ colorSetOfFrq M 3, ∀ a b : Fin 6, a ≠ b → 1 ≤ pairRowCard M a b →
      a ∈ rowSet M γ ∨ b ∈ rowSet M γ)
    (h01 : 1 ≤ pairRowCard M 0 1) (h23 : 1 ≤ pairRowCard M 2 3)
    (h45 : 1 ≤ pairRowCard M 4 5) : False := by
  let 𝒜 : Finset (Finset (Fin 6)) :=
    {{0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5},
     {1, 3, 5}, {1, 3, 4}, {1, 2, 5}, {1, 2, 4}}
  have h𝒜_sub : 𝒜 ⊆ univ.powersetCard 3 := by decide
  have h𝒜_zero : ∀ A ∈ univ.powersetCard 3, A ∉ 𝒜 → commonRowCard M A = 0 := by
    intro A hA hnot
    rw [commonRowCard_def, card_eq_zero]
    ext γ; simp only [mem_commonRowColors_iff_rowSet_eq, notMem_empty, iff_false]
    intro hrow
    have hA3 : A.card = 3 := (mem_powersetCard.mp hA).2
    have hγ3 : γ ∈ colorSetOfFrq M 3 := mem_colorSetOfFrq_iff.mpr (by rw [frq_def, hrow, hA3])
    have c01 := hhit γ hγ3 0 1 (by decide) h01
    have c23 := hhit γ hγ3 2 3 (by decide) h23
    have c45 := hhit γ hγ3 4 5 (by decide) h45
    rw [hrow] at c01 c23 c45
    rcases c01 with h0 | h1 <;> rcases c23 with h2 | h3 <;> rcases c45 with h4 | h5
    · rw [eq_triple_of_mem hA3 h0 h2 h4 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h0 h2 h5 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h0 h3 h4 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h0 h3 h5 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h1 h2 h4 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h1 h2 h5 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h1 h3 h4 (by decide)] at hnot; exact hnot (by decide)
    · rw [eq_triple_of_mem hA3 h1 h3 h5 (by decide)] at hnot; exact hnot (by decide)
  have hr3_filter : ∀ i : Fin 6,
      rowCardOfFrq M 3 i = ∑ A ∈ 𝒜.filter (fun A ↦ i ∈ A), commonRowCard M A := fun i ↦ by
    rw [rowCardOfFrq_eq_sum_powersetCard]
    refine (sum_subset (filter_subset_filter _ h𝒜_sub) fun A hA hnot ↦ ?_).symm
    rw [mem_filter] at hA hnot; exact h𝒜_zero A hA.1 (fun hmem ↦ hnot ⟨hmem, hA.2⟩)
  let a : Fin 4 → ℕ :=
    ![tripleRowCard M 0 2 4, tripleRowCard M 0 2 5, tripleRowCard M 0 3 4, tripleRowCard M 0 3 5]
  let b : Fin 4 → ℕ :=
    ![tripleRowCard M 1 3 5, tripleRowCard M 1 3 4, tripleRowCard M 1 2 5, tripleRowCard M 1 2 4]
  have hpair : ∀ m : Fin 4, (1 ≤ a m → b m ≤ 9) ∧ (1 ≤ b m → a m ≤ 9) := fun m ↦ by
    fin_cases m <;> exact ⟨fun h ↦ tripleRowCard_le_nine hM (by decide) h,
      fun h ↦ tripleRowCard_le_nine hM (by decide) h⟩
  have h4_eq : ∀ (i : Fin 6) (s0 s1 s2 s3 : Finset (Fin 6)),
      𝒜.filter (fun A ↦ i ∈ A) = {s0, s1, s2, s3} →
      s0 ∉ ({s1, s2, s3} : Finset _) → s1 ∉ ({s2, s3} : Finset _) → s2 ≠ s3 →
      commonRowCard M s0 + commonRowCard M s1 + commonRowCard M s2 + commonRowCard M s3 =
        q - 4 := fun i s0 s1 s2 s3 hTs h01' h12' h23' ↦ by
    have h := (hr3 i).symm.trans (hr3_filter i)
    rw [hTs, sum_insert h01', sum_insert h12', sum_pair h23'] at h; omega
  have h0_eq : a 0 + a 1 + a 2 + a 3 = q - 4 := by
    simpa [a, tripleRowCard_def] using h4_eq 0 {0, 2, 4} {0, 2, 5} {0, 3, 4} {0, 3, 5}
      (by decide) (by decide) (by decide) (by decide)
  have h1_eq : b 0 + b 1 + b 2 + b 3 = q - 4 := by
    simpa [b, tripleRowCard_def] using h4_eq 1 {1, 3, 5} {1, 3, 4} {1, 2, 5} {1, 2, 4}
      (by decide) (by decide) (by decide) (by decide)
  have h2_eq : a 0 + a 1 + b 2 + b 3 = q - 4 := by
    simpa [a, b, tripleRowCard_def] using h4_eq 2 {0, 2, 4} {0, 2, 5} {1, 2, 5} {1, 2, 4}
      (by decide) (by decide) (by decide) (by decide)
  have h3_eq : a 2 + a 3 + b 0 + b 1 = q - 4 := by
    simpa [a, b, tripleRowCard_def] using h4_eq 3 {0, 3, 4} {0, 3, 5} {1, 3, 5} {1, 3, 4}
      (by decide) (by decide) (by decide) (by decide)
  have h4_eq' : a 0 + a 2 + b 1 + b 3 = q - 4 := by
    simpa [a, b, tripleRowCard_def] using h4_eq 4 {0, 2, 4} {0, 3, 4} {1, 3, 4} {1, 2, 4}
      (by decide) (by decide) (by decide) (by decide)
  have h5_eq : a 1 + a 3 + b 0 + b 2 = q - 4 := by
    simpa [a, b, tripleRowCard_def] using h4_eq 5 {0, 2, 5} {0, 3, 5} {1, 3, 5} {1, 2, 5}
      (by decide) (by decide) (by decide) (by decide)
  exact no_3K2_solution hq hodd a b hpair h0_eq h1_eq h2_eq h3_eq h4_eq' h5_eq

private lemma k2_d2_contradiction {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hM : IsProperCompleteMatrix M)
    (hr3 : ∀ i : Fin 6, rowCardOfFrq M 3 i = q - 4)
    (hhit : ∀ γ ∈ colorSetOfFrq M 3, ∀ a b : Fin 6, a ≠ b → 1 ≤ pairRowCard M a b →
      a ∈ rowSet M γ ∨ b ∈ rowSet M γ)
    (h01 : 1 ≤ pairRowCard M 0 1) (h23 : 1 ≤ pairRowCard M 2 3)
    (h34 : 1 ≤ pairRowCard M 3 4) (h45 : 1 ≤ pairRowCard M 4 5)
    (h52 : 1 ≤ pairRowCard M 5 2) : False := by
  let ℬ : Finset (Finset (Fin 6)) := {{0, 2, 4}, {0, 3, 5}, {1, 2, 4}, {1, 3, 5}}
  have hℬ_sub : ℬ ⊆ univ.powersetCard 3 := by decide
  have hℬ_zero : ∀ A ∈ univ.powersetCard 3, A ∉ ℬ → commonRowCard M A = 0 := by
    intro A hA hnot
    rw [commonRowCard_def, card_eq_zero]
    ext γ; simp only [mem_commonRowColors_iff_rowSet_eq, notMem_empty, iff_false]
    intro hrow
    have hA3 : A.card = 3 := (mem_powersetCard.mp hA).2
    have hγ3 : γ ∈ colorSetOfFrq M 3 := mem_colorSetOfFrq_iff.mpr (by rw [frq_def, hrow, hA3])
    have c01 := hhit γ hγ3 0 1 (by decide) h01
    have c23 := hhit γ hγ3 2 3 (by decide) h23
    have c34 := hhit γ hγ3 3 4 (by decide) h34
    have c45 := hhit γ hγ3 4 5 (by decide) h45
    have c52 := hhit γ hγ3 5 2 (by decide) h52
    rw [hrow] at c01 c23 c34 c45 c52
    rcases c23 with h2 | h3 <;> rcases c45 with h4 | h5
    · rcases c01 with h0 | h1
      · rw [eq_triple_of_mem hA3 h0 h2 h4 (by decide)] at hnot; exact hnot (by decide)
      · rw [eq_triple_of_mem hA3 h1 h2 h4 (by decide)] at hnot; exact hnot (by decide)
    · rcases c34 with h3 | h4 <;> rcases c01 with h0 | h1 <;>
        first | exact four_mem_card_three_false hA3 h0 h2 h3 h5 (by decide)
              | exact four_mem_card_three_false hA3 h1 h2 h3 h5 (by decide)
              | exact four_mem_card_three_false hA3 h0 h2 h4 h5 (by decide)
              | exact four_mem_card_three_false hA3 h1 h2 h4 h5 (by decide)
    · rcases c52 with h5 | h2 <;> rcases c01 with h0 | h1 <;>
        first | exact four_mem_card_three_false hA3 h0 h3 h4 h5 (by decide)
              | exact four_mem_card_three_false hA3 h1 h3 h4 h5 (by decide)
              | exact four_mem_card_three_false hA3 h0 h2 h3 h4 (by decide)
              | exact four_mem_card_three_false hA3 h1 h2 h3 h4 (by decide)
    · rcases c01 with h0 | h1
      · rw [eq_triple_of_mem hA3 h0 h3 h5 (by decide)] at hnot; exact hnot (by decide)
      · rw [eq_triple_of_mem hA3 h1 h3 h5 (by decide)] at hnot; exact hnot (by decide)
  have hr3_filter : ∀ i : Fin 6,
      rowCardOfFrq M 3 i = ∑ A ∈ ℬ.filter (fun A ↦ i ∈ A), commonRowCard M A := fun i ↦ by
    rw [rowCardOfFrq_eq_sum_powersetCard]
    refine (sum_subset (filter_subset_filter _ hℬ_sub) fun A hA hnot ↦ ?_).symm
    rw [mem_filter] at hA hnot; exact hℬ_zero A hA.1 (fun hmem ↦ hnot ⟨hmem, hA.2⟩)
  have hr_eq : ∀ (i : Fin 6) (s0 s1 : Finset (Fin 6)),
      ℬ.filter (fun A ↦ i ∈ A) = {s0, s1} → s0 ≠ s1 →
      commonRowCard M s0 + commonRowCard M s1 = q - 4 := fun i s0 s1 hT hs ↦ by
    have h := (hr3 i).symm.trans (hr3_filter i)
    rw [hT, sum_pair hs] at h; omega
  have h0_eq : tripleRowCard M 0 2 4 + tripleRowCard M 0 3 5 = q - 4 := by
    simpa [tripleRowCard_def] using hr_eq 0 {0, 2, 4} {0, 3, 5} (by decide) (by decide)
  have h1_eq : tripleRowCard M 1 2 4 + tripleRowCard M 1 3 5 = q - 4 := by
    simpa [tripleRowCard_def] using hr_eq 1 {1, 2, 4} {1, 3, 5} (by decide) (by decide)
  have h2_eq : tripleRowCard M 0 2 4 + tripleRowCard M 1 2 4 = q - 4 := by
    simpa [tripleRowCard_def] using hr_eq 2 {0, 2, 4} {1, 2, 4} (by decide) (by decide)
  have h9_u : 1 ≤ tripleRowCard M 0 2 4 → tripleRowCard M 1 3 5 ≤ 9 :=
    tripleRowCard_le_nine hM (by decide)
  have h9_v : 1 ≤ tripleRowCard M 0 3 5 → tripleRowCard M 1 2 4 ≤ 9 :=
    tripleRowCard_le_nine hM (by decide)
  omega

/-- Claim 8 (`\label{noK2}`): for odd `q ≥ 41`, `|C| = 2q + 4`, and `M ∈ M(6, q, C)`, the
auxiliary graph `auxGraph M` has no `K_2` connected component. -/
theorem not_hasK2Component_auxGraph {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q) (hodd : Odd q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    ¬ HasK2Component (auxGraph M) := by
  rintro ⟨ρ, h01_adj, hcut_adj⟩
  let M' : Matrix (Fin 6) (Fin q) C := reindexMatrix M ρ 1
  have hM' : IsProperCompleteMatrix M' := hM.reindex ρ 1
  classical
  have h01 : 1 ≤ pairRowCard M' 0 1 := by
    have hadj : (auxGraph M').Adj 0 1 := by rw [auxGraph_reindexMatrix, comap_adj]; exact h01_adj
    exact ((auxGraph_adj M' 0 1).mp hadj).2
  have hcut : ∀ i k : Fin 6, i.val < 2 → 2 ≤ k.val → pairRowCard M' i k = 0 := fun i k hi hk ↦ by
    have hne : i ≠ k := fun h ↦ by subst h; omega
    have hnot : ¬ (auxGraph M').Adj i k := by
      rw [auxGraph_reindexMatrix, comap_adj]; exact hcut_adj i hi k hk
    rw [auxGraph_adj] at hnot; push Not at hnot; have := hnot hne; omega
  obtain ⟨_, _, _, _, K, _, hK_iff, hrow_card⟩ := k2_canonical_structure hq hcard hM' h01 hcut
  have hdeg_le2 : ∀ u : Fin 6, (auxGraph M').degree u ≤ 2 :=
    fun u ↦ max_degree_auxGraph_le_two hq hcard hM' u
  have hdeg_ge1 : ∀ u : Fin 6, 1 ≤ (auxGraph M').degree u := fun u ↦ by
    have h4 := (hrow_card u).1
    have hle := rowCardOfFrq_two_le_mul_degree (s := 4) (by omega) (by omega) hcard hM' u
    omega
  have hN_sub : ∀ u ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
      (auxGraph M').neighborFinset u ⊆ ({2, 3, 4, 5} : Finset (Fin 6)).erase u := fun u hu w hw ↦ by
    rw [mem_neighborFinset, auxGraph_adj] at hw
    have hu2 : 2 ≤ u.val := by fin_cases u <;> simp at hu ⊢
    have hw2 : 2 ≤ w.val := by
      by_contra hlt; have hz := hcut w u (by omega) hu2; rw [pairRowCard_comm] at hz; omega
    have hw_mem : w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by fin_cases w <;> simp at hw2 ⊢
    exact mem_erase.mpr ⟨hw.1.symm, hw_mem⟩
  have hreindex_props : ∀ (ρ' : Equiv.Perm (Fin 6)),
      (∀ i : Fin 6, rowCardOfFrq (reindexMatrix M' ρ' 1) 3 i = q - 4) ∧
      (∀ γ ∈ colorSetOfFrq (reindexMatrix M' ρ' 1) 3, ∀ a b : Fin 6, a ≠ b →
        1 ≤ pairRowCard (reindexMatrix M' ρ' 1) a b →
        a ∈ rowSet (reindexMatrix M' ρ' 1) γ ∨ b ∈ rowSet (reindexMatrix M' ρ' 1) γ) := by
    intro ρ'
    let M'' := reindexMatrix M' ρ' 1
    have hK'' : ∀ i : Fin 6, ∀ j : Fin q, M'' i j ∈ colorSetOfFrq M'' 2 ↔ j ∈ K := fun i j ↦ by
      rw [colorSetOfFrq_reindexMatrix]
      simpa [M'', reindexMatrix_apply] using hK_iff (ρ' i) j
    exact ⟨fun i ↦ by rw [rowCardOfFrq_reindexMatrix]; exact (hrow_card (ρ' i)).2,
      triple_hits_of_c2_confined (hM'.reindex ρ' 1) K hK''⟩
  have hadj_of_N : ∀ {x y : Fin 6}, y ∈ (auxGraph M').neighborFinset x →
      1 ≤ pairRowCard M' x y := fun hy ↦ by
    rw [mem_neighborFinset, auxGraph_adj] at hy; exact hy.2
  by_cases hdeg1 : ∃ u ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (auxGraph M').degree u = 1
  · obtain ⟨u, hu, hu1⟩ := hdeg1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
      (by rw [card_neighborFinset_eq_degree, hu1] : ((auxGraph M').neighborFinset u).card = 1)
    have hv_er := hN_sub u hu (hv ▸ mem_singleton_self v)
    have huv : u ≠ v := (mem_erase.mp hv_er).1.symm
    have hv_mem : v ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := (mem_erase.mp hv_er).2
    have hpair_uv : pairRowCard M' u v = 4 := by
      have hsum := rowCardOfFrq_two_eq_sum M' u
      have hsub_u : {v} ⊆ univ.erase u := fun x hx ↦
        mem_erase.mpr ⟨by rw [mem_singleton.mp hx]; exact huv.symm, mem_univ x⟩
      have heq_sum : ∑ k ∈ univ.erase u, pairRowCard M' u k = pairRowCard M' u v := by
        rw [← sum_singleton (f := pairRowCard M' u) v]
        refine (sum_subset hsub_u fun k hk hnot ↦ ?_).symm
        by_contra hne0
        have hkN : k ∈ (auxGraph M').neighborFinset u := by
          rw [mem_neighborFinset, auxGraph_adj]
          exact ⟨(mem_erase.mp hk).1.symm, Nat.pos_of_ne_zero hne0⟩
        rw [hv] at hkN; exact hnot hkN
      have h4 := (hrow_card u).1; rw [hsum, heq_sum] at h4; exact h4
    have hNv_eq : (auxGraph M').neighborFinset v = {u} := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
        (by rw [card_singleton, card_neighborFinset_eq_degree]; exact hdeg_ge1 v)
      rw [mem_neighborFinset, auxGraph_adj] at hw; by_contra hw_ne
      have hw_u : w ≠ u := fun h ↦ hw_ne (by simp [h])
      have hsum := rowCardOfFrq_two_eq_sum M' v
      have hpair_sub : ({u, w} : Finset (Fin 6)) ⊆ univ.erase v := fun x hx ↦ by
        rcases mem_insert.mp hx with hx_eq | hx_eq
        · rw [hx_eq]; exact mem_erase.mpr ⟨huv, mem_univ u⟩
        · rw [mem_singleton.mp hx_eq]; exact mem_erase.mpr ⟨hw.1.symm, mem_univ w⟩
      have hle_sum : pairRowCard M' v u + pairRowCard M' v w ≤
          ∑ k ∈ univ.erase v, pairRowCard M' v k := calc
        pairRowCard M' v u + pairRowCard M' v w
            = ∑ k ∈ ({u, w} : Finset (Fin 6)), pairRowCard M' v k := (sum_pair hw_u.symm).symm
        _ ≤ ∑ k ∈ univ.erase v, pairRowCard M' v k :=
              sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ ↦ Nat.zero_le _)
      rw [← hsum, (hrow_card v).1, pairRowCard_comm M' v u, hpair_uv] at hle_sum; omega
    let W : Finset (Fin 6) := ({2, 3, 4, 5} : Finset (Fin 6)) \ {u, v}
    have hW_card : W.card = 2 := by
      have hsub_uv : ({u, v} : Finset (Fin 6)) ⊆ {2, 3, 4, 5} := fun x hx ↦ by
        rcases mem_insert.mp hx with hx_eq | hx_eq
        · rw [hx_eq]; exact hu
        · rw [mem_singleton.mp hx_eq]; exact hv_mem
      rw [card_sdiff_of_subset hsub_uv,
        (by decide : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4), card_pair huv]
    obtain ⟨w₁, w₂, hw12, hW_eq⟩ := Finset.card_eq_two.mp hW_card
    have hne_W : ∀ w ∈ W, w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) ∧ w ≠ u ∧ w ≠ v := fun w hw ↦
      ⟨(mem_sdiff.mp hw).1, fun h ↦ (mem_sdiff.mp hw).2 (by simp [h]),
        fun h ↦ (mem_sdiff.mp hw).2 (by simp [h])⟩
    obtain ⟨hw1_mem, hw1_ne_u, hw1_ne_v⟩ := hne_W w₁ (hW_eq ▸ mem_insert_self w₁ {w₂})
    obtain ⟨hw2_mem, hw2_ne_u, hw2_ne_v⟩ :=
      hne_W w₂ (hW_eq ▸ mem_insert_of_mem (mem_singleton_self w₂))
    have hpair_w : 1 ≤ pairRowCard M' w₁ w₂ := by
      have hsub_w : (auxGraph M').neighborFinset w₁ ⊆ {w₂} := fun x hx ↦ by
        have hx_er := hN_sub w₁ hw1_mem hx
        have hx_ne : x ≠ w₁ := (mem_erase.mp hx_er).1
        have hx_ne_u : x ≠ u := fun h ↦ hw1_ne_v <| by
          rw [← mem_singleton, ← hv, mem_neighborFinset]
          rw [h, mem_neighborFinset] at hx; exact hx.symm
        have hx_ne_v : x ≠ v := fun h ↦ hw1_ne_u <| by
          rw [← mem_singleton, ← hNv_eq, mem_neighborFinset]
          rw [h, mem_neighborFinset] at hx; exact hx.symm
        have hxW : x ∈ W := mem_sdiff.mpr ⟨(mem_erase.mp hx_er).2, by simp [hx_ne_u, hx_ne_v]⟩
        rw [hW_eq, mem_insert, mem_singleton] at hxW
        rcases hxW with rfl | rfl
        · exact absurd rfl hx_ne
        · exact mem_singleton_self x
      have hcard1 : ((auxGraph M').neighborFinset w₁).card = 1 := by
        have hle := (card_le_card hsub_w).trans_eq (card_singleton w₂)
        rw [card_neighborFinset_eq_degree] at hle ⊢; have := hdeg_ge1 w₁; omega
      have heq := Finset.eq_of_subset_of_card_le hsub_w (by rw [card_singleton, hcard1])
      exact hadj_of_N (heq ▸ mem_singleton_self w₂)
    have hne_01 : ∀ x ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (0 : Fin 6) ≠ x ∧ (1 : Fin 6) ≠ x :=
      fun x hx ↦ by fin_cases x <;> simp at hx <;> decide
    obtain ⟨ρ', hρ0, hρ1, hρ2, hρ3, hρ4, hρ5⟩ := perm_of_six_tuple 0 1 u v w₁ w₂
      (by decide) (hne_01 u hu).1 (hne_01 v hv_mem).1
      (hne_01 w₁ hw1_mem).1 (hne_01 w₂ hw2_mem).1
      (hne_01 u hu).2 (hne_01 v hv_mem).2 (hne_01 w₁ hw1_mem).2 (hne_01 w₂ hw2_mem).2
      huv hw1_ne_u.symm hw2_ne_u.symm hw1_ne_v.symm hw2_ne_v.symm hw12
    obtain ⟨hr3'', hhit''⟩ := hreindex_props ρ'
    exact k2_d1_contradiction hq hodd (hM'.reindex ρ' 1) hr3'' hhit''
      (by rw [pairRowCard_reindexMatrix, hρ0, hρ1]; exact h01)
      (by rw [pairRowCard_reindexMatrix, hρ2, hρ3]; omega)
      (by rw [pairRowCard_reindexMatrix, hρ4, hρ5]; exact hpair_w)
  · push Not at hdeg1
    have hdeg2 : ∀ u ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (auxGraph M').degree u = 2 := fun u hu ↦ by
      have := hdeg_le2 u; have := hdeg_ge1 u; have := hdeg1 u hu; omega
    have hN2_sub : (auxGraph M').neighborFinset 2 ⊆ {3, 4, 5} := by
      have h := hN_sub 2 (by simp)
      rwa [show ({2, 3, 4, 5} : Finset (Fin 6)).erase 2 = {3, 4, 5} by decide] at h
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by
      rw [card_sdiff_of_subset hN2_sub, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3),
        card_neighborFinset_eq_degree, hdeg2 2 (by simp)])
    have hc_in : c ∈ ({3, 4, 5} : Finset (Fin 6)) \ (auxGraph M').neighborFinset 2 :=
      hc ▸ mem_singleton_self c
    have hc_mem : c ∈ ({3, 4, 5} : Finset (Fin 6)) := (mem_sdiff.mp hc_in).1
    have hc_not_N2 : c ∉ (auxGraph M').neighborFinset 2 := (mem_sdiff.mp hc_in).2
    have hN2_eq : (auxGraph M').neighborFinset 2 = ({3, 4, 5} : Finset (Fin 6)).erase c :=
      Finset.eq_of_subset_of_card_le
        (fun w hw ↦ mem_erase.mpr ⟨fun hwc ↦ hc_not_N2 (hwc ▸ hw), hN2_sub hw⟩)
        (by rw [card_erase_of_mem hc_mem, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3),
          card_neighborFinset_eq_degree, hdeg2 2 (by simp)])
    obtain ⟨b, d, hbd, hbd_eq⟩ := Finset.card_eq_two.mp
      (by rw [card_erase_of_mem hc_mem]; decide)
    obtain ⟨hbc, hb_mem⟩ := mem_erase.mp (hbd_eq ▸ mem_insert_self b {d})
    obtain ⟨hdc, hd_mem⟩ := mem_erase.mp (hbd_eq ▸ mem_insert_of_mem (mem_singleton_self d))
    have hc_mem25 : c ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by fin_cases c <;> simp at hc_mem ⊢
    have hNc_sub : (auxGraph M').neighborFinset c ⊆ ({3, 4, 5} : Finset (Fin 6)).erase c := by
      intro w hw
      have hw_er := hN_sub c hc_mem25 hw
      have hw_ne2 : w ≠ 2 := fun h ↦
        hc_not_N2 (by rw [mem_neighborFinset] at hw ⊢; exact (h ▸ hw).symm)
      have hw_25 : w ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := (mem_erase.mp hw_er).2
      rw [show ({2, 3, 4, 5} : Finset (Fin 6)) = insert 2 {3, 4, 5} by decide, mem_insert] at hw_25
      exact mem_erase.mpr ⟨(mem_erase.mp hw_er).1, hw_25.resolve_left hw_ne2⟩
    have hNc_eq : (auxGraph M').neighborFinset c = {b, d} := by
      rw [← hbd_eq]
      refine Finset.eq_of_subset_of_card_le hNc_sub ?_
      rw [card_erase_of_mem hc_mem, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3),
        card_neighborFinset_eq_degree, hdeg2 c hc_mem25]
    have h2b : 1 ≤ pairRowCard M' 2 b := hadj_of_N (by rw [hN2_eq, hbd_eq]; simp)
    have h2d : 1 ≤ pairRowCard M' 2 d := hadj_of_N (by rw [hN2_eq, hbd_eq]; simp)
    have hcb : 1 ≤ pairRowCard M' c b := hadj_of_N (by rw [hNc_eq]; simp)
    have hcd : 1 ≤ pairRowCard M' c d := hadj_of_N (by rw [hNc_eq]; simp)
    have hne_01 : ∀ x ∈ ({3, 4, 5} : Finset (Fin 6)), (0 : Fin 6) ≠ x ∧ (1 : Fin 6) ≠ x ∧
        (2 : Fin 6) ≠ x := fun x hx ↦ by fin_cases x <;> simp at hx <;> decide
    obtain ⟨ρ', hρ0, hρ1, hρ2, hρ3, hρ4, hρ5⟩ := perm_of_six_tuple 0 1 2 b c d
      (by decide) (by decide) (hne_01 b hb_mem).1 (hne_01 c hc_mem).1 (hne_01 d hd_mem).1
      (by decide) (hne_01 b hb_mem).2.1 (hne_01 c hc_mem).2.1 (hne_01 d hd_mem).2.1
      (hne_01 b hb_mem).2.2 (hne_01 c hc_mem).2.2 (hne_01 d hd_mem).2.2
      hbc hbd hdc.symm
    obtain ⟨hr3'', hhit''⟩ := hreindex_props ρ'
    exact k2_d2_contradiction hq (hM'.reindex ρ' 1) hr3'' hhit''
      (by rw [pairRowCard_reindexMatrix, hρ0, hρ1]; exact h01)
      (by rw [pairRowCard_reindexMatrix, hρ2, hρ3]; exact h2b)
      (by rw [pairRowCard_reindexMatrix, hρ3, hρ4, pairRowCard_comm]; exact hcb)
      (by rw [pairRowCard_reindexMatrix, hρ4, hρ5]; exact hcd)
      (by rw [pairRowCard_reindexMatrix, hρ5, hρ2, pairRowCard_comm]; exact h2d)

end ClaimEight

section ClaimNine

/-- Claim 9 (`\label{noK3}`): for `q ≥ 41`, `|C| = 2q + 4`, and `M ∈ M(6, q, C)`, the
auxiliary graph `auxGraph M` has no `K_3` connected component. -/
theorem not_hasK3Component_auxGraph {q : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : Matrix (Fin 6) (Fin q) C} (hq : 41 ≤ q)
    (hcard : Fintype.card C = 2 * q + 4) (hM : IsProperCompleteMatrix M) :
    ¬ HasK3Component (auxGraph M) := by
  rintro ⟨ρ, h01_adj, h02_adj, h12_adj, hcut_adj⟩
  let M' : Matrix (Fin 6) (Fin q) C := reindexMatrix M ρ 1
  have hM' : IsProperCompleteMatrix M' := hM.reindex ρ 1
  classical
  have hadj_of : ∀ {a b : Fin 6}, (auxGraph M).Adj (ρ a) (ρ b) → 1 ≤ pairRowCard M' a b :=
    fun {a b} hab ↦ ((auxGraph_adj M' a b).mp (by rwa [auxGraph_reindexMatrix, comap_adj])).2
  have h01 : 1 ≤ pairRowCard M' 0 1 := hadj_of h01_adj
  have h02 : 1 ≤ pairRowCard M' 0 2 := hadj_of h02_adj
  have h12 : 1 ≤ pairRowCard M' 1 2 := hadj_of h12_adj
  have hcut : ∀ i k : Fin 6, i.val < 3 → 3 ≤ k.val → pairRowCard M' i k = 0 := fun i k hi hk ↦ by
    have hne : i ≠ k := fun h ↦ by subst h; omega
    have hnot : ¬ (auxGraph M').Adj i k := by
      rw [auxGraph_reindexMatrix, comap_adj]; exact hcut_adj i hi k hk
    rw [auxGraph_adj] at hnot; push Not at hnot; have := hnot hne; omega
  let 𝒫₀ : Finset (Finset (Fin 6)) := {{0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}}
  have h𝒫₀_sub : 𝒫₀ ⊆ univ.powersetCard 2 := by decide
  have h𝒫₀_zero : ∀ A ∈ univ.powersetCard 2, A ∉ 𝒫₀ → commonRowCard M' A = 0 := by
    intro A hA hnot
    obtain ⟨i, hiA, k, hkA, hi3, hk3⟩ :=
      (by revert A hA hnot; decide : ∃ i ∈ A, ∃ k ∈ A, i.val < 3 ∧ 3 ≤ k.val)
    have hik : i ≠ k := fun h ↦ by subst h; omega
    have hA_eq : A = {i, k} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> first | exact hiA | exact hkA)
      (by rw [(mem_powersetCard.mp hA).2, card_pair hik])).symm
    rw [hA_eq, ← pairRowCard_def]; exact hcut i k hi3 hk3
  have hc2_sum : cardColorSetOfFrq M' 2 =
      (pairRowCard M' 0 1 + pairRowCard M' 0 2 + pairRowCard M' 1 2) +
      (pairRowCard M' 3 4 + pairRowCard M' 3 5 + pairRowCard M' 4 5) := by
    rw [cardColorSetOfFrq_eq_sum_powersetCard,
      (sum_subset h𝒫₀_sub fun A hA hnot ↦ h𝒫₀_zero A hA hnot).symm,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [pairRowCard_def]; omega
  have hc2_ge12 := three_mul_le_cardColorSetOfFrq_two (s := 4) (by omega) (by omega) hcard hM'
  have hle4 : ∀ i k : Fin 6, i ≠ k → pairRowCard M' i k ≤ 4 := fun i k hik ↦ by
    have h := pairRowCard_le_eight_sub (s := 4) (by omega) (by omega) hcard hM' hik; omega
  have hr01_le := hle4 0 1 (by decide)
  have hr02_le := hle4 0 2 (by decide)
  have hr12_le := hle4 1 2 (by decide)
  by_cases h345_zero : pairRowCard M' 3 4 + pairRowCard M' 3 5 + pairRowCard M' 4 5 = 0
  · have hc2_eq12 : cardColorSetOfFrq M' 2 = 12 := by omega
    have hr02_eq4 : pairRowCard M' 0 2 = 4 := by omega
    have hr12_eq4 : pairRowCard M' 1 2 = 4 := by omega
    have hc4_le := cardColorSetGeFrq_four_le (s := 4) (by omega) (by omega) hcard hM'
    have hc4_eq0 : cardColorSetGeFrq M' 4 = 0 := by omega
    have h02_ge3 : commonRowGeThreeCard M' 0 2 = 0 := by
      have := pairRowCard_add_commonRowGeThreeCard_le (s := 4) (by omega) (by omega) hcard hM'
        (by decide : (0 : Fin 6) ≠ 2) h02; omega
    have h12_ge3 : commonRowGeThreeCard M' 1 2 = 0 := by
      have := pairRowCard_add_commonRowGeThreeCard_le (s := 4) (by omega) (by omega) hcard hM'
        (by decide : (1 : Fin 6) ≠ 2) h12; omega
    have hr3_sub : rowColorsOfFrq M' 3 2 ⊆ starRowColors M' {2, 3, 4, 5} := by
      intro γ hγ
      obtain ⟨hfrq3, hrow2⟩ := mem_rowColorsOfFrq_iff.mp hγ
      refine mem_starRowColors_iff.mpr ⟨by omega, fun r hr ↦ ?_⟩
      have hnot0 : (0 : Fin 6) ∉ rowSet M' γ := fun h0 ↦ by
        have hpos := card_pos.mpr ⟨γ, mem_commonRowGeThree_iff.mpr
          ⟨by omega, mem_rowColors_iff.mpr (mem_rowSet_iff.mp h0), hrow2⟩⟩
        rw [← commonRowGeThreeCard_def] at hpos; omega
      have hnot1 : (1 : Fin 6) ∉ rowSet M' γ := fun h1 ↦ by
        have hpos := card_pos.mpr ⟨γ, mem_commonRowGeThree_iff.mpr
          ⟨by omega, mem_rowColors_iff.mpr (mem_rowSet_iff.mp h1), hrow2⟩⟩
        rw [← commonRowGeThreeCard_def] at hpos; omega
      have hr0 : r ≠ 0 := fun h ↦ hnot0 (h ▸ hr)
      have hr1 : r ≠ 1 := fun h ↦ hnot1 (h ▸ hr)
      fin_cases r <;> first | exact absurd rfl hr0 | exact absurd rfl hr1 | decide
    have hstar_le8 : starRowCard M' {2, 3, 4, 5} ≤ 8 := by
      have h := starRowCard_le_two_mul_card hM' (by decide : (0 : Fin 6) ≠ 1) h01
        (B := {2, 3, 4, 5}) (by decide) (by decide) (by decide) (by decide)
      rw [(by decide : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4)] at h; omega
    have hr3_le8 : rowCardOfFrq M' 3 2 ≤ 8 := by
      rw [rowCardOfFrq_def]
      exact (card_le_card hr3_sub).trans (by rw [← starRowCard_def]; exact hstar_le8)
    have hr3_eq_ge3 : rowCardOfFrq M' 3 2 = rowCardGeFrq M' 3 2 :=
      rowCardOfFrq_three_eq_ge M' hc4_eq0 2
    have hr2_le8 : rowCardOfFrq M' 2 2 ≤ 8 := by
      rw [rowCardOfFrq_two_eq_sum]
      have heq : ∑ k ∈ univ.erase (2 : Fin 6), pairRowCard M' 2 k =
          ∑ k ∈ ({0, 1} : Finset (Fin 6)), pairRowCard M' 2 k := by
        refine (sum_subset (by decide : ({0, 1} : Finset (Fin 6)) ⊆ univ.erase 2)
          fun k hk hnot ↦ ?_).symm
        have hk3 : 3 ≤ k.val := by fin_cases k <;> simp at hk hnot ⊢
        exact hcut 2 k (by decide) hk3
      rw [heq, sum_pair (by decide), pairRowCard_comm M' 2 0, pairRowCard_comm M' 2 1]; omega
    have hq_eq := rowCardOfFrq_two_add_geThree_eq hM'
      (cardColorSetOfFrq_one_eq_zero (s := 4) (by omega) (by omega) hcard hM') 2
    omega
  · have hex35 : ∃ a ∈ ({3, 4, 5} : Finset (Fin 6)), ∃ b ∈ ({3, 4, 5} : Finset (Fin 6)),
        a ≠ b ∧ 1 ≤ pairRowCard M' a b := by
      by_cases h34 : 1 ≤ pairRowCard M' 3 4
      · exact ⟨3, by simp, 4, by simp, by decide, h34⟩
      by_cases h35 : 1 ≤ pairRowCard M' 3 5
      · exact ⟨3, by simp, 5, by simp, by decide, h35⟩
      exact ⟨4, by simp, 5, by simp, by decide, by omega⟩
    obtain ⟨a, ha35, b, hb35, hab, hpos_ab⟩ := hex35
    let S₀ : Finset C :=
      commonRowColors M' {0, 1} ∪ commonRowColors M' {0, 2} ∪ commonRowColors M' {1, 2}
    let S₃ : Finset C :=
      commonRowColors M' {3, 4} ∪ commonRowColors M' {3, 5} ∪ commonRowColors M' {4, 5}
    have hdisj_crc : ∀ {A B : Finset (Fin 6)}, A ≠ B →
        Disjoint (commonRowColors M' A) (commonRowColors M' B) := fun {A B} hAB ↦
      Finset.disjoint_left.mpr fun γ hA hB ↦ hAB
        ((mem_commonRowColors_iff_rowSet_eq.mp hA).symm.trans
          (mem_commonRowColors_iff_rowSet_eq.mp hB))
    have hS₀_card : S₀.card = pairRowCard M' 0 1 + pairRowCard M' 0 2 + pairRowCard M' 1 2 := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_crc (by decide),
        hdisj_crc (by decide)⟩), card_union_of_disjoint (hdisj_crc (by decide)),
        ← commonRowCard_def, ← commonRowCard_def, ← commonRowCard_def,
        pairRowCard_def, pairRowCard_def, pairRowCard_def]
    have hS₃_card : S₃.card = pairRowCard M' 3 4 + pairRowCard M' 3 5 + pairRowCard M' 4 5 := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_crc (by decide),
        hdisj_crc (by decide)⟩), card_union_of_disjoint (hdisj_crc (by decide)),
        ← commonRowCard_def, ← commonRowCard_def, ← commonRowCard_def,
        pairRowCard_def, pairRowCard_def, pairRowCard_def]
    have hS₀_star : S₀ ⊆ starRowColors M' {0, 1, 2} := fun γ hγ ↦ by
      simp only [S₀, mem_union, mem_commonRowColors_iff_rowSet_eq] at hγ
      rcases hγ with (h | h) | h <;> refine mem_starRowColors_iff.mpr ⟨?_, ?_⟩
      all_goals first | (rw [frq_def, h]; decide) | (rw [h]; decide)
    have hS₃_star : S₃ ⊆ starRowColors M' {3, 4, 5} := fun γ hγ ↦ by
      simp only [S₃, mem_union, mem_commonRowColors_iff_rowSet_eq] at hγ
      rcases hγ with (h | h) | h <;> refine mem_starRowColors_iff.mpr ⟨?_, ?_⟩
      all_goals first | (rw [frq_def, h]; decide) | (rw [h]; decide)
    have ha_not : a ∉ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases a <;> simp at ha35 ⊢
    have hb_not : b ∉ ({0, 1, 2} : Finset (Fin 6)) := by fin_cases b <;> simp at hb35 ⊢
    have hS₀_le6 : S₀.card ≤ 6 := by
      have hle := starRowCard_le_two_mul_card hM' hab hpos_ab
        (B := {0, 1, 2}) (by decide) (by decide) ha_not hb_not
      rw [(by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3)] at hle
      exact (card_le_card hS₀_star).trans (by rw [← starRowCard_def]; exact hle)
    have hS₃_le6 : S₃.card ≤ 6 := by
      have hle := starRowCard_le_two_mul_card hM' (by decide : (0 : Fin 6) ≠ 1) h01
        (B := {3, 4, 5}) (by decide) (by decide) (by decide) (by decide)
      rw [(by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3)] at hle
      exact (card_le_card hS₃_star).trans (by rw [← starRowCard_def]; exact hle)
    have hc2_eq12 : cardColorSetOfFrq M' 2 = 12 := by omega
    have hS₀_eq6 : S₀.card = 6 := by omega
    have hS₃_eq6 : S₃.card = 6 := by omega
    have hS₀_C2 : S₀ ⊆ colorSetOfFrq M' 2 := fun γ hγ ↦ by
      simp only [S₀, mem_union, mem_commonRowColors_iff_rowSet_eq] at hγ
      rcases hγ with (h | h) | h <;> exact mem_colorSetOfFrq_iff.mpr (by rw [frq_def, h]; decide)
    have hS₃_C2 : S₃ ⊆ colorSetOfFrq M' 2 := fun γ hγ ↦ by
      simp only [S₃, mem_union, mem_commonRowColors_iff_rowSet_eq] at hγ
      rcases hγ with (h | h) | h <;> exact mem_colorSetOfFrq_iff.mpr (by rw [frq_def, h]; decide)
    let K : Finset (Fin q) := coveredCols M' S₃
    let Q₃ : Finset (Fin 6 × Fin q) := univ.filter (fun x : Fin 6 × Fin q ↦ M' x.1 x.2 ∈ S₃)
    have hQ₃_card : Q₃.card = 12 := by rw [card_positions_eq_two_mul hM' hS₃_C2, hS₃_eq6]
    have hQ₃_sub : Q₃ ⊆ ({3, 4, 5} : Finset (Fin 6)) ×ˢ K := by
      rintro ⟨i, j⟩ hx
      have hM_S3 : M' i j ∈ S₃ := (mem_filter.mp hx).2
      have hi35 : i ∈ ({3, 4, 5} : Finset (Fin 6)) :=
        (mem_starRowColors_iff.mp (hS₃_star hM_S3)).2 (mem_rowSet_iff.mpr ⟨j, rfl⟩)
      exact mem_product.mpr ⟨hi35, mem_coveredCols_iff.mpr ⟨i, hM_S3⟩⟩
    have hK_ge4 : 4 ≤ K.card := by
      have hle := card_le_card hQ₃_sub
      rw [hQ₃_card, card_product, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3)] at hle
      omega
    have hK_filled0 : ∀ (i : Fin 6) (j : Fin q),
        i ∈ ({0, 1, 2} : Finset (Fin 6)) → j ∈ K → M' i j ∈ S₀ := by
      intro i j hi02 hjK
      obtain ⟨r, hr⟩ := mem_coveredCols_iff.mp hjK
      let β := M' r j
      let Kβ := coveredCols M' {β}
      have hKβ_card : Kβ.card = 2 := by
        rw [← coveredColsCard_def, coveredColsCard_singleton hM' β,
          mem_colorSetOfFrq_iff.mp (hS₃_C2 hr)]
      have hj_Kβ : j ∈ Kβ := mem_coveredCols_iff.mpr ⟨r, by simp [β]⟩
      let Iβ := (({0, 1, 2} : Finset (Fin 6)) ×ˢ Kβ).image (fun x ↦ M' x.1 x.2)
      have hS₀_sub_Iβ : S₀ ⊆ Iβ := fun α hα ↦ by
        have hα_row : rowSet M' α ⊆ {0, 1, 2} := (mem_starRowColors_iff.mp (hS₀_star hα)).2
        have hβ_row : rowSet M' β ⊆ {3, 4, 5} := (mem_starRowColors_iff.mp (hS₃_star hr)).2
        have hne_αβ : α ≠ β := fun h ↦ by
          obtain ⟨k, hk⟩ := card_pos.mp
            (by rw [← frq_def, mem_colorSetOfFrq_iff.mp (hS₀_C2 hα)]; decide :
              0 < (rowSet M' α).card)
          have hk02 := hα_row hk; have hk35 := hβ_row (h ▸ hk)
          fin_cases k <;> simp at hk02 hk35
        rcases hM'.good_pair hne_αβ with ⟨u, c₁, c₂, h₁, h₂⟩ | ⟨c, r₁, r₂, h₁, h₂⟩
        · have hu02 := hα_row (mem_rowSet_iff.mpr ⟨c₁, h₁⟩)
          have hu35 := hβ_row (mem_rowSet_iff.mpr ⟨c₂, h₂⟩)
          exfalso; fin_cases u <;> simp at hu02 hu35
        · have hr₁_02 := hα_row (mem_rowSet_iff.mpr ⟨c, h₁⟩)
          have hc_Kβ : c ∈ Kβ := mem_coveredCols_iff.mpr ⟨r₂, by simp [β, h₂]⟩
          exact mem_image.mpr ⟨(r₁, c), mem_product.mpr ⟨hr₁_02, hc_Kβ⟩, h₁⟩
      have hIβ_eq : Iβ = S₀ := (Finset.eq_of_subset_of_card_le hS₀_sub_Iβ (card_image_le.trans
        (by rw [card_product, hKβ_card,
          (by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3), hS₀_eq6]))).symm
      rw [← hIβ_eq]; exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi02, hj_Kβ⟩, rfl⟩
    let Q₀ : Finset (Fin 6 × Fin q) := univ.filter (fun x : Fin 6 × Fin q ↦ M' x.1 x.2 ∈ S₀)
    have hQ₀_card : Q₀.card = 12 := by rw [card_positions_eq_two_mul hM' hS₀_C2, hS₀_eq6]
    have hP₀_sub : ({0, 1, 2} : Finset (Fin 6)) ×ˢ K ⊆ Q₀ := fun ⟨i, j⟩ hx ↦ by
      rw [mem_product] at hx; exact mem_filter.mpr ⟨mem_univ _, hK_filled0 i j hx.1 hx.2⟩
    have hK_le4 : K.card ≤ 4 := by
      have hle := card_le_card hP₀_sub
      rw [hQ₀_card, card_product, (by decide : ({0, 1, 2} : Finset (Fin 6)).card = 3)] at hle
      omega
    have hK_eq4 : K.card = 4 := by omega
    have hP₃_eq : ({3, 4, 5} : Finset (Fin 6)) ×ˢ K = Q₃ :=
      (Finset.eq_of_subset_of_card_le hQ₃_sub (by
        rw [hQ₃_card, card_product, (by decide : ({3, 4, 5} : Finset (Fin 6)).card = 3),
          hK_eq4])).symm
    have hK_filled : ∀ (i : Fin 6) (j : Fin q), j ∈ K → M' i j ∈ colorSetOfFrq M' 2 := by
      intro i j hjK
      rcases (by fin_cases i <;> simp :
          i ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ i ∈ ({3, 4, 5} : Finset (Fin 6))) with hi02 | hi35
      · exact hS₀_C2 (hK_filled0 i j hi02 hjK)
      · have hx : (i, j) ∈ Q₃ := hP₃_eq ▸ mem_product.mpr ⟨hi35, hjK⟩
        exact hS₃_C2 (mem_filter.mp hx).2
    obtain ⟨_, hK_iff, hrow_card⟩ :=
      c2_confined_row_cards hq hcard hM' hc2_eq12 K hK_eq4 hK_filled
    have hr2_345 : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)),
        rowCardOfFrq M' 2 i = ∑ k ∈ ({3, 4, 5} : Finset (Fin 6)).erase i, pairRowCard M' i k :=
      fun i hi ↦ by
        rw [rowCardOfFrq_two_eq_sum]
        refine (sum_subset (fun k hk ↦ mem_erase.mpr ⟨(mem_erase.mp hk).1, mem_univ k⟩)
          fun k hk hnot ↦ ?_).symm
        have hk_lt : k.val < 3 := by
          have hk_not : k ∉ ({3, 4, 5} : Finset (Fin 6)) :=
            fun h ↦ hnot (mem_erase.mpr ⟨(mem_erase.mp hk).1, h⟩)
          fin_cases k <;> first | decide | exact absurd (by decide) hk_not
        have hi_ge : 3 ≤ i.val := by fin_cases i <;> simp at hi ⊢
        rw [pairRowCard_comm]; exact hcut k i hk_lt hi_ge
    have h3_sum : pairRowCard M' 3 4 + pairRowCard M' 3 5 = 4 := by
      have h := hr2_345 3 (by simp)
      rw [show ({3, 4, 5} : Finset (Fin 6)).erase 3 = {4, 5} by decide, sum_pair (by decide)] at h
      have := (hrow_card 3).1; omega
    have h4_sum : pairRowCard M' 3 4 + pairRowCard M' 4 5 = 4 := by
      have h := hr2_345 4 (by simp)
      rw [show ({3, 4, 5} : Finset (Fin 6)).erase 4 = {3, 5} by decide, sum_pair (by decide),
        pairRowCard_comm M' 4 3] at h
      have := (hrow_card 4).1; omega
    have h5_sum : pairRowCard M' 3 5 + pairRowCard M' 4 5 = 4 := by
      have h := hr2_345 5 (by simp)
      rw [show ({3, 4, 5} : Finset (Fin 6)).erase 5 = {3, 4} by decide, sum_pair (by decide),
        pairRowCard_comm M' 5 3, pairRowCard_comm M' 5 4] at h
      have := (hrow_card 5).1; omega
    obtain ⟨γ, hγ⟩ := (show (rowColorsOfFrq M' 3 0).Nonempty by
      rw [← card_pos, ← rowCardOfFrq_def, (hrow_card 0).2]; omega)
    have hγ_C3 : γ ∈ colorSetOfFrq M' 3 := rowColorsOfFrq_subset_colorSetOfFrq M' 3 0 hγ
    have hhit := triple_hits_of_c2_confined hM' K hK_iff γ hγ_C3
    have hrow3 : (rowSet M' γ).card = 3 := by
      rw [← frq_def, mem_colorSetOfFrq_iff.mp hγ_C3]
    have h2_of_tri : ∀ {u v w : Fin 6}, u ≠ v → u ≠ w → v ≠ w →
        (u ∈ rowSet M' γ ∨ v ∈ rowSet M' γ) → (u ∈ rowSet M' γ ∨ w ∈ rowSet M' γ) →
        (v ∈ rowSet M' γ ∨ w ∈ rowSet M' γ) →
        ∃ x ∈ ({u, v, w} : Finset (Fin 6)), ∃ y ∈ ({u, v, w} : Finset (Fin 6)),
          x ≠ y ∧ x ∈ rowSet M' γ ∧ y ∈ rowSet M' γ :=
      fun {u v w} huv huw hvw huvR huwR hvwR ↦ by
        by_cases hu : u ∈ rowSet M' γ
        · rcases hvwR with hv | hw
          · exact ⟨u, by simp, v, by simp, huv, hu, hv⟩
          · exact ⟨u, by simp, w, by simp, huw, hu, hw⟩
        · exact ⟨v, by simp, w, by simp, hvw, huvR.resolve_left hu, huwR.resolve_left hu⟩
    obtain ⟨x₁, hx1, x₂, hx2, hx12, hx1R, hx2R⟩ := h2_of_tri (by decide : (0 : Fin 6) ≠ 1)
      (by decide) (by decide) (hhit 0 1 (by decide) h01) (hhit 0 2 (by decide) h02)
      (hhit 1 2 (by decide) h12)
    obtain ⟨y₁, hy1, y₂, hy2, hy12, hy1R, hy2R⟩ := h2_of_tri (by decide : (3 : Fin 6) ≠ 4)
      (by decide) (by decide) (hhit 3 4 (by decide) (by omega)) (hhit 3 5 (by decide) (by omega))
      (hhit 4 5 (by decide) (by omega))
    have hdisj_xy : ∀ x ∈ ({0, 1, 2} : Finset (Fin 6)),
        ∀ y ∈ ({3, 4, 5} : Finset (Fin 6)), x ≠ y := fun x hx y hy heq ↦ by
      subst heq; fin_cases x <;> simp at hx hy
    have hc4 : ({x₁, x₂, y₁, y₂} : Finset (Fin 6)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hx12, hdisj_xy x₁ hx1 y₁ hy1, hdisj_xy x₁ hx1 y₂ hy2]),
        card_insert_of_notMem (by simp [hdisj_xy x₂ hx2 y₁ hy1, hdisj_xy x₂ hx2 y₂ hy2]),
        card_pair hy12]
    exact four_mem_card_three_false hrow3 hx1R hx2R hy1R hy2R hc4

end ClaimNine

end Papers.arxiv_2009_06955
