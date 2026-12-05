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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2009_06955.AuxiliaryBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Properties of Matrices in $\mathcal{M}(6, q, C)$ (Section 4)

This module formalizes Section 4 (`Properties of matrices in \mathcal{M}(6,q,C)`, Claims 1–6) of
Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*
(`arXiv:2009.06955`): the auxiliary graph `auxGraph M` on `Fin 6` (with `{i, k}` adjacent iff
`r(i, k) ≥ 1`), frequency and excess bounds for `|C| = 2q + s` (`7 ≤ q`, `1 ≤ s ≤ 7`), row-pair
and row-triple intersection bounds, the maximum-degree bound `Δ(G) ≥ 4 → q ≤ 40 - 5s`, and the
cubic-vertex lower bound `r(l, m, n) ≥ q + 3s - 24`.

## Main declarations

- **Auxiliary graph**: `auxGraph`, `auxGraph_adj`, `auxGraph_reindexMatrix`.
- **Claim 1 (`\label{+m}`)**: `cardColorSetOfFrq_one_eq_zero`,
  `cardColorSetOfFrq_eq_zero_of_seven_le`, `three_mul_le_cardColorSetOfFrq_two`,
  `cardColorSetGeFrq_three_le`, `sum_mul_cardColorSetOfFrq_three_six_le`, `minFrq_eq_two`,
  `matrixExcess_eq_seven_sub`, `cardColorSetGeFrq_four_le`, `pairRowCard_le_eight_sub`.
- **Claim 2 (`\label{exci}`)**: `pairRowCard_add_commonRowGeThreeCard_le`.
- **Claim 3 (`\label{r2r*}`)**: `commonRowCard_le_starRowCard`, `starRowCard_le_two_mul_card`.
- **Claim 4 (`\label{r3r3}`)**: `tripleRowCard_le_nine`.
- **Claim 5 (`\label{max4+}`)**: `le_forty_sub_five_mul_of_four_le_degree`.
- **Claim 6 (`\label{D3}`)**: `le_tripleRowCard_add_twenty_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2009.06955`), Section 4 (lines 216–292):
- Auxiliary graph $G$ (`line 220`): `auxGraph`.
- Claim 1 (items 1–9, `lines 221–261`): `cardColorSetOfFrq_one_eq_zero` through
  `pairRowCard_le_eight_sub`.
- Claim 2 (`lines 263–266`): `pairRowCard_add_commonRowGeThreeCard_le`.
- Claim 3 (`lines 268–271`): `commonRowCard_le_starRowCard`,
  `starRowCard_le_two_mul_card`.
- Claim 4 (`lines 273–276`): `tripleRowCard_le_nine`.
- Claim 5 (`lines 278–286`): `le_forty_sub_five_mul_of_four_le_degree`.
- Claim 6 (`lines 288–291`): `le_tripleRowCard_add_twenty_four`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

private lemma card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  by_cases h : a = b
  · subst h; simp
  · rw [card_pair h]

/-! ### 1. Symmetry Helpers and the Auxiliary Graph -/

section AuxGraph

variable {p q : ℕ} {C : Type*}

/-- Symmetry of `pairRowCard`: `r(i, k) = r(k, i)`. -/
theorem pairRowCard_comm [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i k : Fin p) :
    pairRowCard M i k = pairRowCard M k i := by
  rw [pairRowCard_def, pairRowCard_def, Finset.pair_comm]

/-- Symmetry of `commonRowGeThreeCard`: `r_{3+}(i, k) = r_{3+}(k, i)`. -/
theorem commonRowGeThreeCard_comm [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i k : Fin p) :
    commonRowGeThreeCard M i k = commonRowGeThreeCard M k i := by
  have heq : commonRowGeThree M i k = commonRowGeThree M k i := by
    ext γ
    simp only [mem_commonRowGeThree_iff]
    tauto
  rw [commonRowGeThreeCard_def, commonRowGeThreeCard_def, heq]

/-- Symmetry of `tripleRowCard` in its first two arguments. -/
theorem tripleRowCard_comm_left [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k : Fin p) :
    tripleRowCard M i j k = tripleRowCard M j i k := by
  rw [tripleRowCard_def, tripleRowCard_def]
  congr 1
  ext x
  simp [or_left_comm]

/-- Symmetry of `tripleRowCard` in its last two arguments. -/
theorem tripleRowCard_comm_right [Fintype C] [DecidableEq C] (M : Matrix (Fin p) (Fin q) C)
    (i j k : Fin p) :
    tripleRowCard M i j k = tripleRowCard M i k j := by
  rw [tripleRowCard_def, tripleRowCard_def]
  congr 1
  ext x
  simp [or_comm]

/-- The auxiliary graph `G` on `Fin 6` associated with `M`: vertices `i, k` are adjacent iff
`i ≠ k` and `r(i, k) ≥ 1`. -/
@[expose] def auxGraph [Fintype C] [DecidableEq C] (M : Matrix (Fin 6) (Fin q) C) :
    SimpleGraph (Fin 6) where
  Adj i k := i ≠ k ∧ 1 ≤ pairRowCard M i k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pairRowCard_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `auxGraph M`. -/
@[simp]
theorem auxGraph_adj [Fintype C] [DecidableEq C] (M : Matrix (Fin 6) (Fin q) C) (i k : Fin 6) :
    (auxGraph M).Adj i k ↔ i ≠ k ∧ 1 ≤ pairRowCard M i k :=
  Iff.rfl

/-- Permuting rows and columns of `M` by `(ρ, σ)` pulls back `auxGraph M` along `ρ`. -/
theorem auxGraph_reindexMatrix [Fintype C] [DecidableEq C] (M : Matrix (Fin 6) (Fin q) C)
    (ρ : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin q)) :
    auxGraph (reindexMatrix M ρ σ) = (auxGraph M).comap ρ := by
  ext i k
  simp only [auxGraph_adj, comap_adj, pairRowCard_reindexMatrix]
  exact and_congr_left' ρ.injective.ne_iff.symm

/-- Degree in `(G.comap ρ)` equals degree at `ρ v` in `G`. -/
theorem degree_comap_equiv {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ : Equiv.Perm V)
    [DecidableRel G.Adj] [DecidableRel (G.comap ρ).Adj] (v : V) :
    (G.comap ρ).degree v = G.degree (ρ v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ ρ u) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact ρ.injective h
  · intro w hw
    rw [mem_neighborFinset] at hw
    refine ⟨ρ.symm w, ?_, ρ.apply_symm_apply w⟩
    rw [mem_neighborFinset, comap_adj, ρ.apply_symm_apply]
    exact hw

end AuxGraph

/-! ### 2. Frequency and Excess Identities (Claim 1 `\label{+m}`) -/

section ClaimOne

variable {q s : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

/-- Claim 1.1 (`\label{+m}`): `c_1 = 0`. -/
theorem cardColorSetOfFrq_one_eq_zero (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    cardColorSetOfFrq M 1 = 0 := by
  rw [cardColorSetOfFrq_def, card_eq_zero]
  ext γ
  simp only [mem_colorSetOfFrq_iff, notMem_empty, iff_false]
  intro hfrq
  have hex := zero_le_colorExcess (by omega : 1 ≤ 6) (by omega : 1 ≤ q) hM γ
  rw [colorExcess_def, hfrq, hcard] at hex
  omega

/-- Claim 1.2 (`\label{+m}`): `c_l = 0` for all `l ≥ 7`. -/
theorem cardColorSetOfFrq_eq_zero_of_seven_le (hM : IsProperCompleteMatrix M) {l : ℕ}
    (hl : 7 ≤ l) :
    cardColorSetOfFrq M l = 0 := by
  rw [cardColorSetOfFrq_def, card_eq_zero]
  ext γ
  simp only [mem_colorSetOfFrq_iff, notMem_empty, iff_false]
  intro hfrq
  have hle : frq M γ ≤ min 6 q := frq_le_min hM γ
  omega

private lemma cardColorSetOfFrq_zero_eq_zero (hq : 7 ≤ q) (hM : IsProperCompleteMatrix M) :
    cardColorSetOfFrq M 0 = 0 := by
  rw [cardColorSetOfFrq_def, card_eq_zero]
  ext γ
  simp only [mem_colorSetOfFrq_iff, notMem_empty, iff_false]
  intro hfrq
  have hpos := one_le_frq (by omega : 1 ≤ 6) (by omega : 1 ≤ q) hM γ
  omega

/-- Partition of `C` into `C_2`, `C_3`, and `C_{4+}` when `7 ≤ q`, `1 ≤ s`, `|C| = 2q + s`. -/
theorem cardColorSetOfFrq_two_add_three_add_geFour (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    cardColorSetOfFrq M 2 + cardColorSetOfFrq M 3 + cardColorSetGeFrq M 4 = 2 * q + s := by
  have hpart :
      colorSetOfFrq M 2 ∪ colorSetOfFrq M 3 ∪ colorSetGeFrq M 4 = univ := by
    ext γ
    simp only [mem_union, mem_colorSetOfFrq_iff, mem_colorSetGeFrq_iff, mem_univ, iff_true]
    have h1 := one_le_frq (by omega : 1 ≤ 6) (by omega : 1 ≤ q) hM γ
    have hne1 : frq M γ ≠ 1 := by
      intro hfrq
      have hmem : γ ∈ colorSetOfFrq M 1 := mem_colorSetOfFrq_iff.mpr hfrq
      have hc1 := cardColorSetOfFrq_one_eq_zero hq hs1 hcard hM
      rw [cardColorSetOfFrq_def, card_eq_zero] at hc1
      rw [hc1] at hmem
      exact notMem_empty γ hmem
    omega
  have hd23 : Disjoint (colorSetOfFrq M 2) (colorSetOfFrq M 3) := by
    rw [Finset.disjoint_left]
    intro γ h2 h3
    rw [mem_colorSetOfFrq_iff] at h2 h3
    omega
  have hd234 : Disjoint (colorSetOfFrq M 2 ∪ colorSetOfFrq M 3) (colorSetGeFrq M 4) := by
    rw [Finset.disjoint_left]
    intro γ h23 h4
    simp only [mem_union, mem_colorSetOfFrq_iff] at h23
    rw [mem_colorSetGeFrq_iff] at h4
    omega
  rw [cardColorSetOfFrq_def, cardColorSetOfFrq_def, cardColorSetGeFrq_def,
    ← card_union_of_disjoint hd23, ← card_union_of_disjoint hd234, hpart, card_univ, hcard]

/-- Decomposition `c_{3+} = c_3 + c_{4+}`. -/
theorem cardColorSetGeFrq_three_eq (M : Matrix (Fin 6) (Fin q) C) :
    cardColorSetGeFrq M 3 = cardColorSetOfFrq M 3 + cardColorSetGeFrq M 4 := by
  have hunion : colorSetGeFrq M 3 = colorSetOfFrq M 3 ∪ colorSetGeFrq M 4 := by
    ext γ
    simp only [mem_union, mem_colorSetOfFrq_iff, mem_colorSetGeFrq_iff]
    omega
  have hdisj : Disjoint (colorSetOfFrq M 3) (colorSetGeFrq M 4) := by
    rw [Finset.disjoint_left]
    intro γ h3 h4
    rw [mem_colorSetOfFrq_iff] at h3
    rw [mem_colorSetGeFrq_iff] at h4
    omega
  rw [cardColorSetGeFrq_def, hunion, card_union_of_disjoint hdisj,
    cardColorSetOfFrq_def, cardColorSetGeFrq_def]

/-- Partition `c_2 + c_{3+} = 2q + s`. -/
theorem cardColorSetOfFrq_two_add_geThree_eq (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    cardColorSetOfFrq M 2 + cardColorSetGeFrq M 3 = 2 * q + s := by
  rw [cardColorSetGeFrq_three_eq, ← add_assoc]
  exact cardColorSetOfFrq_two_add_three_add_geFour hq hs1 hcard hM

/-- Frequency-weighted sum over `2 ≤ l ≤ 6`: `∑_{l=2}^6 l c_l = 6q`. -/
theorem sum_Icc_two_six_mul_cardColorSetOfFrq (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    ∑ l ∈ Icc 2 6, l * cardColorSetOfFrq M l = 6 * q := by
  have htot := sum_mul_cardColorSetOfFrq hM
  have hsplit : Icc 0 6 = insert 0 (insert 1 (Icc 2 6)) := by decide
  rw [hsplit, sum_insert (by decide), sum_insert (by decide)] at htot
  rw [cardColorSetOfFrq_zero_eq_zero hq hM, cardColorSetOfFrq_one_eq_zero hq hs1 hcard hM] at htot
  simpa using htot

/-- Weighted inequality `2 c_2 + 3 c_3 + 4 c_{4+} ≤ 6q`. -/
theorem two_c2_add_three_c3_add_four_c4ge_le (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    2 * cardColorSetOfFrq M 2 + 3 * cardColorSetOfFrq M 3 + 4 * cardColorSetGeFrq M 4 ≤ 6 * q := by
  have htot := sum_Icc_two_six_mul_cardColorSetOfFrq hq hs1 hcard hM
  have hsplit : Icc 2 6 = insert 2 (insert 3 (Icc 4 6)) := by decide
  rw [hsplit, sum_insert (by decide), sum_insert (by decide)] at htot
  have hc4_eq : cardColorSetGeFrq M 4 = ∑ l ∈ Icc 4 6, cardColorSetOfFrq M l := by
    have hpart : (Icc 4 6).biUnion (colorSetOfFrq M) = colorSetGeFrq M 4 := by
      ext γ
      simp only [mem_biUnion, mem_Icc, mem_colorSetOfFrq_iff, mem_colorSetGeFrq_iff]
      refine ⟨fun ⟨l, ⟨hl4, _⟩, hfrq⟩ ↦ hfrq ▸ hl4, fun h4 ↦ ⟨frq M γ, ⟨h4, frq_le_rows M γ⟩, rfl⟩⟩
    have hdisj :
        ((Icc 4 6 : Finset ℕ) : Set ℕ).PairwiseDisjoint (colorSetOfFrq M) := by
      intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro γ h₁ h₂
      rw [mem_colorSetOfFrq_iff] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
    rw [cardColorSetGeFrq_def, ← hpart, card_biUnion hdisj]
    simp_rw [cardColorSetOfFrq_def]
  have hge4 : 4 * cardColorSetGeFrq M 4 ≤ ∑ l ∈ Icc 4 6, l * cardColorSetOfFrq M l := by
    rw [hc4_eq, mul_sum]
    refine sum_le_sum fun l hl ↦ ?_
    have hl4 : 4 ≤ l := (mem_Icc.mp hl).1
    exact Nat.mul_le_mul_right _ hl4
  omega

/-- Claim 1.3 (`\label{+m}`): `c_2 ≥ 3s`. -/
theorem three_mul_le_cardColorSetOfFrq_two (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    3 * s ≤ cardColorSetOfFrq M 2 := by
  have hsum := cardColorSetOfFrq_two_add_three_add_geFour hq hs1 hcard hM
  have hineq := two_c2_add_three_c3_add_four_c4ge_le hq hs1 hcard hM
  omega

/-- Claim 1.4 (`\label{+m}`): `c_{3+} ≤ 2q - 2s`. -/
theorem cardColorSetGeFrq_three_le (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    cardColorSetGeFrq M 3 ≤ 2 * q - 2 * s := by
  have hsum := cardColorSetOfFrq_two_add_three_add_geFour hq hs1 hcard hM
  have hineq := two_c2_add_three_c3_add_four_c4ge_le hq hs1 hcard hM
  have hc3ge := cardColorSetGeFrq_three_eq M
  omega

/-- Claim 1.5 (`\label{+m}`): `∑_{i=3}^6 i c_i ≤ 6q - 6s`. -/
theorem sum_mul_cardColorSetOfFrq_three_six_le (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    ∑ i ∈ Icc 3 6, i * cardColorSetOfFrq M i ≤ 6 * q - 6 * s := by
  have htot := sum_Icc_two_six_mul_cardColorSetOfFrq hq hs1 hcard hM
  have hsplit : Icc 2 6 = insert 2 (Icc 3 6) := by decide
  rw [hsplit, sum_insert (by decide)] at htot
  have hc2 := three_mul_le_cardColorSetOfFrq_two hq hs1 hcard hM
  omega

/-- Claim 1.6 (`\label{+m}`): `frq(M) = 2`. -/
theorem minFrq_eq_two [Nonempty C] (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    minFrq M = 2 := by
  have hc2 := three_mul_le_cardColorSetOfFrq_two hq hs1 hcard hM
  have hne : (colorSetOfFrq M 2).Nonempty := by
    rw [← card_pos, ← cardColorSetOfFrq_def]
    omega
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hle : minFrq M ≤ 2 := by
    rw [← mem_colorSetOfFrq_iff.mp hγ₀]
    exact minFrq_le M γ₀
  have hge : 2 ≤ minFrq M := by
    rw [minFrq_def]
    refine (le_inf'_iff univ_nonempty (frq M)).mpr fun γ _ ↦ ?_
    have h1 := one_le_frq (by omega : 1 ≤ 6) (by omega : 1 ≤ q) hM γ
    have hne1 : frq M γ ≠ 1 := by
      intro hfrq
      have hmem : γ ∈ colorSetOfFrq M 1 := mem_colorSetOfFrq_iff.mpr hfrq
      have hc1 := cardColorSetOfFrq_one_eq_zero hq hs1 hcard hM
      rw [cardColorSetOfFrq_def, card_eq_zero] at hc1
      rw [hc1] at hmem
      exact notMem_empty γ hmem
    omega
  omega

/-- Claim 1.7 (`\label{+m}`): `exc(M) = 7 - s`. -/
theorem matrixExcess_eq_seven_sub [Nonempty C] (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    matrixExcess M = 7 - (s : ℤ) := by
  obtain ⟨γ, hγ⟩ := exists_frq_eq_minFrq M
  rw [matrixExcess_eq_colorExcess_of_frq_eq_minFrq (by omega : 1 ≤ 6) (by omega : 1 ≤ q) hM hγ,
    colorExcess_def, hγ, minFrq_eq_two hq hs1 hcard hM, hcard]
  push_cast
  ring

/-- Claim 1.8 (`\label{+m}`): `c_{4+} ≤ c_2 - 3s`. -/
theorem cardColorSetGeFrq_four_le (hq : 7 ≤ q) (hs1 : 1 ≤ s)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M) :
    cardColorSetGeFrq M 4 ≤ cardColorSetOfFrq M 2 - 3 * s := by
  have hsum := cardColorSetOfFrq_two_add_three_add_geFour hq hs1 hcard hM
  have hineq := two_c2_add_three_c3_add_four_c4ge_le hq hs1 hcard hM
  omega

end ClaimOne

/-! ### 3. Row-Pair, Star-Row, and Row-Triple Bounds (Claims 2–4) -/

section ClaimsTwoToFour

variable {q s : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

private lemma card_cross_two_rows {i k : Fin 6} {j₁ j₂ : Fin q}
    (hik : i ≠ k) (hj : j₁ ≠ j₂) :
    ((({i, k} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin q)) ∪
        (univ : Finset (Fin 6)) ×ˢ ({j₁, j₂} : Finset (Fin q))) \
      ({(i, j₁), (k, j₂)} : Finset (Fin 6 × Fin q))).card = 2 * q + 6 := by
  let U₁ : Finset (Fin 6 × Fin q) := ({i, k} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin q))
  let U₂ : Finset (Fin 6 × Fin q) := (univ : Finset (Fin 6)) ×ˢ ({j₁, j₂} : Finset (Fin q))
  let D : Finset (Fin 6 × Fin q) := {(i, j₁), (k, j₂)}
  have hU₁ : U₁.card = 2 * q := by
    rw [card_product, card_pair hik, card_univ, Fintype.card_fin]
  have hU₂ : U₂.card = 12 := by
    rw [card_product, card_univ, Fintype.card_fin, card_pair hj]
  have hinter_eq : U₁ ∩ U₂ = ({i, k} : Finset (Fin 6)) ×ˢ ({j₁, j₂} : Finset (Fin q)) := by
    ext ⟨r, c⟩
    simp [U₁, U₂]
  have hinter : (U₁ ∩ U₂).card = 4 := by
    rw [hinter_eq, card_product, card_pair hik, card_pair hj]
  have hunion : (U₁ ∪ U₂).card = 2 * q + 8 := by
    have h := card_union_add_card_inter U₁ U₂
    omega
  have hD_sub : D ⊆ U₁ ∪ U₂ := by
    intro x hx
    simp only [D, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_union_left _ (mem_mk.mpr (by simp))
    · exact mem_union_left _ (mem_mk.mpr (by simp))
  have hD_card : D.card = 2 := by
    refine card_pair ?_
    intro h
    exact hik (Prod.mk.inj h).1
  rw [card_sdiff_of_subset hD_sub, hunion, hD_card]
  omega

/-- Claim 2 (`\label{exci}`): if `i ≠ k` and `r(i, k) ≥ 1`, then
`r(i, k) + r_{3+}(i, k) ≤ 8 - s`. -/
theorem pairRowCard_add_commonRowGeThreeCard_le (hs1 : 1 ≤ s) (hs7 : s ≤ 7)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M)
    {i k : Fin 6} (hik : i ≠ k) (hpos : 1 ≤ pairRowCard M i k) :
    pairRowCard M i k + commonRowGeThreeCard M i k ≤ 8 - s := by
  have hne : (commonRowColors M {i, k}).Nonempty := by
    rw [← card_pos, ← commonRowCard_def, ← pairRowCard_def]
    exact hpos
  obtain ⟨γ, hγ⟩ := hne
  have hrow_γ : rowSet M γ = {i, k} := mem_commonRowColors_iff_rowSet_eq.mp hγ
  have hi_mem : i ∈ rowSet M γ := by rw [hrow_γ]; simp
  have hk_mem : k ∈ rowSet M γ := by rw [hrow_γ]; simp
  obtain ⟨j₁, hj₁⟩ := mem_rowSet_iff.mp hi_mem
  obtain ⟨j₂, hj₂⟩ := mem_rowSet_iff.mp hk_mem
  have hj_ne : j₁ ≠ j₂ := by
    intro heq
    rw [heq] at hj₁
    exact hik (hM.col_injective j₂ (hj₁.trans hj₂.symm))
  let P : Finset (Fin 6 × Fin q) :=
    (({i, k} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin q)) ∪
      (univ : Finset (Fin 6)) ×ˢ ({j₁, j₂} : Finset (Fin q))) \
    ({(i, j₁), (k, j₂)} : Finset (Fin 6 × Fin q))
  have hP_card : P.card = 2 * q + 6 := card_cross_two_rows hik hj_ne
  let A : Finset C := univ.erase γ
  let B : Finset C := (commonRowColors M {i, k} \ {γ}) ∪ commonRowGeThree M i k
  have hB_sub_A : B ⊆ A := by
    intro δ hδ
    rw [mem_erase]
    refine ⟨?_, mem_univ δ⟩
    simp only [B, mem_union, mem_sdiff, mem_singleton, mem_commonRowGeThree_iff] at hδ
    rcases hδ with ⟨_, hne'⟩ | ⟨h3, _, _⟩
    · exact hne'
    · intro heq
      subst heq
      have h2 : frq M δ = 2 := by rw [(mem_commonRowColors_iff.mp hγ).1, card_pair hik]
      omega
  have hA_hit : ∀ δ ∈ A, 1 ≤ (P.filter (fun x ↦ M x.1 x.2 = δ)).card := by
    intro δ hδ
    have hne_δ : γ ≠ δ := (mem_erase.mp hδ).1.symm
    refine Finset.card_pos.mpr ?_
    rcases hM.good_pair hne_δ with ⟨r, c₁, c₂, h₁, h₂⟩ | ⟨c, r₁, r₂, h₁, h₂⟩
    · have hr_mem : r ∈ rowSet M γ := mem_rowSet_iff.mpr ⟨c₁, h₁⟩
      rw [hrow_γ, mem_insert, mem_singleton] at hr_mem
      refine ⟨(r, c₂), mem_filter.mpr ⟨?_, h₂⟩⟩
      simp only [P, mem_sdiff, mem_union, mem_product, mem_univ, and_true, mem_insert,
        mem_singleton, Prod.mk.injEq, not_or, not_and]
      refine ⟨Or.inl hr_mem, ?_, ?_⟩
      · intro hr hc; rw [hr, hc] at h₂; exact hne_δ (hj₁.symm.trans h₂)
      · intro hr hc; rw [hr, hc] at h₂; exact hne_δ (hj₂.symm.trans h₂)
    · have hr₁_mem : r₁ ∈ rowSet M γ := mem_rowSet_iff.mpr ⟨c, h₁⟩
      rw [hrow_γ, mem_insert, mem_singleton] at hr₁_mem
      have hc_mem : c ∈ ({j₁, j₂} : Finset (Fin q)) := by
        rcases hr₁_mem with hr₁ | hr₁
        · rw [hr₁] at h₁
          exact mem_insert.mpr (Or.inl (hM.row_injective i (h₁.trans hj₁.symm)))
        · rw [hr₁] at h₁
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hM.row_injective k (h₁.trans hj₂.symm))))
      rw [mem_insert, mem_singleton] at hc_mem
      refine ⟨(r₂, c), mem_filter.mpr ⟨?_, h₂⟩⟩
      simp only [P, mem_sdiff, mem_union, mem_product, mem_univ, true_and, mem_insert,
        mem_singleton, Prod.mk.injEq, not_or, not_and]
      refine ⟨Or.inr hc_mem, ?_, ?_⟩
      · intro hr hc; rw [hr, hc] at h₂; exact hne_δ (hj₁.symm.trans h₂)
      · intro hr hc; rw [hr, hc] at h₂; exact hne_δ (hj₂.symm.trans h₂)
  have hB_hit : ∀ δ ∈ B, 2 ≤ (P.filter (fun x ↦ M x.1 x.2 = δ)).card := by
    intro δ hδ
    have hδ_ne : δ ≠ γ := (mem_erase.mp (hB_sub_A hδ)).1
    have hrows : δ ∈ rowColors M i ∧ δ ∈ rowColors M k := by
      simp only [B, mem_union, mem_sdiff, mem_singleton, mem_commonRowColors_iff,
        mem_commonRowGeThree_iff] at hδ
      rcases hδ with ⟨⟨_, hsub⟩, _⟩ | ⟨_, hiδ, hkδ⟩
      · exact ⟨hsub i (by simp), hsub k (by simp)⟩
      · exact ⟨hiδ, hkδ⟩
    obtain ⟨ci, hci⟩ := mem_rowColors_iff.mp hrows.1
    obtain ⟨ck, hck⟩ := mem_rowColors_iff.mp hrows.2
    have hpi : (i, ci) ∈ P.filter (fun x ↦ M x.1 x.2 = δ) := by
      rw [mem_filter]
      refine ⟨?_, hci⟩
      simp only [P, mem_sdiff, mem_union, mem_product, mem_univ, and_true, mem_insert,
        mem_singleton, Prod.mk.injEq, not_or, not_and]
      refine ⟨Or.inl (by simp), ?_, ?_⟩
      · intro _ hc; subst hc; exact hδ_ne (hci.symm.trans hj₁)
      · intro h _; exact hik h
    have hpk : (k, ck) ∈ P.filter (fun x ↦ M x.1 x.2 = δ) := by
      rw [mem_filter]
      refine ⟨?_, hck⟩
      simp only [P, mem_sdiff, mem_union, mem_product, mem_univ, and_true, mem_insert,
        mem_singleton, Prod.mk.injEq, not_or, not_and]
      refine ⟨Or.inl (by simp), ?_, ?_⟩
      · intro h _; exact hik h.symm
      · intro _ hc; subst hc; exact hδ_ne (hck.symm.trans hj₂)
    have hpne : (i, ci) ≠ (k, ck) := fun h ↦ hik (Prod.mk.inj h).1
    have hpair_sub : ({(i, ci), (k, ck)} : Finset (Fin 6 × Fin q)) ⊆
        P.filter (fun x ↦ M x.1 x.2 = δ) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpi
      · exact hpk
    calc
      2 = ({(i, ci), (k, ck)} : Finset (Fin 6 × Fin q)).card := (card_pair hpne).symm
      _ ≤ (P.filter (fun x ↦ M x.1 x.2 = δ)).card := card_le_card hpair_sub
  have hfiber_sum :
      ∑ δ : C, (P.filter (fun x ↦ M x.1 x.2 = δ)).card = P.card := by
    calc
      ∑ δ : C, (P.filter (fun x ↦ M x.1 x.2 = δ)).card
          = ∑ δ : C, ∑ x ∈ P, if M x.1 x.2 = δ then 1 else 0 := by
            refine sum_congr rfl fun δ _ ↦ ?_
            simp only [card_filter]
      _ = ∑ x ∈ P, ∑ δ : C, if M x.1 x.2 = δ then 1 else 0 := sum_comm
      _ = ∑ _x ∈ P, 1 := by simp
      _ = P.card := by simp
  have hAB_sum :
      A.card + B.card ≤ ∑ δ : C, (P.filter (fun x ↦ M x.1 x.2 = δ)).card := by
    have hterm :
        ∀ δ : C, (if δ ∈ A then 1 else 0) + (if δ ∈ B then 1 else 0) ≤
          (P.filter (fun x ↦ M x.1 x.2 = δ)).card := by
      intro δ
      by_cases hδB : δ ∈ B
      · have hδA : δ ∈ A := hB_sub_A hδB
        simp only [hδA, hδB, ↓reduceIte]
        exact hB_hit δ hδB
      · by_cases hδA : δ ∈ A
        · simp only [hδA, hδB, ↓reduceIte, add_zero]
          exact hA_hit δ hδA
        · simp [hδA, hδB]
    calc
      A.card + B.card
          = (∑ δ : C, if δ ∈ A then 1 else 0) + (∑ δ : C, if δ ∈ B then 1 else 0) := by
            simp
      _ = ∑ δ : C, ((if δ ∈ A then 1 else 0) + (if δ ∈ B then 1 else 0)) :=
            (sum_add_distrib).symm
      _ ≤ ∑ δ : C, (P.filter (fun x ↦ M x.1 x.2 = δ)).card :=
            sum_le_sum fun δ _ ↦ hterm δ
  have hA_card : A.card = 2 * q + s - 1 := by
    rw [card_erase_of_mem (mem_univ γ), card_univ, hcard]
  have hB_disj : Disjoint (commonRowColors M {i, k} \ {γ}) (commonRowGeThree M i k) := by
    rw [Finset.disjoint_left]
    intro δ h₁ h₂
    have h₁' := (mem_sdiff.mp h₁).1
    have hfrq2 : frq M δ = 2 := by rw [(mem_commonRowColors_iff.mp h₁').1, card_pair hik]
    have hfrq3 : 3 ≤ frq M δ := (mem_commonRowGeThree_iff.mp h₂).1
    omega
  have hB_card : B.card = pairRowCard M i k - 1 + commonRowGeThreeCard M i k := by
    rw [card_union_of_disjoint hB_disj,
      card_sdiff_of_subset (singleton_subset_iff.mpr hγ), card_singleton,
      ← commonRowCard_def, ← pairRowCard_def, ← commonRowGeThreeCard_def]
  rw [hfiber_sum, hP_card, hA_card, hB_card] at hAB_sum
  omega

/-- Claim 1.9 (`\label{+m}`): `r(i, k) ≤ 8 - s` for `i ≠ k`. -/
theorem pairRowCard_le_eight_sub (hs1 : 1 ≤ s) (hs7 : s ≤ 7)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M)
    {i k : Fin 6} (hik : i ≠ k) :
    pairRowCard M i k ≤ 8 - s := by
  by_cases h0 : pairRowCard M i k = 0
  · omega
  · have h := pairRowCard_add_commonRowGeThreeCard_le hs1 hs7 hcard hM hik (by omega)
    omega

/-- Upper bound `r_2(i) ≤ (8 - s) * deg_G(i)` on 2-colors in row `i`. -/
theorem rowCardOfFrq_two_le_mul_degree (hs1 : 1 ≤ s) (hs7 : s ≤ 7)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M)
    (i : Fin 6) [DecidableRel (auxGraph M).Adj] :
    rowCardOfFrq M 2 i ≤ (8 - s) * (auxGraph M).degree i := by
  rw [rowCardOfFrq_two_eq_sum]
  have hsum :
      ∑ k ∈ univ.erase i, pairRowCard M i k =
        ∑ k ∈ (auxGraph M).neighborFinset i, pairRowCard M i k := by
    refine (sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
    · rw [mem_neighborFinset, auxGraph_adj] at hk
      exact mem_erase.mpr ⟨hk.1.symm, mem_univ k⟩
    · rw [mem_erase] at hk
      rw [mem_neighborFinset, auxGraph_adj] at hnot
      push Not at hnot
      have h0 := hnot hk.1.symm
      omega
  rw [hsum, ← card_neighborFinset_eq_degree]
  calc
    ∑ k ∈ (auxGraph M).neighborFinset i, pairRowCard M i k
        ≤ ∑ _k ∈ (auxGraph M).neighborFinset i, (8 - s) := by
          refine sum_le_sum fun k hk ↦ ?_
          rw [mem_neighborFinset, auxGraph_adj] at hk
          exact pairRowCard_le_eight_sub hs1 hs7 hcard hM hk.1
    _ = ((auxGraph M).neighborFinset i).card * (8 - s) := by
          rw [sum_const, smul_eq_mul]
    _ = (8 - s) * ((auxGraph M).neighborFinset i).card := mul_comm _ _

/-- Claim 3 (`\label{r2r*}`, first inequality): `r(B) ≤ r^*(B)` when `3 ≤ |B| ≤ 4`. -/
theorem commonRowCard_le_starRowCard (M : Matrix (Fin 6) (Fin q) C) {B : Finset (Fin 6)}
    (hB3 : 3 ≤ B.card) (_hB4 : B.card ≤ 4) :
    commonRowCard M B ≤ starRowCard M B := by
  rw [commonRowCard_def, starRowCard_def]
  refine card_le_card fun γ hγ ↦ ?_
  rw [mem_starRowColors_iff]
  have hrow := mem_commonRowColors_iff_rowSet_eq.mp hγ
  refine ⟨?_, hrow ▸ Subset.rfl⟩
  rw [frq_def, hrow]
  omega

/-- Claim 3 (`\label{r2r*}`, second inequality): if `i ≠ k`, `r(i, k) ≥ 1`, `3 ≤ |B| ≤ 4`, and
`B ∩ {i, k} = ∅`, then `r^*(B) ≤ 2 |B|`. -/
theorem starRowCard_le_two_mul_card (hM : IsProperCompleteMatrix M)
    {i k : Fin 6} (hik : i ≠ k) (hpos : 1 ≤ pairRowCard M i k)
    {B : Finset (Fin 6)} (_hB3 : 3 ≤ B.card) (_hB4 : B.card ≤ 4)
    (hiB : i ∉ B) (hkB : k ∉ B) :
    starRowCard M B ≤ 2 * B.card := by
  have hne : (commonRowColors M {i, k}).Nonempty := by
    rw [← card_pos, ← commonRowCard_def, ← pairRowCard_def]
    exact hpos
  obtain ⟨γ, hγ⟩ := hne
  have hrow_γ : rowSet M γ = {i, k} := mem_commonRowColors_iff_rowSet_eq.mp hγ
  obtain ⟨j₁, hj₁⟩ := mem_rowSet_iff.mp (by rw [hrow_γ]; simp : i ∈ rowSet M γ)
  obtain ⟨j₂, hj₂⟩ := mem_rowSet_iff.mp (by rw [hrow_γ]; simp : k ∈ rowSet M γ)
  let T : Finset C := (B ×ˢ ({j₁, j₂} : Finset (Fin q))).image (fun x ↦ M x.1 x.2)
  have hsub : starRowColors M B ⊆ T := by
    intro β hβ
    rw [mem_starRowColors_iff] at hβ
    obtain ⟨_, hrow_β⟩ := hβ
    have hne_βγ : β ≠ γ := by
      intro heq
      subst heq
      exact hiB (hrow_β (by rw [hrow_γ]; simp))
    rcases hM.good_pair hne_βγ with ⟨r, c₁, c₂, h₁, h₂⟩ | ⟨c, r₁, r₂, h₁, h₂⟩
    · have hrB : r ∈ B := hrow_β (mem_rowSet_iff.mpr ⟨c₁, h₁⟩)
      have hrik : r ∈ ({i, k} : Finset (Fin 6)) := hrow_γ ▸ mem_rowSet_iff.mpr ⟨c₂, h₂⟩
      simp only [mem_insert, mem_singleton] at hrik
      rcases hrik with rfl | rfl
      · exact absurd hrB hiB
      · exact absurd hrB hkB
    · have hr₁B : r₁ ∈ B := hrow_β (mem_rowSet_iff.mpr ⟨c, h₁⟩)
      have hr₂ik : r₂ ∈ ({i, k} : Finset (Fin 6)) := hrow_γ ▸ mem_rowSet_iff.mpr ⟨c, h₂⟩
      have hc_mem : c ∈ ({j₁, j₂} : Finset (Fin q)) := by
        simp only [mem_insert, mem_singleton] at hr₂ik ⊢
        rcases hr₂ik with hr₂ | hr₂
        · rw [hr₂] at h₂
          exact Or.inl (hM.row_injective i (h₂.trans hj₁.symm))
        · rw [hr₂] at h₂
          exact Or.inr (hM.row_injective k (h₂.trans hj₂.symm))
      exact mem_image.mpr ⟨(r₁, c), mem_product.mpr ⟨hr₁B, hc_mem⟩, h₁⟩
  calc
    starRowCard M B = (starRowColors M B).card := starRowCard_def M B
    _ ≤ T.card := card_le_card hsub
    _ ≤ (B ×ˢ ({j₁, j₂} : Finset (Fin q))).card := card_image_le
    _ = B.card * ({j₁, j₂} : Finset (Fin q)).card := card_product _ _
    _ ≤ B.card * 2 := Nat.mul_le_mul_left _ (card_pair_le_two j₁ j₂)
    _ = 2 * B.card := mul_comm _ _

/-- Partition properties of `{i, j, k, l, m, n} = univ` in `Fin 6`. -/
theorem six_univ_partition_props {i j k l m n : Fin 6}
    (huniv : ({i, j, k, l, m, n} : Finset (Fin 6)) = univ) :
    ({i, j, k} : Finset (Fin 6)).card = 3 ∧
      ({l, m, n} : Finset (Fin 6)).card = 3 ∧
      Disjoint ({i, j, k} : Finset (Fin 6)) {l, m, n} ∧
      ({i, j, k} : Finset (Fin 6)) ∪ {l, m, n} = univ := by
  let A : Finset (Fin 6) := {i, j, k}
  let B : Finset (Fin 6) := {l, m, n}
  have hunion : A ∪ B = univ := by
    rw [← huniv]
    ext x
    simp only [A, B, mem_union, mem_insert, mem_singleton]
    tauto
  have hA_le : A.card ≤ 3 := by
    calc
      A.card ≤ ({j, k} : Finset (Fin 6)).card + 1 := card_insert_le i {j, k}
      _ ≤ 2 + 1 := Nat.add_le_add_right (card_pair_le_two j k) 1
      _ = 3 := rfl
  have hB_le : B.card ≤ 3 := by
    calc
      B.card ≤ ({m, n} : Finset (Fin 6)).card + 1 := card_insert_le l {m, n}
      _ ≤ 2 + 1 := Nat.add_le_add_right (card_pair_le_two m n) 1
      _ = 3 := rfl
  have hci := card_union_add_card_inter A B
  rw [hunion, card_univ, Fintype.card_fin] at hci
  have hinter0 : (A ∩ B).card = 0 := by omega
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter0)
  change A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧ A ∪ B = univ
  exact ⟨by omega, by omega, hdisj, hunion⟩

/-- A permutation `ρ : Perm (Fin 6)` partitions `Fin 6` into `{ρ 0, ρ 1, ρ 2}` and
`{ρ 3, ρ 4, ρ 5}`. -/
theorem six_univ_of_perm (ρ : Equiv.Perm (Fin 6)) :
    ({ρ 0, ρ 1, ρ 2, ρ 3, ρ 4, ρ 5} : Finset (Fin 6)) = univ := by
  ext x
  simp only [mem_insert, mem_singleton, mem_univ, iff_true]
  obtain ⟨y, rfl⟩ := ρ.surjective x
  fin_cases y <;> simp

/-- Claim 4 (`\label{r3r3}`): if `{i, j, k, l, m, n} = univ` and `r(i, j, k) ≥ 1`, then
`r(l, m, n) ≤ 9`. -/
theorem tripleRowCard_le_nine (hM : IsProperCompleteMatrix M) {i j k l m n : Fin 6}
    (huniv : ({i, j, k, l, m, n} : Finset (Fin 6)) = univ)
    (hpos : 1 ≤ tripleRowCard M i j k) :
    tripleRowCard M l m n ≤ 9 := by
  obtain ⟨hA3, hB3, hdisj, _⟩ := six_univ_partition_props huniv
  have hne : (commonRowColors M {i, j, k}).Nonempty := by
    rw [← card_pos, ← commonRowCard_def, ← tripleRowCard_def]
    exact hpos
  obtain ⟨α, hα⟩ := hne
  have hrow_α : rowSet M α = {i, j, k} := mem_commonRowColors_iff_rowSet_eq.mp hα
  have hfrq_α : frq M α = 3 := by rw [frq_def, hrow_α, hA3]
  let B : Finset (Fin 6) := {l, m, n}
  let T : Finset C := (B ×ˢ coveredCols M {α}).image (fun x ↦ M x.1 x.2)
  have hsub : commonRowColors M B ⊆ T := by
    intro β hβ
    have hrow_β : rowSet M β = B := mem_commonRowColors_iff_rowSet_eq.mp hβ
    have hne_βα : β ≠ α := by
      intro heq
      subst heq
      have hlB : l ∈ B := by simp [B]
      have hli : l ∈ ({i, j, k} : Finset (Fin 6)) := hrow_α ▸ (hrow_β.symm ▸ hlB)
      exact Finset.disjoint_left.mp hdisj hli hlB
    rcases hM.good_pair hne_βα with ⟨r, c₁, c₂, h₁, h₂⟩ | ⟨c, r₁, r₂, h₁, h₂⟩
    · have hrB : r ∈ B := hrow_β ▸ mem_rowSet_iff.mpr ⟨c₁, h₁⟩
      have hrA : r ∈ ({i, j, k} : Finset (Fin 6)) := hrow_α ▸ mem_rowSet_iff.mpr ⟨c₂, h₂⟩
      exact absurd hrB (Finset.disjoint_left.mp hdisj hrA)
    · have hr₁B : r₁ ∈ B := hrow_β ▸ mem_rowSet_iff.mpr ⟨c, h₁⟩
      have hc_cov : c ∈ coveredCols M {α} := mem_coveredCols_iff.mpr ⟨r₂, by simp [h₂]⟩
      exact mem_image.mpr ⟨(r₁, c), mem_product.mpr ⟨hr₁B, hc_cov⟩, h₁⟩
  calc
    tripleRowCard M l m n = (commonRowColors M B).card := by
      rw [tripleRowCard_def, commonRowCard_def]
    _ ≤ T.card := card_le_card hsub
    _ ≤ (B ×ˢ coveredCols M {α}).card := card_image_le
    _ = B.card * (coveredCols M {α}).card := card_product _ _
    _ = 3 * 3 := by
      rw [hB3, ← coveredColsCard_def, coveredColsCard_singleton hM α, hfrq_α]
    _ = 9 := rfl

end ClaimsTwoToFour

/-! ### 4. Maximum-Degree and Cubic-Vertex Bounds (Claims 5–6) -/

section ClaimsFiveAndSix

variable {q s : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {M : Matrix (Fin 6) (Fin q) C}

/-- Claim 5 (`\label{max4+}`): if `Δ(G) ≥ 4`, then `q ≤ 40 - 5s`. -/
theorem le_forty_sub_five_mul_of_four_le_degree (hq : 7 ≤ q) (hs1 : 1 ≤ s) (hs7 : s ≤ 7)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M)
    [DecidableRel (auxGraph M).Adj]
    (hdeg : ∃ v : Fin 6, 4 ≤ (auxGraph M).degree v) :
    q ≤ 40 - 5 * s := by
  obtain ⟨v, hv⟩ := hdeg
  let N : Finset (Fin 6) := (auxGraph M).neighborFinset v
  have hN_sub : N ⊆ univ.erase v := by
    intro k hk
    rw [mem_neighborFinset, auxGraph_adj] at hk
    exact mem_erase.mpr ⟨hk.1.symm, mem_univ k⟩
  have hN_card4 : 4 ≤ N.card := by simpa [N, card_neighborFinset_eq_degree] using hv
  have hN_card5 : N.card ≤ 5 := by
    calc
      N.card ≤ (univ.erase v).card := card_le_card hN_sub
      _ = 5 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hcover3 : rowColorsGeFrq M 3 v ⊆ N.biUnion (commonRowGeThree M v) := by
    intro γ hγ
    rw [mem_rowColorsGeFrq_iff] at hγ
    obtain ⟨hfrq3, hrow_v⟩ := hγ
    have hv_mem : v ∈ rowSet M γ := mem_rowSet_iff.mpr (mem_rowColors_iff.mp hrow_v)
    have herase_card : 2 ≤ ((rowSet M γ).erase v).card := by
      rw [card_erase_of_mem hv_mem, ← frq_def]
      omega
    have hinter_ne : ((rowSet M γ).erase v ∩ N).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint ((rowSet M γ).erase v) N :=
        Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hunion_sub : (rowSet M γ).erase v ∪ N ⊆ univ.erase v := by
        refine union_subset (fun k hk ↦ ?_) hN_sub
        exact mem_erase.mpr ⟨(mem_erase.mp hk).1, mem_univ k⟩
      have hcard_le : ((rowSet M γ).erase v ∪ N).card ≤ 5 := by
        calc
          ((rowSet M γ).erase v ∪ N).card ≤ (univ.erase v).card := card_le_card hunion_sub
          _ = 5 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      rw [card_union_of_disjoint hdisj] at hcard_le
      omega
    obtain ⟨k, hk⟩ := hinter_ne
    rw [mem_inter, mem_erase] at hk
    rw [mem_biUnion]
    refine ⟨k, hk.2, ?_⟩
    rw [mem_commonRowGeThree_iff]
    refine ⟨hfrq3, hrow_v, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hk.1.2)⟩
  have h3_le : rowCardGeFrq M 3 v ≤ ∑ k ∈ N, commonRowGeThreeCard M v k := by
    calc
      rowCardGeFrq M 3 v = (rowColorsGeFrq M 3 v).card := rowCardGeFrq_def M 3 v
      _ ≤ (N.biUnion (commonRowGeThree M v)).card := card_le_card hcover3
      _ ≤ ∑ k ∈ N, (commonRowGeThree M v k).card := card_biUnion_le
      _ = ∑ k ∈ N, commonRowGeThreeCard M v k :=
            sum_congr rfl fun k _ ↦ (commonRowGeThreeCard_def M v k).symm
  have h2_eq : rowCardOfFrq M 2 v = ∑ k ∈ N, pairRowCard M v k := by
    rw [rowCardOfFrq_two_eq_sum]
    refine (sum_subset hN_sub fun k hk hnot ↦ ?_).symm
    rw [mem_erase] at hk
    have hnot' : ¬ (v ≠ k ∧ 1 ≤ pairRowCard M v k) := by
      simpa [N, mem_neighborFinset, auxGraph_adj] using hnot
    push Not at hnot'
    have h0 := hnot' hk.1.symm
    omega
  have hsum_bound :
      ∑ k ∈ N, (pairRowCard M v k + commonRowGeThreeCard M v k) ≤ N.card * (8 - s) := by
    calc
      ∑ k ∈ N, (pairRowCard M v k + commonRowGeThreeCard M v k)
          ≤ ∑ _k ∈ N, (8 - s) := by
            refine sum_le_sum fun k hk ↦ ?_
            have hk_adj : v ≠ k ∧ 1 ≤ pairRowCard M v k := by
              simpa [N, mem_neighborFinset, auxGraph_adj] using hk
            exact pairRowCard_add_commonRowGeThreeCard_le hs1 hs7 hcard hM hk_adj.1 hk_adj.2
      _ = N.card * (8 - s) := by rw [sum_const, smul_eq_mul]
  have hq_eq : rowCardOfFrq M 2 v + rowCardGeFrq M 3 v = q :=
    rowCardOfFrq_two_add_geThree_eq hM (cardColorSetOfFrq_one_eq_zero hq hs1 hcard hM) v
  have hq_le : q ≤ N.card * (8 - s) := by
    rw [← hq_eq, h2_eq]
    rw [sum_add_distrib] at hsum_bound
    omega
  have hN_mul : N.card * (8 - s) ≤ 5 * (8 - s) := Nat.mul_le_mul_right _ hN_card5
  omega

/-- Claim 6 (`\label{D3}`): if `Δ(G) ≤ 3`, `{i, j, k, l, m, n} = univ`, and `r(i, l), r(j, l),
r(k, l) ≥ 1`, then `r(l, m, n) ≥ q + 3s - 24` (written without subtraction truncation as
`q + 3 * s ≤ tripleRowCard M l m n + 24`). -/
theorem le_tripleRowCard_add_twenty_four (hq : 7 ≤ q) (hs1 : 1 ≤ s) (hs7 : s ≤ 7)
    (hcard : Fintype.card C = 2 * q + s) (hM : IsProperCompleteMatrix M)
    [DecidableRel (auxGraph M).Adj]
    (hdeg : ∀ u : Fin 6, (auxGraph M).degree u ≤ 3)
    {i j k l m n : Fin 6} (huniv : ({i, j, k, l, m, n} : Finset (Fin 6)) = univ)
    (hil : 1 ≤ pairRowCard M i l) (hjl : 1 ≤ pairRowCard M j l)
    (hkl : 1 ≤ pairRowCard M k l) :
    q + 3 * s ≤ tripleRowCard M l m n + 24 := by
  obtain ⟨hA3, _hB3, hdisj, hunion⟩ := six_univ_partition_props huniv
  have hdisj' : ∀ u ∈ ({i, j, k} : Finset (Fin 6)), u ∉ ({l, m, n} : Finset (Fin 6)) :=
    fun _ hu ↦ Finset.disjoint_left.mp hdisj hu
  have hi_ne_l : i ≠ l := by rintro rfl; exact hdisj' i (by simp) (by simp)
  have hj_ne_l : j ≠ l := by rintro rfl; exact hdisj' j (by simp) (by simp)
  have hk_ne_l : k ≠ l := by rintro rfl; exact hdisj' k (by simp) (by simp)
  have hA_sub_N : ({i, j, k} : Finset (Fin 6)) ⊆ (auxGraph M).neighborFinset l := by
    intro u hu
    rw [mem_neighborFinset, auxGraph_adj]
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hi_ne_l.symm, by rwa [pairRowCard_comm]⟩
    · exact ⟨hj_ne_l.symm, by rwa [pairRowCard_comm]⟩
    · exact ⟨hk_ne_l.symm, by rwa [pairRowCard_comm]⟩
  have hN_eq : (auxGraph M).neighborFinset l = {i, j, k} := by
    refine (Finset.eq_of_subset_of_card_le hA_sub_N ?_).symm
    rw [hA3, card_neighborFinset_eq_degree]
    exact hdeg l
  have hmn_ne : m ≠ n := by
    intro h
    have hle : ({l, m, n} : Finset (Fin 6)).card ≤ 2 := by
      have heq : ({l, m, n} : Finset (Fin 6)) = {l, m} := by ext x; simp [h]
      rw [heq]
      exact card_pair_le_two l m
    omega
  have hl_ne_m : l ≠ m := by
    intro h
    have hle : ({l, m, n} : Finset (Fin 6)).card ≤ 2 := by
      have heq : ({l, m, n} : Finset (Fin 6)) = {l, n} := by ext x; simp [h]
      rw [heq]
      exact card_pair_le_two l n
    omega
  have hl_ne_n : l ≠ n := by
    intro h
    have hle : ({l, m, n} : Finset (Fin 6)).card ≤ 2 := by
      have heq : ({l, m, n} : Finset (Fin 6)) = {l, m} := by ext x; simp [h, or_comm]
      rw [heq]
      exact card_pair_le_two l m
    omega
  have herase_l : univ.erase l = ({i, j, k} : Finset (Fin 6)) ∪ {m, n} := by
    ext u
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_insert, mem_singleton]
    have hu_in : u ∈ ({i, j, k} : Finset (Fin 6)) ∪ {l, m, n} := by rw [hunion]; exact mem_univ u
    simp only [mem_union, mem_insert, mem_singleton] at hu_in
    refine ⟨fun hul ↦ ?_, ?_⟩
    · rcases hu_in with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact absurd rfl hul
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl | rfl) | (rfl | rfl))
      · exact hi_ne_l
      · exact hj_ne_l
      · exact hk_ne_l
      · exact hl_ne_m.symm
      · exact hl_ne_n.symm
  have hcover3 :
      rowColorsGeFrq M 3 l ⊆
        commonRowColors M {l, m, n} ∪
          commonRowGeThree M i l ∪
          commonRowGeThree M j l ∪
          commonRowGeThree M k l := by
    intro γ hγ
    rw [mem_rowColorsGeFrq_iff] at hγ
    obtain ⟨hfrq3, hrow_l⟩ := hγ
    have hl_mem : l ∈ rowSet M γ := mem_rowSet_iff.mpr (mem_rowColors_iff.mp hrow_l)
    have herase_sub : (rowSet M γ).erase l ⊆ ({i, j, k} : Finset (Fin 6)) ∪ {m, n} := by
      rw [← herase_l]
      exact erase_subset_erase l (subset_univ _)
    simp only [mem_union]
    by_cases hi : i ∈ rowSet M γ
    · left; left; right
      rw [mem_commonRowGeThree_iff]
      exact ⟨hfrq3, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hi), hrow_l⟩
    by_cases hj : j ∈ rowSet M γ
    · left; right
      rw [mem_commonRowGeThree_iff]
      exact ⟨hfrq3, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hj), hrow_l⟩
    by_cases hk : k ∈ rowSet M γ
    · right
      rw [mem_commonRowGeThree_iff]
      exact ⟨hfrq3, mem_rowColors_iff.mpr (mem_rowSet_iff.mp hk), hrow_l⟩
    · left; left; left
      have herase_sub_mn : (rowSet M γ).erase l ⊆ {m, n} := by
        intro u hu
        have hu' := herase_sub hu
        simp only [mem_union, mem_insert, mem_singleton] at hu' ⊢
        rcases hu' with (rfl | rfl | rfl) | (rfl | rfl)
        · exact absurd (mem_of_mem_erase hu) hi
        · exact absurd (mem_of_mem_erase hu) hj
        · exact absurd (mem_of_mem_erase hu) hk
        · exact Or.inl rfl
        · exact Or.inr rfl
      have herase_card : 2 ≤ ((rowSet M γ).erase l).card := by
        rw [card_erase_of_mem hl_mem, ← frq_def]
        omega
      have herase_eq : (rowSet M γ).erase l = {m, n} := by
        refine Finset.eq_of_subset_of_card_le herase_sub_mn ?_
        rw [card_pair hmn_ne]
        exact herase_card
      have hrow_eq : rowSet M γ = {l, m, n} := by
        rw [← insert_erase hl_mem, herase_eq]
      exact mem_commonRowColors_iff_rowSet_eq.mpr hrow_eq
  have h3_le :
      rowCardGeFrq M 3 l ≤
        tripleRowCard M l m n +
          commonRowGeThreeCard M i l +
          commonRowGeThreeCard M j l +
          commonRowGeThreeCard M k l := by
    calc
      rowCardGeFrq M 3 l = (rowColorsGeFrq M 3 l).card := rowCardGeFrq_def M 3 l
      _ ≤ (commonRowColors M {l, m, n} ∪
            commonRowGeThree M i l ∪
            commonRowGeThree M j l ∪
            commonRowGeThree M k l).card := card_le_card hcover3
      _ ≤ (commonRowColors M {l, m, n} ∪
            commonRowGeThree M i l ∪
            commonRowGeThree M j l).card +
            (commonRowGeThree M k l).card := card_union_le _ _
      _ ≤ (commonRowColors M {l, m, n} ∪ commonRowGeThree M i l).card +
            (commonRowGeThree M j l).card +
            (commonRowGeThree M k l).card := by
          have := card_union_le (commonRowColors M {l, m, n} ∪ commonRowGeThree M i l)
            (commonRowGeThree M j l)
          omega
      _ ≤ (commonRowColors M {l, m, n}).card +
            (commonRowGeThree M i l).card +
            (commonRowGeThree M j l).card +
            (commonRowGeThree M k l).card := by
          have := card_union_le (commonRowColors M {l, m, n}) (commonRowGeThree M i l)
          omega
      _ = tripleRowCard M l m n +
            commonRowGeThreeCard M i l +
            commonRowGeThreeCard M j l +
            commonRowGeThreeCard M k l := by
          rw [tripleRowCard_def, commonRowCard_def,
            commonRowGeThreeCard_def, commonRowGeThreeCard_def, commonRowGeThreeCard_def]
  have h2_eq :
      rowCardOfFrq M 2 l =
        pairRowCard M i l + pairRowCard M j l + pairRowCard M k l := by
    rw [rowCardOfFrq_two_eq_sum]
    have hsub : ({i, j, k} : Finset (Fin 6)) ⊆ univ.erase l := by
      intro u hu
      exact mem_erase.mpr ⟨(mem_erase.mp (herase_l ▸ mem_union_left _ hu)).1, mem_univ u⟩
    have hsum_eq :
        ∑ u ∈ univ.erase l, pairRowCard M l u =
          ∑ u ∈ ({i, j, k} : Finset (Fin 6)), pairRowCard M l u := by
      refine (sum_subset hsub fun u hu hnot ↦ ?_).symm
      rw [← hN_eq, mem_neighborFinset, auxGraph_adj] at hnot
      push Not at hnot
      have h0 := hnot (mem_erase.mp hu).1.symm
      omega
    rw [hsum_eq]
    have hdisj_i : i ∉ ({j, k} : Finset (Fin 6)) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun hij ↦ ?_, fun hik ↦ ?_⟩
      · have hle : ({i, j, k} : Finset (Fin 6)).card ≤ 2 := by
          have heq : ({i, j, k} : Finset (Fin 6)) = {j, k} := by ext x; simp [hij]
          rw [heq]; exact card_pair_le_two j k
        omega
      · have hle : ({i, j, k} : Finset (Fin 6)).card ≤ 2 := by
          have heq : ({i, j, k} : Finset (Fin 6)) = {j, k} := by ext x; simp [hik]
          rw [heq]; exact card_pair_le_two j k
        omega
    have hjk_ne : j ≠ k := by
      intro hjk
      have hle : ({i, j, k} : Finset (Fin 6)).card ≤ 2 := by
        have heq : ({i, j, k} : Finset (Fin 6)) = {i, j} := by ext x; simp [hjk]
        rw [heq]; exact card_pair_le_two i j
      omega
    rw [sum_insert hdisj_i, sum_pair hjk_ne,
      pairRowCard_comm M l i, pairRowCard_comm M l j, pairRowCard_comm M l k, add_assoc]
  have hbi := pairRowCard_add_commonRowGeThreeCard_le hs1 hs7 hcard hM hi_ne_l hil
  have hbj := pairRowCard_add_commonRowGeThreeCard_le hs1 hs7 hcard hM hj_ne_l hjl
  have hbk := pairRowCard_add_commonRowGeThreeCard_le hs1 hs7 hcard hM hk_ne_l hkl
  have hq_eq : rowCardOfFrq M 2 l + rowCardGeFrq M 3 l = q :=
    rowCardOfFrq_two_add_geThree_eq hM (cardColorSetOfFrq_one_eq_zero hq hs1 hcard hM) l
  omega

end ClaimsFiveAndSix

end Papers.arxiv_2009_06955
