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

public import Papers.arxiv_2009_06955.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Auxiliary Frequency, Excess, and Achromatic Number Bounds

This module formalizes the general auxiliary bounds on color frequencies, color excesses, matrix
excess, and the achromatic number of Cartesian products of complete graphs from Section 3 of
Mirko Horňák, *"The achromatic number of $K_6\square K_q$ equals $2q+3$ if $q\ge41$ is odd"*
(`arXiv:2009.06955`). All results are proved from `Papers.arxiv_2009_06955.Defs`
under standard Lean axioms.

## Main declarations

- **General frequency and excess bounds**: `frq_le_min`, `one_le_frq`, `zero_le_colorExcess`,
  `frq_mul_card_le`, `card_le_mul_div_of_frq_eq_minFrq`.
- **Excess monotonicity and matrix excess realization**: `colorExcess_le_of_frq_le`,
  `matrixExcess_eq_colorExcess_of_frq_eq_minFrq`.
- **Upper bounds on $\mathrm{achr}(K_p \square K_q)$ and $\mathrm{achr}(K_6 \square K_q)$**:
  `achromaticNumber_completeGraph_boxProd_le`, `achromaticNumber_completeGraph_six_boxProd_le`.

## Source correspondence

Corresponds to Section 3 (lines 166–215) of `main.tex` (`arXiv:2009.06955`):
- Lemma 5: `frq_le_min`, `one_le_frq`, `zero_le_colorExcess`,
  `frq_mul_card_le`, `card_le_mul_div_of_frq_eq_minFrq`.
- Lemma 6: `colorExcess_le_of_frq_le`,
  `matrixExcess_eq_colorExcess_of_frq_eq_minFrq`.
- Lemma 7: `achromaticNumber_completeGraph_boxProd_le`.
- Corollary 8: `achromaticNumber_completeGraph_six_boxProd_le`.
-/

public section

namespace Papers.arxiv_2009_06955

open SimpleGraph Finset

/-! ### 1. General Frequency and Excess Bounds -/

section BasicBounds

variable {p q : ℕ} {C : Type*}

/-- Every color in a proper complete `p × q` matrix has frequency at most `min p q`. -/
theorem frq_le_min [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) (γ : C) :
    frq M γ ≤ min p q := by
  have hcol : frq M γ ≤ q := by
    rw [← coveredColsCard_singleton hM γ, coveredColsCard_def]
    simpa using card_le_univ (coveredCols M {γ})
  exact le_min (frq_le_rows M γ) hcol

/-- When `p, q ≥ 1`, every color in a proper complete `p × q` matrix occurs at least once. -/
theorem one_le_frq [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hM : IsProperCompleteMatrix M) (γ : C) :
    1 ≤ frq M γ := by
  rw [frq_def]
  refine card_pos.mpr ?_
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin q := ⟨0, hq⟩
  by_cases hγ : γ = M i₀ j₀
  · exact ⟨i₀, mem_rowSet_iff.mpr ⟨j₀, hγ.symm⟩⟩
  · rcases hM.good_pair hγ with ⟨i, j₁, _, h₁, _⟩ | ⟨j, i₁, _, h₁, _⟩
    · exact ⟨i, mem_rowSet_iff.mpr ⟨j₁, h₁⟩⟩
    · exact ⟨i₁, mem_rowSet_iff.mpr ⟨j, h₁⟩⟩

private lemma card_fin_lt {n l : ℕ} (hl : l ≤ n) :
    (univ.filter (fun i : Fin n ↦ i.val < l)).card = l := by
  have heq :
      univ.filter (fun i : Fin n ↦ i.val < l) = (univ : Finset (Fin l)).image (Fin.castLE hl) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩
  rw [heq, card_image_of_injective _ (Fin.castLE_injective hl), card_univ, Fintype.card_fin]

private lemma rowSet_eq_of_diag_eq [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    {γ : C} {l : ℕ} (hl_frq : frq M γ = l) (hl_p : l ≤ p) (hl_q : l ≤ q)
    (hdiag : ∀ (t : ℕ) (ht_p : t < p) (ht_q : t < q), t < l → M ⟨t, ht_p⟩ ⟨t, ht_q⟩ = γ) :
    rowSet M γ = univ.filter (fun i : Fin p ↦ i.val < l) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [mem_rowSet_iff]
    refine ⟨⟨i.val, lt_of_lt_of_le hi hl_q⟩, ?_⟩
    simpa using hdiag i.val i.isLt (lt_of_lt_of_le hi hl_q) hi
  · rw [card_fin_lt hl_p, ← frq_def, hl_frq]

private lemma coveredCols_eq_of_diag_eq [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) {γ : C} {l : ℕ} (hl_frq : frq M γ = l)
    (hl_p : l ≤ p) (hl_q : l ≤ q)
    (hdiag : ∀ (t : ℕ) (ht_p : t < p) (ht_q : t < q), t < l → M ⟨t, ht_p⟩ ⟨t, ht_q⟩ = γ) :
    coveredCols M {γ} = univ.filter (fun j : Fin q ↦ j.val < l) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [mem_coveredCols_iff]
    refine ⟨⟨j.val, lt_of_lt_of_le hj hl_p⟩, ?_⟩
    simpa using hdiag j.val (lt_of_lt_of_le hj hl_p) j.isLt hj
  · rw [card_fin_lt hl_q, ← coveredColsCard_def, coveredColsCard_singleton hM γ, hl_frq]

private lemma card_cross_positions {p q l : ℕ} (hl_p : l ≤ p) (hl_q : l ≤ q) :
    (univ.filter (fun x : Fin p × Fin q ↦ (x.1.val < l ∨ x.2.val < l) ∧ x.1.val ≠ x.2.val)).card =
      l * (q - 1) + l * (p - l) := by
  classical
  let S : Finset (Fin p × Fin q) :=
    univ.filter (fun x ↦ (x.1.val < l ∨ x.2.val < l) ∧ x.1.val ≠ x.2.val)
  let S₁ : Finset (Fin p × Fin q) :=
    univ.filter (fun x ↦ x.1.val < l ∧ x.1.val ≠ x.2.val)
  let S₂ : Finset (Fin p × Fin q) :=
    univ.filter (fun x ↦ l ≤ x.1.val ∧ x.2.val < l)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hx₁ hx₂
    omega
  have hunion : S = S₁ ∪ S₂ := by
    ext x
    simp only [S, S₁, S₂, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h12, hne⟩
      rcases h12 with h1 | h2
      · exact Or.inl ⟨h1, hne⟩
      · by_cases h1 : x.1.val < l
        · exact Or.inl ⟨h1, hne⟩
        · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, hne⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, hne⟩
      · exact ⟨Or.inr h2, by omega⟩
  have hS₁ : S₁.card = l * (q - 1) := by
    calc
      S₁.card = ∑ x ∈ (univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)),
          if x.1.val < l ∧ x.1.val ≠ x.2.val then 1 else 0 := by
        rw [univ_product_univ, card_filter]
      _ = ∑ i : Fin p, ∑ j : Fin q, if i.val < l ∧ i.val ≠ j.val then 1 else 0 :=
        sum_product _ _ _
      _ = ∑ i : Fin p, if i.val < l then q - 1 else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.val < l
        · have hiq : i.val < q := lt_of_lt_of_le hi hl_q
          have hsub : univ.filter (fun j : Fin q ↦ i.val ≠ j.val) =
              univ.erase ⟨i.val, hiq⟩ := by
            ext j
            simp [Fin.ext_iff, ne_comm]
          have hsum : (∑ j : Fin q, if i.val < l ∧ i.val ≠ j.val then 1 else 0) =
              (univ.erase (⟨i.val, hiq⟩ : Fin q)).card := by
            simp only [hi, true_and, ← card_filter, hsub]
          rw [hsum, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          simp only [hi, ↓reduceIte]
        · simp [hi]
      _ = ∑ _i ∈ univ.filter (fun i : Fin p ↦ i.val < l), (q - 1) := by
        rw [sum_filter]
      _ = l * (q - 1) := by
        rw [sum_const, smul_eq_mul, card_fin_lt hl_p]
  have hS₂ : S₂.card = l * (p - l) := by
    let A : Finset (Fin p) := univ.filter (fun i : Fin p ↦ l ≤ i.val)
    let B : Finset (Fin q) := univ.filter (fun j : Fin q ↦ j.val < l)
    have hprod : S₂ = A ×ˢ B := by
      ext ⟨i, j⟩
      simp [S₂, A, B]
    have hA_eq : A = univ \ univ.filter (fun i : Fin p ↦ i.val < l) := by
      ext i
      simp only [A, mem_sdiff, mem_filter, mem_univ, true_and]
      omega
    have hA_card : A.card = p - l := by
      rw [hA_eq, card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_fin_lt hl_p]
    rw [hprod, card_product, hA_card, card_fin_lt hl_q, mul_comm]
  change S.card = l * (q - 1) + l * (p - l)
  rw [hunion, card_union_of_disjoint hdisj, hS₁, hS₂]

/-- Every color in a proper complete `p × q` matrix (`p, q ≥ 1`) has nonnegative excess. -/
theorem zero_le_colorExcess [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (_hp : 1 ≤ p) (hq : 1 ≤ q) (hM : IsProperCompleteMatrix M) (γ : C) :
    0 ≤ colorExcess M γ := by
  let l := frq M γ
  have hl_p : l ≤ p := frq_le_rows M γ
  have hl_q : l ≤ q := (frq_le_min hM γ).trans (min_le_right p q)
  obtain ⟨ρ, σ, hdiag⟩ := exists_perm_diag_eq hM γ
  let M' := reindexMatrix M ρ σ
  have hM' : IsProperCompleteMatrix M' := hM.reindex ρ σ
  have hfrq' : frq M' γ = l := frq_reindexMatrix M ρ σ γ
  have hrow' : rowSet M' γ = univ.filter (fun i : Fin p ↦ i.val < l) :=
    rowSet_eq_of_diag_eq hfrq' hl_p hl_q hdiag
  have hcol' : coveredCols M' {γ} = univ.filter (fun j : Fin q ↦ j.val < l) :=
    coveredCols_eq_of_diag_eq hM' hfrq' hl_p hl_q hdiag
  let S : Finset (Fin p × Fin q) :=
    univ.filter (fun x ↦ (x.1.val < l ∨ x.2.val < l) ∧ x.1.val ≠ x.2.val)
  have hcover : univ.erase γ ⊆ S.image (fun x ↦ M' x.1 x.2) := by
    intro δ hδ
    have hne : γ ≠ δ := (mem_erase.mp hδ).1.symm
    rw [mem_image]
    rcases hM'.good_pair hne with ⟨i, j₁, j₂, h₁, h₂⟩ | ⟨j, i₁, i₂, h₁, h₂⟩
    · have hi_mem : i ∈ rowSet M' γ := mem_rowSet_iff.mpr ⟨j₁, h₁⟩
      rw [hrow', mem_filter] at hi_mem
      have hi_lt : i.val < l := hi_mem.2
      have hi_q : i.val < q := lt_of_lt_of_le hi_lt hl_q
      have hdiag_i : M' i ⟨i.val, hi_q⟩ = γ := by
        simpa only [Fin.eta] using hdiag i.val i.isLt hi_q hi_lt
      have hj₁ : j₁ = ⟨i.val, hi_q⟩ := hM'.row_injective i (h₁.trans hdiag_i.symm)
      have hj_ne : j₂ ≠ j₁ := fun heq ↦ hne (h₁.symm.trans (heq ▸ h₂))
      have hne_val : i.val ≠ j₂.val := by
        intro heq
        apply hj_ne
        rw [hj₁]
        exact Fin.ext heq.symm
      exact ⟨(i, j₂), mem_filter.mpr ⟨mem_univ _, Or.inl hi_lt, hne_val⟩, h₂⟩
    · have hj_mem : j ∈ coveredCols M' {γ} := mem_coveredCols_iff.mpr ⟨i₁, by simp [h₁]⟩
      rw [hcol', mem_filter] at hj_mem
      have hj_lt : j.val < l := hj_mem.2
      have hj_p : j.val < p := lt_of_lt_of_le hj_lt hl_p
      have hdiag_j : M' ⟨j.val, hj_p⟩ j = γ := by
        simpa only [Fin.eta] using hdiag j.val hj_p j.isLt hj_lt
      have hi₁ : i₁ = ⟨j.val, hj_p⟩ := hM'.col_injective j (h₁.trans hdiag_j.symm)
      have hi_ne : i₂ ≠ i₁ := fun heq ↦ hne (h₁.symm.trans (heq ▸ h₂))
      have hne_val : i₂.val ≠ j.val := by
        intro heq
        apply hi_ne
        rw [hi₁]
        exact Fin.ext heq
      exact ⟨(i₂, j), mem_filter.mpr ⟨mem_univ _, Or.inr hj_lt, hne_val⟩, h₂⟩
  have hcard_le : Fintype.card C - 1 ≤ l * (q - 1) + l * (p - l) := by
    calc
      Fintype.card C - 1 = (univ.erase γ).card := by
        rw [card_erase_of_mem (mem_univ γ), card_univ]
      _ ≤ (S.image (fun x ↦ M' x.1 x.2)).card := card_le_card hcover
      _ ≤ S.card := card_image_le
      _ = l * (q - 1) + l * (p - l) := card_cross_positions hl_p hl_q
  have hcard_pos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨γ⟩
  have hcard_int : (Fintype.card C : ℤ) - 1 ≤ (l : ℤ) * ((p : ℤ) + (q : ℤ) - (l : ℤ) - 1) := by
    have hz : ((Fintype.card C - 1 : ℕ) : ℤ) ≤ ((l * (q - 1) + l * (p - l) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hcard_le
    zify [hcard_pos, hq, hl_p] at hz
    linarith
  rw [colorExcess_def]
  change 0 ≤ (l : ℤ) * ((p : ℤ) + (q : ℤ) - (l : ℤ) - 1) - ((Fintype.card C : ℤ) - 1)
  linarith

/-- Product bound for minimum color frequency in a proper complete matrix:
`frq M γ * Fintype.card C ≤ p * q` when `frq M γ = minFrq M`. -/
theorem frq_mul_card_le [Fintype C] [Nonempty C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) {γ : C} (hγ : frq M γ = minFrq M) :
    frq M γ * Fintype.card C ≤ p * q := by
  calc
    frq M γ * Fintype.card C
        = frq M γ * ∑ l ∈ Icc 0 p, cardColorSetOfFrq M l := by rw [sum_cardColorSetOfFrq]
    _ = ∑ l ∈ Icc 0 p, frq M γ * cardColorSetOfFrq M l := mul_sum _ _ _
    _ ≤ ∑ l ∈ Icc 0 p, l * cardColorSetOfFrq M l := by
      refine sum_le_sum fun l _ ↦ ?_
      by_cases hc : cardColorSetOfFrq M l = 0
      · simp [hc]
      · have hne : (colorSetOfFrq M l).Nonempty := by
          rw [← card_pos, ← cardColorSetOfFrq_def]
          exact Nat.pos_of_ne_zero hc
        obtain ⟨δ, hδ⟩ := hne
        have hfrq_δ : frq M δ = l := mem_colorSetOfFrq_iff.mp hδ
        have hle : frq M γ ≤ l := by
          rw [hγ, ← hfrq_δ]
          exact minFrq_le M δ
        exact Nat.mul_le_mul_right _ hle
    _ = p * q := sum_mul_cardColorSetOfFrq hM

/-- Floor division upper bound on the palette size: `|C| ≤ (p * q) / frq M γ` when `p, q ≥ 1`
and `frq M γ = minFrq M`. -/
theorem card_le_mul_div_of_frq_eq_minFrq [Fintype C] [Nonempty C] [DecidableEq C]
    {M : Matrix (Fin p) (Fin q) C} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hM : IsProperCompleteMatrix M) {γ : C} (hγ : frq M γ = minFrq M) :
    Fintype.card C ≤ (p * q) / frq M γ := by
  have hpos : 0 < frq M γ := one_le_frq hp hq hM γ
  refine (Nat.le_div_iff_mul_le hpos).mpr ?_
  rw [mul_comm]
  exact frq_mul_card_le hM hγ

end BasicBounds

/-! ### 2. Excess Monotonicity and Matrix Excess -/

section Excess

variable {p q : ℕ} {C : Type*}

/-- Excess is monotone in color frequency: `frq M β ≤ frq M α` implies
`colorExcess M β ≤ colorExcess M α`. -/
theorem colorExcess_le_of_frq_le [Fintype C] [DecidableEq C] {M : Matrix (Fin p) (Fin q) C}
    (hM : IsProperCompleteMatrix M) {α β : C} (_hpos : 1 ≤ frq M β)
    (hle : frq M β ≤ frq M α) :
    colorExcess M β ≤ colorExcess M α := by
  let k : ℕ := frq M α
  let l : ℕ := frq M β
  have hk_min : k ≤ min p q := frq_le_min hM α
  have hk_p : k ≤ p := hk_min.trans (min_le_left p q)
  have hk_q : k ≤ q := hk_min.trans (min_le_right p q)
  rw [colorExcess_def, colorExcess_def]
  change (l : ℤ) * ((p : ℤ) + (q : ℤ) - (l : ℤ) - 1) - ((Fintype.card C : ℤ) - 1) ≤
    (k : ℤ) * ((p : ℤ) + (q : ℤ) - (k : ℤ) - 1) - ((Fintype.card C : ℤ) - 1)
  rcases eq_or_lt_of_le hle with heq | hlt
  · change l = k at heq
    rw [heq]
  · have hkl : (l : ℤ) + 1 ≤ (k : ℤ) := by omega
    have h2k : 2 * (k : ℤ) ≤ (p : ℤ) + (q : ℤ) := by omega
    have h1 : 0 ≤ (k : ℤ) - (l : ℤ) := by omega
    have h2 : 0 ≤ (p : ℤ) + (q : ℤ) - 1 - (k : ℤ) - (l : ℤ) := by omega
    have hprod : 0 ≤ ((k : ℤ) - (l : ℤ)) * ((p : ℤ) + (q : ℤ) - 1 - (k : ℤ) - (l : ℤ)) :=
      mul_nonneg h1 h2
    linarith

/-- The excess of a matrix `M ∈ M(p, q, C)` (`p, q ≥ 1`) equals `colorExcess M γ` for any color
`γ` of minimum frequency `frq M γ = minFrq M`. -/
theorem matrixExcess_eq_colorExcess_of_frq_eq_minFrq [Fintype C] [Nonempty C] [DecidableEq C]
    {M : Matrix (Fin p) (Fin q) C} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hM : IsProperCompleteMatrix M) {γ : C} (hγ : frq M γ = minFrq M) :
    matrixExcess M = colorExcess M γ := by
  rw [matrixExcess_def]
  refine le_antisymm (inf'_le (f := colorExcess M) (mem_univ γ)) ?_
  refine (le_inf'_iff univ_nonempty (colorExcess M)).mpr fun α _ ↦ ?_
  exact colorExcess_le_of_frq_le hM (one_le_frq hp hq hM γ) (hγ ▸ minFrq_le M α)

end Excess

/-! ### 3. General Upper Bound on $\mathrm{achr}(K_p \square K_q)$ and $K_6 \square K_q$ -/

section GraphBounds

/-- General upper bound on the achromatic number of `K_p □ K_q` for `1 ≤ p ≤ q`. -/
theorem achromaticNumber_completeGraph_boxProd_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p ≤ q) :
    achromaticNumber (completeGraph (Fin p) □ completeGraph (Fin q)) ≤
      ((Finset.Icc 1 p).sup (fun l ↦ min (l * (p + q - l - 1) + 1) ((p * q) / l)) : ℕ) := by
  rw [achromaticNumber_le_iff]
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Nat.zero_le _
  · obtain ⟨⟨M, hM⟩⟩ := (completeColorable_boxProd_iff_nonempty hp hq).mp hm
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    obtain ⟨γ, hγ⟩ := exists_frq_eq_minFrq M
    let l : ℕ := frq M γ
    have hl_one : 1 ≤ l := one_le_frq hp hq hM γ
    have hl_p : l ≤ p := min_eq_left hpq ▸ frq_le_min hM γ
    have hl_mem : l ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hl_one, hl_p⟩
    have hm_exc : m ≤ l * (p + q - l - 1) + 1 := by
      have hex := zero_le_colorExcess hp hq hM γ
      rw [colorExcess_def] at hex
      change 0 ≤ (l : ℤ) * ((p : ℤ) + (q : ℤ) - (l : ℤ) - 1) -
        ((Fintype.card (Fin m) : ℤ) - 1) at hex
      rw [Fintype.card_fin] at hex
      have hm_int : (m : ℤ) ≤ (l : ℤ) * ((p : ℤ) + (q : ℤ) - (l : ℤ) - 1) + 1 := by linarith
      have h1 : 1 ≤ p + q - l := by omega
      have h2 : l ≤ p + q := by omega
      have hcast : ((p + q - l - 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) - (l : ℤ) - 1 := by
        zify [h1, h2]
      have hm_nat_int : (m : ℤ) ≤ ((l * (p + q - l - 1) + 1 : ℕ) : ℤ) := by
        push_cast
        rw [hcast]
        exact hm_int
      exact Int.ofNat_le.mp hm_nat_int
    have hm_div : m ≤ (p * q) / l := by
      have hdiv := card_le_mul_div_of_frq_eq_minFrq hp hq hM hγ
      rwa [Fintype.card_fin] at hdiv
    refine le_trans (le_min hm_exc hm_div) ?_
    exact Finset.le_sup (f := fun l ↦ min (l * (p + q - l - 1) + 1) ((p * q) / l)) hl_mem

/-- For `q ≥ 7`, `achr(K_6 □ K_q) ≤ 2q + 7`. -/
theorem achromaticNumber_completeGraph_six_boxProd_le {q : ℕ} (hq : 7 ≤ q) :
    achromaticNumber (completeGraph (Fin 6) □ completeGraph (Fin q)) ≤ ((2 * q + 7 : ℕ) : ℕ∞) := by
  have hgen := achromaticNumber_completeGraph_boxProd_le (by omega : 1 ≤ 6)
    (by omega : 1 ≤ q) (by omega : 6 ≤ q)
  refine hgen.trans (Nat.cast_le.mpr ?_)
  refine Finset.sup_le fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rcases hl with ⟨hl1, hl6⟩
  interval_cases l
  · exact min_le_of_left_le (by omega)
  · exact min_le_of_left_le (by omega)
  · refine min_le_of_right_le ?_
    exact Nat.div_le_of_le_mul (by omega)
  · refine min_le_of_right_le ?_
    exact Nat.div_le_of_le_mul (by omega)
  · refine min_le_of_right_le ?_
    exact Nat.div_le_of_le_mul (by omega)
  · refine min_le_of_right_le ?_
    exact Nat.div_le_of_le_mul (by omega)

end GraphBounds

end Papers.arxiv_2009_06955
