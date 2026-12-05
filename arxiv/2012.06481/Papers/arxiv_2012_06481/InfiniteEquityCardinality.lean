module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2012_06481.InfiniteEquityHelpers
public import Papers.arxiv_2012_06481.MonotoneInvariance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Theorems 2 and 3 and Question 2: Cardinality Thresholds for Infinite Equity

Formalization of Theorems 2 and 3 (`\label{T2}` and `\label{T3}`) and Question 2 (`\label{Q2}`)
of Ram S. Dubey and Giorgio Laguzzi, *"Equitable preference relations on infinite utility streams"*
(`arXiv:2012.06481v1`).

## Main declarations

- `Papers.«arxiv-2012.06481».theorem2_tfae`, `theorem2_encard`, `question2_negative_mono`:
  equivalence between real-valued representability for `GE + M`, representability for `IE + M`,
  and `Y.Finite ∧ Y.ncard ≤ 5` (equivalently `Y.encard ≤ 5`).
- `Papers.«arxiv-2012.06481».theorem3_tfae`, `theorem3_encard`, `question2_negative`:
  equivalence between real-valued representability for `GE`, representability for `IE`, and
  `Y.Finite ∧ Y.ncard ≤ 7` (equivalently `Y.encard ≤ 7`).
- `Papers.«arxiv-2012.06481».motivatingDomain_threshold_witness`: concrete check on the six-element
  `motivatingDomain` separating non-monotone from monotone representability.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4 (lines 703–706): Question `\label{Q2}`.
  - Section 4.2 (lines 845–866) & Appendix (lines 1185–1333): Theorems `\label{T2}` and
    `\label{T3}`.

## Formalization notes

None for `GE`/`IE` in Theorems 2 and 3 (the GPD/IPD cardinality counterexamples and equal-step
repairs are formalized separately in `InfinitePigouDalton.lean`).
-/

public section

namespace Papers.arxiv_2012_06481

section TheoremsTwoAndThree

/-- **Theorem 2 (`\label{T2}`)**: For any `Y ⊆ ℝ`, the following are equivalent:
(i) there exists an SWF `W : (ℕ → Y) → ℝ` satisfying Generalized Equity and Monotonicity;
(ii) there exists an SWF `W : (ℕ → Y) → ℝ` satisfying Infinite Equity and Monotonicity;
(iii) `Y` is finite and `Y.ncard ≤ 5`. -/
theorem theorem2_tfae (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsGESWF W ∧ IsMonoSWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsMonoSWF W,
     Y.Finite ∧ Y.ncard ≤ 5].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hGE, hM⟩ ↦ ⟨W, hGE.isIE, hM⟩
  tfae_have 3 → 1 := fun ⟨hfin, hcard⟩ ↦ exists_swf_ge_mono_of_card_le_five hfin hcard
  tfae_have 2 → 3 := by
    rintro ⟨W, hIE, hMono⟩
    by_contra hnot
    have h6 : 6 ≤ Y.encard := by
      by_cases hfin : Y.Finite
      · have hgt : 5 < Y.ncard := Nat.lt_of_not_le fun h ↦ hnot ⟨hfin, h⟩
        rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hgt
      · have hinf : Y.Infinite := hfin
        rw [hinf.encard_eq]; exact le_top
    obtain ⟨f, hf⟩ := exists_strictMono_fin_of_encard 6 h6
    have hab : (f 0 : ℝ) < f 1 := hf (by decide : (0 : Fin 6) < 1)
    have hbc : (f 1 : ℝ) < f 2 := hf (by decide : (1 : Fin 6) < 2)
    have hcd : (f 2 : ℝ) < f 3 := hf (by decide : (2 : Fin 6) < 3)
    have hde : (f 3 : ℝ) < f 4 := hf (by decide : (3 : Fin 6) < 4)
    have hef : (f 4 : ℝ) < f 5 := hf (by decide : (4 : Fin 6) < 5)
    refine no_swf_mono_of_six_elts_aux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hab hef W hMono IsGEPair
      (fun u v h ↦ (strictPart_swfRel W v u).mp (hIE v u h))
      (t23_xr_lt_yr_ge (f 0) (f 0) (f 1) (f 1) (f 2) (f 3) (f 4) (f 5) hcd hde hef)
      (fun α z x ⟨t₀, ht₀⟩ hout hquad ↦ ⟨⟨t₀, ht₀⟩, fun t ht ↦ ?_, hout⟩)
    rcases hquad t ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by linarith [hab, h1, h2], by linarith [hbc, h2, h3], by linarith [hcd, h3, h4]⟩
    · exact Or.inr ⟨by linarith [hab, h1, h2], by linarith [hbc, h2, h3], by linarith [hcd, h3, h4]⟩
  tfae_finish

/-- **Theorem 2 (`encard` form, `\label{T2}`)**: `Y.encard ≤ 5` is equivalent to the existence of
a monotone SWF satisfying Generalized Equity (or Infinite Equity). -/
theorem theorem2_encard (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsGESWF W ∧ IsMonoSWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsMonoSWF W,
     Y.encard ≤ 5].TFAE := by
  have h := theorem2_tfae Y
  rw [← Set.encard_le_coe_iff_finite_ncard_le] at h
  exact h

/-- **Question 2 (Monotone case, `\label{Q2}`)**: Whenever `¬ (Y.Finite ∧ Y.ncard ≤ 5)`, no SWF on
`ℕ → Y` satisfies Infinite Equity and Monotonicity. -/
theorem question2_negative_mono {Y : Set ℝ} (h : ¬ (Y.Finite ∧ Y.ncard ≤ 5)) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W ∧ IsMonoSWF W :=
  fun hex ↦ h (((theorem2_tfae Y).out 2 3).mp hex)

/-- **Theorem 3 (`\label{T3}`)**: For any `Y ⊆ ℝ`, the following are equivalent:
(i) there exists an SWF `W : (ℕ → Y) → ℝ` satisfying Generalized Equity;
(ii) there exists an SWF `W : (ℕ → Y) → ℝ` satisfying Infinite Equity;
(iii) `Y` is finite and `Y.ncard ≤ 7`. -/
theorem theorem3_tfae (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsGESWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIESWF W,
     Y.Finite ∧ Y.ncard ≤ 7].TFAE := by
  tfae_have 1 → 2 := fun ⟨W, hGE⟩ ↦ ⟨W, hGE.isIE⟩
  tfae_have 3 → 1 := fun ⟨hfin, hcard⟩ ↦ exists_swf_ge_of_card_le_seven hfin hcard
  tfae_have 2 → 3 := by
    rintro ⟨W, hIE⟩
    by_contra hnot
    have h8 : 8 ≤ Y.encard := by
      by_cases hfin : Y.Finite
      · have hgt : 7 < Y.ncard := Nat.lt_of_not_le fun h ↦ hnot ⟨hfin, h⟩
        rw [← hfin.cast_ncard_eq]; exact Nat.cast_le.mpr hgt
      · have hinf : Y.Infinite := hfin
        rw [hinf.encard_eq]; exact le_top
    obtain ⟨f, hf⟩ := exists_strictMono_fin_of_encard 8 h8
    have h01 : (f 0 : ℝ) < f 1 := hf (by decide : (0 : Fin 8) < 1)
    have h12 : (f 1 : ℝ) < f 2 := hf (by decide : (1 : Fin 8) < 2)
    have h23 : (f 2 : ℝ) < f 3 := hf (by decide : (2 : Fin 8) < 3)
    have h34 : (f 3 : ℝ) < f 4 := hf (by decide : (3 : Fin 8) < 4)
    have h45 : (f 4 : ℝ) < f 5 := hf (by decide : (4 : Fin 8) < 5)
    have h56 : (f 5 : ℝ) < f 6 := hf (by decide : (5 : Fin 8) < 6)
    have h67 : (f 6 : ℝ) < f 7 := hf (by decide : (6 : Fin 8) < 7)
    refine no_swf_of_eight_elts_aux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) W IsGEPair
      (fun u v h ↦ (strictPart_swfRel W v u).mp (hIE v u h))
      (t23_xr_lt_yr_ge (f 0) (f 7) (f 1) (f 6) (f 2) (f 3) (f 4) (f 5) h23 h34 h45)
      (fun α x y ⟨t₀, ht₀⟩ hout hquad ↦ ⟨⟨t₀, ht₀⟩, fun t ht ↦ ?_, hout⟩)
    rcases hquad t ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by linarith [h01, h1, h2], by linarith [h12, h2, h3], by linarith [h23, h3, h4]⟩
    · exact Or.inr ⟨by linarith [h01, h1, h2], by linarith [h12, h2, h3], by linarith [h23, h3, h4]⟩
    · exact Or.inl ⟨by linarith [h45, h1, h2], by linarith [h56, h2, h3], by linarith [h67, h3, h4]⟩
    · exact Or.inr ⟨by linarith [h45, h1, h2], by linarith [h56, h2, h3], by linarith [h67, h3, h4]⟩
  tfae_finish

/-- **Theorem 3 (`encard` form, `\label{T3}`)**: `Y.encard ≤ 7` is equivalent to the existence of
an SWF satisfying Generalized Equity (or Infinite Equity). -/
theorem theorem3_encard (Y : Set ℝ) :
    [∃ W : (ℕ → Y) → ℝ, IsGESWF W,
     ∃ W : (ℕ → Y) → ℝ, IsIESWF W,
     Y.encard ≤ 7].TFAE := by
  have h := theorem3_tfae Y
  rw [← Set.encard_le_coe_iff_finite_ncard_le] at h
  exact h

/-- **Question 2 (`\label{Q2}`)**: Whenever `¬ (Y.Finite ∧ Y.ncard ≤ 7)`, no SWF on `ℕ → Y`
satisfies Infinite Equity. -/
theorem question2_negative {Y : Set ℝ} (h : ¬ (Y.Finite ∧ Y.ncard ≤ 7)) :
    ¬ ∃ W : (ℕ → Y) → ℝ, IsIESWF W :=
  fun hex ↦ h (((theorem3_tfae Y).out 2 3).mp hex)

/-- On the 6-element domain `motivatingDomain = {0, 0.1, 0.25, 0.6, 0.75, 1}`, an SWF satisfying
Generalized Equity exists (`|Y| = 6 ≤ 7`), whereas no monotone SWF satisfies Infinite Equity
(`|Y| = 6 > 5`). -/
theorem motivatingDomain_threshold_witness :
    (∃ W : (ℕ → motivatingDomain) → ℝ, IsGESWF W) ∧
      (¬ ∃ W : (ℕ → motivatingDomain) → ℝ, IsIESWF W ∧ IsMonoSWF W) := by
  have hmem : ∀ x ∈ motivatingDomain, x ∈ ({(0 : ℝ), 0.1, 0.25, 0.6, 0.75, 1} : Finset ℝ) := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hmem' : ∀ x ∈ (({(0 : ℝ), 0.1, 0.25, 0.6, 0.75, 1} : Finset ℝ) : Set ℝ),
      x ∈ motivatingDomain := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    exact hx
  have heq : motivatingDomain = (({(0 : ℝ), 0.1, 0.25, 0.6, 0.75, 1} : Finset ℝ) : Set ℝ) :=
    Set.Subset.antisymm hmem hmem'
  have hfin : motivatingDomain.Finite := by
    rw [heq]; exact Finset.finite_toSet _
  have hcard : motivatingDomain.ncard = 6 := by
    rw [heq, Set.ncard_coe_finset]
    have h0 : (0 : ℝ) ∉ ({0.1, 0.25, 0.6, 0.75, 1} : Finset ℝ) := by norm_num
    have h1 : (0.1 : ℝ) ∉ ({0.25, 0.6, 0.75, 1} : Finset ℝ) := by norm_num
    have h2 : (0.25 : ℝ) ∉ ({0.6, 0.75, 1} : Finset ℝ) := by norm_num
    have h3 : (0.6 : ℝ) ∉ ({0.75, 1} : Finset ℝ) := by norm_num
    have h4 : (0.75 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    simp [Finset.card_insert_of_notMem, h0, h1, h2, h3, h4]
  have hle7 : motivatingDomain.Finite ∧ motivatingDomain.ncard ≤ 7 := ⟨hfin, by omega⟩
  have hge : ∃ W : (ℕ → motivatingDomain) → ℝ, IsGESWF W :=
    ((theorem3_tfae motivatingDomain).out 3 1).mp hle7
  have hno : ¬ ∃ W : (ℕ → motivatingDomain) → ℝ, IsIESWF W ∧ IsMonoSWF W :=
    question2_negative_mono (fun (h : motivatingDomain.Finite ∧ motivatingDomain.ncard ≤ 5) ↦
      by omega)
  exact ⟨hge, hno⟩

end TheoremsTwoAndThree

end Papers.arxiv_2012_06481
