module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03821.BeyeneMantaci
public import Papers.arxiv_2007_03821.TwoRunsRecurrence
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations and Maximal Run Bounds for Flattened Partitions

Formalizes the introductory examples (Section 1) and the recurrence relations, maximal run count,
and generating function from Section 2.1 of `main.tex`
(`arXiv:2007.03821v1`), under standard Lean axioms:

- Introductory examples (`main.tex:125, 127`): ascent/descent sets of `526134`, right-to-left
  minima of `1246357`, flattened partition `139278456` with `3` runs, and non-flattened
  `139456287`.
- Theorem  / `\eqref{mum1}` (`flattenedCount_eq_sum_sub_one`) and its `n = 6, k = 3`
  example (`main.tex:197-211`).
- Proposition  / `\eqref{ks}` and its Corollary (`maxFlattenedRuns_succ_succ`,
  `maxFlattenedRuns_eq_div`, `four_mul_maxFlattenedRuns_eq`, `maxFlattenedRuns_cast_eq`), together
  with the repaired OGF `maxFlattenedRunsOgf` (`X / ((1 - X)^2 (1 + X))`) and disproof of the
  source's unshifted OGF `1 / ((1 - X)^2 (1 + X))` (`maxFlattenedRunsOgf_ne_source_inv`).
- Theorem  (`kSetSuccEquiv`, `card_kSet_eq`): `|\mathcal{K}_{n,k}| = k f_{n-1,k}`
  for `1 ≤ k < n`.
- Theorem  (`flattenedCount_eq_mul_add_mul`):
  `f_{n,k} = k f_{n-1,k} + (n - 2) f_{n-2,k-1}` for `1 ≤ k < n`.
- Repaired Corollary  (`mul_flattenedCount_eq_sum`) for `2 ≤ k ≤ n` and erratum
  disproof at `k = 1` (`not_cor_uu_at_one`, `not_cor_uu_at_two_one`).
- Table 1 (`tab:t1`) values (`table_t1_values`) and Eulerian-number identification for column
  `k = 2` (`flattenedCount_two_eq`, `flattenedCount_two_eq_eulerianNumber`, OEIS `A000295`).

## Main declarations

- `Papers.arxiv_2007_03821.perm526134`, `Papers.arxiv_2007_03821.perm1246357`,
  `Papers.arxiv_2007_03821.perm139278456`, `Papers.arxiv_2007_03821.perm139456287`.
- `Papers.arxiv_2007_03821.flattenedCount_eq_sum_sub_one`.
- `Papers.arxiv_2007_03821.maxFlattenedRuns_succ_succ`,
  `Papers.arxiv_2007_03821.maxFlattenedRuns_eq_div`,
  `Papers.arxiv_2007_03821.maxFlattenedRunsOgf`,
  `Papers.arxiv_2007_03821.maxFlattenedRunsOgf_eq`,
  `Papers.arxiv_2007_03821.maxFlattenedRunsOgf_ne_source_inv`.
- `Papers.arxiv_2007_03821.kSetSuccEquiv`, `Papers.arxiv_2007_03821.card_kSet_eq`,
  `Papers.arxiv_2007_03821.flattenedCount_eq_mul_add_mul`,
  `Papers.arxiv_2007_03821.mul_flattenedCount_eq_sum`,
  `Papers.arxiv_2007_03821.not_cor_uu_at_one`.
- `Papers.arxiv_2007_03821.flattenedCount_two_eq`,
  `Papers.arxiv_2007_03821.flattenedCount_two_eq_eulerianNumber`,
  `Papers.arxiv_2007_03821.table_t1_values`.

## Source correspondence

- `main.tex` (v1):
  - Section 1 (`main.tex:125-149`): introductory examples, Table 1, and `k = 2`
    Eulerian numbers (`A000295`).
  - Section 2.1 (`main.tex:197-284`): Theorem  (`\eqref{mum1}`), Example (`n=6,k=3`),
    Proposition , Corollary (`main.tex:222-224`), Theorem ,
    Theorem , and Corollary .

## Formalization Notes

- Corollary (`main.tex:222-224`) states the OGF `Y(x) = ∑_{n ≥ 0} a_n x^n` equals
  `1 / ((1 - x)^2 (1 + x))`, which omits the factor `x` since `a_0 = 0, a_1 = 1`; the true OGF
  is `x / ((1 - x)^2 (1 + x))` (`one_sub_sq_mul_one_add_mul_maxFlattenedRunsOgf`,
  `maxFlattenedRunsOgf_eq`, `maxFlattenedRunsOgf_ne_source_inv`).
- Corollary  (`main.tex:275-279`) asserts `1 ≤ k < n`, which fails at `k = 1` for
  every `n ≥ 2` (`1 * f_{n,1} = 1 ≠ 0`); it holds for `2 ≤ k ≤ n` (`mul_flattenedCount_eq_sum`,
  `not_cor_uu_at_one`).
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

attribute [local instance] instDecidablePredIsRunStartAt instDecidablePredIsFlattened
  instDecidablePredIsKType

/-! ### 1. Introductory examples (`main.tex` lines 125 and 127) -/

section IntroExamples

/-- The permutation `526134` on `Fin 6` (`![4, 1, 5, 0, 2, 3]`). -/
def perm526134 : Perm (Fin 6) where
  toFun := ![4, 1, 5, 0, 2, 3]
  invFun := ![3, 1, 4, 5, 0, 2]
  left_inv := by decide
  right_inv := by decide

/-- Ascents of `526134` occur at positions `1, 3, 4` (`2, 4, 5` in 1-indexed notation). -/
theorem perm526134_ascentSet : perm526134.ascentSet = {1, 3, 4} := by
  decide

/-- Descents of `526134` occur at positions `0, 2` (`1, 3` in 1-indexed notation). -/
theorem perm526134_descentSet : perm526134.descentSet = {0, 2} := by
  decide

/-- The final element (`perm526134 5 = 3`, i.e. `4` at position `6`) is neither an ascent nor a
descent. -/
theorem perm526134_last_neither :
    perm526134 5 = 3 ∧ ¬ perm526134.IsAscentAt 5 ∧ ¬ perm526134.IsDescentAt 5 := by
  rw [← Equiv.Perm.mem_ascentSet_iff, ← Equiv.Perm.mem_descentSet_iff,
    perm526134_ascentSet, perm526134_descentSet]
  decide

/-- The permutation `1246357` on `Fin 7` (`![0, 1, 3, 5, 2, 4, 6]`). -/
def perm1246357 : Perm (Fin 7) where
  toFun := ![0, 1, 3, 5, 2, 4, 6]
  invFun := ![0, 1, 4, 2, 5, 3, 6]
  left_inv := by decide
  right_inv := by decide

/-- Right-to-left minimum positions of `1246357` are `{0, 1, 4, 5, 6}`. -/
theorem perm1246357_rminSet : perm1246357.rminSet = {0, 1, 4, 5, 6} := by
  decide

/-- Right-to-left minimum values of `1246357` are `{0, 1, 2, 4, 6}` (`{1, 2, 3, 5, 7}` in
1-indexed notation). -/
theorem perm1246357_rmin_values : perm1246357.rminSet.image perm1246357 = {0, 1, 2, 4, 6} := by
  decide

/-- The permutation `139278456` on `Fin 9` (`![0, 2, 8, 1, 6, 7, 3, 4, 5]`). -/
def perm139278456 : Perm (Fin 9) where
  toFun := ![0, 2, 8, 1, 6, 7, 3, 4, 5]
  invFun := ![0, 3, 1, 6, 7, 8, 4, 5, 2]
  left_inv := by decide
  right_inv := by decide

/-- `139278456` has run-starting positions `{0, 3, 6}`. -/
theorem runStartSet_perm139278456 : runStartSet perm139278456 = {0, 3, 6} := by
  ext i
  rw [mem_runStartSet_iff]
  refine Fin.cases (by simp) (fun j ↦ ?_) i
  rw [isRunStartAt_succ_iff]
  fin_cases j <;> decide

/-- `139278456` is a flattened partition. -/
theorem isFlattened_perm139278456 : IsFlattened perm139278456 := by
  rw [isFlattened_iff]
  intro i j hij hi hj
  have hi' : i ∈ runStartSet perm139278456 := (mem_runStartSet_iff _ i).mpr hi
  have hj' : j ∈ runStartSet perm139278456 := (mem_runStartSet_iff _ j).mpr hj
  rw [runStartSet_perm139278456] at hi' hj'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    first | exact absurd hij (by decide) | decide

/-- `139278456` has `3` runs. -/
theorem runCount_perm139278456 : runCount perm139278456 = 3 := by
  rw [runCount_def, runStartSet_perm139278456]
  decide

/-- The permutation `139456287` on `Fin 9` (`![0, 2, 8, 3, 4, 5, 1, 7, 6]`). -/
def perm139456287 : Perm (Fin 9) where
  toFun := ![0, 2, 8, 3, 4, 5, 1, 7, 6]
  invFun := ![0, 6, 1, 3, 4, 5, 8, 7, 2]
  left_inv := by decide
  right_inv := by decide

/-- `139456287` is not a flattened partition (run starts `{0, 3, 6, 8}` have values
`0, 3, 1, 6`). -/
theorem not_isFlattened_perm139456287 : ¬ IsFlattened perm139456287 := by
  intro hflat
  have h3 : IsRunStartAt perm139456287 3 := (isRunStartAt_succ_iff _ 2).mpr (by decide)
  have h6 : IsRunStartAt perm139456287 6 := (isRunStartAt_succ_iff _ 5).mpr (by decide)
  exact absurd ((isFlattened_iff perm139456287).mp hflat 3 6 (by decide) h3 h6) (by decide)

/-- `139456287` has run-starting positions `{0, 3, 6, 8}` and `4` runs. -/
theorem runCount_perm139456287 :
    runStartSet perm139456287 = {0, 3, 6, 8} ∧ runCount perm139456287 = 4 := by
  have hset : runStartSet perm139456287 = {0, 3, 6, 8} := by
    ext i
    rw [mem_runStartSet_iff]
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [isRunStartAt_succ_iff]
    fin_cases j <;> decide
  refine ⟨hset, ?_⟩
  rw [runCount_def, hset]
  decide

end IntroExamples

/-! ### 2. First-run recurrence ( / `\eqref{mum1}`) and example -/

section FirstRunRecurrence

private lemma card_posFinset_erase_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.erase (⟨0, hn⟩ : Fin n)).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma initRunSubset_mem_erase_powersetCard {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    initRunSubset n (n - 1 - m) ∈
      (Finset.univ.erase (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n)).powersetCard (n - 1 - m) := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun x hx ↦ ?_, card_initRunSubset (by omega)⟩
  rw [mem_initRunSubset_iff] at hx
  rw [Finset.mem_erase]
  exact ⟨fun h0 ↦ by have hv := congrArg Fin.val h0; dsimp at hv; omega, Finset.mem_univ x⟩

/-- **Theorem  (`\eqref{mum1}`)**: for all `2 ≤ k < n`,
`f_{n, k} = ∑ m ∈ Icc 1 (n - 2), ((n - 1).choose m - 1) * f_{m, k - 1}`. -/
theorem flattenedCount_eq_sum_sub_one {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    flattenedCount n k =
      ∑ m ∈ Finset.Icc 1 (n - 2), ((n - 1).choose m - 1) * flattenedCount m (k - 1) := by
  have hn3 : 3 ≤ n := by omega
  have h0_lt_n : 0 < n := by omega
  let U₀ : Finset (Fin n) := Finset.univ.erase ⟨0, h0_lt_n⟩
  let T : Finset (Σ m : ℕ, Finset (Fin n) × Perm (Fin m)) :=
    (Finset.Icc 1 (n - 2)).sigma fun m ↦
      ((U₀.powersetCard (n - 1 - m)).erase (initRunSubset n (n - 1 - m))) ×ˢ
        flattenedPermsRuns m (k - 1)
  have hT_card :
      T.card = ∑ m ∈ Finset.Icc 1 (n - 2), ((n - 1).choose m - 1) * flattenedCount m (k - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_b := Finset.mem_Icc.mp hm
    rw [Finset.card_product,
      Finset.card_erase_of_mem (initRunSubset_mem_erase_powersetCard hm_b.1 (by omega)),
      Finset.card_powersetCard, card_posFinset_erase_zero h0_lt_n,
      Nat.choose_symm (by omega : m ≤ n - 1), flattenedCount_def]
  rw [← hT_card, flattenedCount_def]
  symm
  let buildPerm : ∀ p ∈ T, Perm (Fin n) := fun p hp ↦
    have hm := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hSp_erase : p.2.1 ∈ (U₀.powersetCard (n - 1 - p.1)).erase
        (initRunSubset n (n - 1 - p.1)) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have hSp : p.2.1 ∈ U₀.powersetCard (n - 1 - p.1) := Finset.mem_of_mem_erase hSp_erase
    have h0 : (⟨0, h0_lt_n⟩ : Fin n) ∉ p.2.1 := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSp).1 hmem)).1 rfl
    have hSc : p.2.1.card = n - 1 - p.1 := (Finset.mem_powersetCard.mp hSp).2
    prefixCombine (by omega : p.1 < n) p.2.1 h0 hSc p.2.2
  refine Finset.card_bij buildPerm ?_ ?_ ?_
  · rintro ⟨m, S, τ⟩ hp
    dsimp only [buildPerm]
    have hm := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    dsimp only at hm
    have hSp_erase : S ∈ (U₀.powersetCard (n - 1 - m)).erase (initRunSubset n (n - 1 - m)) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have hτ : τ ∈ flattenedPermsRuns m (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).2
    have hSp := Finset.mem_of_mem_erase hSp_erase
    have hne : S ≠ initRunSubset n (n - 1 - m) := Finset.ne_of_mem_erase hSp_erase
    have h0 : (⟨0, h0_lt_n⟩ : Fin n) ∉ S := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSp).1 hmem)).1 rfl
    have hSc : S.card = n - 1 - m := (Finset.mem_powersetCard.mp hSp).2
    have hτf := ((mem_flattenedPermsRuns_iff τ).mp hτ).1
    have hτr := ((mem_flattenedPermsRuns_iff τ).mp hτ).2
    rw [mem_flattenedPermsRuns_iff]
    refine ⟨isFlattened_prefixCombine (by omega) S h0 hSc hτf, ?_⟩
    rw [runCount_prefixCombine_of_ne (by omega) hm.1 S h0 hSc hτf hne, hτr]
    omega
  · rintro ⟨m₁, S₁, τ₁⟩ hp₁ ⟨m₂, S₂, τ₂⟩ hp₂ heq
    dsimp only [buildPerm] at heq
    have hm₁ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
    have hm₂ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
    dsimp only at hm₁ hm₂
    have hSe₁ : S₁ ∈ (U₀.powersetCard (n - 1 - m₁)).erase (initRunSubset n (n - 1 - m₁)) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).1
    have hSe₂ : S₂ ∈ (U₀.powersetCard (n - 1 - m₂)).erase (initRunSubset n (n - 1 - m₂)) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).1
    have hτ₁ : τ₁ ∈ flattenedPermsRuns m₁ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).2
    have hτ₂ : τ₂ ∈ flattenedPermsRuns m₂ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).2
    have hne₁ : S₁ ≠ initRunSubset n (n - 1 - m₁) := Finset.ne_of_mem_erase hSe₁
    have hne₂ : S₂ ≠ initRunSubset n (n - 1 - m₂) := Finset.ne_of_mem_erase hSe₂
    have hSp₁ := Finset.mem_of_mem_erase hSe₁
    have hSp₂ := Finset.mem_of_mem_erase hSe₂
    have h0₁ : (⟨0, h0_lt_n⟩ : Fin n) ∉ S₁ := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSp₁).1 hmem)).1 rfl
    have h0₂ : (⟨0, h0_lt_n⟩ : Fin n) ∉ S₂ := fun hmem ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSp₂).1 hmem)).1 rfl
    have hS₁ : S₁.card = n - 1 - m₁ := (Finset.mem_powersetCard.mp hSp₁).2
    have hS₂ : S₂.card = n - 1 - m₂ := (Finset.mem_powersetCard.mp hSp₂).2
    have hτf₁ := ((mem_flattenedPermsRuns_iff τ₁).mp hτ₁).1
    have hτf₂ := ((mem_flattenedPermsRuns_iff τ₂).mp hτ₂).1
    have h2₁ : 2 ≤ runCount (prefixCombine (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁) := by
      rw [runCount_prefixCombine_of_ne (by omega) hm₁.1 S₁ h0₁ hS₁ hτf₁ hne₁,
        ((mem_flattenedPermsRuns_iff τ₁).mp hτ₁).2]
      omega
    have h2₂ : 2 ≤ runCount (prefixCombine (by omega : m₂ < n) S₂ h0₂ hS₂ τ₂) := by
      rw [runCount_prefixCombine_of_ne (by omega) hm₂.1 S₂ h0₂ hS₂ hτf₂ hne₂,
        ((mem_flattenedPermsRuns_iff τ₂).mp hτ₂).2]
      omega
    have hr₁ := secondRunStart_prefixCombine (by omega : m₁ < n) hm₁.1 S₁ h0₁ hS₁ hτf₁ hne₁ h2₁
    have hr₂ := secondRunStart_prefixCombine (by omega : m₂ < n) hm₂.1 S₂ h0₂ hS₂ hτf₂ hne₂ h2₂
    have hsec_eq :
        (secondRunStart (prefixCombine (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁) h2₁).val =
          (secondRunStart (prefixCombine (by omega : m₂ < n) S₂ h0₂ hS₂ τ₂) h2₂).val := by
      congr 1
      exact le_antisymm
        (secondRunStart_le _ h2₁ (zero_lt_secondRunStart _ h2₂)
          (heq.symm ▸ secondRunStart_isRunStartAt _ h2₂))
        (secondRunStart_le _ h2₂ (zero_lt_secondRunStart _ h2₁)
          (heq ▸ secondRunStart_isRunStartAt _ h2₁))
    rw [hr₁, hr₂] at hsec_eq
    dsimp only at hsec_eq
    have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    have hS_eq : S₁ = S₂ := by
      calc
        S₁ = Finset.univ.image (fun j : Fin (n - 1 - m₁) ↦
            prefixCombine (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁ ⟨j.val + 1, by omega⟩) :=
          (prefixCombine_image_prefix (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁).symm
        _ = Finset.univ.image (fun j : Fin (n - 1 - m₁) ↦
            prefixCombine (by omega : m₁ < n) S₂ h0₂ hS₂ τ₂ ⟨j.val + 1, by omega⟩) := by
          rw [heq]
        _ = S₂ := prefixCombine_image_prefix (by omega : m₁ < n) S₂ h0₂ hS₂ τ₂
    subst hS_eq
    have hτ_eq : τ₁ = τ₂ := by
      calc
        τ₁ = (prefixCombine (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁).blockStandardize
            (n - m₁) m₁ (by omega) :=
          (blockStandardize_prefixCombine (by omega : m₁ < n) S₁ h0₁ hS₁ τ₁).symm
        _ = (prefixCombine (by omega : m₁ < n) S₁ h0₂ hS₂ τ₂).blockStandardize
            (n - m₁) m₁ (by omega) := by
          rw [heq]
        _ = τ₂ := blockStandardize_prefixCombine (by omega : m₁ < n) S₁ h0₂ hS₂ τ₂
    subst hτ_eq
    rfl
  · intro σ hσ
    obtain ⟨hσf, hσr⟩ := (mem_flattenedPermsRuns_iff σ).mp hσ
    have h2 : 2 ≤ runCount σ := by omega
    let r := secondRunStart σ h2
    have hr2 : 2 ≤ r.val := two_le_secondRunStart hσf h2
    have hr_lt : r.val < n := r.isLt
    let m := n - r.val
    have hm_mem : m ∈ Finset.Icc 1 (n - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let S := Finset.univ.image (fun j : Fin (n - 1 - m) ↦
      σ ⟨j.val + 1, by have := j.isLt; omega⟩)
    have h0_eq : σ ⟨0, h0_lt_n⟩ = ⟨0, h0_lt_n⟩ := by
      rcases n with _ | n'
      · omega
      · exact apply_zero_of_isFlattened hσf
    have h0_not : (⟨0, h0_lt_n⟩ : Fin n) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val (σ.injective (hj.trans h0_eq.symm))
      dsimp at hv
      omega
    have hS_sub : S ⊆ U₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hx0 ↦ h0_not (hx0 ▸ hx), Finset.mem_univ x⟩
    have hS_card : S.card = n - 1 - m := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by
        have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext (by omega),
        Finset.card_fin]
    let τ : Perm (Fin m) := σ.blockStandardize (n - m) m (by omega)
    have hr_nm : (⟨n - m, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [m]; omega)
    have hτf : IsFlattened τ := by
      refine isFlattened_blockStandardize_of_isRunStartAt (by omega) hσf fun _ ↦ ?_
      exact hr_nm ▸ secondRunStart_isRunStartAt σ h2
    have hcomb : prefixCombine (by omega : m < n) S h0_not hS_card τ = σ :=
      prefixCombine_secondRunStart_recover hσf h2
    have hne : S ≠ initRunSubset n (n - 1 - m) := by
      rw [← isRunStartAt_boundary_prefixCombine_iff (by omega : m < n) (by omega : 1 ≤ m)
        S h0_not hS_card hτf, hcomb, hr_nm]
      exact secondRunStart_isRunStartAt σ h2
    have hSp_erase : S ∈ (U₀.powersetCard (n - 1 - m)).erase (initRunSubset n (n - 1 - m)) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩⟩
    have hrc := runCount_prefixCombine_of_ne (by omega : m < n) (by omega : 1 ≤ m)
      S h0_not hS_card hτf hne
    rw [hcomb, hσr] at hrc
    have hτ_mem : τ ∈ flattenedPermsRuns m (k - 1) :=
      (mem_flattenedPermsRuns_iff τ).mpr ⟨hτf, by omega⟩
    exact ⟨⟨m, S, τ⟩, Finset.mem_sigma.mpr ⟨hm_mem, Finset.mem_product.mpr ⟨hSp_erase, hτ_mem⟩⟩,
      hcomb⟩

private lemma eq_id_of_strictMono_fin {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) :
    g = id := by
  have hle : ∀ j : ℕ, (hj : j < k) → j ≤ (g ⟨j, hj⟩).val := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := Fin.lt_def.mp (hg (Fin.lt_def.mpr
        (show (⟨j, by omega⟩ : Fin k).val < (⟨j + 1, hj⟩ : Fin k).val from Nat.lt_succ_self j)))
      omega
  have hge : ∀ j : ℕ, (hj : j < k) → (g ⟨k - 1 - j, by omega⟩).val ≤ k - 1 - j := by
    intro j
    induction j with
    | zero =>
      intro hk0
      have := (g ⟨k - 1 - 0, by omega⟩).isLt
      omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := Fin.lt_def.mp (hg (Fin.lt_def.mpr
        (show (⟨k - 1 - (j + 1), by omega⟩ : Fin k).val <
          (⟨k - 1 - j, by omega⟩ : Fin k).val by dsimp; omega)))
      omega
  ext i
  have h1 := hle i.val i.isLt
  have h2 := hge (k - 1 - i.val) (by omega)
  have h1' : i.val ≤ (g i).val := by simpa [Fin.eta] using h1
  have heq : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
    Fin.ext (by dsimp; omega)
  rw [heq] at h2
  have h2' : (g i).val ≤ i.val := Nat.le_trans h2 (by omega)
  dsimp only [id_eq]
  omega

private lemma orderIsoOfFin_eq_of_strictMono {n k : ℕ} {B : Finset (Fin n)} (hB : B.card = k)
    {f : Fin k → Fin n} (hf_mono : StrictMono f) (hf_mem : ∀ i : Fin k, f i ∈ B) (i : Fin k) :
    (B.orderIsoOfFin hB i : Fin n) = f i := by
  let g : Fin k → Fin k := fun j ↦ (B.orderIsoOfFin hB).symm ⟨f j, hf_mem j⟩
  have hg_mono : StrictMono g := fun a b hab ↦
    (B.orderIsoOfFin hB).symm.lt_iff_lt.mpr (Subtype.coe_lt_coe.mp (hf_mono hab))
  have hgid : g i = i := congrFun (eq_id_of_strictMono_fin hg_mono) i
  have happ := congrArg (fun x ↦ (B.orderIsoOfFin hB x : Fin n)) hgid
  simpa [g] using happ.symm

/-- The flattened partition `τ = 132` on `Fin 3` (`![0, 2, 1]`). -/
def tau132 : Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `134265` on `Fin 6` (`![0, 2, 3, 1, 5, 4]`). -/
def perm134265 : Perm (Fin 6) where
  toFun := ![0, 2, 3, 1, 5, 4]
  invFun := ![0, 3, 1, 2, 5, 4]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `146253` on `Fin 6` (`![0, 3, 5, 1, 4, 2]`). -/
def perm146253 : Perm (Fin 6) where
  toFun := ![0, 3, 5, 1, 4, 2]
  invFun := ![0, 3, 5, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- `tau132` is a flattened partition on `Fin 3` with `2` runs. -/
theorem tau132_mem_flattenedPermsRuns : tau132 ∈ flattenedPermsRuns 3 2 := by
  have hset : runStartSet tau132 = {0, 2} := by
    ext i
    rw [mem_runStartSet_iff]
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [isRunStartAt_succ_iff]
    fin_cases j <;> decide
  have hflat : IsFlattened tau132 := by
    rw [isFlattened_iff]
    intro i j hij hi hj
    have hi' : i ∈ runStartSet tau132 := (mem_runStartSet_iff _ i).mpr hi
    have hj' : j ∈ runStartSet tau132 := (mem_runStartSet_iff _ j).mpr hj
    rw [hset] at hi' hj'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      first | exact absurd hij (by decide) | decide
  rw [mem_flattenedPermsRuns_iff]
  refine ⟨hflat, ?_⟩
  rw [runCount_def, hset]
  decide

/-- Example (`main.tex:206-211`): at `n = 6, k = 3`, there are `9` non-initial 2-subsets of
`{1, 2, 3, 4, 5} ⊂ Fin 6`, and combining `tau132` with `{2, 3}` (`{3, 4}`) and `{3, 5}`
(`{4, 6}`) yields `134265` and `146253`, respectively. -/
theorem example_thm4_six_three :
    (((Finset.univ.erase (0 : Fin 6)).powersetCard 2).erase (initRunSubset 6 2)).card = 9 ∧
      prefixCombine (by omega : 3 < 6) ({2, 3} : Finset (Fin 6)) (by decide) (by decide)
        tau132 = perm134265 ∧
      prefixCombine (by omega : 3 < 6) ({3, 5} : Finset (Fin 6)) (by decide) (by decide)
        tau132 = perm146253 ∧
      perm134265 ∈ flattenedPermsRuns 6 3 ∧ perm146253 ∈ flattenedPermsRuns 6 3 := by
  have hmem_init : initRunSubset 6 2 ∈ (Finset.univ.erase (0 : Fin 6)).powersetCard 2 := by
    simpa using initRunSubset_mem_erase_powersetCard (n := 6) (m := 3) (by omega) (by omega)
  have hcard :
      (((Finset.univ.erase (0 : Fin 6)).powersetCard 2).erase (initRunSubset 6 2)).card = 9 := by
    rw [Finset.card_erase_of_mem hmem_init, Finset.card_powersetCard]
    decide
  have h0_23 : (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6) ∉ ({2, 3} : Finset (Fin 6)) :=
    by decide
  have hS_23 : ({2, 3} : Finset (Fin 6)).card = 6 - 1 - 3 := by decide
  have h1 : prefixCombine (by omega : 3 < 6) ({2, 3} : Finset (Fin 6)) h0_23 hS_23
      tau132 = perm134265 := by
    have hA : ∀ i : Fin 3,
        ((insert (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6)
            ({2, 3} : Finset (Fin 6))).orderIsoOfFin
          (card_insert_zero (by omega : 3 < 6) h0_23 hS_23) i : Fin 6) = ![0, 2, 3] i :=
      orderIsoOfFin_eq_of_strictMono _ (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide)
    have hAc : ∀ i : Fin 3,
        ((insert (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6)
            ({2, 3} : Finset (Fin 6)))ᶜ.orderIsoOfFin
          (card_compl_insert_zero (by omega : 3 < 6) h0_23 hS_23) i : Fin 6) = ![1, 4, 5] i :=
      orderIsoOfFin_eq_of_strictMono _ (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide)
    ext x
    fin_cases x
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hAc]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hAc]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_23 hS_23 _ (by decide), hAc]; rfl
  have h0_35 : (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6) ∉ ({3, 5} : Finset (Fin 6)) :=
    by decide
  have hS_35 : ({3, 5} : Finset (Fin 6)).card = 6 - 1 - 3 := by decide
  have h2 : prefixCombine (by omega : 3 < 6) ({3, 5} : Finset (Fin 6)) h0_35 hS_35
      tau132 = perm146253 := by
    have hA : ∀ i : Fin 3,
        ((insert (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6)
            ({3, 5} : Finset (Fin 6))).orderIsoOfFin
          (card_insert_zero (by omega : 3 < 6) h0_35 hS_35) i : Fin 6) = ![0, 3, 5] i :=
      orderIsoOfFin_eq_of_strictMono _ (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide)
    have hAc : ∀ i : Fin 3,
        ((insert (⟨0, Nat.zero_lt_of_lt (by omega : 3 < 6)⟩ : Fin 6)
            ({3, 5} : Finset (Fin 6)))ᶜ.orderIsoOfFin
          (card_compl_insert_zero (by omega : 3 < 6) h0_35 hS_35) i : Fin 6) = ![1, 2, 4] i :=
      orderIsoOfFin_eq_of_strictMono _ (Fin.strictMono_iff_lt_succ.mpr (by decide)) (by decide)
    ext x
    fin_cases x
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_lt (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hA]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hAc]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hAc]; rfl
    · rw [prefixCombine_apply_ge (by omega : 3 < 6) _ h0_35 hS_35 _ (by decide), hAc]; rfl
  have htau : tau132 ∈ flattenedPermsRuns 3 2 := tau132_mem_flattenedPermsRuns
  have htauf : IsFlattened tau132 := ((mem_flattenedPermsRuns_iff tau132).mp htau).1
  have htaur : runCount tau132 = 2 := ((mem_flattenedPermsRuns_iff tau132).mp htau).2
  have hne_23 : ({2, 3} : Finset (Fin 6)) ≠ initRunSubset 6 (6 - 1 - 3) := by
    intro heq
    have h1mem : (1 : Fin 6) ∈ initRunSubset 6 (6 - 1 - 3) :=
      (mem_initRunSubset_iff _).mpr ⟨by simp, by decide⟩
    rw [← heq] at h1mem
    exact absurd h1mem (by decide)
  have hne_35 : ({3, 5} : Finset (Fin 6)) ≠ initRunSubset 6 (6 - 1 - 3) := by
    intro heq
    have h1mem : (1 : Fin 6) ∈ initRunSubset 6 (6 - 1 - 3) :=
      (mem_initRunSubset_iff _).mpr ⟨by simp, by decide⟩
    rw [← heq] at h1mem
    exact absurd h1mem (by decide)
  have hm1 : perm134265 ∈ flattenedPermsRuns 6 3 := by
    rw [← h1, mem_flattenedPermsRuns_iff]
    refine ⟨isFlattened_prefixCombine (by omega : 3 < 6) _ h0_23 hS_23 htauf, ?_⟩
    rw [runCount_prefixCombine_of_ne (by omega : 3 < 6) (by omega) _ h0_23 hS_23 htauf hne_23,
      htaur]
  have hm2 : perm146253 ∈ flattenedPermsRuns 6 3 := by
    rw [← h2, mem_flattenedPermsRuns_iff]
    refine ⟨isFlattened_prefixCombine (by omega : 3 < 6) _ h0_35 hS_35 htauf, ?_⟩
    rw [runCount_prefixCombine_of_ne (by omega : 3 < 6) (by omega) _ h0_35 hS_35 htauf hne_35,
      htaur]
  exact ⟨hcard, h1, h2, hm1, hm2⟩

end FirstRunRecurrence

/-! ### 3. Maximal run count ( / ) and OGF -/

section MaximalRuns

private lemma maxFlattenedRuns_add_one_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    maxFlattenedRuns (n - 2) + 1 ≤ maxFlattenedRuns n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using runCount_le_maxFlattenedRuns (isFlattened_perm_one 2)
  · obtain ⟨τ, hτ, hτ_run⟩ := exists_mem_flattenedPerms_runCount_eq_maxFlattenedRuns (n - 2)
    have hτf := (mem_flattenedPerms_iff τ).mp hτ
    let S : Finset (Fin n) := {⟨n - 1, by omega⟩}
    have hmn : n - 2 < n := by omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hmn⟩ : Fin n) ∉ S := by
      simp only [S, Finset.mem_singleton]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    have hS : S.card = n - 1 - (n - 2) := by
      rw [Finset.card_singleton]
      omega
    have hne : S ≠ initRunSubset n (n - 1 - (n - 2)) := by
      intro heq
      have h1mem : (⟨1, by omega⟩ : Fin n) ∈ initRunSubset n (n - 1 - (n - 2)) := by
        rw [mem_initRunSubset_iff]
        exact ⟨Nat.one_pos, by dsimp; omega⟩
      rw [← heq, Finset.mem_singleton] at h1mem
      have hv := congrArg Fin.val h1mem
      dsimp at hv
      omega
    have hcomb_flat := isFlattened_prefixCombine hmn S h0 hS hτf
    have hcomb_rc := runCount_prefixCombine_of_ne hmn (by omega) S h0 hS hτf hne
    rw [hτ_run] at hcomb_rc
    exact hcomb_rc ▸ runCount_le_maxFlattenedRuns hcomb_flat

/-- Closed form `a_n = (n + 1) / 2` for the maximal number of runs in a flattened partition over
`[n]` (`main.tex:213-224`). -/
theorem maxFlattenedRuns_eq_div (n : ℕ) : maxFlattenedRuns n = (n + 1) / 2 := by
  have hlower : ∀ m : ℕ, (m + 1) / 2 ≤ maxFlattenedRuns m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | k
      · simp
      · simp
      · have h1 := ih k (by omega)
        have h2 := maxFlattenedRuns_add_one_le_of_two_le (n := k + 2) (by omega)
        rw [show k + 2 - 2 = k by omega] at h2
        change (k + 2 + 1) / 2 ≤ maxFlattenedRuns (k + 2)
        have hdiv : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
        omega
  have hlo := hlower n
  have hupper := two_mul_maxFlattenedRuns_le_add_one n
  omega

/-- **Proposition **: `a_n = a_{n - 2} + 1` for all `n ≥ 2`. -/
theorem maxFlattenedRuns_succ_succ {n : ℕ} (hn : 2 ≤ n) :
    maxFlattenedRuns n = maxFlattenedRuns (n - 2) + 1 := by
  rw [maxFlattenedRuns_eq_div n, maxFlattenedRuns_eq_div (n - 2)]
  omega

/-- Integer identity `4 * a_n = 2 * n + (-1)^(n + 1) + 1` (`main.tex:223`). -/
theorem four_mul_maxFlattenedRuns_eq (n : ℕ) :
    4 * (maxFlattenedRuns n : ℤ) = 2 * (n : ℤ) + (-1 : ℤ) ^ (n + 1) + 1 := by
  rw [maxFlattenedRuns_eq_div]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := Odd.neg_one_pow ⟨k, by omega⟩
    have hdiv : (k + k + 1) / 2 = k := by omega
    rw [hpow, hdiv]
    push_cast
    ring
  · have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hpow, hdiv]
    push_cast
    ring

/-- Closed form over any characteristic-zero field `R`:
`(a_n : R) = (1 / 4 : R) * (2 * n + (-1)^(n + 1) + 1)` (`main.tex:223`). -/
theorem maxFlattenedRuns_cast_eq {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (maxFlattenedRuns n : R) = (1 / 4 : R) * (2 * (n : R) + (-1 : R) ^ (n + 1) + 1) := by
  have h := congrArg (Int.cast : ℤ → R) (four_mul_maxFlattenedRuns_eq n)
  push_cast at h
  calc
    (maxFlattenedRuns n : R) = (1 / 4 : R) * (4 * (maxFlattenedRuns n : R)) := by ring
    _ = (1 / 4 : R) * (2 * (n : R) + (-1 : R) ^ (n + 1) + 1) := by rw [h]

/-- Ordinary generating function `Y(X) = ∑_{n ≥ 0} a_n X^n` of maximal flattened-run counts. -/
noncomputable def maxFlattenedRunsOgf (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (maxFlattenedRuns n : R)

theorem maxFlattenedRunsOgf_def (R : Type*) [Semiring R] :
    maxFlattenedRunsOgf R = PowerSeries.mk fun n ↦ (maxFlattenedRuns n : R) := by
  rfl

@[simp, grind =]
theorem coeff_maxFlattenedRunsOgf (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (maxFlattenedRunsOgf R) = (maxFlattenedRuns n : R) :=
  PowerSeries.coeff_mk n _

/-- Repaired OGF equation (`main.tex:223`):
`(1 - X)^2 * (1 + X) * maxFlattenedRunsOgf R = X` over any commutative ring `R`. -/
theorem one_sub_sq_mul_one_add_mul_maxFlattenedRunsOgf (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * maxFlattenedRunsOgf R = PowerSeries.X := by
  have hpoly : (1 - (PowerSeries.X : PowerSeries R)) ^ 2 * (1 + PowerSeries.X) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ring
  rw [hpoly]
  ext n
  have hmul : (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        maxFlattenedRunsOgf R =
      maxFlattenedRunsOgf R - PowerSeries.X * maxFlattenedRunsOgf R -
        PowerSeries.X ^ 2 * maxFlattenedRunsOgf R + PowerSeries.X ^ 3 * maxFlattenedRunsOgf R := by
    ring
  rw [hmul]
  simp only [map_add, map_sub, coeff_maxFlattenedRunsOgf, PowerSeries.coeff_X]
  rcases n with _ | _ | _ | m
  · simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow_mul']
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', maxFlattenedRuns_eq_div]
  · have hm0 : ¬ (m + 3 = 1) := by omega
    simp only [hm0, ↓reduceIte]
    rw [PowerSeries.coeff_succ_X_mul,
      show m + 3 = (m + 1) + 2 by omega, PowerSeries.coeff_X_pow_mul,
      show (m + 1) + 2 = m + 3 by omega, PowerSeries.coeff_X_pow_mul]
    simp only [coeff_maxFlattenedRunsOgf, maxFlattenedRuns_succ_succ (by omega : 2 ≤ m + 3),
      maxFlattenedRuns_succ_succ (by omega : 2 ≤ m + 2)]
    push_cast
    ring

/-- Repaired OGF formula over any commutative ring `R` via `Ring.inverse`:
`maxFlattenedRunsOgf R = X * Ring.inverse ((1 - X)^2 * (1 + X))`. -/
theorem maxFlattenedRunsOgf_eq (R : Type*) [CommRing R] :
    maxFlattenedRunsOgf R =
      PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) := by
  set P : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)
  have hconst : PowerSeries.constantCoeff P = 1 := by
    simp [P]
  have hunit : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hconst ▸ isUnit_one)
  have h1 := congrArg (fun z ↦ Ring.inverse P * z)
    (one_sub_sq_mul_one_add_mul_maxFlattenedRunsOgf R)
  rw [← mul_assoc, Ring.inverse_mul_cancel P hunit, one_mul, mul_comm] at h1
  exact h1

/-- Repaired OGF formula over any field `R`:
`maxFlattenedRunsOgf R = X * ((1 - X)^2 * (1 + X))⁻¹`. -/
theorem maxFlattenedRunsOgf_eq_inv (R : Type*) [Field R] :
    maxFlattenedRunsOgf R =
      PowerSeries.X * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X))⁻¹ := by
  rw [maxFlattenedRunsOgf_eq R]
  congr 1
  set P : PowerSeries R := (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)
  have hconst : PowerSeries.constantCoeff P ≠ 0 := by simp [P]
  have hunit : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit hconst)
  have hinv := Ring.inverse_mul_cancel P hunit
  exact (PowerSeries.eq_inv_iff_mul_eq_one hconst).mpr hinv

/-- **Erratum disproof** (`main.tex:223`): the unshifted source formula
`1 / ((1 - X)^2 * (1 + X))` has constant term `1`, whereas `maxFlattenedRuns 0 = 0`. -/
theorem maxFlattenedRunsOgf_ne_source_inv :
    maxFlattenedRunsOgf ℚ ≠ ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X))⁻¹ := by
  intro heq
  have h0 := congrArg (PowerSeries.constantCoeff (R := ℚ)) heq
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maxFlattenedRunsOgf,
    maxFlattenedRuns_zero, PowerSeries.constantCoeff_inv] at h0
  simp at h0

end MaximalRuns

/-! ### 4. `\mathcal{K}_{n, k}`, Theorem , and Corollary  -/

section KSetAndComp

private def kInsertPos {m : ℕ} (r : Fin m) : Fin (m + 1) :=
  if r.val = 0 then Fin.last m else r.castSucc

private lemma runStartSet_insertMaxAt_kInsertPos {m : ℕ} (hm : 0 < m) {π : Perm (Fin m)}
    {r : Fin m} (hr : r ∈ runStartSet π) :
    runStartSet (insertMaxAt (kInsertPos r) π) =
      (runStartSet π).map (Fin.succAboveEmb (kInsertPos r)) := by
  set j := kInsertPos r
  set σ := insertMaxAt j π
  have hmem_iff : ∀ a : Fin m, IsRunStartAt σ (j.succAbove a) ↔ IsRunStartAt π a := by
    intro a
    rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
    · have ha0' : a = ⟨0, hm⟩ := Fin.ext ha0
      subst ha0'
      have hja : (j.succAbove ⟨0, hm⟩).val = 0 := by
        dsimp only [j, kInsertPos]
        split_ifs with hr0
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; rfl
        · have hjpos : (⟨0, hm⟩ : Fin m).castSucc < r.castSucc :=
            Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr (Nat.pos_of_ne_zero hr0))
          rw [Fin.succAbove_of_castSucc_lt _ _ hjpos]; rfl
      rw [isRunStartAt_iff, isRunStartAt_iff]
      simp [hja]
    · have ha_succ_pos : 0 < (j.succAbove a).val := by
        by_contra h0
        have hval0 : (j.succAbove a).val = 0 := Nat.eq_zero_of_not_pos h0
        have hja0 : j.succAbove a = ⟨0, Nat.succ_pos m⟩ := Fin.ext hval0
        have h0_lt : (⟨0, hm⟩ : Fin m) < a := Fin.lt_def.mpr ha_pos
        have hlt := (Fin.strictMono_succAbove j) h0_lt
        rw [hja0] at hlt
        exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)
      set aprev : Fin m := ⟨a.val - 1, by omega⟩
      by_cases har : j = a.castSucc
      · have hr_ne0 : r.val ≠ 0 := by
          intro hr0
          have hj_last : j = Fin.last m := ite_eq_left_iff.mpr fun h ↦ absurd hr0 h
          rw [hj_last] at har
          have hv := congrArg Fin.val har
          rw [Fin.val_last, Fin.val_castSucc] at hv
          have := a.isLt
          omega
        have hj_eq : j = r.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne0
        have har_eq : r = a := Fin.castSucc_inj.mp (hj_eq.symm.trans har)
        have hja : j.succAbove a = a.succ := by
          rw [har, Fin.succAbove_of_le_castSucc _ _ le_rfl]
        have hprev : (⟨(j.succAbove a).val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (j.succAbove a).isLt⟩ : Fin (m + 1)) = j := by
          apply Fin.ext
          rw [hja, har]
          simp [Fin.val_succ, Fin.val_castSucc]
        have hσ_run : IsRunStartAt σ (j.succAbove a) := by
          rw [isRunStartAt_iff]
          refine Or.inr ⟨ha_succ_pos, ?_⟩
          rw [hprev, insertMaxAt_apply_self, insertMaxAt_apply_succAbove]
          exact Fin.castSucc_lt_last _
        have hπ_run : IsRunStartAt π a := har_eq ▸ (mem_runStartSet_iff π r).mp hr
        exact ⟨fun _ ↦ hπ_run, fun _ ↦ hσ_run⟩
      · have hprev : (⟨(j.succAbove a).val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (j.succAbove a).isLt⟩ : Fin (m + 1)) =
            j.succAbove aprev := by
          rcases lt_or_gt_of_ne (fun h ↦ har h.symm) with hlt | hgt
          · have hja : j.succAbove a = a.castSucc :=
              Fin.succAbove_of_castSucc_lt j a hlt
            have hle_j : aprev.castSucc < j :=
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_castSucc]
                                  dsimp [aprev]; omega)).trans hlt
            have hjap : j.succAbove aprev = aprev.castSucc :=
              Fin.succAbove_of_castSucc_lt j aprev hle_j
            rw [hja, hjap]
            exact Fin.ext (by simp [aprev])
          · have hle_a : j ≤ a.castSucc := hgt.le
            have hja : j.succAbove a = a.succ :=
              Fin.succAbove_of_le_castSucc j a hle_a
            have hle_aprev : j ≤ aprev.castSucc := by
              rw [Fin.le_def, Fin.val_castSucc]
              have hv := Fin.lt_def.mp hgt
              rw [Fin.val_castSucc] at hv
              dsimp [aprev]
              omega
            have hjap : j.succAbove aprev = aprev.succ :=
              Fin.succAbove_of_le_castSucc j aprev hle_aprev
            rw [hja, hjap]
            exact Fin.ext (by simp [aprev]; omega)
        rw [isRunStartAt_iff, isRunStartAt_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hz | ⟨_, hdec⟩
          · exact absurd hz ha_succ_pos.ne'
          · rw [hprev, insertMaxAt_apply_succAbove, insertMaxAt_apply_succAbove,
              Fin.castSucc_lt_castSucc_iff] at hdec
            exact Or.inr ⟨ha_pos, hdec⟩
        · rcases h with hz | ⟨_, hdec⟩
          · exact absurd hz ha_pos.ne'
          · refine Or.inr ⟨ha_succ_pos, ?_⟩
            rw [hprev, insertMaxAt_apply_succAbove, insertMaxAt_apply_succAbove,
              Fin.castSucc_lt_castSucc_iff]
            exact hdec
  have hj_not_run : ¬ IsRunStartAt σ j := by
    rw [isRunStartAt_iff]
    rintro (hz | ⟨_, hdec⟩)
    · dsimp only [j, kInsertPos] at hz
      split_ifs at hz with hr0
      · rw [Fin.val_last] at hz; omega
      · rw [Fin.val_castSucc] at hz; exact hr0 hz
    · rw [insertMaxAt_apply_self] at hdec
      exact absurd hdec (not_lt_of_ge (Fin.le_last _))
  ext x
  simp only [mem_runStartSet_iff, Finset.mem_map, Fin.succAboveEmb_apply]
  induction x using j.succAboveCases with
  | x =>
    refine ⟨fun h ↦ absurd h hj_not_run, ?_⟩
    rintro ⟨a, _, ha⟩
    exact absurd ha (Fin.succAbove_ne j a)
  | p a =>
    constructor
    · intro hx
      exact ⟨a, (hmem_iff a).mp hx, rfl⟩
    · rintro ⟨b, hb, hba⟩
      rw [← j.succAbove_right_injective hba]
      exact (hmem_iff b).mpr hb

/-- Equivalence for Theorem  at `n = m + 1` (`0 < m`):
`↥((flattenedPermsRuns m k).sigma runStartSet) ≃ ↥(kSet (m + 1) k)`. -/
noncomputable def kSetSuccEquiv {m k : ℕ} (hm : 0 < m) :
    {p : Σ _π : Perm (Fin m), Fin m // p ∈ (flattenedPermsRuns m k).sigma runStartSet} ≃
      {σ : Perm (Fin (m + 1)) // σ ∈ kSet (m + 1) k} where
  toFun s :=
    let π := s.1.1
    let r := s.1.2
    have hmem := Finset.mem_sigma.mp s.2
    have hπ : π ∈ flattenedPermsRuns m k := hmem.1
    have hr : r ∈ runStartSet π := hmem.2
    have hπf := ((mem_flattenedPermsRuns_iff π).mp hπ).1
    have hπr := ((mem_flattenedPermsRuns_iff π).mp hπ).2
    let j := kInsertPos r
    let σ := insertMaxAt j π
    have hrset := runStartSet_insertMaxAt_kInsertPos hm hr
    have hflat : IsFlattened σ := by
      rw [isFlattened_iff]
      intro a b hab ha hb
      have ha_mem : a ∈ (runStartSet π).map (Fin.succAboveEmb j) :=
        hrset ▸ (mem_runStartSet_iff σ a).mpr ha
      have hb_mem : b ∈ (runStartSet π).map (Fin.succAboveEmb j) :=
        hrset ▸ (mem_runStartSet_iff σ b).mpr hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha_mem
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb_mem
      simp only [Fin.succAboveEmb_apply] at hab ⊢
      rw [insertMaxAt_apply_succAbove, insertMaxAt_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
      exact (isFlattened_iff π).mp hπf a' b' ((Fin.strictMono_succAbove j).lt_iff_lt.mp hab)
        ((mem_runStartSet_iff π a').mp ha') ((mem_runStartSet_iff π b').mp hb')
    have hrc : runCount σ = k := by
      rw [runCount_def, hrset, Finset.card_map, ← runCount_def, hπr]
    have hkt : IsKType σ := by
      rw [isKType_iff_of_pos (Nat.succ_pos m)]
      have hsymm : σ.symm ⟨m + 1 - 1, by omega⟩ = j := symm_last_insertMaxAt j π
      dsimp only
      rw [hsymm]
      by_cases hr0 : r.val = 0
      · left
        have hj_last : j = Fin.last m := ite_eq_left_iff.mpr fun h ↦ absurd hr0 h
        rw [hj_last, Fin.val_last]
      · right
        have hj_cast : j = r.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h hr0
        have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr0
        have hj_pos : 0 < j.val := by rw [hj_cast, Fin.val_castSucc]; exact hr_pos
        have hlt1 : j.val + 1 < m + 1 := by
          rw [hj_cast, Fin.val_castSucc]; exact Nat.succ_lt_succ r.isLt
        refine ⟨hj_pos, hlt1, ?_⟩
        have hprev : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (m + 1)) =
            j.succAbove ⟨r.val - 1, by omega⟩ := by
          have h1 : j.succAbove ⟨r.val - 1, by omega⟩ = (⟨r.val - 1, by omega⟩ : Fin m).castSucc :=
            hj_cast ▸ Fin.succAbove_of_castSucc_lt r.castSucc ⟨r.val - 1, by omega⟩
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc, Fin.val_castSucc]; dsimp; omega))
          apply Fin.ext
          dsimp only
          rw [h1, hj_cast, Fin.val_castSucc, Fin.val_castSucc]
        have hnext : (⟨j.val + 1, hlt1⟩ : Fin (m + 1)) = j.succAbove r := by
          have h1 : j.succAbove r = r.succ :=
            hj_cast ▸ Fin.succAbove_of_le_castSucc r.castSucc r le_rfl
          apply Fin.ext
          dsimp only
          rw [h1, hj_cast, Fin.val_succ, Fin.val_castSucc]
        rw [hprev, hnext, insertMaxAt_apply_succAbove, insertMaxAt_apply_succAbove,
          Fin.castSucc_lt_castSucc_iff]
        have hrun_r := (mem_runStartSet_iff π r).mp hr
        rw [isRunStartAt_iff] at hrun_r
        rcases hrun_r with hz | ⟨_, hdec⟩
        · exact absurd hz hr0
        · exact hdec
    ⟨σ, (mem_kSet_iff σ).mpr ⟨(mem_flattenedPermsRuns_iff σ).mpr ⟨hflat, hrc⟩, hkt⟩⟩
  invFun s :=
    let σ := s.1
    have hσ := s.2
    have hruns := ((mem_kSet_iff σ).mp hσ).1
    have hσf := ((mem_flattenedPermsRuns_iff σ).mp hruns).1
    have hσr := ((mem_flattenedPermsRuns_iff σ).mp hruns).2
    have hkt := (isKType_iff_of_pos (Nat.succ_pos m) σ).mp ((mem_kSet_iff σ).mp hσ).2
    let j := σ.symm (Fin.last m)
    let π := eraseMax σ
    let r : Fin m := if hj : j.val = m then ⟨0, hm⟩ else ⟨j.val, by omega⟩
    have hj_last_eq : j = σ.symm ⟨m + 1 - 1, by omega⟩ := rfl
    have hkt' : j.val + 1 = m + 1 ∨
        (0 < j.val ∧ ∃ h1 : j.val + 1 < m + 1,
          σ ⟨j.val + 1, h1⟩ < σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :=
      hj_last_eq ▸ hkt
    have hj_pos : kInsertPos r = j := by
      dsimp only [r, kInsertPos]
      by_cases hjm : j.val = m
      · simp only [hjm, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext hjm.symm
      · simp only [hjm, ↓reduceDIte]
        split_ifs with hr0
        · exfalso
          rcases hkt' with hlast | ⟨hj0, _⟩ <;> omega
        · exact Fin.ext rfl
    have hr_mem : r ∈ runStartSet π := by
      rw [mem_runStartSet_iff]
      dsimp only [r]
      split_ifs with hjm
      · rw [isRunStartAt_iff]
        exact Or.inl rfl
      · rcases hkt' with hlast | ⟨hj0, h1, hdec⟩
        · exfalso; omega
        · rw [isRunStartAt_iff]
          refine Or.inr ⟨by dsimp; exact hj0, ?_⟩
          have hja1 : j.succAbove ⟨j.val, by omega⟩ = ⟨j.val + 1, h1⟩ := by
            rw [Fin.succAbove_of_le_castSucc j ⟨j.val, by omega⟩ (Fin.le_def.mpr (by simp))]
            exact Fin.ext (by simp)
          have hja2 : j.succAbove ⟨j.val - 1, by omega⟩ =
              ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
            rw [Fin.succAbove_of_castSucc_lt j ⟨j.val - 1, by omega⟩
              (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; dsimp; omega))]
            rfl
          have hgoal : (π ⟨j.val, by omega⟩).castSucc < (π ⟨j.val - 1, by omega⟩).castSucc := by
            rw [castSucc_eraseMax_apply, castSucc_eraseMax_apply, hja1, hja2]
            exact hdec
          exact Fin.castSucc_lt_castSucc_iff.mp hgoal
    have hσ_eq : insertMaxAt (kInsertPos r) π = σ := by
      rw [hj_pos]
      exact insertMaxAt_eraseMax σ
    have hrset : runStartSet σ = (runStartSet π).map (Fin.succAboveEmb j) := by
      have htmp := runStartSet_insertMaxAt_kInsertPos hm hr_mem
      rw [hσ_eq, hj_pos] at htmp
      exact htmp
    have hπf : IsFlattened π := by
      rw [isFlattened_iff]
      intro a b hab ha hb
      have ha' : j.succAbove a ∈ runStartSet σ := by
        rw [hrset]; exact Finset.mem_map.mpr ⟨a, (mem_runStartSet_iff π a).mpr ha, rfl⟩
      have hb' : j.succAbove b ∈ runStartSet σ := by
        rw [hrset]; exact Finset.mem_map.mpr ⟨b, (mem_runStartSet_iff π b).mpr hb, rfl⟩
      have hlt := (isFlattened_iff σ).mp hσf (j.succAbove a) (j.succAbove b)
        ((Fin.strictMono_succAbove j) hab)
        ((mem_runStartSet_iff σ _).mp ha') ((mem_runStartSet_iff σ _).mp hb')
      rw [← castSucc_eraseMax_apply, ← castSucc_eraseMax_apply, Fin.castSucc_lt_castSucc_iff] at hlt
      exact hlt
    have hπr : runCount π = k := by
      rw [← hσr, runCount_def, runCount_def, hrset, Finset.card_map]
    ⟨⟨π, r⟩, Finset.mem_sigma.mpr ⟨(mem_flattenedPermsRuns_iff π).mpr ⟨hπf, hπr⟩, hr_mem⟩⟩
  left_inv s := by
    rcases s with ⟨⟨π, r⟩, hs⟩
    refine Subtype.ext (Sigma.ext (eraseMax_insertMaxAt (kInsertPos r) π) (heq_of_eq ?_))
    dsimp only
    have hj_eq : (insertMaxAt (kInsertPos r) π).symm (Fin.last m) = kInsertPos r :=
      symm_last_insertMaxAt _ _
    split_ifs with hjm
    · by_cases hrv : r.val = 0
      · exact Fin.ext hrv.symm
      · exfalso
        have hj_cast : kInsertPos r = r.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h hrv
        rw [hj_eq, hj_cast, Fin.val_castSucc] at hjm
        exact r.isLt.ne hjm
    · by_cases hrv : r.val = 0
      · exfalso
        have hj_last : kInsertPos r = Fin.last m := ite_eq_left_iff.mpr fun h ↦ absurd hrv h
        rw [hj_eq, hj_last, Fin.val_last] at hjm
        exact hjm rfl
      · have hj_cast : kInsertPos r = r.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h hrv
        apply Fin.ext
        dsimp only
        rw [hj_eq, hj_cast, Fin.val_castSucc]
  right_inv s := by
    rcases s with ⟨σ, hσ⟩
    apply Subtype.ext
    dsimp only
    have hkt := (isKType_iff_of_pos (Nat.succ_pos m) σ).mp ((mem_kSet_iff σ).mp hσ).2
    let j := σ.symm (Fin.last m)
    have hj_last_eq : j = σ.symm ⟨m + 1 - 1, by omega⟩ := rfl
    have hkt' : j.val + 1 = m + 1 ∨
        (0 < j.val ∧ ∃ h1 : j.val + 1 < m + 1,
          σ ⟨j.val + 1, h1⟩ < σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :=
      hj_last_eq ▸ hkt
    have hj_pos :
        kInsertPos (if hj : j.val = m then (⟨0, hm⟩ : Fin m) else ⟨j.val, by omega⟩) = j := by
      dsimp only [kInsertPos]
      by_cases hjm : j.val = m
      · simp only [hjm, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext hjm.symm
      · simp only [hjm, ↓reduceDIte]
        split_ifs with hr0
        · exfalso
          rcases hkt' with hlast | ⟨hj0, _⟩ <;> omega
        · exact Fin.ext rfl
    rw [hj_pos]
    exact insertMaxAt_eraseMax σ

/-- **Theorem **: for all `1 ≤ k < n`, `|\mathcal{K}_{n, k}| = k f_{n - 1, k}`. -/
theorem card_kSet_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (kSet n k).card = k * flattenedCount (n - 1) k := by
  rcases n with _ | m
  · omega
  · have hm : 0 < m := by omega
    have hcard := Fintype.card_congr (kSetSuccEquiv (k := k) hm)
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sigma] at hcard
    rw [← hcard, Nat.add_sub_cancel, flattenedCount_def]
    have hsum : (∑ π ∈ flattenedPermsRuns m k, (runStartSet π).card) =
        ∑ _π ∈ flattenedPermsRuns m k, k := by
      refine Finset.sum_congr rfl fun π hπ ↦ ?_
      rw [← runCount_def, ((mem_flattenedPermsRuns_iff π).mp hπ).2]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Theorem **: for all `1 ≤ k < n`,
`f_{n, k} = k f_{n - 1, k} + (n - 2) f_{n - 2, k - 1}`. -/
theorem flattenedCount_eq_mul_add_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    flattenedCount n k =
      k * flattenedCount (n - 1) k + (n - 2) * flattenedCount (n - 2) (k - 1) := by
  rw [flattenedCount_def, ← kSet_union_lSet_eq (by omega : 1 ≤ n) k,
    Finset.card_union_of_disjoint (disjoint_kSet_lSet n k),
    card_kSet_eq hk1 hkn, card_lSet_eq hk1 hkn]

/-- **Repaired Corollary **: for all `2 ≤ k ≤ n`,
`k f_{n, k} = ∑ m ∈ Icc 1 (n - 2), (n.choose m - 1) * f_{m, k - 1}`. -/
theorem mul_flattenedCount_eq_sum {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    k * flattenedCount n k =
      ∑ m ∈ Finset.Icc 1 (n - 2), (n.choose m - 1) * flattenedCount m (k - 1) := by
  have hn2 : 2 ≤ n := by omega
  have h1 := flattenedCount_eq_sum_sub_one (n := n + 1) hk (by omega)
  have h2 := flattenedCount_eq_mul_add_mul (n := n + 1) (by omega : 1 ≤ k) (by omega)
  rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at h2
  rw [show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega,
    show n - 1 = (n - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 2 + 1),
    show n - 2 + 1 = n - 1 by omega, Nat.choose_symm (by omega : 1 ≤ n),
    Nat.choose_one_right] at h1
  omega

/-- **Erratum disproof for Corollary  at `k = 1`** (`main.tex:275-279`): for every
`n ≥ 2`, `1 * f_{n, 1} = 1 ≠ 0 = ∑ m ∈ Icc 1 (n - 2), (n.choose m - 1) * f_{m, 0}`. -/
theorem not_cor_uu_at_one {n : ℕ} (hn : 2 ≤ n) :
    1 * flattenedCount n 1 ≠
      ∑ m ∈ Finset.Icc 1 (n - 2), (n.choose m - 1) * flattenedCount m 0 := by
  rw [one_mul, flattenedCount_one_right (by omega)]
  have hsum : (∑ m ∈ Finset.Icc 1 (n - 2), (n.choose m - 1) * flattenedCount m 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [flattenedCount_zero_right (Finset.mem_Icc.mp hm).1, mul_zero]
  rw [hsum]
  exact one_ne_zero

/-- Concrete erratum counterexample for Corollary  at `n = 2, k = 1`. -/
theorem not_cor_uu_at_two_one :
    1 * flattenedCount 2 1 ≠
      ∑ m ∈ Finset.Icc 1 (2 - 2), ((2 : ℕ).choose m - 1) * flattenedCount m 0 :=
  not_cor_uu_at_one (by omega)

end KSetAndComp

/-! ### 5. Column `k = 2` (Eulerian numbers `A000295`) and Table 1 -/

section TableAndEulerian

private lemma add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    omega

/-- Explicit formula `f_{n, 2} = 2^{n - 1} - n` for all `n ≥ 1` (`main.tex:149`, OEIS `A000295`). -/
theorem flattenedCount_two_eq {n : ℕ} (hn : 1 ≤ n) : flattenedCount n 2 = 2 ^ (n - 1) - n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · simp [flattenedCount_eq_zero_of_add_one_lt_two_mul]
    · simp [flattenedCount_eq_zero_of_le]
    · have hcomp := flattenedCount_eq_mul_add_mul (n := m + 3) (k := 2) (by omega) (by omega)
      have hrec := ih (m + 2) (by omega) (by omega)
      rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        show (2 : ℕ) - 1 = 1 by rfl, flattenedCount_one_right (by omega)] at hcomp
      rw [show m + 2 - 1 = m + 1 by omega] at hrec
      have hpow : m + 2 ≤ 2 ^ (m + 1) := add_one_le_two_pow (m + 1)
      rw [hcomp, hrec, show m + 3 - 1 = m + 2 by omega, pow_succ' 2 (m + 1)]
      omega

private lemma eulerianNumber_one_right (m : ℕ) : Nat.eulerianNumber m 1 = 2 ^ m - (m + 1) := by
  induction m with
  | zero =>
    rw [Nat.eulerianNumber_zero_succ]
    simp
  | succ m ih =>
    rw [Nat.eulerianNumber_succ_succ m 0, ih]
    rcases m with _ | m'
    · simp
    · rw [Nat.eulerianNumber_succ_zero]
      have hpow : m' + 2 ≤ 2 ^ (m' + 1) := add_one_le_two_pow (m' + 1)
      rw [pow_succ' 2 (m' + 1)]
      omega

/-- Identification of the `k = 2` column with Eulerian numbers (`main.tex:149`, OEIS `A000295`):
`f_{n, 2} = A(n - 1, 1)` for all `n ≥ 1`. -/
theorem flattenedCount_two_eq_eulerianNumber {n : ℕ} (hn : 1 ≤ n) :
    flattenedCount n 2 = Nat.eulerianNumber (n - 1) 1 := by
  rw [flattenedCount_two_eq hn, eulerianNumber_one_right, Nat.sub_add_cancel hn]

/-- Exact verification of all 16 entries in Table 1 (, `main.tex:131-148`). -/
theorem table_t1_values :
    flattenedCount 1 1 = 1 ∧
    flattenedCount 2 1 = 1 ∧
    flattenedCount 3 1 = 1 ∧ flattenedCount 3 2 = 1 ∧
    flattenedCount 4 1 = 1 ∧ flattenedCount 4 2 = 4 ∧ flattenedCount 4 3 = 0 ∧
    flattenedCount 5 1 = 1 ∧ flattenedCount 5 2 = 11 ∧ flattenedCount 5 3 = 3 ∧
      flattenedCount 5 4 = 0 ∧
    flattenedCount 6 1 = 1 ∧ flattenedCount 6 2 = 26 ∧ flattenedCount 6 3 = 25 ∧
      flattenedCount 6 4 = 0 ∧ flattenedCount 6 5 = 0 := by
  have f11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  have f21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have f31 : flattenedCount 3 1 = 1 := flattenedCount_one_right (by omega)
  have f41 : flattenedCount 4 1 = 1 := flattenedCount_one_right (by omega)
  have f51 : flattenedCount 5 1 = 1 := flattenedCount_one_right (by omega)
  have f61 : flattenedCount 6 1 = 1 := flattenedCount_one_right (by omega)
  have f32 : flattenedCount 3 2 = 1 := by rw [flattenedCount_two_eq (by omega)]; norm_num
  have f42 : flattenedCount 4 2 = 4 := by rw [flattenedCount_two_eq (by omega)]; norm_num
  have f52 : flattenedCount 5 2 = 11 := by rw [flattenedCount_two_eq (by omega)]; norm_num
  have f62 : flattenedCount 6 2 = 26 := by rw [flattenedCount_two_eq (by omega)]; norm_num
  have f43 : flattenedCount 4 3 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have f54 : flattenedCount 5 4 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have f64 : flattenedCount 6 4 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have f65 : flattenedCount 6 5 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have f53 : flattenedCount 5 3 = 3 := by
    rw [flattenedCount_eq_mul_add_mul (by omega) (by omega), f43, f32]
  have f63 : flattenedCount 6 3 = 25 := by
    rw [flattenedCount_eq_mul_add_mul (by omega) (by omega), f53, f42]
  exact ⟨f11, f21, f31, f32, f41, f42, f43, f51, f52, f53, f54, f61, f62, f63, f64, f65⟩

/-- The permutation `14523` on `Fin 5` (`![0, 3, 4, 1, 2]`). -/
def perm14523 : Perm (Fin 5) where
  toFun := ![0, 3, 4, 1, 2]
  invFun := ![0, 3, 4, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `13524` on `Fin 5` (`![0, 2, 4, 1, 3]`). -/
def perm13524 : Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `13452` on `Fin 5` (`![0, 2, 3, 4, 1]`). -/
def perm13452 : Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `13425` on `Fin 5` (`![0, 2, 3, 1, 4]`). -/
def perm13425 : Perm (Fin 5) where
  toFun := ![0, 2, 3, 1, 4]
  invFun := ![0, 3, 1, 2, 4]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `12453` on `Fin 5` (`![0, 1, 3, 4, 2]`). -/
def perm12453 : Perm (Fin 5) where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by decide
  right_inv := by decide

/-- The permutation `12435` on `Fin 5` (`![0, 1, 3, 2, 4]`). -/
def perm12435 : Perm (Fin 5) where
  toFun := ![0, 1, 3, 2, 4]
  invFun := ![0, 1, 3, 2, 4]
  left_inv := by decide
  right_inv := by decide

private lemma mem_kSet_five_two_of_data {p : Perm (Fin 5)} {a j : Fin 5}
    (ha0 : 0 < a) (hrun : ∀ i : Fin 5, IsRunStartAt p i ↔ i = 0 ∨ i = a)
    (hflat0 : p 0 < p a) (hsymm : p j = ⟨4, by omega⟩)
    (hk : j.val + 1 = 5 ∨ (0 < j.val ∧ ∃ h1 : j.val + 1 < 5,
      p ⟨j.val + 1, h1⟩ < p ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) :
    p ∈ kSet 5 2 := by
  rw [mem_kSet_iff, mem_flattenedPermsRuns_iff, isFlattened_iff, isKType_iff_of_pos (by omega)]
  have hset : runStartSet p = {0, a} := by
    ext i
    simp [mem_runStartSet_iff, hrun i]
  refine ⟨⟨fun i k hik hi hj' ↦ ?_, ?_⟩, ?_⟩
  · rcases (hrun i).mp hi with rfl | rfl <;> rcases (hrun k).mp hj' with rfl | rfl
    · exact absurd hik (lt_irrefl _)
    · exact hflat0
    · exact absurd (ha0.trans hik) (lt_irrefl _)
    · exact absurd hik (lt_irrefl _)
  · rw [runCount_def, hset, Finset.card_pair ha0.ne]
  · change let q := p.symm ⟨4, by omega⟩; q.val + 1 = 5 ∨ _
    rw [p.symm_apply_eq.mpr hsymm.symm]
    exact hk

private lemma mem_kSet_five_two_local {p : Perm (Fin 5)} {a j : Fin 5}
    (ha0 : 0 < a) (hdec : ∀ k : Fin 4, p k.succ < p k.castSucc ↔ k.succ = a)
    (hflat0 : p 0 < p a) (hsymm : p j = ⟨4, by omega⟩)
    (hk : j.val + 1 = 5 ∨ (0 < j.val ∧ ∃ h1 : j.val + 1 < 5,
      p ⟨j.val + 1, h1⟩ < p ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)) :
    p ∈ kSet 5 2 := by
  refine mem_kSet_five_two_of_data ha0 (fun i ↦ ?_) hflat0 hsymm hk
  refine Fin.cases (by simp) (fun k ↦ ?_) i
  rw [isRunStartAt_succ_iff, hdec k]
  exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ absurd h0 (Fin.succ_ne_zero k)) id⟩

/-- Explicit enumeration `\mathcal{K}_{5, 2}` (`main.tex` line 234):
`{14523, 14235, 13524, 13452, 13425, 13245, 12453, 12435}`. -/
theorem kSet_five_two_eq :
    kSet 5 2 =
      {perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453, perm12435} := by
  have hm1 : perm14523 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 3) (j := 2) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inr ⟨by decide, by decide, by decide⟩)
  have hm2 : perm14235 ∈ kSet 5 2 :=
    mem_kSet_five_two_of_data (a := 2) (j := 4) (by decide)
      (fun i ↦ Fin.cases (by simp) (fun k ↦ by
        rw [isRunStartAt_succ_iff, perm14235_apply, perm14235_apply]
        simp only [Fin.succ_ne_zero, false_or]
        fin_cases k <;> decide) i)
      (by rw [perm14235_apply, perm14235_apply]; decide)
      (by rw [perm14235_apply]; decide) (Or.inl rfl)
  have hm3 : perm13524 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 3) (j := 2) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inr ⟨by decide, by decide, by decide⟩)
  have hm4 : perm13452 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 4) (j := 3) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inr ⟨by decide, by decide, by decide⟩)
  have hm5 : perm13425 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 3) (j := 4) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inl rfl)
  have hm6 : perm13245 ∈ kSet 5 2 :=
    mem_kSet_five_two_of_data (a := 2) (j := 4) (by decide)
      (fun i ↦ Fin.cases (by simp) (fun k ↦ by
        rw [isRunStartAt_succ_iff, perm13245_apply, perm13245_apply]
        simp only [Fin.succ_ne_zero, false_or]
        fin_cases k <;> decide) i)
      (by rw [perm13245_apply, perm13245_apply]; decide)
      (by rw [perm13245_apply]; decide) (Or.inl rfl)
  have hm7 : perm12453 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 4) (j := 3) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inr ⟨by decide, by decide, by decide⟩)
  have hm8 : perm12435 ∈ kSet 5 2 :=
    mem_kSet_five_two_local (a := 3) (j := 4) (by decide) (fun k ↦ by fin_cases k <;> decide)
      (by decide) rfl (Or.inl rfl)
  have hsub :
      ({perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453,
          perm12435} : Finset (Perm (Fin 5))) ⊆ kSet 5 2 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard_rhs :
      8 ≤ ({perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453,
          perm12435} : Finset (Perm (Fin 5))).card := by
    let f : Perm (Fin 5) → Fin 5 × Fin 5 × Fin 5 := fun p ↦ (p 1, p 2, p 3)
    have hinj : (({perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453,
        perm12435} : Finset (Perm (Fin 5))).image f).card ≤
        ({perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453,
          perm12435} : Finset (Perm (Fin 5))).card := Finset.card_image_le
    have himg : ({perm14523, perm14235, perm13524, perm13452, perm13425, perm13245, perm12453,
        perm12435} : Finset (Perm (Fin 5))).image f =
        {((3 : Fin 5), 4, 1), (3, 1, 2), (2, 4, 1), (2, 3, 4),
          (2, 3, 1), (2, 1, 3), (1, 3, 4), (1, 3, 2)} := by
      simp only [Finset.image_insert, Finset.image_singleton, f, perm14235_apply, perm13245_apply]
      rfl
    rw [himg] at hinj
    have h8 : ({((3 : Fin 5), 4, 1), (3, 1, 2), (2, 4, 1), (2, 3, 4),
        (2, 3, 1), (2, 1, 3), (1, 3, 4), (1, 3, 2)} : Finset (Fin 5 × Fin 5 × Fin 5)).card =
        8 := by
      decide
    omega
  have hcard_lhs : (kSet 5 2).card = 8 := by
    rw [card_kSet_eq (by omega) (by omega), table_t1_values.2.2.2.2.2.1]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

end TableAndEulerian

end Papers.arxiv_2007_03821
