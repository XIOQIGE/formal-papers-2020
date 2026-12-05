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

public import PaperLib.Order.Filter.PrefixLex
public import Papers.arxiv_2012_06481.Defs

import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prefix-Lexicographic Social Welfare Relations and Orders on Well-Ordered Domains

Formalization of Lemma 2 of Ram S. Dubey and Giorgio Laguzzi, *"Equitable
preference relations on infinite utility streams"* (`arXiv:2012.06481v1`), constructing social
welfare relations and ultrafilter social welfare orders satisfying Generalized Equity, Finite
Anonymity, and Monotonicity on well-ordered utility domains.

## Main declarations

- `Papers.«arxiv-2012.06481».prefixLexSWR`, `prefixLexSWO`: filter-induced prefix-lexicographic
  social welfare relations and ultrafilter social welfare orders on `ℕ → Y`.
- `Papers.«arxiv-2012.06481».prefixLexSWR_isPreorder`, `prefixLexSWR_isAN`, `prefixLexSWR_isMono`,
  `prefixLexSWR_isGE`, `prefixLexSWO_isPreferenceRel`: verification of SWR, SWO, AN, M, and GE.
- `Papers.«arxiv-2012.06481».lemma3_swr`, `lemma3_swo`, `lemma3_swo_unrestricted`: existence of
  SWRs and SWOs satisfying GE, AN, and M on well-ordered utility domains.
- `Papers.«arxiv-2012.06481».wellOrderedIncreasingSeqDomain`,
  `lemma3_infinite_domain_witness`: non-vacuous infinite well-ordered domain witness in `[0, 1]`.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4.3 (lines 888–891) & Appendix (lines 1073–1122): Lemma 2.

## Formalization notes

None (note that `lemma3_swr` and `lemma3_swo` hold for any well-ordered `Y ⊆ ℝ` without needing
the restriction `Y ⊆ [0, 1]`).
-/

public section

namespace Papers.arxiv_2012_06481

section Lemma3

/-- Prefix-lexicographic social welfare relation on `ℕ → Y` induced by a filter `F` on `ℕ`:
`x ≻sim y` if and only if the sorted initial prefixes of `y` are lexicographically `≤` those of
`x` on a set in `F`. -/
def prefixLexSWR (Y : Set ℝ) (F : Filter ℕ) (x y : ℕ → Y) : Prop :=
  Order.prefixLexLE F y x

private lemma mem_cofinite_ge (K : ℕ) : {n : ℕ | K ≤ n} ∈ (Filter.cofinite : Filter ℕ) := by
  rw [Filter.mem_cofinite]
  refine (Finset.finite_toSet (Finset.range K)).subset fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.mem_coe, Finset.mem_range]
    at hn ⊢
  exact hn

/-- For any filter `F` on `ℕ`, `prefixLexSWR Y F` is a social welfare relation (`IsPreorder`). -/
theorem prefixLexSWR_isPreorder (Y : Set ℝ) (F : Filter ℕ) :
    IsPreorder (ℕ → Y) (prefixLexSWR Y F) :=
  @IsPreorder.mk _ _ ⟨Order.prefixLexLE_refl F⟩
    ⟨fun _ _ _ hxy hyz ↦ Order.prefixLexLE_trans F hyz hxy⟩

/-- For any filter `F ≤ Filter.cofinite`, `prefixLexSWR Y F` satisfies Finite Anonymity. -/
theorem prefixLexSWR_isAN (Y : Set ℝ) {F : Filter ℕ} (hF : F ≤ Filter.cofinite) :
    IsAN (prefixLexSWR Y F) := by
  rw [isAN_iff_swap]
  intro x i j
  let y : ℕ → Y := fun k ↦ x (Equiv.swap i j k)
  have hsub : {n : ℕ | max i j + 1 ≤ n} ⊆
      {n : ℕ | toLex (Order.sortedPrefix y n) ≤ toLex (Order.sortedPrefix x n)} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    have hi : i < n := lt_of_le_of_lt (le_max_left i j) hn
    have hj : j < n := lt_of_le_of_lt (le_max_right i j) hn
    rw [Order.sortedPrefix_swap x hi hj]
  have hsub' : {n : ℕ | max i j + 1 ≤ n} ⊆
      {n : ℕ | toLex (Order.sortedPrefix x n) ≤ toLex (Order.sortedPrefix y n)} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    have hi : i < n := lt_of_le_of_lt (le_max_left i j) hn
    have hj : j < n := lt_of_le_of_lt (le_max_right i j) hn
    rw [Order.sortedPrefix_swap x hi hj]
  exact ⟨Filter.mem_of_superset (hF (mem_cofinite_ge (max i j + 1))) hsub,
    Filter.mem_of_superset (hF (mem_cofinite_ge (max i j + 1))) hsub'⟩

/-- For any filter `F` on `ℕ`, `prefixLexSWR Y F` satisfies Monotonicity. -/
theorem prefixLexSWR_isMono (Y : Set ℝ) (F : Filter ℕ) : IsMono (prefixLexSWR Y F) := by
  intro x y hxy
  have huniv : {n : ℕ | toLex (Order.sortedPrefix y n) ≤ toLex (Order.sortedPrefix x n)} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Order.sortedPrefix_le_of_pointwise_le (α := ↥Y)
      (fun k ↦ Subtype.coe_le_coe.mp (hxy k)) n
  change {n : ℕ | toLex (Order.sortedPrefix y n) ≤ toLex (Order.sortedPrefix x n)} ∈ F
  rw [huniv]
  exact Filter.univ_mem

/-- When `Y` is well-ordered and `F` is a proper filter containing all cofinite subsets of `ℕ`,
`prefixLexSWR Y F` satisfies Generalized Equity. -/
theorem prefixLexSWR_isGE (Y : Set ℝ) [WellFoundedLT ↥Y] {F : Filter ℕ} [Filter.NeBot F]
    (hF : F ≤ Filter.cofinite) : IsGE (prefixLexSWR Y F) := by
  rintro x y ⟨α, ⟨n₀, hn₀⟩, hpair, houtside⟩
  let S : Set ↥Y := {u : ↥Y | ∃ n ∈ α.Dom, y n = u}
  obtain ⟨u₀, ⟨K, hKdom, rfl⟩, hmin⟩ :=
    WellFounded.has_min wellFounded_lt S ⟨y n₀, n₀, hn₀, rfl⟩
  have hK_min : ∀ n ∈ α.Dom, (y K : ℝ) ≤ (y n : ℝ) := fun n hn ↦
    Subtype.coe_le_coe.mp (not_lt.mp (hmin (y n) ⟨n, hn, rfl⟩))
  have hKy_lt : y K < x K := by
    let K' := α.apply K hKdom
    have hK'dom : K' ∈ α.Dom := α.apply_mem_dom hKdom
    rcases hpair K hKdom with ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩
    · exact Subtype.coe_lt_coe.mp h1
    · exact absurd (h1.trans (h2.trans h3)) (not_lt.mpr (hK_min K' hK'dom))
  have hlt_eq : ∀ k, y k < y K → x k = y k := by
    intro k hk
    by_cases hkdom : k ∈ α.Dom
    · exact absurd (Subtype.coe_lt_coe.mpr hk) (not_lt.mpr (hK_min k hkdom))
    · exact houtside k hkdom
  have heq_ge : ∀ k, y k = y K → y K ≤ x k := by
    intro k hk
    by_cases hkdom : k ∈ α.Dom
    · let k' := α.apply k hkdom
      have hk'dom : k' ∈ α.Dom := α.apply_mem_dom hkdom
      rcases hpair k hkdom with ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩
      · exact le_of_lt (hk ▸ Subtype.coe_lt_coe.mp h1)
      · have hlt : (y k' : ℝ) < (y K : ℝ) := by
          calc (y k' : ℝ) < (y k : ℝ) := h1.trans (h2.trans h3)
          _ = (y K : ℝ) := congrArg Subtype.val hk
        exact absurd hlt (not_lt.mpr (hK_min k' hk'dom))
    · rw [houtside k hkdom, hk]
  have hgt_gt : ∀ k, y K < y k → y K < x k := by
    intro k hk
    by_cases hkdom : k ∈ α.Dom
    · let k' := α.apply k hkdom
      have hk'dom : k' ∈ α.Dom := α.apply_mem_dom hkdom
      rcases hpair k hkdom with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
      · exact hk.trans (Subtype.coe_lt_coe.mp h1)
      · have hle : (y K : ℝ) ≤ (y k' : ℝ) := hK_min k' hk'dom
        exact Subtype.coe_lt_coe.mp (lt_of_le_of_lt hle (h1.trans h2))
    · rwa [houtside k hkdom]
  refine Order.prefixLexLT_of_cofinite_le hF ⟨K + 1, fun n hn ↦ ?_⟩
  exact Order.sortedPrefix_lt_lex_of_threshold (y K) K rfl hKy_lt hlt_eq heq_ge hgt_gt (by omega)

/-- A nonprincipal ultrafilter on `ℕ` extending the cofinite filter. -/
noncomputable def nonprincipalUltrafilter : Ultrafilter ℕ :=
  Ultrafilter.of Filter.cofinite

/-- Prefix-lexicographic social welfare order on `ℕ → Y` induced by `nonprincipalUltrafilter`. -/
noncomputable def prefixLexSWO (Y : Set ℝ) : (ℕ → Y) → (ℕ → Y) → Prop :=
  prefixLexSWR Y (nonprincipalUltrafilter : Filter ℕ)

/-- `prefixLexSWO Y` is a complete social welfare order (`Order.IsPreferenceRel`). -/
theorem prefixLexSWO_isPreferenceRel (Y : Set ℝ) :
    Order.IsPreferenceRel (prefixLexSWO Y) :=
  ⟨fun x y ↦ (Order.prefixLexLE_total_ultrafilter nonprincipalUltrafilter y x).imp id id,
    fun _ _ _ hxy hyz ↦ Order.prefixLexLE_trans _ hyz hxy⟩

/-- Existence of a social welfare relation satisfying Generalized Equity, Finite Anonymity, and
Monotonicity on `ℕ → Y` for any well-ordered subset `Y ⊆ ℝ`. -/
theorem lemma3_swr {Y : Set ℝ} (hwf : WellFoundedLT ↥Y) :
    ∃ R : (ℕ → Y) → (ℕ → Y) → Prop,
      IsPreorder (ℕ → Y) R ∧ IsGE R ∧ IsAN R ∧ IsMono R :=
  ⟨prefixLexSWR Y Filter.cofinite, prefixLexSWR_isPreorder Y Filter.cofinite,
    prefixLexSWR_isGE Y le_rfl, prefixLexSWR_isAN Y le_rfl, prefixLexSWR_isMono Y Filter.cofinite⟩

/-- Existence of a social welfare order satisfying Generalized Equity, Finite Anonymity, and
Monotonicity on `ℕ → Y` for any well-ordered subset `Y ⊆ ℝ`. -/
theorem lemma3_swo_unrestricted {Y : Set ℝ} (hwf : WellFoundedLT ↥Y) :
    ∃ R : (ℕ → Y) → (ℕ → Y) → Prop,
      Order.IsPreferenceRel R ∧ IsGE R ∧ IsAN R ∧ IsMono R := by
  have hle : (nonprincipalUltrafilter : Filter ℕ) ≤ Filter.cofinite :=
    Ultrafilter.of_le Filter.cofinite
  exact ⟨prefixLexSWO Y, prefixLexSWO_isPreferenceRel Y, prefixLexSWR_isGE Y hle,
    prefixLexSWR_isAN Y hle, prefixLexSWR_isMono Y _⟩

/-- Existence of a social welfare order satisfying Generalized Equity, Finite Anonymity, and
Monotonicity on `ℕ → Y` for any well-ordered subset `Y ⊆ ℝ`. -/
theorem lemma3_swo {Y : Set ℝ} (hwf : WellFoundedLT ↥Y) :
    ∃ R : (ℕ → Y) → (ℕ → Y) → Prop,
      Order.IsPreferenceRel R ∧ IsGE R ∧ IsAN R ∧ IsMono R :=
  lemma3_swo_unrestricted hwf

/-- Infinite well-ordered utility domain `{1 - 1 / (n + 1) : n ∈ ℕ} ⊆ [0, 1]` witnessing
non-vacuous applicability of Lemma 2 on infinite domains. -/
def wellOrderedIncreasingSeqDomain : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 - 1 / ((n : ℝ) + 1)}

/-- `wellOrderedIncreasingSeqDomain` is an infinite well-ordered subset of `[0, 1]` admitting
both an SWR and an SWO satisfying `GE`, `AN`, and `M`. -/
theorem lemma3_infinite_domain_witness :
    wellOrderedIncreasingSeqDomain.Infinite ∧
      wellOrderedIncreasingSeqDomain ⊆ Set.Icc (0 : ℝ) 1 ∧
      WellFoundedLT ↥wellOrderedIncreasingSeqDomain ∧
      (∃ R : (ℕ → wellOrderedIncreasingSeqDomain) →
          (ℕ → wellOrderedIncreasingSeqDomain) → Prop,
        Order.IsPreferenceRel R ∧ IsGE R ∧ IsAN R ∧ IsMono R) := by
  have hsub : wellOrderedIncreasingSeqDomain ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨n, rfl⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa using one_div_le_one_div_of_le one_pos hn
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  let f : ℕ → wellOrderedIncreasingSeqDomain := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 1), n, rfl⟩
  have hf : StrictMono f := by
    intro m n hmn
    change 1 - 1 / ((m : ℝ) + 1) < 1 - 1 / ((n : ℝ) + 1)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
    linarith [one_div_lt_one_div_of_lt hm hlt]
  have hinf : wellOrderedIncreasingSeqDomain.Infinite := by
    have hinf' : (Set.range (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)))).Infinite := by
      have hinj : Function.Injective (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1))) :=
        fun m n hmn ↦ hf.injective (Subtype.ext hmn)
      exact Set.infinite_range_of_injective hinj
    exact hinf'.mono (Set.range_subset_iff.mpr fun n ↦ ⟨n, rfl⟩)
  have hwf : WellFoundedLT ↥wellOrderedIncreasingSeqDomain := by
    rw [wellOrdered_iff_no_strictAnti]
    rintro ⟨g, hg⟩
    have hmem : ∀ k : ℕ, ∃ n : ℕ, (g k : ℝ) = 1 - 1 / ((n : ℝ) + 1) := fun k ↦ (g k).2
    let seq : ℕ → ℕ := fun k ↦ (hmem k).choose
    have hanti : StrictAnti seq := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      have hlt : (g (k + 1) : ℝ) < g k := hg (Nat.lt_succ_self k)
      rw [(hmem (k + 1)).choose_spec, (hmem k).choose_spec] at hlt
      by_contra hnot
      push Not at hnot
      have hle : (f (seq k) : ℝ) ≤ f (seq (k + 1)) := hf.monotone hnot
      change 1 - 1 / ((seq k : ℝ) + 1) ≤ 1 - 1 / ((seq (k + 1) : ℝ) + 1) at hle
      linarith
    exact (Order.wellFoundedLT_iff_not_strictAnti (α := ℕ)).mp inferInstance ⟨seq, hanti⟩
  exact ⟨hinf, hsub, hwf, lemma3_swo hwf⟩

end Lemma3

end Papers.arxiv_2012_06481
