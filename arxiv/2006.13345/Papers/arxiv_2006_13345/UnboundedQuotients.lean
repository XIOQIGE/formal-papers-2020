module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Curious convergent
   series of integers with missing digits", arXiv:2006.13345v5, https://arxiv.org/abs/2006.13345.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2006_13345.BoundedQuotients

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# $\mathcal{G}$-adic Representations with Unbounded Quotients and Divergence Criteria

This module formalizes Section 3 (`lines 439–560`) of Melvyn B. Nathanson, *"Curious convergent
series of integers with missing digits"* (`arXiv:2006.13345v5`, `main.tex`):

- **Unbounded quotients and divergence of $\sum_{i \in I} |U_i| / d_i$ under bounded quotients**
  (`main.tex` lines 440–451, 476–479): `HasUnboundedQuotients`, exact equivalence with both
  `¬ ∃ d, Nat.GAdic.IsBoundedQuotients g d` and
  `Filter.limsup (fun i ↦ (Nat.GAdic.quotBase g i : ENNReal)) Filter.atTop = ⊤`, the uniform lower
  bound `1 / d ≤ |U_i| / d_i`, and the implication from convergence of
  $\sum_{i \in I} |U_i| / d_i$ to unbounded quotients
  (`hasUnboundedQuotients_of_summable_card_div_quotBase`).
- **Finiteness and infiniteness characterization of missing-digit sets** (`main.tex` lines
  459–464, 545–546): `missingDigitsSet_finite_iff_eventually_block_empty`,
  `missingDigitsSet_infinite_iff_frequently_block_nonempty`, and `missingDigitsSet_finite_iff`.
- **Super-logarithmic growth remark** (`main.tex` lines 468–479):
  `hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable` and
  `limsup_quotBase_eq_top_of_log_rpow_le_countingFn_of_not_summable`.
- **Product inequality and Theorem 2** (Eq. (12), Theorem 2, Eq. (13), `main.tex` lines 491–560):
  `one_sub_sum_le_prod_one_sub` and
  `hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase`.
- **Worked triangular-power example** (`main.tex` lines 518–521): `triPowSeq`
  ($g_i = 2^{i(i+1)/2}$, $d_i = 2^{i+1}$), `I = Set.univ`, `U _ = {0}` jointly satisfying all
  hypotheses of Theorem 2 (`triPowSeq_missingZero_hasUnboundedQuotients_and_not_summable`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2006_13345`:

- `HasUnboundedQuotients`, `hasUnboundedQuotients_iff_not_isBoundedQuotients`,
  `hasUnboundedQuotients_iff_limsup_eq_top`, `one_div_le_card_div_quotBase`,
  `not_summable_card_div_quotBase_of_isBoundedQuotients`,
  `hasUnboundedQuotients_of_summable_card_div_quotBase`
- `missingDigitsSet_finite_iff_eventually_block_empty`,
  `missingDigitsSet_infinite_iff_frequently_block_nonempty`, `missingDigitsSet_finite_iff`
- `hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable`,
  `limsup_quotBase_eq_top_of_log_rpow_le_countingFn_of_not_summable`
- `one_sub_sum_le_prod_one_sub`
- `hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase`,
  `not_summable_recip_of_summable_card_div_quotBase`
- `triPowSeq`, `isSeq_triPowSeq`, `quotBase_triPowSeq`, `triPowSeq_missingZero_infinite`,
  `triPowSeq_missingZero_summable_ratio`,
  `triPowSeq_missingZero_hasUnboundedQuotients_and_not_summable`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 3 (`lines 440–451`, `476–479`): `HasUnboundedQuotients`,
    `hasUnboundedQuotients_iff_not_isBoundedQuotients`,
    `hasUnboundedQuotients_iff_limsup_eq_top`, `one_div_le_card_div_quotBase`,
    `not_summable_card_div_quotBase_of_isBoundedQuotients`,
    `hasUnboundedQuotients_of_summable_card_div_quotBase`.
  - Section 3 (`lines 459–464`, `545–546`):
    `missingDigitsSet_finite_iff_eventually_block_empty`,
    `missingDigitsSet_infinite_iff_frequently_block_nonempty`, `missingDigitsSet_finite_iff`.
  - Section 3 (`lines 468–479`):
    `hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable`,
    `limsup_quotBase_eq_top_of_log_rpow_le_countingFn_of_not_summable`.
  - Section 3 (`lines 494–499`, Eq. (12)):
    `one_sub_sum_le_prod_one_sub`.
  - Section 3, Theorem 2 (Eq. (13), `lines 502–560`):
    `hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase`,
    `not_summable_recip_of_summable_card_div_quotBase`.
  - Section 3 (`lines 518–521`): `triPowSeq`, `isSeq_triPowSeq`, `quotBase_triPowSeq`,
    `triPowSeq_missingZero_infinite`, `triPowSeq_missingZero_summable_ratio`,
    `triPowSeq_missingZero_hasUnboundedQuotients_and_not_summable`.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2006_13345

/-! ### Unbounded quotients and divergence of $\sum_{i \in I} |U_i| / d_i$ -/

section UnboundedQuotientsPredicate

/-- A sequence `g : ℕ → ℕ` has unbounded quotients if its quotient bases `Nat.GAdic.quotBase g i`
are not bounded above by any natural number `d`. -/
def HasUnboundedQuotients (g : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ i : ℕ, d < Nat.GAdic.quotBase g i

/-- Unfolding characterization of `HasUnboundedQuotients`. -/
theorem hasUnboundedQuotients_def {g : ℕ → ℕ} :
    HasUnboundedQuotients g ↔ ∀ d : ℕ, ∃ i : ℕ, d < Nat.GAdic.quotBase g i :=
  Iff.rfl

/-- For a $\mathcal{G}$-adic sequence `g`, `HasUnboundedQuotients g` holds if and only if `g` does
not have bounded quotients for any bound `d`. -/
theorem hasUnboundedQuotients_iff_not_isBoundedQuotients {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) :
    HasUnboundedQuotients g ↔ ¬ ∃ d : ℕ, Nat.GAdic.IsBoundedQuotients g d := by
  simp only [hasUnboundedQuotients_def, Nat.GAdic.isBoundedQuotients_iff, hg, true_and,
    not_exists, not_forall, not_le]

/-- `HasUnboundedQuotients g` is equivalent to $\limsup_{i \to \infty} d_i = \infty$ in
`ENNReal`. -/
theorem hasUnboundedQuotients_iff_limsup_eq_top (g : ℕ → ℕ) :
    HasUnboundedQuotients g ↔
      Filter.limsup (fun i : ℕ ↦ (Nat.GAdic.quotBase g i : ENNReal)) Filter.atTop = ⊤ := by
  constructor
  · intro hunb
    by_contra hne
    obtain ⟨d, hd⟩ := ENNReal.exists_nat_gt hne
    have hfreq :
        ∃ᶠ i : ℕ in Filter.atTop, (d : ENNReal) ≤ (Nat.GAdic.quotBase g i : ENNReal) := by
      rw [Filter.frequently_atTop]
      intro N
      let M : ℕ := max d ((Finset.range N).sup (Nat.GAdic.quotBase g))
      obtain ⟨i, hi⟩ := (hasUnboundedQuotients_def.mp hunb) M
      have hiN : N ≤ i := by
        by_contra hlt
        push Not at hlt
        have hle : Nat.GAdic.quotBase g i ≤ (Finset.range N).sup (Nat.GAdic.quotBase g) :=
          Finset.le_sup (f := Nat.GAdic.quotBase g) (Finset.mem_range.mpr hlt)
        have hleM : Nat.GAdic.quotBase g i ≤ M := le_trans hle (le_max_right _ _)
        omega
      refine ⟨i, hiN, ?_⟩
      exact_mod_cast (le_trans (le_max_left d _) hi.le)
    have hle : (d : ENNReal) ≤
        Filter.limsup (fun i : ℕ ↦ (Nat.GAdic.quotBase g i : ENNReal)) Filter.atTop :=
      Filter.le_limsup_of_frequently_le hfreq
    exact hd.not_ge hle
  · intro htop
    rw [hasUnboundedQuotients_def]
    intro d
    have hlt : (d : ENNReal) <
        Filter.limsup (fun i : ℕ ↦ (Nat.GAdic.quotBase g i : ENNReal)) Filter.atTop := by
      rw [htop]
      exact ENNReal.natCast_lt_top d
    obtain ⟨i, hi⟩ := (Filter.frequently_lt_of_lt_limsup (h := hlt)).exists
    exact ⟨i, by exact_mod_cast hi⟩

/-- If `g` has `d`-bounded quotients and `U` is a proper digit filter on `I`, then
`1 / d ≤ |U_i| / d_i` for every `i ∈ I`. -/
theorem one_div_le_card_div_quotBase {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) :
    (1 : ℝ) / (d : ℝ) ≤ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) := by
  obtain ⟨hg, hle⟩ := Nat.GAdic.isBoundedQuotients_iff.mp hgd
  have hU_ge : (1 : ℝ) ≤ ((U i).card : ℝ) := by exact_mod_cast hU.one_le_card hi
  have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
    Nat.cast_pos.mpr (hg.quotBase_pos i)
  have hq_le : (Nat.GAdic.quotBase g i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hle i)
  exact div_le_div₀ (Nat.cast_nonneg _) hU_ge hq_pos hq_le

/-- Under bounded quotients, an infinite index set `I`, and a proper digit filter `U`, the ratio
series $\sum_{i \in I} |U_i| / d_i$ diverges. -/
theorem not_summable_card_div_quotBase_of_isBoundedQuotients {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) {I : Set ℕ} (hI : I.Infinite) {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) :
    ¬ Summable (fun i : I ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := by
  intro hsum
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := hgd.two_le; omega)
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := by positivity
  have hev :
      ∀ᶠ i : I in Filter.cofinite,
        ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) < (1 : ℝ) / (d : ℝ) :=
    hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hinv_pos)
  have : Infinite I := hI.to_subtype
  obtain ⟨i, hi_lt⟩ := hev.exists
  exact hi_lt.not_ge (one_div_le_card_div_quotBase hgd hU i.2)

/-- Contrapositive criterion: if `g` is $\mathcal{G}$-adic, `I` is infinite, `U` is a proper digit
filter, and $\sum_{i \in I} |U_i| / d_i$ converges, then `g` has unbounded quotients. -/
theorem hasUnboundedQuotients_of_summable_card_div_quotBase {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} (hI : I.Infinite) {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    (hsum : Summable (fun i : I ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))) :
    HasUnboundedQuotients g := by
  rw [hasUnboundedQuotients_iff_not_isBoundedQuotients hg]
  rintro ⟨d, hgd⟩
  exact not_summable_card_div_quotBase_of_isBoundedQuotients hgd hI hU hsum

end UnboundedQuotientsPredicate

/-! ### Finiteness and infiniteness characterization of missing-digit sets -/

section FinitenessCharacterization

/-- A missing-digit set `missingDigitsSet g I U` is finite if and only if its blocks
`missingDigitsBlock g I U k` are eventually empty. -/
theorem missingDigitsSet_finite_iff_eventually_block_empty {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) :
    (missingDigitsSet g I U).Finite ↔
      ∀ᶠ k : ℕ in Filter.atTop, missingDigitsBlock g I U k = ∅ := by
  have hmono : StrictMono g := (Nat.GAdic.isSeq_iff.mp hg).1
  constructor
  · intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨K, hK⟩ := hg.exists_gt B
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    have hnA : n ∈ missingDigitsSet g I U :=
      (mem_missingDigitsSet_iff_exists_block hg).mpr ⟨k, hn⟩
    have hn_le : n ≤ B := hB hnA
    have hgk_le : g k ≤ n :=
      (Nat.GAdic.mem_block_iff.mp (missingDigitsBlock_subset_block g I U k hn)).1
    have hgK_le : g K ≤ g k := hmono.monotone hk
    omega
  · intro hev
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    have hsub :
        missingDigitsSet g I U ⊆ ⋃ k ∈ (Finset.range K : Set ℕ),
          (missingDigitsBlock g I U k : Set ℕ) := by
      intro n hn
      obtain ⟨k, hk⟩ := (mem_missingDigitsSet_iff_exists_block hg).mp hn
      have hk_lt : k < K := by
        by_contra hge
        push Not at hge
        have hemp := hK k hge
        rw [hemp] at hk
        exact Finset.notMem_empty n hk
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt)) hk
    exact ((Finset.range K).finite_toSet.biUnion fun k _ ↦
      (missingDigitsBlock g I U k).finite_toSet).subset hsub

/-- A missing-digit set `missingDigitsSet g I U` is infinite if and only if infinitely many blocks
`missingDigitsBlock g I U k` are nonempty. -/
theorem missingDigitsSet_infinite_iff_frequently_block_nonempty {g : ℕ → ℕ}
    (hg : Nat.GAdic.IsSeq g) (I : Set ℕ) (U : ℕ → Finset ℕ) :
    (missingDigitsSet g I U).Infinite ↔
      ∃ᶠ k : ℕ in Filter.atTop, (missingDigitsBlock g I U k).Nonempty := by
  change ¬ (missingDigitsSet g I U).Finite ↔ _
  rw [missingDigitsSet_finite_iff_eventually_block_empty hg I U, Filter.not_eventually]
  simp only [← Finset.nonempty_iff_ne_empty]

/-- Exact finiteness criterion for `missingDigitsSet g I U`: it is finite if and only if `I` is
cofinite (`Iᶜ.Finite`) and `U i = Finset.Icc 1 (Nat.GAdic.quotBase g i - 1)` for all sufficiently
large `i`. -/
theorem missingDigitsSet_finite_iff {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) :
    (missingDigitsSet g I U).Finite ↔
      Iᶜ.Finite ∧ ∀ᶠ i : ℕ in Filter.atTop, U i = Finset.Icc 1 (Nat.GAdic.quotBase g i - 1) := by
  rw [missingDigitsSet_finite_iff_eventually_block_empty hg I U]
  simp only [missingDigitsBlock_eq_empty_iff hg hU, Filter.eventually_and]
  refine and_congr_left fun _ ↦ ?_
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  rfl

end FinitenessCharacterization

/-! ### Super-logarithmic index growth forces unbounded quotients -/

section SuperLogarithmicRemark

/-- If `I(k) ≥ (log k) ^ (1 + δ)` for some `δ > 0` and all sufficiently large `k`, and the
harmonic series over `missingDigitsSet g I U` diverges, then `g` has unbounded quotients. -/
theorem hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable
    {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀, (Real.log (k : ℝ)) ^ (1 + δ) ≤ (countingFn I k : ℝ))
    (hdiv : ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ))) :
    HasUnboundedQuotients g := by
  rw [hasUnboundedQuotients_iff_not_isBoundedQuotients hg]
  rintro ⟨d, hgd⟩
  have hd_two : 2 ≤ d := hgd.two_le
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hratio_gt : (1 : ℝ) < (d : ℝ) / ((d : ℝ) - 1) := (one_lt_div hd_sub_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((d : ℝ) / ((d : ℝ) - 1)) := Real.log_pos hratio_gt
  let C : ℝ := (1 + 1 : ℝ) / Real.log ((d : ℝ) / ((d : ℝ) - 1))
  have htend : Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop C)
  let k₁ : ℕ := max (max k₀ K) 2
  have hsum : Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
    refine summable_recip_of_isBoundedQuotients hgd hU (δ := 1) one_pos (k₀ := k₁) fun k hk ↦ ?_
    have hk_k₀ : k₀ ≤ k := le_trans (le_trans (le_max_left k₀ K) (le_max_left _ 2)) hk
    have hk_K : K ≤ k := le_trans (le_trans (le_max_right k₀ K) (le_max_left _ 2)) hk
    have hk_two : 2 ≤ k := le_trans (le_max_right _ 2) hk
    have hk_gt_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt_one
    have hC_le : C ≤ (Real.log (k : ℝ)) ^ δ := hK k hk_K
    have hpow_split :
        (Real.log (k : ℝ)) ^ (1 + δ) = Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ δ := by
      rw [Real.rpow_add hlogk_pos, Real.rpow_one]
    calc ((1 + 1 : ℝ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1))
        = Real.log (k : ℝ) * C := by dsimp only [C]; ring
      _ ≤ Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ δ :=
          mul_le_mul_of_nonneg_left hC_le hlogk_pos.le
      _ = (Real.log (k : ℝ)) ^ (1 + δ) := hpow_split.symm
      _ ≤ (countingFn I k : ℝ) := hI k hk_k₀
  exact hdiv hsum

/-- Equivalent `limsup = ⊤` formulation of the super-logarithmic growth criterion: under the same
hypotheses, $\limsup_{i \to \infty} d_i = \infty$ in `ENNReal`. -/
theorem limsup_quotBase_eq_top_of_log_rpow_le_countingFn_of_not_summable
    {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀, (Real.log (k : ℝ)) ^ (1 + δ) ≤ (countingFn I k : ℝ))
    (hdiv : ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ))) :
    Filter.limsup (fun i : ℕ ↦ (Nat.GAdic.quotBase g i : ENNReal)) Filter.atTop = ⊤ :=
  (hasUnboundedQuotients_iff_limsup_eq_top g).mp
    (hasUnboundedQuotients_of_log_rpow_le_countingFn_of_not_summable hg hU hδ hI hdiv)

end SuperLogarithmicRemark

/-! ### Weierstrass product inequality and divergence criterion for unbounded quotients -/

section ProductInequalityAndDivergence

/-- Weierstrass product inequality: for any finite set `s` and weights `x i ∈ [0, 1]`,
`1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hxa : 0 ≤ x a ∧ x a ≤ 1 := hx a (Finset.mem_cons_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ (hxs i hi).1
    have hmul : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left (ih hxs) (by linarith)
    nlinarith

private theorem exists_pos_le_prod_one_sub_card_div_quotBase {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    (hsum : Summable (fun i : I ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, δ ≤
        ∏ i ∈ activeRange I (k + 1),
          (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := by
  let f : ℕ → ℝ :=
    I.indicator fun i ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)
  have hf_sum : Summable f :=
    (summable_subtype_iff_indicator (f := fun i : ℕ ↦
      ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))).mp hsum
  have hf_nonneg : ∀ i : ℕ, 0 ≤ f i := fun i ↦ by
    dsimp only [f]
    by_cases hi : i ∈ I
    · rw [Set.indicator_of_mem hi]
      positivity
    · rw [Set.indicator_of_notMem hi]
  set S : ℝ := ∑' i : ℕ, f i
  have htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, f i) atTop (𝓝 S) :=
    hf_sum.hasSum.tendsto_sum_nat
  obtain ⟨i₀, hi₀⟩ :=
    (htend.eventually (lt_mem_nhds (by linarith : S - (1 / 2 : ℝ) < S))).exists
  let p : ℕ → ℝ := fun i ↦ 1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)
  have hp_pos : ∀ i ∈ I, 0 < p i := by
    intro i hi
    have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
      Nat.cast_pos.mpr (hg.quotBase_pos i)
    have hlt : ((U i).card : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
      Nat.cast_lt.mpr (hU.card_lt hi)
    have hdiv_lt : ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) < 1 :=
      (div_lt_one hq_pos).mpr hlt
    dsimp only [p]
    linarith
  have hp_le_one : ∀ i : ℕ, p i ≤ 1 := fun i ↦ by
    have hnonneg : 0 ≤ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) := by positivity
    dsimp only [p]
    linarith
  let δ : ℝ := (1 / 2 : ℝ) * ∏ i ∈ activeRange I i₀, p i
  have hδ_pos : 0 < δ := by
    refine mul_pos (by norm_num) ?_
    exact Finset.prod_pos fun i hi ↦ hp_pos i (mem_activeRange_iff.mp hi).2
  refine ⟨δ, hδ_pos, fun k ↦ ?_⟩
  let s₁ : Finset ℕ := activeRange I (k + 1) ∩ Finset.range i₀
  let s₂ : Finset ℕ := activeRange I (k + 1) \ Finset.range i₀
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
  have hunion : s₁ ∪ s₂ = activeRange I (k + 1) := by
    ext i
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hprod_split :
      ∏ i ∈ activeRange I (k + 1), p i = (∏ i ∈ s₁, p i) * ∏ i ∈ s₂, p i := by
    rw [← hunion, Finset.prod_union hdisj]
  have hs₁_sub : s₁ ⊆ activeRange I i₀ := by
    intro i hi
    have hmem := Finset.mem_inter.mp hi
    exact mem_activeRange_iff.mpr
      ⟨Finset.mem_range.mp hmem.2, (mem_activeRange_iff.mp hmem.1).2⟩
  have hprod_s₁ : ∏ i ∈ activeRange I i₀, p i ≤ ∏ i ∈ s₁, p i := by
    have hsplit_i₀ :
        ∏ i ∈ activeRange I i₀, p i =
          (∏ i ∈ s₁, p i) * ∏ i ∈ activeRange I i₀ \ s₁, p i := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs₁_sub]
    have hrest_le : ∏ i ∈ activeRange I i₀ \ s₁, p i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ (hp_pos i (mem_activeRange_iff.mp
        (Finset.mem_sdiff.mp hi).1).2).le) (fun i _ ↦ hp_le_one i)
    have hs₁_nonneg : 0 ≤ ∏ i ∈ s₁, p i :=
      Finset.prod_nonneg fun i hi ↦ (hp_pos i (mem_activeRange_iff.mp (hs₁_sub hi)).2).le
    calc ∏ i ∈ activeRange I i₀, p i
        = (∏ i ∈ s₁, p i) * ∏ i ∈ activeRange I i₀ \ s₁, p i := hsplit_i₀
      _ ≤ (∏ i ∈ s₁, p i) * 1 := mul_le_mul_of_nonneg_left hrest_le hs₁_nonneg
      _ = ∏ i ∈ s₁, p i := mul_one _
  have hs₂_sum_lt :
      ∑ i ∈ s₂, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) < (1 / 2 : ℝ) := by
    have hdisj_r : Disjoint (Finset.range i₀) s₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi2).2 hi1
    have hsum_eq :
        ∑ i ∈ s₂, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) = ∑ i ∈ s₂, f i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiI : i ∈ I := (mem_activeRange_iff.mp (Finset.mem_sdiff.mp hi).1).2
      dsimp only [f]
      rw [Set.indicator_of_mem hiI]
    have htot_le : (∑ i ∈ Finset.range i₀, f i) + (∑ i ∈ s₂, f i) ≤ S := by
      rw [← Finset.sum_union hdisj_r]
      exact hf_sum.sum_le_tsum (Finset.range i₀ ∪ s₂) fun i _ ↦ hf_nonneg i
    rw [hsum_eq]
    linarith
  have hprod_s₂ : (1 / 2 : ℝ) ≤ ∏ i ∈ s₂, p i := by
    have hweier := one_sub_sum_le_prod_one_sub s₂ (x := fun i ↦
        ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) (fun i hi ↦ by
      have hiI : i ∈ I := (mem_activeRange_iff.mp (Finset.mem_sdiff.mp hi).1).2
      have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_pos.mpr (hg.quotBase_pos i)
      have hle : ((U i).card : ℝ) ≤ (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_le.mpr (hU.card_lt hiI).le
      exact ⟨by positivity, (div_le_one hq_pos).mpr hle⟩)
    linarith
  have hi₀_nonneg : 0 ≤ ∏ i ∈ activeRange I i₀, p i :=
    Finset.prod_nonneg fun i hi ↦ (hp_pos i (mem_activeRange_iff.mp hi).2).le
  calc δ = (1 / 2 : ℝ) * ∏ i ∈ activeRange I i₀, p i := rfl
    _ = (∏ i ∈ activeRange I i₀, p i) * (1 / 2 : ℝ) := mul_comm _ _
    _ ≤ (∏ i ∈ s₁, p i) * ∏ i ∈ s₂, p i :=
        mul_le_mul hprod_s₁ hprod_s₂ (by norm_num) (le_trans hi₀_nonneg hprod_s₁)
    _ = ∏ i ∈ activeRange I (k + 1), p i := hprod_split.symm

/-- Sufficient condition for divergence under unbounded quotients: if `g` is a $\mathcal{G}$-adic
sequence, `I` is infinite, `U` is a proper digit filter on `I`, `missingDigitsSet g I U` is
infinite, and $\sum_{i \in I} |U_i| / d_i < \infty$, then `g` has unbounded quotients and the
harmonic series $\sum_{a \in A} 1 / a$ diverges. -/
theorem hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase
    {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ} (hI : I.Infinite)
    {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    (hA : (missingDigitsSet g I U).Infinite)
    (hsum : Summable (fun i : I ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))) :
    HasUnboundedQuotients g ∧
      ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  refine ⟨hasUnboundedQuotients_of_summable_card_div_quotBase hg hI hU hsum, ?_⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_le_prod_one_sub_card_div_quotBase hg hU hsum
  have hfreq_ne : ∃ᶠ k : ℕ in Filter.atTop, (missingDigitsBlock g I U k).Nonempty :=
    (missingDigitsSet_infinite_iff_frequently_block_nonempty hg I U).mp hA
  have hfreq_div :
      ∃ᶠ k : ℕ in Filter.atTop,
        (1 / 2 : ℝ) * δ ≤ ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ) := by
    refine hfreq_ne.mono fun k hne ↦ ?_
    have hgk1_pos : (0 : ℝ) < (g (k + 1) : ℝ) := Nat.cast_pos.mpr (hg.pos (k + 1))
    have htwo :
        (((∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
            (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) : ℕ) : ℝ) ≤
          2 * ((missingDigitsBlock g I U k).card : ℝ) := by
      exact_mod_cast (card_missingDigitsBlock_le_and_le_two_mul hg hU hne).2
    have hstep := div_le_div_of_nonneg_right htwo hgk1_pos.le
    rw [prod_one_sub_card_div_quotBase hg hU k] at hstep
    have hprod_ge : δ ≤
        ∏ i ∈ activeRange I (k + 1),
          (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := hδ_le k
    linarith [show (2 * ((missingDigitsBlock g I U k).card : ℝ)) / (g (k + 1) : ℝ) =
      2 * (((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) by ring]
  exact not_summable_recip_of_frequently_block_div_ge hg (by positivity) hfreq_div

/-- Harmonic-series divergence projection from
`hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase`. -/
theorem not_summable_recip_of_summable_card_div_quotBase
    {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ} (hI : I.Infinite)
    {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    (hA : (missingDigitsSet g I U).Infinite)
    (hsum : Summable (fun i : I ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))) :
    ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) :=
  (hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase
    hg hI hU hA hsum).2

end ProductInequalityAndDivergence

/-! ### Worked example: triangular powers of two with missing digit zero -/

section TriangularPowerExample

/-- The $\mathcal{G}$-adic sequence $g_i = 2^{i(i+1)/2}$, whose quotient bases are
$d_i = 2^{i+1}$. -/
def triPowSeq (i : ℕ) : ℕ :=
  2 ^ (i * (i + 1) / 2)

/-- Unfolding formula for `triPowSeq`. -/
theorem triPowSeq_def (i : ℕ) : triPowSeq i = 2 ^ (i * (i + 1) / 2) := by
  rfl

/-- Initial value `triPowSeq 0 = 1`. -/
@[simp]
theorem triPowSeq_zero : triPowSeq 0 = 1 := by
  simp [triPowSeq_def]

/-- Multiplicative recurrence `triPowSeq (i + 1) = triPowSeq i * 2 ^ (i + 1)`. -/
theorem triPowSeq_succ (i : ℕ) : triPowSeq (i + 1) = triPowSeq i * 2 ^ (i + 1) := by
  rw [triPowSeq_def, triPowSeq_def, ← pow_add]
  congr 1
  have htri : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
  rw [htri, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- `triPowSeq` is a valid $\mathcal{G}$-adic sequence. -/
theorem isSeq_triPowSeq : Nat.GAdic.IsSeq triPowSeq := by
  rw [Nat.GAdic.isSeq_iff]
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, triPowSeq_zero, fun i ↦ ?_⟩
  · rw [triPowSeq_succ]
    have hpos : 0 < triPowSeq i := by
      rw [triPowSeq_def]
      positivity
    have htwo : 2 ≤ 2 ^ (i + 1) := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le i))
    nlinarith
  · exact ⟨2 ^ (i + 1), triPowSeq_succ i⟩

/-- Exact quotient bases `Nat.GAdic.quotBase triPowSeq i = 2 ^ (i + 1)`. -/
@[simp]
theorem quotBase_triPowSeq (i : ℕ) : Nat.GAdic.quotBase triPowSeq i = 2 ^ (i + 1) := by
  rw [Nat.GAdic.quotBase_def, triPowSeq_succ, Nat.mul_div_right _ (isSeq_triPowSeq.pos i)]

/-- Forbidding digit `0` at every index is a proper digit filter for `triPowSeq`. -/
theorem isProperDigitFilter_triPowSeq_zero :
    IsProperDigitFilter triPowSeq Set.univ (fun _ ↦ {0}) := by
  rw [isProperDigitFilter_def]
  intro i _
  refine ⟨Finset.singleton_nonempty 0, ?_⟩
  rw [quotBase_triPowSeq, Finset.ssubset_iff_of_subset]
  · have htwo : 2 ≤ 2 ^ (i + 1) := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le i))
    exact ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_range.mpr (pow_pos (by decide : 0 < 2) (i + 1))

/-- The missing-zero set for `triPowSeq` on `I = Set.univ` is infinite. -/
theorem triPowSeq_missingZero_infinite :
    (missingDigitsSet triPowSeq Set.univ (fun _ ↦ {0})).Infinite := by
  rw [missingDigitsSet_infinite_iff_frequently_block_nonempty isSeq_triPowSeq]
  refine Filter.Frequently.of_forall fun k ↦ ?_
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hU_eq := ((missingDigitsBlock_eq_empty_iff isSeq_triPowSeq
    isProperDigitFilter_triPowSeq_zero k).mp hemp).2
  have hmem : (0 : ℕ) ∈ Finset.Icc 1 (Nat.GAdic.quotBase triPowSeq k - 1) :=
    hU_eq ▸ Finset.mem_singleton_self 0
  simp at hmem

/-- The ratio series $\sum_{i \in \mathbb{N}} |\{0\}| / 2^{i+1} = \sum_{i=0}^\infty 2^{-(i+1)}$
converges. -/
theorem triPowSeq_missingZero_summable_ratio :
    Summable (fun i : (Set.univ : Set ℕ) ↦
      (({0} : Finset ℕ).card : ℝ) / (Nat.GAdic.quotBase triPowSeq i : ℝ)) := by
  refine (summable_subtype_iff_indicator (s := (Set.univ : Set ℕ)) (f := fun i : ℕ ↦
    (({0} : Finset ℕ).card : ℝ) / (Nat.GAdic.quotBase triPowSeq i : ℝ))).mpr ?_
  have hfun :
      (Set.univ : Set ℕ).indicator
          (fun i : ℕ ↦ (({0} : Finset ℕ).card : ℝ) / (Nat.GAdic.quotBase triPowSeq i : ℝ)) =
        fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
    funext i
    rw [Set.indicator_univ, Finset.card_singleton, Nat.cast_one, quotBase_triPowSeq, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ', one_div_mul_eq_div, div_pow, one_pow]
    ring
  rw [hfun]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)

/-- Worked example for the unbounded-quotient divergence theorem: the sequence
$g_i = 2^{i(i+1)/2}$ ($d_i = 2^{i+1}$) with $I = \mathbb{N}$ and $U_i = \{0\}$ has unbounded
quotients and a divergent harmonic series. -/
theorem triPowSeq_missingZero_hasUnboundedQuotients_and_not_summable :
    HasUnboundedQuotients triPowSeq ∧
      ¬ Summable (fun a : missingDigitsSet triPowSeq Set.univ (fun _ ↦ {0}) ↦
        (1 : ℝ) / (a : ℝ)) :=
  hasUnboundedQuotients_and_not_summable_recip_of_summable_card_div_quotBase
    isSeq_triPowSeq Set.infinite_univ isProperDigitFilter_triPowSeq_zero
    triPowSeq_missingZero_infinite triPowSeq_missingZero_summable_ratio

end TriangularPowerExample

end Papers.arxiv_2006_13345
