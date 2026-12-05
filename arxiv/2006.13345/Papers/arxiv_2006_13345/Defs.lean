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

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.Additive.GAdic.Basic

/-!
# Missing-Digit Sets in $\mathcal{G}$-adic Numeration Systems and Counting Functions

This module formalizes the core definitions and counting/density bridges from Sections 1–2 of
Melvyn B. Nathanson, *"Curious convergent series of integers with missing digits"*
(`arXiv:2006.13345v5`, `main.tex`):

- **Proper digit filters and missing-digit sets (Eq. (3))**:
  `IsProperDigitFilter`, `missingDigitsBlock` ($A_k$), `missingDigitsSet` ($A$), block partition
  identities, and base-$g$ / decimal Kempner specializations (`baseMissingDigitSet`,
  `decimalMissingDigitSet`).
- **Counting functions and asymptotic density bridges (`main.tex` lines 255–261)**:
  `countingFn` ($A(n) = \lvert A \cap [0, n]\rvert$) and exact bridges to
  `Dynamics.upperNaturalDensity` ($d_U(A)$) and `ProbabilityTheory.HasAsymptoticDensity` ($d(A)$).

## Main declarations

- `Papers.arxiv_2006_13345.IsProperDigitFilter`,
  `Papers.arxiv_2006_13345.missingDigitsBlock`,
  `Papers.arxiv_2006_13345.missingDigitsSet`,
  `Papers.arxiv_2006_13345.baseMissingDigitSet`,
  `Papers.arxiv_2006_13345.decimalMissingDigitSet`
- `Papers.arxiv_2006_13345.countingFn`,
  `Papers.arxiv_2006_13345.upperNaturalDensity_eq_limsup_countingFn_div`,
  `Papers.arxiv_2006_13345.hasAsymptoticDensity_iff_tendsto_countingFn_div`,
  `Papers.arxiv_2006_13345.hasAsymptoticDensity_zero_iff_upperNaturalDensity_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 1 (`lines 105–143`, Eqs. (1)–(2)):
    `baseMissingDigitSet`, `decimalMissingDigitSet`, `baseMissingDigitSet_eq_missingDigitsSet`,
    bridging to `Nat.GAdic.IsSeq` and `Nat.GAdic.IsSeq.existsUnique_pos_representation`.
  - Section 2 (`lines 165–180`, Eq. (3)):
    `IsProperDigitFilter`, `missingDigitsBlock`, `missingDigitsSet`,
    `missingDigitsSet_eq_iUnion_block`, `missingDigitsBlock_pairwiseDisjoint`.
  - Section 2 (`lines 255–261`): `countingFn`, `upperNaturalDensity_eq_limsup_countingFn_div`,
    `hasAsymptoticDensity_iff_tendsto_countingFn_div`,
    `hasAsymptoticDensity_zero_iff_upperNaturalDensity_eq_zero`.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2006_13345

/-! ### Proper digit filters and missing-digit blocks -/

section MissingDigitsDefs

/-- A family of forbidden digit sets `U : ℕ → Finset ℕ` is a proper digit filter on an index set
`I : Set ℕ` for a $\mathcal{G}$-adic sequence `g` if for every `i ∈ I`, `U i` is a nonempty
proper subset of `{0, ..., quotBase g i - 1}`. -/
def IsProperDigitFilter (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i)

/-- Unfolding characterization of `IsProperDigitFilter`. -/
theorem isProperDigitFilter_def {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} :
    IsProperDigitFilter g I U ↔
      ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i) :=
  Iff.rfl

/-- Characterization of `IsProperDigitFilter` in terms of closed intervals
`Finset.Icc 0 (quotBase g i - 1)`. -/
theorem isProperDigitFilter_iff_Icc {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ}
    {U : ℕ → Finset ℕ} :
    IsProperDigitFilter g I U ↔
      ∀ i ∈ I, (U i).Nonempty ∧ U i ⊂ Finset.Icc 0 (Nat.GAdic.quotBase g i - 1) := by
  have hrange : ∀ i, Finset.range (Nat.GAdic.quotBase g i) =
      Finset.Icc 0 (Nat.GAdic.quotBase g i - 1) := fun i ↦ by
    ext x
    have hpos := hg.quotBase_pos i
    simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    omega
  simp only [isProperDigitFilter_def, hrange]

namespace IsProperDigitFilter

/-- At an active index `i ∈ I`, `U i` is nonempty. -/
theorem nonempty {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) : (U i).Nonempty :=
  (hU i hi).1

/-- At an active index `i ∈ I`, `U i` is strictly contained in `Finset.range (quotBase g i)`. -/
theorem ssubset {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) :
    U i ⊂ Finset.range (Nat.GAdic.quotBase g i) :=
  (hU i hi).2

/-- At an active index `i ∈ I`, `U i` is a subset of `Finset.range (quotBase g i)`. -/
theorem subset {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) :
    U i ⊆ Finset.range (Nat.GAdic.quotBase g i) :=
  (hU.ssubset hi).subset

/-- At an active index `i ∈ I`, `1 ≤ (U i).card`. -/
theorem one_le_card {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) : 1 ≤ (U i).card :=
  Finset.Nonempty.card_pos (hU.nonempty hi)

/-- At an active index `i ∈ I`, `(U i).card < Nat.GAdic.quotBase g i`. -/
theorem card_lt {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) :
    (U i).card < Nat.GAdic.quotBase g i :=
  (Finset.card_lt_card (hU.ssubset hi)).trans_eq (Finset.card_range _)

/-- At an active index `i ∈ I`, at least one digit in `[0, quotBase g i - 1]` remains allowed. -/
theorem one_le_quotBase_sub_card {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {i : ℕ} (hi : i ∈ I) :
    1 ≤ Nat.GAdic.quotBase g i - (U i).card := by
  have hlt := hU.card_lt hi
  omega

end IsProperDigitFilter

/-- The `k`-th missing-digit block $A_k$: integers `n ∈ [g k, g (k + 1) - 1]` whose
$\mathcal{G}$-adic digits satisfy `Nat.GAdic.digit g n i ∉ U i` for all `i ∈ I ∩ [0, k]`. -/
noncomputable def missingDigitsBlock (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    Finset ℕ := by
  classical
  exact (Nat.GAdic.block g (k + 1)).filter fun n ↦
    ∀ i ≤ k, i ∈ I → Nat.GAdic.digit g n i ∉ U i

/-- Definitional unfolding of `missingDigitsBlock`. -/
theorem missingDigitsBlock_def (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    missingDigitsBlock g I U k = by
      classical
      exact (Nat.GAdic.block g (k + 1)).filter fun n ↦
        ∀ i ≤ k, i ∈ I → Nat.GAdic.digit g n i ∉ U i := by
  rfl

/-- Membership characterization for `missingDigitsBlock`. -/
@[simp, grind =]
theorem mem_missingDigitsBlock_iff {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} {k n : ℕ} :
    n ∈ missingDigitsBlock g I U k ↔
      n ∈ Nat.GAdic.block g (k + 1) ∧ ∀ i ≤ k, i ∈ I → Nat.GAdic.digit g n i ∉ U i := by
  classical
  rw [missingDigitsBlock_def]
  exact Finset.mem_filter

/-- Every element of `missingDigitsBlock g I U k` lies in `Nat.GAdic.block g (k + 1)`. -/
theorem missingDigitsBlock_subset_block (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    missingDigitsBlock g I U k ⊆ Nat.GAdic.block g (k + 1) :=
  fun _ hn ↦ (mem_missingDigitsBlock_iff.mp hn).1

/-- Every element of `missingDigitsBlock g I U k` is strictly positive when `g` is
$\mathcal{G}$-adic. -/
theorem pos_of_mem_missingDigitsBlock {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {I : Set ℕ}
    {U : ℕ → Finset ℕ} {k n : ℕ} (hn : n ∈ missingDigitsBlock g I U k) : 0 < n := by
  have hmem := Nat.GAdic.mem_block_iff.mp (missingDigitsBlock_subset_block g I U k hn)
  exact lt_of_lt_of_le (hg.pos k) hmem.1

/-- The missing-digit set $A$: positive integers `n` whose $\mathcal{G}$-adic representation
$n = \sum_{i=0}^k c_i g_i$ (`k = Nat.GAdic.len g n - 1`) satisfies `c_i ∉ U i` for all
`i ∈ I ∩ [0, k]`. -/
def missingDigitsSet (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ i < Nat.GAdic.len g n, i ∈ I → Nat.GAdic.digit g n i ∉ U i}

/-- Definitional unfolding of `missingDigitsSet`. -/
theorem missingDigitsSet_def (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) :
    missingDigitsSet g I U =
      {n : ℕ | 0 < n ∧ ∀ i < Nat.GAdic.len g n, i ∈ I → Nat.GAdic.digit g n i ∉ U i} := by
  rfl

/-- Membership characterization for `missingDigitsSet`. -/
@[simp, grind =]
theorem mem_missingDigitsSet_iff {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ missingDigitsSet g I U ↔
      0 < n ∧ ∀ i < Nat.GAdic.len g n, i ∈ I → Nat.GAdic.digit g n i ∉ U i :=
  Iff.rfl

/-- Every element of `missingDigitsSet g I U` is strictly positive. -/
theorem pos_of_mem_missingDigitsSet {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ} {n : ℕ}
    (hn : n ∈ missingDigitsSet g I U) : 0 < n :=
  hn.1

/-- A positive integer belongs to `missingDigitsSet g I U` if and only if it belongs to
`missingDigitsBlock g I U (Nat.GAdic.len g n - 1)`. -/
theorem mem_missingDigitsSet_iff_mem_block_len {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ missingDigitsSet g I U ↔
      0 < n ∧ n ∈ missingDigitsBlock g I U (Nat.GAdic.len g n - 1) := by
  constructor
  · rintro ⟨hn, hdig⟩
    have hlen : 0 < Nat.GAdic.len g n := hg.len_pos_iff.mpr hn
    have hsub : Nat.GAdic.len g n - 1 + 1 = Nat.GAdic.len g n := Nat.sub_add_cancel hlen
    refine ⟨hn, mem_missingDigitsBlock_iff.mpr ⟨?_, ?_⟩⟩
    · rw [hsub]
      exact hg.mem_block_len hn
    · intro i hi hiI
      exact hdig i (by omega) hiI
  · rintro ⟨hn, hblk⟩
    have hlen : 0 < Nat.GAdic.len g n := hg.len_pos_iff.mpr hn
    have hdig := (mem_missingDigitsBlock_iff.mp hblk).2
    refine ⟨hn, fun i hi hiI ↦ hdig i (by omega) hiI⟩

/-- Membership in `missingDigitsSet g I U` is equivalent to membership in some block
`missingDigitsBlock g I U k`. -/
theorem mem_missingDigitsSet_iff_exists_block {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ missingDigitsSet g I U ↔ ∃ k : ℕ, n ∈ missingDigitsBlock g I U k := by
  constructor
  · intro hn
    obtain ⟨hpos, hblk⟩ := (mem_missingDigitsSet_iff_mem_block_len hg).mp hn
    exact ⟨Nat.GAdic.len g n - 1, hblk⟩
  · rintro ⟨k, hk⟩
    have hpos : 0 < n := pos_of_mem_missingDigitsBlock hg hk
    have hmem_blk := missingDigitsBlock_subset_block g I U k hk
    have hlen_eq : Nat.GAdic.len g n = k + 1 := (hg.len_eq_iff hpos).mpr hmem_blk
    refine (mem_missingDigitsSet_iff_mem_block_len hg).mpr ⟨hpos, ?_⟩
    rwa [hlen_eq, Nat.add_sub_cancel]

/-- The blocks `missingDigitsBlock g I U k` are pairwise disjoint across `k : ℕ`. -/
theorem missingDigitsBlock_pairwiseDisjoint {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) :
    Pairwise fun k₁ k₂ ↦ Disjoint (missingDigitsBlock g I U k₁) (missingDigitsBlock g I U k₂) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  have hpos := pos_of_mem_missingDigitsBlock hg hn₁
  have h1 : Nat.GAdic.len g n = k₁ + 1 :=
    (hg.len_eq_iff hpos).mpr (missingDigitsBlock_subset_block g I U k₁ hn₁)
  have h2 : Nat.GAdic.len g n = k₂ + 1 :=
    (hg.len_eq_iff hpos).mpr (missingDigitsBlock_subset_block g I U k₂ hn₂)
  omega

/-- Partition of `missingDigitsSet g I U` as the union of its finite blocks
`missingDigitsBlock g I U k`. -/
theorem missingDigitsSet_eq_iUnion_block {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) :
    missingDigitsSet g I U = ⋃ k : ℕ, (missingDigitsBlock g I U k : Set ℕ) := by
  ext n
  simp [mem_missingDigitsSet_iff_exists_block hg]

/-- Intersecting `missingDigitsSet g I U` with the `(k + 1)`-th $\mathcal{G}$-adic block yields
`missingDigitsBlock g I U k`. -/
theorem missingDigitsSet_inter_block_eq {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    missingDigitsSet g I U ∩ (Nat.GAdic.block g (k + 1) : Set ℕ) =
      (missingDigitsBlock g I U k : Set ℕ) := by
  ext n
  constructor
  · rintro ⟨hnA, hnB⟩
    have hpos : 0 < n := pos_of_mem_missingDigitsSet hnA
    have hlen : Nat.GAdic.len g n = k + 1 :=
      (hg.len_eq_iff hpos).mpr (Finset.mem_coe.mp hnB)
    have hblk := ((mem_missingDigitsSet_iff_mem_block_len hg).mp hnA).2
    rw [hlen, Nat.add_sub_cancel] at hblk
    exact hblk
  · intro hblk
    exact ⟨(mem_missingDigitsSet_iff_exists_block hg).mpr ⟨k, hblk⟩,
      Finset.mem_coe.mpr (missingDigitsBlock_subset_block g I U k hblk)⟩

/-- Base-`g` Kempner set $A_g(c)$: positive integers whose canonical base-`g` representation
contains no digit `c`. -/
def baseMissingDigitSet (g c : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c}

/-- Definitional unfolding of `baseMissingDigitSet`. -/
theorem baseMissingDigitSet_def (g c : ℕ) :
    baseMissingDigitSet g c =
      {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c} := by
  rfl

/-- Membership characterization for `baseMissingDigitSet`. -/
@[simp, grind =]
theorem mem_baseMissingDigitSet_iff {g c n : ℕ} :
    n ∈ baseMissingDigitSet g c ↔
      0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c :=
  Iff.rfl

/-- Equivalence between `n ∈ baseMissingDigitSet g c` and `0 < n ∧ c ∉ Nat.digits g n`. -/
theorem mem_baseMissingDigitSet_iff_notMem_digits {g c n : ℕ} :
    n ∈ baseMissingDigitSet g c ↔ 0 < n ∧ c ∉ Nat.digits g n := by
  rw [mem_baseMissingDigitSet_iff, List.mem_iff_get]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h ⟨⟨i, hi⟩, hci⟩
    have hd : (Nat.digits g n).getD i 0 = c := by
      simpa [List.getD_eq_getElem?_getD, hi] using hci
    exact h i hi hd
  · intro h i hi hget
    apply h
    refine ⟨⟨i, hi⟩, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hi] using hget

/-- Bridge identifying `baseMissingDigitSet g c` with the $\mathcal{G}$-adic missing-digit set
for `Nat.GAdic.powSeq g`, `I = Set.univ`, and `U _ = {c}` whenever `2 ≤ g`. -/
theorem baseMissingDigitSet_eq_missingDigitsSet {g : ℕ} (hg : 2 ≤ g) (c : ℕ) :
    baseMissingDigitSet g c =
      missingDigitsSet (Nat.GAdic.powSeq g) Set.univ (fun _ ↦ {c}) := by
  ext n
  simp only [mem_baseMissingDigitSet_iff, mem_missingDigitsSet_iff,
    Nat.GAdic.len_powSeq_eq_length_digits hg, Set.mem_univ, forall_true_left,
    Finset.mem_singleton]
  refine and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun i _ ↦ by rw [Nat.GAdic.digit_powSeq_eq_digits_getD hg n i]

/-- For `2 ≤ g` and `c < g`, `fun _ ↦ {c}` is a proper digit filter on `Set.univ` for
`Nat.GAdic.powSeq g`. -/
theorem isProperDigitFilter_powSeq_singleton {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) :
    IsProperDigitFilter (Nat.GAdic.powSeq g) Set.univ (fun _ ↦ {c}) := by
  intro i _
  refine ⟨Finset.singleton_nonempty c, ?_⟩
  rw [Nat.GAdic.quotBase_powSeq hg i, Finset.ssubset_iff_of_subset]
  · refine ⟨if c = 0 then 1 else 0, Finset.mem_range.mpr ?_, ?_⟩
    · split_ifs <;> omega
    · simp only [Finset.mem_singleton]
      split_ifs with h <;> omega
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_range.mpr hc

/-- Decimal Kempner set $A_{10}(c)$: positive integers whose decimal representation contains no
digit `c`. -/
abbrev decimalMissingDigitSet (c : ℕ) : Set ℕ :=
  baseMissingDigitSet 10 c

end MissingDigitsDefs

/-! ### Counting functions and asymptotic natural density bridges -/

section CountingAndDensity

/-- The counting function $A(n) = \lvert A \cap \{0, 1, \dots, n\}\rvert$ of a subset
$A \subseteq \mathbb{N}$. -/
noncomputable def countingFn (A : Set ℕ) (n : ℕ) : ℕ :=
  (A ∩ Set.Iic n).ncard

/-- Unfolding formula for `countingFn`. -/
theorem countingFn_def (A : Set ℕ) (n : ℕ) : countingFn A n = (A ∩ Set.Iic n).ncard := by
  rfl

/-- `countingFn ∅ n = 0`. -/
@[simp, grind =]
theorem countingFn_empty (n : ℕ) : countingFn ∅ n = 0 := by
  simp [countingFn]

/-- `countingFn Set.univ n = n + 1`. -/
@[simp, grind =]
theorem countingFn_univ (n : ℕ) : countingFn Set.univ n = n + 1 := by
  rw [countingFn, Set.univ_inter, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]

/-- Monotonicity of `countingFn` in the set `A`. -/
theorem countingFn_mono_set {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    countingFn A n ≤ countingFn B n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Iic n).subset Set.inter_subset_right)

/-- Monotonicity of `countingFn` in the threshold `n`. -/
theorem countingFn_mono (A : Set ℕ) {m n : ℕ} (h : m ≤ n) :
    countingFn A m ≤ countingFn A n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr h))
    ((Set.finite_Iic n).subset Set.inter_subset_right)

/-- `countingFn A n ≤ n + 1` for every `A : Set ℕ` and `n : ℕ`. -/
theorem countingFn_le_succ (A : Set ℕ) (n : ℕ) : countingFn A n ≤ n + 1 :=
  (countingFn_mono_set (Set.subset_univ A) n).trans_eq (countingFn_univ n)

/-- For a set `A : Set ℕ` of positive integers (`∀ a ∈ A, 0 < a`), `countingFn A n` equals
`Dynamics.prefixCardIcc A n` (and `countingFn A n ≤ n`). -/
theorem countingFn_eq_prefixCardIcc {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    countingFn A n = Dynamics.prefixCardIcc A n := by
  have heq : A ∩ Set.Iic n = A ∩ Set.Icc 1 n := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨ha, han⟩ ↦ ⟨ha, hpos a ha, han⟩, fun ⟨ha, _, han⟩ ↦ ⟨ha, han⟩⟩
  rw [countingFn_def, heq, Dynamics.prefixCardIcc_def]

/-- `countingFn A n` equals `((Finset.Icc 0 n).filter (· ∈ A)).card` when membership is
decidable. -/
theorem countingFn_eq_card_filter_Icc (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    countingFn A n = ((Finset.Icc 0 n).filter (· ∈ A)).card := by
  have heq : A ∩ Set.Iic n = (((Finset.Icc 0 n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext k
    simp [and_comm]
  rw [countingFn_def, heq, Set.ncard_coe_finset]

/-- Bridge identifying `Dynamics.upperNaturalDensity A` with
`Filter.limsup (fun n ↦ (countingFn A n : ℝ) / n) Filter.atTop`. -/
theorem upperNaturalDensity_eq_limsup_countingFn_div (A : Set ℕ) :
    Dynamics.upperNaturalDensity A =
      Filter.limsup (fun n : ℕ ↦ (countingFn A n : ℝ) / (n : ℝ)) Filter.atTop := by
  rw [ProbabilityTheory.upperNaturalDensity_eq_limsup_Iic_div A]
  congr 1
  funext n
  rw [countingFn_def, Set.inter_comm]

/-- Bridge identifying `ProbabilityTheory.HasAsymptoticDensity A d` with
`Filter.Tendsto (fun n ↦ (countingFn A n : ℝ) / n) Filter.atTop (𝓝 d)`. -/
theorem hasAsymptoticDensity_iff_tendsto_countingFn_div {A : Set ℕ} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity A d ↔
      Filter.Tendsto (fun n : ℕ ↦ (countingFn A n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 d) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
  simp only [countingFn_def, Set.inter_comm]

/-- A set `A : Set ℕ` has asymptotic density zero if and only if its upper natural density is
zero. -/
theorem hasAsymptoticDensity_zero_iff_upperNaturalDensity_eq_zero (A : Set ℕ) :
    ProbabilityTheory.HasAsymptoticDensity A 0 ↔ Dynamics.upperNaturalDensity A = 0 :=
  ProbabilityTheory.hasAsymptoticDensity_zero_iff_upper_eq_zero A

end CountingAndDensity

end Papers.arxiv_2006_13345
