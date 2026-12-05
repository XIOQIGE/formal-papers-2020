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

public import Papers.arxiv_2006_13345.Defs

/-!
# Active Index Ranges and Block Cardinality Bounds for Missing-Digit Sets

This module formalizes active/inactive digit-index finsets (`activeRange`, `inactiveRange`), the
block emptiness and two-sided cardinality bounds of Lemma 1 (Eqs. (4)–(5)), and the normalized
quotient product identity from Section 2 of Melvyn B. Nathanson, *"Curious convergent series of
integers with missing digits"* (`arXiv:2006.13345v5`, `main.tex`).

## Main declarations

- `Papers.arxiv_2006_13345.activeRange`, `Papers.arxiv_2006_13345.inactiveRange`,
  `Papers.arxiv_2006_13345.card_activeRange_eq_countingFn`
- `Papers.arxiv_2006_13345.two_mul_sub_one_ge`
- `Papers.arxiv_2006_13345.missingDigitsBlock_eq_empty_iff`
- `Papers.arxiv_2006_13345.card_missingDigitsBlock_eq_of_mem_of_zero_mem`,
  `Papers.arxiv_2006_13345.card_missingDigitsBlock_eq_of_mem_of_zero_notMem`,
  `Papers.arxiv_2006_13345.card_missingDigitsBlock_eq_of_notMem`
- `Papers.arxiv_2006_13345.card_missingDigitsBlock_le`,
  `Papers.arxiv_2006_13345.card_missingDigitsBlock_le_and_le_two_mul`,
  `Papers.arxiv_2006_13345.prod_one_sub_card_div_quotBase`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 2, Lemma 1 (`lines 182–251`, Eqs. (4)–(5)):
    `two_mul_sub_one_ge`, `missingDigitsBlock_eq_empty_iff`, `card_missingDigitsBlock_le`,
    `card_missingDigitsBlock_le_and_le_two_mul`, `prod_one_sub_card_div_quotBase`.
-/

public section

open PaperLib

namespace Papers.arxiv_2006_13345

/-! ### Active index subsets and block cardinality bounds -/

section BlockCounting

/-- Decidability-free active index finset `{i ∈ [0, m) | i ∈ I}`. -/
noncomputable def activeRange (I : Set ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (· ∈ I)

/-- Definitional unfolding of `activeRange`. -/
theorem activeRange_def (I : Set ℕ) (m : ℕ) :
    activeRange I m = by
      classical
      exact (Finset.range m).filter (· ∈ I) := by
  rfl

/-- Membership characterization for `activeRange`. -/
@[simp, grind =]
theorem mem_activeRange_iff {I : Set ℕ} {m i : ℕ} :
    i ∈ activeRange I m ↔ i < m ∧ i ∈ I := by
  classical
  rw [activeRange_def, Finset.mem_filter, Finset.mem_range]

/-- Decidability-free inactive index finset `{i ∈ [0, m) | i ∉ I}`. -/
noncomputable def inactiveRange (I : Set ℕ) (m : ℕ) : Finset ℕ :=
  Finset.range m \ activeRange I m

/-- Definitional unfolding of `inactiveRange`. -/
theorem inactiveRange_def (I : Set ℕ) (m : ℕ) :
    inactiveRange I m = Finset.range m \ activeRange I m := by
  rfl

/-- Membership characterization for `inactiveRange`. -/
@[simp, grind =]
theorem mem_inactiveRange_iff {I : Set ℕ} {m i : ℕ} :
    i ∈ inactiveRange I m ↔ i < m ∧ i ∉ I := by
  rw [inactiveRange_def, Finset.mem_sdiff, Finset.mem_range, mem_activeRange_iff]
  tauto

/-- Partition of `Finset.range m` into `activeRange I m` and `inactiveRange I m`. -/
theorem activeRange_disjoint_inactiveRange (I : Set ℕ) (m : ℕ) :
    Disjoint (activeRange I m) (inactiveRange I m) :=
  disjoint_sdiff_self_right

/-- Union of `activeRange I m` and `inactiveRange I m` recovers `Finset.range m`. -/
theorem activeRange_union_inactiveRange (I : Set ℕ) (m : ℕ) :
    activeRange I m ∪ inactiveRange I m = Finset.range m := by
  ext i
  simp only [Finset.mem_union, mem_activeRange_iff, mem_inactiveRange_iff, Finset.mem_range]
  tauto

/-- Exact identification `(activeRange I (k + 1)).card = countingFn I k`. -/
theorem card_activeRange_eq_countingFn (I : Set ℕ) (k : ℕ) :
    (activeRange I (k + 1)).card = countingFn I k := by
  classical
  have heq : I ∩ Set.Iic k = ((activeRange I (k + 1) : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, mem_activeRange_iff,
      Nat.lt_succ_iff, and_comm]
  rw [countingFn_def, heq, Set.ncard_coe_finset]

/-- Inductive step for `activeRange I (k + 1)` when `k ∈ I`. -/
theorem activeRange_succ_of_mem {I : Set ℕ} {k : ℕ} (hk : k ∈ I) :
    activeRange I (k + 1) = insert k (activeRange I k) := by
  ext i
  simp only [mem_activeRange_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hi, hiI⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact Or.inr ⟨hik, hiI⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hik, hiI⟩)
    · exact ⟨Nat.lt_succ_self _, hk⟩
    · exact ⟨Nat.lt_succ_of_lt hik, hiI⟩

/-- Inductive step for `activeRange I (k + 1)` when `k ∉ I`. -/
theorem activeRange_succ_of_notMem {I : Set ℕ} {k : ℕ} (hk : k ∉ I) :
    activeRange I (k + 1) = activeRange I k := by
  ext i
  simp only [mem_activeRange_iff]
  constructor
  · rintro ⟨hi, hiI⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact ⟨hik, hiI⟩
    · exact False.elim (hk hiI)
  · rintro ⟨hik, hiI⟩
    exact ⟨Nat.lt_succ_of_lt hik, hiI⟩

/-- Inductive step for `inactiveRange I (k + 1)` when `k ∈ I`. -/
theorem inactiveRange_succ_of_mem {I : Set ℕ} {k : ℕ} (hk : k ∈ I) :
    inactiveRange I (k + 1) = inactiveRange I k := by
  ext i
  simp only [mem_inactiveRange_iff]
  constructor
  · rintro ⟨hi, hiI⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact ⟨hik, hiI⟩
    · exact False.elim (hiI hk)
  · rintro ⟨hik, hiI⟩
    exact ⟨Nat.lt_succ_of_lt hik, hiI⟩

/-- Inductive step for `inactiveRange I (k + 1)` when `k ∉ I`. -/
theorem inactiveRange_succ_of_notMem {I : Set ℕ} {k : ℕ} (hk : k ∉ I) :
    inactiveRange I (k + 1) = insert k (inactiveRange I k) := by
  ext i
  simp only [mem_inactiveRange_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hi, hiI⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · exact Or.inr ⟨hik, hiI⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hik, hiI⟩)
    · exact ⟨Nat.lt_succ_self _, hk⟩
    · exact ⟨Nat.lt_succ_of_lt hik, hiI⟩

/-- Elementary inequality `x ≤ 2 * (x - 1)` for `x ≥ 2`. -/
theorem two_mul_sub_one_ge {x : ℕ} (hx : 2 ≤ x) : x ≤ 2 * (x - 1) := by
  omega

private noncomputable def allowedDigits (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) (k i : ℕ) :
    Finset ℕ := by
  classical
  exact if i < k then
    if i ∈ I then Finset.range (Nat.GAdic.quotBase g i) \ U i
    else Finset.range (Nat.GAdic.quotBase g i)
  else
    if k ∈ I then Finset.Ico 1 (Nat.GAdic.quotBase g k) \ U k
    else Finset.Ico 1 (Nat.GAdic.quotBase g k)

private theorem missingDigitsBlock_eq_filter_prefixFinset {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    missingDigitsBlock g I U k = by
      classical
      exact (Nat.GAdic.prefixFinset g (k + 1)).filter fun n ↦
        ∀ i < k + 1, Nat.GAdic.digit g n i ∈ allowedDigits g I U k i := by
  classical
  ext n
  rw [mem_missingDigitsBlock_iff, Finset.mem_filter, Nat.GAdic.mem_prefixFinset_iff,
    Nat.GAdic.mem_block_iff]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hdig⟩
    have hmem_blk : n ∈ Nat.GAdic.block g (k + 1) := Nat.GAdic.mem_block_iff.mpr ⟨hlo, hhi⟩
    have htop_ne : Nat.GAdic.digit g n k ≠ 0 := (hg.mem_block_succ_iff k n).mp hmem_blk |>.2
    refine ⟨hhi, fun i hi ↦ ?_⟩
    have hlt_q : Nat.GAdic.digit g n i < Nat.GAdic.quotBase g i := hg.digit_lt n i
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
    · simp only [allowedDigits, hik, ↓reduceIte]
      split_ifs with hiI
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt_q, hdig i hik.le hiI⟩
      · exact Finset.mem_range.mpr hlt_q
    · simp only [allowedDigits, lt_irrefl, ↓reduceIte]
      have hico : Nat.GAdic.digit g n i ∈ Finset.Ico 1 (Nat.GAdic.quotBase g i) :=
        Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero htop_ne, hlt_q⟩
      split_ifs with hiI
      · exact Finset.mem_sdiff.mpr ⟨hico, hdig i le_rfl hiI⟩
      · exact hico
  · rintro ⟨hhi, hallow⟩
    have hk_allow := hallow k (Nat.lt_succ_self k)
    simp only [allowedDigits, lt_irrefl, ↓reduceIte] at hk_allow
    have hk_ico : Nat.GAdic.digit g n k ∈ Finset.Ico 1 (Nat.GAdic.quotBase g k) := by
      split_ifs at hk_allow
      · exact (Finset.mem_sdiff.mp hk_allow).1
      · exact hk_allow
    have htop_ne : Nat.GAdic.digit g n k ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hk_ico).1
    have hmem_blk := (hg.mem_block_succ_iff k n).mpr ⟨hhi, htop_ne⟩
    refine ⟨Nat.GAdic.mem_block_iff.mp hmem_blk, fun i hik hiI ↦ ?_⟩
    have hi_allow := hallow i (Nat.lt_succ_of_le hik)
    rcases Nat.lt_or_eq_of_le hik with hil | rfl
    · simp only [allowedDigits, hil, ↓reduceIte, hiI] at hi_allow
      exact (Finset.mem_sdiff.mp hi_allow).2
    · simp only [allowedDigits, lt_irrefl, ↓reduceIte, hiI] at hi_allow
      exact (Finset.mem_sdiff.mp hi_allow).2

private theorem card_missingDigitsBlock_eq_prod_allowed {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    (I : Set ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    (missingDigitsBlock g I U k).card =
      ∏ i ∈ Finset.range (k + 1),
        (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U k i).card := by
  rw [missingDigitsBlock_eq_filter_prefixFinset hg I U k]
  exact hg.card_filter_prefixFinset_nat_eq (k + 1) (allowedDigits g I U k)

private theorem card_inter_allowedDigits_lt {g : ℕ → ℕ} {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {k i : ℕ} (hi : i < k) :
    (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U k i).card =
      by
        classical
        exact if i ∈ I then Nat.GAdic.quotBase g i - (U i).card else Nat.GAdic.quotBase g i := by
  classical
  simp only [allowedDigits, hi, ↓reduceIte]
  split_ifs with hiI
  · have hsub : U i ⊆ Finset.range (Nat.GAdic.quotBase g i) := hU.subset hiI
    have hinter : Finset.range (Nat.GAdic.quotBase g i) ∩
        (Finset.range (Nat.GAdic.quotBase g i) \ U i) =
        Finset.range (Nat.GAdic.quotBase g i) \ U i :=
      Finset.inter_eq_right.mpr Finset.sdiff_subset
    rw [hinter, Finset.card_sdiff_of_subset hsub, Finset.card_range]
  · rw [Finset.inter_self, Finset.card_range]

private theorem card_inter_allowedDigits_top {g : ℕ → ℕ}
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) (k : ℕ) :
    (Finset.range (Nat.GAdic.quotBase g k) ∩ allowedDigits g I U k k).card =
      by
        classical
        exact if k ∈ I then
          if 0 ∈ U k then Nat.GAdic.quotBase g k - (U k).card
          else Nat.GAdic.quotBase g k - (U k).card - 1
        else Nat.GAdic.quotBase g k - 1 := by
  classical
  have hIco_sub : Finset.Ico 1 (Nat.GAdic.quotBase g k) ⊆ Finset.range (Nat.GAdic.quotBase g k) :=
    fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have hIco_card : (Finset.Ico 1 (Nat.GAdic.quotBase g k)).card = Nat.GAdic.quotBase g k - 1 := by
    rw [Nat.card_Ico]
  simp only [allowedDigits, lt_irrefl, ↓reduceIte]
  split_ifs with hkI hzero
  · have hsubU : U k ⊆ Finset.range (Nat.GAdic.quotBase g k) := hU.subset hkI
    have heq : Finset.range (Nat.GAdic.quotBase g k) ∩
        (Finset.Ico 1 (Nat.GAdic.quotBase g k) \ U k) =
        Finset.range (Nat.GAdic.quotBase g k) \ U k := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Ico]
      constructor
      · rintro ⟨hx, ⟨_, _⟩, hxU⟩
        exact ⟨hx, hxU⟩
      · rintro ⟨hx, hxU⟩
        have hx0 : x ≠ 0 := fun h ↦ hxU (h ▸ hzero)
        exact ⟨hx, ⟨Nat.pos_of_ne_zero hx0, hx⟩, hxU⟩
    rw [heq, Finset.card_sdiff_of_subset hsubU, Finset.card_range]
  · have hsubU : U k ⊆ Finset.Ico 1 (Nat.GAdic.quotBase g k) := by
      intro x hx
      have hxr := Finset.mem_range.mp (hU.subset hkI hx)
      have hx0 : x ≠ 0 := fun h ↦ hzero (h ▸ hx)
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hx0, hxr⟩
    have hinter : Finset.range (Nat.GAdic.quotBase g k) ∩
        (Finset.Ico 1 (Nat.GAdic.quotBase g k) \ U k) =
        Finset.Ico 1 (Nat.GAdic.quotBase g k) \ U k :=
      Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hIco_sub)
    rw [hinter, Finset.card_sdiff_of_subset hsubU, hIco_card, Nat.sub_right_comm]
  · rw [Finset.inter_eq_right.mpr hIco_sub, hIco_card]

private theorem prod_range_eq_prod_active_mul_inactive (g : ℕ → ℕ) (I : Set ℕ)
    (U : ℕ → Finset ℕ) (m : ℕ) :
    (by classical exact ∏ i ∈ Finset.range m,
        if i ∈ I then Nat.GAdic.quotBase g i - (U i).card else Nat.GAdic.quotBase g i) =
      (∏ i ∈ activeRange I m, (Nat.GAdic.quotBase g i - (U i).card)) *
        ∏ i ∈ inactiveRange I m, Nat.GAdic.quotBase g i := by
  classical
  have h1 :
      ∏ i ∈ activeRange I m,
        (if i ∈ I then Nat.GAdic.quotBase g i - (U i).card else Nat.GAdic.quotBase g i) =
      ∏ i ∈ activeRange I m, (Nat.GAdic.quotBase g i - (U i).card) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
    simp only [hiI, ↓reduceIte]
  have h2 :
      ∏ i ∈ inactiveRange I m,
        (if i ∈ I then Nat.GAdic.quotBase g i - (U i).card else Nat.GAdic.quotBase g i) =
      ∏ i ∈ inactiveRange I m, Nat.GAdic.quotBase g i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiI : i ∉ I := (mem_inactiveRange_iff.mp hi).2
    simp only [hiI, ↓reduceIte]
  have hpart' :=
    Finset.prod_union (activeRange_disjoint_inactiveRange I m) (f := fun i ↦
      if i ∈ I then Nat.GAdic.quotBase g i - (U i).card else Nat.GAdic.quotBase g i)
  rw [activeRange_union_inactiveRange] at hpart'
  rw [hpart', h1, h2]

/-- Characterization of emptiness for `missingDigitsBlock g I U k`: `A_k = ∅` if and only if
`k ∈ I` and `U k = [1, d_k - 1]`. -/
theorem missingDigitsBlock_eq_empty_iff {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) (k : ℕ) :
    missingDigitsBlock g I U k = ∅ ↔ k ∈ I ∧ U k = Finset.Icc 1 (Nat.GAdic.quotBase g k - 1) := by
  classical
  rw [← Finset.card_eq_zero, card_missingDigitsBlock_eq_prod_allowed hg I U k,
    Finset.prod_range_succ, Nat.mul_eq_zero]
  have hpref_pos :
      0 < ∏ i ∈ Finset.range k,
        (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U k i).card := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [card_inter_allowedDigits_lt hU (Finset.mem_range.mp hi)]
    split_ifs with hiI
    · exact hU.one_le_quotBase_sub_card hiI
    · exact hg.quotBase_pos i
  rw [or_iff_right hpref_pos.ne', card_inter_allowedDigits_top hU k]
  have hIcc_eq_Ico :
      Finset.Icc 1 (Nat.GAdic.quotBase g k - 1) = Finset.Ico 1 (Nat.GAdic.quotBase g k) := by
    ext x
    have hq := hg.quotBase_pos k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc_eq_Ico]
  by_cases hkI : k ∈ I
  · simp only [hkI, ↓reduceIte, true_and]
    by_cases h0 : 0 ∈ U k
    · have hpos := hU.one_le_quotBase_sub_card hkI
      have hne : U k ≠ Finset.Ico 1 (Nat.GAdic.quotBase g k) := by
        intro heq
        have hmem : 0 ∈ Finset.Ico 1 (Nat.GAdic.quotBase g k) := heq ▸ h0
        simp at hmem
      simp only [h0, ↓reduceIte, hne, iff_false]
      omega
    · have hsub : U k ⊆ Finset.Ico 1 (Nat.GAdic.quotBase g k) := by
        intro x hx
        have hxr := Finset.mem_range.mp (hU.subset hkI hx)
        have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hx0, hxr⟩
      have hcard_Ico :
          (Finset.Ico 1 (Nat.GAdic.quotBase g k)).card = Nat.GAdic.quotBase g k - 1 := by
        rw [Nat.card_Ico]
      simp only [h0, ↓reduceIte]
      constructor
      · intro hzero
        have hle : Nat.GAdic.quotBase g k - 1 ≤ (U k).card := by omega
        exact Finset.eq_of_subset_of_card_le hsub (hcard_Ico ▸ hle)
      · intro heq
        rw [heq, hcard_Ico]
        omega
  · simp only [hkI, ↓reduceIte, false_and, iff_false]
    have h2 := hg.two_le_quotBase k
    omega

/-- Exact cardinality of `missingDigitsBlock g I U k` when `k ∈ I` and `0 ∈ U k`. -/
theorem card_missingDigitsBlock_eq_of_mem_of_zero_mem {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) {k : ℕ}
    (hk : k ∈ I) (h0 : 0 ∈ U k) :
    (missingDigitsBlock g I U k).card =
      (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
        ∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i := by
  classical
  rw [card_missingDigitsBlock_eq_prod_allowed hg I U k,
    ← prod_range_eq_prod_active_mul_inactive g I U (k + 1),
    Finset.prod_range_succ, Finset.prod_range_succ,
    card_inter_allowedDigits_top hU k]
  simp only [hk, h0, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact card_inter_allowedDigits_lt hU (Finset.mem_range.mp hi)

/-- Exact cardinality of `missingDigitsBlock g I U k` when `k ∈ I` and `0 ∉ U k`. -/
theorem card_missingDigitsBlock_eq_of_mem_of_zero_notMem {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) {k : ℕ}
    (hk : k ∈ I) (h0 : 0 ∉ U k) :
    (missingDigitsBlock g I U k).card =
      (Nat.GAdic.quotBase g k - (U k).card - 1) *
        ((∏ i ∈ activeRange I k, (Nat.GAdic.quotBase g i - (U i).card)) *
          ∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) := by
  classical
  rw [card_missingDigitsBlock_eq_prod_allowed hg I U k, Finset.prod_range_succ,
    card_inter_allowedDigits_top hU k]
  simp only [hk, h0, ↓reduceIte]
  have hpref :
      (∏ i ∈ Finset.range k,
        (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U k i).card) =
      (∏ i ∈ activeRange I k, (Nat.GAdic.quotBase g i - (U i).card)) *
        ∏ i ∈ inactiveRange I k, Nat.GAdic.quotBase g i := by
    rw [← prod_range_eq_prod_active_mul_inactive g I U k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact card_inter_allowedDigits_lt hU (Finset.mem_range.mp hi)
  rw [hpref, inactiveRange_succ_of_mem hk, mul_comm]

/-- Exact cardinality of `missingDigitsBlock g I U k` when `k ∉ I`. -/
theorem card_missingDigitsBlock_eq_of_notMem {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) {k : ℕ}
    (hk : k ∉ I) :
    (missingDigitsBlock g I U k).card =
      (Nat.GAdic.quotBase g k - 1) *
        ((∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
          ∏ i ∈ inactiveRange I k, Nat.GAdic.quotBase g i) := by
  classical
  rw [card_missingDigitsBlock_eq_prod_allowed hg I U k, Finset.prod_range_succ,
    card_inter_allowedDigits_top hU k]
  simp only [hk, ↓reduceIte]
  have hpref :
      (∏ i ∈ Finset.range k,
        (Finset.range (Nat.GAdic.quotBase g i) ∩ allowedDigits g I U k i).card) =
      (∏ i ∈ activeRange I k, (Nat.GAdic.quotBase g i - (U i).card)) *
        ∏ i ∈ inactiveRange I k, Nat.GAdic.quotBase g i := by
    rw [← prod_range_eq_prod_active_mul_inactive g I U k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact card_inter_allowedDigits_lt hU (Finset.mem_range.mp hi)
  rw [hpref, activeRange_succ_of_notMem hk, mul_comm]

private theorem prod_range_succ_split_mem (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) {k : ℕ}
    (hk : k ∈ I) :
    (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
        (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) =
      (Nat.GAdic.quotBase g k - (U k).card) *
        ((∏ i ∈ activeRange I k, (Nat.GAdic.quotBase g i - (U i).card)) *
          ∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) := by
  rw [activeRange_succ_of_mem hk,
    Finset.prod_insert (fun h ↦ (Nat.lt_irrefl k (mem_activeRange_iff.mp h).1)), mul_assoc]

private theorem prod_range_succ_split_notMem (g : ℕ → ℕ) (I : Set ℕ) (U : ℕ → Finset ℕ) {k : ℕ}
    (hk : k ∉ I) :
    (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
        (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) =
      Nat.GAdic.quotBase g k *
        ((∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
          ∏ i ∈ inactiveRange I k, Nat.GAdic.quotBase g i) := by
  rw [inactiveRange_succ_of_notMem hk,
    Finset.prod_insert (fun h ↦ (Nat.lt_irrefl k (mem_inactiveRange_iff.mp h).1)),
    mul_left_comm]

/-- Unconditional upper bound for `|A_k|` in terms of the allowed-digit product over
`i ∈ {0, ..., k}` (valid whether or not `A_k` is empty). -/
theorem card_missingDigitsBlock_le {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) (k : ℕ) :
    (missingDigitsBlock g I U k).card ≤
      (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
        ∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i := by
  classical
  by_cases hk : k ∈ I
  · by_cases h0 : 0 ∈ U k
    · rw [card_missingDigitsBlock_eq_of_mem_of_zero_mem hg hU hk h0]
    · rw [card_missingDigitsBlock_eq_of_mem_of_zero_notMem hg hU hk h0,
        prod_range_succ_split_mem g I U hk]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
  · rw [card_missingDigitsBlock_eq_of_notMem hg hU hk, prod_range_succ_split_notMem g I U hk]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ 1)

/-- Two-sided cardinality estimate for nonempty missing-digit blocks `A_k ≠ ∅`:
`|A_k| ≤ ∏_{i ∈ I ∩ [0,k]} (d_i - |U_i|) ∏_{i ∉ I, i ≤ k} d_i ≤ 2 |A_k|`. -/
theorem card_missingDigitsBlock_le_and_le_two_mul {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) {k : ℕ}
    (hne : (missingDigitsBlock g I U k).Nonempty) :
    (missingDigitsBlock g I U k).card ≤
        (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
          (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) ∧
      (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
          (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) ≤
        2 * (missingDigitsBlock g I U k).card := by
  classical
  refine ⟨card_missingDigitsBlock_le hg hU k, ?_⟩
  by_cases hk : k ∈ I
  · by_cases h0 : 0 ∈ U k
    · rw [card_missingDigitsBlock_eq_of_mem_of_zero_mem hg hU hk h0]
      omega
    · have hcard_pos : 0 < (missingDigitsBlock g I U k).card := Finset.Nonempty.card_pos hne
      rw [card_missingDigitsBlock_eq_of_mem_of_zero_notMem hg hU hk h0] at hcard_pos ⊢
      have hfactor_pos : 0 < Nat.GAdic.quotBase g k - (U k).card - 1 :=
        Nat.pos_of_ne_zero fun hzero ↦ by simp [hzero] at hcard_pos
      have htwo : 2 ≤ Nat.GAdic.quotBase g k - (U k).card := by omega
      rw [prod_range_succ_split_mem g I U hk]
      exact (Nat.mul_le_mul_right _ (two_mul_sub_one_ge htwo)).trans_eq (by ring)
  · rw [card_missingDigitsBlock_eq_of_notMem hg hU hk, prod_range_succ_split_notMem g I U hk]
    exact (Nat.mul_le_mul_right _ (two_mul_sub_one_ge (hg.two_le_quotBase k))).trans_eq (by ring)

/-- Normalized product identity: dividing the allowed-digit product over `{0, ..., k}` by
`g (k + 1)` leaves `∏_{i ∈ I ∩ [0, k]} (1 - |U_i| / d_i)`. -/
theorem prod_one_sub_card_div_quotBase {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) (k : ℕ) :
    (((∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
        (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) : ℕ) : ℝ) /
        (g (k + 1) : ℝ) =
      ∏ i ∈ activeRange I (k + 1),
        (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := by
  rw [hg.eq_prod_quotBase (k + 1)]
  have hden_split :
      (∏ i ∈ Finset.range (k + 1), (Nat.GAdic.quotBase g i : ℝ)) =
        (∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i : ℝ)) *
          ∏ i ∈ inactiveRange I (k + 1), (Nat.GAdic.quotBase g i : ℝ) := by
    rw [← Finset.prod_union (activeRange_disjoint_inactiveRange I (k + 1)),
      activeRange_union_inactiveRange]
  have hnotI_ne :
      (∏ i ∈ inactiveRange I (k + 1), (Nat.GAdic.quotBase g i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hg.quotBase_pos i).ne'
  push_cast
  rw [hden_split, mul_div_mul_right _ _ hnotI_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
  have hle : (U i).card ≤ Nat.GAdic.quotBase g i := (hU.card_lt hiI).le
  have hq_ne : (Nat.GAdic.quotBase g i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hg.quotBase_pos i).ne'
  rw [Nat.cast_sub hle, sub_div, div_self hq_ne]

end BlockCounting

end Papers.arxiv_2006_13345
