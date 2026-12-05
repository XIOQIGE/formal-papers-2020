module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Alba and Nathan Hill (listed as Nathan Roy in arXiv metadata), "The Farey Sequence,
Stern-Brocot Tree and Euclid's Theorem", arXiv:2011.06318v1 (2020-11-12),
https://arxiv.org/abs/2011.06318. Original paper copyright (c) 2020 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or licensor is implied. See README.md. -/

public import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.MediantInsert

/-!
# The Farey Sequence, Mediants, and the Euclidean Algorithm

This module formalizes Sections 1 and 2 (`lines 50–144`) of Charles Alba and Nathan Hill
(listed as Nathan Roy in arXiv metadata), *The Farey Sequence, Stern-Brocot Tree and Euclid's
Theorem* (`arXiv:2011.06318v1`, `paper_template.tex`), under standard Lean axioms:

- **Unreduced Farey subsets and canonical bridge**: `Papers.arxiv_2011_06318.fareySubset`
  formalizes
  $F_n = \{a / b \in \mathbb{Q} : 0 \le a \le b \le n,\, b > 0\}$ directly from integer pairs
  and proves exact set equality with `Rat.fareyFinset n`
  (`Papers.arxiv_2011_06318.fareySubset_eq_coe_fareyFinset`), together with boundary and
  small-order evaluations;
- **Order of a Farey series and subscript-shift witnesses**:
  `Papers.arxiv_2011_06318.fareySeriesOrder` defines the maximum reduced denominator of a finite
  set of rationals, proves `fareySeriesOrder (Rat.fareyFinset n) = n` for all $n \ge 1$, evaluates
  the concrete sets and orders at $n = 2, 3, 4$, and records compiling witnesses for the subscript
  shift in the introductory examples;
- **Integer-pair and rational mediants and the Mediant Property**:
  `Papers.arxiv_2011_06318.pairMediant` models $(a, b) \oplus (c, d) = (a + c) / (b + d) \in
  \mathbb{Q}$, establishes the exact Section 2 difference identities
  `Papers.arxiv_2011_06318.pairMediant_sub_left` and
  `Papers.arxiv_2011_06318.right_sub_pairMediant`, proves strict mediant interleaving both for
  positive-denominator integer pairs (`Papers.arxiv_2011_06318.mediant_property_pairs`,
  `Papers.arxiv_2011_06318.pairMediant_between`) and on reduced rationals
  (`Papers.arxiv_2011_06318.mediant_property_rat`), and gives a negative-denominator sharpness
  counterexample (`Papers.arxiv_2011_06318.not_mediant_property_of_neg_den`);
- **Constructive Euclidean division trace, recursive GCD, and Bézout statement**:
  `Papers.arxiv_2011_06318.euclidTrace` and `Papers.arxiv_2011_06318.euclidGcd` implement the
  division-chain trace and Euclidean greatest common divisor directly via Euclidean division and
  remainder on $\mathbb{Z}$, proving division-step invariants
  (`Papers.arxiv_2011_06318.mem_euclidTrace_eq`), agreement with `Int.gcd`
  (`Papers.arxiv_2011_06318.euclidGcd_eq_gcd`), terminal zero-remainder step recovery
  (`Papers.arxiv_2011_06318.euclidTrace_last_eq_zero`), and the coprime Bézout theorem
  (`Papers.arxiv_2011_06318.gcdTheorem_of_euclidGcd`);
- **Iterative mediant construction up to $F_6$**: connects `Rat.fareyRecList` (via
  `Rat.fareyRecList_eq_fareyList`) to `Papers.arxiv_2011_06318.fareySubset` and `Rat.fareyFinset`,
  and evaluates the iterative mediant table through $F_5$ and $F_6$ (`13` fractions of order `6`).

## Main declarations

- `Papers.arxiv_2011_06318.fareySubset`, `Papers.arxiv_2011_06318.fareySubset_def`,
  `Papers.arxiv_2011_06318.mem_fareySubset_iff`,
  `Papers.arxiv_2011_06318.fareySubset_eq_coe_fareyFinset`,
  `Papers.arxiv_2011_06318.fareySubset_zero`, `Papers.arxiv_2011_06318.fareySubset_mono`
- `Papers.arxiv_2011_06318.fareySeriesOrder`, `Papers.arxiv_2011_06318.fareySeriesOrder_def`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_empty`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset`,
  `Papers.arxiv_2011_06318.fareyFinset_four`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_two`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_three`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_four`
- `Papers.arxiv_2011_06318.errata_one_half_notMem_fareyFinset_one`,
  `Papers.arxiv_2011_06318.errata_one_half_notMem_fareySubset_one`,
  `Papers.arxiv_2011_06318.errata_one_third_notMem_fareyFinset_two`,
  `Papers.arxiv_2011_06318.errata_one_fourth_notMem_fareyFinset_three`,
  `Papers.arxiv_2011_06318.errata_fareySeriesOrder_fareyFinset_one`
- `Papers.arxiv_2011_06318.pairMediant`, `Papers.arxiv_2011_06318.pairMediant_def`,
  `Papers.arxiv_2011_06318.pairMediant_mk`, `Papers.arxiv_2011_06318.pairMediant_reducedPair`,
  `Papers.arxiv_2011_06318.pairMediant_sub_left`,
  `Papers.arxiv_2011_06318.right_sub_pairMediant`,
  `Papers.arxiv_2011_06318.mediant_property_pairs`,
  `Papers.arxiv_2011_06318.pairMediant_between`,
  `Papers.arxiv_2011_06318.mediant_property_rat`,
  `Papers.arxiv_2011_06318.not_mediant_property_of_neg_den`
- `Papers.arxiv_2011_06318.euclidTrace`, `Papers.arxiv_2011_06318.euclidTrace_def`,
  `Papers.arxiv_2011_06318.euclidTrace_zero_right`,
  `Papers.arxiv_2011_06318.euclidTrace_ne_zero`,
  `Papers.arxiv_2011_06318.euclidGcd`, `Papers.arxiv_2011_06318.euclidGcd_def`,
  `Papers.arxiv_2011_06318.euclidGcd_zero_right`, `Papers.arxiv_2011_06318.euclidGcd_ne_zero`,
  `Papers.arxiv_2011_06318.mem_euclidTrace_eq`, `Papers.arxiv_2011_06318.euclidGcd_eq_gcd`,
  `Papers.arxiv_2011_06318.exists_getLast?_euclidTrace`,
  `Papers.arxiv_2011_06318.euclidTrace_last_eq_zero`,
  `Papers.arxiv_2011_06318.exists_linear_comb_euclidGcd`,
  `Papers.arxiv_2011_06318.gcdTheorem_of_euclidGcd`
- `Papers.arxiv_2011_06318.toFinset_fareyRecList_eq_fareyFinset`,
  `Papers.arxiv_2011_06318.setOf_mem_fareyRecList_eq_fareySubset`,
  `Papers.arxiv_2011_06318.fareyRecList_five`, `Papers.arxiv_2011_06318.fareyRecList_six`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_five`,
  `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_six`,
  `Papers.arxiv_2011_06318.card_fareyFinset_six`

## Source correspondence

Coverage of Sections 1 and 2 (`lines 50–144`) of `paper_template.tex` (`arXiv:2011.06318v1`):

- Section 1 (`lines 50–115`):
  - Definition 1.1 (Farey Sequence, `lines 54–58`):
    `Papers.arxiv_2011_06318.fareySubset`, `Papers.arxiv_2011_06318.fareySubset_def`,
    `Papers.arxiv_2011_06318.mem_fareySubset_iff`,
    `Papers.arxiv_2011_06318.fareySubset_eq_coe_fareyFinset`,
    `Papers.arxiv_2011_06318.fareySubset_zero`, `Papers.arxiv_2011_06318.fareySubset_mono`.
  - Example 1.1 (`lines 60–65`):
    `Rat.fareyFinset_one`, `Rat.fareyFinset_two`, `Rat.fareyFinset_three`,
    `Papers.arxiv_2011_06318.fareyFinset_four`, together with subscript-shift witnesses
    `Papers.arxiv_2011_06318.errata_one_half_notMem_fareyFinset_one`,
    `Papers.arxiv_2011_06318.errata_one_half_notMem_fareySubset_one`,
    `Papers.arxiv_2011_06318.errata_one_third_notMem_fareyFinset_two`,
    `Papers.arxiv_2011_06318.errata_one_fourth_notMem_fareyFinset_three`.
  - Definition 1.2 (Order, `lines 67–70`) and Example 1.2 (`lines 72–75`):
    `Papers.arxiv_2011_06318.fareySeriesOrder`, `Papers.arxiv_2011_06318.fareySeriesOrder_def`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_empty`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_two`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_three`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_four`, and
    `Papers.arxiv_2011_06318.errata_fareySeriesOrder_fareyFinset_one`.
  - Definition 1.3 (Mediant, `lines 79–83`):
    `Papers.arxiv_2011_06318.pairMediant`, `Papers.arxiv_2011_06318.pairMediant_def`,
    `Papers.arxiv_2011_06318.pairMediant_mk`, `Papers.arxiv_2011_06318.pairMediant_reducedPair`,
    and `Rat.mediant`.
  - Theorem 1.4 (Mediant Property, `lines 87–90`):
    `Papers.arxiv_2011_06318.mediant_property_pairs`,
    `Papers.arxiv_2011_06318.pairMediant_between`,
    `Papers.arxiv_2011_06318.mediant_property_rat`, and sharpness witness
    `Papers.arxiv_2011_06318.not_mediant_property_of_neg_den`.
  - Definition 1.5 (Euclidean Algorithm, `lines 95–104`):
    `Papers.arxiv_2011_06318.euclidTrace`, `Papers.arxiv_2011_06318.euclidTrace_def`,
    `Papers.arxiv_2011_06318.euclidTrace_zero_right`,
    `Papers.arxiv_2011_06318.euclidTrace_ne_zero`,
    `Papers.arxiv_2011_06318.euclidGcd`, `Papers.arxiv_2011_06318.euclidGcd_def`,
    `Papers.arxiv_2011_06318.euclidGcd_zero_right`, `Papers.arxiv_2011_06318.euclidGcd_ne_zero`,
    `Papers.arxiv_2011_06318.mem_euclidTrace_eq`, `Papers.arxiv_2011_06318.euclidGcd_eq_gcd`,
    `Papers.arxiv_2011_06318.exists_getLast?_euclidTrace`,
    `Papers.arxiv_2011_06318.euclidTrace_last_eq_zero`.
  - Theorem 1.6 (GCD theorem, `lines 106–109`):
    `Papers.arxiv_2011_06318.exists_linear_comb_euclidGcd`,
    `Papers.arxiv_2011_06318.gcdTheorem_of_euclidGcd`.
- Section 2 (`lines 116–144`):
  - Proof of the Mediant Property (`lines 119–130`):
    `Papers.arxiv_2011_06318.pairMediant_sub_left`,
    `Papers.arxiv_2011_06318.right_sub_pairMediant`,
    `Papers.arxiv_2011_06318.mediant_property_pairs`.
  - Iterative mediant-insertion construction from $F_1 = \{0/1, 1/1\}$ through $F_6$
    (`lines 135–143`): `Rat.fareyInsertStep`, `Rat.fareyRecList`, `Rat.fareyRecList_one`,
    `Rat.fareyRecList_two`, `Rat.fareyRecList_three`, `Rat.fareyRecList_four`,
    `Rat.fareyRecList_eq_fareyList`,
    `Papers.arxiv_2011_06318.toFinset_fareyRecList_eq_fareyFinset`,
    `Papers.arxiv_2011_06318.setOf_mem_fareyRecList_eq_fareySubset`,
    `Papers.arxiv_2011_06318.fareyRecList_five`, `Papers.arxiv_2011_06318.fareyRecList_six`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_five`,
    `Papers.arxiv_2011_06318.fareySeriesOrder_fareyFinset_six`, and
    `Papers.arxiv_2011_06318.card_fareyFinset_six`.

## Formalization notes

- **Subscript shift in Example 1.1 (`lines 60–65`) and Example 1.2 (`lines 72–75`)
  (`arXiv:2011.06318v1`)**: Definition 1.1 (`lines 54–58`) defines
  $F_n = \{a / b \in \mathbb{Q} : 0 \le a \le b \le n\}$, and Section 2 (`lines 136–139`)
  accordingly starts at $F_1 = \{0 / 1, 1 / 1\}$ and $F_2 = \{0 / 1, 1 / 2, 1 / 1\}$. Example 1.1
  and the subsequent order example shift indices by $1$, listing $F_1, F_2, F_3$ with the elements
  and orders ($2, 3, 4$) that belong to $F_2, F_3, F_4$ under Definition 1.1. Both the shifted
  non-membership witnesses (`errata_one_half_notMem_fareyFinset_one`,
  `errata_one_half_notMem_fareySubset_one`, `errata_one_third_notMem_fareyFinset_two`,
  `errata_one_fourth_notMem_fareyFinset_three`, `errata_fareySeriesOrder_fareyFinset_one`) and the
  matching evaluations at orders $2, 3, 4$ are formalized here.
- **Denominator positivity in Theorem 1.4 (`lines 87–90, 120–129`) (`arXiv:2011.06318v1`)**: For
  arbitrary integer fraction representations $a / b < c / d$, strict mediant interleaving requires
  positive denominators $b > 0$ and $d > 0$ (which holds automatically for reduced denominators on
  $\mathbb{Q}$ in `mediant_property_rat`, and is made explicit in `mediant_property_pairs`;
  `not_mediant_property_of_neg_den` records the failure when a denominator is negative). Line 138
  also contains a minor typographical prime in $\frac{a+c}{b+d'}$ for $\frac{a+c}{b+d}$.
-/

@[expose] public section

namespace Papers.arxiv_2011_06318

/-! ### Section 1: Farey Subsets and Series Order -/

/-- The Farey subset $F_n = \{a / b \in \mathbb{Q} : 0 \le a \le b \le n,\, 0 < b\}$ of rational
numbers in $[0, 1]$ representable as quotients of integers with positive denominator at most
$n$. -/
def fareySubset (n : ℕ) : Set ℚ :=
  {q : ℚ | ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ 0 < b ∧ q = (a : ℚ) / b}

/-- Definitional unfolding of `Papers.arxiv_2011_06318.fareySubset`. -/
lemma fareySubset_def (n : ℕ) :
    fareySubset n = {q : ℚ | ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ 0 < b ∧ q = (a : ℚ) / b} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2011_06318.fareySubset`. -/
@[simp, grind =]
lemma mem_fareySubset_iff {n : ℕ} {q : ℚ} :
    q ∈ fareySubset n ↔ ∃ a b : ℤ, 0 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ 0 < b ∧ q = (a : ℚ) / b :=
  Iff.rfl

/-- Every unreduced Farey subset `fareySubset n` coincides with the coercion of the canonical
reduced Farey finite set `Rat.fareyFinset n` to `Set ℚ`. -/
theorem fareySubset_eq_coe_fareyFinset (n : ℕ) :
    fareySubset n = (Rat.fareyFinset n : Set ℚ) := by
  ext q
  rw [mem_fareySubset_iff, Finset.mem_coe, Rat.mem_fareyFinset]
  constructor
  · rintro ⟨a, b, ha0, hab, hbn, hbpos, rfl⟩
    have hbQ : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hbpos
    have haQ : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha0
    have h0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := div_nonneg haQ hbQ.le
    have h1 : (a : ℚ) / (b : ℚ) ≤ 1 := (div_le_one hbQ).mpr (Int.cast_le.mpr hab)
    have hden_le : ((a : ℚ) / (b : ℚ)).den ≤ n := by
      let r : ℚ := (a : ℚ) / (b : ℚ)
      have hr_ne : ((r.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
      have hmulQ : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) :=
        (div_eq_div_iff hr_ne hbQ.ne').mp r.num_div_den
      have hmulZ : r.num * b = a * (r.den : ℤ) := by exact_mod_cast hmulQ
      have hdvd : (r.den : ℤ) ∣ b :=
        r.isCoprime_num_den.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination hmulZ⟩
      exact Int.ofNat_le.mp ((Int.le_of_dvd hbpos hdvd).trans hbn)
    exact ⟨⟨h0, h1⟩, hden_le⟩
  · rintro ⟨⟨hq0, hq1⟩, hden⟩
    refine ⟨q.num, (q.den : ℤ), Rat.num_nonneg.mpr hq0, ?_, Int.ofNat_le.mpr hden,
      Int.natCast_pos.mpr q.den_pos, ?_⟩
    · have hdenQ : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
      have hleQ : (q.num : ℚ) ≤ (q.den : ℚ) := by rwa [← q.num_div_den, div_le_one hdenQ] at hq1
      exact_mod_cast hleQ
    · simpa using q.num_div_den.symm

/-- At $n = 0$, `Papers.arxiv_2011_06318.fareySubset 0` is empty. -/
@[simp, grind =]
theorem fareySubset_zero : fareySubset 0 = ∅ := by
  rw [fareySubset_eq_coe_fareyFinset, Rat.fareyFinset_zero, Finset.coe_empty]

/-- Monotonicity of `Papers.arxiv_2011_06318.fareySubset` in the denominator bound $n$. -/
lemma fareySubset_mono : Monotone fareySubset := by
  intro m n hmn
  rw [fareySubset_eq_coe_fareyFinset, fareySubset_eq_coe_fareyFinset, Finset.coe_subset]
  exact Rat.fareyFinset_mono hmn

/-- The order of a finite set of rational numbers, defined as the maximum reduced denominator of
its elements (`0` on the empty set). -/
def fareySeriesOrder (S : Finset ℚ) : ℕ :=
  S.sup Rat.den

/-- Definitional unfolding of `Papers.arxiv_2011_06318.fareySeriesOrder`. -/
lemma fareySeriesOrder_def (S : Finset ℚ) : fareySeriesOrder S = S.sup Rat.den :=
  rfl

/-- Evaluation of `Papers.arxiv_2011_06318.fareySeriesOrder` on the empty finite set. -/
@[simp, grind =]
lemma fareySeriesOrder_empty : fareySeriesOrder ∅ = 0 := by
  simp [fareySeriesOrder_def]

/-- For every $n \ge 1$, the maximum reduced denominator in `Rat.fareyFinset n` equals $n$. -/
theorem fareySeriesOrder_fareyFinset {n : ℕ} (hn : 1 ≤ n) :
    fareySeriesOrder (Rat.fareyFinset n) = n := by
  rw [fareySeriesOrder_def]
  apply le_antisymm
  · exact Finset.sup_le fun r hr ↦ (Rat.mem_fareyFinset.mp hr).2
  · have hmem : (1 / (n : ℚ)) ∈ Rat.fareyFinset n := Rat.inv_natCast_mem_fareyFinset hn
    have hden : (1 / (n : ℚ)).den = n := by rw [one_div, Rat.inv_natCast_den_of_pos hn]
    calc
      n = (1 / (n : ℚ)).den := hden.symm
      _ ≤ (Rat.fareyFinset n).sup Rat.den := Finset.le_sup (f := Rat.den) hmem

/-- Explicit finite-set evaluation of the order-$4$ Farey sequence:
`Rat.fareyFinset 4 = {0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1}`. -/
theorem fareyFinset_four :
    Rat.fareyFinset 4 = {0, 1 / 4, 1 / 3, 1 / 2, 2 / 3, 3 / 4, 1} := by
  ext r
  rw [← Rat.mem_fareyList, PaperLib.Rat.fareyList_four]
  simp

/-- `Rat.fareyFinset 2` has Farey series order `2`. -/
theorem fareySeriesOrder_fareyFinset_two : fareySeriesOrder (Rat.fareyFinset 2) = 2 :=
  fareySeriesOrder_fareyFinset (by decide)

/-- `Rat.fareyFinset 3` has Farey series order `3`. -/
theorem fareySeriesOrder_fareyFinset_three : fareySeriesOrder (Rat.fareyFinset 3) = 3 :=
  fareySeriesOrder_fareyFinset (by decide)

/-- `Rat.fareyFinset 4` has Farey series order `4`. -/
theorem fareySeriesOrder_fareyFinset_four : fareySeriesOrder (Rat.fareyFinset 4) = 4 :=
  fareySeriesOrder_fareyFinset (by decide)

/-- Subscript-shift witness at $n = 1$: `1 / 2` does not belong to `Rat.fareyFinset 1`. -/
theorem errata_one_half_notMem_fareyFinset_one : (1 / 2 : ℚ) ∉ Rat.fareyFinset 1 := by
  rw [Rat.fareyFinset_one]
  norm_num

/-- Subscript-shift witness at $n = 1$: `1 / 2` does not belong to `fareySubset 1`. -/
theorem errata_one_half_notMem_fareySubset_one : (1 / 2 : ℚ) ∉ fareySubset 1 := by
  rw [fareySubset_eq_coe_fareyFinset, Finset.mem_coe]
  exact errata_one_half_notMem_fareyFinset_one

/-- Subscript-shift witness at $n = 2$: `1 / 3` does not belong to `Rat.fareyFinset 2`. -/
theorem errata_one_third_notMem_fareyFinset_two : (1 / 3 : ℚ) ∉ Rat.fareyFinset 2 := by
  rw [Rat.fareyFinset_two]
  norm_num

/-- Subscript-shift witness at $n = 3$: `1 / 4` does not belong to `Rat.fareyFinset 3`. -/
theorem errata_one_fourth_notMem_fareyFinset_three : (1 / 4 : ℚ) ∉ Rat.fareyFinset 3 := by
  rw [Rat.fareyFinset_three]
  norm_num

/-- Subscript-shift witness for series order at $n = 1$: `Rat.fareyFinset 1` has order `1`
(rather than `2`). -/
theorem errata_fareySeriesOrder_fareyFinset_one : fareySeriesOrder (Rat.fareyFinset 1) = 1 :=
  fareySeriesOrder_fareyFinset le_rfl

/-! ### Sections 1–2: Mediants and the Mediant Property -/

/-- Rational mediant `(u.1 + v.1) / (u.2 + v.2) : ℚ` of two integer numerator-denominator pairs
`u, v : ℤ × ℤ`. -/
def pairMediant (u v : ℤ × ℤ) : ℚ :=
  Int.pairToRat (Int.fareyMediant u v)

/-- Definitional unfolding of `Papers.arxiv_2011_06318.pairMediant` via `Int.pairToRat` and
`Int.fareyMediant`. -/
lemma pairMediant_def (u v : ℤ × ℤ) : pairMediant u v = Int.pairToRat (Int.fareyMediant u v) :=
  rfl

/-- Explicit formula for `Papers.arxiv_2011_06318.pairMediant` on pairs `(a, b)` and `(c, d)`. -/
@[simp, grind =]
lemma pairMediant_mk (a b c d : ℤ) :
    pairMediant (a, b) (c, d) = ((a + c : ℚ) / (b + d)) := by
  rw [pairMediant_def, Int.fareyMediant_mk, Int.pairToRat_mk]
  push_cast
  rfl

/-- Evaluating `Papers.arxiv_2011_06318.pairMediant` on the canonical reduced pairs of `p, q : ℚ`
recovers `Rat.mediant p q`. -/
@[simp, grind =]
lemma pairMediant_reducedPair (p q : ℚ) :
    pairMediant p.reducedPair q.reducedPair = Rat.mediant p q := by
  rw [pairMediant_def, Int.pairToRat_def, Int.fareyMediant_fst, Int.fareyMediant_snd,
    Rat.reducedPair_fst, Rat.reducedPair_snd, Rat.mediant_def]
  push_cast
  rfl

/-- Exact algebraic difference between the mediant `(a + c) / (b + d)` and the left fraction
`a / b` whenever `b ≠ 0` and `b + d ≠ 0`. -/
theorem pairMediant_sub_left {a b c d : ℤ} (hb : b ≠ 0) (hbd : b + d ≠ 0) :
    ((a + c : ℚ) / (b + d)) - (a : ℚ) / b =
      ((b * c - a * d : ℤ) : ℚ) / ((b : ℚ) * (b + d)) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hbdQ : (b : ℚ) + (d : ℚ) ≠ 0 := by exact_mod_cast hbd
  field_simp
  push_cast
  ring

/-- Exact algebraic difference between the right fraction `c / d` and the mediant
`(a + c) / (b + d)` whenever `d ≠ 0` and `b + d ≠ 0`. -/
theorem right_sub_pairMediant {a b c d : ℤ} (hd : d ≠ 0) (hbd : b + d ≠ 0) :
    (c : ℚ) / d - ((a + c : ℚ) / (b + d)) =
      ((b * c - a * d : ℤ) : ℚ) / ((d : ℚ) * (b + d)) := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hbdQ : (b : ℚ) + (d : ℚ) ≠ 0 := by exact_mod_cast hbd
  field_simp
  push_cast
  ring

/-- The Mediant Property for integer pairs with positive denominators: if `0 < b`, `0 < d`, and
`a / b < c / d` in `ℚ`, then `a / b < (a + c) / (b + d) < c / d`. -/
theorem mediant_property_pairs {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hlt : (a : ℚ) / b < (c : ℚ) / d) :
    (a : ℚ) / b < ((a + c : ℚ) / (b + d)) ∧ ((a + c : ℚ) / (b + d)) < (c : ℚ) / d := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  have hdQ : (0 : ℚ) < (d : ℚ) := Int.cast_pos.mpr hd
  have hbd : 0 < b + d := add_pos hb hd
  have hbdQ : (0 : ℚ) < (b : ℚ) + (d : ℚ) := add_pos hbQ hdQ
  have hcross : (a : ℚ) * (d : ℚ) < (c : ℚ) * (b : ℚ) := (div_lt_div_iff₀ hbQ hdQ).mp hlt
  have hdet : (0 : ℚ) < ((b * c - a * d : ℤ) : ℚ) := by
    push_cast
    linarith
  constructor
  · have hsub := pairMediant_sub_left (a := a) (c := c) hb.ne' hbd.ne'
    have hpos : (0 : ℚ) < ((b * c - a * d : ℤ) : ℚ) / ((b : ℚ) * (b + d)) :=
      div_pos hdet (mul_pos hbQ hbdQ)
    linarith
  · have hsub := right_sub_pairMediant (a := a) (c := c) hd.ne' hbd.ne'
    have hpos : (0 : ℚ) < ((b * c - a * d : ℤ) : ℚ) / ((d : ℚ) * (b + d)) :=
      div_pos hdet (mul_pos hdQ hbdQ)
    linarith

/-- Bundled `pairMediant` form of the Mediant Property for pairs `u, v : ℤ × ℤ` with positive
denominators satisfying `Int.pairToRat u < Int.pairToRat v`. -/
theorem pairMediant_between {u v : ℤ × ℤ} (hu : 0 < u.2) (hv : 0 < v.2)
    (hlt : Int.pairToRat u < Int.pairToRat v) :
    Int.pairToRat u < pairMediant u v ∧ pairMediant u v < Int.pairToRat v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  simpa only [Int.pairToRat_mk, pairMediant_mk] using mediant_property_pairs hu hv hlt

/-- The Mediant Property on reduced rational numbers: whenever `p < q` in `ℚ`, their reduced
mediant `Rat.mediant p q` satisfies `p < Rat.mediant p q < q`. -/
theorem mediant_property_rat {p q : ℚ} (hpq : p < q) :
    p < Rat.mediant p q ∧ Rat.mediant p q < q :=
  ⟨Rat.lt_mediant hpq, Rat.mediant_lt hpq⟩

/-- Hypothesis-sharpness witness for `mediant_property_pairs`: without positive denominators,
`1 / (-1) < 1 / 2` in `ℚ`, yet `(1 + 1) / (-1 + 2) = 2` does not lie below `1 / 2`. -/
theorem not_mediant_property_of_neg_den :
    (1 : ℚ) / (-1 : ℤ) < (1 : ℚ) / (2 : ℤ) ∧
      ¬ (((1 + 1 : ℤ) : ℚ) / ((-1 + 2 : ℤ) : ℚ) < (1 : ℚ) / (2 : ℤ)) := by
  norm_num

/-! ### Section 1: Constructive Euclidean Algorithm and the GCD Theorem -/

private lemma natAbs_emod_lt {a b : ℤ} (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have h0 : 0 ≤ a % b := Int.emod_nonneg a hb
  have hlt : a % b < |b| := Int.emod_lt_abs a hb
  have habs : |b| = (b.natAbs : ℤ) := Int.abs_eq_natAbs b
  omega

/-- Constructive Euclidean division-chain trace on integers: records the sequence of division
steps `(r₀, r₀ / r₁, r₁, r₀ % r₁)` starting from `(a, b)` while the divisor `b` is nonzero. -/
def euclidTrace (a b : ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  if b = 0 then
    []
  else
    (a, a / b, b, a % b) :: euclidTrace b (a % b)
termination_by b.natAbs
decreasing_by
  exact natAbs_emod_lt ‹_›

/-- Definitional unfolding of `Papers.arxiv_2011_06318.euclidTrace`. -/
lemma euclidTrace_def (a b : ℤ) :
    euclidTrace a b = if b = 0 then [] else (a, a / b, b, a % b) :: euclidTrace b (a % b) := by
  rw [euclidTrace]

/-- When the second input is `0`, `Papers.arxiv_2011_06318.euclidTrace` terminates immediately
with
`[]`. -/
@[simp, grind =]
lemma euclidTrace_zero_right (a : ℤ) : euclidTrace a 0 = [] := by
  rw [euclidTrace_def]
  simp

/-- One-step unfolding of `Papers.arxiv_2011_06318.euclidTrace` when `b ≠ 0`. -/
lemma euclidTrace_ne_zero {a b : ℤ} (hb : b ≠ 0) :
    euclidTrace a b = (a, a / b, b, a % b) :: euclidTrace b (a % b) := by
  rw [euclidTrace_def]
  simp [hb]

/-- Recursive Euclidean greatest common divisor on `ℤ`, returning `a.natAbs` when `b = 0` and
recursing to `(b, a % b)` when `b ≠ 0`. -/
def euclidGcd (a b : ℤ) : ℤ :=
  if b = 0 then
    (a.natAbs : ℤ)
  else
    euclidGcd b (a % b)
termination_by b.natAbs
decreasing_by
  exact natAbs_emod_lt ‹_›

/-- Definitional unfolding of `Papers.arxiv_2011_06318.euclidGcd`. -/
lemma euclidGcd_def (a b : ℤ) :
    euclidGcd a b = if b = 0 then (a.natAbs : ℤ) else euclidGcd b (a % b) := by
  rw [euclidGcd]

/-- Base case of `Papers.arxiv_2011_06318.euclidGcd` when `b = 0`. -/
@[simp, grind =]
lemma euclidGcd_zero_right (a : ℤ) : euclidGcd a 0 = (a.natAbs : ℤ) := by
  rw [euclidGcd_def]
  simp

/-- Recursive step of `Papers.arxiv_2011_06318.euclidGcd` when `b ≠ 0`. -/
lemma euclidGcd_ne_zero {a b : ℤ} (hb : b ≠ 0) : euclidGcd a b = euclidGcd b (a % b) := by
  rw [euclidGcd_def]
  simp [hb]

/-- Every tuple `(r₀, q, r₁, r₂)` recorded in `euclidTrace a b` satisfies the Euclidean division
identity `r₀ = q * r₁ + r₂` together with remainder bounds `0 ≤ r₂ < |r₁|`. -/
theorem mem_euclidTrace_eq {a b r₀ q r₁ r₂ : ℤ}
    (hmem : (r₀, q, r₁, r₂) ∈ euclidTrace a b) :
    r₀ = q * r₁ + r₂ ∧ 0 ≤ r₂ ∧ r₂ < |r₁| := by
  induction a, b using euclidTrace.induct with
  | case1 a =>
    simp at hmem
  | case2 a b hb ih =>
    rw [euclidTrace_ne_zero hb, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, Int.emod_nonneg r₀ hb, Int.emod_lt_abs r₀ hb⟩
      have hdiv := Int.emod_add_mul_ediv r₀ r₁
      linear_combination -hdiv
    · exact ih htail

private lemma gcd_emod_swap (a b : ℤ) : Int.gcd b (a % b) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · have hdvd_b : (Int.gcd b (a % b) : ℤ) ∣ b := Int.gcd_dvd_left b (a % b)
    have hdvd_r : (Int.gcd b (a % b) : ℤ) ∣ a % b := Int.gcd_dvd_right b (a % b)
    have hdvd_a : (Int.gcd b (a % b) : ℤ) ∣ a := by
      conv_rhs => rw [← Int.emod_add_mul_ediv a b]
      exact dvd_add hdvd_r (dvd_mul_of_dvd_left hdvd_b (a / b))
    exact Int.dvd_gcd hdvd_a hdvd_b
  · have hdvd_a : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hdvd_b : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hdvd_r : (Int.gcd a b : ℤ) ∣ a % b := by
      have hsub : a % b = a - b * (a / b) := by linarith [Int.emod_add_mul_ediv a b]
      rw [hsub]
      exact dvd_sub hdvd_a (dvd_mul_of_dvd_left hdvd_b (a / b))
    exact Int.dvd_gcd hdvd_b hdvd_r

/-- The recursive Euclidean algorithm `Papers.arxiv_2011_06318.euclidGcd` computes `Int.gcd a b`
for all
integers `a, b : ℤ`. -/
theorem euclidGcd_eq_gcd (a b : ℤ) : euclidGcd a b = (Int.gcd a b : ℤ) := by
  induction a, b using euclidGcd.induct with
  | case1 a =>
    simp
  | case2 a b hb ih =>
    rw [euclidGcd_ne_zero hb, ih, gcd_emod_swap]

/-- For every `a, b : ℤ` with `b ≠ 0`, the terminal step of `euclidTrace a b` has zero remainder
and last nonzero divisor of absolute value `Int.gcd a b`. -/
theorem exists_getLast?_euclidTrace {a b : ℤ} (hb : b ≠ 0) :
    ∃ step, (euclidTrace a b).getLast? = some step ∧
      step.2.2.2 = 0 ∧ step.2.2.1.natAbs = Int.gcd a b := by
  induction a, b using euclidTrace.induct with
  | case1 a =>
    exact absurd rfl hb
  | case2 a b hb ih =>
    by_cases hrem : a % b = 0
    · refine ⟨(a, a / b, b, 0), ?_, rfl, ?_⟩
      · rw [euclidTrace_ne_zero hb, hrem, euclidTrace_zero_right]
        rfl
      · rw [← gcd_emod_swap a b, hrem, Int.gcd_zero_right]
    · obtain ⟨step, hlast, hzero, hgcd⟩ := ih hrem
      have hne : euclidTrace b (a % b) ≠ [] := by
        intro hnil
        rw [hnil] at hlast
        simp at hlast
      refine ⟨step, ?_, hzero, ?_⟩
      · rw [euclidTrace_ne_zero hb]
        change ([((a, a / b, b, a % b))] ++ euclidTrace b (a % b)).getLast? = some step
        rw [List.getLast?_append_of_ne_nil _ hne, hlast]
      · rwa [gcd_emod_swap a b] at hgcd

/-- For every `a, b : ℤ` with `b ≠ 0`, `euclidTrace a b` contains a terminating division step with
remainder `0` whose divisor has `natAbs` equal to `Int.gcd a b`. -/
theorem euclidTrace_last_eq_zero {a b : ℤ} (hb : b ≠ 0) :
    ∃ step, step ∈ euclidTrace a b ∧ step.2.2.2 = 0 ∧ step.2.2.1.natAbs = Int.gcd a b := by
  obtain ⟨step, hlast, hzero, hgcd⟩ := exists_getLast?_euclidTrace hb
  exact ⟨step, List.mem_of_getLast? hlast, hzero, hgcd⟩

/-- Constructive extended-Euclidean Bézout identity: for all `a, b : ℤ`, `euclidGcd a b` is an
integer linear combination of `a` and `b`. -/
theorem exists_linear_comb_euclidGcd (a b : ℤ) :
    ∃ x y : ℤ, x * a + y * b = euclidGcd a b := by
  induction a, b using euclidGcd.induct with
  | case1 a =>
    rw [euclidGcd_zero_right]
    rcases le_or_gt 0 a with ha | ha
    · exact ⟨1, 0, by simp [Int.natAbs_of_nonneg ha]⟩
    · refine ⟨-1, 0, ?_⟩
      have habs : (a.natAbs : ℤ) = -a := by omega
      linarith
  | case2 a b hb ih =>
    rw [euclidGcd_ne_zero hb]
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨v, u - v * (a / b), ?_⟩
    have hdiv := Int.emod_add_mul_ediv a b
    linear_combination huv - v * hdiv

/-- Theorem 1.6 (GCD theorem) holds for all coprime integers `m, n : ℤ` via the extended
Euclidean recursion on `Papers.arxiv_2011_06318.euclidGcd`: if `Int.gcd m n = 1`, then there
exist `x, y : ℤ` such that `x * m + y * n = 1`. -/
theorem gcdTheorem_of_euclidGcd (m n : ℤ) (hcop : Int.gcd m n = 1) :
    ∃ x y : ℤ, x * m + y * n = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_linear_comb_euclidGcd m n
  rw [euclidGcd_eq_gcd, hcop, Nat.cast_one] at hxy
  exact ⟨x, y, hxy⟩

/-! ### Section 2: Iterative Mediant Construction up to $F_6$ -/

section
open PaperLib

/-- For every $n \ge 1$, converting the recursive mediant-insertion list `Rat.fareyRecList n` to a
`Finset` recovers `Rat.fareyFinset n`. -/
theorem toFinset_fareyRecList_eq_fareyFinset {n : ℕ} (hn : 1 ≤ n) :
    (Rat.fareyRecList n).toFinset = Rat.fareyFinset n := by
  ext r
  rw [List.mem_toFinset, Rat.fareyRecList_eq_fareyList hn, Rat.mem_fareyList]

/-- For every $n \ge 1$, the set of elements appearing in the iterative mediant-insertion list
`Rat.fareyRecList n` coincides with `Papers.arxiv_2011_06318.fareySubset n`. -/
theorem setOf_mem_fareyRecList_eq_fareySubset {n : ℕ} (hn : 1 ≤ n) :
    {q : ℚ | q ∈ Rat.fareyRecList n} = fareySubset n := by
  ext r
  rw [Set.mem_ofPred_eq, Rat.fareyRecList_eq_fareyList hn, Rat.mem_fareyList,
    fareySubset_eq_coe_fareyFinset, Finset.mem_coe]

/-- Explicit evaluation of the $5$th row of the iterative Farey mediant table:
`Rat.fareyRecList 5 = [0, 1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5, 1]`. -/
theorem fareyRecList_five :
    Rat.fareyRecList 5 =
      [0, 1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5, 1] := by
  rw [Rat.fareyRecList_succ_succ 3, Rat.fareyRecList_four]
  simp only [Rat.fareyInsertStep_cons_cons, Rat.fareyInsertStep_singleton, Rat.mediant_def]
  norm_num

/-- Explicit evaluation of the $6$th row of the iterative Farey mediant table:
`Rat.fareyRecList 6 = [0, 1 / 6, 1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5,
5 / 6, 1]`. -/
theorem fareyRecList_six :
    Rat.fareyRecList 6 =
      [0, 1 / 6, 1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5, 5 / 6, 1] := by
  rw [Rat.fareyRecList_succ_succ 4, fareyRecList_five]
  simp only [Rat.fareyInsertStep_cons_cons, Rat.fareyInsertStep_singleton, Rat.mediant_def]
  norm_num

/-- `Rat.fareyFinset 5` has Farey series order `5`. -/
theorem fareySeriesOrder_fareyFinset_five : fareySeriesOrder (Rat.fareyFinset 5) = 5 :=
  fareySeriesOrder_fareyFinset (by decide)

/-- `Rat.fareyFinset 6` has Farey series order `6`. -/
theorem fareySeriesOrder_fareyFinset_six : fareySeriesOrder (Rat.fareyFinset 6) = 6 :=
  fareySeriesOrder_fareyFinset (by decide)

/-- The order-$6$ Farey sequence `Rat.fareyFinset 6` contains `13` reduced fractions. -/
theorem card_fareyFinset_six : (Rat.fareyFinset 6).card = 13 := by
  rw [← Rat.length_fareyList, ← Rat.fareyRecList_eq_fareyList (by decide), fareyRecList_six]
  rfl

end

end Papers.arxiv_2011_06318
