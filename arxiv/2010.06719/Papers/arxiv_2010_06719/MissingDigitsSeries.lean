module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Convergent series of integers with missing digits", arXiv:2010.06719v2,
https://arxiv.org/abs/2010.06719v2, DOI: https://doi.org/10.1007/s11139-021-00444-5. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Additive.GAdic.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import TauCeti.NumberTheory.LSeries.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2010_06719.Chernoff

/-!
# Convergent Series of Integers with Missing Digits

This module formalizes Section 1 (Kempner's theorem, Theorem 1 of Lubeck–Ponomarenko across all
`0 ≤ lam`, and its base-$g$ extension) and Section 2 (Theorem 4 and Corollary 1 on
$\mathcal{G}$-adic missing-digit sets and their Dirichlet series) of Melvyn B. Nathanson,
*Convergent series of integers with missing digits* (`arXiv:2010.06719v2`), reusing
`PaperLib.NumberTheory.GAdic.Basic`, `Papers.arxiv_2010_06719.Chernoff`, and
`TauCeti.NumberTheory.LSeries.Convergence`.

## Main declarations

- **Missing-digit sets and Dirichlet indicator API**:
  - `boundedMissingDigitSet`, `boundedMissingDigitSet_def`, `mem_boundedMissingDigitSet_iff`:
    the $\mathcal{G}$-adic bounded missing-digit set $A_{\mathcal{G},\mathcal{U}}^{(\lambda)}$.
  - `kempnerSet`, `kempnerSet_def`, `mem_kempnerSet_iff`,
    `kempnerSet_eq_boundedMissingDigitSet_zero`: the classical Kempner set $A_{g,c}$ and its
    identification with the $\lambda = 0$ case of `boundedMissingDigitSet`.
  - `boundedFrequencySet`, `boundedFrequencySet_def`, `mem_boundedFrequencySet_iff`,
    `mem_boundedFrequencySet_iff_count`, `boundedFrequencySet_eq_boundedMissingDigitSet`:
    the base-$g$ bounded digit-frequency set $A_{g,c}^{(\lambda)}$ and digit-count bridge.
  - `dirichletIndicator`, `dirichletIndicator_def`, `dirichletIndicator_apply_mem`,
    `dirichletIndicator_apply_notMem`, `dirichletIndicator_nonneg`: indicator sequence on `ℕ`.
- **Probabilistic block counting (Equation (10))**:
  - `iIndepFun_digit_uniformOfFinset`: mutual independence of the first `m` $\mathcal{G}$-adic
    digits under the uniform measure on `Nat.GAdic.prefixFinset g m`.
  - `card_boundedMissingDigitSet_inter_block_le`: exponential upper bound on
    `|A_{\mathcal{G},\mathcal{U}}^{(\lambda)} ∩ I_m|` for all `0 ≤ lam < 1 / d`, handling both
    `lam = 0` and `0 < lam`.
  - `not_zero_lt_mul_harmonicMean_at_zero`: boundary note showing `0 < lam * d_m^*` fails at
    `lam = 0` while the block estimate persists.
- **Dirichlet series convergence and abscissae (Theorem 4 and Corollary 1)**:
  - `boundedMissingDigitSet_rpow_summable_of_lt`: convergence of `∑ 1 / a ^ σ` for all
    `σ > 1 - (1 - lam * d) ^ 2 / (2 * d * Real.log d)`.
  - `boundedMissingDigitSet_exists_rpow_summable`: existence of `σ < 1` with convergent series.
  - `abscissaOfConv_boundedMissingDigitSet_le`, `abscissaOfAbsConv_boundedMissingDigitSet_le`:
    explicit upper bound `1 - (1 - lam * d) ^ 2 / (2 * d * Real.log d)` on both abscissae.
- **Kempner series and Lubeck–Ponomarenko theorem (Section 1)**:
  - `kempner_summable`, `kempner_decimal_nine_summable`: base-$g$ and decimal Kempner series.
  - `boundedFrequency_summable_of_lt`, `boundedFrequency_not_summable_of_ge`,
    `lubeckPonomarenko_base`, `lubeckPonomarenko_decimal`: phase transition at `1 / g` and `1 / 10`.
- **Joint non-vacuity witness**:
  - `exists_joint_gAdic_missingDigits_witness`: mixed-radix witness on `Nat.GAdic.alternatingSeq`
    with `d = 3`, `U _ = {0}`, and `lam = 1 / 6`.

## Source correspondence

- `arXiv:2010.06719v2` (`main.tex`):
  - Section 1, Kempner's theorem & Hardy–Wright Theorem 144 (lines 99–112):
    `kempnerSet`, `kempner_summable`, `kempner_decimal_nine_summable`.
  - Section 1, Theorem 1 (Lubeck and Ponomarenko, lines 123–132):
    `boundedFrequencySet`, `boundedFrequency_summable_of_lt`,
    `boundedFrequency_not_summable_of_ge`, `lubeckPonomarenko_base`, `lubeckPonomarenko_decimal`.
  - Section 2, Theorem 4 (lines 230–388): `boundedMissingDigitSet`,
    `iIndepFun_digit_uniformOfFinset`, `card_boundedMissingDigitSet_inter_block_le`,
    `not_zero_lt_mul_harmonicMean_at_zero`, `boundedMissingDigitSet_rpow_summable_of_lt`,
    `boundedMissingDigitSet_exists_rpow_summable`.
  - Section 2, Corollary 1 (lines 391–401): `dirichletIndicator`,
    `abscissaOfConv_boundedMissingDigitSet_le`, `abscissaOfAbsConv_boundedMissingDigitSet_le`.

## Formalization Notes

- In `arXiv:2010.06719v2`, the proof of Theorem 4 (lines 342–359) writes `0 < λ d_m^*` so that
  `0 < δ = 1 - λ d_m^* < 1` in Chernoff's inequality, which fails at the endpoint `λ = 0`
  (`not_zero_lt_mul_harmonicMean_at_zero`). The block bound (Equation (10)) remains valid at
  `λ = 0` via `chernoff_bernoulli_lower_zero`, yielding `Pr(X ≤ 0) ≤ exp (-μ) ≤ exp (-m / (2d))`,
  and is handled in `card_boundedMissingDigitSet_inter_block_le` by splitting `lam = 0` from
  `0 < lam`. See `README.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set PaperLib
open scoped ComplexOrder

namespace Papers.arxiv_2010_06719

/-! ### Definitions and basic API -/

section Definitions

/-- The $\mathcal{G}$-adic bounded missing-digit set $A_{\mathcal{G},\mathcal{U}}^{(\lambda)}$:
positive integers `n` whose first `Nat.GAdic.len g n` digits hit `U i` at most `lam * len g n`
times. -/
def boundedMissingDigitSet (g : ℕ → ℕ) (U : ℕ → Finset ℕ) (lam : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧
    (((Finset.range (Nat.GAdic.len g n)).filter fun i ↦
      Nat.GAdic.digit g n i ∈ U i).card : ℝ) ≤ lam * (Nat.GAdic.len g n : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2010_06719.boundedMissingDigitSet`. -/
theorem boundedMissingDigitSet_def (g : ℕ → ℕ) (U : ℕ → Finset ℕ) (lam : ℝ) :
    boundedMissingDigitSet g U lam =
      {n : ℕ | 0 < n ∧
        (((Finset.range (Nat.GAdic.len g n)).filter fun i ↦
          Nat.GAdic.digit g n i ∈ U i).card : ℝ) ≤ lam * (Nat.GAdic.len g n : ℝ)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2010_06719.boundedMissingDigitSet`. -/
@[simp, grind =]
theorem mem_boundedMissingDigitSet_iff {g : ℕ → ℕ} {U : ℕ → Finset ℕ} {lam : ℝ} {n : ℕ} :
    n ∈ boundedMissingDigitSet g U lam ↔ 0 < n ∧
      (((Finset.range (Nat.GAdic.len g n)).filter fun i ↦
        Nat.GAdic.digit g n i ∈ U i).card : ℝ) ≤ lam * (Nat.GAdic.len g n : ℝ) :=
  Iff.rfl

private theorem mem_boundedMissingDigitSet_of_mem_block {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {U : ℕ → Finset ℕ} {lam : ℝ} {m n : ℕ} (hn_mem : n ∈ Nat.GAdic.block g m) :
    n ∈ boundedMissingDigitSet g U lam ↔
      (((Finset.range m).filter fun i ↦ Nat.GAdic.digit g n i ∈ U i).card : ℝ) ≤
        lam * (m : ℝ) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn_mem
  have hpos : 0 < n := by
    rw [Nat.GAdic.mem_block_iff] at hn_mem
    exact lt_of_lt_of_le (hg.pos (m - 1)) hn_mem.1
  have hlen : Nat.GAdic.len g n = m := (hg.len_eq_iff hpos).mpr hn_mem
  simp [hpos, hlen]

/-- The base-`g` Kempner set $A_{g,c}$ of positive integers whose base-`g` representation
contains no digit equal to `c`. -/
def kempnerSet (g c : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c}

/-- Definitional unfolding of `Papers.arxiv_2010_06719.kempnerSet`. -/
theorem kempnerSet_def (g c : ℕ) :
    kempnerSet g c =
      {n : ℕ | 0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2010_06719.kempnerSet`. -/
@[simp, grind =]
theorem mem_kempnerSet_iff {g c n : ℕ} :
    n ∈ kempnerSet g c ↔
      0 < n ∧ ∀ i < (Nat.digits g n).length, (Nat.digits g n).getD i 0 ≠ c :=
  Iff.rfl

/-- For `2 ≤ g`, the Kempner set `kempnerSet g c` equals the `λ = 0` specialization of
`boundedMissingDigitSet` for `Nat.GAdic.powSeq g` and `fun _ ↦ {c}`. -/
theorem kempnerSet_eq_boundedMissingDigitSet_zero {g : ℕ} (hg : 2 ≤ g) (c : ℕ) :
    kempnerSet g c = boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) 0 := by
  ext n
  simp only [mem_kempnerSet_iff, mem_boundedMissingDigitSet_iff,
    Nat.GAdic.len_powSeq_eq_length_digits hg, Nat.GAdic.digit_powSeq_eq_digits_getD hg,
    zero_mul, Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_range, Finset.mem_singleton]

/-- The base-`g` bounded-frequency set $A_{g,c}^{(\lambda)}$ of positive integers `n` in some
block `[g^(m - 1), g^m - 1]` (`m > 0`) having at most `lam * m` digits equal to `c`. -/
def boundedFrequencySet (g c : ℕ) (lam : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ m : ℕ, 0 < m ∧ n ∈ Set.Icc (g ^ (m - 1)) (g ^ m - 1) ∧
    (((Finset.range m).filter fun i ↦
      Nat.GAdic.digit (Nat.GAdic.powSeq g) n i = c).card : ℝ) ≤ lam * (m : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2010_06719.boundedFrequencySet`. -/
theorem boundedFrequencySet_def (g c : ℕ) (lam : ℝ) :
    boundedFrequencySet g c lam =
      {n : ℕ | 0 < n ∧ ∃ m : ℕ, 0 < m ∧ n ∈ Set.Icc (g ^ (m - 1)) (g ^ m - 1) ∧
        (((Finset.range m).filter fun i ↦
          Nat.GAdic.digit (Nat.GAdic.powSeq g) n i = c).card : ℝ) ≤ lam * (m : ℝ)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2010_06719.boundedFrequencySet`. -/
@[simp, grind =]
theorem mem_boundedFrequencySet_iff {g c : ℕ} {lam : ℝ} {n : ℕ} :
    n ∈ boundedFrequencySet g c lam ↔
      0 < n ∧ ∃ m : ℕ, 0 < m ∧ n ∈ Set.Icc (g ^ (m - 1)) (g ^ m - 1) ∧
        (((Finset.range m).filter fun i ↦
          Nat.GAdic.digit (Nat.GAdic.powSeq g) n i = c).card : ℝ) ≤ lam * (m : ℝ) :=
  Iff.rfl

private lemma list_count_eq_card_filter_range (l : List ℕ) (c : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = c).card = l.count c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h0 : (a :: t).getD 0 0 = a := rfl
    have hs : ∀ i, (a :: t).getD (i + 1) 0 = t.getD i 0 := fun _ ↦ rfl
    rw [List.length_cons, List.count_cons, Finset.card_filter, Finset.sum_range_succ',
      ← Finset.card_filter, h0]
    simp_rw [hs]
    rw [ih]
    simp

/-- For `2 ≤ g` and `0 < n`, membership in `boundedFrequencySet g c lam` is equivalent to
`(Nat.digits g n).count c ≤ lam * (Nat.digits g n).length`. -/
theorem mem_boundedFrequencySet_iff_count {g : ℕ} (hg : 2 ≤ g) {c n : ℕ} (hn : 0 < n)
    {lam : ℝ} :
    n ∈ boundedFrequencySet g c lam ↔
      ((Nat.digits g n).count c : ℝ) ≤ lam * ((Nat.digits g n).length : ℝ) := by
  have hseq : Nat.GAdic.IsSeq (Nat.GAdic.powSeq g) := Nat.GAdic.isSeq_powSeq hg
  have hgpos : ∀ m, 0 < g ^ m := fun m ↦ pow_pos (by omega) m
  have hlen_pos : 0 < (Nat.digits g n).length := by
    rw [← Nat.GAdic.len_powSeq_eq_length_digits hg]
    exact hseq.len_pos_iff.mpr hn
  have hmem_len :
      n ∈ Set.Icc (g ^ ((Nat.digits g n).length - 1)) (g ^ (Nat.digits g n).length - 1) := by
    have hblk := hseq.mem_block_len (n := n) hn
    rw [Nat.GAdic.mem_block_iff, Nat.GAdic.len_powSeq_eq_length_digits hg,
      Nat.GAdic.powSeq_def, Nat.GAdic.powSeq_def] at hblk
    exact ⟨hblk.1, Nat.le_sub_one_of_lt hblk.2⟩
  have hfilt :
      ((Finset.range (Nat.digits g n).length).filter fun i ↦
        Nat.GAdic.digit (Nat.GAdic.powSeq g) n i = c).card = (Nat.digits g n).count c := by
    simp_rw [Nat.GAdic.digit_powSeq_eq_digits_getD hg]
    exact list_count_eq_card_filter_range (Nat.digits g n) c
  rw [mem_boundedFrequencySet_iff]
  constructor
  · rintro ⟨_, m, _, hIcc, hle⟩
    have hblk : n ∈ Nat.GAdic.block (Nat.GAdic.powSeq g) m := by
      rw [Nat.GAdic.mem_block_iff, Nat.GAdic.powSeq_def, Nat.GAdic.powSeq_def]
      exact ⟨hIcc.1, Nat.lt_of_le_sub_one (hgpos m) hIcc.2⟩
    have hm_eq : m = (Nat.digits g n).length := by
      rw [← Nat.GAdic.len_powSeq_eq_length_digits hg]
      exact ((hseq.len_eq_iff hn).mpr hblk).symm
    subst hm_eq
    simpa [hfilt] using hle
  · intro hle
    refine ⟨hn, (Nat.digits g n).length, hlen_pos, hmem_len, ?_⟩
    simpa [hfilt] using hle

/-- For `2 ≤ g`, `boundedFrequencySet g c lam` coincides with `boundedMissingDigitSet` for
`Nat.GAdic.powSeq g` and `fun _ ↦ {c}`. -/
theorem boundedFrequencySet_eq_boundedMissingDigitSet {g : ℕ} (hg : 2 ≤ g) (c : ℕ) (lam : ℝ) :
    boundedFrequencySet g c lam =
      boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) lam := by
  ext n
  by_cases hn : 0 < n
  · rw [mem_boundedFrequencySet_iff_count hg hn, mem_boundedMissingDigitSet_iff,
      Nat.GAdic.len_powSeq_eq_length_digits hg]
    have hfilt :
        ((Finset.range (Nat.digits g n).length).filter fun i ↦
          Nat.GAdic.digit (Nat.GAdic.powSeq g) n i ∈ ({c} : Finset ℕ)).card =
          (Nat.digits g n).count c := by
      simp_rw [Finset.mem_singleton, Nat.GAdic.digit_powSeq_eq_digits_getD hg]
      exact list_count_eq_card_filter_range (Nat.digits g n) c
    rw [hfilt]
    simp [hn]
  · simp [hn]

/-- Complex Dirichlet indicator sequence of a set `A ⊆ ℕ`. -/
noncomputable def dirichletIndicator (A : Set ℕ) (n : ℕ) : ℂ := by
  classical exact if n ∈ A then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2010_06719.dirichletIndicator`. -/
theorem dirichletIndicator_def (A : Set ℕ) (n : ℕ) :
    dirichletIndicator A n = by classical exact if n ∈ A then 1 else 0 :=
  rfl

/-- Evaluation of `dirichletIndicator A` on elements of `A`. -/
@[simp]
theorem dirichletIndicator_apply_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    dirichletIndicator A n = 1 := by
  classical
  simp [dirichletIndicator_def, hn]

/-- Evaluation of `dirichletIndicator A` outside `A`. -/
@[simp]
theorem dirichletIndicator_apply_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    dirichletIndicator A n = 0 := by
  classical
  simp [dirichletIndicator_def, hn]

/-- Nonnegativity of `dirichletIndicator A n` in `ℂ` (with `ComplexOrder`). -/
@[simp]
theorem dirichletIndicator_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ dirichletIndicator A n := by
  classical
  by_cases hn : n ∈ A <;> simp [hn]

end Definitions

/-! ### Probabilistic block estimate -/

section BlockEstimate

private lemma isProbabilityMeasure_uniformOfFinset_prefixFinset {g : ℕ → ℕ}
    (hg : Nat.GAdic.IsSeq g) (m : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m)) := by
  refine ⟨?_⟩
  have hne : (g m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (hg.pos m).ne'
  rw [Measure.uniformOfFinset_apply]
  convert ENNReal.div_self hne (ENNReal.natCast_ne_top _)
  · simp [Nat.GAdic.card_prefixFinset]
  · simp [Nat.GAdic.card_prefixFinset]

private lemma measure_uniformOfFinset_prefixFinset_filter {g : ℕ → ℕ}
    (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m) {n | P n} =
      (((Nat.GAdic.prefixFinset g m).filter P).card : ENNReal) / (g m : ENNReal) := by
  classical
  rw [Measure.uniformOfFinset_apply, Nat.GAdic.card_prefixFinset]
  congr 3
  ext x
  simp

private lemma measureReal_uniformOfFinset_prefixFinset_filter {g : ℕ → ℕ}
    (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m)).real {n | P n} =
      (((Nat.GAdic.prefixFinset g m).filter P).card : ℝ) / (g m : ℝ) := by
  rw [measureReal_def, measure_uniformOfFinset_prefixFinset_filter m P,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma card_filter_prefixFinset_coord {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (m : ℕ)
    (i : Fin m) (Si : Finset ℕ) (hSi : Si ⊆ Finset.range (Nat.GAdic.quotBase g i)) :
    ((Nat.GAdic.prefixFinset g m).filter fun n ↦ Nat.GAdic.digit g n i ∈ Si).card =
      Si.card * ∏ j ∈ Finset.univ.erase i, Nat.GAdic.quotBase g j := by
  classical
  let T1 : Fin m → Finset ℕ := fun j ↦
    if j = i then Si else Finset.range (Nat.GAdic.quotBase g j)
  have hfilt :
      (Nat.GAdic.prefixFinset g m).filter (fun n ↦ Nat.GAdic.digit g n i ∈ Si) =
        (Nat.GAdic.prefixFinset g m).filter
          fun n ↦ ∀ j : Fin m, Nat.GAdic.digit g n j ∈ T1 j := by
    ext n
    simp only [Finset.mem_filter, T1]
    refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, hg.digit_lt n j.val]
    · simpa using h i
  rw [hfilt, hg.card_filter_prefixFinset_eq m T1]
  have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun j ↦ (Finset.range (Nat.GAdic.quotBase g j) ∩ T1 j).card) (Finset.mem_univ i)
  rw [← hprod]
  congr 1
  · simp [T1, Finset.inter_eq_right.mpr hSi]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [T1, (Finset.mem_erase.mp hj).1]

/-- Mutual independence of the first `m` $\mathcal{G}$-adic digit functions
`i ↦ (n ↦ Nat.GAdic.digit g n i)` under the uniform probability measure on
`Nat.GAdic.prefixFinset g m`. -/
theorem iIndepFun_digit_uniformOfFinset {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (m : ℕ) :
    iIndepFun (fun (i : Fin m) n ↦ Nat.GAdic.digit g n i)
      (Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m)) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let μ : Measure ℕ := Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m)
  let Si (i : Fin m) : Finset ℕ := (Finset.range (Nat.GAdic.quotBase g i)).filter (· ∈ sets i)
  let T : Fin m → Finset ℕ := fun i ↦
    if i ∈ S then Si i else Finset.range (Nat.GAdic.quotBase g i)
  have h_inter_eq :
      (⋂ i ∈ S, (fun n ↦ Nat.GAdic.digit g n i) ⁻¹' sets i) =
        {n | ∀ i : Fin m, Nat.GAdic.digit g n i ∈ T i} := by
    ext n
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, T, Si]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simp [hi, hg.digit_lt n i.val, h i hi]
      · simp [hi, hg.digit_lt n i.val]
    · intro h i hi
      have hTi := h i
      simp only [hi, ↓reduceIte, Finset.mem_filter] at hTi
      exact hTi.2
  have hgm_prod :
      (g m : ENNReal) = ∏ i : Fin m, (Nat.GAdic.quotBase g i : ENNReal) := by
    rw [hg.eq_fin_prod_quotBase m]
    push_cast
    rfl
  have hfactor (i : Fin m) :
      ((Finset.range (Nat.GAdic.quotBase g i) ∩ T i).card : ENNReal) /
          (Nat.GAdic.quotBase g i : ENNReal) =
        if i ∈ S then μ ((fun n ↦ Nat.GAdic.digit g n i) ⁻¹' sets i) else 1 := by
    by_cases hi : i ∈ S
    · have hSi_sub : Si i ⊆ Finset.range (Nat.GAdic.quotBase g i) := Finset.filter_subset _ _
      have hinter_eq : Finset.range (Nat.GAdic.quotBase g i) ∩ T i = Si i := by
        simp only [T, hi, ↓reduceIte]
        exact Finset.inter_eq_right.mpr hSi_sub
      have hfilt_eq :
          (Nat.GAdic.prefixFinset g m).filter (fun n ↦ Nat.GAdic.digit g n i ∈ sets i) =
            (Nat.GAdic.prefixFinset g m).filter (fun n ↦ Nat.GAdic.digit g n i ∈ Si i) := by
        ext n
        simp [Si, hg.digit_lt n i.val]
      simp only [hi, ↓reduceIte]
      rw [hinter_eq]
      change _ = μ {n | Nat.GAdic.digit g n i ∈ sets i}
      rw [measure_uniformOfFinset_prefixFinset_filter m, hfilt_eq,
        card_filter_prefixFinset_coord hg m i (Si i) hSi_sub, hg.eq_fin_prod_quotBase m]
      have hgm_split := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun j ↦ Nat.GAdic.quotBase g j) (Finset.mem_univ i)
      rw [← hgm_split]
      have hrest_ne0 :
          (∏ j ∈ Finset.univ.erase i, (Nat.GAdic.quotBase g j : ENNReal)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hg.quotBase_pos j).ne'
      have hrest_top :
          (∏ j ∈ Finset.univ.erase i, (Nat.GAdic.quotBase g j : ENNReal)) ≠ ⊤ :=
        ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _
      push_cast
      rw [ENNReal.mul_div_mul_right _ _ hrest_ne0 hrest_top]
    · have hinter_eq : Finset.range (Nat.GAdic.quotBase g i) ∩ T i =
          Finset.range (Nat.GAdic.quotBase g i) := by
        simp [T, hi]
      rw [hinter_eq, Finset.card_range]
      simp only [hi, ↓reduceIte]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (hg.quotBase_pos i).ne')
        (ENNReal.natCast_ne_top _)
  rw [h_inter_eq]
  change μ {n | ∀ i : Fin m, Nat.GAdic.digit g n i ∈ T i} = _
  rw [measure_uniformOfFinset_prefixFinset_filter m, hg.card_filter_prefixFinset_eq m T,
    hgm_prod]
  push_cast
  have hpi :
      (∏ i : Fin m, (Nat.GAdic.quotBase g i : ENNReal))⁻¹ =
        ∏ i : Fin m, (Nat.GAdic.quotBase g i : ENNReal)⁻¹ := by
    simpa using ENNReal.prod_inv_distrib (s := Finset.univ)
      (f := fun i : Fin m ↦ (Nat.GAdic.quotBase g i : ENNReal))
      fun i _ _ _ _ ↦ Or.inl (Nat.cast_ne_zero.mpr (hg.quotBase_pos i).ne')
  have hdiv_prod :
      (∏ i : Fin m, ((Finset.range (Nat.GAdic.quotBase g i) ∩ T i).card : ENNReal)) /
          (∏ i : Fin m, (Nat.GAdic.quotBase g i : ENNReal)) =
        ∏ i : Fin m,
          ((Finset.range (Nat.GAdic.quotBase g i) ∩ T i).card : ENNReal) /
            (Nat.GAdic.quotBase g i : ENNReal) := by
    simp only [div_eq_mul_inv, hpi, Finset.prod_mul_distrib]
  rw [hdiv_prod]
  simp_rw [hfactor]
  rw [Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]

/-- **Block cardinality upper bound**: for a $\mathcal{G}$-adic
sequence `g` with `d`-bounded quotients, nonempty proper digit subsets `U i ⊂ [0, d_i)`, and
`0 ≤ lam < 1 / d`, the number of elements of `boundedMissingDigitSet g U lam` in `block g m`
(`0 < m`) is at most `exp (-(1 - lam * d) ^ 2 * m / (2 * d)) * g m`. -/
theorem card_boundedMissingDigitSet_inter_block_le
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ)) {m : ℕ} (hm : 0 < m)
    [DecidablePred (· ∈ boundedMissingDigitSet g U lam)] :
    ((Finset.filter (· ∈ boundedMissingDigitSet g U lam) (Nat.GAdic.block g m)).card : ℝ) ≤
      Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) * (g m : ℝ) := by
  classical
  have hg : Nat.GAdic.IsSeq g := hgd.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := hgd.two_le; omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let P : Measure ℕ := Measure.uniformOfFinset (Nat.GAdic.prefixFinset g m)
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset_prefixFinset hg m
  let X : Fin m → ℕ → ℝ := fun i n ↦ if Nat.GAdic.digit g n i ∈ U i then 1 else 0
  let p : Fin m → ℝ := fun i ↦ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)
  have hp_mem : ∀ i : Fin m, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hcard_le : (U i).card ≤ Nat.GAdic.quotBase g i := by
      simpa using Finset.card_le_card (hU i).2.subset
    refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hcard_le) (by positivity)⟩
  have hp_ge : ∀ i : Fin m, 1 / (d : ℝ) ≤ p i := fun i ↦ by
    have hcard_ge : (1 : ℝ) ≤ ((U i).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos (hU i).1
    have hqb_pos : (0 : ℝ) < Nat.GAdic.quotBase g i := Nat.cast_pos.mpr (hg.quotBase_pos i)
    have hqb_le : (Nat.GAdic.quotBase g i : ℝ) ≤ d := by exact_mod_cast hgd.2 i
    exact (div_le_div_iff₀ hd_pos hqb_pos).mpr (by nlinarith)
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun _ ↦ measurable_of_countable _
  have hX01 : ∀ i n, X i n = 0 ∨ X i n = 1 := fun i n ↦ by
    simp only [X]; split_ifs <;> simp
  have hP1 : ∀ i : Fin m, P.real {n | X i n = 1} = p i := fun i ↦ by
    have hset : {n | X i n = 1} = {n | Nat.GAdic.digit g n i ∈ U i} := by
      ext n
      simp only [Set.mem_ofPred_eq, X]
      split_ifs with h <;> simp [h]
    rw [hset, measureReal_uniformOfFinset_prefixFinset_filter m,
      card_filter_prefixFinset_coord hg m i (U i) (hU i).2.subset, hg.eq_fin_prod_quotBase m]
    have hprod_den := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun j ↦ Nat.GAdic.quotBase g j) (Finset.mem_univ i)
    rw [← hprod_den]
    have hrest_ne : (∏ j ∈ Finset.univ.erase i, (Nat.GAdic.quotBase g j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hg.quotBase_pos j).ne'
    push_cast
    exact mul_div_mul_right _ _ hrest_ne
  have hLaw : ∀ i : Fin m, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp_mem i⟩) P := fun i ↦
    hasLaw_bernoulliMeasure_of_mem_zero_one (hX_meas i) (hX01 i) (hp_mem i) (hP1 i)
  have h_indep : iIndepFun X P :=
    (iIndepFun_digit_uniformOfFinset hg m).comp
      (fun i c ↦ if c ∈ U i then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  let μ : ℝ := ∑ i : Fin m, p i
  have hμ_ge : (m : ℝ) / (d : ℝ) ≤ μ := by
    calc
      (m : ℝ) / (d : ℝ) = ∑ _i : Fin m, (1 / (d : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ ∑ i : Fin m, p i := Finset.sum_le_sum fun i _ ↦ hp_ge i
  have hmd_pos : (0 : ℝ) < (m : ℝ) / (d : ℝ) := _root_.div_pos hm_pos hd_pos
  have hμ_pos : 0 < μ := lt_of_lt_of_le hmd_pos hμ_ge
  have hP_tail : P.real {n | ∑ i : Fin m, X i n ≤ lam * (m : ℝ)} ≤
      Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) := by
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hzero := chernoff_bernoulli_lower_zero h_indep hp_mem hLaw
      have hexp : Real.exp (-μ) ≤
          Real.exp (-(1 - (0 : ℝ) * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hhalf : (m : ℝ) / (2 * (d : ℝ)) ≤ (m : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_left hm_pos.le hd_pos (by linarith)
        have h1 : -(1 - (0 : ℝ) * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ)) =
            -((m : ℝ) / (2 * (d : ℝ))) := by ring
        rw [h1]
        linarith
      simpa using hzero.trans hexp
    · let dStar : ℝ := (m : ℝ) / μ
      have hdStar_pos : 0 < dStar := _root_.div_pos hm_pos hμ_pos
      have hdStar_le : dStar ≤ d := (div_le_iff₀ hμ_pos).mpr <| by
        simpa [div_eq_mul_inv, mul_comm] using (div_le_iff₀ hd_pos).mp hμ_ge
      let δ : ℝ := 1 - lam * dStar
      have hlam_d_lt : lam * (d : ℝ) < 1 := (lt_div_iff₀ hd_pos).mp hlam1
      have hlam_dStar_lt : lam * dStar < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdStar_le hlam_pos.le) hlam_d_lt
      have hδ0 : 0 < δ := sub_pos.mpr hlam_dStar_lt
      have hδ1 : δ < 1 := sub_lt_self 1 (mul_pos hlam_pos hdStar_pos)
      have htail := chernoff_bernoulli_lower_lt_of_pos h_indep hp_mem hLaw hμ_pos hδ0 hδ1
      have hthresh : (1 - δ) * μ = lam * (m : ℝ) := by
        dsimp only [δ, dStar]
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        field_simp [hμ_ne]
        ring
      rw [hthresh] at htail
      have hlam2 : lam ^ 2 * dStar * (d : ℝ) < 1 := by
        have h2 : (lam * dStar) * (lam * (d : ℝ)) < 1 * 1 :=
          mul_lt_mul' hlam_dStar_lt.le hlam_d_lt (mul_nonneg hlam_pos.le hd_pos.le) zero_lt_one
        linarith [show (lam * dStar) * (lam * (d : ℝ)) = lam ^ 2 * dStar * (d : ℝ) by ring]
      have hdiff : 0 ≤ ((d : ℝ) - dStar) * (1 - lam ^ 2 * dStar * (d : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hdStar_le) (sub_pos.mpr hlam2).le
      have hsq_le :
          (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ)) ≤ (1 - lam * dStar) ^ 2 / (2 * dStar) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 2 * dStar * (1 - lam * (d : ℝ)) ^ 2 +
            2 * ((d : ℝ) - dStar) * (1 - lam ^ 2 * dStar * (d : ℝ)) =
            2 * (d : ℝ) * (1 - lam * dStar) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_right hsq_le hm_pos.le
      have hμ_eq : μ = (m : ℝ) / dStar := by
        dsimp only [dStar]
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        field_simp [hμ_ne]
      change P.real {n | ∑ i : Fin m, X i n ≤ lam * (m : ℝ)} <
        Real.exp (-μ * δ ^ 2 / 2) at htail
      rw [hμ_eq] at htail
      refine htail.le.trans (Real.exp_le_exp.mpr ?_)
      have hlhs :
          -(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ)) =
            -((1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ)) * (m : ℝ)) := by ring
      have hrhs : -((m : ℝ) / dStar) * δ ^ 2 / 2 =
          -((1 - lam * dStar) ^ 2 / (2 * dStar) * (m : ℝ)) := by
        dsimp only [δ]; ring
      linarith
  have hsub_filter :
      (Nat.GAdic.block g m).filter (· ∈ boundedMissingDigitSet g U lam) ⊆
        (Nat.GAdic.prefixFinset g m).filter (fun n ↦ ∑ i : Fin m, X i n ≤ lam * (m : ℝ)) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨Nat.GAdic.block_subset_prefixFinset g m hn.1, ?_⟩
    have hmem := (mem_boundedMissingDigitSet_of_mem_block hg hn.1).mp hn.2
    have hsum_eq : ∑ i : Fin m, X i n =
        (((Finset.range m).filter fun i ↦ Nat.GAdic.digit g n i ∈ U i).card : ℝ) := by
      simp only [X]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if Nat.GAdic.digit g n i ∈ U i then (1 : ℝ) else 0),
        Finset.sum_boole]
    rwa [hsum_eq]
  have hcard_le :
      (((Nat.GAdic.block g m).filter (· ∈ boundedMissingDigitSet g U lam)).card : ℝ) ≤
        (((Nat.GAdic.prefixFinset g m).filter
          (fun n ↦ ∑ i : Fin m, X i n ≤ lam * (m : ℝ))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_filter
  have hgm_pos : (0 : ℝ) < g m := Nat.cast_pos.mpr (hg.pos m)
  have hprob_eq :
      (((Nat.GAdic.prefixFinset g m).filter
        (fun n ↦ ∑ i : Fin m, X i n ≤ lam * (m : ℝ))).card : ℝ) =
        P.real {n | ∑ i : Fin m, X i n ≤ lam * (m : ℝ)} * (g m : ℝ) := by
    rw [measureReal_uniformOfFinset_prefixFinset_filter m, div_mul_cancel₀ _ hgm_pos.ne']
  rw [hprob_eq] at hcard_le
  exact hcard_le.trans (mul_le_mul_of_nonneg_right hP_tail hgm_pos.le)

/-- At `lam = 0`, the strict inequality `0 < lam * d_m^*` fails because `0 * d_m^* = 0`, while
`0 < d_m^* ≤ d` and `card_boundedMissingDigitSet_inter_block_le` still hold. -/
theorem not_zero_lt_mul_harmonicMean_at_zero
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {m : ℕ} (hm : 0 < m)
    [DecidablePred (· ∈ boundedMissingDigitSet g U 0)] :
    let dStar : ℝ :=
      (m : ℝ) / ∑ i ∈ Finset.range m, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)
    0 < dStar ∧ dStar ≤ (d : ℝ) ∧ ¬ (0 < (0 : ℝ) * dStar) ∧
      ((Finset.filter (· ∈ boundedMissingDigitSet g U 0) (Nat.GAdic.block g m)).card : ℝ) ≤
        Real.exp (-(1 - (0 : ℝ) * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) * (g m : ℝ) := by
  intro dStar
  have hg : Nat.GAdic.IsSeq g := hgd.1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := hgd.two_le; omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm_ge : ∀ i ∈ Finset.range m,
      1 / (d : ℝ) ≤ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) := fun i _ ↦ by
    have hcard_ge : (1 : ℝ) ≤ ((U i).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos (hU i).1
    have hqb_pos : (0 : ℝ) < Nat.GAdic.quotBase g i := Nat.cast_pos.mpr (hg.quotBase_pos i)
    have hqb_le : (Nat.GAdic.quotBase g i : ℝ) ≤ d := by exact_mod_cast hgd.2 i
    exact (div_le_div_iff₀ hd_pos hqb_pos).mpr (by nlinarith)
  have hsum_ge : (m : ℝ) / (d : ℝ) ≤
      ∑ i ∈ Finset.range m, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) := by
    calc
      (m : ℝ) / (d : ℝ) = ∑ _i ∈ Finset.range m, (1 / (d : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ Finset.range m, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) :=
        Finset.sum_le_sum hterm_ge
  have hmd_pos : (0 : ℝ) < (m : ℝ) / (d : ℝ) := _root_.div_pos hm_pos hd_pos
  have hsum_pos : 0 < ∑ i ∈ Finset.range m, ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) :=
    lt_of_lt_of_le hmd_pos hsum_ge
  have hdStar_pos : 0 < dStar := _root_.div_pos hm_pos hsum_pos
  have hdStar_le : dStar ≤ d := (div_le_iff₀ hsum_pos).mpr <| by
    simpa [div_eq_mul_inv, mul_comm] using (div_le_iff₀ hd_pos).mp hsum_ge
  have hcard := card_boundedMissingDigitSet_inter_block_le hgd hU (le_rfl)
    (one_div_pos.mpr hd_pos) hm
  exact ⟨hdStar_pos, hdStar_le, by norm_num, hcard⟩

end BlockEstimate

/-! ### Dirichlet series convergence and abscissae -/

section ConvergenceAndAbscissa

private lemma two_le_nat_threshold_pos {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ)) :
    0 < 1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h4
    have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4eq, Real.log_pow] at hlog4
    norm_num at hlog4
    linarith
  have hlogd : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two hd_ge)
  have hden : (2 : ℝ) < 2 * (d : ℝ) * Real.log (d : ℝ) := by
    have h2 : 2 * (2 : ℝ) * (1 / 2 : ℝ) < 2 * (d : ℝ) * Real.log (d : ℝ) := by nlinarith
    linarith
  have hlamd_nn : 0 ≤ lam * (d : ℝ) := mul_nonneg hlam0 hd_pos.le
  have hlamd_lt : lam * (d : ℝ) < 1 := (lt_div_iff₀ hd_pos).mp hlam1
  have hsq_le : (1 - lam * (d : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hfrac_lt : (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr (hsq_le.trans_lt (by linarith))
  linarith

/-- **Power-series convergence above the threshold**: for `0 ≤ lam < 1 / d` and
`σ > 1 - (1 - lam * d) ^ 2 / (2 * d * Real.log d)`, the Dirichlet series
`∑_{a ∈ A_{\mathcal{G},\mathcal{U}}^{(\lambda)}} 1 / a ^ σ` converges. -/
theorem boundedMissingDigitSet_rpow_summable_of_lt
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {lam σ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ))
    (hσ : 1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) < σ) :
    Summable (fun a : boundedMissingDigitSet g U lam ↦ (1 : ℝ) / (a : ℝ) ^ σ) := by
  classical
  rcases lt_or_ge 1 σ with hσ_gt_one | hσ_le_one
  · exact (Real.summable_one_div_nat_rpow.mpr hσ_gt_one).comp_injective Subtype.val_injective
  · have hg : Nat.GAdic.IsSeq g := hgd.1
    have hd2 : 2 ≤ d := hgd.two_le
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd_gt_one : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt_one
    have hσ_pos : 0 < σ := (two_le_nat_threshold_pos hd2 hlam0 hlam1).trans hσ
    let r : ℝ :=
      Real.exp (-(1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ))) * (d : ℝ) ^ (1 - σ)
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      have hr_pos : 0 < r := by positivity
      rw [← Real.log_neg_iff hr_pos]
      dsimp only [r]
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hd_pos _).ne',
        Real.log_exp, Real.log_rpow hd_pos]
      have h1 : 1 - σ < (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ)) / Real.log (d : ℝ) := by
        rw [div_div]
        linarith
      have h2 := (lt_div_iff₀ hlog_pos).mp h1
      rw [neg_div]
      linarith
    have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr_nn hr_lt
    refine summable_of_sum_le (c := (d : ℝ) ^ σ * ∑' m : ℕ, r ^ m)
      (fun _ ↦ by positivity) fun u ↦ ?_
    let M : ℕ := (u.sup (fun a ↦ Nat.GAdic.len g a.1)).succ
    let B : ℕ → Finset ℕ := fun m ↦
      (Nat.GAdic.block g m).filter (· ∈ boundedMissingDigitSet g U lam)
    have hsub_u : u.image Subtype.val ⊆ (Finset.Ico 1 M).biUnion B := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, ha_u, rfl⟩
      have ha_pos : 0 < a.1 := a.2.1
      have hlen_pos : 1 ≤ Nat.GAdic.len g a.1 := hg.len_pos_iff.mpr ha_pos
      have hlen_lt : Nat.GAdic.len g a.1 < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : boundedMissingDigitSet g U lam ↦
          Nat.GAdic.len g x.1) ha_u)
      exact Finset.mem_biUnion.mpr ⟨Nat.GAdic.len g a.1, Finset.mem_Ico.mpr ⟨hlen_pos, hlen_lt⟩,
        Finset.mem_filter.mpr ⟨hg.mem_block_len ha_pos, a.2⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 M) : Set ℕ) B := by
      intro m₁ hm₁ m₂ hm₂ hne
      rw [Finset.coe_Ico, Set.mem_Ico] at hm₁ hm₂
      refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
      rw [Finset.mem_filter, Nat.GAdic.mem_block_iff] at hn₁ hn₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : g m₁ ≤ g (m₂ - 1) := hg.1.monotone (by omega)
        omega
      · have hle : g m₂ ≤ g (m₁ - 1) := hg.1.monotone (by omega)
        omega
    have hsum_u : ∑ a ∈ u, (1 : ℝ) / (a : ℝ) ^ σ ≤
        ∑ m ∈ Finset.Ico 1 M, ∑ n ∈ B m, (1 : ℝ) / (n : ℝ) ^ σ := by
      calc
        ∑ a ∈ u, (1 : ℝ) / (a : ℝ) ^ σ
          = ∑ n ∈ u.image Subtype.val, (1 : ℝ) / (n : ℝ) ^ σ := by
            rw [Finset.sum_image]
            intro a₁ _ a₂ _ heq
            exact Subtype.ext heq
        _ ≤ ∑ n ∈ (Finset.Ico 1 M).biUnion B, (1 : ℝ) / (n : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ by positivity
        _ = ∑ m ∈ Finset.Ico 1 M, ∑ n ∈ B m, (1 : ℝ) / (n : ℝ) ^ σ :=
            Finset.sum_biUnion hdisj
    have hblock_term : ∀ m ∈ Finset.Ico 1 M,
        ∑ n ∈ B m, (1 : ℝ) / (n : ℝ) ^ σ ≤ (d : ℝ) ^ σ * r ^ m := by
      intro m hm_mem
      have hm : 0 < m := (Finset.mem_Ico.mp hm_mem).1
      have hgm1_pos : (0 : ℝ) < g (m - 1) := Nat.cast_pos.mpr (hg.pos (m - 1))
      have hterm_le : ∀ n ∈ B m, (1 : ℝ) / (n : ℝ) ^ σ ≤ (1 : ℝ) / (g (m - 1) : ℝ) ^ σ := by
        intro n hn
        rw [Finset.mem_filter, Nat.GAdic.mem_block_iff] at hn
        have hle : (g (m - 1) : ℝ) ≤ n := by exact_mod_cast hn.1.1
        gcongr
      calc
        ∑ n ∈ B m, (1 : ℝ) / (n : ℝ) ^ σ
          ≤ ∑ _n ∈ B m, (1 : ℝ) / (g (m - 1) : ℝ) ^ σ := Finset.sum_le_sum hterm_le
        _ = ((B m).card : ℝ) / (g (m - 1) : ℝ) ^ σ := by simp [div_eq_mul_inv]
        _ ≤ (Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) * (g m : ℝ)) /
              (g (m - 1) : ℝ) ^ σ := by
            gcongr
            exact card_boundedMissingDigitSet_inter_block_le hgd hU hlam0 hlam1 hm
        _ ≤ (Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) *
              ((d : ℝ) * (g (m - 1) : ℝ))) / (g (m - 1) : ℝ) ^ σ := by
            gcongr
            have hmul : g (m - 1) * Nat.GAdic.quotBase g (m - 1) = g m := by
              rw [hg.mul_quotBase (m - 1), Nat.sub_add_cancel hm]
            have hle_nat : g m ≤ d * g (m - 1) := by
              rw [← hmul, mul_comm]
              exact Nat.mul_le_mul_right _ (hgd.2 (m - 1))
            exact_mod_cast hle_nat
        _ = Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) *
              ((d : ℝ) * (g (m - 1) : ℝ) ^ (1 - σ)) := by
            rw [Real.rpow_sub hgm1_pos, Real.rpow_one]; ring
        _ ≤ Real.exp (-(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ))) *
              ((d : ℝ) * ((d : ℝ) ^ (m - 1)) ^ (1 - σ)) := by
            gcongr
            exact_mod_cast hgd.le_pow (m - 1)
        _ = (d : ℝ) ^ σ * r ^ m := by
            dsimp only [r]
            rw [mul_pow, ← Real.exp_nat_mul]
            have hpow1 : ((d : ℝ) ^ (m - 1)) ^ (1 - σ) = ((d : ℝ) ^ (1 - σ)) ^ (m - 1) := by
              rw [← Real.rpow_natCast ((d : ℝ) ^ (1 - σ)) (m - 1),
                ← Real.rpow_natCast (d : ℝ) (m - 1),
                ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le, mul_comm]
            have hpow2 : (d : ℝ) * ((d : ℝ) ^ (1 - σ)) ^ (m - 1) =
                (d : ℝ) ^ σ * ((d : ℝ) ^ (1 - σ)) ^ m := by
              have hsucc : (m - 1) + 1 = m := Nat.sub_add_cancel hm
              conv_rhs => rw [← hsucc, pow_succ]
              have hd1 : (d : ℝ) ^ σ * (d : ℝ) ^ (1 - σ) = d := by
                rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
              calc
                (d : ℝ) * ((d : ℝ) ^ (1 - σ)) ^ (m - 1)
                  = ((d : ℝ) ^ σ * (d : ℝ) ^ (1 - σ)) * ((d : ℝ) ^ (1 - σ)) ^ (m - 1) := by
                    rw [hd1]
                _ = (d : ℝ) ^ σ * (((d : ℝ) ^ (1 - σ)) ^ (m - 1) * (d : ℝ) ^ (1 - σ)) := by ring
            rw [hpow1, hpow2]
            have hmul_exp : -(1 - lam * (d : ℝ)) ^ 2 * (m : ℝ) / (2 * (d : ℝ)) =
                (m : ℝ) * (-(1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ))) := by ring
            rw [hmul_exp]
            ring
    calc
      ∑ a ∈ u, (1 : ℝ) / (a : ℝ) ^ σ
        ≤ ∑ m ∈ Finset.Ico 1 M, (d : ℝ) ^ σ * r ^ m := hsum_u.trans (Finset.sum_le_sum hblock_term)
      _ = (d : ℝ) ^ σ * ∑ m ∈ Finset.Ico 1 M, r ^ m := by rw [← Finset.mul_sum]
      _ ≤ (d : ℝ) ^ σ * ∑' m : ℕ, r ^ m := by
          gcongr
          exact hgeom.sum_le_tsum (Finset.Ico 1 M) fun m _ ↦ pow_nonneg hr_nn m

/-- **Sub-unit exponent convergence**: for a $\mathcal{G}$-adic sequence `g` with `d`-bounded
quotients, nonempty proper digit subsets `U i ⊂ [0, d_i)`, and `0 ≤ lam < 1 / d`, there exists
`σ < 1` such that `∑_{a ∈ A_{\mathcal{G},\mathcal{U}}^{(\lambda)}} 1 / a ^ σ` converges. -/
theorem boundedMissingDigitSet_exists_rpow_summable
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ)) :
    ∃ σ : ℝ, σ < 1 ∧
      Summable (fun a : boundedMissingDigitSet g U lam ↦ (1 : ℝ) / (a : ℝ) ^ σ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := hgd.two_le; omega)
  have hd_gt_one : (1 : ℝ) < d := by exact_mod_cast (by have := hgd.two_le; omega : 1 < d)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt_one
  have hlamd_lt : lam * (d : ℝ) < 1 := (lt_div_iff₀ hd_pos).mp hlam1
  have hnum_pos : 0 < (1 - lam * (d : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlamd_lt)
  have hden2_pos : (0 : ℝ) < 2 * (d : ℝ) * Real.log (d : ℝ) := by positivity
  have hden4_pos : (0 : ℝ) < 4 * (d : ℝ) * Real.log (d : ℝ) := by positivity
  let σ : ℝ := 1 - (1 - lam * (d : ℝ)) ^ 2 / (4 * (d : ℝ) * Real.log (d : ℝ))
  have hdiv4_pos : (0 : ℝ) < (1 - lam * (d : ℝ)) ^ 2 / (4 * (d : ℝ) * Real.log (d : ℝ)) :=
    _root_.div_pos hnum_pos hden4_pos
  have hσ_lt : σ < 1 := by dsimp only [σ]; linarith
  have hσ_gt : 1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) < σ := by
    dsimp only [σ]
    have hle : (1 - lam * (d : ℝ)) ^ 2 / (4 * (d : ℝ) * Real.log (d : ℝ)) <
        (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) :=
      div_lt_div_of_pos_left hnum_pos hden2_pos (by linarith)
    linarith
  exact ⟨σ, hσ_lt, boundedMissingDigitSet_rpow_summable_of_lt hgd hU hlam0 hlam1 hσ_gt⟩

/-- **Abscissa of absolute convergence bound**: the Dirichlet series of
`dirichletIndicator (boundedMissingDigitSet g U lam)` has abscissa of absolute convergence at most
`1 - (1 - lam * d) ^ 2 / (2 * d * Real.log d)`. -/
theorem abscissaOfAbsConv_boundedMissingDigitSet_le
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ)) :
    _root_.LSeries.abscissaOfAbsConv (dirichletIndicator (boundedMissingDigitSet g U lam)) ≤
      ((1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) : ℝ) : EReal) := by
  classical
  refine _root_.LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  have hsum_sub := boundedMissingDigitSet_rpow_summable_of_lt hgd hU hlam0 hlam1 hy
  have hsum_ind :
      Summable ((boundedMissingDigitSet g U lam).indicator fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ y) :=
    summable_subtype_iff_indicator.mp hsum_sub
  have hsum_complex :
      Summable fun n : ℕ ↦
        (((boundedMissingDigitSet g U lam).indicator
          fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ y) n : ℂ) :=
    Complex.summable_ofReal.mpr hsum_ind
  refine hsum_complex.congr fun n ↦ ?_
  by_cases hn : n ∈ boundedMissingDigitSet g U lam
  · have hn0 : n ≠ 0 := hn.1.ne'
    simp [hn, LSeries.term_of_ne_zero hn0, Complex.ofReal_cpow n.cast_nonneg]
  · simp [hn, LSeries.term_def]

/-- **Abscissa of ordinary convergence bound**: the Dirichlet series of
`dirichletIndicator (boundedMissingDigitSet g U lam)` has abscissa of convergence at most
`1 - (1 - lam * d) ^ 2 / (2 * d * Real.log d)`. -/
theorem abscissaOfConv_boundedMissingDigitSet_le
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {U : ℕ → Finset ℕ}
    (hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (d : ℝ)) :
    TauCeti.LSeries.abscissaOfConv (dirichletIndicator (boundedMissingDigitSet g U lam)) ≤
      ((1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) : ℝ) : EReal) := by
  rw [TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg
    fun n _ ↦ dirichletIndicator_nonneg _ n]
  exact abscissaOfAbsConv_boundedMissingDigitSet_le hgd hU hlam0 hlam1

end ConvergenceAndAbscissa

/-! ### Kempner's theorem and Lubeck–Ponomarenko theorem -/

section KempnerAndLP

private lemma singleton_ssubset_range_powSeq {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) (i : ℕ) :
    ({c} : Finset ℕ).Nonempty ∧
      ({c} : Finset ℕ) ⊂ Finset.range (Nat.GAdic.quotBase (Nat.GAdic.powSeq g) i) := by
  rw [Nat.GAdic.quotBase_powSeq hg i]
  refine ⟨Finset.singleton_nonempty c, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · simpa using hc
  · intro heq
    have hcard := congrArg Finset.card heq
    simp only [Finset.card_singleton, Finset.card_range] at hcard
    omega

/-- **Kempner's theorem for base `g ≥ 2`**: the harmonic series of positive integers omitting
digit `c < g` converges. -/
theorem kempner_summable {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) :
    Summable (fun a : kempnerSet g c ↦ (a : ℝ)⁻¹) := by
  have hg1 : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  have hden_pos : (0 : ℝ) < 2 * (g : ℝ) * Real.log (g : ℝ) := by positivity
  have hfrac_pos : (0 : ℝ) < 1 / (2 * (g : ℝ) * Real.log (g : ℝ)) :=
    _root_.div_pos zero_lt_one hden_pos
  have hbound : 1 - (1 - (0 : ℝ) * (g : ℝ)) ^ 2 / (2 * (g : ℝ) * Real.log (g : ℝ)) < 1 := by
    have h1 : (1 - (0 : ℝ) * (g : ℝ)) ^ 2 = 1 := by norm_num
    rw [h1]
    linarith
  have hg_pos : (0 : ℝ) < g := by linarith
  have hsum := boundedMissingDigitSet_rpow_summable_of_lt
    (Nat.GAdic.isBoundedQuotients_powSeq hg) (singleton_ssubset_range_powSeq hg hc)
    (le_rfl) (one_div_pos.mpr hg_pos) hbound
  have heq : kempnerSet g c = boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) 0 :=
    kempnerSet_eq_boundedMissingDigitSet_zero hg c
  let e : kempnerSet g c ≃ boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) 0 :=
    ⟨fun a ↦ ⟨a.1, heq ▸ a.2⟩, fun a ↦ ⟨a.1, heq.symm ▸ a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum' : Summable (fun a : boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) 0 ↦
      (a.1 : ℝ)⁻¹) :=
    hsum.congr fun a ↦ by simp [one_div]
  exact e.summable_iff.mpr hsum'

/-- **Kempner's 1914 theorem**: the sum of reciprocals of positive integers containing no decimal
digit `9` converges. -/
theorem kempner_decimal_nine_summable :
    Summable (fun a : kempnerSet 10 9 ↦ (a : ℝ)⁻¹) :=
  kempner_summable (by decide) (by decide)

/-- **Lubeck–Ponomarenko convergence (`0 ≤ lam < 1 / g`)**: the harmonic series of
`boundedFrequencySet g c lam` converges. -/
theorem boundedFrequency_summable_of_lt {g c : ℕ} (hg : 2 ≤ g) (hc : c < g)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / (g : ℝ)) :
    Summable (fun a : boundedFrequencySet g c lam ↦ (a : ℝ)⁻¹) := by
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
  have hg_gt_one : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
  have hlog_pos : 0 < Real.log (g : ℝ) := Real.log_pos hg_gt_one
  have hlamg_lt : lam * (g : ℝ) < 1 := (lt_div_iff₀ hg_pos).mp hlam1
  have hnum_pos : 0 < (1 - lam * (g : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlamg_lt)
  have hden_pos : (0 : ℝ) < 2 * (g : ℝ) * Real.log (g : ℝ) := by positivity
  have hfrac_pos : (0 : ℝ) < (1 - lam * (g : ℝ)) ^ 2 / (2 * (g : ℝ) * Real.log (g : ℝ)) :=
    _root_.div_pos hnum_pos hden_pos
  have hbound : 1 - (1 - lam * (g : ℝ)) ^ 2 / (2 * (g : ℝ) * Real.log (g : ℝ)) < 1 := by linarith
  have hsum := boundedMissingDigitSet_rpow_summable_of_lt
    (Nat.GAdic.isBoundedQuotients_powSeq hg) (singleton_ssubset_range_powSeq hg hc)
    hlam0 hlam1 hbound
  have heq : boundedFrequencySet g c lam =
      boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) lam :=
    boundedFrequencySet_eq_boundedMissingDigitSet hg c lam
  let e : boundedFrequencySet g c lam ≃
      boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) lam :=
    ⟨fun a ↦ ⟨a.1, heq ▸ a.2⟩, fun a ↦ ⟨a.1, heq.symm ▸ a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum' : Summable (fun a : boundedMissingDigitSet (Nat.GAdic.powSeq g) (fun _ ↦ {c}) lam ↦
      (a.1 : ℝ)⁻¹) :=
    hsum.congr fun a ↦ by simp [one_div]
  exact e.summable_iff.mpr hsum'

private lemma sum_count_digits_prefixFinset {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) (m : ℕ) :
    ∑ x ∈ Finset.range (g ^ m),
      ((Finset.range m).filter fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq g) x i = c).card =
      m * g ^ (m - 1) := by
  have hseq := Nat.GAdic.isSeq_powSeq hg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range m,
      (∑ x ∈ Finset.range (g ^ m),
        if Nat.GAdic.digit (Nat.GAdic.powSeq g) x i = c then 1 else 0) = g ^ (m - 1) := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    let S : ℕ → Finset ℕ := fun j ↦ if j = i then {c} else Finset.range g
    have hfilt :
        (Finset.range (g ^ m)).filter (fun x ↦ Nat.GAdic.digit (Nat.GAdic.powSeq g) x i = c) =
          (Nat.GAdic.prefixFinset (Nat.GAdic.powSeq g) m).filter
            fun x ↦ ∀ j < m, Nat.GAdic.digit (Nat.GAdic.powSeq g) x j ∈ S j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Nat.GAdic.mem_prefixFinset_iff,
        Nat.GAdic.powSeq_def]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro h j _
        by_cases hj : j = i
        · subst hj; simp [S, h]
        · simp only [S, hj, ↓reduceIte, Finset.mem_range]
          simpa [Nat.GAdic.quotBase_powSeq hg j] using hseq.digit_lt x j
      · intro h
        simpa [S] using h i hi_lt
    rw [← Finset.card_filter, hfilt, hseq.card_filter_prefixFinset_nat_eq m S]
    have hprod :
        (∏ j ∈ Finset.range m,
          (Finset.range (Nat.GAdic.quotBase (Nat.GAdic.powSeq g) j) ∩ S j).card) =
          ∏ j ∈ Finset.range m, (if j = i then 1 else g) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.GAdic.quotBase_powSeq hg j]
      by_cases hj : j = i
      · subst hj
        have hsub : ({c} : Finset ℕ) ⊆ Finset.range g := by simpa using hc
        simp [S, Finset.inter_eq_right.mpr hsub]
      · simp [S, hj]
    rw [hprod, ← Finset.mul_prod_erase (Finset.range m) (fun j ↦ if j = i then 1 else g) hi]
    simp only [↓reduceIte, one_mul]
    have hconst : (∏ j ∈ (Finset.range m).erase i, (if j = i then 1 else g)) =
        ∏ _j ∈ (Finset.range m).erase i, g := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma sum_Icc_inv_le_of_disjoint_blocks {A : Set ℕ} (hs : Summable (fun a : A ↦ (a : ℝ)⁻¹))
    (B : ℕ → Finset ℕ) (hB_sub : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ B k, n ∈ A)
    (hB_disj : ∀ k₁ : ℕ, 1 ≤ k₁ → ∀ k₂ : ℕ, 1 ≤ k₂ → k₁ ≠ k₂ → Disjoint (B k₁) (B k₂)) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ B k, (n : ℝ)⁻¹ ≤ ∑' a : A, (a : ℝ)⁻¹ := by
  classical
  let s : Finset ℕ := (Finset.Icc 1 K).biUnion B
  let u : Finset A := s.subtype (· ∈ A)
  have hu_le : ∑ a ∈ u, (a : ℝ)⁻¹ ≤ ∑' a : A, (a : ℝ)⁻¹ :=
    hs.sum_le_tsum u fun _ _ ↦ by positivity
  have hs_sub : ∀ n ∈ s, n ∈ A := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨k, hk, hnk⟩
    exact hB_sub k (Finset.mem_Icc.mp hk).1 n hnk
  have hu_eq : ∑ a ∈ u, (a : ℝ)⁻¹ = ∑ n ∈ s, (n : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun a _ ↦ (a : ℕ)) (fun a ha ↦ Finset.mem_subtype.mp ha)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun n hn ↦ ⟨⟨n, hs_sub n hn⟩, ?_, rfl⟩)
      (fun _ _ ↦ rfl)
    simpa [u] using hn
  have hs_eq : ∑ n ∈ s, (n : ℝ)⁻¹ = ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ B k, (n : ℝ)⁻¹ :=
    Finset.sum_biUnion fun k₁ hk₁ k₂ hk₂ hne ↦
      hB_disj k₁ (Finset.mem_Icc.mp hk₁).1 k₂ (Finset.mem_Icc.mp hk₂).1 hne
  linarith

private lemma sum_range_one_div_succ (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), (1 / ((i : ℝ) + 1)) =
      1 + ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih]
    push_cast
    ring

private lemma disjoint_of_bounds {B : ℕ → Finset ℕ} {lo hi : ℕ → ℕ}
    (hbd : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ B k, lo k ≤ n ∧ n < hi k)
    (hmono : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → k₁ < k₂ → hi k₁ ≤ lo k₂) :
    ∀ k₁ : ℕ, 1 ≤ k₁ → ∀ k₂ : ℕ, 1 ≤ k₂ → k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
  intro k₁ hk₁ k₂ hk₂ hne
  refine Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
  have h1 := hbd k₁ hk₁ n hn₁
  have h2 := hbd k₂ hk₂ n hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono k₁ k₂ hk₁ hk₂ hlt; omega
  · have := hmono k₂ k₁ hk₂ hk₁ hgt; omega

private lemma block_image_boundedFrequency_mem {g c b : ℕ} (hg : 2 ≤ g) (hb_pos : 0 < b)
    (hb_lt : b < g) (hb_ne : b ≠ c) {lam : ℝ} (hlam : 1 / (g : ℝ) ≤ lam) (k : ℕ) (hk : 1 ≤ k) :
    let f : ℕ → ℕ → ℕ := fun m x ↦
      ((Finset.range m).filter fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq g) x i = c).card
    ∀ n ∈ ((Finset.range (g ^ (g * k))).filter fun x ↦ f (g * k) x ≤ k).image
        (· + b * g ^ (g * k)),
      n ∈ boundedFrequencySet g c lam := by
  intro f n hn
  have hseq := Nat.GAdic.isSeq_powSeq hg
  rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
  rw [Finset.mem_filter, Finset.mem_range] at hx
  let m : ℕ := g * k
  have hgm_pos : 0 < g ^ m := pow_pos (by omega) m
  have hn_ge : g ^ m ≤ x + b * g ^ m := by
    have : 1 * g ^ m ≤ b * g ^ m := Nat.mul_le_mul_right _ hb_pos
    omega
  have hn_lt : x + b * g ^ m < g ^ (m + 1) := by
    calc
      x + b * g ^ m < g ^ m + b * g ^ m := Nat.add_lt_add_right hx.1 _
      _ = (b + 1) * g ^ m := by ring
      _ ≤ g * g ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_lt)
      _ = g ^ (m + 1) := by rw [pow_succ']
  have hdig_lt : ∀ i < m, Nat.GAdic.digit (Nat.GAdic.powSeq g) (x + b * g ^ m) i =
      Nat.GAdic.digit (Nat.GAdic.powSeq g) x i := fun i hi ↦ by
    simpa [Nat.GAdic.powSeq_def] using hseq.digit_add_mul hi x b
  have hdig_top : Nat.GAdic.digit (Nat.GAdic.powSeq g) (x + b * g ^ m) m = b := by
    rw [Nat.GAdic.digit_def, Nat.GAdic.powSeq_def, Nat.GAdic.quotBase_powSeq hg m,
      Nat.add_mul_div_right _ _ hgm_pos, Nat.div_eq_of_lt hx.1, zero_add, Nat.mod_eq_of_lt hb_lt]
  have hcount_eq :
      ((Finset.range (m + 1)).filter fun i ↦
        Nat.GAdic.digit (Nat.GAdic.powSeq g) (x + b * g ^ m) i = c).card = f m x := by
    rw [Finset.card_filter, Finset.sum_range_succ, hdig_top, ite_eq_right hb_ne, add_zero,
      ← Finset.card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by
      rw [hdig_lt i (Finset.mem_range.mp hi)])
  refine mem_boundedFrequencySet_iff.mpr
    ⟨lt_of_lt_of_le hgm_pos hn_ge, m + 1, Nat.succ_pos m, ?_, ?_⟩
  · exact ⟨by simpa using hn_ge, Nat.le_sub_one_of_lt hn_lt⟩
  · rw [hcount_eq]
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    calc
      (f m x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hx.2
      _ = (1 / (g : ℝ)) * (m : ℝ) := by
        dsimp only [m]; push_cast; field_simp [hg_pos.ne']
      _ ≤ (1 / (g : ℝ)) * ((m + 1 : ℕ) : ℝ) := by gcongr; exact_mod_cast Nat.le_succ m
      _ ≤ lam * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)

private lemma not_summable_boundedFrequency_of_three_le_or_zero {g c : ℕ} (hg : 2 ≤ g) (hc : c < g)
    (hcase : 3 ≤ g ∨ c = 0) {lam : ℝ} (hlam : 1 / (g : ℝ) ≤ lam) :
    ¬ Summable (fun a : boundedFrequencySet g c lam ↦ (a : ℝ)⁻¹) := by
  classical
  intro hs
  obtain ⟨b, hb_pos, hb_lt, hb_ne⟩ : ∃ b : ℕ, 0 < b ∧ b < g ∧ b ≠ c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨1, one_pos, by omega, by omega⟩
    · have hg3 : 3 ≤ g := hcase.resolve_right hc0
      by_cases hc1 : c = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, one_pos, by omega, fun h ↦ hc1 h.symm⟩
  let f : ℕ → ℕ → ℕ := fun m x ↦
    ((Finset.range m).filter fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq g) x i = c).card
  let B : ℕ → Finset ℕ := fun k ↦
    ((Finset.range (g ^ (g * k))).filter fun x ↦ f (g * k) x ≤ k).image (· + b * g ^ (g * k))
  have hB_mem : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ B k, n ∈ boundedFrequencySet g c lam :=
    block_image_boundedFrequency_mem hg hb_pos hb_lt hb_ne hlam
  have hB_card : ∀ k : ℕ, 1 ≤ k → (g ^ (g * k) : ℝ) / ((k : ℝ) + 1) ≤ ((B k).card : ℝ) := by
    intro k hk
    let m : ℕ := g * k
    have hm_pos : 0 < m := Nat.mul_pos (by omega) hk
    let S_good := (Finset.range (g ^ m)).filter (fun x ↦ f m x ≤ k)
    let S_bad := (Finset.range (g ^ m)).filter (fun x ↦ ¬ f m x ≤ k)
    have hsum_part : S_good.card + S_bad.card = g ^ m := by
      dsimp only [S_good, S_bad]
      simpa [Finset.card_range] using Finset.card_filter_add_card_filter_not
        (s := Finset.range (g ^ m)) (p := fun x ↦ f m x ≤ k)
    have hbad_le : (k + 1) * S_bad.card ≤ k * g ^ m := by
      have hterm : ∀ x ∈ S_bad, k + 1 ≤ f m x := fun x hx ↦ by
        have := (Finset.mem_filter.mp hx).2; omega
      calc
        (k + 1) * S_bad.card = ∑ _x ∈ S_bad, (k + 1) := by simp [mul_comm]
        _ ≤ ∑ x ∈ S_bad, f m x := Finset.sum_le_sum hterm
        _ ≤ ∑ x ∈ Finset.range (g ^ m), f m x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = m * g ^ (m - 1) := sum_count_digits_prefixFinset hg hc m
        _ = k * (g * g ^ (m - 1)) := by dsimp only [m]; ring
        _ = k * g ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    have hbad_le_good : S_bad.card ≤ k * S_good.card := by
      rw [← hsum_part] at hbad_le; nlinarith
    have hgm_le : g ^ m ≤ (k + 1) * S_good.card := by
      calc
        g ^ m = S_good.card + S_bad.card := hsum_part.symm
        _ ≤ S_good.card + k * S_good.card := Nat.add_le_add_left hbad_le_good _
        _ = (k + 1) * S_good.card := by ring
    have hB_eq : (B k).card = S_good.card :=
      Finset.card_image_of_injective S_good (add_left_injective (b * g ^ m))
    rw [hB_eq, div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using hgm_le : g ^ m ≤ S_good.card * (k + 1))
  have hB_sum : ∀ k : ℕ, 1 ≤ k → 1 / ((g : ℝ) * ((k : ℝ) + 1)) ≤ ∑ n ∈ B k, (n : ℝ)⁻¹ := by
    intro k hk
    let m : ℕ := g * k
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    have hgm_pos_r : (0 : ℝ) < g ^ m := by positivity
    have hterm : ∀ n ∈ B k, 1 / ((g : ℝ) * (g ^ m : ℝ)) ≤ (n : ℝ)⁻¹ := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hx
      have hgm_pos : 0 < g ^ m := pow_pos (by omega) m
      have hn_pos : (0 : ℝ) < ((x + b * g ^ m : ℕ) : ℝ) := by
        exact_mod_cast (by positivity : 0 < x + b * g ^ m)
      have hn_le : x + b * g ^ m ≤ g * g ^ m := by
        calc
          x + b * g ^ m ≤ g ^ m + b * g ^ m := Nat.add_le_add_right hx.1.le _
          _ = (b + 1) * g ^ m := by ring
          _ ≤ g * g ^ m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_lt)
      rw [one_div, inv_le_inv₀ (by positivity) hn_pos]
      exact_mod_cast hn_le
    calc
      1 / ((g : ℝ) * ((k : ℝ) + 1))
        = ((g ^ m : ℝ) / ((k : ℝ) + 1)) * (1 / ((g : ℝ) * (g ^ m : ℝ))) := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          field_simp [hg_pos.ne', hgm_pos_r.ne', hk1.ne']
      _ ≤ ((B k).card : ℝ) * (1 / ((g : ℝ) * (g ^ m : ℝ))) := by gcongr; exact hB_card k hk
      _ = ∑ _n ∈ B k, 1 / ((g : ℝ) * (g ^ m : ℝ)) := by simp
      _ ≤ ∑ n ∈ B k, (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
  have hB_disj : ∀ k₁ : ℕ, 1 ≤ k₁ → ∀ k₂ : ℕ, 1 ≤ k₂ → k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    refine disjoint_of_bounds (lo := fun k ↦ g ^ (g * k)) (hi := fun k ↦ g ^ (g * k + 1))
      (fun k _ n hn ↦ ?_) (fun k₁ k₂ _ _ hlt ↦ Nat.pow_le_pow_right (by omega) (by nlinarith))
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨by have : 1 * g ^ (g * k) ≤ b * g ^ (g * k) := Nat.mul_le_mul_right _ hb_pos; omega, ?_⟩
    calc
      x + b * g ^ (g * k) < g ^ (g * k) + b * g ^ (g * k) := Nat.add_lt_add_right hx.1 _
      _ = (b + 1) * g ^ (g * k) := by ring
      _ ≤ g * g ^ (g * k) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_lt)
      _ = g ^ (g * k + 1) := by rw [pow_succ']
  let C : ℝ := ∑' a : boundedFrequencySet g c lam, (a : ℝ)⁻¹
  have hharm_le : ∀ K : ℕ, ∑ i ∈ Finset.range (K + 1), (1 / ((i : ℝ) + 1)) ≤ 1 + (g : ℝ) * C := by
    intro K
    have hsub := sum_Icc_inv_le_of_disjoint_blocks hs B hB_mem hB_disj K
    have hsum_k :
        (1 / (g : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) ≤ C := by
      calc
        (1 / (g : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1))
          = ∑ k ∈ Finset.Icc 1 K, 1 / ((g : ℝ) * ((k : ℝ) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [one_div, one_div, ← mul_inv]
            ring
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ B k, (n : ℝ)⁻¹ :=
            Finset.sum_le_sum fun k hk ↦ hB_sum k (Finset.mem_Icc.mp hk).1
        _ ≤ C := hsub
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    have hIcc_le : ∑ k ∈ Finset.Icc 1 K, (1 / ((k : ℝ) + 1)) ≤ (g : ℝ) * C := by
      have := mul_le_mul_of_nonneg_left hsum_k hg_pos.le
      simpa [mul_assoc, hg_pos.ne'] using this
    rw [sum_range_one_div_succ]
    linarith
  have htend := Filter.tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    (2 + (g : ℝ) * C)
  rcases htend with ⟨N, hN⟩
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 := hharm_le N
  linarith

private lemma binary_flip_invol {m x : ℕ} (hx : x < 2 ^ m) :
    let flip := Nat.GAdic.evalPrefix (Nat.GAdic.powSeq 2) m
      (fun i ↦ 1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i)
    flip < 2 ^ m ∧
      ((Finset.range m).filter fun i ↦
        Nat.GAdic.digit (Nat.GAdic.powSeq 2) flip i = 1).card =
        m - ((Finset.range m).filter fun i ↦
          Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i = 1).card ∧
      Nat.GAdic.evalPrefix (Nat.GAdic.powSeq 2) m
        (fun i ↦ 1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) flip i) = x := by
  have hseq := Nat.GAdic.isSeq_powSeq (by decide : 2 ≤ 2)
  let flip := Nat.GAdic.evalPrefix (Nat.GAdic.powSeq 2) m
    (fun i ↦ 1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i)
  have hlt : flip < 2 ^ m := by
    simpa [Nat.GAdic.powSeq_def] using hseq.evalPrefix_lt m fun i _ ↦ by
      rw [Nat.GAdic.quotBase_powSeq (by decide) i]; omega
  have hdig : ∀ i < m, Nat.GAdic.digit (Nat.GAdic.powSeq 2) flip i =
      1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i := fun i hi ↦
    hseq.digit_evalPrefix (fun j _ ↦ by rw [Nat.GAdic.quotBase_powSeq (by decide) j]; omega) hi
  have hcompl :
      (Finset.range m).filter (fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq 2) flip i = 1) =
        (Finset.range m).filter (fun i ↦ ¬ Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hi ↦ ?_
    rw [hdig i hi]
    have hlt2 := hseq.digit_lt x i
    rw [Nat.GAdic.quotBase_powSeq (by decide) i] at hlt2
    omega
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range m)
    (p := fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i = 1)
  rw [Finset.card_range] at hsum
  have hinv : Nat.GAdic.evalPrefix (Nat.GAdic.powSeq 2) m
      (fun i ↦ 1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) flip i) = x := by
    refine hseq.eq_of_forall_digit_eq_of_lt
      (hseq.evalPrefix_lt m fun i _ ↦ by rw [Nat.GAdic.quotBase_powSeq (by decide) i]; omega)
      (by simpa [Nat.GAdic.powSeq_def] using hx) fun i hi ↦ ?_
    rw [hseq.digit_evalPrefix (fun j _ ↦ by
      rw [Nat.GAdic.quotBase_powSeq (by decide) j]; omega) hi, hdig i hi]
    have hlt2 := hseq.digit_lt x i
    rw [Nat.GAdic.quotBase_powSeq (by decide) i] at hlt2
    omega
  exact ⟨hlt, by rw [hcompl]; omega, hinv⟩

private lemma not_summable_boundedFrequency_two_one {lam : ℝ} (hlam : (1 / 2 : ℝ) ≤ lam) :
    ¬ Summable (fun a : boundedFrequencySet 2 1 lam ↦ (a : ℝ)⁻¹) := by
  classical
  intro hs
  have hseq := Nat.GAdic.isSeq_powSeq (by decide : 2 ≤ 2)
  let f : ℕ → ℕ → ℕ := fun m x ↦
    ((Finset.range m).filter fun i ↦ Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i = 1).card
  let flip : ℕ → ℕ → ℕ := fun m x ↦
    Nat.GAdic.evalPrefix (Nat.GAdic.powSeq 2) m
      (fun i ↦ 1 - Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i)
  let B : ℕ → Finset ℕ := fun k ↦
    ((Finset.range (2 ^ (2 * k - 1))).filter fun x ↦ f (2 * k - 1) x ≤ k - 1).image
      (· + 2 ^ (2 * k - 1))
  have hB_mem : ∀ k : ℕ, 1 ≤ k → ∀ n ∈ B k, n ∈ boundedFrequencySet 2 1 lam := by
    intro k hk n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hx
    let m : ℕ := 2 * k - 1
    have hx' : x < 2 ^ m := hx.1
    have hm1 : m + 1 = 2 * k := by dsimp only [m]; omega
    have h2m_pos : 0 < 2 ^ m := pow_pos (by decide) m
    have hn_lt : x + 2 ^ m < 2 ^ (2 * k) := by rw [← hm1, pow_succ']; omega
    have hdig_lt : ∀ i < m, Nat.GAdic.digit (Nat.GAdic.powSeq 2) (x + 2 ^ m) i =
        Nat.GAdic.digit (Nat.GAdic.powSeq 2) x i := fun i hi ↦ by
      simpa [Nat.GAdic.powSeq_def] using hseq.digit_add_mul hi x 1
    have hdig_top : Nat.GAdic.digit (Nat.GAdic.powSeq 2) (x + 2 ^ m) m = 1 := by
      rw [Nat.GAdic.digit_def, Nat.GAdic.powSeq_def, Nat.GAdic.quotBase_powSeq (by decide) m]
      rw [show x + 2 ^ m = x + 1 * 2 ^ m by ring, Nat.add_mul_div_right _ _ h2m_pos,
        Nat.div_eq_of_lt hx', zero_add]
    have hcount_eq :
        ((Finset.range (2 * k)).filter fun i ↦
          Nat.GAdic.digit (Nat.GAdic.powSeq 2) (x + 2 ^ m) i = 1).card = f m x + 1 := by
      rw [← hm1, Finset.card_filter, Finset.sum_range_succ, hdig_top, ite_eq_left rfl,
        ← Finset.card_filter]
      congr 1
      exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by
        rw [hdig_lt i (Finset.mem_range.mp hi)])
    refine mem_boundedFrequencySet_iff.mpr ⟨Nat.add_pos_right x h2m_pos, 2 * k, by omega, ?_, ?_⟩
    · refine ⟨Nat.le_add_left _ _, Nat.le_sub_one_of_lt hn_lt⟩
    · rw [hcount_eq]
      have hcnt_le : f m x + 1 ≤ k := by have := hx.2; dsimp only [m]; omega
      calc
        ((f m x + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcnt_le
        _ = (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) := by push_cast; ring
        _ ≤ lam * ((2 * k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)
  have hB_sum : ∀ k : ℕ, 1 ≤ k → (1 / 4 : ℝ) ≤ ∑ n ∈ B k, (n : ℝ)⁻¹ := by
    intro k hk
    let m : ℕ := 2 * k - 1
    let S_good := (Finset.range (2 ^ m)).filter (fun x ↦ f m x ≤ k - 1)
    let S_bad := (Finset.range (2 ^ m)).filter (fun x ↦ ¬ f m x ≤ k - 1)
    have hbad_le_good : S_bad.card ≤ S_good.card := by
      refine Finset.card_le_card_of_injOn (flip m) ?_ ?_
      · intro x hx
        rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hx ⊢
        have hfl := binary_flip_invol hx.1
        refine ⟨hfl.1, ?_⟩
        dsimp only [f, flip] at *
        rw [hfl.2.1]
        dsimp only [m] at *
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hx₁ hx₂
        have h1 := (binary_flip_invol hx₁.1).2.2
        have h2 := (binary_flip_invol hx₂.1).2.2
        change flip m (flip m x₁) = x₁ at h1
        change flip m (flip m x₂) = x₂ at h2
        rw [heq] at h1
        exact h1.symm.trans h2
    have hsum_part : S_good.card + S_bad.card = 2 ^ m := by
      dsimp only [S_good, S_bad]
      simpa [Finset.card_range] using Finset.card_filter_add_card_filter_not
        (s := Finset.range (2 ^ m)) (p := fun x ↦ f m x ≤ k - 1)
    have h2m_split : 2 ^ m = 2 * 2 ^ (2 * k - 2) := by
      have : m = (2 * k - 2) + 1 := by dsimp only [m]; omega
      rw [this, pow_succ']
    rw [h2m_split] at hsum_part
    have hgood_ge : 2 ^ (2 * k - 2) ≤ S_good.card := by omega
    have hB_eq : (B k).card = S_good.card :=
      Finset.card_image_of_injective S_good (add_left_injective (2 ^ m))
    have hterm : ∀ n ∈ B k, ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hx
      have hx' : x < 2 ^ m := hx.1
      have hn_pos : (0 : ℝ) < ((x + 2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (by positivity : 0 < x + 2 ^ m)
      have hn_le : x + 2 ^ m ≤ 2 ^ (2 * k) := by
        have hm1 : m + 1 = 2 * k := by dsimp only [m]; omega
        rw [← hm1, pow_succ']
        omega
      rw [inv_le_inv₀ (by positivity) hn_pos]
      exact_mod_cast hn_le
    calc
      (1 / 4 : ℝ) = ((2 ^ (2 * k - 2) : ℕ) : ℝ) * ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ := by
        have h2k : 2 * k = (2 * k - 2) + 2 := by omega
        rw [h2k, pow_add]
        push_cast
        have hp : (2 : ℝ) ^ (2 * k - 2) ≠ 0 := by positivity
        field_simp [hp]
      _ ≤ ((B k).card : ℝ) * ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ := by
        gcongr; rw [hB_eq]; exact_mod_cast hgood_ge
      _ = ∑ _n ∈ B k, ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ := by simp
      _ ≤ ∑ n ∈ B k, (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
  have hB_disj : ∀ k₁ : ℕ, 1 ≤ k₁ → ∀ k₂ : ℕ, 1 ≤ k₂ → k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    refine disjoint_of_bounds (lo := fun k ↦ 2 ^ (2 * k - 1)) (hi := fun k ↦ 2 ^ (2 * k))
      (fun k hk n hn ↦ ?_) (fun k₁ k₂ _ hk₂ hlt ↦ Nat.pow_le_pow_right (by decide) (by omega))
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hx
    have hm1 : 2 * k = (2 * k - 1) + 1 := by omega
    have hpow2 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by conv_lhs => rw [hm1, pow_succ']
    rw [hpow2]
    exact ⟨Nat.le_add_left _ _, by omega⟩
  let C : ℝ := ∑' a : boundedFrequencySet 2 1 lam, (a : ℝ)⁻¹
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C)
  have hsub := sum_Icc_inv_le_of_disjoint_blocks hs B hB_mem hB_disj K
  have hlow : (K : ℝ) * (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ B k, (n : ℝ)⁻¹ := by
    calc
      (K : ℝ) * (1 / 4 : ℝ) = ∑ _k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ B k, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum fun k hk ↦ hB_sum k (Finset.mem_Icc.mp hk).1
  linarith

/-- **Lubeck–Ponomarenko divergence (`1 / g ≤ lam`)**: the harmonic series of
`boundedFrequencySet g c lam` diverges. -/
theorem boundedFrequency_not_summable_of_ge {g c : ℕ} (hg : 2 ≤ g) (hc : c < g)
    {lam : ℝ} (hlam : 1 / (g : ℝ) ≤ lam) :
    ¬ Summable (fun a : boundedFrequencySet g c lam ↦ (a : ℝ)⁻¹) := by
  rcases eq_or_ne g 2 with rfl | hg2
  · rcases eq_or_ne c 0 with rfl | hc0
    · exact not_summable_boundedFrequency_of_three_le_or_zero hg hc (Or.inr rfl) hlam
    · have hc1 : c = 1 := by omega
      subst hc1
      exact not_summable_boundedFrequency_two_one (by norm_num at hlam ⊢; exact hlam)
  · exact not_summable_boundedFrequency_of_three_le_or_zero hg hc (Or.inl (by omega)) hlam

/-- **Base-`g` Lubeck–Ponomarenko dichotomy**: for `2 ≤ g`, `c < g`, and `0 ≤ lam`,
`∑_{a ∈ A_{g,c}^{(\lambda)}} 1 / a` converges when `lam < 1 / g` and diverges when
`1 / g ≤ lam`. -/
theorem lubeckPonomarenko_base {g c : ℕ} (hg : 2 ≤ g) (hc : c < g) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam < 1 / (g : ℝ) → Summable (fun a : boundedFrequencySet g c lam ↦ (a : ℝ)⁻¹)) ∧
      (1 / (g : ℝ) ≤ lam → ¬ Summable (fun a : boundedFrequencySet g c lam ↦ (a : ℝ)⁻¹)) :=
  ⟨fun hlt ↦ boundedFrequency_summable_of_lt hg hc hlam hlt,
    fun hge ↦ boundedFrequency_not_summable_of_ge hg hc hge⟩

/-- **Decimal Lubeck–Ponomarenko dichotomy**: for all `0 ≤ lam`,
`∑_{a ∈ A_{10,9}^{(\lambda)}} 1 / a` converges when `lam < 1 / 10` and diverges when
`1 / 10 ≤ lam`. -/
theorem lubeckPonomarenko_decimal {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam < (1 / 10 : ℝ) → Summable (fun a : boundedFrequencySet 10 9 lam ↦ (a : ℝ)⁻¹)) ∧
      ((1 / 10 : ℝ) ≤ lam → ¬ Summable (fun a : boundedFrequencySet 10 9 lam ↦ (a : ℝ)⁻¹)) := by
  simpa using lubeckPonomarenko_base (g := 10) (c := 9) (by decide) (by decide) hlam

end KempnerAndLP

/-! ### Joint non-vacuity witness -/

section Witness

/-- **Joint non-vacuity witness**: on the non-constant mixed-radix sequence
`Nat.GAdic.alternatingSeq` with `d = 3`, `U _ = {0}`, and `lam = 1 / 6`, every bounded-quotient
missing-digit hypothesis holds, `boundedMissingDigitSet` contains arbitrarily large elements,
the power series converges at some `σ < 1`, and both abscissae satisfy the Dirichlet abscissa
upper bound. -/
theorem exists_joint_gAdic_missingDigits_witness :
    ∃ (g : ℕ → ℕ) (d : ℕ) (U : ℕ → Finset ℕ) (lam : ℝ),
      g = Nat.GAdic.alternatingSeq ∧
      d = 3 ∧
      (∀ i, U i = {0}) ∧
      lam = 1 / 6 ∧
      Nat.GAdic.IsBoundedQuotients g d ∧
      (∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i)) ∧
      0 ≤ lam ∧ lam < 1 / (d : ℝ) ∧
      (∀ N : ℕ, ∃ n ∈ boundedMissingDigitSet g U lam, N ≤ n) ∧
      (∃ σ : ℝ, σ < 1 ∧
        Summable (fun a : boundedMissingDigitSet g U lam ↦ (1 : ℝ) / (a : ℝ) ^ σ)) ∧
      TauCeti.LSeries.abscissaOfConv (dirichletIndicator (boundedMissingDigitSet g U lam)) ≤
        ((1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) : ℝ) : EReal) ∧
      _root_.LSeries.abscissaOfAbsConv (dirichletIndicator (boundedMissingDigitSet g U lam)) ≤
        ((1 - (1 - lam * (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.log (d : ℝ)) : ℝ) : EReal) := by
  let g : ℕ → ℕ := Nat.GAdic.alternatingSeq
  let d : ℕ := 3
  let U : ℕ → Finset ℕ := fun _ ↦ {0}
  let lam : ℝ := 1 / 6
  have hgd : Nat.GAdic.IsBoundedQuotients g d := Nat.GAdic.isBoundedQuotients_alternatingSeq
  have hg : Nat.GAdic.IsSeq g := hgd.1
  have hU : ∀ i, (U i).Nonempty ∧ U i ⊂ Finset.range (Nat.GAdic.quotBase g i) := by
    intro i
    have hqb := hg.two_le_quotBase i
    refine ⟨Finset.singleton_nonempty 0, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · simp only [U, Finset.singleton_subset_iff, Finset.mem_range]
      omega
    · intro heq
      have hcard := congrArg Finset.card heq
      simp only [U, Finset.card_singleton, Finset.card_range] at hcard
      omega
  have hlam0 : 0 ≤ lam := by norm_num [lam]
  have hlam1 : lam < 1 / (d : ℝ) := by norm_num [lam, d]
  have hlarge : ∀ N : ℕ, ∃ n ∈ boundedMissingDigitSet g U lam, N ≤ n := by
    intro N
    let k : ℕ := N + 1
    let n : ℕ := Nat.GAdic.evalPrefix g k (fun _ ↦ 1)
    have hbd : ∀ i < k, (1 : ℕ) < Nat.GAdic.quotBase g i := fun i _ ↦ hg.two_le_quotBase i
    have hn_lt : n < g k := hg.evalPrefix_lt k hbd
    have hn_ge : g (k - 1) ≤ n := by
      have hkpos : k - 1 < k := Nat.sub_lt (Nat.succ_pos N) one_pos
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr hkpos
      have hsingle := Finset.single_le_sum (f := fun i ↦ 1 * g i) (fun _ _ ↦ Nat.zero_le _) hmem
      simpa [n, Nat.GAdic.evalPrefix_def] using hsingle
    have hn_blk : n ∈ Nat.GAdic.block g k := Nat.GAdic.mem_block_iff.mpr ⟨hn_ge, hn_lt⟩
    have hn_mem : n ∈ boundedMissingDigitSet g U lam := by
      rw [mem_boundedMissingDigitSet_of_mem_block hg hn_blk]
      have hfilt_empty :
          (Finset.range k).filter (fun i ↦ Nat.GAdic.digit g n i ∈ U i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        rw [hg.digit_evalPrefix hbd (Finset.mem_range.mp hi)]
        simp [U]
      rw [hfilt_empty, Finset.card_empty]
      simpa using mul_nonneg hlam0 (Nat.cast_nonneg k)
    have hn_ge_N : N ≤ n := by
      have h2 : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      have hpow : 2 ^ N ≤ g N := hg.two_pow_le N
      have hN_eq : k - 1 = N := by omega
      rw [hN_eq] at hn_ge
      omega
    exact ⟨n, hn_mem, hn_ge_N⟩
  exact ⟨g, d, U, lam, rfl, rfl, fun _ ↦ rfl, rfl, hgd, hU, hlam0, hlam1, hlarge,
    boundedMissingDigitSet_exists_rpow_summable hgd hU hlam0 hlam1,
    abscissaOfConv_boundedMissingDigitSet_le hgd hU hlam0 hlam1,
    abscissaOfAbsConv_boundedMissingDigitSet_le hgd hU hlam0 hlam1⟩

end Witness

end Papers.arxiv_2010_06719
