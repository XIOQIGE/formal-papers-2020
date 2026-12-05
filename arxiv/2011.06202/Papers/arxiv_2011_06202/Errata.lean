module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs
public import Papers.arxiv_2011_06202.ExtensionMechanism
public import Papers.arxiv_2011_06202.Samplers

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Refutation of Mechanism, Density, and Sampler Discrepancies (`arXiv:2011.06202v1`)

Standard-Lean-axiom counterexamples and disproofs for the median-definition, typical-set,
mechanism-cap, density-normalization, and inverse-CDF sampler discrepancies in Tzamos,
Vlatakis-Gkaragkounis, and Zadik (`arXiv:2011.06202v1`) (with sample-complexity and lower-bound
discrepancies in `ErrataBounds.lean`):

## Main declarations

- `Papers.arxiv_2011_06202.erratum_literal_left_median_n3`: counterexample to the literal
  1-based `⌊n / 2⌋` median index.
- `Papers.arxiv_2011_06202.erratum_paperTypicalSet_sensitivity_fails`,
  `Papers.arxiv_2011_06202.erratum_paperTypicalSet_sensitivity_fails_largeC`: tie-sensitivity
  counterexamples on `paperTypicalSet`.
- `Papers.arxiv_2011_06202.restrictedScoreLiteralCap`,
  `Papers.arxiv_2011_06202.restrictedScoreLiteralCap_def`,
  `Papers.arxiv_2011_06202.restrictedNormConstLiteralCap`,
  `Papers.arxiv_2011_06202.restrictedNormConstLiteralCap_def`,
  `Papers.arxiv_2011_06202.restrictedMechLiteralCap`,
  `Papers.arxiv_2011_06202.restrictedMechLiteralCap_def`,
  `Papers.arxiv_2011_06202.erratum_literal_cap_not_halfDP`,
  `Papers.arxiv_2011_06202.erratum_sensitivity_Lnr_threshold_fails`: disproof of `(ε / 2)`-DP
  for the literal `L * r * n` cap and counterexample to the `d_H(X, Y) ≤ L * n * r` threshold.
- `Papers.arxiv_2011_06202.erratum_well_posed_integral_gt_one`: refutation of `∫ G_X ≤ 1`.
- `Papers.arxiv_2011_06202.paperLiteralTruncExpInvCDF`,
  `Papers.arxiv_2011_06202.paperLiteralTruncExpInvCDF_def`,
  `Papers.arxiv_2011_06202.paperLiteralLaplaceCDF`,
  `Papers.arxiv_2011_06202.paperLiteralLaplaceCDF_def`,
  `Papers.arxiv_2011_06202.paperLiteralLaplaceInvCDF`,
  `Papers.arxiv_2011_06202.paperLiteralLaplaceInvCDF_def`,
  `Papers.arxiv_2011_06202.erratum_truncExp_invCDF_missing_parens`,
  `Papers.arxiv_2011_06202.erratum_laplace_cdf_extra_inv_sigma`,
  `Papers.arxiv_2011_06202.erratum_laplace_invCDF_wrong_sign`: refutations of the literal
  Appendix D inverse-CDF and Laplace CDF expressions.

## Source correspondence

- `\label{definition:median}` (`AppendixPreliminaries.tex:12`): `erratum_literal_left_median_n3`.
- `\label{equation:sensitivity-set-median}` (`MainStatistical.tex:29-35`):
  `erratum_paperTypicalSet_sensitivity_fails`, `erratum_paperTypicalSet_sensitivity_fails_largeC`.
- `\label{restricted}`, `\label{lemma:sensitivity-median}`, `\label{lem:restricted-DP}`
  (`MainStatistical.tex:38, 69`): `erratum_literal_cap_not_halfDP`,
  `erratum_sensitivity_Lnr_threshold_fails`.
- `\label{well_posed}` (`AppendixPreliminaries.tex:52, 127`): `erratum_well_posed_integral_gt_one`.
- `\label{sampler:Exponential}`, `\label{sampler:Laplace}` (`AppendixSampling.tex:60, 74, 75`):
  `erratum_truncExp_invCDF_missing_parens`, `erratum_laplace_cdf_extra_inv_sigma`,
  `erratum_laplace_invCDF_wrong_sign`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### 1. Literal 1-Based `⌊n / 2⌋` Median Index (`AppendixPreliminaries.tex:12`) -/

section LiteralLeftMedian

/-- Counterexample to the literal 1-based `⌊n / 2⌋` empirical left median definition in
`AppendixPreliminaries.tex:12`: on `![0, 10, 20]`, `paperLiteralLeftMedian` returns `0` whereas
`leftMedian` returns `10` (and for `n = 1`, `⌊1 / 2⌋ = 0` is not a valid 1-based index). -/
theorem erratum_literal_left_median_n3 :
    let x : Fin 3 → ℝ := ![0, 10, 20]
    paperLiteralLeftMedian (by omega) x = 0 ∧ leftMedian x = 10 := by
  intro x
  have hx0 : TauCeti.orderStatistic ⟨0, by omega⟩ x = 0 := le_antisymm
    ((TauCeti.orderStatistic_le_iff _ _ _).mpr
      (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [x]⟩⟩))
    (not_lt.mp fun h ↦ by
      rw [TauCeti.orderStatistic_lt_iff, show (Finset.univ.filter fun i : Fin 3 ↦ x i < 0) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by fin_cases i <;> norm_num [x]] at h
      simp at h)
  have hx1 : TauCeti.orderStatistic ⟨1, by omega⟩ x = 10 := le_antisymm
    ((TauCeti.orderStatistic_le_iff _ _ _).mpr <| Nat.lt_of_lt_of_le (by decide) <|
      Finset.card_le_card (s := {(0 : Fin 3), 1}) fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by norm_num [x]⟩)
    (not_lt.mp fun h ↦ by
      rw [TauCeti.orderStatistic_lt_iff] at h
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦ x i < 10) ⊆ {(0 : Fin 3)} := fun i hi ↦ by
        rw [Finset.mem_filter] at hi; fin_cases i <;> [simp; norm_num [x] at hi; norm_num [x] at hi]
      have hcard : (Finset.univ.filter fun i : Fin 3 ↦ x i < 10).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      dsimp only at h; omega)
  exact ⟨(paperLiteralLeftMedian_def (by omega) x).trans hx0, (leftMedian_def x).trans hx1⟩

end LiteralLeftMedian

/-! ### 2. Tie-Sensitivity Failure on `paperTypicalSet` (`MainStatistical.tex:29-35`) -/

section TwoStepHelpers

private lemma filter_lt_nat_card {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < a).card = a := by
  let e : Fin a ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : Finset.univ.map e = Finset.univ.filter fun i : Fin n ↦ i.1 < a := by
    ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, e]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma leftMedian_twoStep_lo {n a : ℕ} [NeZero n] (ha : a ≤ n) (hlt : (n - 1) / 2 < a)
    (X : Fin n → ℝ) {u v : ℝ} (huv : u ≤ v) (hX : ∀ i : Fin n, X i = if i.1 < a then u else v) :
    leftMedian X = u := by
  refine le_antisymm ?_ ?_
  · rw [leftMedian_le_iff]; refine lt_of_lt_of_le hlt ?_
    rw [← filter_lt_nat_card ha]; exact Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, by rw [hX i, ite_eq_left hi.2]⟩
  · rw [← not_lt, leftMedian_lt_iff, show (Finset.univ.filter fun i : Fin n ↦ X i < u) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by rw [hX i]; split_ifs <;> linarith]
    simp

private lemma orderStat_twoStep_hi {n a k : ℕ} (hk_lt : k < n) (hle_idx : a ≤ k)
    (X : Fin n → ℝ) {u v : ℝ} (huv : u < v) (hX : ∀ i : Fin n, X i = if i.1 < a then u else v) :
    TauCeti.orderStatistic ⟨k, hk_lt⟩ X = v := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff, Finset.filter_eq_self.mpr fun i _ ↦ by
        rw [hX i]; split_ifs <;> linarith, Finset.card_univ, Fintype.card_fin]; exact hk_lt
  · rw [← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
    have hsub : (Finset.univ.filter fun i : Fin n ↦ X i < v) ⊆
        Finset.univ.filter fun i : Fin n ↦ i.1 < a := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn; rw [hX i, ite_eq_right hn] at hi; exact lt_irrefl v hi.2
    exact (Finset.card_le_card hsub).trans
      (by rw [filter_lt_nat_card (hle_idx.trans hk_lt.le)]; exact hle_idx)

private lemma leftMedian_twoStep_hi {n a : ℕ} [NeZero n] (hle_idx : a ≤ (n - 1) / 2)
    (X : Fin n → ℝ) {u v : ℝ} (huv : u < v) (hX : ∀ i : Fin n, X i = if i.1 < a then u else v) :
    leftMedian X = v :=
  (leftMedian_def X).trans (orderStat_twoStep_hi (by have := NeZero.pos n; omega) hle_idx X huv hX)

private lemma hammingDist_twoStep_pred {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {u v : ℝ}
    (huv : u ≠ v) (X Y : Fin n → ℝ) (hX : ∀ i : Fin n, X i = if i.1 < m then u else v)
    (hY : ∀ i : Fin n, Y i = if i.1 < m - 1 then u else v) : hammingDist X Y = 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i) = {⟨m - 1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; rw [hX i, hY i]; split_ifs <;> [simp; simp [huv]; skip; simp] <;> omega
  rw [hammingDist, hfilt, Finset.card_singleton]

private lemma twoStep_mem_paperTypicalSet {m : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m) {L R r C : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hcap : L * (2 * (m : ℝ)) * r / (2 * C) ≤ (m : ℝ) - 1)
    (h10_lo : -R - r / 2 ≤ 0) (h10_hi : (10 : ℝ) ≤ R + r / 2) :
    let X : Fin (2 * m) → ℝ := fun i ↦ if i.1 < m then 0 else 10
    let Y : Fin (2 * m) → ℝ := fun i ↦ if i.1 < m - 1 then 0 else 10
    X ∈ paperTypicalSet L R r C (2 * m) ∧ Y ∈ paperTypicalSet L R r C (2 * m) ∧
      hammingDist X Y = 1 ∧ leftMedian X = 0 ∧ leftMedian Y = 10 := by
  intro X Y
  have hmX : leftMedian X = 0 :=
    leftMedian_twoStep_lo (n := 2 * m) (a := m) (by omega) (by omega) X (by norm_num) fun _ ↦ rfl
  have hmY : leftMedian Y = 10 :=
    leftMedian_twoStep_hi (n := 2 * m) (a := m - 1) (by omega) Y (by norm_num) fun _ ↦ rfl
  have hhd : hammingDist X Y = 1 := hammingDist_twoStep_pred (n := 2 * m) (m := m)
    (by omega) (by omega) (by norm_num) X Y (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hmem_of : ∀ {Z : Fin (2 * m) → ℝ}, leftMedian Z ∈ Set.Icc (-R - r / 2) (R + r / 2) →
      ∀ S : Finset (Fin (2 * m)), m ≤ S.card → (∀ i ∈ S, Z i = leftMedian Z) →
      Z ∈ paperTypicalSet L R r C (2 * m) := fun hZ S hS_card hS_eq ↦ by
    refine mem_paperTypicalSet_iff.mpr ⟨hZ, fun κ _ hκ ↦ ?_⟩
    have hκ_le : (κ : ℝ) + 1 ≤ (m : ℝ) := by
      have heq : L * ((2 * m : ℕ) : ℝ) * r / (2 * C) = L * (2 * (m : ℝ)) * r / (2 * C) := by
        push_cast; ring
      rw [heq] at hκ; linarith
    have hκ_nat : κ + 1 ≤ S.card := (by exact_mod_cast hκ_le : κ + 1 ≤ m).trans hS_card
    exact ⟨hκ_nat.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hS_eq i hi, sub_self]; exact ⟨le_rfl, by positivity⟩⟩),
      hκ_nat.trans (Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hS_eq i hi, sub_self]; exact ⟨le_rfl, by positivity⟩⟩)⟩
  have hX_mem := hmem_of (by rw [hmX]; exact ⟨h10_lo, by linarith⟩)
    (Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m) (by rw [filter_lt_nat_card (by omega)])
    fun i hi ↦ by rw [hmX]; exact ite_eq_left (Finset.mem_filter.mp hi).2
  have hY_mem := hmem_of (by rw [hmY]; exact ⟨by linarith, h10_hi⟩)
    (Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m - 1) (by
      rw [show (Finset.univ.filter fun i : Fin (2 * m) ↦ ¬ i.1 < m - 1) =
        (Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m - 1)ᶜ from by ext i; simp,
        Finset.card_compl, Fintype.card_fin,
        filter_lt_nat_card (n := 2 * m) (a := m - 1) (by omega)]
      omega) fun i hi ↦ by rw [hmY]; exact ite_eq_right (Finset.mem_filter.mp hi).2
  exact ⟨hX_mem, hY_mem, hhd, hmX, hmY⟩

end TwoStepHelpers

section PaperTypicalSetCounterexample

/-- Counterexample to `lemma:sensitivity-median` on `paperTypicalSet` (`MainStatistical.tex:29-35`):
for `n = 10, L = 1, R = 10, r = 1 / 2, C = 1`, `X = (0,0,0,0,0, 10,10,10,10,10)` and
`Y = (0,0,0,0, 10,10,10,10,10,10)` belong to `paperTypicalSet` at Hamming distance `1`, yet
`|leftMedian X - leftMedian Y| = 10 > 3 / 10`. Also witnesses `X ∉ repTypicalSet`. -/
theorem erratum_paperTypicalSet_sensitivity_fails :
    let L : ℝ := 1; let R : ℝ := 10; let r : ℝ := 1 / 2; let C : ℝ := 1
    let X : Fin 10 → ℝ := ![0, 0, 0, 0, 0, 10, 10, 10, 10, 10]
    let Y : Fin 10 → ℝ := ![0, 0, 0, 0, 10, 10, 10, 10, 10, 10]
    X ∈ paperTypicalSet L R r C 10 ∧ Y ∈ paperTypicalSet L R r C 10 ∧
      (hammingDist X Y : ℝ) = 1 ∧ (hammingDist X Y : ℝ) ≤ L * 10 * r / (2 * C) ∧
      (3 * C / (L * 10)) * (hammingDist X Y : ℝ) < |leftMedian X - leftMedian Y| ∧
      X ∉ repTypicalSet L R r C 10 := by
  intro L R r C X Y
  have hXeq : X = fun i : Fin 10 ↦ if i.1 < 5 then (0 : ℝ) else 10 := by ext i; fin_cases i <;> rfl
  have hYeq : Y = fun i : Fin 10 ↦ if i.1 < 4 then (0 : ℝ) else 10 := by ext i; fin_cases i <;> rfl
  obtain ⟨hX_mem, hY_mem, hhd, hmX, hmY⟩ := twoStep_mem_paperTypicalSet (m := 5) (by omega)
    (L := L) (R := R) (r := r) (C := C) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [← hXeq] at hX_mem hhd hmX; rw [← hYeq] at hY_mem hhd hmY
  have hnot_rep : X ∉ repTypicalSet L R r C 10 := fun hrep ↦ by
    have hspec := ((mem_repTypicalSet_iff.mp hrep).2 1 (by norm_num) (by norm_num)).1 (by omega)
    have hord : TauCeti.orderStatistic ⟨5, by omega⟩ X = 10 := hXeq ▸
      orderStat_twoStep_hi (n := 10) (a := 5) (k := 5) (by omega) le_rfl _ (by norm_num) fun _ ↦ rfl
    rw [hord, hmX] at hspec; norm_num [L, C] at hspec
  refine ⟨hX_mem, hY_mem, by rw [hhd, Nat.cast_one], by rw [hhd, Nat.cast_one]; norm_num [L, r, C],
    by rw [hhd, Nat.cast_one, hmX, hmY]; norm_num [L, C], hnot_rep⟩

/-- Large-`C` companion to `erratum_paperTypicalSet_sensitivity_fails` satisfying `C > 5` and
`4 * C * exp 1 * exp (-2 * C / 27) < 1 / 2` (`C = 135, n = 540, L = 1, R = 10, r = 1 / 2`). -/
theorem erratum_paperTypicalSet_sensitivity_fails_largeC :
    let L : ℝ := 1; let R : ℝ := 10; let r : ℝ := 1 / 2; let C : ℝ := 135
    let X : Fin 540 → ℝ := fun i ↦ if i.1 < 270 then 0 else 10
    let Y : Fin 540 → ℝ := fun i ↦ if i.1 < 269 then 0 else 10
    4 * C * Real.exp 1 * Real.exp (-2 * C / 27) < 1 / 2 ∧
      X ∈ paperTypicalSet L R r C 540 ∧ Y ∈ paperTypicalSet L R r C 540 ∧
      (hammingDist X Y : ℝ) = 1 ∧ (hammingDist X Y : ℝ) ≤ L * 540 * r / (2 * C) ∧
      (3 * C / (L * 540)) * (hammingDist X Y : ℝ) < |leftMedian X - leftMedian Y| := by
  intro L R r C X Y
  obtain ⟨hX_mem, hY_mem, hhd, hmX, hmY⟩ := twoStep_mem_paperTypicalSet (m := 270) (by omega)
    (L := L) (R := R) (r := r) (C := C) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hexp_small : 4 * C * Real.exp 1 * Real.exp (-2 * C / 27) < 1 / 2 := by
    have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have hpow : (8 / 3 : ℝ) ^ 9 ≤ Real.exp 9 := by
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h83 9
    rw [mul_assoc, show Real.exp 1 * Real.exp (-2 * C / 27) = (Real.exp 9)⁻¹ by
      rw [← Real.exp_add, ← Real.exp_neg, show (1 : ℝ) + -2 * C / 27 = -9 by dsimp [C]; norm_num]]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (8 / 3) ^ 9) hpow
    nlinarith only [hinv, show (4 * C) * ((8 / 3 : ℝ) ^ 9)⁻¹ < 1 / 2 by dsimp [C]; norm_num]
  refine ⟨hexp_small, hX_mem, hY_mem, by rw [hhd, Nat.cast_one],
    by rw [hhd, Nat.cast_one]; norm_num [L, r, C],
    by rw [hhd, Nat.cast_one, hmX, hmY]; norm_num [L, C]⟩

end PaperTypicalSetCounterexample

/-! ### 3 & 9. Literal Cap DP Failure (`MainStatistical.tex:38, 69`) -/

section LiteralCapAndSensitivity

/-- Unnormalized density of the literal-cap flattened-Laplace restricted mechanism from
`MainStatistical.tex:38`, using cap `L * r * n` instead of `L * r * n / (2 * C)`. -/
noncomputable def restrictedScoreLiteralCap (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) : ℝ :=
  (mechDomain R C r).indicator
    (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ)) ε (leftMedian X)) ω

/-- Unfolding formula for `restrictedScoreLiteralCap`. -/
lemma restrictedScoreLiteralCap_def (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) :
    restrictedScoreLiteralCap L R r C ε n X ω = (mechDomain R C r).indicator
      (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ)) ε (leftMedian X)) ω := by
  rw [restrictedScoreLiteralCap]

/-- Normalizing constant of `restrictedScoreLiteralCap` over `mechDomain R C r`. -/
noncomputable def restrictedNormConstLiteralCap (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : ℝ :=
  ∫ ω in mechDomain R C r, restrictedScoreLiteralCap L R r C ε n X ω

/-- Unfolding formula for `restrictedNormConstLiteralCap`. -/
lemma restrictedNormConstLiteralCap_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedNormConstLiteralCap L R r C ε n X =
      ∫ ω in mechDomain R C r, restrictedScoreLiteralCap L R r C ε n X ω := by
  rw [restrictedNormConstLiteralCap]

/-- Literal-cap flattened-Laplace restricted mechanism from `MainStatistical.tex:38`. -/
noncomputable def restrictedMechLiteralCap (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (restrictedNormConstLiteralCap L R r C ε n X))⁻¹ •
    volume.withDensity fun ω ↦ ENNReal.ofReal (restrictedScoreLiteralCap L R r C ε n X ω)

/-- Unfolding formula for `restrictedMechLiteralCap`. -/
lemma restrictedMechLiteralCap_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedMechLiteralCap L R r C ε n X =
      (ENNReal.ofReal (restrictedNormConstLiteralCap L R r C ε n X))⁻¹ •
        volume.withDensity fun ω ↦ ENNReal.ofReal (restrictedScoreLiteralCap L R r C ε n X ω) := by
  rw [restrictedMechLiteralCap]

private lemma restrictedScoreLiteralCap_nonneg (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) : 0 ≤ restrictedScoreLiteralCap L R r C ε n X ω := by
  rw [restrictedScoreLiteralCap_def]
  exact Set.indicator_nonneg (fun _ _ ↦ by rw [flattenedScore_def]; exact (Real.exp_pos _).le) ω

private lemma integrable_restrictedScoreLiteralCap (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Integrable (restrictedScoreLiteralCap L R r C ε n X) volume := by
  have hcont_fl : Continuous
      (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ)) ε (leftMedian X)) := by
    rw [show flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ)) ε (leftMedian X) =
        fun ω ↦ Real.exp (-(ε / 4) * min (L * (n : ℝ) / (3 * C) * |leftMedian X - ω|)
          (L * r * (n : ℝ))) from funext (flattenedScore_def _ _ _ _)]; fun_prop
  have hint : IntegrableOn (restrictedScoreLiteralCap L R r C ε n X) (mechDomain R C r) volume := by
    rw [mechDomain_def]; exact (hcont_fl.continuousOn.congr fun ω hω ↦ by
      rw [restrictedScoreLiteralCap_def,
        Set.indicator_of_mem (by rwa [mechDomain_def])]).integrableOn_Icc
  rw [show restrictedScoreLiteralCap L R r C ε n X =
      (mechDomain R C r).indicator (restrictedScoreLiteralCap L R r C ε n X) from funext fun ω ↦ by
        by_cases hω : ω ∈ mechDomain R C r <;> simp [hω, restrictedScoreLiteralCap_def]]
  exact (integrable_indicator_iff (measurableSet_mechDomain R C r)).mpr hint

private lemma restrictedNormConstLiteralCap_pos {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (_hL : 0 ≤ L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    0 < restrictedNormConstLiteralCap L R r C ε n X := by
  let c₀ : ℝ := Real.exp (-(ε / 4) * (L * r * (n : ℝ)))
  have hmono : (∫ _ in mechDomain R C r, c₀) ≤
      ∫ ω in mechDomain R C r, restrictedScoreLiteralCap L R r C ε n X ω := setIntegral_mono_on
    (by rw [mechDomain_def]; exact (continuousOn_const (c := c₀)).integrableOn_Icc)
    (integrable_restrictedScoreLiteralCap L R r C ε n X).integrableOn
    (measurableSet_mechDomain R C r) fun ω hω ↦ by
      rw [restrictedScoreLiteralCap_def, Set.indicator_of_mem hω, flattenedScore_def]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) (by linarith))
  rw [setIntegral_const, mechDomain_def, measureReal_def, Real.volume_Icc,
    show R + 4 * C * r - (-R - 4 * C * r) = 2 * (R + 4 * C * r) by ring,
    ENNReal.toReal_ofReal (by linarith [mul_pos hC hr]), smul_eq_mul] at hmono
  rw [restrictedNormConstLiteralCap_def, mechDomain_def]
  linarith [mul_pos (by linarith [mul_pos hC hr] : 0 < 2 * (R + 4 * C * r))
    (Real.exp_pos (-(ε / 4) * (L * r * (n : ℝ))))]

private lemma restrictedMechLiteralCap_real_apply {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 ≤ L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε)
    (X : Fin n → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (restrictedMechLiteralCap L R r C ε n X).real S =
      (restrictedNormConstLiteralCap L R r C ε n X)⁻¹ *
        ∫ ω in S, restrictedScoreLiteralCap L R r C ε n X ω := by
  have hZ_pos := restrictedNormConstLiteralCap_pos hL hR hr hC hε X
  rw [measureReal_def, restrictedMechLiteralCap_def, smul_apply, withDensity_apply _ hS,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_restrictedScoreLiteralCap L R r C ε n X).integrableOn (s := S))
      (ae_of_all _ fun ω ↦ restrictedScoreLiteralCap_nonneg L R r C ε n X ω),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun ω _ ↦
      restrictedScoreLiteralCap_nonneg L R r C ε n X ω)]

private lemma literalCap_pair_props :
    let L : ℝ := 1 / 2; let R : ℝ := 10; let r : ℝ := 1; let C : ℝ := 4
    let X : Fin 8 → ℝ := ![-10, -10, -10, -10, 10, 10, 10, 10]
    let Y : Fin 8 → ℝ := ![-10, -10, -10, 10, 10, 10, 10, 10]
    X ∈ repTypicalSet L R r C 8 ∧ Y ∈ repTypicalSet L R r C 8 ∧
      hammingDist X Y = 1 ∧ leftMedian X = -10 ∧ leftMedian Y = 10 := by
  intro L R r C X Y
  have hXeq : X = fun i : Fin 8 ↦ if i.1 < 4 then (-10 : ℝ) else 10 := by ext i; fin_cases i <;> rfl
  have hYeq : Y = fun i : Fin 8 ↦ if i.1 < 3 then (-10 : ℝ) else 10 := by ext i; fin_cases i <;> rfl
  have hmX : leftMedian X = -10 :=
    hXeq ▸ leftMedian_twoStep_lo (n := 8) (a := 4) (by omega) (by omega) _ (by norm_num) fun _ ↦ rfl
  have hmY : leftMedian Y = 10 :=
    hYeq ▸ leftMedian_twoStep_hi (n := 8) (a := 3) (by omega) _ (by norm_num) fun _ ↦ rfl
  have hhd : hammingDist X Y = 1 := hXeq ▸ hYeq ▸ hammingDist_twoStep_pred
    (n := 8) (m := 4) (by omega) (by omega) (by norm_num) _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hmem : ∀ {Z : Fin 8 → ℝ}, leftMedian Z ∈ Set.Icc (-R - r / 2) (R + r / 2) →
      Z ∈ repTypicalSet L R r C 8 := fun hZ ↦
    mem_repTypicalSet_iff.mpr ⟨hZ, fun κ hκ1 hκ_le ↦ by
      have : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ1
      norm_num [L, r, C] at hκ_le; linarith⟩
  exact ⟨hmem (by rw [hmX]; norm_num [R, r]), hmem (by rw [hmY]; norm_num [R, r]), hhd, hmX, hmY⟩

/-- Disproof of `(ε / 2)`-differential privacy for the literal `L * r * n` cap mechanism
`restrictedMechLiteralCap` (`MainStatistical.tex:38`, `lem:restricted-DP`): at
`n = 8, L = 1 / 2, R = 10, r = 1, C = 4, ε = 1`, `X, Y ∈ repTypicalSet` with `hammingDist X Y = 1`
violate `(ε / 2)`-DP on `(9, 11)`. -/
theorem erratum_literal_cap_not_halfDP :
    let L : ℝ := 1 / 2; let R : ℝ := 10; let r : ℝ := 1; let C : ℝ := 4; let ε : ℝ := 1
    let X : Fin 8 → ℝ := ![-10, -10, -10, -10, 10, 10, 10, 10]
    let Y : Fin 8 → ℝ := ![-10, -10, -10, 10, 10, 10, 10, 10]
    X ∈ repTypicalSet L R r C 8 ∧ Y ∈ repTypicalSet L R r C 8 ∧ hammingDist X Y = 1 ∧
      ¬ InformationTheory.IsPureDPOn (fun A B : Fin 8 → ℝ ↦ (hammingDist A B : ℝ))
        (repTypicalSet L R r C 8) (restrictedMechLiteralCap L R r C ε 8) (ε / 2) := by
  intro L R r C ε X Y
  obtain ⟨hX_mem, hY_mem, hhd, hmX, hmY⟩ := literalCap_pair_props
  refine ⟨hX_mem, hY_mem, hhd, fun hDP ↦ ?_⟩
  let Z_X := restrictedNormConstLiteralCap L R r C ε 8 X
  let Z_Y := restrictedNormConstLiteralCap L R r C ε 8 Y
  have hdom : mechDomain R C r = Set.Icc (-26 : ℝ) 26 := by rw [mechDomain_def]; norm_num [R, C, r]
  have hInt_eq : ∀ Z : Fin 8 → ℝ, restrictedNormConstLiteralCap L R r C ε 8 Z =
      ∫ ω in (-26 : ℝ)..26,
        flattenedScore (L * 8 / (3 * C)) (L * r * 8) ε (leftMedian Z) ω := fun Z ↦ by
    rw [restrictedNormConstLiteralCap_def, hdom, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦ by
      rw [restrictedScoreLiteralCap_def, hdom, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hω)]
      norm_num
  have hZ_eq : Z_X = Z_Y := by
    dsimp [Z_X, Z_Y]; rw [hInt_eq X, hInt_eq Y, hmX, hmY]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun ω ↦ flattenedScore (L * 8 / (3 * C)) (L * r * 8) ε (-10) ω) (a := (-26 : ℝ)) (b := 26)
    have hcongr : (∫ ω in (-26 : ℝ)..26,
          flattenedScore (L * 8 / (3 * C)) (L * r * 8) ε (-10) (-ω)) =
        ∫ ω in (-26 : ℝ)..26, flattenedScore (L * 8 / (3 * C)) (L * r * 8) ε 10 ω :=
      intervalIntegral.integral_congr fun ω _ ↦ by
        rw [flattenedScore_def, flattenedScore_def, show -10 - (-ω) = -(10 - ω) by ring, abs_neg]
    rw [← hcongr, hcomp]; norm_num
  have hZ_pos : 0 < Z_X := restrictedNormConstLiteralCap_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) X
  let S : Set ℝ := Set.Ioo 9 11; have hS_meas : MeasurableSet S := measurableSet_Ioo
  have hS_sub : S ⊆ mechDomain R C r := fun ω hω ↦ by
    rw [mechDomain_def]; constructor <;> linarith [hω.1, hω.2]
  have hInd := ((hDP Y hY_mem X hX_mem).approxIndistinguishableReal hS_meas).1
  dsimp only at hInd
  rw [add_zero, hammingDist_comm, hhd, Nat.cast_one,
    restrictedMechLiteralCap_real_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Y hS_meas,
    restrictedMechLiteralCap_real_apply (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) X hS_meas] at hInd
  change Z_Y⁻¹ * _ ≤ _ * (Z_X⁻¹ * _) at hInd; rw [← hZ_eq] at hInd
  have hS_vol : volume.real S = 2 := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hX_eval : ∫ ω in S, restrictedScoreLiteralCap L R r C ε 8 X ω = 2 * Real.exp (-1) := by
    rw [show ∫ ω in S, restrictedScoreLiteralCap L R r C ε 8 X ω = ∫ _ in S, Real.exp (-1) from
      setIntegral_congr_fun hS_meas fun ω hω ↦ by
        rw [restrictedScoreLiteralCap_def, Set.indicator_of_mem (hS_sub hω),
          flattenedScore_def, hmX,
          show |-10 - ω| = ω + 10 by rw [abs_of_neg (by linarith [hω.1])]; ring]
        norm_num [L, C, r, ε]; rw [min_eq_right (by linarith [hω.1])]; norm_num,
      setIntegral_const, hS_vol, smul_eq_mul]
  have hY_lb : 2 * Real.exp (-1 / 12) ≤ ∫ ω in S, restrictedScoreLiteralCap L R r C ε 8 Y ω := by
    have hmono : (∫ _ in S, Real.exp (-1 / 12)) ≤
        ∫ ω in S, restrictedScoreLiteralCap L R r C ε 8 Y ω := setIntegral_mono_on
      ((continuousOn_const (c := Real.exp (-1 / 12))).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
      (integrable_restrictedScoreLiteralCap L R r C ε 8 Y).integrableOn hS_meas fun ω hω ↦ by
        rw [restrictedScoreLiteralCap_def, Set.indicator_of_mem (hS_sub hω), flattenedScore_def,
          hmY]
        have habs : |10 - ω| ≤ 1 := abs_le.mpr ⟨by linarith [hω.2], by linarith [hω.1]⟩
        have hmin : min (L * ((8 : ℕ) : ℝ) / (3 * C) * |10 - ω|) (L * r * (8 : ℕ)) ≤ 1 / 3 :=
          (min_le_left _ _).trans (by norm_num [L, C]; linarith)
        exact Real.exp_le_exp.mpr (by norm_num [ε]; linarith)
    rwa [setIntegral_const, hS_vol, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hY_lb (inv_nonneg.mpr hZ_pos.le)).trans (hX_eval ▸ hInd))
    hZ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul, mul_left_comm Z_X, ← mul_assoc Z_X Z_X⁻¹,
    mul_inv_cancel₀ hZ_pos.ne', one_mul, ← mul_assoc (Real.exp _),
    mul_comm (Real.exp (ε / 2 * 1)) 2, mul_assoc 2, ← Real.exp_add] at hmul
  linarith [hmul, Real.exp_lt_exp.mpr (by norm_num [ε] : ε / 2 * 1 + -1 < -1 / 12)]

/-- Counterexample to the literal `d_H(X, Y) ≤ L * n * r` threshold in
`lemma:sensitivity-median` (`MainStatistical.tex:69`): at `n = 8, L = 1 / 2, R = 10, r = 1, C = 4`,
`X, Y ∈ repTypicalSet` satisfy `hammingDist X Y = 1 ≤ L * n * r = 4`, yet
`|leftMedian X - leftMedian Y| = 20 > 3 / 2`. -/
theorem erratum_sensitivity_Lnr_threshold_fails :
    let L : ℝ := 1 / 2; let R : ℝ := 10; let r : ℝ := 1; let C : ℝ := 4
    let X : Fin 8 → ℝ := ![-10, -10, -10, -10, 10, 10, 10, 10]
    let Y : Fin 8 → ℝ := ![-10, -10, -10, 10, 10, 10, 10, 10]
    X ∈ repTypicalSet L R r C 8 ∧ Y ∈ repTypicalSet L R r C 8 ∧
      (hammingDist X Y : ℝ) = 1 ∧ (hammingDist X Y : ℝ) ≤ L * 8 * r ∧
      (3 * C / (L * 8)) * (hammingDist X Y : ℝ) < |leftMedian X - leftMedian Y| := by
  intro L R r C X Y
  obtain ⟨hX_mem, hY_mem, hhd, hmX, hmY⟩ := literalCap_pair_props
  exact ⟨hX_mem, hY_mem, by rw [hhd, Nat.cast_one],
    by rw [hhd, Nat.cast_one]; norm_num [L, r],
    by rw [hhd, Nat.cast_one, hmX, hmY]; norm_num [L, C]⟩

end LiteralCapAndSensitivity

/-! ### 4. Literal `∫ G_X ≤ 1` Failure (`AppendixPreliminaries.tex:52, 127`) -/

section WellPosedIntegral

/-- Refutation of the `∫ G_X ≤ 1` claim in `well_posed` (`AppendixPreliminaries.tex:52, 127`):
for `n = 10, L = 1 / 10, R = 1 / 10, r = 1 / 10, C = 1, ε = 10`, and `X = fun _ ↦ 10`, the
integral of `unnormalizedDensity / restrictedNormConst ... 0` over `mechDomain` exceeds `1`. -/
theorem erratum_well_posed_integral_gt_one :
    1 < ∫ ω in mechDomain (1 / 10) 1 (1 / 10),
      unnormalizedDensity (1 / 10) (1 / 10) (1 / 10) 1 10 10 (fun _ ↦ 10) ω /
        restrictedNormConst (1 / 10) (1 / 10) (1 / 10) 1 10 10 (0 : Fin 10 → ℝ) := by
  let L : ℝ := 1 / 10; let R : ℝ := 1 / 10; let r : ℝ := 1 / 10; let C : ℝ := 1; let ε : ℝ := 10
  let X : Fin 10 → ℝ := fun _ ↦ 10; let Z₀ : ℝ := restrictedNormConst L R r C ε 10 (0 : Fin 10 → ℝ)
  have hZ₀_pos : 0 < Z₀ :=
    restrictedNormConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  have hdom : mechDomain R C r = Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [mechDomain_def]; norm_num [R, C, r]
  have hvol : volume.real (mechDomain R C r) = 1 := by
    rw [hdom, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hZ₀_le : Z₀ ≤ 1 := by
    have hmono : (∫ ω in mechDomain R C r, restrictedScore L R r C ε 10 0 ω) ≤
        ∫ _ in mechDomain R C r, (1 : ℝ) := setIntegral_mono_on
      (integrableOn_restrictedScore L R r C ε 10 0)
      (by rw [hdom]; exact (continuousOn_const (c := (1 : ℝ))).integrableOn_Icc)
      (measurableSet_mechDomain R C r) fun ω hω ↦ by
        rw [restrictedScore_def, Set.indicator_of_mem hω, flattenedScore_def, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [ε])
          (le_min (by positivity) (by positivity))
    rw [setIntegral_const, hvol, smul_eq_mul, one_mul] at hmono
    dsimp only [Z₀]; rwa [restrictedNormConst_def]
  have hdens_lb : ∀ ω ∈ mechDomain R C r,
      Real.exp (199 / 8) ≤ unnormalizedDensity L R r C ε 10 X ω := fun ω hω ↦ by
    rw [unnormalizedDensity_def, Set.indicator_of_mem hω]
    refine Real.exp_le_exp.mpr ?_; rw [unnormalizedExponent_def]
    have _ : Nonempty {X' : Fin 10 → ℝ // X' ∈ repTypicalSet L R r C 10} :=
      ⟨⟨0, zero_mem_repTypicalSet (by norm_num) (by norm_num) (by norm_num) (by norm_num) 10⟩⟩
    refine le_ciInf fun X' ↦ ?_
    have hm' : leftMedian X'.1 ≤ R + r / 2 := (mem_repTypicalSet_iff.mp X'.2).1.2
    have hsub : (Finset.univ.filter fun i : Fin 10 ↦ X'.1 i ≤ leftMedian X'.1) ⊆
        Finset.univ.filter fun i : Fin 10 ↦ X i ≠ X'.1 i := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
      have hlt10 : X'.1 i < 10 := by linarith [hi.2, hm']
      rw [← heq] at hlt10; norm_num [X] at hlt10
    have h5N : 5 ≤ (Finset.univ.filter fun i : Fin 10 ↦ X'.1 i ≤ leftMedian X'.1).card := by
      have hc := card_le_leftMedian X'.1
      norm_num at hc; exact_mod_cast hc
    have h5 : (5 : ℝ) ≤ (hammingDist X X'.1 : ℝ) := by
      exact_mod_cast h5N.trans (Finset.card_le_card hsub)
    have hmin_le := (min_le_right (L * ((10 : ℕ) : ℝ) / (3 * C) * |leftMedian X'.1 - ω|)
      (L * r * ((10 : ℕ) : ℝ) / (2 * C))).trans (by norm_num [L, r, C] : _ ≤ (1 / 20 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hmin_le (by norm_num [ε] : (0 : ℝ) ≤ ε / 4)
    norm_num [ε] at h2 ⊢; linarith
  have hmono_dens : (∫ _ in mechDomain R C r, Real.exp (199 / 8)) ≤
      ∫ ω in mechDomain R C r, unnormalizedDensity L R r C ε 10 X ω := setIntegral_mono_on
    (by rw [hdom]; exact (continuousOn_const (c := Real.exp (199 / 8))).integrableOn_Icc)
    (integrableOn_unnormalizedDensity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) X) (measurableSet_mechDomain R C r) hdens_lb
  rw [setIntegral_const, hvol, smul_eq_mul, one_mul] at hmono_dens
  rw [integral_div Z₀ _]
  have hdiv_ge : Real.exp (199 / 8) ≤
      (∫ ω in mechDomain R C r, unnormalizedDensity L R r C ε 10 X ω) / Z₀ :=
    (le_div_iff₀ hZ₀_pos).mpr
      (((mul_le_mul_of_nonneg_left hZ₀_le (Real.exp_pos _).le).trans_eq (mul_one _)).trans
        hmono_dens)
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 199 / 8)]

end WellPosedIntegral

/-! ### 8. Appendix D Inverse-CDF Formula Typos (`AppendixSampling.tex:60, 74, 75`) -/

section SamplingErrata

/-- Literal truncated-exponential inverse-CDF expression from `AppendixSampling.tex:60`. -/
noncomputable def paperLiteralTruncExpInvCDF (α β a b u : ℝ) : ℝ :=
  (1 / α) * Real.log (Real.exp (α * a + β) +
    u * (Real.exp (α * b + β) - Real.exp (α * a + β))) - β

/-- Unfolding formula for `paperLiteralTruncExpInvCDF`. -/
lemma paperLiteralTruncExpInvCDF_def (α β a b u : ℝ) :
    paperLiteralTruncExpInvCDF α β a b u = (1 / α) * Real.log (Real.exp (α * a + β) +
      u * (Real.exp (α * b + β) - Real.exp (α * a + β))) - β := by
  rw [paperLiteralTruncExpInvCDF]

/-- Literal Laplace CDF expression from `AppendixSampling.tex:74` (extra `1 / σ`). -/
noncomputable def paperLiteralLaplaceCDF (μ σ x : ℝ) : ℝ :=
  1 / 2 + (1 / 2) * (SignType.sign (x - μ) : ℝ) * (1 - (1 / σ) * Real.exp (-|x - μ| / σ))

/-- Unfolding formula for `paperLiteralLaplaceCDF`. -/
lemma paperLiteralLaplaceCDF_def (μ σ x : ℝ) :
    paperLiteralLaplaceCDF μ σ x =
      1 / 2 + (1 / 2) * (SignType.sign (x - μ) : ℝ) *
        (1 - (1 / σ) * Real.exp (-|x - μ| / σ)) := by
  rw [paperLiteralLaplaceCDF]

/-- Literal Laplace inverse-CDF expression from `AppendixSampling.tex:75` (`+ σ` sign error). -/
noncomputable def paperLiteralLaplaceInvCDF (μ σ u : ℝ) : ℝ :=
  μ + σ * (SignType.sign (u - 1 / 2) : ℝ) * Real.log (1 - 2 * |u - 1 / 2|)

/-- Unfolding formula for `paperLiteralLaplaceInvCDF`. -/
lemma paperLiteralLaplaceInvCDF_def (μ σ u : ℝ) :
    paperLiteralLaplaceInvCDF μ σ u =
      μ + σ * (SignType.sign (u - 1 / 2) : ℝ) * Real.log (1 - 2 * |u - 1 / 2|) := by
  rw [paperLiteralLaplaceInvCDF]

/-- Refutation of `AppendixSampling.tex:60`: at `(α = 2, β = 1, a = 0, b = 1, u = 0)`,
`paperLiteralTruncExpInvCDF` evaluates to `-1 / 2 ∉ [0, 1]` instead of `0`. -/
theorem erratum_truncExp_invCDF_missing_parens :
    paperLiteralTruncExpInvCDF 2 1 0 1 0 = -(1 / 2 : ℝ) ∧
      paperLiteralTruncExpInvCDF 2 1 0 1 0 ∉ Set.Icc (0 : ℝ) 1 ∧
      truncExpInvCDF 2 1 0 1 0 = 0 := by
  have hlit : paperLiteralTruncExpInvCDF 2 1 0 1 0 = -(1 / 2 : ℝ) := by
    rw [paperLiteralTruncExpInvCDF_def]; simp [Real.log_exp]; norm_num
  have hrep : truncExpInvCDF 2 1 0 1 0 = 0 := by
    rw [truncExpInvCDF_def, ite_eq_right (by norm_num : (2 : ℝ) ≠ 0)]; simp [Real.log_exp]
  refine ⟨hlit, ?_, hrep⟩; rw [hlit]; intro hmem; linarith [hmem.1]

/-- Refutation of `AppendixSampling.tex:74`: at `(μ = 0, σ = 2, x = 2)`, `paperLiteralLaplaceCDF`
disagrees with `cdf (TauCeti.Probability.laplaceMeasure 0 2) 2`. -/
theorem erratum_laplace_cdf_extra_inv_sigma :
    paperLiteralLaplaceCDF 0 2 2 = 1 - Real.exp (-1) / 4 ∧
      ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 2) 2 = 1 - Real.exp (-1) / 2 ∧
      paperLiteralLaplaceCDF 0 2 2 ≠
        ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 2) 2 := by
  have hlit : paperLiteralLaplaceCDF 0 2 2 = 1 - Real.exp (-1) / 4 := by
    rw [paperLiteralLaplaceCDF_def, sub_zero, sign_pos (by norm_num : (0 : ℝ) < 2)]; norm_num; ring
  have htrue : ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 2) 2 =
      1 - Real.exp (-1) / 2 := by
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq (by norm_num : (0 : ℝ) < 2) 0 2,
      ite_eq_right (by norm_num : ¬ (2 : ℝ) < 0)]; norm_num
  exact ⟨hlit, htrue, by rw [hlit, htrue]; intro heq; linarith [Real.exp_pos (-1)]⟩

/-- Refutation of `AppendixSampling.tex:75`: at `(μ = 0, σ = 1, u = 3 / 4)`,
`paperLiteralLaplaceInvCDF` returns `Real.log (1 / 2) < 0` with CDF `1 / 4`. -/
theorem erratum_laplace_invCDF_wrong_sign :
    paperLiteralLaplaceInvCDF 0 1 (3 / 4) = Real.log (1 / 2) ∧
      paperLiteralLaplaceInvCDF 0 1 (3 / 4) < 0 ∧
      0 < laplaceInvCDF 0 1 (3 / 4) ∧
      ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1)
        (paperLiteralLaplaceInvCDF 0 1 (3 / 4)) = 1 / 4 := by
  have hlit : paperLiteralLaplaceInvCDF 0 1 (3 / 4) = Real.log (1 / 2) := by
    rw [paperLiteralLaplaceInvCDF_def, sign_pos (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 2),
      show |(3 / 4 : ℝ) - 1 / 2| = 1 / 4 by norm_num]; norm_num
  have hneg : paperLiteralLaplaceInvCDF 0 1 (3 / 4) < 0 :=
    hlit ▸ Real.log_neg (by norm_num) (by norm_num)
  have hpos : 0 < laplaceInvCDF 0 1 (3 / 4) := by
    rw [laplaceInvCDF_def, ite_eq_right (by norm_num : ¬ (3 / 4 : ℝ) ≤ 1 / 2)]
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 2 * (1 - (3 / 4 : ℝ))) (by norm_num)]
  have hcdf : ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1)
      (paperLiteralLaplaceInvCDF 0 1 (3 / 4)) = 1 / 4 := by
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 _, ite_eq_left hneg, hlit, sub_zero,
      div_one, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  exact ⟨hlit, hneg, hpos, hcdf⟩

end SamplingErrata

end Papers.arxiv_2011_06202
