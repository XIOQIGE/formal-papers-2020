/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Nikolaou, Henry Reeve, Gavin
   Brown, "Margin Maximization as Lossless Maximal Compression", arXiv:2001.10318 (v1),
   https://arxiv.org/abs/2001.10318v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_10318.InformationBounds

/-!
# Multi-Feature Intended-Domain Witnesses

Constructs concrete multi-feature empirical training distributions on `Fin 3 × Bool` confirming
joint non-vacuous satisfiability of the noiseless and noisy characterizations in Nikolaou, Reeve,
and Brown, *Margin Maximization as Lossless Maximal Compression* (`arXiv:2001.10318v1`).

## Main declarations

- `Papers.arxiv_2001_10318.exists_witness_noiseless_LMC_and_marginMaximizer`: non-degenerate
  3-feature noiseless dataset witnessing `IsNoiseless`, `IsLMC`, full feature-support positivity,
  and `IsMarginMaximizer`.
- `Papers.arxiv_2001_10318.exists_witness_noisy_lossless_riskMin_and_marginFail`: non-degenerate
  3-feature noisy dataset witnessing `¬ IsNoiseless`, existence of a minimal-compression lossless
  risk minimizer, lossiness of every margin maximizer, and non-existence of LMCs.

## Source correspondence

- Sections 3.2 & 3.3 (`thm:margin_max_lmc`, `losslessIFFCapturesCCProbLemma`, Table 2):
  `exists_witness_noiseless_LMC_and_marginMaximizer`,
  `exists_witness_noisy_lossless_riskMin_and_marginFail`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section IntendedDomainWitnesses

private lemma empiricalDist_finset_real_dw {n : ℕ} [NeZero n] {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (S : Fin n → X × Bool) (p : X × Bool) :
    (empiricalDist S).real {p} = (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = p then 1 else 0 := by
  rw [empiricalDist_real_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : S i = p <;> simp [h]

private lemma condEntropyRVSupport_fin_snd_of_counts_dw {n : ℕ} [NeZero n] {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X] (S : Fin n → X × Bool) :
    condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst (empiricalDist S) =
      ∑ x : X,
        (empiricalDist S).fst.real {x} * Real.binEntropy (condProbTrue (empiricalDist S) x) := by
  have hSX : (empiricalDist S) (((Finset.univ : Finset X) ×ˢ
      (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
    rw [Finset.univ_product_univ, Finset.coe_univ, Set.compl_univ, measure_empty]
  rw [condEntropyRVSupport_bool_eq_sum_binEntropy hSX]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [condProbTrue_def]

/-- Positive intended-domain witness for `isNoiseless_empiricalDist_iff_risk_eq_zero`,
`isLossless_empiricalDist_iff_exists_bijective_risk_eq`, `isLMC_empiricalDist_iff_mutualInfo_eq`,
and `isLMC_empiricalDist_iff_exists_bijective_isMarginMaximizer` on a non-degenerate 3-feature
noiseless dataset where two distinct features share the positive label. -/
theorem exists_witness_noiseless_LMC_and_marginMaximizer :
    ∃ (S : Fin 4 → Fin 3 × Bool) (f : Fin 3 → Set.Icc (-1 : ℝ) 1),
      IsNoiseless (empiricalDist S) ∧
      IsLMC (empiricalDist S) f ∧
      (∀ x : Fin 3, (empiricalDist S).fst {x} ≠ 0) ∧
      IsMarginMaximizer (empiricalDist S) (fun x ↦ (f x : ℝ)) := by
  let S : Fin 4 → Fin 3 × Bool := ![(0, true), (0, true), (1, true), (2, false)]
  let f : Fin 3 → Set.Icc (-1 : ℝ) 1 := fun x ↦
    if x = 2 then ⟨-1, by norm_num⟩ else ⟨1, by norm_num⟩
  have hf0 : (f 0 : ℝ) = 1 := rfl
  have hf1 : (f 1 : ℝ) = 1 := rfl
  have hf2 : (f 2 : ℝ) = -1 := rfl
  have hS0 : S 0 = (0, true) := rfl
  have hS1 : S 1 = (0, true) := rfl
  have hS2 : S 2 = (1, true) := rfl
  have hS3 : S 3 = (2, false) := rfl
  have hfst_0 : (empiricalDist S).fst.real {0} = 1 / 2 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    simp only [hS0, hS1, hS2, hS3]; norm_num
  have hfst_1 : (empiricalDist S).fst.real {1} = 1 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    simp only [hS0, hS1, hS2, hS3]; norm_num
  have hfst_2 : (empiricalDist S).fst.real {2} = 1 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    simp only [hS0, hS1, hS2, hS3]; norm_num
  have hfst_ne : ∀ x : Fin 3, (empiricalDist S).fst {x} ≠ 0 := by
    rintro ⟨i, hi⟩ h0
    have hr : (empiricalDist S).fst.real {⟨i, hi⟩} = 0 := by simp [Measure.real, h0]
    interval_cases i
    · change (empiricalDist S).fst.real {0} = 0 at hr; linarith [hfst_0]
    · change (empiricalDist S).fst.real {1} = 0 at hr; linarith [hfst_1]
    · change (empiricalDist S).fst.real {2} = 0 at hr; linarith [hfst_2]
  have h0t : (empiricalDist S).real {(0, true)} = 1 / 2 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have h0f : (empiricalDist S).real {(0, false)} = 0 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have h1t : (empiricalDist S).real {(1, true)} = 1 / 4 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have h1f : (empiricalDist S).real {(1, false)} = 0 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have h2t : (empiricalDist S).real {(2, true)} = 0 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have h2f : (empiricalDist S).real {(2, false)} = 1 / 4 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_four]; simp only [hS0, hS1, hS2, hS3]; norm_num
  have hp0 : condProbTrue (empiricalDist S) 0 = 1 := by
    rw [condProbTrue_def, h0t, hfst_0]; norm_num
  have hp1 : condProbTrue (empiricalDist S) 1 = 1 := by
    rw [condProbTrue_def, h1t, hfst_1]; norm_num
  have hp2 : condProbTrue (empiricalDist S) 2 = 0 := by
    rw [condProbTrue_def, h2t, hfst_2]; norm_num
  have hNoiseless : IsNoiseless (empiricalDist S) := by
    rw [isNoiseless_def, condEntropyRVSupport_fin_snd_of_counts_dw S, Fin.sum_univ_three,
      hp0, hp1, hp2]
    simp
  have hMargin : IsMarginMaximizer (empiricalDist S) (fun x ↦ (f x : ℝ)) := by
    refine (isMarginMaximizer_iff_pointwise (empiricalDist S)
      (isFinitelySupported_empiricalDist S) (fun x ↦ (f x : ℝ))).2 ⟨fun x _ ↦ (f x).2, ?_⟩
    rintro ⟨i, hi⟩ _
    interval_cases i
    · change ((empiricalDist S).real {(0, false)} < (empiricalDist S).real {(0, true)} →
        (f 0 : ℝ) = 1) ∧
        ((empiricalDist S).real {(0, true)} < (empiricalDist S).real {(0, false)} →
        (f 0 : ℝ) = -1)
      exact ⟨fun _ ↦ hf0, fun hlt ↦ False.elim (by linarith)⟩
    · change ((empiricalDist S).real {(1, false)} < (empiricalDist S).real {(1, true)} →
        (f 1 : ℝ) = 1) ∧
        ((empiricalDist S).real {(1, true)} < (empiricalDist S).real {(1, false)} →
        (f 1 : ℝ) = -1)
      exact ⟨fun _ ↦ hf1, fun hlt ↦ False.elim (by linarith)⟩
    · change ((empiricalDist S).real {(2, false)} < (empiricalDist S).real {(2, true)} →
        (f 2 : ℝ) = 1) ∧
        ((empiricalDist S).real {(2, true)} < (empiricalDist S).real {(2, false)} →
        (f 2 : ℝ) = -1)
      exact ⟨fun hlt ↦ False.elim (by linarith), fun _ ↦ hf2⟩
  have hLMC : IsLMC (empiricalDist S) f :=
    isLMC_of_isMarginMaximizer_of_isNoiseless (empiricalDist S)
      (isFinitelySupported_empiricalDist S) hNoiseless hMargin
  exact ⟨S, f, hNoiseless, hLMC, hfst_ne, hMargin⟩

/-- Positive intended-domain witness for noisy distributions (`¬ IsNoiseless`): jointly exhibits a
3-feature noisy dataset where (1) a lossless risk minimizer exists
(`exists_isRiskMinimizer_and_isLossless`), and (2) every margin maximizer fails to be lossless via
two distinct positive-side conditional probabilities
(`not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue`). -/
theorem exists_witness_noisy_lossless_riskMin_and_marginFail :
    ∃ (S : Fin 6 → Fin 3 × Bool),
      ¬ IsNoiseless (empiricalDist S) ∧
      (∃ f : Fin 3 → Set.Icc (-1 : ℝ) 1,
        IsRiskMinimizer (empiricalDist S) f ∧ IsLossless (empiricalDist S) f) ∧
      (∀ (h : Fin 3 → ℝ), IsMarginMaximizer (empiricalDist S) h →
        ∀ (h_bound : ∀ x : Fin 3, h x ∈ Set.Icc (-1 : ℝ) 1),
        ¬ IsLossless (empiricalDist S) (fun x ↦ ⟨h x, h_bound x⟩)) := by
  let S : Fin 6 → Fin 3 × Bool :=
    ![(0, true), (1, true), (1, true), (1, false), (2, false), (2, false)]
  have hS0 : S 0 = (0, true) := rfl
  have hS1 : S 1 = (1, true) := rfl
  have hS2 : S 2 = (1, true) := rfl
  have hS3 : S 3 = (1, false) := rfl
  have hS4 : S 4 = (2, false) := rfl
  have hS5 : S 5 = (2, false) := rfl
  have hfst_0 : (empiricalDist S).fst.real {0} = 1 / 6 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_1 : (empiricalDist S).fst.real {1} = 1 / 2 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_2 : (empiricalDist S).fst.real {2} = 1 / 3 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_ne : ∀ x : Fin 3, (empiricalDist S).fst {x} ≠ 0 := by
    rintro ⟨i, hi⟩ h0
    have hr : (empiricalDist S).fst.real {⟨i, hi⟩} = 0 := by simp [Measure.real, h0]
    interval_cases i
    · change (empiricalDist S).fst.real {0} = 0 at hr; linarith [hfst_0]
    · change (empiricalDist S).fst.real {1} = 0 at hr; linarith [hfst_1]
    · change (empiricalDist S).fst.real {2} = 0 at hr; linarith [hfst_2]
  have h0t : (empiricalDist S).real {(0, true)} = 1 / 6 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h1t : (empiricalDist S).real {(1, true)} = 1 / 3 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h1f : (empiricalDist S).real {(1, false)} = 1 / 6 := by
    rw [empiricalDist_finset_real_dw, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hp0 : condProbTrue (empiricalDist S) 0 = 1 := by
    rw [condProbTrue_def, h0t, hfst_0]; norm_num
  have hp1 : condProbTrue (empiricalDist S) 1 = 2 / 3 := by
    rw [condProbTrue_def, h1t, hfst_1]; norm_num
  have hNoisy : ¬ IsNoiseless (empiricalDist S) := by
    intro hN
    have hP := isFinitelySupported_empiricalDist S
    rw [isNoiseless_iff_risk_eq_zero (empiricalDist S) hP, risk_empiricalDist_eq S] at hN
    have hb1 : (bayesRiskMinimizer (empiricalDist S) 1 : ℝ) = 1 :=
      bayesRiskMinimizer_coe_of_le (by linarith)
    have hnonneg : ∀ i : Fin 6,
        0 ≤ if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
          then (1 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
    have hsum0 : (∑ i : Fin 6,
        if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
        then (1 : ℝ) else 0) = 0 :=
      (mul_eq_zero.mp hN).resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)] at hsum0
    have h3term := hsum0 3 (Finset.mem_univ 3)
    change (if Real.sign (bayesRiskMinimizer (empiricalDist S) 1 : ℝ) ≠ labelVal false
      then (1 : ℝ) else 0) = 0 at h3term
    rw [hb1, Real.sign_one, labelVal_false] at h3term
    norm_num at h3term
  refine ⟨S, hNoisy, exists_isRiskMinimizer_and_isLossless (empiricalDist S)
    (isFinitelySupported_empiricalDist S), ?_⟩
  intro h hh h_bound
  exact not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue
    (empiricalDist S) (isFinitelySupported_empiricalDist S) hh h_bound
    (hfst_ne 0) (hfst_ne 1) (by rw [hp0]; norm_num) (by rw [hp1]; norm_num)
    (by rw [hp0, hp1]; norm_num)

end IntendedDomainWitnesses

end Papers.arxiv_2001_10318
