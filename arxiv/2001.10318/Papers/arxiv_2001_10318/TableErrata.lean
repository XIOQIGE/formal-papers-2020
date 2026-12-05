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
# Compiled-Source Discrepancy Counterexamples

Formalizes explicit counterexamples on empirical distributions for the four statement discrepancies
in Table 1 (`tab:FXY_Table`), Section 3.3, and Table 2 (`tab:noisy_vs_noiseless`) of Nikolaou,
Reeve, and Brown, *Margin Maximization as Lossless Maximal Compression* (`arXiv:2001.10318v1`):

1. Unqualified `"No margin maximizer is lossless"` on noisy datasets (Section 3.3 `L423` and
   Table 2 `L460`).
2. `"Some training error minimizers are LMCs"` on every noisy dataset (Table 2 `L461`) and Table 1
   Row 8 (`L363–364`: noisy lossless + maximally compressed having $I(X; Y) = I(F; X)$).
3. Table 1 Row 2 (`L347`) and Row 6 (`L357–358`) (`Lossy` + `Maximally Compressed` having
   $I(X; Y) = I(F; X)$).
4. Table 1 Row 1 (`L345`) and Row 5 (`L354–355`) strict inequalities $H(Y) < I(X; F)$ and
   $I(X; Y) < I(F; X)$ for `Lossy + Undercompressed` models on noiseless and noisy datasets.

## Main declarations

- `Papers.arxiv_2001_10318.counterexample_noisy_marginMaximizer_isLossless`: Section 3.3 / Table 2
  discrepancy 1 counterexample.
- `Papers.arxiv_2001_10318.counterexample_noisy_no_LMC_exists`: Table 2 Row 2 & Table 1 Row 8
  counterexample.
- `Papers.arxiv_2001_10318.counterexample_lossy_maxComp_noiseless_refutes_table1_row2`,
  `Papers.arxiv_2001_10318.counterexample_lossy_maxComp_noisy_refutes_table1_row6`: Table 1
  Rows 2 & 6 counterexamples.
- `Papers.arxiv_2001_10318.counterexample_noiseless_lossy_undercompressed_lt_entropy`,
  `Papers.arxiv_2001_10318.counterexample_noisy_lossy_undercompressed_lt_mutualInfo`: Table 1
  Rows 1 & 5 strict-inequality counterexamples.

## Source correspondence

- Table 1 (`tab:FXY_Table`, `L337–367`): Rows 1, 2, 5, 6, and 8 counterexamples.
- Section 3.3 (`L423–442`) & Table 2 (`tab:noisy_vs_noiseless`, `L453–463`): noisy-data
  counterexamples.

## Formalization Notes

See `README.md#formalization-notes` for detailed source locations and repairs.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section ConcreteFiniteHelpers

private lemma aemeas_fst {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.fst : X × Bool → X) P :=
  hP.aemeasurable Prod.fst

private lemma aemeas_snd {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    AEMeasurable (Prod.snd : X × Bool → Bool) P :=
  hP.aemeasurable Prod.snd

private lemma aemeas_model {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    AEMeasurable (fun p : X × Bool ↦ f p.1) P :=
  hP.aemeasurable (fun p ↦ f p.1)

private lemma supp_fst_snd {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.1, p.2)) := by
  simpa using hP

private lemma supp_snd_fst {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, p.1)) :=
  hP.map Prod.swap

private lemma supp_model_fst {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.1)) :=
  hP.map (fun p : X × Bool ↦ (f p.1, p.1))

private lemma empiricalDist_finset_real {n : ℕ} [NeZero n] {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (S : Fin n → X × Bool) (p : X × Bool) :
    (empiricalDist S).real {p} = (n : ℝ)⁻¹ * ∑ i : Fin n, if S i = p then 1 else 0 := by
  rw [empiricalDist_real_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : S i = p <;> simp [h]

private lemma condEntropyRVSupport_fin_snd_of_counts {n : ℕ} [NeZero n] {X : Type*}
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

private lemma shannonEntropyRV_bool_snd_of_counts {n : ℕ} [NeZero n]
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Fin n → X × Bool) :
    (shannonEntropyRV (Prod.snd : X × Bool → Bool) (empiricalDist S)).toReal =
      Real.negMulLog ((empiricalDist S).snd.real {false}) +
        Real.negMulLog ((empiricalDist S).snd.real {true}) := by
  have hsnd_meas : AEMeasurable (Prod.snd : X × Bool → Bool) (empiricalDist S) :=
    (isFinitelySupported_empiricalDist S).aemeasurable Prod.snd
  have huniv : ((empiricalDist S).map (Prod.snd : X × Bool → Bool))
      ((Finset.univ : Finset Bool) : Set Bool)ᶜ = 0 := by
    rw [Finset.coe_univ, Set.compl_univ, measure_empty]
  rw [toReal_shannonEntropyRV_eq_sum hsnd_meas huniv, Fintype.sum_bool]
  have hmap : ∀ y : Bool,
      ((empiricalDist S).map (Prod.snd : X × Bool → Bool)).real {y} =
        (empiricalDist S).snd.real {y} := fun _ ↦ rfl
  rw [hmap true, hmap false, add_comm]

private lemma binEntropy_pos_of_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.binEntropy p :=
  Real.binEntropy_pos hp0 hp1

end ConcreteFiniteHelpers

section CompiledSourceCounterexamples

/-- There exists a non-degenerate noisy 6-example dataset `S : Fin 6 → Bool × Bool`
(`p(false) = 2/3` and `p(true) = 1/3`) and a model `h : Bool → Set.Icc (-1 : ℝ) 1` (`h(false) = 1`,
`h(true) = -1`) that is simultaneously a margin maximizer and lossless. -/
theorem counterexample_noisy_marginMaximizer_isLossless :
    ∃ (S : Fin 6 → Bool × Bool) (h : Bool → Set.Icc (-1 : ℝ) 1),
      ¬ IsNoiseless (empiricalDist S) ∧
      IsMarginMaximizer (empiricalDist S) (fun x ↦ (h x : ℝ)) ∧
      IsLossless (empiricalDist S) h := by
  let S : Fin 6 → Bool × Bool :=
    ![(false, true), (false, true), (false, false),
      (true, true), (true, false), (true, false)]
  let h : Bool → Set.Icc (-1 : ℝ) 1 := fun x ↦
    if x then ⟨-1, by norm_num⟩ else ⟨1, by norm_num⟩
  have hP := isFinitelySupported_empiricalDist S
  have hft : (empiricalDist S).real {(false, true)} = 1 / 3 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (false, true) := rfl
    have hs2 : S 2 = (false, false) := rfl
    have hs3 : S 3 = (true, true) := rfl
    have hs4 : S 4 = (true, false) := rfl
    have hs5 : S 5 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5]; norm_num
  have hff : (empiricalDist S).real {(false, false)} = 1 / 6 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (false, true) := rfl
    have hs2 : S 2 = (false, false) := rfl
    have hs3 : S 3 = (true, true) := rfl
    have hs4 : S 4 = (true, false) := rfl
    have hs5 : S 5 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5]; norm_num
  have htt : (empiricalDist S).real {(true, true)} = 1 / 6 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (false, true) := rfl
    have hs2 : S 2 = (false, false) := rfl
    have hs3 : S 3 = (true, true) := rfl
    have hs4 : S 4 = (true, false) := rfl
    have hs5 : S 5 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5]; norm_num
  have htf : (empiricalDist S).real {(true, false)} = 1 / 3 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (false, true) := rfl
    have hs2 : S 2 = (false, false) := rfl
    have hs3 : S 3 = (true, true) := rfl
    have hs4 : S 4 = (true, false) := rfl
    have hs5 : S 5 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3, hs4, hs5]; norm_num
  have hNoisy : ¬ IsNoiseless (empiricalDist S) := by
    intro hN
    rw [isNoiseless_iff_risk_eq_zero (empiricalDist S) hP, risk_empiricalDist_eq S] at hN
    have hb : (bayesRiskMinimizer (empiricalDist S) false : ℝ) = 1 :=
      bayesRiskMinimizer_coe_of_le (by linarith)
    have hsum0 : (∑ i : Fin 6,
        if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
        then (1 : ℝ) else 0) = 0 :=
      (mul_eq_zero.mp hN).resolve_left (by norm_num)
    have hnonneg : ∀ i : Fin 6,
        0 ≤ if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
          then (1 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)] at hsum0
    have h2 := hsum0 2 (Finset.mem_univ 2)
    change (if Real.sign (bayesRiskMinimizer (empiricalDist S) false : ℝ) ≠ labelVal false
      then (1 : ℝ) else 0) = 0 at h2
    rw [hb, Real.sign_one, labelVal_false] at h2
    norm_num at h2
  have hMargin : IsMarginMaximizer (empiricalDist S) (fun x ↦ (h x : ℝ)) := by
    refine (isMarginMaximizer_iff_pointwise (empiricalDist S) hP (fun x ↦ (h x : ℝ))).2
      ⟨fun x _ ↦ (h x).2, ?_⟩
    intro x _
    cases x
    · exact ⟨fun _ ↦ rfl, fun hlt ↦ False.elim (by linarith)⟩
    · exact ⟨fun hlt ↦ False.elim (by linarith), fun _ ↦ rfl⟩
  have hLossless : IsLossless (empiricalDist S) h := by
    rw [isLossless_empiricalDist_iff_condProbTrue_const_on_fibers]
    intro x₁ x₂ _ _ hfeq
    have hinj : ∀ a b : Bool, h a = h b → a = b := by
      intro a b hab
      cases a <;> cases b
      · rfl
      · have hval := congrArg Subtype.val hab; norm_num [h] at hval
      · have hval := congrArg Subtype.val hab; norm_num [h] at hval
      · rfl
    rw [hinj x₁ x₂ hfeq]
  exact ⟨S, h, hNoisy, hMargin, hLossless⟩

/-- There exists a non-degenerate noisy 4-example dataset `S : Fin 4 → Bool × Bool` admitting no
lossless maximal compressor: every lossless model `f` satisfies the strict inequality
$I_{\hat{\mathbb{P}}_4}(X; Y) < I_{\hat{\mathbb{P}}_4}(f(X); X)$. -/
theorem counterexample_noisy_no_LMC_exists :
    ∃ (S : Fin 4 → Bool × Bool),
      ¬ IsNoiseless (empiricalDist S) ∧
      (∀ f : Bool → Set.Icc (-1 : ℝ) 1, ¬ IsLMC (empiricalDist S) f) ∧
      (∀ f : Bool → Set.Icc (-1 : ℝ) 1, IsLossless (empiricalDist S) f →
        mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) <
          mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S)) := by
  let S : Fin 4 → Bool × Bool := ![(false, true), (true, true), (true, false), (true, false)]
  have hP := isFinitelySupported_empiricalDist S
  have hfst_f : (empiricalDist S).fst.real {false} = 1 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).1 = false := rfl
    have hs1 : (S 1).1 = true := rfl
    have hs2 : (S 2).1 = true := rfl
    have hs3 : (S 3).1 = true := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hfst_t : (empiricalDist S).fst.real {true} = 3 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).1 = false := rfl
    have hs1 : (S 1).1 = true := rfl
    have hs2 : (S 2).1 = true := rfl
    have hs3 : (S 3).1 = true := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hsnd_f : (empiricalDist S).snd.real {false} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).2 = true := rfl
    have hs1 : (S 1).2 = true := rfl
    have hs2 : (S 2).2 = false := rfl
    have hs3 : (S 3).2 = false := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hsnd_t : (empiricalDist S).snd.real {true} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).2 = true := rfl
    have hs1 : (S 1).2 = true := rfl
    have hs2 : (S 2).2 = false := rfl
    have hs3 : (S 3).2 = false := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hfst_ne_f : (empiricalDist S).fst {false} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {false} = 0 := by simp [Measure.real, h0]
    linarith
  have hfst_ne_t : (empiricalDist S).fst {true} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {true} = 0 := by simp [Measure.real, h0]
    linarith
  have htt : (empiricalDist S).real {(true, true)} = 1 / 4 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have htf : (empiricalDist S).real {(true, false)} = 1 / 2 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hft_pair : (empiricalDist S).real {(false, true)} = 1 / 4 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hp_f : condProbTrue (empiricalDist S) false = 1 := by
    rw [condProbTrue_def, hft_pair, hfst_f]; norm_num
  have hp_t : condProbTrue (empiricalDist S) true = 1 / 3 := by
    rw [condProbTrue_def, htt, hfst_t]; norm_num
  have hNoisy : ¬ IsNoiseless (empiricalDist S) := by
    intro hN
    rw [isNoiseless_iff_risk_eq_zero (empiricalDist S) hP, risk_empiricalDist_eq S] at hN
    have hb : (bayesRiskMinimizer (empiricalDist S) true : ℝ) = -1 :=
      bayesRiskMinimizer_coe_of_lt (by linarith)
    have hsum0 : (∑ i : Fin 4,
        if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
        then (1 : ℝ) else 0) = 0 :=
      (mul_eq_zero.mp hN).resolve_left (by norm_num)
    have hnonneg : ∀ i : Fin 4,
        0 ≤ if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
          then (1 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)] at hsum0
    have h1 := hsum0 1 (Finset.mem_univ 1)
    change (if Real.sign (bayesRiskMinimizer (empiricalDist S) true : ℝ) ≠ labelVal true
      then (1 : ℝ) else 0) = 0 at h1
    rw [hb, Real.sign_of_neg (by norm_num), labelVal_true] at h1
    norm_num at h1
  have hStrict : ∀ f : Bool → Set.Icc (-1 : ℝ) 1, IsLossless (empiricalDist S) f →
      mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) <
        mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) := by
    intro f hLoss
    have hne_ft : f false ≠ f true := by
      intro heq
      have hcp := (isLossless_empiricalDist_iff_condProbTrue_const_on_fibers S f).1
        hLoss false true hfst_ne_f hfst_ne_t heq
      rw [hp_f, hp_t] at hcp
      norm_num at hcp
    have hf_meas := aemeas_model (empiricalDist S) hP f
    have hfst := aemeas_fst (empiricalDist S) hP
    have hsnd := aemeas_snd (empiricalDist S) hP
    have hneI : mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) ≠ ⊤ :=
      mutualInfoRV_ne_top_of_isFinitelySupported hfst hsnd (supp_fst_snd (empiricalDist S) hP)
    have hneFX : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) ≠ ⊤ :=
      mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hfst
        (supp_model_fst (empiricalDist S) hP f)
    rw [← ENNReal.toReal_lt_toReal hneI hneFX,
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hfst hsnd
        (supp_fst_snd (empiricalDist S) hP),
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst
        (supp_model_fst (empiricalDist S) hP f),
      show (fun p : Bool × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
      condEntropyRVSupport_comp_self f hfst hP.fst, sub_zero]
    have hHX_eq_HF : (shannonEntropyRV (Prod.fst : Bool × Bool → Bool) (empiricalDist S)).toReal =
        (shannonEntropyRV (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S)).toReal := by
      have hX_univ : ((empiricalDist S).map (Prod.fst : Bool × Bool → Bool))
          ((Finset.univ : Finset Bool) : Set Bool)ᶜ = 0 := by
        rw [Finset.coe_univ, Set.compl_univ, measure_empty]
      let T : Finset (Set.Icc (-1 : ℝ) 1) := {f false, f true}
      have hf_comp_meas : AEMeasurable (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S) :=
        hf_meas
      have hT : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool)))
          (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
        rw [Measure.map_apply_of_aemeasurable hf_comp_meas T.measurableSet.compl]
        have hsub : ((f ∘ (Prod.fst : Bool × Bool → Bool)) ⁻¹'
            (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton, Function.comp_apply, Set.mem_empty_iff_false, iff_false, not_not,
            T]
          cases p.1 <;> simp
        rw [hsub, measure_empty]
      rw [toReal_shannonEntropyRV_eq_sum hfst hX_univ, Fintype.sum_bool,
        toReal_shannonEntropyRV_eq_sum hf_comp_meas hT, Finset.sum_pair hne_ft]
      have hmap_f : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool))).real {f false} =
          ((empiricalDist S).map (Prod.fst : Bool × Bool → Bool)).real {false} := by
        rw [Measure.real,
          Measure.map_apply_of_aemeasurable hf_comp_meas (measurableSet_singleton _),
          Measure.real, Measure.map_apply_of_aemeasurable hfst (measurableSet_singleton _)]
        congr 2
        ext ⟨a, b⟩
        cases a
        · simp
        · simp [hne_ft.symm]
      have hmap_t : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool))).real {f true} =
          ((empiricalDist S).map (Prod.fst : Bool × Bool → Bool)).real {true} := by
        rw [Measure.real,
          Measure.map_apply_of_aemeasurable hf_comp_meas (measurableSet_singleton _),
          Measure.real, Measure.map_apply_of_aemeasurable hfst (measurableSet_singleton _)]
        congr 2
        ext ⟨a, b⟩
        cases a
        · simp [hne_ft]
        · simp
      rw [hmap_f, hmap_t, add_comm]
    have hce_XY_pos : 0 < condEntropyRVSupport (Prod.fst : Bool × Bool → Bool) Prod.snd
        (empiricalDist S) := by
      let ρ : Measure (Bool × Bool) := (empiricalDist S).map Prod.swap
      have hSX_swap : ρ (((Finset.univ : Finset Bool) ×ˢ
          (Finset.univ : Finset Bool) : Finset (Bool × Bool)) : Set (Bool × Bool))ᶜ = 0 := by
        rw [Finset.univ_product_univ, Finset.coe_univ, Set.compl_univ, measure_empty]
      have hce_swap :
          condEntropyRVSupport (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) =
            condEntropyRVSupport (Prod.snd : Bool × Bool → Bool) Prod.fst ρ := by
        rw [condEntropyRVSupport_def, condEntropyRVSupport_def,
          Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_swap]
        rfl
      have hρ_prob : IsProbabilityMeasure ρ :=
        ⟨by
          rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
      rw [hce_swap, condEntropyRVSupport_bool_eq_sum_binEntropy hSX_swap, Fintype.sum_bool]
      have hρ_t_fst : ρ.fst.real {true} = 1 / 2 := by
        have h : ρ.fst.real {true} = (empiricalDist S).snd.real {true} := by
          rw [Measure.real, Measure.fst_apply (measurableSet_singleton true),
            Measure.map_apply measurable_swap
              ((measurableSet_singleton true).preimage measurable_fst),
            Measure.real, Measure.snd_apply (measurableSet_singleton true)]
          rfl
        rw [h, hsnd_t]
      have hρ_tt : ρ.real {(true, true)} = 1 / 4 := by
        have h : ρ.real {(true, true)} = (empiricalDist S).real {(true, true)} := by
          rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
            Measure.real]
          congr 2; ext ⟨a, b⟩; simp [Prod.swap, and_comm]
        rw [h, htt]
      have hρ_f_fst : ρ.fst.real {false} = 1 / 2 := by
        have h : ρ.fst.real {false} = (empiricalDist S).snd.real {false} := by
          rw [Measure.real, Measure.fst_apply (measurableSet_singleton false),
            Measure.map_apply measurable_swap
              ((measurableSet_singleton false).preimage measurable_fst),
            Measure.real, Measure.snd_apply (measurableSet_singleton false)]
          rfl
        rw [h, hsnd_f]
      have hρ_ft : ρ.real {(false, true)} = 1 / 2 := by
        have h : ρ.real {(false, true)} = (empiricalDist S).real {(true, false)} := by
          rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
            Measure.real]
          congr 2; ext ⟨a, b⟩; simp [Prod.swap, and_comm]
        rw [h, htf]
      rw [hρ_f_fst, hρ_ft, hρ_t_fst, hρ_tt]
      have hdiv1 : ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 := by norm_num
      have hdiv2 : ((1 / 4 : ℝ) / (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hdiv1, Real.binEntropy_one, mul_zero, add_zero, hdiv2]
      exact mul_pos (by norm_num) (binEntropy_pos_of_mem_Ioo (by norm_num) (by norm_num))
    linarith [hHX_eq_HF]
  refine ⟨S, hNoisy, fun f hf ↦ ?_, hStrict⟩
  have hne := (hStrict f hf.1).ne
  have hchain := (isLMC_iff_mutualInfo_eq (empiricalDist S) f).1 hf
  exact hne (hchain.2.symm.trans hchain.1.symm)

/-- On a noiseless 2-example dataset `S : Fin 2 → Bool × Bool` with positive mutual information
$I_{\hat{\mathbb{P}}_2}(X; Y) > 0$, a constant model `f` is both lossy and a maximal compressor and
satisfies $I_{\hat{\mathbb{P}}_2}(f(X); X) = I_{\hat{\mathbb{P}}_2}(f(X); Y) <
I_{\hat{\mathbb{P}}_2}(X; Y)$. -/
theorem counterexample_lossy_maxComp_noiseless_refutes_table1_row2 :
    ∃ (S : Fin 2 → Bool × Bool) (f : Bool → Set.Icc (-1 : ℝ) 1),
      IsNoiseless (empiricalDist S) ∧
      ¬ IsLossless (empiricalDist S) f ∧
      IsMaximalCompressor (empiricalDist S) f ∧
      mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) =
        mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.snd (empiricalDist S) ∧
      mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
        mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) := by
  let S : Fin 2 → Bool × Bool := ![(true, true), (false, false)]
  let f : Bool → Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num⟩
  have hP := isFinitelySupported_empiricalDist S
  have hfst_t : (empiricalDist S).fst.real {true} = 1 / 2 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_two]
    have hs0 : (S 0).1 = true := rfl
    have hs1 : (S 1).1 = false := rfl
    rw [hs0, hs1]; norm_num
  have hfst_f : (empiricalDist S).fst.real {false} = 1 / 2 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_two]
    have hs0 : (S 0).1 = true := rfl
    have hs1 : (S 1).1 = false := rfl
    rw [hs0, hs1]; norm_num
  have htt : (empiricalDist S).real {(true, true)} = 1 / 2 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_two]
    have hs0 : S 0 = (true, true) := rfl
    have hs1 : S 1 = (false, false) := rfl
    rw [hs0, hs1]; norm_num
  have hft : (empiricalDist S).real {(false, true)} = 0 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_two]
    have hs0 : S 0 = (true, true) := rfl
    have hs1 : S 1 = (false, false) := rfl
    rw [hs0, hs1]; norm_num
  have hp_t : condProbTrue (empiricalDist S) true = 1 := by
    rw [condProbTrue_def, htt, hfst_t]; norm_num
  have hp_f : condProbTrue (empiricalDist S) false = 0 := by
    rw [condProbTrue_def, hft, hfst_f]; norm_num
  have hfst_ne_t : (empiricalDist S).fst {true} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {true} = 0 := by simp [Measure.real, h0]
    linarith
  have hfst_ne_f : (empiricalDist S).fst {false} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {false} = 0 := by simp [Measure.real, h0]
    linarith
  have hNoiseless : IsNoiseless (empiricalDist S) := by
    rw [isNoiseless_def, condEntropyRVSupport_fin_snd_of_counts S, Fintype.sum_bool, hp_t, hp_f]
    simp
  have hLossy : ¬ IsLossless (empiricalDist S) f := by
    rw [isLossless_empiricalDist_iff_condProbTrue_const_on_fibers]
    intro hconst
    have hcp := hconst true false hfst_ne_t hfst_ne_f rfl
    rw [hp_t, hp_f] at hcp
    norm_num at hcp
  have hHF0 : (shannonEntropyRV (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S)).toReal =
      0 := by
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {⟨1, by norm_num⟩}
    have hf_meas : AEMeasurable (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S) :=
      aemeas_model (empiricalDist S) hP f
    have hT : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool)))
        (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hf_meas T.measurableSet.compl]
      have hsub : ((f ∘ (Prod.fst : Bool × Bool → Bool)) ⁻¹'
          (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = ∅ := by
        ext p; simp [T, f]
      rw [hsub, measure_empty]
    rw [toReal_shannonEntropyRV_eq_sum hf_meas hT, Finset.sum_singleton]
    have h1 : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool))).real
        {⟨1, by norm_num⟩} = 1 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _)]
      have hpre : (f ∘ (Prod.fst : Bool × Bool → Bool)) ⁻¹' {⟨1, by norm_num⟩} = Set.univ := by
        ext p; simp [f]
      rw [hpre, measure_univ, ENNReal.toReal_one]
    rw [h1, Real.negMulLog_one]
  have hFX0 : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) = 0 := by
    have hne : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) ≠ ⊤ :=
      mutualInfoRV_ne_top_of_isFinitelySupported (aemeas_model (empiricalDist S) hP f)
        (aemeas_fst (empiricalDist S) hP) (supp_model_fst (empiricalDist S) hP f)
    have hreal : (mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S)).toReal =
        0 := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport (aemeas_model (empiricalDist S) hP f)
        (aemeas_fst (empiricalDist S) hP) (supp_model_fst (empiricalDist S) hP f),
        show (fun p : Bool × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
        condEntropyRVSupport_comp_self f (aemeas_fst (empiricalDist S) hP) hP.fst, sub_zero, hHF0]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hne
  have hFY0 : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.snd (empiricalDist S) = 0 := by
    have hle := mutualInfoRV_model_snd_le_mutualInfoRV_model_fst (empiricalDist S) hP f
    rw [hFX0] at hle
    exact le_antisymm hle bot_le
  have hMax : IsMaximalCompressor (empiricalDist S) f := hFX0.trans hFY0.symm
  have hlt := (mutualInfoRV_model_fst_lt_mutualInfoRV_fst_snd_of_lossy_max (empiricalDist S)
    hP hLossy hMax).2
  rw [← hMax] at hlt
  exact ⟨S, f, hNoiseless, hLossy, hMax, hMax, hlt⟩

/-- On a noisy 4-example dataset `S : Fin 4 → Bool × Bool` with positive mutual information
$I_{\hat{\mathbb{P}}_4}(X; Y) > 0$, a constant model `f` is both lossy and a maximal compressor and
satisfies $I_{\hat{\mathbb{P}}_4}(f(X); X) = I_{\hat{\mathbb{P}}_4}(f(X); Y) <
I_{\hat{\mathbb{P}}_4}(X; Y)$. -/
theorem counterexample_lossy_maxComp_noisy_refutes_table1_row6 :
    ∃ (S : Fin 4 → Bool × Bool) (f : Bool → Set.Icc (-1 : ℝ) 1),
      ¬ IsNoiseless (empiricalDist S) ∧
      ¬ IsLossless (empiricalDist S) f ∧
      IsMaximalCompressor (empiricalDist S) f ∧
      mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) =
        mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.snd (empiricalDist S) ∧
      mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
        mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd (empiricalDist S) := by
  let S : Fin 4 → Bool × Bool := ![(false, true), (true, true), (true, false), (true, false)]
  let f : Bool → Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num⟩
  have hP := isFinitelySupported_empiricalDist S
  have hfst_f : (empiricalDist S).fst.real {false} = 1 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).1 = false := rfl
    have hs1 : (S 1).1 = true := rfl
    have hs2 : (S 2).1 = true := rfl
    have hs3 : (S 3).1 = true := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hfst_t : (empiricalDist S).fst.real {true} = 3 / 4 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_four]
    have hs0 : (S 0).1 = false := rfl
    have hs1 : (S 1).1 = true := rfl
    have hs2 : (S 2).1 = true := rfl
    have hs3 : (S 3).1 = true := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have htt : (empiricalDist S).real {(true, true)} = 1 / 4 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have htf : (empiricalDist S).real {(true, false)} = 1 / 2 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hft_pair : (empiricalDist S).real {(false, true)} = 1 / 4 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_four]
    have hs0 : S 0 = (false, true) := rfl
    have hs1 : S 1 = (true, true) := rfl
    have hs2 : S 2 = (true, false) := rfl
    have hs3 : S 3 = (true, false) := rfl
    rw [hs0, hs1, hs2, hs3]; norm_num
  have hp_f : condProbTrue (empiricalDist S) false = 1 := by
    rw [condProbTrue_def, hft_pair, hfst_f]; norm_num
  have hp_t : condProbTrue (empiricalDist S) true = 1 / 3 := by
    rw [condProbTrue_def, htt, hfst_t]; norm_num
  have hfst_ne_f : (empiricalDist S).fst {false} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {false} = 0 := by simp [Measure.real, h0]
    linarith
  have hfst_ne_t : (empiricalDist S).fst {true} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {true} = 0 := by simp [Measure.real, h0]
    linarith
  have hNoisy : ¬ IsNoiseless (empiricalDist S) := by
    intro hN
    rw [isNoiseless_iff_risk_eq_zero (empiricalDist S) hP, risk_empiricalDist_eq S] at hN
    have hb : (bayesRiskMinimizer (empiricalDist S) true : ℝ) = -1 :=
      bayesRiskMinimizer_coe_of_lt (by linarith)
    have hsum0 : (∑ i : Fin 4,
        if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
        then (1 : ℝ) else 0) = 0 :=
      (mul_eq_zero.mp hN).resolve_left (by norm_num)
    have hnonneg : ∀ i : Fin 4,
        0 ≤ if Real.sign (bayesRiskMinimizer (empiricalDist S) (S i).1 : ℝ) ≠ labelVal (S i).2
          then (1 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)] at hsum0
    have h1 := hsum0 1 (Finset.mem_univ 1)
    change (if Real.sign (bayesRiskMinimizer (empiricalDist S) true : ℝ) ≠ labelVal true
      then (1 : ℝ) else 0) = 0 at h1
    rw [hb, Real.sign_of_neg (by norm_num), labelVal_true] at h1
    norm_num at h1
  have hLossy : ¬ IsLossless (empiricalDist S) f := by
    rw [isLossless_empiricalDist_iff_condProbTrue_const_on_fibers]
    intro hconst
    have hcp := hconst false true hfst_ne_f hfst_ne_t rfl
    rw [hp_f, hp_t] at hcp
    norm_num at hcp
  have hHF0 : (shannonEntropyRV (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S)).toReal =
      0 := by
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {⟨1, by norm_num⟩}
    have hf_meas : AEMeasurable (f ∘ (Prod.fst : Bool × Bool → Bool)) (empiricalDist S) :=
      aemeas_model (empiricalDist S) hP f
    have hT : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool)))
        (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hf_meas T.measurableSet.compl]
      have hsub : ((f ∘ (Prod.fst : Bool × Bool → Bool)) ⁻¹'
          (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = ∅ := by
        ext p; simp [T, f]
      rw [hsub, measure_empty]
    rw [toReal_shannonEntropyRV_eq_sum hf_meas hT, Finset.sum_singleton]
    have h1 : ((empiricalDist S).map (f ∘ (Prod.fst : Bool × Bool → Bool))).real
        {⟨1, by norm_num⟩} = 1 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _)]
      have hpre : (f ∘ (Prod.fst : Bool × Bool → Bool)) ⁻¹' {⟨1, by norm_num⟩} = Set.univ := by
        ext p; simp [f]
      rw [hpre, measure_univ, ENNReal.toReal_one]
    rw [h1, Real.negMulLog_one]
  have hFX0 : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) = 0 := by
    have hne : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S) ≠ ⊤ :=
      mutualInfoRV_ne_top_of_isFinitelySupported (aemeas_model (empiricalDist S) hP f)
        (aemeas_fst (empiricalDist S) hP) (supp_model_fst (empiricalDist S) hP f)
    have hreal : (mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.fst (empiricalDist S)).toReal =
        0 := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport (aemeas_model (empiricalDist S) hP f)
        (aemeas_fst (empiricalDist S) hP) (supp_model_fst (empiricalDist S) hP f),
        show (fun p : Bool × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
        condEntropyRVSupport_comp_self f (aemeas_fst (empiricalDist S) hP) hP.fst, sub_zero, hHF0]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right hne
  have hFY0 : mutualInfoRV (fun p : Bool × Bool ↦ f p.1) Prod.snd (empiricalDist S) = 0 := by
    have hle := mutualInfoRV_model_snd_le_mutualInfoRV_model_fst (empiricalDist S) hP f
    rw [hFX0] at hle
    exact le_antisymm hle bot_le
  have hMax : IsMaximalCompressor (empiricalDist S) f := hFX0.trans hFY0.symm
  have hlt := (mutualInfoRV_model_fst_lt_mutualInfoRV_fst_snd_of_lossy_max (empiricalDist S)
    hP hLossy hMax).2
  rw [← hMax] at hlt
  exact ⟨S, f, hNoisy, hLossy, hMax, hMax, hlt⟩

/-- There exists a noiseless 6-example dataset `S : Fin 6 → Fin 4 × Bool` and a model `f` that is
both lossy (`¬ IsLossless`) and undercompressed (`¬ IsMaximalCompressor`, so
$I_{\hat{\mathbb{P}}_6}(f(X); Y) < I_{\hat{\mathbb{P}}_6}(f(X); X)$), yet satisfies the strict
inequality $I_{\hat{\mathbb{P}}_6}(f(X); X) < H_{\hat{\mathbb{P}}_6}(Y) =
I_{\hat{\mathbb{P}}_6}(X; Y)$. -/
theorem counterexample_noiseless_lossy_undercompressed_lt_entropy :
    ∃ (S : Fin 6 → Fin 4 × Bool) (f : Fin 4 → Set.Icc (-1 : ℝ) 1),
      IsNoiseless (empiricalDist S) ∧
      ¬ IsLossless (empiricalDist S) f ∧
      ¬ IsMaximalCompressor (empiricalDist S) f ∧
      mutualInfoRV (fun p : Fin 4 × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
        shannonEntropyRV (Prod.snd : Fin 4 × Bool → Bool) (empiricalDist S) ∧
      mutualInfoRV (Prod.fst : Fin 4 × Bool → Fin 4) Prod.snd (empiricalDist S) =
        shannonEntropyRV (Prod.snd : Fin 4 × Bool → Bool) (empiricalDist S) := by
  let S : Fin 6 → Fin 4 × Bool :=
    ![(0, true), (0, true), (1, false), (1, false), (2, true), (3, false)]
  let f : Fin 4 → Set.Icc (-1 : ℝ) 1 := fun x ↦
    if 2 ≤ x.1 then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
  have hP := isFinitelySupported_empiricalDist S
  have hS0 : S 0 = (0, true) := rfl
  have hS1 : S 1 = (0, true) := rfl
  have hS2 : S 2 = (1, false) := rfl
  have hS3 : S 3 = (1, false) := rfl
  have hS4 : S 4 = (2, true) := rfl
  have hS5 : S 5 = (3, false) := rfl
  have hfst_0 : (empiricalDist S).fst.real {0} = 1 / 3 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_1 : (empiricalDist S).fst.real {1} = 1 / 3 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_2 : (empiricalDist S).fst.real {2} = 1 / 6 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hfst_3 : (empiricalDist S).fst.real {3} = 1 / 6 := by
    rw [empiricalDist_fst_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hsnd_f : (empiricalDist S).snd.real {false} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hsnd_t : (empiricalDist S).snd.real {true} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h0t : (empiricalDist S).real {(0, true)} = 1 / 3 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h1t : (empiricalDist S).real {(1, true)} = 0 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h2t : (empiricalDist S).real {(2, true)} = 1 / 6 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have h3t : (empiricalDist S).real {(3, true)} = 0 := by
    rw [empiricalDist_finset_real, Fin.sum_univ_six]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5]; norm_num
  have hp0 : condProbTrue (empiricalDist S) 0 = 1 := by
    rw [condProbTrue_def, h0t, hfst_0]; norm_num
  have hp1 : condProbTrue (empiricalDist S) 1 = 0 := by
    rw [condProbTrue_def, h1t, hfst_1]; norm_num
  have hp2 : condProbTrue (empiricalDist S) 2 = 1 := by
    rw [condProbTrue_def, h2t, hfst_2]; norm_num
  have hp3 : condProbTrue (empiricalDist S) 3 = 0 := by
    rw [condProbTrue_def, h3t, hfst_3]; norm_num
  have hNoiseless : IsNoiseless (empiricalDist S) := by
    rw [isNoiseless_def, condEntropyRVSupport_fin_snd_of_counts S, Fin.sum_univ_four,
      hp0, hp1, hp2, hp3]
    simp
  have hfst_ne_0 : (empiricalDist S).fst {0} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {0} = 0 := by simp [Measure.real, h0]
    linarith
  have hfst_ne_1 : (empiricalDist S).fst {1} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {1} = 0 := by simp [Measure.real, h0]
    linarith
  have hLossy : ¬ IsLossless (empiricalDist S) f := by
    rw [isLossless_empiricalDist_iff_condProbTrue_const_on_fibers]
    intro hconst
    have hcp := hconst 0 1 hfst_ne_0 hfst_ne_1 rfl
    rw [hp0, hp1] at hcp
    norm_num at hcp
  let sPos : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let sNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  have hsne : sPos ≠ sNeg := by
    intro h; have h' := congrArg Subtype.val h; norm_num [sPos, sNeg] at h'
  have hf_meas := aemeas_model (empiricalDist S) hP f
  have hfst := aemeas_fst (empiricalDist S) hP
  have hsnd := aemeas_snd (empiricalDist S) hP
  have hmap_pos : ((empiricalDist S).map (fun p : Fin 4 × Bool ↦ f p.1)).real {sPos} = 1 / 3 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _),
      ← Measure.real, empiricalDist_real_apply, Fin.sum_univ_six]
    have hi : ∀ i : Fin 6,
        (((fun p : Fin 4 × Bool ↦ f p.1) ⁻¹' {sPos}).indicator (fun _ ↦ (1 : ℝ)) (S i)) =
          if f (S i).1 = sPos then 1 else 0 := fun i ↦ by
      by_cases h : f (S i).1 = sPos <;> simp [h]
    simp_rw [hi]
    have hf0 : f (S 0).1 ≠ sPos := hsne.symm
    have hf1 : f (S 1).1 ≠ sPos := hsne.symm
    have hf2 : f (S 2).1 ≠ sPos := hsne.symm
    have hf3 : f (S 3).1 ≠ sPos := hsne.symm
    have hf4 : f (S 4).1 = sPos := rfl
    have hf5 : f (S 5).1 = sPos := rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf0), ite_eq_right_of_eq_false _ _ (eq_false hf1),
      ite_eq_right_of_eq_false _ _ (eq_false hf2), ite_eq_right_of_eq_false _ _ (eq_false hf3),
      ite_eq_left_of_eq_true _ _ (eq_true hf4), ite_eq_left_of_eq_true _ _ (eq_true hf5)]
    norm_num
  have hmap_neg : ((empiricalDist S).map (fun p : Fin 4 × Bool ↦ f p.1)).real {sNeg} = 2 / 3 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _),
      ← Measure.real, empiricalDist_real_apply, Fin.sum_univ_six]
    have hi : ∀ i : Fin 6,
        (((fun p : Fin 4 × Bool ↦ f p.1) ⁻¹' {sNeg}).indicator (fun _ ↦ (1 : ℝ)) (S i)) =
          if f (S i).1 = sNeg then 1 else 0 := fun i ↦ by
      by_cases h : f (S i).1 = sNeg <;> simp [h]
    simp_rw [hi]
    have hf0 : f (S 0).1 = sNeg := rfl
    have hf1 : f (S 1).1 = sNeg := rfl
    have hf2 : f (S 2).1 = sNeg := rfl
    have hf3 : f (S 3).1 = sNeg := rfl
    have hf4 : f (S 4).1 ≠ sNeg := hsne
    have hf5 : f (S 5).1 ≠ sNeg := hsne
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf0), ite_eq_left_of_eq_true _ _ (eq_true hf1),
      ite_eq_left_of_eq_true _ _ (eq_true hf2), ite_eq_left_of_eq_true _ _ (eq_true hf3),
      ite_eq_right_of_eq_false _ _ (eq_false hf4), ite_eq_right_of_eq_false _ _ (eq_false hf5)]
    norm_num
  have hHF : (shannonEntropyRV (f ∘ (Prod.fst : Fin 4 × Bool → Fin 4)) (empiricalDist S)).toReal =
      Real.binEntropy (1 / 3 : ℝ) := by
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {sPos, sNeg}
    have hf_comp_meas : AEMeasurable (f ∘ (Prod.fst : Fin 4 × Bool → Fin 4)) (empiricalDist S) :=
      hf_meas
    have hT : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 4 × Bool → Fin 4)))
        (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hf_comp_meas T.measurableSet.compl]
      have hsub : ((f ∘ (Prod.fst : Fin 4 × Bool → Fin 4)) ⁻¹'
          (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = ∅ := by
        ext ⟨⟨i, hi⟩, b⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, Function.comp_apply, Set.mem_empty_iff_false, iff_false, not_not, T]
        interval_cases i <;>
          [exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
      rw [hsub, measure_empty]
    rw [toReal_shannonEntropyRV_eq_sum hf_comp_meas hT, Finset.sum_pair hsne]
    have hpos_eq : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 4 × Bool → Fin 4))).real {sPos} =
        1 / 3 := hmap_pos
    have hneg_eq : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 4 × Bool → Fin 4))).real {sNeg} =
        2 / 3 := hmap_neg
    rw [hpos_eq, hneg_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 2; norm_num
  have hFY_zero : (mutualInfoRV (fun p : Fin 4 × Bool ↦ f p.1) Prod.snd
      (empiricalDist S)).toReal = 0 := by
    rw [mutualInfoRV_comm hf_meas hsnd,
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd hf_meas
        (hP.map fun p ↦ (p.2, f p.1)),
      shannonEntropyRV_bool_snd_of_counts S, hsnd_f, hsnd_t]
    let ρF : Measure (Set.Icc (-1 : ℝ) 1 × Bool) := (empiricalDist S).map fun p ↦ (f p.1, p.2)
    have hρF_prob : IsProbabilityMeasure ρF :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {sPos, sNeg}
    have hρF_supp : ρF ((T ×ˢ (Finset.univ : Finset Bool) :
        Finset (Set.Icc (-1 : ℝ) 1 × Bool)) : Set (Set.Icc (-1 : ℝ) 1 × Bool))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
        (T ×ˢ Finset.univ).measurableSet.compl]
      have hsub : ((fun p : Fin 4 × Bool ↦ (f p.1, p.2)) ⁻¹'
          ((T ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _)ᶜ) = ∅ := by
        ext ⟨⟨i, hi⟩, b⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false, not_not, T]
        interval_cases i <;>
          [exact Or.inr rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
      rw [hsub, measure_empty]
    have hce_eq : condEntropyRVSupport (Prod.snd : Fin 4 × Bool → Bool)
        (fun p ↦ f p.1) (empiricalDist S) =
        condEntropyRVSupport (Prod.snd : Set.Icc (-1 : ℝ) 1 × Bool → Bool) Prod.fst ρF := by
      rw [condEntropyRVSupport_def, condEntropyRVSupport_def]
      congr 1
      exact (AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2)))).symm
    rw [hce_eq, condEntropyRVSupport_bool_eq_sum_binEntropy hρF_supp, Finset.sum_pair hsne]
    have hρF_pos_fst : ρF.fst.real {sPos} = 1 / 3 := by
      have h : ρF.fst = (empiricalDist S).map (fun p : Fin 4 × Bool ↦ f p.1) := by
        rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]; rfl
      rw [h, hmap_pos]
    have hρF_neg_fst : ρF.fst.real {sNeg} = 2 / 3 := by
      have h : ρF.fst = (empiricalDist S).map (fun p : Fin 4 × Bool ↦ f p.1) := by
        rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]; rfl
      rw [h, hmap_neg]
    have hρF_pos_t : ρF.real {(sPos, true)} = 1 / 6 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2))) (measurableSet_singleton _), ← Measure.real]
      have hpre : (fun p : Fin 4 × Bool ↦ (f p.1, p.2)) ⁻¹' {(sPos, true)} =
          {(2, true)} ∪ {(3, true)} := by
        ext ⟨⟨i, hi⟩, b⟩
        interval_cases i <;> cases b
        · change (sNeg, false) = (sPos, true) ↔ ((0 : Fin 4), false) ∈ _; simp
        · change (sNeg, true) = (sPos, true) ↔ ((0 : Fin 4), true) ∈ _; simp [hsne.symm]
        · change (sNeg, false) = (sPos, true) ↔ ((1 : Fin 4), false) ∈ _; simp
        · change (sNeg, true) = (sPos, true) ↔ ((1 : Fin 4), true) ∈ _; simp [hsne.symm]
        · change (sPos, false) = (sPos, true) ↔ ((2 : Fin 4), false) ∈ _; simp
        · change (sPos, true) = (sPos, true) ↔ ((2 : Fin 4), true) ∈ _; simp
        · change (sPos, false) = (sPos, true) ↔ ((3 : Fin 4), false) ∈ _; simp
        · change (sPos, true) = (sPos, true) ↔ ((3 : Fin 4), true) ∈ _; simp
      rw [hpre, Measure.real, measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real,
        ← Measure.real, h2t, h3t, add_zero]
    have hρF_neg_t : ρF.real {(sNeg, true)} = 1 / 3 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2))) (measurableSet_singleton _), ← Measure.real]
      have hpre : (fun p : Fin 4 × Bool ↦ (f p.1, p.2)) ⁻¹' {(sNeg, true)} =
          {(0, true)} ∪ {(1, true)} := by
        ext ⟨⟨i, hi⟩, b⟩
        interval_cases i <;> cases b
        · change (sNeg, false) = (sNeg, true) ↔ ((0 : Fin 4), false) ∈ _; simp
        · change (sNeg, true) = (sNeg, true) ↔ ((0 : Fin 4), true) ∈ _; simp
        · change (sNeg, false) = (sNeg, true) ↔ ((1 : Fin 4), false) ∈ _; simp
        · change (sNeg, true) = (sNeg, true) ↔ ((1 : Fin 4), true) ∈ _; simp
        · change (sPos, false) = (sNeg, true) ↔ ((2 : Fin 4), false) ∈ _; simp [hsne]
        · change (sPos, true) = (sNeg, true) ↔ ((2 : Fin 4), true) ∈ _; simp [hsne]
        · change (sPos, false) = (sNeg, true) ↔ ((3 : Fin 4), false) ∈ _; simp [hsne]
        · change (sPos, true) = (sNeg, true) ↔ ((3 : Fin 4), true) ∈ _; simp [hsne]
      rw [hpre, Measure.real, measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real,
        ← Measure.real, h0t, h1t, add_zero]
    rw [hρF_pos_fst, hρF_pos_t, hρF_neg_fst, hρF_neg_t]
    have hd1 : (1 / 6 : ℝ) / (1 / 3 : ℝ) = 2⁻¹ := by norm_num
    have hd2 : (1 / 3 : ℝ) / (2 / 3 : ℝ) = 2⁻¹ := by norm_num
    rw [hd1, hd2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hsub2 : (1 - (2⁻¹ : ℝ)) = 1 / 2 := by norm_num
    have hinv2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [hsub2, hinv2]
    ring
  have hFX_real : (mutualInfoRV (fun p : Fin 4 × Bool ↦ f p.1) Prod.fst
      (empiricalDist S)).toReal = Real.binEntropy (1 / 3 : ℝ) := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst
      (supp_model_fst (empiricalDist S) hP f),
      show (fun p : Fin 4 × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
      condEntropyRVSupport_comp_self f hfst hP.fst, sub_zero, hHF]
  have hUnder : ¬ IsMaximalCompressor (empiricalDist S) f := by
    rw [isMaximalCompressor_def]
    intro heq
    have htr := congrArg ENNReal.toReal heq
    rw [hFX_real, hFY_zero] at htr
    exact (binEntropy_pos_of_mem_Ioo (by norm_num) (by norm_num)).ne' htr
  have hHY_real : (shannonEntropyRV (Prod.snd : Fin 4 × Bool → Bool) (empiricalDist S)).toReal =
      Real.log 2 := by
    rw [shannonEntropyRV_bool_snd_of_counts S, hsnd_f, hsnd_t, Real.negMulLog, one_div,
      Real.log_inv]
    ring
  have hStrictLt : mutualInfoRV (fun p : Fin 4 × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
      shannonEntropyRV (Prod.snd : Fin 4 × Bool → Bool) (empiricalDist S) := by
    have hneFX := mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hfst
      (supp_model_fst (empiricalDist S) hP f)
    have hneHY := shannonEntropyRV_ne_top_of_isFinitelySupported hsnd hP.snd
    rw [← ENNReal.toReal_lt_toReal hneFX hneHY, hFX_real, hHY_real,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have hsub : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
    rw [hsub, Real.log_div one_ne_zero (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have halg : -(1 / 3 : ℝ) * (0 - Real.log 3) + -(2 / 3 : ℝ) * (Real.log 2 - Real.log 3) <
        Real.log 2 ↔ 3 * Real.log 3 < 5 * Real.log 2 := by
      constructor <;> intro h <;> linarith
    rw [halg]
    have hlog3 : 3 * Real.log 3 = Real.log (27 : ℝ) := by
      have : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : 5 * Real.log 2 = Real.log (32 : ℝ) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog3, hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨S, f, hNoiseless, hLossy, hUnder, hStrictLt,
    (mutualInfoRV_fst_snd_eq_shannonEntropyRV_snd_iff (empiricalDist S) hP).2 hNoiseless⟩

/-- There exists a noisy 10-example dataset `S : Fin 10 → Fin 3 × Bool` and a model `f` that is
both lossy (`¬ IsLossless`) and undercompressed (`¬ IsMaximalCompressor`, so
$I_{\hat{\mathbb{P}}_{10}}(f(X); Y) < I_{\hat{\mathbb{P}}_{10}}(f(X); X)$), yet satisfies the
strict inequality $I_{\hat{\mathbb{P}}_{10}}(f(X); X) < I_{\hat{\mathbb{P}}_{10}}(X; Y)$. -/
theorem counterexample_noisy_lossy_undercompressed_lt_mutualInfo :
    ∃ (S : Fin 10 → Fin 3 × Bool) (f : Fin 3 → Set.Icc (-1 : ℝ) 1),
      ¬ IsNoiseless (empiricalDist S) ∧
      ¬ IsLossless (empiricalDist S) f ∧
      ¬ IsMaximalCompressor (empiricalDist S) f ∧
      mutualInfoRV (fun p : Fin 3 × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
        mutualInfoRV (Prod.fst : Fin 3 × Bool → Fin 3) Prod.snd (empiricalDist S) := by
  let S : Fin 10 → Fin 3 × Bool := fun i ↦
    if i.1 < 4 then (0, true)
    else if i.1 < 8 then (1, false)
    else if i.1 = 8 then (2, true)
    else (2, false)
  let f : Fin 3 → Set.Icc (-1 : ℝ) 1 := fun x ↦
    if x = 2 then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
  have hP := isFinitelySupported_empiricalDist S
  have hsum10 : ∀ g : Fin 10 → ℝ,
      ∑ i : Fin 10, g i =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g ↦ by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_two]
    have h1 : Fin.succ (0 : Fin 9) = 1 := rfl
    have h2 : (Fin.succ (0 : Fin 8)).succ = 2 := rfl
    have h3 : (Fin.succ (0 : Fin 7)).succ.succ = 3 := rfl
    have h4 : (Fin.succ (0 : Fin 6)).succ.succ.succ = 4 := rfl
    have h5 : (Fin.succ (0 : Fin 5)).succ.succ.succ.succ = 5 := rfl
    have h6 : (Fin.succ (0 : Fin 4)).succ.succ.succ.succ.succ = 6 := rfl
    have h7 : (Fin.succ (0 : Fin 3)).succ.succ.succ.succ.succ.succ = 7 := rfl
    have h8 : (Fin.succ (0 : Fin 2)).succ.succ.succ.succ.succ.succ.succ = 8 := rfl
    have h9 : (Fin.succ (1 : Fin 2)).succ.succ.succ.succ.succ.succ.succ = 9 := rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    ring
  have hS0 : S 0 = (0, true) := rfl
  have hS1 : S 1 = (0, true) := rfl
  have hS2 : S 2 = (0, true) := rfl
  have hS3 : S 3 = (0, true) := rfl
  have hS4 : S 4 = (1, false) := rfl
  have hS5 : S 5 = (1, false) := rfl
  have hS6 : S 6 = (1, false) := rfl
  have hS7 : S 7 = (1, false) := rfl
  have hS8 : S 8 = (2, true) := rfl
  have hS9 : S 9 = (2, false) := rfl
  have hfst_0 : (empiricalDist S).fst.real {0} = 2 / 5 := by
    rw [empiricalDist_fst_real_singleton, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have hfst_1 : (empiricalDist S).fst.real {1} = 2 / 5 := by
    rw [empiricalDist_fst_real_singleton, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have hfst_2 : (empiricalDist S).fst.real {2} = 1 / 5 := by
    rw [empiricalDist_fst_real_singleton, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have hsnd_f : (empiricalDist S).snd.real {false} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have hsnd_t : (empiricalDist S).snd.real {true} = 1 / 2 := by
    rw [empiricalDist_snd_real_singleton, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have h0t : (empiricalDist S).real {(0, true)} = 2 / 5 := by
    rw [empiricalDist_finset_real, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have h1t : (empiricalDist S).real {(1, true)} = 0 := by
    rw [empiricalDist_finset_real, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have h2t : (empiricalDist S).real {(2, true)} = 1 / 10 := by
    rw [empiricalDist_finset_real, hsum10]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  have hp0 : condProbTrue (empiricalDist S) 0 = 1 := by
    rw [condProbTrue_def, h0t, hfst_0]; norm_num
  have hp1 : condProbTrue (empiricalDist S) 1 = 0 := by
    rw [condProbTrue_def, h1t, hfst_1]; norm_num
  have hp2 : condProbTrue (empiricalDist S) 2 = 1 / 2 := by
    rw [condProbTrue_def, h2t, hfst_2]; norm_num
  have hfst_ne_0 : (empiricalDist S).fst {0} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {0} = 0 := by simp [Measure.real, h0]
    linarith
  have hfst_ne_1 : (empiricalDist S).fst {1} ≠ 0 := fun h0 ↦ by
    have : (empiricalDist S).fst.real {1} = 0 := by simp [Measure.real, h0]
    linarith
  have hNoisy : ¬ IsNoiseless (empiricalDist S) := by
    rw [isNoiseless_def, condEntropyRVSupport_fin_snd_of_counts S, Fin.sum_univ_three,
      hp0, hp1, hp2, hfst_0, hfst_1, hfst_2]
    have hpos : 0 < (1 / 5 : ℝ) * Real.binEntropy (1 / 2 : ℝ) :=
      mul_pos (by norm_num) (binEntropy_pos_of_mem_Ioo (by norm_num) (by norm_num))
    simp only [Real.binEntropy_one, Real.binEntropy_zero, mul_zero, add_zero, zero_add]
    exact hpos.ne'
  have hLossy : ¬ IsLossless (empiricalDist S) f := by
    rw [isLossless_empiricalDist_iff_condProbTrue_const_on_fibers]
    intro hconst
    have hcp := hconst 0 1 hfst_ne_0 hfst_ne_1 rfl
    rw [hp0, hp1] at hcp
    norm_num at hcp
  let sPos : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let sNeg : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  have hsne : sPos ≠ sNeg := by
    intro h; have h' := congrArg Subtype.val h; norm_num [sPos, sNeg] at h'
  have hf_meas := aemeas_model (empiricalDist S) hP f
  have hfst := aemeas_fst (empiricalDist S) hP
  have hsnd := aemeas_snd (empiricalDist S) hP
  have hmap_pos : ((empiricalDist S).map (fun p : Fin 3 × Bool ↦ f p.1)).real {sPos} = 1 / 5 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _),
      ← Measure.real]
    have hpre : (fun p : Fin 3 × Bool ↦ f p.1) ⁻¹' {sPos} =
        (Prod.fst : Fin 3 × Bool → Fin 3) ⁻¹' {2} := by
      ext ⟨⟨i, hi⟩, b⟩
      interval_cases i
      · change sNeg = sPos ↔ (0 : Fin 3) = 2; simp [hsne.symm]
      · change sNeg = sPos ↔ (1 : Fin 3) = 2; simp [hsne.symm]
      · change sPos = sPos ↔ (2 : Fin 3) = 2; simp
    rw [hpre]
    have h2 : (empiricalDist S).real ((Prod.fst : Fin 3 × Bool → Fin 3) ⁻¹' {2}) =
        (empiricalDist S).fst.real {2} := by
      rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton 2)]
    rw [h2, hfst_2]
  have hmap_neg : ((empiricalDist S).map (fun p : Fin 3 × Bool ↦ f p.1)).real {sNeg} = 4 / 5 := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf_meas (measurableSet_singleton _),
      ← Measure.real, empiricalDist_real_apply, hsum10]
    have hi : ∀ i : Fin 10,
        (((fun p : Fin 3 × Bool ↦ f p.1) ⁻¹' {sNeg}).indicator (fun _ ↦ (1 : ℝ)) (S i)) =
          if f (S i).1 = sNeg then 1 else 0 := fun i ↦ by
      by_cases h : f (S i).1 = sNeg <;> simp [h]
    simp_rw [hi]
    have h0 : f (S 0).1 = sNeg := rfl
    have h1 : f (S 1).1 = sNeg := rfl
    have h2 : f (S 2).1 = sNeg := rfl
    have h3 : f (S 3).1 = sNeg := rfl
    have h4 : f (S 4).1 = sNeg := rfl
    have h5 : f (S 5).1 = sNeg := rfl
    have h6 : f (S 6).1 = sNeg := rfl
    have h7 : f (S 7).1 = sNeg := rfl
    have h8 : f (S 8).1 ≠ sNeg := hsne
    have h9 : f (S 9).1 ≠ sNeg := hsne
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h3),
      ite_eq_left_of_eq_true _ _ (eq_true h4), ite_eq_left_of_eq_true _ _ (eq_true h5),
      ite_eq_left_of_eq_true _ _ (eq_true h6), ite_eq_left_of_eq_true _ _ (eq_true h7),
      ite_eq_right_of_eq_false _ _ (eq_false h8), ite_eq_right_of_eq_false _ _ (eq_false h9)]
    norm_num
  have hHF : (shannonEntropyRV (f ∘ (Prod.fst : Fin 3 × Bool → Fin 3)) (empiricalDist S)).toReal =
      Real.binEntropy (1 / 5 : ℝ) := by
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {sPos, sNeg}
    have hf_comp_meas : AEMeasurable (f ∘ (Prod.fst : Fin 3 × Bool → Fin 3)) (empiricalDist S) :=
      hf_meas
    have hT : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 3 × Bool → Fin 3)))
        (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hf_comp_meas T.measurableSet.compl]
      have hsub : ((f ∘ (Prod.fst : Fin 3 × Bool → Fin 3)) ⁻¹'
          (T : Set (Set.Icc (-1 : ℝ) 1))ᶜ) = ∅ := by
        ext ⟨⟨i, hi⟩, b⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, Function.comp_apply, Set.mem_empty_iff_false, iff_false, not_not, T]
        interval_cases i
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      rw [hsub, measure_empty]
    rw [toReal_shannonEntropyRV_eq_sum hf_comp_meas hT, Finset.sum_pair hsne]
    have hpos_eq : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 3 × Bool → Fin 3))).real {sPos} =
        1 / 5 := hmap_pos
    have hneg_eq : ((empiricalDist S).map (f ∘ (Prod.fst : Fin 3 × Bool → Fin 3))).real {sNeg} =
        4 / 5 := hmap_neg
    rw [hpos_eq, hneg_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 2; norm_num
  have hFY_zero : (mutualInfoRV (fun p : Fin 3 × Bool ↦ f p.1) Prod.snd
      (empiricalDist S)).toReal = 0 := by
    rw [mutualInfoRV_comm hf_meas hsnd,
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd hf_meas
        (hP.map fun p ↦ (p.2, f p.1)),
      shannonEntropyRV_bool_snd_of_counts S, hsnd_f, hsnd_t]
    let ρF : Measure (Set.Icc (-1 : ℝ) 1 × Bool) := (empiricalDist S).map fun p ↦ (f p.1, p.2)
    have hρF_prob : IsProbabilityMeasure ρF :=
      ⟨by
        rw [Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
          MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let T : Finset (Set.Icc (-1 : ℝ) 1) := {sPos, sNeg}
    have hρF_supp : ρF ((T ×ˢ (Finset.univ : Finset Bool) :
        Finset (Set.Icc (-1 : ℝ) 1 × Bool)) : Set (Set.Icc (-1 : ℝ) 1 × Bool))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
        (T ×ˢ Finset.univ).measurableSet.compl]
      have hsub : ((fun p : Fin 3 × Bool ↦ (f p.1, p.2)) ⁻¹'
          ((T ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _)ᶜ) = ∅ := by
        ext ⟨⟨i, hi⟩, b⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false, not_not, T]
        interval_cases i
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      rw [hsub, measure_empty]
    have hce_eq : condEntropyRVSupport (Prod.snd : Fin 3 × Bool → Bool)
        (fun p ↦ f p.1) (empiricalDist S) =
        condEntropyRVSupport (Prod.snd : Set.Icc (-1 : ℝ) 1 × Bool → Bool) Prod.fst ρF := by
      rw [condEntropyRVSupport_def, condEntropyRVSupport_def]
      congr 1
      have hmap : ((empiricalDist S).map fun ω : Fin 3 × Bool ↦ (ω.2, f ω.1)) =
          ρF.map Prod.swap := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
          (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]
        rfl
      exact hmap
    rw [hce_eq, condEntropyRVSupport_bool_eq_sum_binEntropy hρF_supp, Finset.sum_pair hsne]
    have hρF_pos_fst : ρF.fst.real {sPos} = 1 / 5 := by
      have h : ρF.fst = (empiricalDist S).map (fun p : Fin 3 × Bool ↦ f p.1) := by
        rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]
        rfl
      rw [h, hmap_pos]
    have hρF_neg_fst : ρF.fst.real {sNeg} = 4 / 5 := by
      have h : ρF.fst = (empiricalDist S).map (fun p : Fin 3 × Bool ↦ f p.1) := by
        rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
          (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]
        rfl
      rw [h, hmap_neg]
    have hρF_pos_t : ρF.real {(sPos, true)} = 1 / 10 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2))) (measurableSet_singleton _), ← Measure.real]
      have hpre : (fun p : Fin 3 × Bool ↦ (f p.1, p.2)) ⁻¹' {(sPos, true)} = {(2, true)} := by
        ext ⟨⟨i, hi⟩, b⟩
        interval_cases i <;> cases b
        · change (sNeg, false) = (sPos, true) ↔ ((0 : Fin 3), false) = (2, true); simp
        · change (sNeg, true) = (sPos, true) ↔ ((0 : Fin 3), true) = (2, true); simp [hsne.symm]
        · change (sNeg, false) = (sPos, true) ↔ ((1 : Fin 3), false) = (2, true); simp
        · change (sNeg, true) = (sPos, true) ↔ ((1 : Fin 3), true) = (2, true); simp [hsne.symm]
        · change (sPos, false) = (sPos, true) ↔ ((2 : Fin 3), false) = (2, true); simp
        · change (sPos, true) = (sPos, true) ↔ ((2 : Fin 3), true) = (2, true); simp
      rw [hpre, h2t]
    have hρF_neg_t : ρF.real {(sNeg, true)} = 2 / 5 := by
      rw [Measure.real, Measure.map_apply_of_aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2))) (measurableSet_singleton _), ← Measure.real]
      have hpre : (fun p : Fin 3 × Bool ↦ (f p.1, p.2)) ⁻¹' {(sNeg, true)} = {(0, true)} ∪
          {(1, true)} := by
        ext ⟨⟨i, hi⟩, b⟩
        interval_cases i <;> cases b
        · change (sNeg, false) = (sNeg, true) ↔ ((0 : Fin 3), false) ∈ _; simp
        · change (sNeg, true) = (sNeg, true) ↔ ((0 : Fin 3), true) ∈ _; simp
        · change (sNeg, false) = (sNeg, true) ↔ ((1 : Fin 3), false) ∈ _; simp
        · change (sNeg, true) = (sNeg, true) ↔ ((1 : Fin 3), true) ∈ _; simp
        · change (sPos, false) = (sNeg, true) ↔ ((2 : Fin 3), false) ∈ _; simp [hsne]
        · change (sPos, true) = (sNeg, true) ↔ ((2 : Fin 3), true) ∈ _; simp [hsne]
      rw [hpre, Measure.real, measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real,
        ← Measure.real, h0t, h1t, add_zero]
    rw [hρF_pos_fst, hρF_pos_t, hρF_neg_fst, hρF_neg_t]
    have hd1 : (1 / 10 : ℝ) / (1 / 5 : ℝ) = 2⁻¹ := by norm_num
    have hd2 : (2 / 5 : ℝ) / (4 / 5 : ℝ) = 2⁻¹ := by norm_num
    rw [hd1, hd2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hsub2 : (1 - (2⁻¹ : ℝ)) = 1 / 2 := by norm_num
    have hinv2 : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [hsub2, hinv2]
    ring
  have hFX_real : (mutualInfoRV (fun p : Fin 3 × Bool ↦ f p.1) Prod.fst
      (empiricalDist S)).toReal = Real.binEntropy (1 / 5 : ℝ) := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hf_meas hfst
      (supp_model_fst (empiricalDist S) hP f),
      show (fun p : Fin 3 × Bool ↦ f p.1) = f ∘ Prod.fst from rfl,
      condEntropyRVSupport_comp_self f hfst hP.fst, sub_zero, hHF]
  have hUnder : ¬ IsMaximalCompressor (empiricalDist S) f := by
    rw [isMaximalCompressor_def]
    intro heq
    have htr := congrArg ENNReal.toReal heq
    rw [hFX_real, hFY_zero] at htr
    exact (binEntropy_pos_of_mem_Ioo (by norm_num) (by norm_num)).ne' htr
  have hXY_real : (mutualInfoRV (Prod.fst : Fin 3 × Bool → Fin 3) Prod.snd
      (empiricalDist S)).toReal = (4 / 5 : ℝ) * Real.log 2 := by
    rw [mutualInfoRV_comm hfst hsnd,
      toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd hfst
        (supp_snd_fst (empiricalDist S) hP),
      shannonEntropyRV_bool_snd_of_counts S, hsnd_f, hsnd_t,
      condEntropyRVSupport_fin_snd_of_counts S, Fin.sum_univ_three,
      hp0, hp1, hp2, hfst_0, hfst_1, hfst_2,
      Real.binEntropy_one, Real.binEntropy_zero]
    have hhalf : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    rw [hhalf, Real.binEntropy_two_inv, Real.negMulLog, Real.log_inv]
    ring
  have hStrictLt : mutualInfoRV (fun p : Fin 3 × Bool ↦ f p.1) Prod.fst (empiricalDist S) <
      mutualInfoRV (Prod.fst : Fin 3 × Bool → Fin 3) Prod.snd (empiricalDist S) := by
    have hneFX := mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hfst
      (supp_model_fst (empiricalDist S) hP f)
    have hneXY := mutualInfoRV_ne_top_of_isFinitelySupported hfst hsnd
      (supp_fst_snd (empiricalDist S) hP)
    rw [← ENNReal.toReal_lt_toReal hneFX hneXY, hFX_real, hXY_real,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have hsub : (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hsub, Real.log_div one_ne_zero (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, h4, Real.log_pow]
    push_cast
    have halg : -(1 / 5 : ℝ) * (0 - Real.log 5) +
        -(2 ^ 2 / 5 : ℝ) * (2 * Real.log 2 - Real.log 5) <
        (2 ^ 2 / 5 : ℝ) * Real.log 2 ↔ 5 * Real.log 5 < 12 * Real.log 2 := by
      constructor <;> intro h <;> linarith
    rw [halg]
    have hlog5 : 5 * Real.log 5 = Real.log (3125 : ℝ) := by
      have : (3125 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hlog2 : 12 * Real.log 2 = Real.log (4096 : ℝ) := by
      have : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    rw [hlog5, hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact ⟨S, f, hNoisy, hLossy, hUnder, hStrictLt⟩

end CompiledSourceCounterexamples

end Papers.arxiv_2001_10318
