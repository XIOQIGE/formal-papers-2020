/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Peng, Weiyu Li, Qing Ling,
   "Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying
   Networks", arXiv:2005.06276, https://arxiv.org/abs/2005.06276. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2005_06276.Consensus
public import Papers.arxiv_2005_06276.Defs
public import Papers.arxiv_2005_06276.Recurrence

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Convergence Analysis over Time-Varying Networks

Formalization of the time-varying convergence and robustness analysis of Peng, Li, and Ling
(`arXiv:2005.06276`, Algorithm 2, Theorems 5–6, Appendices E–F), proved under standard Lean
axioms.

## Main declarations

* `timeVarying_one_step_pointwise_bound`: pointwise-in-`ω` one-step descent inequality
  (Eqs. (E.1)–(E.10)) over a time-varying graph without requiring sign antisymmetry on
  instantaneous regular edges.
* `theorem5_timeVarying_convergence`, `theorem5_timeVarying_convergence_det_init`,
  `theorem5_timeVarying_convergence_ae`: Theorem 5 (Eqs. (14)–(15)), both for a fixed graph
  realization and almost surely over random graph sequences under `IsEmpiricalGraphLimit`
  (Assumption 2).
* `theorem6_timeVarying_large_lambda`, `theorem6_timeVarying_small_lambda`,
  `theorem6_timeVarying_large_lambda_ae`, `theorem6_timeVarying_small_lambda_ae`: Theorem 6
  (Eqs. (16)–(17)), combining Theorems 4 and 5 for both large (`λ ≥ λ₀`) and small (`λ < λ₀`)
  TV penalty regimes.

## Source correspondence

From `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17):

* Section 2.2: Algorithm 2 and Byzantine-corrupted update Eq. (9).
* Section 3.2: all-possible-neighbor set $\mathcal{R}_i$, Theorem 5 (Eqs. (14)–(15)), and
  Theorem 6 (Eqs. (16)–(17)).
* Appendix E: Eqs. (E.1)–(E.10).
* Appendix F: proof of Theorem 6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2005_06276

/-! ### Part 1: Algebraic helpers and TV subgradient bounds -/

section AlgebraicHelpers

private lemma norm_sq_add_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

private lemma neg_two_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eps : ℝ} (heps : 0 < eps) (v w : E) :
    -2 * ⟪v, w⟫ ≤ (eps / 2) * ‖w‖ ^ 2 + (2 / eps) * ‖v‖ ^ 2 := by
  have hcs : -⟪v, w⟫ ≤ ‖v‖ * ‖w‖ := (neg_le_abs ⟪v, w⟫).trans (abs_real_inner_le_norm v w)
  have hsq : 0 ≤ (eps * ‖w‖ - 2 * ‖v‖) ^ 2 := sq_nonneg _
  have hmul :
      2 * ‖v‖ * ‖w‖ * (2 * eps) ≤ ((eps / 2) * ‖w‖ ^ 2 + (2 / eps) * ‖v‖ ^ 2) * (2 * eps) := by
    have heq :
        ((eps / 2) * ‖w‖ ^ 2 + (2 / eps) * ‖v‖ ^ 2) * (2 * eps) =
          eps ^ 2 * ‖w‖ ^ 2 + 4 * ‖v‖ ^ 2 := by
      field_simp [heps.ne']; ring
    rw [heq]; nlinarith
  have hyoung : 2 * ‖v‖ * ‖w‖ ≤ (eps / 2) * ‖w‖ ^ 2 + (2 / eps) * ‖v‖ ^ 2 :=
    le_of_mul_le_mul_right hmul (by positivity)
  linarith

private lemma regular_tv_diff_norm_sq_le
    {V : Type*} {p : ℕ} (R : Finset V) (Gk : SimpleGraph V) [DecidableRel Gk.Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    {i : {v : V // v ∈ R}}
    (hRall : regNeighbors Gk R i ⊆ Rall i)
    (hRall_avg : ∀ j, (avgGraph a).Adj i j → j ∈ Rall i)
    {sReg_i : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sbar : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    (hsReg_norm : ∀ j ∈ regNeighbors Gk R i, lInfNorm (sReg_i j) ≤ 1)
    (hsbar_anti : ∀ j k, sbar k j = -sbar j k)
    (hsbar_norm : ∀ j, lInfNorm (sbar i j) ≤ 1) :
    ‖(∑ j ∈ regNeighbors Gk R i, sReg_i j) - ∑ j : {v : V // v ∈ R}, a i j • sbar i j‖ ^ 2 ≤
      4 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) := by
  have hsum_eq :
      (∑ j : {v : V // v ∈ R}, a i j • sbar i j) = ∑ j ∈ Rall i, a i j • sbar i j := by
    refine (Finset.sum_subset (Finset.subset_univ (Rall i)) fun j _ hj ↦ ?_).symm
    by_cases hij : i = j
    · subst hij
      have h0 : sbar i i = 0 := by
        ext c
        have hc := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z c) (hsbar_anti i i)
        simp only [PiLp.neg_apply] at hc
        simp only [PiLp.zero_apply]
        linarith
      simp [h0]
    · have hnotadj : ¬ (avgGraph a).Adj i j := fun hadj ↦ hj (hRall_avg j hadj)
      rw [avgGraph_adj_of_symm ha_symm] at hnotadj
      have ha0 : a i j = 0 := le_antisymm (not_lt.mp fun hp ↦ hnotadj ⟨hij, hp⟩) (ha_nonneg i j)
      simp [ha0]
  rw [hsum_eq, euclidean_norm_sq_eq_sum]
  calc ∑ c : Fin p,
        (((∑ j ∈ regNeighbors Gk R i, sReg_i j) - ∑ j ∈ Rall i, a i j • sbar i j) c) ^ 2
      ≤ ∑ _c : Fin p, (2 * ((Rall i).card : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hreg_c : |(∑ j ∈ regNeighbors Gk R i, sReg_i j) c| ≤ ((Rall i).card : ℝ) := by
          calc |(∑ j ∈ regNeighbors Gk R i, sReg_i j) c|
              = |∑ j ∈ regNeighbors Gk R i, sReg_i j c| := by simp
            _ ≤ ∑ j ∈ regNeighbors Gk R i, |sReg_i j c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ regNeighbors Gk R i, (1 : ℝ) :=
                Finset.sum_le_sum fun j hj ↦ (abs_apply_le_lInfNorm _ c).trans (hsReg_norm j hj)
            _ = ((regNeighbors Gk R i).card : ℝ) := by simp
            _ ≤ ((Rall i).card : ℝ) := by exact_mod_cast Finset.card_le_card hRall
        have havg_c : |(∑ j ∈ Rall i, a i j • sbar i j) c| ≤ ((Rall i).card : ℝ) := by
          calc |(∑ j ∈ Rall i, a i j • sbar i j) c|
              = |∑ j ∈ Rall i, a i j * sbar i j c| := by simp
            _ ≤ ∑ j ∈ Rall i, |a i j * sbar i j c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Rall i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (ha_nonneg i j)]
                calc a i j * |sbar i j c|
                    ≤ 1 * 1 := mul_le_mul (ha_le_one i j)
                        ((abs_apply_le_lInfNorm _ c).trans (hsbar_norm j))
                        (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            _ = ((Rall i).card : ℝ) := by simp
        have hdiff_c :
            |((∑ j ∈ regNeighbors Gk R i, sReg_i j) - ∑ j ∈ Rall i, a i j • sbar i j) c| ≤
              2 * ((Rall i).card : ℝ) := by
          rw [PiLp.sub_apply]
          exact (abs_sub _ _).trans (by linarith)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_c 2
    _ = 4 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma byz_tv_norm_sq_le
    {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    (R : Finset V) (Gk : SimpleGraph V) [DecidableRel Gk.Adj]
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    {i : {v : V // v ∈ R}}
    (hBall : byzNeighbors Gk R i ⊆ Ball i)
    {sByz_i : {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hsByz_norm : ∀ j ∈ byzNeighbors Gk R i, lInfNorm (sByz_i j) ≤ 1) :
    ‖∑ j ∈ byzNeighbors Gk R i, sByz_i j‖ ^ 2 ≤ ((Ball i).card : ℝ) ^ 2 * (p : ℝ) := by
  have hle := norm_sq_sum_le_card_sq_mul (byzNeighbors Gk R i) sByz_i hsByz_norm
  have hcard : ((byzNeighbors Gk R i).card : ℝ) ≤ ((Ball i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hBall
  have hsq : ((byzNeighbors Gk R i).card : ℝ) ^ 2 ≤ ((Ball i).card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

private lemma timeVaryingDelta4_nonneg
    {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam : ℝ) (delta : {v : V // v ∈ R} → ℝ) :
    0 ≤ timeVaryingDelta4 R Rall Ball p lam delta := by
  rw [timeVaryingDelta4_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

private lemma timeVaryingDelta6_nonneg
    {V : Type*} (R : Finset V)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (p : ℕ) (lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 ≤ timeVaryingDelta6 R Rall Ball p lam eps := by
  rw [timeVaryingDelta6_def]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

private lemma avgWeights_properties_of_integral
    {V ΩG' : Type*} [Finite V] [MeasurableSpace ΩG']
    (R : Finset V) (μG' : Measure ΩG') [IsProbabilityMeasure μG']
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (hRall_bar : ∀ ω' i, regNeighbors (Gbar ω') R i ⊆ Rall i) :
    (∀ i j, a i j = μG'.real {ω' | (Gbar ω').Adj i.1 j.1}) ∧
    (∀ i j, a i j = a j i) ∧
    (∀ i j, 0 ≤ a i j) ∧
    (∀ i j, a i j ≤ 1) ∧
    (∀ i j, (avgGraph a).Adj i j → j ∈ Rall i) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have ha_real : ∀ i j : {v : V // v ∈ R}, a i j = μG'.real {ω' | (Gbar ω').Adj i.1 j.1} := by
    intro i j
    rw [ha i j]
    have hmeas_ij : MeasurableSet {ω' | (Gbar ω').Adj i.1 j.1} := by
      let S : Finset (SimpleGraph V) :=
        Finset.univ.filter fun H : SimpleGraph V ↦ H.Adj i.1 j.1
      rw [show {ω' | (Gbar ω').Adj i.1 j.1} = ⋃ H ∈ S, {ω' | Gbar ω' = H} by ext ω'; simp [S]]
      exact Finset.measurableSet_biUnion S fun H _ ↦ hmeas H
    rw [show (fun ω' ↦ if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) =
        Set.indicator {ω' | (Gbar ω').Adj i.1 j.1} (1 : ΩG' → ℝ) by
      ext ω'; simp [Set.indicator], integral_indicator_one hmeas_ij]
  refine ⟨ha_real, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j hadj ↦ ?_⟩
  · rw [ha i j, ha j i]
    congr 1; ext ω'; simp [SimpleGraph.adj_comm]
  · rw [ha_real i j]; exact measureReal_nonneg
  · rw [ha_real i j]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · by_contra hnot
    have hzero : ∀ ω' : ΩG', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) = 0 := fun ω' ↦ by
      have hnotadj : ¬ (Gbar ω').Adj i.1 j.1 := fun h ↦
        hnot (hRall_bar ω' i (mem_regNeighbors.mpr h))
      exact ite_eq_right_iff.mpr fun h ↦ (hnotadj h).elim
    have ha0 : a i j = 0 := by rw [ha i j]; simp [hzero]
    linarith [(avgGraph_adj.mp hadj).2.1]

private lemma lift_to_ae_threshold
    {V ΩG ΩG' : Type*} [Finite V] [MeasurableSpace ΩG] [MeasurableSpace ΩG']
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsProbabilityMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ωG, DecidableRel (Gseq k ωG).Adj]
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (hRall_bar : ∀ ω' i, regNeighbors (Gbar ω') R i ⊆ Rall i)
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    {alphaOver : ℝ}
    {Q : ΩG → ℕ → Prop}
    (hQ : (∀ i j, a i j = a j i) → (∀ i j, 0 ≤ a i j) → (∀ i j, a i j ≤ 1) →
      (∀ i j, (avgGraph a).Adj i j → j ∈ Rall i) →
      ∀ ωG, ∃! k₀ : ℕ,
        (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
          ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧ Q ωG k₀) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ᵐ ωG ∂μG,
        (∀ i j : {v : V // v ∈ R}, liminfEdgeFreq (fun k ↦ Gseq k ωG) i.1 j.1 = a i j) ∧
        Q ωG k₀ := by
  obtain ⟨ha_real, ha_symm, ha_nonneg, ha_le_one, hRall_avg⟩ :=
    avgWeights_properties_of_integral R μG' Gbar hmeas a ha Rall hRall_bar
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  obtain ⟨k₀, hk₀_prop, hk₀_uniq⟩ := exists_min_thresholdK0 hαU_pos alphaOver
  refine ⟨k₀, ⟨hk₀_prop, ?_⟩, fun k₁ hk₁ ↦ hk₀_uniq k₁ hk₁.1⟩
  filter_upwards [ae_liminfEdgeFreq_eq_of_isEmpiricalGraphLimit μG μG' Gseq Gbar hmeas hlim]
    with ωG hωG
  obtain ⟨k₁, ⟨hk₁_prop, hq⟩, _⟩ := hQ ha_symm ha_nonneg ha_le_one hRall_avg ωG
  have hk_eq : k₁ = k₀ := hk₀_uniq k₁ hk₁_prop
  subst hk_eq
  exact ⟨fun i j ↦ (hωG i.1 j.1).trans (ha_real i j).symm, hq⟩

end AlgebraicHelpers

/-! ### Part 2: Pointwise one-step descent bound -/

section PointwiseStep

/-- Pointwise-in-sample one-step descent bound for the time-varying Byzantine-robust stochastic
subgradient update (Appendix E). Unlike the static case, no edge-antisymmetry is required on
`sReg`. -/
theorem timeVarying_one_step_pointwise_bound
    {V Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ξ] {p : ℕ}
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gk : SimpleGraph V) [DecidableRel Gk.Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ)
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ i, regNeighbors Gk R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ i, byzNeighbors Gk R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    {lam eps alpha : ℝ} (heps : 0 < eps)
    (halpha_pos : 0 < alpha) (halpha_le : alpha ≤ stepAlphaUnder u L)
    {x xNext xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : {v : V // v ∈ R} → Ξ}
    {sReg sbar : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hsbar_anti : ∀ i j, sbar j i = -sbar i j)
    (hsbar_norm : ∀ i j, lInfNorm (sbar i j) ≤ 1)
    (hopt : ∀ i, gradLocal i (xStar i) + lam • ∑ j : {v : V // v ∈ R}, a i j • sbar i j = 0)
    (hsReg : ∀ i, ∀ j ∈ regNeighbors Gk R i, IsSignVec (x i - x j) (sReg i j))
    (hsByz : ∀ i, ∀ j ∈ byzNeighbors Gk R i, IsSignVec (x i - z i j) (sByz i j))
    (hupd : ∀ i, xNext i = x i - alpha •
      (gradF (x i) (ξ i) + lam • ∑ j ∈ regNeighbors Gk R i, sReg i j +
        lam • ∑ j ∈ byzNeighbors Gk R i, sByz i j + gradf0 (x i))) :
    ‖xNext - xStar‖ ^ 2 ≤
      (1 - stepEta u L eps * alpha) * ‖x - xStar‖ ^ 2 +
        alpha ^ 2 * ∑ i : {v : V // v ∈ R},
          (32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
            4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) +
            2 * ‖gradF (x i) (ξ i) - meanGrad i (x i)‖ ^ 2) +
        alpha * timeVaryingDelta6 R Rall Ball p lam eps -
        2 * alpha * ∑ i : {v : V // v ∈ R},
          ⟪gradF (x i) (ξ i) - meanGrad i (x i), x i - xStar i⟫ := by
  have hagent : ∀ i : {v : V // v ∈ R},
      ‖xNext i - xStar i‖ ^ 2 ≤
        (1 - stepEta u L eps * alpha) * ‖x i - xStar i‖ ^ 2 +
          alpha ^ 2 *
            (32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
              4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) +
              2 * ‖gradF (x i) (ξ i) - meanGrad i (x i)‖ ^ 2) +
          alpha *
            (2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps +
              8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps) -
          2 * alpha * ⟪gradF (x i) (ξ i) - meanGrad i (x i), x i - xStar i⟫ := by
    intro i
    let g_i := gradLocal i (x i)
    let gStar_i := gradLocal i (xStar i)
    let e_i := gradF (x i) (ξ i) - meanGrad i (x i)
    let r_i := ∑ j ∈ regNeighbors Gk R i, sReg i j
    let b_i := ∑ j ∈ byzNeighbors Gk R i, sByz i j
    let rbar_i := ∑ j : {v : V // v ∈ R}, a i j • sbar i j
    let u_i := r_i - rbar_i
    let d_i := gradF (x i) (ξ i) + lam • r_i + lam • b_i + gradf0 (x i)
    have hd_eq : d_i = ((g_i - gStar_i) + lam • u_i) + lam • b_i + e_i := by
      have hdecomp : gradF (x i) (ξ i) + gradf0 (x i) = g_i + e_i := by
        dsimp only [g_i, e_i]
        rw [hgrad_decomp i (x i)]
        abel
      have hopt_i : gStar_i + lam • rbar_i = 0 := hopt i
      have hreg_eq : g_i + lam • r_i = (g_i - gStar_i) + lam • u_i := by
        dsimp only [u_i]
        rw [smul_sub]
        calc g_i + lam • r_i
            = (g_i - gStar_i) + (lam • r_i - lam • rbar_i) + (gStar_i + lam • rbar_i) := by abel
          _ = (g_i - gStar_i) + (lam • r_i - lam • rbar_i) := by rw [hopt_i, add_zero]
      calc d_i
          = (gradF (x i) (ξ i) + gradf0 (x i)) + lam • r_i + lam • b_i := by
            dsimp only [d_i]; abel
        _ = (g_i + lam • r_i) + lam • b_i + e_i := by rw [hdecomp]; abel
        _ = ((g_i - gStar_i) + lam • u_i) + lam • b_i + e_i := by rw [hreg_eq]
    have hexpand :
        ‖xNext i - xStar i‖ ^ 2 =
          ‖x i - xStar i‖ ^ 2 + alpha ^ 2 * ‖d_i‖ ^ 2 -
            2 * alpha * ⟪d_i, x i - xStar i⟫ := by
      have hsub : xNext i - xStar i = (x i - xStar i) - alpha • d_i := by
        rw [hupd i]; dsimp only [d_i, r_i, b_i]; abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm]
      ring
    have hu_norm : ‖u_i‖ ^ 2 ≤ 4 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) :=
      regular_tv_diff_norm_sq_le R Gk a Rall ha_symm ha_nonneg ha_le_one (hRall i) (hRall_avg i)
        (fun j hj ↦ (hsReg i j hj).lInfNorm_le_one) hsbar_anti (hsbar_norm i)
    have hb_norm : ‖b_i‖ ^ 2 ≤ ((Ball i).card : ℝ) ^ 2 * (p : ℝ) :=
      byz_tv_norm_sq_le R Gk Ball (hBall i) (fun j hj ↦ (hsByz i j hj).lInfNorm_le_one)
    have hlam_u : ‖lam • u_i‖ ^ 2 ≤ 4 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg lam]
    have hlam_b : ‖lam • b_i‖ ^ 2 ≤ lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_nonneg lam]
    have hd_sq :
        ‖d_i‖ ^ 2 ≤
          8 * ‖g_i - gStar_i‖ ^ 2 +
            32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
            4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) +
            2 * ‖e_i‖ ^ 2 := by
      rw [hd_eq]
      have h1 := norm_sq_add_le_two (((g_i - gStar_i) + lam • u_i) + lam • b_i) e_i
      have h2 := norm_sq_add_le_two ((g_i - gStar_i) + lam • u_i) (lam • b_i)
      have h3 := norm_sq_add_le_two (g_i - gStar_i) (lam • u_i)
      linarith
    have hinner_split :
        ⟪d_i, x i - xStar i⟫ =
          ⟪g_i - gStar_i, x i - xStar i⟫ + ⟪lam • u_i, x i - xStar i⟫ +
            ⟪lam • b_i, x i - xStar i⟫ + ⟪e_i, x i - xStar i⟫ := by
      rw [hd_eq, inner_add_left, inner_add_left, inner_add_left]
    have hnesterov :=
      TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
        (hu i) (hL i) (hconv i) (hsmooth i) (x i) (xStar i)
    have hyoung_u :
        -2 * ⟪lam • u_i, x i - xStar i⟫ ≤
          (eps / 2) * ‖x i - xStar i‖ ^ 2 +
            8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps := by
      have h := neg_two_inner_le_young heps (lam • u_i) (x i - xStar i)
      have hdiv :
          (2 / eps) * ‖lam • u_i‖ ^ 2 ≤
            8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps := by
        have hmul := mul_le_mul_of_nonneg_left hlam_u (div_nonneg zero_le_two heps.le)
        linarith [show (2 / eps) * (4 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ)) =
          8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps by ring]
      linarith
    have hyoung_b :
        -2 * ⟪lam • b_i, x i - xStar i⟫ ≤
          (eps / 2) * ‖x i - xStar i‖ ^ 2 +
            2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps := by
      have h := neg_two_inner_le_young heps (lam • b_i) (x i - xStar i)
      have hdiv :
          (2 / eps) * ‖lam • b_i‖ ^ 2 ≤
            2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps := by
        have hmul := mul_le_mul_of_nonneg_left hlam_b (div_nonneg zero_le_two heps.le)
        linarith [show (2 / eps) * (lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ)) =
          2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps by ring]
      linarith
    have hstep_i : 0 ≤ 1 / (u i + L i) - 4 * alpha := by
      have hle_i : alpha ≤ 1 / (4 * (u i + L i)) := halpha_le.trans (stepAlphaUnder_le u L i)
      have hsum_pos : 0 < u i + L i := add_pos (hu i) (hL i)
      have heq : 4 * (1 / (4 * (u i + L i))) = 1 / (u i + L i) := by
        field_simp [hsum_pos.ne']
      linarith
    have hdrop : 0 ≤ 2 * alpha * (1 / (u i + L i) - 4 * alpha) * ‖g_i - gStar_i‖ ^ 2 := by
      positivity
    have heta_i : stepEta u L eps ≤ 2 * u i * L i / (u i + L i) - eps := stepEta_le u L eps i
    have heta_term :
        alpha * stepEta u L eps * ‖x i - xStar i‖ ^ 2 ≤
          alpha * (2 * u i * L i / (u i + L i) - eps) * ‖x i - xStar i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heta_i halpha_pos.le) (sq_nonneg _)
    have hnes2 :
        2 * u i * L i / (u i + L i) * ‖x i - xStar i‖ ^ 2 +
          2 * (1 / (u i + L i)) * ‖g_i - gStar_i‖ ^ 2 ≤ 2 * ⟪g_i - gStar_i, x i - xStar i⟫ := by
      change u i * L i / (u i + L i) * ‖x i - xStar i‖ ^ 2 +
          1 / (u i + L i) * ‖g_i - gStar_i‖ ^ 2 ≤ ⟪g_i - gStar_i, x i - xStar i⟫ at hnesterov
      have hnes_eq : 2 * (u i * L i / (u i + L i)) = 2 * u i * L i / (u i + L i) := by ring
      nlinarith
    have hcombine_inner :
        -2 * ⟪d_i, x i - xStar i⟫ ≤
          -(2 * u i * L i / (u i + L i) - eps) * ‖x i - xStar i‖ ^ 2 -
            2 * (1 / (u i + L i)) * ‖g_i - gStar_i‖ ^ 2 +
            (2 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ) / eps +
              8 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) / eps) -
            2 * ⟪e_i, x i - xStar i⟫ := by
      rw [hinner_split]
      linarith
    have halpha_inner := mul_le_mul_of_nonneg_left hcombine_inner halpha_pos.le
    have halpha_sq := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg alpha)
    dsimp only [e_i] at halpha_sq halpha_inner
    rw [hexpand]
    nlinarith
  rw [norm_sq_piLp_eq_sum, norm_sq_piLp_eq_sum, timeVaryingDelta6_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hagent i

end PointwiseStep

/-! ### Part 3: `L²` propagation and one-step expectation recurrence -/

section ExpectationRecurrence

private theorem timeVarying_l2_and_one_step_expectation
    {V Ξ Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ k i, regNeighbors (Gseq k) R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ k i, byzNeighbors (Gseq k) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ} (heps : 0 < eps) (halphaOver_pos : 0 < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i, ∀ j ∈ regNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsByz : ∀ k ω i, ∀ j ∈ byzNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k) R i, sReg k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k) R i, sByz k ω i j + gradf0 (x k ω i))) :
    (∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ) ∧
      ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (1 - stepEta u L eps * stepSize (stepAlphaUnder u L) alphaOver k) *
            (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          (stepSize (stepAlphaUnder u L) alphaOver k) ^ 2 *
            timeVaryingDelta4 R Rall Ball p lam delta +
          stepSize (stepAlphaUnder u L) alphaOver k *
            timeVaryingDelta6 R Rall Ball p lam eps := by
  obtain ⟨sbar, _, hsbar_anti, hsbar_norm, hopt⟩ :=
    exists_antisymm_subgrad_optimality_weighted R a ha_symm ha_nonneg
      (fun i y ↦ (hsmooth i).hasFDerivAt y) hxStar
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  have hstep : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ →
      Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ ∧
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepSize (stepAlphaUnder u L) alphaOver k) *
              (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (stepSize (stepAlphaUnder u L) alphaOver k) ^ 2 *
              timeVaryingDelta4 R Rall Ball p lam delta +
            stepSize (stepAlphaUnder u L) alphaOver k *
              timeVaryingDelta6 R Rall Ball p lam eps := by
    intro k hk_L2
    set αk : ℝ := stepSize (stepAlphaUnder u L) alphaOver k
    have hαk_pos : 0 < αk := stepSize_pos hαU_pos halphaOver_pos k
    have hαk_le : αk ≤ stepAlphaUnder u L := stepSize_le_alphaUnder _ _ k
    have hxi_meas : ∀ i : {v : V // v ∈ R}, AEMeasurable (fun ω ↦ x k ω i) μ := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p))
        i).measurable.comp_aemeasurable (hmeas_x k)
    have hxi_L2 : ∀ i : {v : V // v ∈ R}, Integrable (fun ω ↦ ‖x k ω i - xStar i‖ ^ 2) μ := by
      intro i
      refine hk_L2.mono'
        (((hxi_meas i).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_piLp_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x k ω j - xStar j‖) (Finset.mem_univ i)
    have hnoise : ∀ i : {v : V // v ∈ R},
        Integrable (fun ω ↦ ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2) μ ∧
          ∫ ω, ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2 ∂μ ≤ (delta i) ^ 2 :=
      fun i ↦ integrable_noise_norm_sq_and_le hmeas_gradF (hmean i) (hInt_var i) (hvar i)
        (hxi_meas i) (hmeas_ξ k i) (hmap_ξ k i) (hindep k i)
    have hcross : ∀ i : {v : V // v ∈ R},
        Integrable (fun ω ↦ ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i),
            x k ω i - xStar i⟫) μ ∧
          ∫ ω, ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i),
            x k ω i - xStar i⟫ ∂μ = 0 :=
      fun i ↦ integrable_inner_noise_and_eq_zero hmeas_gradF (hmean i) (hInt_gradF i)
        (hInt_var i) (hvar i) (xStar i) (hxi_meas i) (hmeas_ξ k i) (hmap_ξ k i) (hindep k i)
        (hxi_L2 i)
    let C_i : {v : V // v ∈ R} → ℝ := fun i ↦
      32 * lam ^ 2 * ((Rall i).card : ℝ) ^ 2 * (p : ℝ) +
        4 * lam ^ 2 * ((Ball i).card : ℝ) ^ 2 * (p : ℝ)
    let fNoise : {v : V // v ∈ R} → Ω → ℝ := fun i ω ↦
      C_i i + 2 * ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2
    let fCross : {v : V // v ∈ R} → Ω → ℝ := fun i ω ↦
      ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i), x k ω i - xStar i⟫
    have hfNoise_int : ∀ i, Integrable (fNoise i) μ := fun i ↦
      (integrable_const (C_i i)).add ((hnoise i).1.const_mul 2)
    have hfCross_int : ∀ i, Integrable (fCross i) μ := fun i ↦ (hcross i).1
    let rhs : Ω → ℝ := fun ω ↦
      (1 - stepEta u L eps * αk) * ‖x k ω - xStar‖ ^ 2 +
        αk ^ 2 * ∑ i : {v : V // v ∈ R}, fNoise i ω +
        αk * timeVaryingDelta6 R Rall Ball p lam eps -
        2 * αk * ∑ i : {v : V // v ∈ R}, fCross i ω
    have hsumNoise_int : Integrable (fun ω ↦ ∑ i : {v : V // v ∈ R}, fNoise i ω) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hfNoise_int i
    have hsumCross_int : Integrable (fun ω ↦ ∑ i : {v : V // v ∈ R}, fCross i ω) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦ hfCross_int i
    have ht1_int : Integrable (fun ω ↦ (1 - stepEta u L eps * αk) * ‖x k ω - xStar‖ ^ 2) μ :=
      hk_L2.const_mul _
    have ht2_int : Integrable (fun ω ↦ αk ^ 2 * ∑ i : {v : V // v ∈ R}, fNoise i ω) μ :=
      hsumNoise_int.const_mul _
    have ht12_int : Integrable (fun ω ↦
        (1 - stepEta u L eps * αk) * ‖x k ω - xStar‖ ^ 2 +
          αk ^ 2 * ∑ i : {v : V // v ∈ R}, fNoise i ω) μ := ht1_int.add ht2_int
    have ht3_int : Integrable (fun _ : Ω ↦ αk * timeVaryingDelta6 R Rall Ball p lam eps) μ :=
      integrable_const _
    have ht123_int : Integrable (fun ω ↦
        (1 - stepEta u L eps * αk) * ‖x k ω - xStar‖ ^ 2 +
          αk ^ 2 * ∑ i : {v : V // v ∈ R}, fNoise i ω +
          αk * timeVaryingDelta6 R Rall Ball p lam eps) μ := ht12_int.add ht3_int
    have ht4_int : Integrable (fun ω ↦ 2 * αk * ∑ i : {v : V // v ∈ R}, fCross i ω) μ :=
      hsumCross_int.const_mul _
    have hrhs_int : Integrable rhs μ := ht123_int.sub ht4_int
    have hpw : ∀ ω : Ω, ‖x (k + 1) ω - xStar‖ ^ 2 ≤ rhs ω := fun ω ↦ by
      have h := timeVarying_one_step_pointwise_bound R (Gseq k) a Rall Ball
        ha_symm ha_nonneg ha_le_one (hRall k) hRall_avg (hBall k) hu hL hconv hsmooth
        hgrad_decomp heps hαk_pos hαk_le hsbar_anti hsbar_norm hopt (hsReg k ω) (hsByz k ω)
        (hupd k ω)
      simpa only [rhs, fNoise, fCross, C_i, add_assoc] using h
    have hnext_L2 : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ :=
      hrhs_int.mono'
        (((hmeas_x (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpw ω)
    refine ⟨hnext_L2, ?_⟩
    have hmono := integral_mono hnext_L2 hrhs_int hpw
    have hrhs_eq :
        ∫ ω, rhs ω ∂μ =
          (1 - stepEta u L eps * αk) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            αk ^ 2 * ∑ i : {v : V // v ∈ R}, (∫ ω, fNoise i ω ∂μ) +
            αk * timeVaryingDelta6 R Rall Ball p lam eps -
            2 * αk * ∑ i : {v : V // v ∈ R}, (∫ ω, fCross i ω ∂μ) := by
      dsimp only [rhs]
      rw [integral_sub ht123_int ht4_int, integral_add ht12_int ht3_int,
        integral_add ht1_int ht2_int,
        integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ hfNoise_int i,
        integral_finsetSum Finset.univ fun i _ ↦ hfCross_int i]
    have hcross_sum_zero : (∑ i : {v : V // v ∈ R}, ∫ ω, fCross i ω ∂μ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hcross i).2
    have hnoise_sum_le :
        (∑ i : {v : V // v ∈ R}, ∫ ω, fNoise i ω ∂μ) ≤
          timeVaryingDelta4 R Rall Ball p lam delta := by
      rw [timeVaryingDelta4_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [fNoise, C_i]
      rw [integral_add (integrable_const _) ((hnoise i).1.const_mul 2), integral_const,
        probReal_univ, one_smul, integral_const_mul]
      linarith [(hnoise i).2]
    rw [hrhs_eq, hcross_sum_zero, mul_zero, sub_zero] at hmono
    have hmul_noise := mul_le_mul_of_nonneg_left hnoise_sum_le (sq_nonneg αk)
    linarith
  have hL2 : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ := fun k ↦
    Nat.rec hx0_L2 (fun n ih ↦ (hstep n ih).1) k
  exact ⟨hL2, fun k ↦ (hstep k (hL2 k)).2⟩

end ExpectationRecurrence

/-! ### Part 4: Theorem 5 (time-varying convergence to the penalized minimizer) -/

section Theorem5

/-- **Theorem 5** (fixed graph realization): under strong convexity, Lipschitz continuous
gradients, bounded stochastic gradient variance, and the step-size rule
`α^k = min {α̲, ᾱ / (k + 1)}`, there is a unique switching time `k₀` giving a geometric phase
bound (Eq. (14)) for `k < k₀` and a sublinear `O(1 / (k + 1))` bound (Eq. (15)) for `k ≥ k₀`,
under arbitrary (possibly equivocating) Byzantine attacks. -/
theorem theorem5_timeVarying_convergence
    {V Ξ Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ k i, regNeighbors (Gseq k) R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ k i, byzNeighbors (Gseq k) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ} (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i, ∀ j ∈ regNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsByz : ∀ k ω i, ∀ j ∈ byzNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k) R i, sReg k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k) R i, sByz k ω i j + gradf0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      (∀ k < k₀,
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepAlphaUnder u L) ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
            (1 / stepEta u L eps) *
              (stepAlphaUnder u L * timeVaryingDelta4 R Rall Ball p lam delta +
                timeVaryingDelta6 R Rall Ball p lam eps)) ∧
      (∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps)
              (timeVaryingDelta4 R Rall Ball p lam delta) k₀
              (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * timeVaryingDelta6 R Rall Ball p lam eps) := by
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  have hαO_pos : 0 < alphaOver := lt_trans (one_div_pos.mpr heta) halphaOver
  have hprod : stepEta u L eps * stepAlphaUnder u L < 1 :=
    (stepEta_mul_stepAlphaUnder_lt_one hu hL heps.le heta).2.2
  have hrec := (timeVarying_l2_and_one_step_expectation R Gseq a Rall Ball ha_symm ha_nonneg
    ha_le_one hRall hRall_avg hBall hu hL hconv hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF
    hInt_var hvar heps hαO_pos hxStar hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2 hsReg hsByz hupd).2
  have hD4_nn : 0 ≤ timeVaryingDelta4 R Rall Ball p lam delta :=
    timeVaryingDelta4_nonneg R Rall Ball p lam delta
  have hD6_nn : 0 ≤ timeVaryingDelta6 R Rall Ball p lam eps :=
    timeVaryingDelta6_nonneg R Rall Ball p lam heps
  obtain ⟨k₀, ⟨hk₀_le, hk₀_min⟩, hk₀_uniq⟩ := exists_min_thresholdK0 hαU_pos alphaOver
  refine ⟨k₀, ⟨⟨hk₀_le, hk₀_min⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k₁ hk₁ ↦ hk₀_uniq k₁ hk₁.1⟩
  · exact recurrence_geometric_phase (e := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
      (integral_nonneg fun _ ↦ sq_nonneg _) heta hαU_pos hprod hD4_nn hD6_nn hk₀_min hrec hk
  · exact recurrence_sublinear_phase (e := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
      (integral_nonneg fun _ ↦ sq_nonneg _) heta hprod halphaOver hD4_nn hD6_nn hk₀_le hrec hk

/-- **Theorem 5** (deterministic initialization): specialization of
`theorem5_timeVarying_convergence` with `x 0 = fun _ ↦ x₀`, displaying `‖x₀ - xStar‖ ^ 2`
directly in the geometric phase bound (Eq. (14)). -/
theorem theorem5_timeVarying_convergence_det_init
    {V Ξ Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ k i, regNeighbors (Gseq k) R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ k i, byzNeighbors (Gseq k) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ} (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {x₀ xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hx0 : x 0 = fun _ ↦ x₀)
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hsReg : ∀ k ω i, ∀ j ∈ regNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsByz : ∀ k ω i, ∀ j ∈ byzNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k) R i, sReg k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k) R i, sByz k ω i j + gradf0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      (∀ k < k₀,
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepAlphaUnder u L) ^ k * ‖x₀ - xStar‖ ^ 2 +
            (1 / stepEta u L eps) *
              (stepAlphaUnder u L * timeVaryingDelta4 R Rall Ball p lam delta +
                timeVaryingDelta6 R Rall Ball p lam eps)) ∧
      (∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps)
              (timeVaryingDelta4 R Rall Ball p lam delta) k₀
              (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * timeVaryingDelta6 R Rall Ball p lam eps) := by
  have hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ := by
    rw [hx0]; exact integrable_const _
  have hmain := theorem5_timeVarying_convergence R Gseq a Rall Ball ha_symm ha_nonneg ha_le_one
    hRall hRall_avg hBall hu hL hconv hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF hInt_var
    hvar heps heta halphaOver hxStar hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2 hsReg hsByz hupd
  have hint0 : (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) = ‖x₀ - xStar‖ ^ 2 := by
    rw [hx0, integral_const, probReal_univ, one_smul]
  simpa only [hint0] using hmain

/-- **Theorem 5** (almost sure over random graph sequence `Gseq`): under `IsEmpiricalGraphLimit`
(Assumption 2), strong convexity, Lipschitz gradients, and bounded variance, there exists a unique
deterministic switching time `k₀` such that almost surely every regular edge's `liminfEdgeFreq`
equals `a i j` and both convergence bounds (Eqs. (14)–(15)) hold. -/
theorem theorem5_timeVarying_convergence_ae
    {V Ξ Ω ΩG ΩG' : Type*} [Fintype V] [LinearOrder V]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace ΩG] [MeasurableSpace ΩG'] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsProbabilityMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ωG, DecidableRel (Gseq k ωG).Adj]
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (hRall_seq : ∀ k ωG i, regNeighbors (Gseq k ωG) R i ⊆ Rall i)
    (hRall_bar : ∀ ω' i, regNeighbors (Gbar ω') R i ⊆ Rall i)
    (hBall_seq : ∀ k ωG i, byzNeighbors (Gseq k ωG) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ} (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {x : ΩG → ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ ωG k, AEMeasurable (x ωG k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ ωG k i, (fun ω ↦ x ωG k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : ∀ ωG, Integrable (fun ω ↦ ‖x ωG 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ ωG k ω i, ∀ j ∈ regNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - x ωG k ω j) (sReg ωG k ω i j))
    (hsByz : ∀ ωG k ω i, ∀ j ∈ byzNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - z ωG k ω i j) (sByz ωG k ω i j))
    (hupd : ∀ ωG k ω i, x ωG (k + 1) ω i = x ωG k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x ωG k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k ωG) R i, sReg ωG k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k ωG) R i, sByz ωG k ω i j + gradf0 (x ωG k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ᵐ ωG ∂μG,
        (∀ i j : {v : V // v ∈ R}, liminfEdgeFreq (fun k ↦ Gseq k ωG) i.1 j.1 = a i j) ∧
        (∀ k < k₀,
          ∫ ω, ‖x ωG (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
            (1 - stepEta u L eps * stepAlphaUnder u L) ^ k *
                (∫ ω, ‖x ωG 0 ω - xStar‖ ^ 2 ∂μ) +
              (1 / stepEta u L eps) *
                (stepAlphaUnder u L * timeVaryingDelta4 R Rall Ball p lam delta +
                  timeVaryingDelta6 R Rall Ball p lam eps)) ∧
        (∀ k, k₀ ≤ k →
          ∫ ω, ‖x ωG (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
            convergenceDelta1 alphaOver (stepEta u L eps)
                (timeVaryingDelta4 R Rall Ball p lam delta) k₀
                (∫ ω, ‖x ωG k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
              alphaOver * timeVaryingDelta6 R Rall Ball p lam eps) := by
  exact lift_to_ae_threshold R μG μG' Gseq Gbar hmeas hlim a ha Rall hRall_bar hu hL
    fun ha_symm ha_nonneg ha_le_one hRall_avg ωG ↦
      theorem5_timeVarying_convergence R (fun k ↦ Gseq k ωG) a Rall Ball ha_symm ha_nonneg
        ha_le_one (fun k i ↦ hRall_seq k ωG i) hRall_avg (fun k i ↦ hBall_seq k ωG i) hu hL hconv
        hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF hInt_var hvar heps heta halphaOver
        hxStar (hmeas_x ωG) hmeas_ξ hmap_ξ (hindep ωG) (hx0_L2 ωG) (hsReg ωG) (hsByz ωG)
        (hupd ωG)

end Theorem5

/-! ### Part 5: Theorem 6 (convergence to the Byzantine-free global minimizer) -/

section Theorem6

/-- **Theorem 6** (large-`λ` regime, Eq. (16), fixed graph realization): combining Theorem 4 and
Theorem 5 when `lam ≥ weightedLambda0`, the iterates reach an `O(1 / (k + 1)) + ᾱ Δ₆` neighborhood
of `stackModel _ xTildeStar` for all `k ≥ k₀`. -/
theorem theorem6_timeVarying_large_lambda
    {V Ξ Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (hconn : (avgGraph a).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ k i, regNeighbors (Gseq k) R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ k i, byzNeighbors (Gseq k) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam eps alphaOver : ℝ}
    (hlam : weightedLambda0 (avgGraph a) (fun e ↦ a e.1.1 e.1.2)
      (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i, ∀ j ∈ regNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsByz : ∀ k ω i, ∀ j ∈ byzNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k) R i, sReg k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k) R i, sByz k ω i j + gradf0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps)
              (timeVaryingDelta4 R Rall Ball p lam delta) k₀
              (∫ ω, ‖x k₀ ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ) /
              ((k : ℝ) + 1) +
            alphaOver * timeVaryingDelta6 R Rall Ball p lam eps := by
  obtain ⟨⟨v₀, hv₀⟩⟩ := ‹Nonempty {v : V // v ∈ R}›
  have hσ_pos :=
    (weightedIncidenceMatrix_ker_transpose_and_range (avgGraph a) hconn hcard
      (fun e ↦ a e.1.1 e.1.2) (fun e ↦ (avgGraph_adj.mp e.2.2).2.1)).2.2.1
  have hlam_nonneg : 0 ≤ lam := by
    refine le_trans ?_ hlam
    rw [weightedLambda0_def]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hσ_pos.le) (maxLInfNorm_nonneg _)
  obtain ⟨xStar, hxStar, _⟩ :=
    existsUnique_isMinOn_weightedPenalizedObj R ⟨v₀, hv₀⟩ a F D f₀ hlam_nonneg hu hconv
  have hx_eq : xStar = stackModel {v : V // v ∈ R} xTildeStar :=
    theorem4_timeVarying_consensus R a hconn hcard hu hconv
      (fun i y ↦ (hsmooth i).hasFDerivAt y) hxTilde hlam hxStar
  rw [← hx_eq] at hx0_L2 ⊢
  obtain ⟨k₀, ⟨hk₀_prop, _, hsub⟩, hk₀_uniq⟩ :=
    theorem5_timeVarying_convergence R Gseq a Rall Ball ha_symm ha_nonneg ha_le_one hRall
      hRall_avg hBall hu hL hconv hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF hInt_var hvar
      heps heta halphaOver hxStar hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2 hsReg hsByz hupd
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  obtain ⟨k₀', _, hk₀'_uniq⟩ := exists_min_thresholdK0 hαU_pos alphaOver
  have hk_same : k₀ = k₀' := hk₀'_uniq k₀ hk₀_prop
  exact ⟨k₀, ⟨hk₀_prop, hsub⟩, fun k₁ hk₁ ↦ (hk₀'_uniq k₁ hk₁.1).trans hk_same.symm⟩

/-- **Theorem 6** (small-`λ` regime, Eq. (17), fixed graph realization): given
`‖xStar - stackModel _ xTildeStar‖ ^ 2 ≤ delta7`, the iterates satisfy
`∫ ω, ‖x (k + 1) ω - stackModel _ xTildeStar‖ ^ 2 ∂μ ≤ 2 Δ₅ / (k + 1) + 2 ᾱ Δ₆ + 2 Δ₇` for all
`k ≥ k₀`. -/
theorem theorem6_timeVarying_small_lambda
    {V Ξ Ω : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ξ] [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (Gseq : ℕ → SimpleGraph V) [∀ k, DecidableRel (Gseq k).Adj]
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) (ha_le_one : ∀ i j, a i j ≤ 1)
    (hRall : ∀ k i, regNeighbors (Gseq k) R i ⊆ Rall i)
    (hRall_avg : ∀ i j, (avgGraph a).Adj i j → j ∈ Rall i)
    (hBall : ∀ k i, byzNeighbors (Gseq k) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver delta7 : ℝ} (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hgap : ‖xStar - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ≤ delta7)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i, ∀ j ∈ regNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsByz : ∀ k ω i, ∀ j ∈ byzNeighbors (Gseq k) R i,
      IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k) R i, sReg k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k) R i, sByz k ω i j + gradf0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
          2 * convergenceDelta1 alphaOver (stepEta u L eps)
              (timeVaryingDelta4 R Rall Ball p lam delta) k₀
              (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            2 * alphaOver * timeVaryingDelta6 R Rall Ball p lam eps + 2 * delta7 := by
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  have hαO_pos : 0 < alphaOver := lt_trans (one_div_pos.mpr heta) halphaOver
  have hprod : stepEta u L eps * stepAlphaUnder u L < 1 :=
    (stepEta_mul_stepAlphaUnder_lt_one hu hL heps.le heta).2.2
  obtain ⟨hL2, hrec⟩ := timeVarying_l2_and_one_step_expectation R Gseq a Rall Ball ha_symm ha_nonneg
    ha_le_one hRall hRall_avg hBall hu hL hconv hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF
    hInt_var hvar heps hαO_pos hxStar hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2 hsReg hsByz hupd
  have hD4_nn : 0 ≤ timeVaryingDelta4 R Rall Ball p lam delta :=
    timeVaryingDelta4_nonneg R Rall Ball p lam delta
  have hD6_nn : 0 ≤ timeVaryingDelta6 R Rall Ball p lam eps :=
    timeVaryingDelta6_nonneg R Rall Ball p lam heps
  obtain ⟨k₀, ⟨hk₀_le, hk₀_min⟩, hk₀_uniq⟩ := exists_min_thresholdK0 hαU_pos alphaOver
  refine ⟨k₀, ⟨⟨hk₀_le, hk₀_min⟩, fun k hk ↦ ?_⟩, fun k₁ hk₁ ↦ hk₀_uniq k₁ hk₁.1⟩
  have hsub := recurrence_sublinear_phase (e := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
    (integral_nonneg fun _ ↦ sq_nonneg _) heta hprod halphaOver hD4_nn hD6_nn hk₀_le hrec hk
  have hpw : ∀ ω : Ω,
      ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ≤
        2 * ‖x (k + 1) ω - xStar‖ ^ 2 + 2 * delta7 := fun ω ↦ by
    have hsplit :
        x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar =
          (x (k + 1) ω - xStar) + (xStar - stackModel {v : V // v ∈ R} xTildeStar) := by abel
    rw [hsplit]
    linarith [norm_sq_add_le_two (x (k + 1) ω - xStar)
      (xStar - stackModel {v : V // v ∈ R} xTildeStar)]
  have hdom_int : Integrable (fun ω ↦ 2 * ‖x (k + 1) ω - xStar‖ ^ 2 + 2 * delta7) μ :=
    ((hL2 (k + 1)).const_mul 2).add (integrable_const _)
  have hlhs_int :
      Integrable (fun ω ↦ ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2) μ :=
    hdom_int.mono'
      (((hmeas_x (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpw ω)
  have hint_le :
      ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
        2 * (∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ) + 2 * delta7 := by
    calc ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * ‖x (k + 1) ω - xStar‖ ^ 2 + 2 * delta7) ∂μ :=
          integral_mono hlhs_int hdom_int hpw
      _ = 2 * (∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ) + 2 * delta7 := by
          rw [integral_add ((hL2 (k + 1)).const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hrhs_eq :
      2 * (convergenceDelta1 alphaOver (stepEta u L eps)
            (timeVaryingDelta4 R Rall Ball p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
          alphaOver * timeVaryingDelta6 R Rall Ball p lam eps) + 2 * delta7 =
        2 * convergenceDelta1 alphaOver (stepEta u L eps)
            (timeVaryingDelta4 R Rall Ball p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
          2 * alphaOver * timeVaryingDelta6 R Rall Ball p lam eps + 2 * delta7 := by
    ring
  linarith

/-- **Theorem 6** (large-`λ` regime, Eq. (16), almost sure over random graph sequence `Gseq`):
under `IsEmpiricalGraphLimit` (Assumption 2) and `lam ≥ weightedLambda0`, there exists a unique
deterministic `k₀` such that almost surely every regular edge's `liminfEdgeFreq` equals `a i j`
and Eq. (16) holds for all `k ≥ k₀`. -/
theorem theorem6_timeVarying_large_lambda_ae
    {V Ξ Ω ΩG ΩG' : Type*} [Fintype V] [LinearOrder V]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace ΩG] [MeasurableSpace ΩG'] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsProbabilityMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ωG, DecidableRel (Gseq k ωG).Adj]
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (hconn : (avgGraph a).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (hRall_seq : ∀ k ωG i, regNeighbors (Gseq k ωG) R i ⊆ Rall i)
    (hRall_bar : ∀ ω' i, regNeighbors (Gbar ω') R i ⊆ Rall i)
    (hBall_seq : ∀ k ωG i, byzNeighbors (Gseq k ωG) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam eps alphaOver : ℝ}
    (hlam : weightedLambda0 (avgGraph a) (fun e ↦ a e.1.1 e.1.2)
      (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {x : ΩG → ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ ωG k, AEMeasurable (x ωG k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ ωG k i, (fun ω ↦ x ωG k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : ∀ ωG, Integrable (fun ω ↦ ‖x ωG 0 ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2) μ)
    (hsReg : ∀ ωG k ω i, ∀ j ∈ regNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - x ωG k ω j) (sReg ωG k ω i j))
    (hsByz : ∀ ωG k ω i, ∀ j ∈ byzNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - z ωG k ω i j) (sByz ωG k ω i j))
    (hupd : ∀ ωG k ω i, x ωG (k + 1) ω i = x ωG k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x ωG k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k ωG) R i, sReg ωG k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k ωG) R i, sByz ωG k ω i j + gradf0 (x ωG k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ᵐ ωG ∂μG,
        (∀ i j : {v : V // v ∈ R}, liminfEdgeFreq (fun k ↦ Gseq k ωG) i.1 j.1 = a i j) ∧
        ∀ k, k₀ ≤ k →
          ∫ ω, ‖x ωG (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
            convergenceDelta1 alphaOver (stepEta u L eps)
                (timeVaryingDelta4 R Rall Ball p lam delta) k₀
                (∫ ω, ‖x ωG k₀ ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ) /
                ((k : ℝ) + 1) +
              alphaOver * timeVaryingDelta6 R Rall Ball p lam eps := by
  exact lift_to_ae_threshold R μG μG' Gseq Gbar hmeas hlim a ha Rall hRall_bar hu hL
    fun ha_symm ha_nonneg ha_le_one hRall_avg ωG ↦
      theorem6_timeVarying_large_lambda R (fun k ↦ Gseq k ωG) a hconn hcard Rall Ball ha_symm
        ha_nonneg ha_le_one (fun k i ↦ hRall_seq k ωG i) hRall_avg (fun k i ↦ hBall_seq k ωG i)
        hu hL hconv hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF hInt_var hvar hxTilde hlam
        heps heta halphaOver (hmeas_x ωG) hmeas_ξ hmap_ξ (hindep ωG) (hx0_L2 ωG) (hsReg ωG)
        (hsByz ωG) (hupd ωG)

/-- **Theorem 6** (small-`λ` regime, Eq. (17), almost sure over random graph sequence `Gseq`):
under `IsEmpiricalGraphLimit` (Assumption 2) and `‖xStar - stackModel _ xTildeStar‖ ^ 2 ≤ delta7`,
there exists a unique deterministic `k₀` such that almost surely every regular edge's
`liminfEdgeFreq` equals `a i j` and Eq. (17) holds for all `k ≥ k₀`. -/
theorem theorem6_timeVarying_small_lambda_ae
    {V Ξ Ω ΩG ΩG' : Type*} [Fintype V] [LinearOrder V]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace ΩG] [MeasurableSpace ΩG'] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (μG : Measure ΩG) (μG' : Measure ΩG') [IsProbabilityMeasure μG']
    (Gseq : ℕ → ΩG → SimpleGraph V) [∀ k ωG, DecidableRel (Gseq k ωG).Adj]
    (Gbar : ΩG' → SimpleGraph V) [∀ ω', DecidableRel (Gbar ω').Adj]
    (hmeas : ∀ H : SimpleGraph V, MeasurableSet {ω' | Gbar ω' = H})
    (hlim : IsEmpiricalGraphLimit μG μG' Gseq Gbar)
    (a : {v : V // v ∈ R} → {v : V // v ∈ R} → ℝ) [DecidableRel (avgGraph a).Adj]
    (ha : ∀ i j : {v : V // v ∈ R},
      a i j = ∫ ω', (if (Gbar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂μG')
    (Rall : {v : V // v ∈ R} → Finset {v : V // v ∈ R})
    (Ball : {v : V // v ∈ R} → Finset {v : V // v ∉ R})
    (hRall_seq : ∀ k ωG i, regNeighbors (Gseq k ωG) R i ⊆ Rall i)
    (hRall_bar : ∀ ω' i, regNeighbors (Gbar ω') R i ⊆ Rall i)
    (hBall_seq : ∀ k ωG i, byzNeighbors (Gseq k ωG) R i ⊆ Ball i)
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ}
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {u L : {v : V // v ∈ R} → ℝ} (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    {gradLocal meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradf0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_decomp : ∀ i y, gradLocal i y = meanGrad i y + gradf0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hmean : ∀ i y, meanGrad i y = ∫ ξ, gradF y ξ ∂(D i))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    {delta : {v : V // v ∈ R} → ℝ}
    (hInt_var : ∀ i y, Integrable (fun ξ ↦ ‖gradF y ξ - meanGrad i y‖ ^ 2) (D i))
    (hvar : ∀ i y, ∫ ξ, ‖gradF y ξ - meanGrad i y‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver delta7 : ℝ} (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaOver : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (weightedPenalizedObj R a F D f₀ lam) Set.univ xStar)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hgap : ‖xStar - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ≤ delta7)
    {x : ΩG → ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {sReg : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {z : ΩG → ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ ωG k, AEMeasurable (x ωG k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hmap_ξ : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ ωG k i, (fun ω ↦ x ωG k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : ∀ ωG, Integrable (fun ω ↦ ‖x ωG 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ ωG k ω i, ∀ j ∈ regNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - x ωG k ω j) (sReg ωG k ω i j))
    (hsByz : ∀ ωG k ω i, ∀ j ∈ byzNeighbors (Gseq k ωG) R i,
      IsSignVec (x ωG k ω i - z ωG k ω i j) (sByz ωG k ω i j))
    (hupd : ∀ ωG k ω i, x ωG (k + 1) ω i = x ωG k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
      (gradF (x ωG k ω i) (ξ k ω i) + lam • ∑ j ∈ regNeighbors (Gseq k ωG) R i, sReg ωG k ω i j +
        lam • ∑ j ∈ byzNeighbors (Gseq k ωG) R i, sByz ωG k ω i j + gradf0 (x ωG k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ᵐ ωG ∂μG,
        (∀ i j : {v : V // v ∈ R}, liminfEdgeFreq (fun k ↦ Gseq k ωG) i.1 j.1 = a i j) ∧
        ∀ k, k₀ ≤ k →
          ∫ ω, ‖x ωG (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
            2 * convergenceDelta1 alphaOver (stepEta u L eps)
                (timeVaryingDelta4 R Rall Ball p lam delta) k₀
                (∫ ω, ‖x ωG k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
              2 * alphaOver * timeVaryingDelta6 R Rall Ball p lam eps + 2 * delta7 := by
  exact lift_to_ae_threshold R μG μG' Gseq Gbar hmeas hlim a ha Rall hRall_bar hu hL
    fun ha_symm ha_nonneg ha_le_one hRall_avg ωG ↦
      theorem6_timeVarying_small_lambda R (fun k ↦ Gseq k ωG) a Rall Ball ha_symm ha_nonneg
        ha_le_one (fun k i ↦ hRall_seq k ωG i) hRall_avg (fun k i ↦ hBall_seq k ωG i) hu hL hconv
        hsmooth hgrad_decomp hmeas_gradF hmean hInt_gradF hInt_var hvar heps heta halphaOver
        hxStar hgap (hmeas_x ωG) hmeas_ξ hmap_ξ (hindep ωG) (hx0_L2 ωG) (hsReg ωG) (hsByz ωG)
        (hupd ωG)

end Theorem6

end Papers.arxiv_2005_06276

end
